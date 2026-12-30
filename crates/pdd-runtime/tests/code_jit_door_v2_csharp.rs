use pdd_core::code_jit::{Binding, Origin, Policy, Unit, Workspace};
use pdd_runtime::code_jit::{
    build_csharp_door, csharp_door_binary_rel_path, csharp_door_dll_rel_path, prepare_csharp_door,
    Call, DatabaseResource, DbGrants, DoorConfig, DoorModule, DoorPool, DoorRoute, DoorSetup,
    Executor, Required, Substitution, CSHARP_DOOR_REL_DIR,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    env, fs,
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::Arc,
    thread,
};
use tempfile::{tempdir, TempDir};

fn sha256_file(path: &Path) -> String {
    let bytes = fs::read(path).unwrap();
    let digest = Sha256::digest(&bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn dotnet_bin() -> String {
    let bin_name = if cfg!(windows) {
        "dotnet.exe"
    } else {
        "dotnet"
    };
    if let Some(root) = env::var_os("DOTNET_ROOT").filter(|v| !v.is_empty()) {
        let cand = PathBuf::from(root).join(bin_name);
        if cand.is_file() {
            return cand.to_string_lossy().into_owned();
        }
    }
    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            let cand = dir.join(bin_name);
            if cand.is_file() {
                return cand.to_string_lossy().into_owned();
            }
        }
    }
    if let Some(home) = env::var_os("HOME").filter(|v| !v.is_empty()) {
        let cand = PathBuf::from(home).join(".dotnet").join(bin_name);
        if cand.is_file() {
            return cand.to_string_lossy().into_owned();
        }
    }
    bin_name.to_owned()
}

fn prompt(module: &str) -> String {
    format!("prompts/{module}.prompt.md")
}

fn write_files(root: &Path, files: &[(&str, &str)]) -> Vec<PathBuf> {
    files
        .iter()
        .map(|(rel, content)| {
            let p = root.join(rel);
            if let Some(parent) = p.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            fs::write(&p, content).unwrap();
            p
        })
        .collect()
}

struct StandInProject {
    _root: TempDir,
    _state: TempDir,
    workspace: Workspace,
    snapshot: pdd_core::code_jit::Snapshot,
}

impl StandInProject {
    fn open(&self) -> std::io::Result<Executor> {
        Executor::verified(
            self.workspace.clone(),
            vec![Required {
                stem: "shop".into(),
                snapshot: self.snapshot.clone(),
                policy: Policy::default(),
            }],
        )
    }
}

const HOSTED_STAND_IN_PY: &str = r#"import json, sys

mode = sys.argv[1] if len(sys.argv) > 1 else ""
wire_in, wire_out = sys.stdin, sys.stdout
sys.stdout = sys.stderr

def send(frame):
    wire_out.write(json.dumps(frame) + "\n")
    wire_out.flush()

def ask(call_id, prompt_name, op, inp):
    send({"id": call_id, "invoke": {"prompt": f"prompts/{prompt_name}.prompt.md", "op": op, "input": inp}})
    reply = json.loads(wire_in.readline())
    if "error" in reply:
        return None, reply["error"]
    return reply["invoke_result"], None

for raw in wire_in:
    if not raw.strip():
        continue
    frame = json.loads(raw)
    if "setup" in frame:
        send({"v": "pdd.door.v2", "setup_ok": True})
        continue
    call_id = frame["id"]
    call = frame["call"]
    name = call["prompt"].split("/")[-1].removesuffix(".prompt.md")
    op = call["op"]
    inp = call["input"]
    if name == "checkout" and op == "checkout":
        lines = inp["cart"]["lines"]
        for line in lines:
            target = ("stockroom", "take") if mode == "stockroom" else ("inventory", "reserve")
            _, err = ask(call_id, target[0], target[1], {"sku": line["sku"], "qty": line["qty"]})
            if err:
                send({"id": call_id, "error": err})
                break
        else:
            total, err = ask(call_id, "pricing", "quote", {"lines": lines})
            if err:
                send({"id": call_id, "error": err})
            else:
                send({"id": call_id, "result": {"total": total}})
    elif name == "pricing" and op == "quote":
        base = sum(l["qty"] * l["price"] for l in inp["lines"])
        if mode == "tax":
            rate, err = ask(call_id, "tax", "rate", {})
            if err:
                send({"id": call_id, "error": err})
            else:
                send({"id": call_id, "result": base * (1 + rate)})
        elif mode == "coupon":
            discount, err = ask(call_id, "coupon", "redeem", {})
            if err:
                send({"id": call_id, "error": err})
            else:
                send({"id": call_id, "result": base - discount})
        else:
            send({"id": call_id, "result": round(base * 0.9, 4)})
    elif name == "stockroom" and op == "take":
        sku = inp["sku"]
        if sku == "tea":
            send({"id": call_id, "error": {"code": "OUT_OF_STOCK", "declared": True, "message": "no tea"}})
        elif sku == "boom":
            send({"id": call_id, "error": {"code": "UNEXPECTED_CRASH", "declared": False}})
        else:
            send({"id": call_id, "result": None})
    else:
        send({"id": call_id, "error": {"code": "UNKNOWN", "declared": False}})
"#;

fn make_stand_in(mode: &str) -> StandInProject {
    let root = tempdir().unwrap();
    let state = tempdir().unwrap();
    write_files(root.path(), &[("hosted_stand_in.py", HOSTED_STAND_IN_PY)]);
    let mut start = vec!["python3".into(), "hosted_stand_in.py".into()];
    if !mode.is_empty() {
        start.push(mode.into());
    }
    let binding = Binding {
        kind: "door".into(),
        start,
        build: vec![],
        env: ["PATH", "HOME"].map(String::from).to_vec(),
    };
    fs::write(root.path().join("app.prompt.md"), "shop").unwrap();
    fs::write(root.path().join("source"), "v1").unwrap();
    fs::write(
        root.path().join("pdd.json"),
        serde_json::to_string(&binding).unwrap(),
    )
    .unwrap();
    let workspace = Workspace::at(
        root.path(),
        state.path(),
        BTreeMap::from([("shop".into(), binding)]),
    )
    .unwrap();
    let unit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["source".into()].into(),
        ["pdd.json".into()].into(),
    );
    let snapshot = unit.capture(root.path()).unwrap();
    workspace
        .record_pass("shop", &snapshot, Origin::LocalPddBuild)
        .unwrap();
    StandInProject {
        _root: root,
        _state: state,
        workspace,
        snapshot,
    }
}

const CSHARP_SHOP_FILES: &[(&str, &str)] = &[
    (
        "Shop.csproj",
        r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Library</OutputType>
    <TargetFramework>net8.0</TargetFramework>
    <ImplicitUsings>enable</ImplicitUsings>
    <Nullable>enable</Nullable>
  </PropertyGroup>
</Project>
"#,
    ),
    (
        "Shop/Models.cs",
        r#"namespace Shop;

public record Line(string Sku, int Qty, double Price);
public record Cart(List<Line> Lines);
public record CheckoutResult(double total);
"#,
    ),
    (
        "Shop/Errors.cs",
        r#"namespace Shop;

public class OutOfStock : Exception
{
    public OutOfStock() : base("out of stock") { }
    public OutOfStock(string message) : base(message) { }
}
"#,
    ),
    (
        "Shop/Db.cs",
        r#"namespace Shop;

public static class Db
{
    public static List<Dictionary<string, object?>> Query(string sql, object[] @params)
    {
        throw new InvalidOperationException("Db.Query must be swapped by pdd.door.v2");
    }
}
"#,
    ),
    (
        "Shop/Pricing.cs",
        r#"namespace Shop;

public static class Pricing
{
    public static double Quote(List<Line> lines)
    {
        double sum = 0;
        foreach (var l in lines)
        {
            sum += l.Qty * l.Price;
        }
        return sum;
    }
}
"#,
    ),
    (
        "Shop/Tax.cs",
        r#"namespace Shop;

public static class Tax
{
    public static double Rate() => 0.5;
}
"#,
    ),
    (
        "Shop/Coupon.cs",
        r#"namespace Shop;

public static class Coupon
{
    private static bool _used;

    public static double Redeem()
    {
        if (_used) return 0;
        _used = true;
        return 3;
    }
}
"#,
    ),
    (
        "Shop/Inventory.cs",
        r#"namespace Shop;

public static class Inventory
{
    public static void Reserve(string sku, int qty)
    {
        var rows = Db.Query("select stock from items where sku = ?", new object[] { sku });
        if (rows.Count == 0 || Convert.ToInt64(rows[0]["stock"]) < qty)
        {
            throw new OutOfStock($"insufficient {sku}");
        }
        Db.Query("update items set stock = stock - ? where sku = ?", new object[] { qty, sku });
    }
}
"#,
    ),
    (
        "Shop/Stockroom.cs",
        r#"namespace Shop;

public static class Stockroom
{
    public static void Take(string sku, int qty)
    {
        var rows = Db.Query("select stock from items where sku = ?", new object[] { sku });
        if (rows.Count == 0 || Convert.ToInt64(rows[0]["stock"]) < qty)
        {
            throw new OutOfStock($"no {sku}");
        }
        Db.Query("update items set stock = stock - ? where sku = ?", new object[] { qty, sku });
    }
}
"#,
    ),
    (
        "Shop/Checkout.cs",
        r#"namespace Shop;

public static class CheckoutOps
{
    public static CheckoutResult Checkout(Cart cart)
    {
        foreach (var line in cart.Lines)
        {
            Inventory.Reserve(line.Sku, line.Qty);
        }
        var total = Pricing.Quote(cart.Lines);
        return new CheckoutResult(total);
    }
}
"#,
    ),
    (
        "Shop/Basket.cs",
        r#"namespace Shop;

public static class Basket
{
    public static List<string> Fill(List<Line> lines)
    {
        var filled = new List<string>();
        foreach (var line in lines)
        {
            try
            {
                Stockroom.Take(line.Sku, line.Qty);
                filled.Add(line.Sku);
            }
            catch (OutOfStock)
            {
                // Declared error caught in ordinary C# code: skip out-of-stock item and continue!
            }
        }
        return filled;
    }

    public static double Discounted(List<Line> lines)
    {
        var first = Coupon.Redeem();
        return Pricing.Quote(lines) - first;
    }

    public static void CrashAfterTake(string sku)
    {
        Inventory.Reserve(sku, 1);
        throw new InvalidOperationException("SECRET_CRASH_DETAIL_NEVER_LEAK");
    }
}
"#,
    ),
];

fn csharp_shop_setup(swapped_prompts: &[&str], typed: bool) -> DoorSetup {
    let mut modules = BTreeMap::new();
    type OpSpec<'a> = (&'a str, &'a [&'a str]);
    let specs: &[(&str, &str, &[OpSpec<'_>])] = &[
        ("checkout", "Shop/Checkout.cs", &[("checkout", &["cart"])]),
        ("pricing", "Shop/Pricing.cs", &[("quote", &["lines"])]),
        (
            "inventory",
            "Shop/Inventory.cs",
            &[("reserve", &["sku", "qty"])],
        ),
        ("tax", "Shop/Tax.cs", &[("rate", &[])]),
        ("coupon", "Shop/Coupon.cs", &[("redeem", &[])]),
        (
            "stockroom",
            "Shop/Stockroom.cs",
            &[("take", &["sku", "qty"])],
        ),
        (
            "basket",
            "Shop/Basket.cs",
            &[
                ("fill", &["lines"]),
                ("discounted", &["lines"]),
                ("crash_after_take", &["sku"]),
            ],
        ),
        ("db", "Shop/Db.cs", &[("query", &["sql", "params"])]),
    ];
    for (name, file, ops) in specs {
        let operations = ops
            .iter()
            .map(|(op, ps)| {
                (
                    (*op).to_string(),
                    ps.iter().map(|s| (*s).to_string()).collect(),
                )
            })
            .collect();
        let swap = if *name == "db" {
            Some(Substitution {
                kind: "database".into(),
                prompt: None,
                resource: Some("shop".into()),
                ..Default::default()
            })
        } else if swapped_prompts.contains(name) {
            Some(Substitution {
                kind: "prompt".into(),
                prompt: Some(prompt(name)),
                resource: None,
                ..Default::default()
            })
        } else {
            None
        };
        let mut errors = BTreeMap::new();
        if (*name == "stockroom" || *name == "inventory" || *name == "checkout") && typed {
            errors.insert("OUT_OF_STOCK".into(), "Shop/Errors.cs#OutOfStock".into());
        }
        modules.insert(
            prompt(name),
            DoorModule {
                file: (*file).to_owned(),
                operations,
                swap,
                errors,
            },
        );
    }
    DoorSetup {
        modules,
        declared_errors: vec!["OUT_OF_STOCK".into()],
        ..Default::default()
    }
}

type Route<'a> = (&'a str, &'a str, &'a str, &'a [(&'a str, &'a str)]);

fn make_shop_host(doors: Vec<(&str, Executor)>, routes: &[Route], tea: i64) -> DoorPool {
    let grants = DbGrants {
        read: true,
        write: true,
    };
    let mut config = DoorConfig {
        local_test_mode: true,
        record: true,
        ..Default::default()
    };
    for (module, op, door, invokes) in routes {
        config.routes.insert(
            (prompt(module), (*op).to_string()),
            DoorRoute {
                door: (*door).to_string(),
                invokes: invokes
                    .iter()
                    .map(|(m, o)| (prompt(m), (*o).to_string()))
                    .collect(),
                actions: ["sql.local_query".to_string()].into(),
                errors: ["OUT_OF_STOCK".to_string()].into(),
                db_grants: BTreeMap::from([("shop".into(), grants)]),
            },
        );
    }
    let seed = format!(
        "create table items(sku text primary key, stock integer); insert into items values('tea',{tea}),('milk',0);"
    );
    config.databases.insert(
        "shop".into(),
        DatabaseResource {
            seed,
            grants,
            ..Default::default()
        },
    );
    let mut pool = DoorPool::new(config, "").unwrap();
    for (name, door) in doors {
        pool.bind(name.into(), door).unwrap();
    }
    pool
}

fn ask_shop(pool: &mut DoorPool, module: &str, op: &str, input: Value) -> String {
    match pool.turn(
        Call {
            prompt: prompt(module),
            op: op.into(),
            input,
        },
        false,
    ) {
        Err(stopped) => format!("stops: {stopped}"),
        Ok(check) => {
            let answer = check.error.map_or_else(
                || {
                    check
                        .result
                        .get("total")
                        .unwrap_or(&check.result)
                        .to_string()
                },
                |e| e.code,
            );
            let tables = check.recording.unwrap().after_tables;
            let tea = tables["shop"]["items"]
                .iter()
                .find(|row| row["sku"] == "tea")
                .unwrap()["stock"]
                .clone();
            format!("{}, {tea} left", answer.trim_end_matches(".0"))
        }
    }
}

fn open_csharp_exec_with_start(
    project_root: &Path,
    state_dir: &Path,
    setup: &DoorSetup,
    start: Vec<String>,
    pass_setup_to_exec: bool,
) -> std::io::Result<Executor> {
    let out_dir = project_root.join(CSHARP_DOOR_REL_DIR);
    build_csharp_door(project_root, setup, &out_dir)?;
    let binding = Binding {
        kind: "door".into(),
        start,
        build: vec![],
        env: ["PATH", "HOME", "DOTNET_ROOT"].map(String::from).to_vec(),
    };
    fs::write(project_root.join("app.prompt.md"), "shop")?;
    fs::write(project_root.join("source"), "v1")?;
    fs::write(
        project_root.join("pdd.json"),
        serde_json::to_string(&binding).unwrap(),
    )?;
    let ws = Workspace::at(
        project_root,
        state_dir,
        BTreeMap::from([("shop".into(), binding)]),
    )?;
    let unit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["source".into()].into(),
        ["pdd.json".into()].into(),
    );
    let snapshot = unit
        .capture(project_root)
        .map_err(|d| std::io::Error::other(d.reason))?;
    ws.record_pass("shop", &snapshot, Origin::LocalPddBuild)?;
    let req = vec![Required {
        stem: "shop".into(),
        snapshot,
        policy: Policy::default(),
    }];
    if pass_setup_to_exec {
        Executor::verified((ws, setup.clone()), req)
    } else {
        Executor::verified(ws, req)
    }
}

fn open_csharp_exec(
    project_root: &Path,
    state_dir: &Path,
    setup: &DoorSetup,
) -> std::io::Result<Executor> {
    open_csharp_exec_with_start(
        project_root,
        state_dir,
        setup,
        vec![dotnet_bin(), csharp_door_dll_rel_path().to_owned()],
        true,
    )
}

fn pin_all_files(root: &Path, files: &[(&str, &str)]) -> BTreeMap<String, String> {
    files
        .iter()
        .map(|(rel, _)| ((*rel).to_owned(), sha256_file(&root.join(rel))))
        .collect()
}

#[test]
fn csharp_shop_parity_through_shared_host() {
    let plain = make_stand_in("");
    let stockroom_prompt = make_stand_in("stockroom");
    let tax_prompt = make_stand_in("tax");
    let coupon_prompt = make_stand_in("coupon");

    let cs_root = tempdir().unwrap();
    let cs_state = tempdir().unwrap();
    write_files(cs_root.path(), CSHARP_SHOP_FILES);

    let line = |sku: &str, qty: i64| json!({"sku": sku, "qty": qty, "price": 7});
    let cart = |lines: Vec<Value>| json!({"cart": {"lines": lines}});

    // 1. Prompt calls existing local C# code (inventory + pricing)
    let code = csharp_shop_setup(&[], true);
    for (stock, want) in [(3, "14, 1 left"), (1, "OUT_OF_STOCK, 1 left")] {
        let mut pool = make_shop_host(
            vec![
                ("prompt", plain.open().unwrap()),
                (
                    "shop",
                    open_csharp_exec(cs_root.path(), cs_state.path(), &code).unwrap(),
                ),
            ],
            &[
                (
                    "checkout",
                    "checkout",
                    "prompt",
                    &[("inventory", "reserve"), ("pricing", "quote")],
                ),
                ("inventory", "reserve", "shop", &[]),
                ("pricing", "quote", "shop", &[]),
            ],
            stock,
        );
        assert_eq!(
            ask_shop(
                &mut pool,
                "checkout",
                "checkout",
                cart(vec![line("tea", 2)])
            ),
            want,
            "csharp: prompt calls code ({stock} in stock)"
        );
    }

    // 2. Prompt calls existing local C# stockroom with typed OutOfStock exception
    let mut pool = make_shop_host(
        vec![
            ("prompt", stockroom_prompt.open().unwrap()),
            (
                "shop",
                open_csharp_exec(cs_root.path(), cs_state.path(), &code).unwrap(),
            ),
        ],
        &[
            (
                "checkout",
                "checkout",
                "prompt",
                &[("stockroom", "take"), ("pricing", "quote")],
            ),
            ("stockroom", "take", "shop", &[]),
            ("pricing", "quote", "shop", &[]),
        ],
        1,
    );
    assert_eq!(
        ask_shop(
            &mut pool,
            "checkout",
            "checkout",
            cart(vec![line("tea", 2)])
        ),
        "OUT_OF_STOCK, 1 left",
        "csharp: prompt calls typed stockroom"
    );

    // 3. Local C# code takes tea, then hits declared OUT_OF_STOCK on milk -> retains tea deduction
    let mut pool = make_shop_host(
        vec![(
            "shop",
            open_csharp_exec(cs_root.path(), cs_state.path(), &code).unwrap(),
        )],
        &[("checkout", "checkout", "shop", &[])],
        3,
    );
    assert_eq!(
        ask_shop(
            &mut pool,
            "checkout",
            "checkout",
            cart(vec![line("tea", 2), line("milk", 1)])
        ),
        "OUT_OF_STOCK, 1 left",
        "csharp: declared error retains prior writes"
    );

    // 4. Local C# code calls swapped prompt (pricing gives 10% off)
    let mixed = csharp_shop_setup(&["pricing", "stockroom"], true);
    for (stock, want) in [(3, "12.6, 1 left"), (1, "OUT_OF_STOCK, 1 left")] {
        let mut pool = make_shop_host(
            vec![
                ("prompt", plain.open().unwrap()),
                (
                    "shop",
                    open_csharp_exec(cs_root.path(), cs_state.path(), &mixed).unwrap(),
                ),
            ],
            &[
                ("checkout", "checkout", "shop", &[("pricing", "quote")]),
                ("pricing", "quote", "prompt", &[]),
            ],
            stock,
        );
        assert_eq!(
            ask_shop(
                &mut pool,
                "checkout",
                "checkout",
                cart(vec![line("tea", 2)])
            ),
            want,
            "csharp: code calls prompt ({stock} in stock)"
        );
    }

    // 5. Re-entrant call: local C# checkout -> hosted pricing -> calls BACK into local C# tax
    let mut pool = make_shop_host(
        vec![
            ("prompt", tax_prompt.open().unwrap()),
            (
                "shop",
                open_csharp_exec(cs_root.path(), cs_state.path(), &mixed).unwrap(),
            ),
        ],
        &[
            ("checkout", "checkout", "shop", &[("pricing", "quote")]),
            ("pricing", "quote", "prompt", &[("tax", "rate")]),
            ("tax", "rate", "shop", &[]),
        ],
        3,
    );
    assert_eq!(
        ask_shop(
            &mut pool,
            "checkout",
            "checkout",
            cart(vec![line("tea", 2)])
        ),
        "21, 1 left",
        "csharp: re-entrant call into same program"
    );

    // 6. Single persistent process per case (shared static state for Coupon.Redeem)
    for (label, coupon_door, want) in [
        ("one program per case", "shop", "11, 3 left"),
        ("separate program", "other", "8, 3 left"),
    ] {
        let mut pool = make_shop_host(
            vec![
                ("prompt", coupon_prompt.open().unwrap()),
                (
                    "shop",
                    open_csharp_exec(cs_root.path(), cs_state.path(), &mixed).unwrap(),
                ),
                (
                    "other",
                    open_csharp_exec(cs_root.path(), cs_state.path(), &mixed).unwrap(),
                ),
            ],
            &[
                ("basket", "discounted", "shop", &[("pricing", "quote")]),
                ("pricing", "quote", "prompt", &[("coupon", "redeem")]),
                ("coupon", "redeem", coupon_door, &[]),
            ],
            3,
        );
        assert_eq!(
            ask_shop(
                &mut pool,
                "basket",
                "discounted",
                json!({"lines": [line("tea", 2)]})
            ),
            want,
            "csharp: {label}"
        );
    }

    // 7. Declared typed OutOfStock from prompt caught by unchanged C# `catch (OutOfStock)`
    let fill_routes: &[Route] = &[
        ("basket", "fill", "shop", &[("stockroom", "take")]),
        ("stockroom", "take", "prompt", &[]),
    ];
    let mut pool = make_shop_host(
        vec![
            ("prompt", plain.open().unwrap()),
            (
                "shop",
                open_csharp_exec(cs_root.path(), cs_state.path(), &mixed).unwrap(),
            ),
        ],
        fill_routes,
        3,
    );
    assert_eq!(
        ask_shop(
            &mut pool,
            "basket",
            "fill",
            json!({"lines": [line("tea", 1), line("coffee", 1)]})
        ),
        "[\"coffee\"], 3 left",
        "csharp: local code catches typed OutOfStock from prompt"
    );

    // 8. Undeclared nested error from prompt fails closed & rolls back
    let mut pool = make_shop_host(
        vec![
            ("prompt", plain.open().unwrap()),
            (
                "shop",
                open_csharp_exec(cs_root.path(), cs_state.path(), &mixed).unwrap(),
            ),
        ],
        fill_routes,
        3,
    );
    assert_eq!(
        ask_shop(
            &mut pool,
            "basket",
            "fill",
            json!({"lines": [line("boom", 1)]})
        ),
        "stops: door-application-error",
        "csharp: undeclared nested error must fail closed"
    );

    // 9. Undeclared local exception fails closed & rolls back prior sql.local_query writes
    let mut pool = make_shop_host(
        vec![(
            "shop",
            open_csharp_exec(cs_root.path(), cs_state.path(), &code).unwrap(),
        )],
        &[
            ("basket", "crash_after_take", "shop", &[]),
            ("inventory", "reserve", "shop", &[]),
        ],
        3,
    );
    assert_eq!(
        ask_shop(
            &mut pool,
            "basket",
            "crash_after_take",
            json!({"sku": "tea"})
        ),
        "stops: door-application-error",
        "csharp: undeclared local error fails closed"
    );
    let world_after_crash = pool.current_world().unwrap();
    assert_eq!(
        world_after_crash["databases"]["shop"]["items"],
        json!([{"sku": "tea", "stock": 3}, {"sku": "milk", "stock": 0}]),
        "csharp: undeclared error must roll back prior sql writes"
    );

    // 10. Untyped setup without error class mapping propagates declared error without catching
    let untyped = csharp_shop_setup(&["pricing", "stockroom"], false);
    let mut pool = make_shop_host(
        vec![
            ("prompt", plain.open().unwrap()),
            (
                "shop",
                open_csharp_exec(cs_root.path(), cs_state.path(), &untyped).unwrap(),
            ),
        ],
        fill_routes,
        3,
    );
    assert_eq!(
        ask_shop(
            &mut pool,
            "basket",
            "fill",
            json!({"lines": [line("tea", 1), line("coffee", 1)]})
        ),
        "OUT_OF_STOCK, 3 left",
        "csharp: untyped declared error passthrough"
    );

    // 11. Single-process multi-step `run_case`: sequential steps preserve static state & DB
    let mut pool = make_shop_host(
        vec![(
            "shop",
            open_csharp_exec(cs_root.path(), cs_state.path(), &code).unwrap(),
        )],
        &[
            ("checkout", "checkout", "shop", &[]),
            ("coupon", "redeem", "shop", &[]),
        ],
        3,
    );
    let case = pool
        .run_case(
            vec![
                Call {
                    prompt: prompt("coupon"),
                    op: "redeem".into(),
                    input: json!({}),
                },
                Call {
                    prompt: prompt("coupon"),
                    op: "redeem".into(),
                    input: json!({}),
                },
                Call {
                    prompt: prompt("checkout"),
                    op: "checkout".into(),
                    input: cart(vec![line("tea", 2)]),
                },
                Call {
                    prompt: prompt("checkout"),
                    op: "checkout".into(),
                    input: cart(vec![line("tea", 2)]),
                },
            ],
            false,
        )
        .unwrap();
    assert!(case.persistent_process);
    assert_eq!(case.steps.len(), 4);
    assert_eq!(case.steps[0].result.as_f64(), Some(3.0));
    assert_eq!(case.steps[1].result.as_f64(), Some(0.0));
    assert_eq!(case.steps[2].result["total"].as_f64(), Some(14.0));
    assert_eq!(
        case.steps[3].error.as_ref().map(|e| e.code.as_str()),
        Some("OUT_OF_STOCK")
    );
}

#[test]
fn csharp_named_params_async_valuetask_console_isolation_and_fixed_clock() {
    let root = tempdir().unwrap();
    let state = tempdir().unwrap();

    let files: &[(&str, &str)] = &[
        (
            "App.csproj",
            r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Library</OutputType>
    <TargetFramework>net8.0</TargetFramework>
    <ImplicitUsings>enable</ImplicitUsings>
    <Nullable>enable</Nullable>
  </PropertyGroup>
</Project>
"#,
        ),
        (
            "App/Greeter.cs",
            r#"using ClockAlias = System.DateTimeOffset;

namespace App;

public class StatefulGreeter
{
    private readonly TimeProvider _timeProvider;
    private int _count;

    public StatefulGreeter(TimeProvider timeProvider)
    {
        _timeProvider = timeProvider;
    }

    public object Greet(string name, string greeting = "Hello", int? bonus = null)
    {
        // Noisy Console.WriteLine and Console.ReadLine must NOT corrupt the NDJSON wire!
        Console.WriteLine("NOISY_STDOUT_DEBUG_LINE");
        var stdinLine = Console.ReadLine();
        _count += 1;
        return new
        {
            msg = $"{greeting}, {name}!",
            bonus,
            count = _count,
            stdinWasNull = stdinLine == null,
            dtUtc = DateTime.UtcNow.ToString("yyyy-MM-ddTHH:mm:ssZ"),
            dtoUtc = DateTimeOffset.UtcNow.ToString("yyyy-MM-ddTHH:mm:ssZ"),
            tpSys = TimeProvider.System.GetUtcNow().ToString("yyyy-MM-ddTHH:mm:ssZ"),
            tpDi = _timeProvider.GetUtcNow().ToString("yyyy-MM-ddTHH:mm:ssZ"),
            aliasUtc = ClockAlias.UtcNow.ToString("yyyy-MM-ddTHH:mm:ssZ"),
        };
    }

    public async Task<object> AsyncGreetAsync(string name, string greeting = "Hey")
    {
        await Task.Yield();
        await Task.Delay(1);
        Console.WriteLine("NOISY_ASYNC_LOG");
        var rate = await HelperSwap.ExtraAsync(name);
        return new
        {
            msg = $"{greeting}, {name}!",
            extra = rate,
            now = _timeProvider.GetUtcNow().ToString("yyyy-MM-ddTHH:mm:ssZ"),
        };
    }

    public async ValueTask<int> ComputeValueTaskAsync(int a, int b = 10)
    {
        await Task.Yield();
        return a + b;
    }
}

public static class HelperSwap
{
    public static Task<int> ExtraAsync(string name)
    {
        return Task.FromResult(name.Length);
    }
}
"#,
        ),
    ];
    write_files(root.path(), files);
    let hashes = pin_all_files(root.path(), files);

    let mut modules = BTreeMap::new();
    modules.insert(
        prompt("greeter"),
        DoorModule {
            file: "App/Greeter.cs".into(),
            operations: BTreeMap::from([
                (
                    "greet".into(),
                    vec!["name".into(), "greeting".into(), "bonus".into()],
                ),
                ("async_greet".into(), vec!["name".into(), "greeting".into()]),
                ("compute_value_task".into(), vec!["a".into(), "b".into()]),
            ]),
            swap: None,
            errors: BTreeMap::new(),
        },
    );
    modules.insert(
        prompt("helper"),
        DoorModule {
            file: "App/Greeter.cs".into(),
            operations: BTreeMap::from([("extra".into(), vec!["name".into()])]),
            swap: Some(Substitution {
                kind: "prompt".into(),
                prompt: Some(prompt("helper")),
                resource: None,
                ..Default::default()
            }),
            errors: BTreeMap::new(),
        },
    );

    let setup_t1 = DoorSetup {
        modules: modules.clone(),
        file_hashes: Some(hashes.clone()),
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        record: false,
        ..Default::default()
    };

    // Build ONCE with setup_t1.
    let out_dir = root.path().join(CSHARP_DOOR_REL_DIR);
    let dll_path = build_csharp_door(root.path(), &setup_t1, &out_dir).unwrap();
    let mtime_before = fs::metadata(&dll_path).unwrap().modified().unwrap();

    // Stand-in prompt answering `helper.extra` by calling BACK into `greeter.compute_value_task` (async re-entrancy!).
    let helper_py = r#"import json, sys
wire_in, wire_out = sys.stdin, sys.stdout
sys.stdout = sys.stderr
def send(f):
    wire_out.write(json.dumps(f) + "\n")
    wire_out.flush()
for raw in wire_in:
    if not raw.strip(): continue
    f = json.loads(raw)
    if "setup" in f:
        send({"v": "pdd.door.v2", "setup_ok": True})
        continue
    cid = f["id"]
    name = f["call"]["input"]["name"]
    send({"id": cid, "invoke": {"prompt": "prompts/greeter.prompt.md", "op": "compute_value_task", "input": {"a": len(name)}}})
    r = json.loads(wire_in.readline())
    send({"id": cid, "result": r["invoke_result"]})
"#;
    let helper_root = tempdir().unwrap();
    let helper_state = tempdir().unwrap();
    write_files(helper_root.path(), &[("helper.py", helper_py)]);
    let helper_binding = Binding {
        kind: "door".into(),
        start: vec!["python3".into(), "helper.py".into()],
        build: vec![],
        env: ["PATH", "HOME"].map(String::from).to_vec(),
    };
    fs::write(helper_root.path().join("app.prompt.md"), "h").unwrap();
    fs::write(helper_root.path().join("source"), "v1").unwrap();
    fs::write(
        helper_root.path().join("pdd.json"),
        serde_json::to_string(&helper_binding).unwrap(),
    )
    .unwrap();
    let h_ws = Workspace::at(
        helper_root.path(),
        helper_state.path(),
        BTreeMap::from([("h".into(), helper_binding)]),
    )
    .unwrap();
    let h_unit = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["source".into()].into(),
        ["pdd.json".into()].into(),
    );
    let h_snap = h_unit.capture(helper_root.path()).unwrap();
    h_ws.record_pass("h", &h_snap, Origin::LocalPddBuild)
        .unwrap();
    let helper_exec = Executor::verified(
        h_ws,
        vec![Required {
            stem: "h".into(),
            snapshot: h_snap,
            policy: Policy::default(),
        }],
    )
    .unwrap();

    // Run persistent multi-step case through `DoorPool` with setup_t1.
    let exec1 = open_csharp_exec(root.path(), state.path(), &setup_t1).unwrap();
    let mut cfg = DoorConfig {
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        ..Default::default()
    };
    cfg.routes.insert(
        (prompt("greeter"), "greet".into()),
        DoorRoute {
            door: "app".into(),
            ..Default::default()
        },
    );
    cfg.routes.insert(
        (prompt("greeter"), "async_greet".into()),
        DoorRoute {
            door: "app".into(),
            invokes: [(prompt("helper"), "extra".into())].into(),
            ..Default::default()
        },
    );
    cfg.routes.insert(
        (prompt("greeter"), "compute_value_task".into()),
        DoorRoute {
            door: "app".into(),
            ..Default::default()
        },
    );
    cfg.routes.insert(
        (prompt("helper"), "extra".into()),
        DoorRoute {
            door: "helper".into(),
            invokes: [(prompt("greeter"), "compute_value_task".into())].into(),
            ..Default::default()
        },
    );
    let mut cfg2 = DoorConfig {
        routes: cfg.routes.clone(),
        fixed_time: Some("2028-01-02T03:04:05Z".into()),
        record: true,
        ..Default::default()
    };
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("app".into(), exec1).unwrap();
    pool.bind("helper".into(), helper_exec).unwrap();

    let case = pool
        .run_case(
            vec![
                Call {
                    prompt: prompt("greeter"),
                    op: "greet".into(),
                    input: json!({"name": "Ada"}),
                },
                Call {
                    prompt: prompt("greeter"),
                    op: "greet".into(),
                    input: json!({"name": "Grace", "greeting": "Welcome", "bonus": 42}),
                },
                Call {
                    prompt: prompt("greeter"),
                    op: "async_greet".into(),
                    input: json!({"name": "Linus"}),
                },
                Call {
                    prompt: prompt("greeter"),
                    op: "compute_value_task".into(),
                    input: json!({"a": 7, "b": 8}),
                },
            ],
            false,
        )
        .unwrap();
    assert!(case.persistent_process);
    assert_eq!(case.steps[0].result["msg"], "Hello, Ada!");
    assert_eq!(case.steps[0].result["bonus"], Value::Null);
    assert_eq!(case.steps[0].result["count"], 1);
    assert_eq!(case.steps[0].result["stdinWasNull"], true);
    assert_eq!(case.steps[0].result["dtUtc"], "2026-06-15T10:30:00Z");
    assert_eq!(case.steps[0].result["dtoUtc"], "2026-06-15T10:30:00Z");
    assert_eq!(case.steps[0].result["tpSys"], "2026-06-15T10:30:00Z");
    assert_eq!(case.steps[0].result["tpDi"], "2026-06-15T10:30:00Z");
    assert_eq!(case.steps[0].result["aliasUtc"], "2026-06-15T10:30:00Z");

    assert_eq!(case.steps[1].result["msg"], "Welcome, Grace!");
    assert_eq!(case.steps[1].result["bonus"], 42);
    assert_eq!(case.steps[1].result["count"], 2);

    // Async Task -> invoke swapped prompt -> re-entrant ValueTask back into SAME C# process!
    // "Linus" length = 5, default b = 10 -> 15!
    assert_eq!(case.steps[2].result["msg"], "Hey, Linus!");
    assert_eq!(case.steps[2].result["extra"], 15);
    assert_eq!(case.steps[2].result["now"], "2026-06-15T10:30:00Z");

    assert_eq!(case.steps[3].result, 15);

    // Now change ONLY `fixed_time` and `record`: ZERO rebuild needed, existing DLL honors new time!
    let setup_t2 = DoorSetup {
        modules,
        file_hashes: Some(hashes),
        fixed_time: Some("2028-01-02T03:04:05Z".into()),
        record: true,
        ..Default::default()
    };
    let prepared2 = prepare_csharp_door(root.path(), &setup_t2, &out_dir).unwrap();
    assert!(
        prepared2.rewritten_files.is_empty(),
        "changing only fixed_time/record must not rewrite any files: {:?}",
        prepared2.rewritten_files
    );
    assert!(!prepared2.project_files_changed);
    assert_eq!(
        fs::metadata(&dll_path).unwrap().modified().unwrap(),
        mtime_before
    );

    // Start existing already-built DLL with the new `fixed_time` directly (without rebuilding).
    let binding = Binding {
        kind: "door".into(),
        start: vec![dotnet_bin(), csharp_door_dll_rel_path().to_owned()],
        build: vec![],
        env: ["PATH", "HOME", "DOTNET_ROOT"].map(String::from).to_vec(),
    };
    let state2 = tempdir().unwrap();
    let ws2 = Workspace::at(
        root.path(),
        state2.path(),
        BTreeMap::from([("shop".into(), binding)]),
    )
    .unwrap();
    let unit2 = Unit::new(
        Some("app.prompt.md".into()),
        Default::default(),
        ["source".into()].into(),
        ["pdd.json".into()].into(),
    );
    let snap2 = unit2.capture(root.path()).unwrap();
    ws2.record_pass("shop", &snap2, Origin::LocalPddBuild)
        .unwrap();
    let exec2 = Executor::verified(
        (ws2, setup_t2),
        vec![Required {
            stem: "shop".into(),
            snapshot: snap2,
            policy: Policy::default(),
        }],
    )
    .unwrap();

    cfg2.fixed_time = Some("2028-01-02T03:04:05Z".into());
    cfg2.record = true;
    let mut pool2 = DoorPool::new(cfg2, "").unwrap();
    pool2.bind("app".into(), exec2).unwrap();
    let check2 = pool2
        .turn(
            Call {
                prompt: prompt("greeter"),
                op: "greet".into(),
                input: json!({"name": "Ada"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(check2.result["dtUtc"], "2028-01-02T03:04:05Z");
    assert_eq!(check2.result["tpDi"], "2028-01-02T03:04:05Z");
}

#[test]
fn csharp_multi_db_grants_sql_execute_and_positional_rows() {
    let root = tempdir().unwrap();
    let state = tempdir().unwrap();

    let files: &[(&str, &str)] = &[
        (
            "Store.csproj",
            r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Library</OutputType>
    <TargetFramework>net8.0</TargetFramework>
    <ImplicitUsings>enable</ImplicitUsings>
    <Nullable>enable</Nullable>
  </PropertyGroup>
</Project>
"#,
        ),
        (
            "Store/CatalogDb.cs",
            r#"namespace Store;

public static class CatalogDb
{
    public static List<Dictionary<string, object?>> Query(string sql, object[] @params) => throw new NotImplementedException();
    public static List<object?[]> QueryPositional(string sql, object[] @params) => throw new NotImplementedException();
}
"#,
        ),
        (
            "Store/OrdersDb.cs",
            r#"namespace Store;

public static class OrdersDb
{
    public static List<Dictionary<string, object?>> Query(string sql, object[] @params) => throw new NotImplementedException();
    public static int Execute(string statement, object[] @params) => throw new NotImplementedException();
}
"#,
        ),
        (
            "Store/Service.cs",
            r#"namespace Store;

public static class Service
{
    public static object ReadCatalogAndCreateOrder(string sku)
    {
        var items = CatalogDb.Query("select price, clock_now() as ts from catalog where sku = ?", new object[] { sku });
        var price = Convert.ToInt64(items[0]["price"]);
        var ts = Convert.ToString(items[0]["ts"]);
        var affected = OrdersDb.Execute("insert_order", new object[] { sku, price });
        var orders = OrdersDb.Query("select sku, amount from orders", Array.Empty<object>());
        return new { price, ts, affected, orderCount = orders.Count };
    }

    public static void AttemptWriteCatalog(string sku, int newPrice)
    {
        CatalogDb.Query("update catalog set price = ? where sku = ?", new object[] { newPrice, sku });
    }

    public static object DuplicateColumnsPositional()
    {
        var rows = CatalogDb.QueryPositional("select 1 as x, 2 as x", Array.Empty<object>());
        return new { first = rows[0][0], second = rows[0][1] };
    }

    public static object DuplicateColumnsObjectFailsClosed()
    {
        return CatalogDb.Query("select 1 as x, 2 as x", Array.Empty<object>());
    }
}
"#,
        ),
    ];
    write_files(root.path(), files);
    let hashes = pin_all_files(root.path(), files);

    let setup = DoorSetup {
        modules: BTreeMap::from([
            (
                prompt("service"),
                DoorModule {
                    file: "Store/Service.cs".into(),
                    operations: BTreeMap::from([
                        ("read_catalog_and_create_order".into(), vec!["sku".into()]),
                        (
                            "attempt_write_catalog".into(),
                            vec!["sku".into(), "newPrice".into()],
                        ),
                        ("duplicate_columns_positional".into(), vec![]),
                        ("duplicate_columns_object_fails_closed".into(), vec![]),
                    ]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
            (
                prompt("catalog_db"),
                DoorModule {
                    file: "Store/CatalogDb.cs".into(),
                    operations: BTreeMap::from([
                        ("query".into(), vec!["sql".into(), "params".into()]),
                        (
                            "query_positional".into(),
                            vec!["sql".into(), "params".into()],
                        ),
                    ]),
                    swap: Some(Substitution {
                        kind: "database".into(),
                        prompt: None,
                        resource: Some("catalog".into()),
                        ..Default::default()
                    }),
                    errors: BTreeMap::new(),
                },
            ),
            (
                prompt("orders_db"),
                DoorModule {
                    file: "Store/OrdersDb.cs".into(),
                    operations: BTreeMap::from([
                        ("query".into(), vec!["sql".into(), "params".into()]),
                        ("execute".into(), vec!["statement".into(), "params".into()]),
                    ]),
                    swap: Some(Substitution {
                        kind: "database".into(),
                        prompt: None,
                        resource: Some("orders".into()),
                        ..Default::default()
                    }),
                    errors: BTreeMap::new(),
                },
            ),
        ]),
        file_hashes: Some(hashes),
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        ..Default::default()
    };

    let mut cfg = DoorConfig {
        local_test_mode: true,
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        ..Default::default()
    };
    cfg.databases.insert(
        "catalog".into(),
        DatabaseResource {
            seed: "create table catalog(sku text primary key, price integer); insert into catalog values('tea', 700);".into(),
            grants: DbGrants {
                read: true,
                write: false,
            },
            ..Default::default()
        },
    );
    cfg.databases.insert(
        "orders".into(),
        DatabaseResource {
            seed: "create table orders(sku text, amount integer);".into(),
            grants: DbGrants {
                read: true,
                write: true,
            },
            ..Default::default()
        },
    );
    cfg.statements.insert(
        "insert_order".into(),
        "insert into orders(sku, amount) values(?, ?)".into(),
    );

    let route = DoorRoute {
        door: "store".into(),
        actions: ["sql.local_query".to_string(), "sql.execute".to_string()].into(),
        db_grants: BTreeMap::from([
            (
                "catalog".into(),
                DbGrants {
                    read: true,
                    write: false,
                },
            ),
            (
                "orders".into(),
                DbGrants {
                    read: true,
                    write: true,
                },
            ),
        ]),
        ..Default::default()
    };
    for op in [
        "read_catalog_and_create_order",
        "attempt_write_catalog",
        "duplicate_columns_positional",
        "duplicate_columns_object_fails_closed",
    ] {
        cfg.routes
            .insert((prompt("service"), op.into()), route.clone());
    }

    let cfg2 = DoorConfig {
        routes: cfg.routes.clone(),
        statements: cfg.statements.clone(),
        databases: cfg.databases.clone(),
        local_test_mode: cfg.local_test_mode,
        fixed_time: cfg.fixed_time.clone(),
        ..Default::default()
    };
    let exec = open_csharp_exec(root.path(), state.path(), &setup).unwrap();
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("store".into(), exec).unwrap();

    // 1. Multi-DB read on read-only `catalog` + allowlisted `sql.execute` write on `orders` + DB fixed clock
    let res = pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "read_catalog_and_create_order".into(),
                input: json!({"sku": "tea"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(res.result["price"], 700);
    assert_eq!(res.result["ts"], "2026-06-15T10:30:00Z");
    assert_eq!(res.result["affected"], 1);
    assert_eq!(res.result["orderCount"], 1);

    // 2. Duplicate columns preserved by positional List<object?[]>
    let pos = pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "duplicate_columns_positional".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap();
    assert_eq!(pos.result["first"], 1);
    assert_eq!(pos.result["second"], 2);

    // 3. Duplicate columns fail closed for object rows
    let dup_err = pool
        .turn(
            Call {
                prompt: prompt("service"),
                op: "duplicate_columns_object_fails_closed".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(dup_err.to_string(), "door-application-error");

    // 4. Write denied on read-only `catalog`
    let exec2 = open_csharp_exec(root.path(), state.path(), &setup).unwrap();
    let mut pool2 = DoorPool::new(cfg2, "").unwrap();
    pool2.bind("store".into(), exec2).unwrap();
    let deny = pool2
        .turn(
            Call {
                prompt: prompt("service"),
                op: "attempt_write_catalog".into(),
                input: json!({"sku": "tea", "newPrice": 900}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(deny.to_string(), "door-sql-grant-denied");
}

#[test]
fn csharp_hashes_tamper_project_ref_security_and_wire_protocol_probes() {
    let root = tempdir().unwrap();
    let state = tempdir().unwrap();

    // Multi-project layout with intra-project <ProjectReference>
    let files: &[(&str, &str)] = &[
        (
            "App/App.csproj",
            r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Library</OutputType>
    <TargetFramework>net8.0</TargetFramework>
    <ImplicitUsings>enable</ImplicitUsings>
    <Nullable>enable</Nullable>
  </PropertyGroup>
  <ItemGroup>
    <ProjectReference Include="../Shared/Shared.csproj" />
  </ItemGroup>
</Project>
"#,
        ),
        (
            "App/Handler.cs",
            r#"using Shared;
namespace App;
public static class Handler
{
    public static object Ping(string who) => new { who, stamp = ClockHelper.Stamp() };
    public static object LeakTest() => throw new InvalidOperationException("SECRET_DB_PASSWORD_999");
}
"#,
        ),
        (
            "Shared/Shared.csproj",
            r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Library</OutputType>
    <TargetFramework>net8.0</TargetFramework>
    <ImplicitUsings>enable</ImplicitUsings>
    <Nullable>enable</Nullable>
  </PropertyGroup>
</Project>
"#,
        ),
        (
            "Shared/ClockHelper.cs",
            r#"namespace Shared;
public static class ClockHelper
{
    public static string Stamp() => DateTime.UtcNow.ToString("yyyy-MM-ddTHH:mm:ssZ");
}
"#,
        ),
    ];
    write_files(root.path(), files);
    let hashes = pin_all_files(root.path(), files);

    let setup = DoorSetup {
        file: Some("App/Handler.cs".into()),
        export: Some("Handler.Ping".into()),
        params: vec!["who".into()],
        file_hashes: Some(hashes.clone()),
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        ..Default::default()
    };

    // 1. Valid intra-project <ProjectReference> builds and observes fixed_time in Shared library!
    let out_dir = root.path().join(CSHARP_DOOR_REL_DIR);
    let dll = build_csharp_door(root.path(), &setup, &out_dir).unwrap();
    assert!(dll.is_file());

    let mut cfg = DoorConfig {
        fixed_time: Some("2026-06-15T10:30:00Z".into()),
        ..Default::default()
    };
    cfg.routes.insert(
        (prompt("handler"), "ping".into()),
        DoorRoute {
            door: "app".into(),
            ..Default::default()
        },
    );
    let exec = open_csharp_exec(root.path(), state.path(), &setup).unwrap();
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("app".into(), exec).unwrap();
    let ok = pool
        .turn(
            Call {
                prompt: prompt("handler"),
                op: "ping".into(),
                input: json!({"who": "Ada"}),
            },
            false,
        )
        .unwrap();
    assert_eq!(ok.result["who"], "Ada");
    assert_eq!(ok.result["stamp"], "2026-06-15T10:30:00Z");

    // 2. Direct wire probe: unexpected exception NEVER leaks secret message!
    let mut setup_leak = setup.clone();
    setup_leak.export = Some("Handler.LeakTest".into());
    setup_leak.params = vec![];
    let dll_leak = build_csharp_door(root.path(), &setup_leak, &out_dir).unwrap();
    let wire_replies = run_csharp_door_frames(
        &dll_leak,
        &[
            json!({"v": "pdd.door.v2", "setup": setup_leak}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/handler.prompt.md", "op": "leak", "input": {}}}),
        ],
    );
    assert_eq!(wire_replies.len(), 2, "{wire_replies:?}");
    assert_eq!(wire_replies[0]["setup_ok"], true);
    assert_eq!(wire_replies[1]["error"]["code"], "door-application-error");
    assert_eq!(wire_replies[1]["error"]["declared"], false);
    assert!(
        !wire_replies[1]
            .to_string()
            .contains("SECRET_DB_PASSWORD_999"),
        "secret exception detail leaked: {}",
        wire_replies[1]
    );

    // 3. Direct wire probe: mismatched setup fingerprint at runtime -> `door-hash-mismatch`
    let mut mismatched_setup = setup_leak.clone();
    mismatched_setup.export = Some("Handler.Ping".into());
    let mismatch_replies = run_csharp_door_frames(
        &dll_leak,
        &[json!({"v": "pdd.door.v2", "setup": mismatched_setup})],
    );
    assert_eq!(mismatch_replies.len(), 1);
    assert_eq!(mismatch_replies[0]["error"]["code"], "door-hash-mismatch");

    // 4. Direct wire probe: tampered source file on disk AFTER build -> runtime `door-hash-mismatch`!
    let orig_handler = fs::read_to_string(root.path().join("App/Handler.cs")).unwrap();
    fs::write(
        root.path().join("App/Handler.cs"),
        format!("{orig_handler}\n// tampered\n"),
    )
    .unwrap();
    let tamper_replies = run_csharp_door_frames(
        &dll_leak,
        &[json!({"v": "pdd.door.v2", "setup": setup_leak})],
    );
    assert_eq!(tamper_replies.len(), 1, "{tamper_replies:?}");
    assert_eq!(tamper_replies[0]["error"]["code"], "door-hash-mismatch");

    // 5. Build-time hash mismatch fails closed with `door-hash-mismatch`!
    let build_err = build_csharp_door(root.path(), &setup_leak, &out_dir).unwrap_err();
    assert_eq!(build_err.to_string(), "door-hash-mismatch");
    // Restore file
    fs::write(root.path().join("App/Handler.cs"), &orig_handler).unwrap();

    // 6. Unpinned MSBuild `Directory.Build.props` fails closed with `door-hash-mismatch`!
    fs::write(
        root.path().join("Directory.Build.props"),
        "<Project></Project>",
    )
    .unwrap();
    let props_err = build_csharp_door(root.path(), &setup_leak, &out_dir).unwrap_err();
    assert_eq!(props_err.to_string(), "door-hash-mismatch");
    fs::remove_file(root.path().join("Directory.Build.props")).unwrap();

    // 7. Unsafe `out_dir` paths rejected with `permission`
    for bad_out in [
        root.path().to_path_buf(),
        root.path().join("obj/Debug"),
        root.path().join("bin/Release"),
    ] {
        let err = prepare_csharp_door(root.path(), &setup_leak, &bad_out).unwrap_err();
        assert_eq!(err.to_string(), "permission", "bad_out={bad_out:?}");
    }
    let unowned_dir = root.path().join("obj/pdd-door-unowned");
    fs::create_dir_all(&unowned_dir).unwrap();
    fs::write(unowned_dir.join("keep.txt"), "precious").unwrap();
    let err = prepare_csharp_door(root.path(), &setup_leak, &unowned_dir).unwrap_err();
    assert_eq!(err.to_string(), "permission");

    // 8. Escaping `<ProjectReference>` rejected with `permission`!
    let esc_root = tempdir().unwrap();
    write_files(
        esc_root.path(),
        &[
            (
                "Esc.csproj",
                r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net8.0</TargetFramework></PropertyGroup>
  <ItemGroup><ProjectReference Include="../../outside/Outside.csproj" /></ItemGroup>
</Project>"#,
            ),
            (
                "Foo.cs",
                "public static class Foo { public static int X() => 1; }",
            ),
        ],
    );
    let esc_err = prepare_csharp_door(
        esc_root.path(),
        &DoorSetup::default(),
        &esc_root.path().join(CSHARP_DOOR_REL_DIR),
    )
    .unwrap_err();
    assert_eq!(esc_err.to_string(), "permission");

    // 9. Wire protocol hardening: repeated setup frame & invalid non-integer id disconnect cleanly
    let bad_id_replies = run_csharp_door_frames(
        &dll_leak,
        &[
            json!({"v": "pdd.door.v2", "setup": setup_leak}),
            json!({"v": "pdd.door.v2", "id": "1", "call": {"prompt": "prompts/handler.prompt.md", "op": "leak", "input": {}}}),
        ],
    );
    assert_eq!(bad_id_replies.len(), 1);
    assert_eq!(bad_id_replies[0]["setup_ok"], true);
}

fn run_csharp_door_frames(dll: &Path, frames: &[Value]) -> Vec<Value> {
    let mut child = Command::new(dotnet_bin())
        .arg(dll)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    {
        let mut stdin = child.stdin.take().unwrap();
        for f in frames {
            writeln!(stdin, "{f}").unwrap();
        }
        stdin.flush().unwrap();
    }
    let stdout = child.stdout.take().unwrap();
    let reader = BufReader::new(stdout);
    let mut out = Vec::new();
    for line in reader.lines() {
        let l = line.unwrap();
        if !l.trim().is_empty() {
            out.push(serde_json::from_str(&l).unwrap());
        }
    }
    let _ = child.wait();
    out
}

#[test]
fn csharp_parallel_builds_serialize_and_apphost_auto_setup_works() {
    let root = tempdir().unwrap();
    let state = tempdir().unwrap();
    let files: &[(&str, &str)] = &[
        (
            "Simple.csproj",
            r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Library</OutputType>
    <TargetFramework>net8.0</TargetFramework>
    <ImplicitUsings>enable</ImplicitUsings>
  </PropertyGroup>
</Project>
"#,
        ),
        (
            "Simple.cs",
            r#"namespace Simple;
public static class Calc
{
    public static int Add(int a, int b) => a + b;
}
"#,
        ),
    ];
    write_files(root.path(), files);
    let hashes = pin_all_files(root.path(), files);

    let setup = Arc::new(DoorSetup {
        file: Some("Simple.cs".into()),
        export: Some("Calc.Add".into()),
        params: vec!["a".into(), "b".into()],
        file_hashes: Some(hashes),
        ..Default::default()
    });
    let out_dir = Arc::new(root.path().join(CSHARP_DOOR_REL_DIR));
    let root_path = Arc::new(root.path().to_path_buf());

    // 3 concurrent threads building the exact same out_dir serialize cleanly!
    let handles: Vec<_> = (0..3)
        .map(|_| {
            let r = Arc::clone(&root_path);
            let s = Arc::clone(&setup);
            let o = Arc::clone(&out_dir);
            thread::spawn(move || build_csharp_door(&r, &s, &o))
        })
        .collect();
    for h in handles {
        let dll = h.join().unwrap().unwrap();
        assert!(dll.is_file());
    }

    // Verify apphost executable works AND bundled C# auto-setup works even without explicit setup on Executor
    let apphost_rel = csharp_door_binary_rel_path().to_owned();
    assert!(root.path().join(&apphost_rel).is_file());

    // Ensure DOTNET_ROOT is set in env if dotnet lives in a custom prefix like ~/.dotnet
    let dotnet_path = PathBuf::from(dotnet_bin());
    let mut prev_dotnet_root = None;
    if env::var_os("DOTNET_ROOT").is_none() {
        if let Some(dir) = dotnet_path.parent().filter(|p| !p.as_os_str().is_empty()) {
            prev_dotnet_root = Some(dir.to_path_buf());
        }
    }
    let start_cmd = if prev_dotnet_root.is_none() && env::var_os("DOTNET_ROOT").is_some() {
        vec![apphost_rel]
    } else {
        vec![dotnet_bin(), csharp_door_dll_rel_path().to_owned()]
    };

    let exec =
        open_csharp_exec_with_start(root.path(), state.path(), &setup, start_cmd, true).unwrap();
    let mut cfg = DoorConfig::default();
    cfg.routes.insert(
        (prompt("calc"), "add".into()),
        DoorRoute {
            door: "calc".into(),
            ..Default::default()
        },
    );
    let mut pool = DoorPool::new(cfg, "").unwrap();
    pool.bind("calc".into(), exec).unwrap();
    let check = pool
        .turn(
            Call {
                prompt: prompt("calc"),
                op: "add".into(),
                input: json!({"a": 19, "b": 23}),
            },
            false,
        )
        .unwrap();
    assert!(check.setup_sent);
    assert_eq!(check.result, 42);
}

#[test]
fn csharp_adversarial_msbuild_auto_import_protocol_fault_and_explicit_null() {
    let root = tempdir().unwrap();
    let files: &[(&str, &str)] = &[
        (
            "Secure.csproj",
            r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Library</OutputType>
    <TargetFramework>net8.0</TargetFramework>
    <ImplicitUsings>enable</ImplicitUsings>
    <Nullable>enable</Nullable>
  </PropertyGroup>
</Project>
"#,
        ),
        (
            "NuGet.Config",
            r#"<?xml version="1.0" encoding="utf-8"?>
<configuration>
  <packageSources><clear /></packageSources>
</configuration>
"#,
        ),
        (
            "Secure.cs",
            r#"namespace Secure;
public static class Ops
{
    public static object OptionalNull(string? greeting = "Hello")
    {
        return new { isNull = greeting == null, val = greeting };
    }

    public static string CatchSwallowProtocol()
    {
        try
        {
            return Swapped.Ask();
        }
        catch (Exception)
        {
            return "SWALLOWED_SHOULD_NOT_SEND";
        }
    }
}

public static class Swapped
{
    public static string Ask() => "orig";
}
"#,
        ),
    ];
    write_files(root.path(), files);
    let hashes = pin_all_files(root.path(), files);

    // P0 #1: Plant hostile auto-imported `obj/Directory.Build.props` AND `Directory.Build.rsp`
    // that would unconditionally FAIL the build if MSBuild evaluated them!
    fs::create_dir_all(root.path().join("obj")).unwrap();
    fs::write(
        root.path().join("obj/Directory.Build.props"),
        r#"<Project><Target Name="Inject" BeforeTargets="BeforeBuild"><Error Text="HOSTILE_AUTO_IMPORT_EXECUTED" /></Target></Project>"#,
    )
    .unwrap();

    // Unpinned `Directory.Build.rsp` at root MUST be rejected fail-closed by `file_hashes`!
    fs::write(
        root.path().join("Directory.Build.rsp"),
        "-p:HostileRsp=true
",
    )
    .unwrap();
    let setup = DoorSetup {
        modules: BTreeMap::from([
            (
                prompt("ops"),
                DoorModule {
                    file: "Secure.cs".into(),
                    operations: BTreeMap::from([
                        ("optional_null".into(), vec!["greeting".into()]),
                        ("catch_swallow_protocol".into(), vec![]),
                    ]),
                    swap: None,
                    errors: BTreeMap::new(),
                },
            ),
            (
                prompt("swapped"),
                DoorModule {
                    file: "Secure.cs".into(),
                    operations: BTreeMap::from([("ask".into(), vec![])]),
                    swap: Some(Substitution {
                        kind: "prompt".into(),
                        prompt: Some(prompt("swapped")),
                        resource: None,
                        ..Default::default()
                    }),
                    errors: BTreeMap::new(),
                },
            ),
        ]),
        file_hashes: Some(hashes.clone()),
        ..Default::default()
    };
    let out_dir = root.path().join(CSHARP_DOOR_REL_DIR);
    let rsp_err = build_csharp_door(root.path(), &setup, &out_dir).unwrap_err();
    assert_eq!(rsp_err.to_string(), "door-hash-mismatch");

    // Even when `Directory.Build.rsp` IS pinned (with an invalid switch that would break MSBuild),
    // `-noAutoResponse` + `-p:ImportDirectoryBuildProps=false` ensures neither `Directory.Build.rsp`
    // nor `obj/Directory.Build.props` is ever loaded!
    fs::write(
        root.path().join("Directory.Build.rsp"),
        "/nonexistent_hostile_flag_would_fail_build
",
    )
    .unwrap();
    let mut hashes_with_rsp = hashes;
    hashes_with_rsp.insert(
        "Directory.Build.rsp".into(),
        sha256_file(&root.path().join("Directory.Build.rsp")),
    );
    let setup_pinned = DoorSetup {
        file_hashes: Some(hashes_with_rsp),
        ..setup
    };
    let dll = build_csharp_door(root.path(), &setup_pinned, &out_dir).unwrap();
    assert!(dll.is_file());
    // P1 #3: Verify non-auto-discovered offline NuGet config filename (NOT `NuGet.Config`)!
    assert!(!out_dir.join("NuGet.Config").exists());
    assert!(out_dir.join("pdd-door-offline.nuget.config").is_file());

    // P2 #8: Explicit JSON `null` on `string? greeting = "Hello"` passes `null`, while omitted uses `"Hello"`!
    let null_replies = run_csharp_door_frames(
        &dll,
        &[
            json!({"v": "pdd.door.v2", "setup": setup_pinned}),
            json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/ops.prompt.md", "op": "optional_null", "input": {"greeting": null}}}),
            json!({"v": "pdd.door.v2", "id": 2, "call": {"prompt": "prompts/ops.prompt.md", "op": "optional_null", "input": {}}}),
        ],
    );
    assert_eq!(null_replies.len(), 3, "{null_replies:?}");
    assert_eq!(null_replies[1]["result"]["isNull"], true);
    assert_eq!(null_replies[2]["result"]["isNull"], false);
    assert_eq!(null_replies[2]["result"]["val"], "Hello");

    // P2 #11: Repeated `setup` frame terminates cleanly without replying!
    let dup_setup = run_csharp_door_frames(
        &dll,
        &[
            json!({"v": "pdd.door.v2", "setup": setup_pinned}),
            json!({"v": "pdd.door.v2", "setup": setup_pinned}),
        ],
    );
    assert_eq!(dup_setup.len(), 1, "{dup_setup:?}");
    assert_eq!(dup_setup[0]["setup_ok"], true);

    // P1 #7: User `catch (Exception)` MUST NOT swallow a protocol violation (`mismatched reply id`)
    // and emit `"SWALLOWED_SHOULD_NOT_SEND"`!
    let mut child = Command::new(dotnet_bin())
        .arg(&dll)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let mut reader = BufReader::new(child.stdout.take().unwrap());
    writeln!(
        stdin,
        "{}",
        json!({"v": "pdd.door.v2", "setup": setup_pinned})
    )
    .unwrap();
    stdin.flush().unwrap();
    let mut line = String::new();
    reader.read_line(&mut line).unwrap();
    assert!(line.contains(r#""setup_ok":true"#), "{line}");
    writeln!(
        stdin,
        "{}",
        json!({"v": "pdd.door.v2", "id": 1, "call": {"prompt": "prompts/ops.prompt.md", "op": "catch_swallow_protocol", "input": {}}})
    )
    .unwrap();
    stdin.flush().unwrap();
    line.clear();
    reader.read_line(&mut line).unwrap();
    assert!(line.contains(r#""invoke""#), "{line}");
    // Send a CORRUPTED mismatched reply ID (999 instead of 1)!
    writeln!(stdin, "{}", json!({"id": 999, "invoke_result": "bogus"})).unwrap();
    stdin.flush().unwrap();
    drop(stdin);
    let mut remaining = String::new();
    let _ = reader.read_line(&mut remaining);
    assert!(
        remaining.trim().is_empty(),
        "protocol fault must NOT be swallowed by user catch(Exception): got {remaining:?}"
    );
    let status = child.wait().unwrap();
    assert!(!status.success());

    // P2 #13: Exercise real bundled auto-setup (`pass_setup_to_exec = false`)!
    let auto_root = tempdir().unwrap();
    let auto_state = tempdir().unwrap();
    write_files(
        auto_root.path(),
        &[
            (
                "Auto.csproj",
                r#"<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net8.0</TargetFramework></PropertyGroup></Project>"#,
            ),
            (
                "Auto.cs",
                "public static class AutoOps { public static int Ping() => 7; }",
            ),
        ],
    );
    let empty_setup = DoorSetup::default();
    let auto_exec = open_csharp_exec_with_start(
        auto_root.path(),
        auto_state.path(),
        &empty_setup,
        vec![dotnet_bin(), csharp_door_dll_rel_path().to_owned()],
        false,
    )
    .unwrap();
    let mut auto_cfg = DoorConfig::default();
    auto_cfg.routes.insert(
        (prompt("auto"), "ping".into()),
        DoorRoute {
            door: "auto".into(),
            ..Default::default()
        },
    );
    let mut auto_pool = DoorPool::new(auto_cfg, "").unwrap();
    auto_pool.bind("auto".into(), auto_exec).unwrap();
    // Bundled C# door MUST auto-send setup frame even with no explicit setup on Executor!
    // (Empty setup has no module/file mapping so dispatch fails after setup succeeds with `setup_sent`!)
    let err = auto_pool
        .turn(
            Call {
                prompt: prompt("auto"),
                op: "ping".into(),
                input: json!({}),
            },
            false,
        )
        .unwrap_err();
    assert_eq!(err.to_string(), "door-application-error");
}
