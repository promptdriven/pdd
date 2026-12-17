#!/usr/bin/env python3
# Prompt: prompts/cli/client-jit-host.prompt.md

"""Restricted interpreter for prompt-runtime.sim-ast.v1 artifacts.

The artifact source is parsed with the ast module and walked node by node.
This file never calls eval, exec or compile, and never imports anything that
the artifact names. The parent Node.js host starts it with `python3 -I -S`.

Modes:
  --validate  read one JSON request line, print one JSON verdict line.
  --execute   read one JSON request line, then exchange line-delimited JSON-RPC
              messages with the parent, then print one {"done": outcome} line.
"""

import ast
import json
import math
import sys

ABI = "prompt-runtime.sim-ast.v1"
VM_VERSION = "1"
MAX_REQUEST_BYTES = 8 * 1024 * 1024
MAX_REPLY_BYTES = 8 * 1024 * 1024
MAX_SOURCE_BYTES = 256 * 1024
MAX_NODES = 20_000
MAX_AST_DEPTH = 64
MAX_CALL_DEPTH = 32
MAX_LEN = 1_000_000
MAX_INT_BITS = 65_536
MAX_WRITES = 256
MAX_JSON_DEPTH = 64
DEFAULT_STEPS = 1_000_000
DEFAULT_OUTPUT_BYTES = 256 * 1024

CAPABILITIES = {
    "world_get": "world-read",
    "world_set": "world-write",
    "world_delete": "world-write",
    "port": "resource",
    "call_prompt": "nested-call",
    "clock": "clock",
    "randomness": "randomness",
    "fail": "value",
}

BUILTIN_NAMES = {
    "len", "range", "min", "max", "sum", "abs", "int", "float", "str", "bool",
    "list", "dict", "sorted", "reversed", "enumerate", "zip", "any", "all", "round",
}

BANNED_NAMES = {
    "exec", "eval", "open", "compile", "getattr", "setattr", "delattr", "hasattr",
    "globals", "locals", "vars", "type", "object", "input", "print", "help", "dir",
    "breakpoint", "memoryview", "bytearray", "bytes", "super", "classmethod",
    "staticmethod", "property", "exit", "quit", "id", "hash", "iter", "next",
    "format", "repr", "chr", "ord", "isinstance", "issubclass", "callable", "set",
    "frozenset", "map", "filter", "lambda", "self", "cls", "os", "sys", "subprocess",
}

STR_METHODS = {
    "lower", "upper", "strip", "lstrip", "rstrip", "split", "join", "startswith",
    "endswith", "replace", "find", "count", "index", "isdigit", "isalpha",
    "isalnum", "title", "capitalize",
}
LIST_METHODS = {"append", "extend", "pop", "insert", "index", "count", "copy", "reverse", "sort"}
DICT_METHODS = {"get", "keys", "values", "items", "copy", "pop", "setdefault", "update"}
ALL_METHODS = STR_METHODS | LIST_METHODS | DICT_METHODS

ALLOWED_NODES = (
    ast.Module, ast.FunctionDef, ast.arguments, ast.arg, ast.Return, ast.Assign,
    ast.AugAssign, ast.If, ast.For, ast.While, ast.Break, ast.Continue, ast.Pass,
    ast.Expr, ast.Delete, ast.BoolOp, ast.And, ast.Or, ast.BinOp, ast.Add, ast.Sub,
    ast.Mult, ast.Div, ast.FloorDiv, ast.Mod, ast.Pow, ast.UnaryOp, ast.Not,
    ast.USub, ast.UAdd, ast.Compare, ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt,
    ast.GtE, ast.In, ast.NotIn, ast.Is, ast.IsNot, ast.IfExp, ast.Call, ast.Name,
    ast.Load, ast.Store, ast.Del, ast.Constant, ast.List, ast.Tuple, ast.Dict,
    ast.Subscript, ast.Slice, ast.ListComp, ast.DictComp, ast.GeneratorExp,
    ast.comprehension, ast.JoinedStr, ast.FormattedValue, ast.Attribute, ast.keyword,
)


class Rejected(Exception):
    def __init__(self, code, reason):
        super().__init__(reason)
        self.code = code
        self.reason = reason


class Budget(Exception):
    def __init__(self, code, reason):
        super().__init__(reason)
        self.code = code
        self.reason = reason


class Fault(Exception):
    pass


class HostFault(Exception):
    pass


class DomainError(Exception):
    def __init__(self, error):
        super().__init__(error.get("code", "domain-error"))
        self.error = error


class Stop(Exception):
    def __init__(self, status, error):
        super().__init__(status)
        self.status = status
        self.error = error


class ReturnSignal(Exception):
    def __init__(self, value):
        super().__init__("return")
        self.value = value


class BreakSignal(Exception):
    pass


class ContinueSignal(Exception):
    pass


def bad_identifier(name):
    return not isinstance(name, str) or name.startswith("__") or name in BANNED_NAMES


# ---------------------------------------------------------------------------
# Structural admission
# ---------------------------------------------------------------------------

def check_artifact(artifact, operation):
    if not isinstance(artifact, dict):
        raise Rejected("artifact-invalid", "The artifact is not a JSON object.")
    allowed = {"schema_version", "vm_version", "classification", "operations", "python_source", "notes"}
    if set(artifact) - allowed:
        raise Rejected("artifact-invalid", "The artifact has unknown fields.")
    if artifact.get("schema_version") != ABI or artifact.get("vm_version") != VM_VERSION:
        raise Rejected("artifact-abi", "The artifact ABI is not prompt-runtime.sim-ast.v1 version 1.")
    if artifact.get("classification") != "compilable":
        raise Rejected("artifact-not-compilable", "The artifact is not classified as compilable.")
    operations = artifact.get("operations")
    source = artifact.get("python_source")
    if not isinstance(operations, dict) or not operations or not isinstance(source, str):
        raise Rejected("artifact-invalid", "The artifact needs operations and python_source.")
    if len(source.encode("utf-8")) > MAX_SOURCE_BYTES:
        raise Rejected("artifact-too-large", "The artifact source is too large.")
    if "notes" in artifact and (not isinstance(artifact["notes"], str) or len(artifact["notes"]) > 4096):
        raise Rejected("artifact-invalid", "The artifact notes are invalid.")
    for name, spec in operations.items():
        if not isinstance(spec, dict) or set(spec) != {"mode", "entry_fn"} or spec["mode"] != "ast" or \
                not isinstance(spec["entry_fn"], str) or not spec["entry_fn"].isidentifier() or \
                bad_identifier(spec["entry_fn"]) or not isinstance(name, str):
            raise Rejected("artifact-invalid", "An operation entry is invalid.")
    if operation is not None and operation not in operations:
        raise Rejected("operation-missing", "The artifact does not implement the requested operation.")
    try:
        tree = ast.parse(source, mode="exec")
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        raise Rejected("artifact-syntax", "The artifact source does not parse.")
    uses = Checker(tree).run()
    functions = {node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)}
    for spec in operations.values():
        entry = functions.get(spec["entry_fn"])
        if entry is None or len(entry.args.args) != 1:
            raise Rejected("entry-invalid", "Each entry function must exist and take exactly one input.")
    return tree, sorted(uses)


def literal_only(node):
    if isinstance(node, ast.Constant):
        return True
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        return literal_only(node.operand)
    if isinstance(node, (ast.List, ast.Tuple)):
        return all(literal_only(item) for item in node.elts)
    if isinstance(node, ast.Dict):
        return all(key is not None and literal_only(key) for key in node.keys) and \
            all(literal_only(value) for value in node.values)
    return False


class Checker:
    def __init__(self, tree):
        self.tree = tree
        self.nodes = 0
        self.uses = set()
        self.module_names = set()
        self.functions = set()

    def fail(self, reason, code="ast-rejected"):
        raise Rejected(code, reason)

    def run(self):
        if not isinstance(self.tree, ast.Module):
            self.fail("The source is not a module.")
        for node in self.tree.body:
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                self.fail("Imports are not allowed.", "ast-import")
            if isinstance(node, ast.FunctionDef):
                if bad_identifier(node.name) or node.name in BUILTIN_NAMES or node.name in CAPABILITIES:
                    self.fail("A function name is not allowed.")
                if node.name in self.functions:
                    self.fail("A function is defined twice.")
                self.functions.add(node.name)
            elif isinstance(node, ast.Assign):
                if len(node.targets) != 1 or not isinstance(node.targets[0], ast.Name) or \
                        not literal_only(node.value):
                    self.fail("Module-level statements may only bind literal constants.")
                name = node.targets[0].id
                if bad_identifier(name) or name in BUILTIN_NAMES or name in CAPABILITIES:
                    self.fail("A module constant name is not allowed.")
                self.module_names.add(name)
            else:
                self.fail("Module-level statements may only be functions and literal constants.")
        if self.module_names & self.functions:
            self.fail("A name is both a constant and a function.")
        for node in self.tree.body:
            self.walk(node, 1, self.tree)
            if isinstance(node, ast.FunctionDef):
                self.check_scope(node)
        return self.uses

    def walk(self, node, depth, parent):
        self.nodes += 1
        if self.nodes > MAX_NODES:
            self.fail("The artifact has too many syntax nodes.", "ast-too-large")
        if depth > MAX_AST_DEPTH:
            self.fail("The artifact nests too deeply.", "ast-too-deep")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            self.fail("Imports are not allowed.", "ast-import")
        if not isinstance(node, ALLOWED_NODES):
            self.fail("Syntax " + type(node).__name__ + " is not allowed.")
        method = getattr(self, "visit_" + type(node).__name__, None)
        if method is not None:
            method(node, parent)
        for child in ast.iter_child_nodes(node):
            self.walk(child, depth + 1, node)

    def visit_FunctionDef(self, node, parent):
        if not isinstance(parent, ast.Module):
            self.fail("Nested functions are not allowed.")
        args = node.args
        if node.decorator_list or node.returns is not None or args.vararg or args.kwarg or \
                args.kwonlyargs or args.posonlyargs or getattr(node, "type_params", None):
            self.fail("Function signatures may only use plain positional parameters.")
        if any(not literal_only(default) for default in args.defaults):
            self.fail("Parameter defaults must be literal constants.")

    def visit_arg(self, node, parent):
        if node.annotation is not None or bad_identifier(node.arg) or node.arg in BUILTIN_NAMES or \
                node.arg in CAPABILITIES or node.arg in self.functions:
            self.fail("A parameter name is not allowed.")

    def visit_Constant(self, node, parent):
        value = node.value
        if value is not None and not isinstance(value, (bool, int, float, str)):
            self.fail("Only None, booleans, numbers and strings are allowed as constants.")
        if isinstance(value, float) and not math.isfinite(value):
            self.fail("Non-finite numbers are not allowed.")

    def visit_Name(self, node, parent):
        if bad_identifier(node.id):
            self.fail("Name " + node.id + " is not allowed.")
        callee = isinstance(parent, ast.Call) and parent.func is node
        if node.id in CAPABILITIES or node.id in BUILTIN_NAMES or node.id in self.functions:
            if not isinstance(node.ctx, ast.Load) or not callee:
                self.fail("Functions and capabilities may only be called directly.")
            if node.id in CAPABILITIES:
                self.uses.add(node.id)

    def visit_Attribute(self, node, parent):
        if not (isinstance(parent, ast.Call) and parent.func is node) or not isinstance(node.ctx, ast.Load):
            self.fail("Attributes may only be used as allowed method calls.")
        if node.attr.startswith("_") or node.attr not in ALL_METHODS:
            self.fail("Method " + node.attr + " is not allowed.")

    def visit_Call(self, node, parent):
        if not isinstance(node.func, (ast.Name, ast.Attribute)):
            self.fail("Only named functions and allowed methods can be called.")
        if any(isinstance(arg, ast.Starred) for arg in node.args):
            self.fail("Starred arguments are not allowed.")
        for keyword in node.keywords:
            if not (isinstance(node.func, ast.Name) and node.func.id == "sorted" and keyword.arg == "reverse"):
                self.fail("Keyword arguments are not allowed.")

    def visit_Assign(self, node, parent):
        for target in node.targets:
            self.check_target(target)

    def visit_AugAssign(self, node, parent):
        if not isinstance(node.target, (ast.Name, ast.Subscript)):
            self.fail("Augmented assignment needs a name or item target.")

    def visit_Delete(self, node, parent):
        if any(not isinstance(target, ast.Subscript) for target in node.targets):
            self.fail("Only items can be deleted.")

    def visit_For(self, node, parent):
        if node.orelse:
            self.fail("for-else is not allowed.")
        self.check_target(node.target, items=False)

    def visit_While(self, node, parent):
        if node.orelse:
            self.fail("while-else is not allowed.")

    def visit_comprehension(self, node, parent):
        if node.is_async:
            self.fail("Async comprehensions are not allowed.")
        self.check_target(node.target, items=False)

    def visit_Dict(self, node, parent):
        if any(key is None for key in node.keys):
            self.fail("Dictionary unpacking is not allowed.")

    def visit_FormattedValue(self, node, parent):
        if node.conversion != -1 or node.format_spec is not None:
            self.fail("Format specifications are not allowed.")

    def visit_Compare(self, node, parent):
        left = node.left
        for op, right in zip(node.ops, node.comparators):
            if isinstance(op, (ast.Is, ast.IsNot)) and \
                    not any(isinstance(side, ast.Constant) and (side.value is None or isinstance(side.value, bool))
                            for side in (left, right)):
                self.fail("is and is not may only compare with None, True or False.")
            left = right

    def check_target(self, target, items=True):
        if isinstance(target, ast.Name):
            if bad_identifier(target.id) or target.id in BUILTIN_NAMES or target.id in CAPABILITIES or \
                    target.id in self.functions:
                self.fail("Assignment to " + target.id + " is not allowed.")
        elif isinstance(target, (ast.Tuple, ast.List)):
            for item in target.elts:
                self.check_target(item, items)
        elif isinstance(target, ast.Subscript) and items:
            pass
        else:
            self.fail("This assignment target is not allowed.")

    def check_scope(self, function):
        bound = {arg.arg for arg in function.args.args}
        for node in ast.walk(function):
            if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
                bound.add(node.id)
        known = bound | self.module_names | self.functions | BUILTIN_NAMES | set(CAPABILITIES)
        for node in ast.walk(function):
            if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load) and node.id not in known:
                self.fail("Name " + node.id + " is never defined.")


# ---------------------------------------------------------------------------
# Values
# ---------------------------------------------------------------------------

class Meter:
    """One step budget for evaluation, copies and allocation. Large values cost 1 step per 16 items."""

    def __init__(self, steps):
        self.steps = steps

    def charge(self, amount=1):
        self.steps -= amount
        if self.steps < 0:
            raise Budget("step-budget", "The artifact used its whole step budget.")


METER = Meter(DEFAULT_STEPS)


def check_size(value):
    if isinstance(value, (str, list, tuple, dict)):
        if len(value) > MAX_LEN:
            raise Budget("value-too-large", "A value grew past the size limit.")
        METER.charge(len(value) // 16)
    if isinstance(value, int) and not isinstance(value, bool) and value.bit_length() > MAX_INT_BITS:
        raise Budget("value-too-large", "An integer grew past the size limit.")
    return value


def to_json(value, depth=0):
    METER.charge()
    if depth > MAX_JSON_DEPTH:
        raise Fault("value-too-deep")
    if isinstance(value, str):
        METER.charge(len(value) // 16)
        return value
    if value is None or isinstance(value, (bool, int)):
        return value
    if isinstance(value, float):
        if not math.isfinite(value):
            raise Fault("non-finite-number")
        return value
    if isinstance(value, (list, tuple)):
        return [to_json(item, depth + 1) for item in value]
    if isinstance(value, dict):
        out = {}
        for key, item in value.items():
            if not isinstance(key, str):
                raise Fault("non-string-key")
            out[key] = to_json(item, depth + 1)
        return out
    raise Fault("value-not-json")


def copy_value(value):
    return to_json(value)


def iterable(value):
    if isinstance(value, (list, tuple, str, range)):
        return value
    if isinstance(value, dict):
        return materialize(value)
    raise Fault("not-iterable")


def materialize(value):
    """A list copy of an iterable value, bounded and charged before it is built."""
    source = value.keys() if isinstance(value, dict) else iterable(value)
    if len(source) > MAX_LEN:
        raise Budget("value-too-large", "A value grew past the size limit.")
    METER.charge(len(source))
    return list(source)


# ---------------------------------------------------------------------------
# Host mediation
# ---------------------------------------------------------------------------

class Host:
    def __init__(self, reader, writer):
        self.reader = reader
        self.writer = writer
        self.counter = 0
        self.dispatched = False
        self.view = None
        self.overlay = {}
        self.deleted = set()
        self.reads = {}
        self.writes = []

    def rpc(self, method, params):
        self.counter += 1
        ident = self.counter
        line = json.dumps({"rpc": ident, "method": method, "params": params},
                          separators=(",", ":"), allow_nan=False)
        self.writer.write(line + "\n")
        self.writer.flush()
        raw = self.reader.readline(MAX_REPLY_BYTES + 1)
        if not raw or len(raw) > MAX_REPLY_BYTES or not raw.endswith(b"\n"):
            raise HostFault("host-reply-missing")
        try:
            reply = json.loads(raw.decode("utf-8"))
        except (ValueError, UnicodeDecodeError):
            raise HostFault("host-reply-malformed")
        if not isinstance(reply, dict) or reply.get("rpc") != ident:
            raise HostFault("host-reply-malformed")
        if "refused" in reply:
            raise Stop("refused", {"code": "capability-denied",
                                   "reason": "The artifact profile does not grant the " + method + " capability."})
        if "error" in reply:
            raise Stop("unknown", {"code": "capability-failed",
                                   "reason": "The host could not complete the " + method + " capability."})
        return reply

    def world(self):
        if self.view is None:
            reply = self.rpc("world", {})
            view = reply.get("value")
            if not isinstance(view, dict) or not isinstance(view.get("transaction_id"), str) or \
                    not isinstance(view.get("view_revision"), str) or not isinstance(view.get("fields"), dict) or \
                    not isinstance(view.get("field_versions"), dict):
                raise HostFault("world-view-malformed")
            self.view = view
        return self.view

    def world_get(self, field, default=None):
        if not isinstance(field, str):
            raise Fault("world-field-type")
        view = self.world()
        if field in self.overlay:
            return copy_value(self.overlay[field])
        if field in self.deleted:
            return default
        versions = view["field_versions"]
        if field not in versions:
            raise Stop("refused", {"code": "world-field-undeclared",
                                   "reason": "The artifact read a world field that its operation does not declare."})
        self.reads[field] = versions[field]
        if field not in view["fields"]:
            return default
        return copy_value(view["fields"][field])

    def world_set(self, field, value):
        if not isinstance(field, str):
            raise Fault("world-field-type")
        self.world()
        stored = copy_value(value)
        if len(self.writes) >= MAX_WRITES:
            raise Budget("world-write-limit", "The artifact made too many world writes.")
        self.overlay[field] = stored
        self.deleted.discard(field)
        self.writes.append({"kind": "set", "field": field, "value": stored})
        return None

    def world_delete(self, field):
        if not isinstance(field, str):
            raise Fault("world-field-type")
        self.world()
        if len(self.writes) >= MAX_WRITES:
            raise Budget("world-write-limit", "The artifact made too many world writes.")
        self.overlay.pop(field, None)
        self.deleted.add(field)
        self.writes.append({"kind": "delete", "field": field})
        return None

    def dispatch(self, method, params):
        # A dependency or effect that refused or was unavailable did not run. Anything else may have.
        prior = self.dispatched
        self.dispatched = True
        try:
            reply = self.rpc(method, params)
        except Stop:
            self.dispatched = prior
            raise
        outcome = reply.get("outcome")
        statuses = {"returned", "domain-error", "unavailable", "refused", "cancelled", "unknown"}
        if not isinstance(outcome, dict) or outcome.get("status") not in statuses:
            raise HostFault("host-outcome-malformed")
        status = outcome["status"]
        if status == "returned":
            if "result" not in outcome:
                raise HostFault("host-outcome-malformed")
            return outcome["result"]
        error = outcome.get("error")
        if not isinstance(error, dict) or not isinstance(error.get("code"), str):
            raise HostFault("host-outcome-malformed")
        if status == "domain-error":
            raise DomainError(error)
        if status in ("unavailable", "refused"):
            self.dispatched = prior
        raise Stop(status, error)

    def port(self, name, args):
        if not isinstance(name, str):
            raise Fault("port-name-type")
        return self.dispatch("port", {"name": name, "args": to_json(args)})

    def call_prompt(self, path, operation, args):
        if not isinstance(path, str) or not isinstance(operation, str):
            raise Fault("call-target-type")
        return self.dispatch("call_prompt", {"path": path, "operation": operation, "args": to_json(args)})

    def clock(self):
        return self.rpc("clock", {}).get("value")

    def randomness(self):
        return self.rpc("randomness", {}).get("value")

    def world_delta(self, include_reads):
        if self.view is None or (not self.writes and not (include_reads and self.reads)):
            return None
        return {
            "transaction_id": self.view["transaction_id"],
            "view_revision": self.view["view_revision"],
            "reads": dict(self.reads) if include_reads else {},
            "writes": list(self.writes),
        }


# ---------------------------------------------------------------------------
# Interpreter
# ---------------------------------------------------------------------------

def guarded_binop(op, left, right):
    if isinstance(op, ast.Add):
        if isinstance(left, (str, list, tuple)) and isinstance(right, type(left)):
            if len(left) + len(right) > MAX_LEN:
                raise Budget("value-too-large", "A value grew past the size limit.")
        return check_size(left + right)
    if isinstance(op, ast.Sub):
        return check_size(left - right)
    if isinstance(op, ast.Mult):
        for seq, count in ((left, right), (right, left)):
            if isinstance(seq, (str, list, tuple)) and isinstance(count, int) and not isinstance(count, bool):
                if count > 0 and len(seq) * count > MAX_LEN:
                    raise Budget("value-too-large", "A value grew past the size limit.")
        if isinstance(left, int) and isinstance(right, int) and \
                left.bit_length() + right.bit_length() > MAX_INT_BITS:
            raise Budget("value-too-large", "An integer grew past the size limit.")
        return check_size(left * right)
    if isinstance(op, ast.Div):
        return left / right
    if isinstance(op, ast.FloorDiv):
        return left // right
    if isinstance(op, ast.Mod):
        if isinstance(left, str):
            raise Fault("string-formatting")
        return left % right
    if isinstance(op, ast.Pow):
        if isinstance(left, int) and isinstance(right, int) and right > 0 and \
                max(1, abs(left).bit_length()) * right > MAX_INT_BITS:
            raise Budget("value-too-large", "An integer grew past the size limit.")
        return check_size(left ** right)
    raise Fault("operator")


def compare(op, left, right):
    if isinstance(op, ast.Eq):
        return left == right
    if isinstance(op, ast.NotEq):
        return left != right
    if isinstance(op, ast.Lt):
        return left < right
    if isinstance(op, ast.LtE):
        return left <= right
    if isinstance(op, ast.Gt):
        return left > right
    if isinstance(op, ast.GtE):
        return left >= right
    if isinstance(op, ast.In):
        return left in right
    if isinstance(op, ast.NotIn):
        return left not in right
    if isinstance(op, ast.Is):
        return left is right
    if isinstance(op, ast.IsNot):
        return left is not right
    raise Fault("comparison")


class VM:
    def __init__(self, tree, host, steps):
        self.host = host
        METER.steps = steps
        self.depth = 0
        self.functions = {}
        self.constants = {}
        for node in tree.body:
            if isinstance(node, ast.FunctionDef):
                self.functions[node.name] = node
        for node in tree.body:
            if isinstance(node, ast.Assign):
                self.constants[node.targets[0].id] = self.evaluate(node.value, {})

    def tick(self):
        METER.charge()

    # statements -----------------------------------------------------------
    def call_function(self, node, args):
        params = node.args.args
        defaults = node.args.defaults
        required = len(params) - len(defaults)
        if len(args) < required or len(args) > len(params):
            raise Fault("arity")
        if self.depth >= MAX_CALL_DEPTH:
            raise Budget("recursion-limit", "The artifact nested its calls too deeply.")
        frame = {}
        for index, param in enumerate(params):
            if index < len(args):
                frame[param.arg] = args[index]
            else:
                frame[param.arg] = self.evaluate(defaults[index - required], {})
        self.depth += 1
        try:
            self.run_block(node.body, frame)
        except ReturnSignal as signal:
            return signal.value
        finally:
            self.depth -= 1
        return None

    def run_block(self, body, frame):
        for statement in body:
            self.run(statement, frame)

    def run(self, node, frame):
        self.tick()
        kind = type(node)
        if kind is ast.Return:
            raise ReturnSignal(None if node.value is None else self.evaluate(node.value, frame))
        if kind is ast.Assign:
            value = self.evaluate(node.value, frame)
            for target in node.targets:
                self.assign(target, value, frame)
            return
        if kind is ast.AugAssign:
            current = self.evaluate(self.as_load(node.target), frame)
            self.assign(node.target, guarded_binop(node.op, current, self.evaluate(node.value, frame)), frame)
            return
        if kind is ast.If:
            self.run_block(node.body if self.truth(self.evaluate(node.test, frame)) else node.orelse, frame)
            return
        if kind is ast.For:
            source = self.evaluate(node.iter, frame)
            for item in source if isinstance(source, range) else materialize(source):
                self.tick()
                self.assign(node.target, item, frame)
                try:
                    self.run_block(node.body, frame)
                except BreakSignal:
                    break
                except ContinueSignal:
                    continue
            return
        if kind is ast.While:
            while self.truth(self.evaluate(node.test, frame)):
                try:
                    self.run_block(node.body, frame)
                except BreakSignal:
                    break
                except ContinueSignal:
                    continue
            return
        if kind is ast.Break:
            raise BreakSignal()
        if kind is ast.Continue:
            raise ContinueSignal()
        if kind is ast.Pass:
            return
        if kind is ast.Expr:
            self.evaluate(node.value, frame)
            return
        if kind is ast.Delete:
            for target in node.targets:
                container = self.evaluate(target.value, frame)
                key = self.evaluate(target.slice, frame)
                if not isinstance(container, (list, dict)):
                    raise Fault("delete-target")
                del container[key]
            return
        raise Fault("statement")

    def as_load(self, target):
        if isinstance(target, ast.Name):
            return ast.Name(id=target.id, ctx=ast.Load())
        return ast.Subscript(value=target.value, slice=target.slice, ctx=ast.Load())

    def assign(self, target, value, frame):
        if isinstance(target, ast.Name):
            frame[target.id] = value
        elif isinstance(target, (ast.Tuple, ast.List)):
            items = materialize(value)
            if len(items) != len(target.elts):
                raise Fault("unpack")
            for sub, item in zip(target.elts, items):
                self.assign(sub, item, frame)
        elif isinstance(target, ast.Subscript):
            container = self.evaluate(target.value, frame)
            key = self.evaluate(target.slice, frame)
            if isinstance(container, list):
                if not isinstance(key, int) or isinstance(key, bool):
                    raise Fault("index-type")
                container[key] = value
            elif isinstance(container, dict):
                if not isinstance(key, (str, int)) or isinstance(key, bool):
                    raise Fault("key-type")
                if key not in container and len(container) >= MAX_LEN:
                    raise Budget("value-too-large", "A value grew past the size limit.")
                container[key] = value
            else:
                raise Fault("assign-target")
        else:
            raise Fault("assign-target")

    def truth(self, value):
        if value is None or isinstance(value, (bool, int, float, str, list, tuple, dict, range)):
            return bool(value)
        raise Fault("truth")

    # expressions ----------------------------------------------------------
    def evaluate(self, node, frame):
        self.tick()
        kind = type(node)
        if kind is ast.Constant:
            return node.value
        if kind is ast.Name:
            if node.id in frame:
                return frame[node.id]
            if node.id in self.constants:
                return copy_value(self.constants[node.id])
            raise Fault("unbound-name")
        if kind is ast.List:
            return check_size([self.evaluate(item, frame) for item in node.elts])
        if kind is ast.Tuple:
            return tuple(self.evaluate(item, frame) for item in node.elts)
        if kind is ast.Dict:
            out = {}
            for key, value in zip(node.keys, node.values):
                k = self.evaluate(key, frame)
                if not isinstance(k, (str, int)) or isinstance(k, bool):
                    raise Fault("key-type")
                out[k] = self.evaluate(value, frame)
            return out
        if kind is ast.BinOp:
            return guarded_binop(node.op, self.evaluate(node.left, frame), self.evaluate(node.right, frame))
        if kind is ast.UnaryOp:
            operand = self.evaluate(node.operand, frame)
            if isinstance(node.op, ast.Not):
                return not self.truth(operand)
            if isinstance(node.op, ast.USub):
                return -operand
            return +operand
        if kind is ast.BoolOp:
            value = None
            for item in node.values:
                value = self.evaluate(item, frame)
                truth = self.truth(value)
                if isinstance(node.op, ast.And) and not truth:
                    return value
                if isinstance(node.op, ast.Or) and truth:
                    return value
            return value
        if kind is ast.Compare:
            left = self.evaluate(node.left, frame)
            for op, right_node in zip(node.ops, node.comparators):
                right = self.evaluate(right_node, frame)
                if not compare(op, left, right):
                    return False
                left = right
            return True
        if kind is ast.IfExp:
            return self.evaluate(node.body if self.truth(self.evaluate(node.test, frame)) else node.orelse, frame)
        if kind is ast.Subscript:
            container = self.evaluate(node.value, frame)
            if not isinstance(container, (list, tuple, str, dict)):
                raise Fault("subscript-target")
            key = self.evaluate(node.slice, frame)
            if isinstance(key, slice) and isinstance(container, dict):
                raise Fault("slice-dict")
            return container[key]
        if kind is ast.Slice:
            parts = [None if part is None else self.evaluate(part, frame) for part in (node.lower, node.upper, node.step)]
            if any(part is not None and (not isinstance(part, int) or isinstance(part, bool)) for part in parts):
                raise Fault("slice-type")
            if parts[2] == 0:
                raise Fault("slice-step")
            return slice(*parts)
        if kind in (ast.ListComp, ast.GeneratorExp):
            out = []
            self.comprehend(node.generators, 0, frame, lambda: out.append(self.evaluate(node.elt, frame)))
            return check_size(out)
        if kind is ast.DictComp:
            out = {}

            def put():
                key = self.evaluate(node.key, frame)
                if not isinstance(key, (str, int)) or isinstance(key, bool):
                    raise Fault("key-type")
                out[key] = self.evaluate(node.value, frame)
                check_size(out)
            self.comprehend(node.generators, 0, frame, put)
            return out
        if kind is ast.JoinedStr:
            parts = []
            size = 0
            for value in node.values:
                part = value.value if isinstance(value, ast.Constant) else self.text(self.evaluate(value.value, frame))
                size += len(part)
                if size > MAX_LEN:
                    raise Budget("value-too-large", "A value grew past the size limit.")
                parts.append(part)
            return check_size("".join(parts))
        if kind is ast.Call:
            return self.call(node, frame)
        raise Fault("expression")

    def comprehend(self, generators, index, frame, emit):
        if index == len(generators):
            emit()
            return
        generator = generators[index]
        source = self.evaluate(generator.iter, frame)
        for item in source if isinstance(source, range) else materialize(source):
            self.tick()
            self.assign(generator.target, item, frame)
            if all(self.truth(self.evaluate(test, frame)) for test in generator.ifs):
                self.comprehend(generators, index + 1, frame, emit)

    def text(self, value):
        if isinstance(value, str):
            return value
        if value is None or isinstance(value, (bool, int, float)):
            return check_size(str(value))
        return check_size(json.dumps(to_json(value), separators=(",", ":"), allow_nan=False))

    def call(self, node, frame):
        if isinstance(node.func, ast.Attribute):
            receiver = self.evaluate(node.func.value, frame)
            args = [self.evaluate(arg, frame) for arg in node.args]
            return self.method(receiver, node.func.attr, args)
        name = node.func.id
        args = [self.evaluate(arg, frame) for arg in node.args]
        keywords = {keyword.arg: self.evaluate(keyword.value, frame) for keyword in node.keywords}
        if name in self.functions:
            return self.call_function(self.functions[name], args)
        if name in CAPABILITIES:
            return self.capability(name, args)
        return self.builtin(name, args, keywords)

    def capability(self, name, args):
        host = self.host
        if name == "fail":
            if not args or len(args) > 3 or not isinstance(args[0], str) or not args[0]:
                raise Fault("fail-arguments")
            error = {"code": args[0]}
            if len(args) > 1 and args[1] is not None:
                error["reason"] = self.text(args[1])[:256]
            if len(args) > 2:
                error["details"] = to_json(args[2])
            raise DomainError(error)
        if name == "world_get" and 1 <= len(args) <= 2:
            return host.world_get(*args)
        if name == "world_set" and len(args) == 2:
            return host.world_set(*args)
        if name == "world_delete" and len(args) == 1:
            return host.world_delete(*args)
        if name == "port" and len(args) == 2:
            return host.port(*args)
        if name == "call_prompt" and len(args) == 3:
            return host.call_prompt(*args)
        if name == "clock" and not args:
            return host.clock()
        if name == "randomness" and not args:
            return host.randomness()
        raise Fault("capability-arguments")

    def builtin(self, name, args, keywords):
        if name == "len" and len(args) == 1:
            return len(args[0])
        if name == "range" and 1 <= len(args) <= 3:
            if any(not isinstance(arg, int) or isinstance(arg, bool) for arg in args):
                raise Fault("range-type")
            return range(*args)
        if name in ("min", "max") and args:
            items = materialize(args[0]) if len(args) == 1 else args
            return min(items) if name == "min" else max(items)
        if name == "sum" and 1 <= len(args) <= 2:
            total = args[1] if len(args) == 2 else 0
            for item in iterable(args[0]):
                self.tick()
                total = guarded_binop(ast.Add(), total, item)
            return total
        if name == "abs" and len(args) == 1:
            return abs(args[0])
        if name == "int" and 1 <= len(args) <= 2:
            return check_size(int(*args))
        if name == "float" and len(args) == 1:
            value = float(args[0])
            if not math.isfinite(value):
                raise Fault("non-finite-number")
            return value
        if name == "str" and len(args) <= 1:
            return self.text(args[0]) if args else ""
        if name == "bool" and len(args) <= 1:
            return self.truth(args[0]) if args else False
        if name == "list" and len(args) <= 1:
            if args and isinstance(args[0], range) and len(args[0]) > MAX_LEN:
                raise Budget("value-too-large", "A value grew past the size limit.")
            return check_size(materialize(args[0])) if args else []
        if name == "dict" and len(args) <= 1:
            if not args:
                return {}
            if isinstance(args[0], dict):
                return dict(args[0])
            out = {}
            for pair in iterable(args[0]):
                items = materialize(pair)
                if len(items) != 2:
                    raise Fault("dict-pair")
                out[items[0]] = items[1]
            return check_size(out)
        if name == "sorted" and len(args) == 1 and set(keywords) <= {"reverse"}:
            items = materialize(args[0])
            METER.charge(len(items))
            return sorted(items, reverse=bool(keywords.get("reverse", False)))
        if name == "reversed" and len(args) == 1:
            return list(reversed(materialize(args[0])))
        if name == "enumerate" and 1 <= len(args) <= 2:
            start = args[1] if len(args) == 2 else 0
            return [(start + index, item) for index, item in enumerate(iterable(args[0]))]
        if name == "zip" and args:
            return check_size([tuple(group) for group in zip(*[materialize(arg) for arg in args])])
        if name in ("any", "all") and len(args) == 1:
            want = name == "any"
            for item in iterable(args[0]):
                self.tick()
                if self.truth(item) == want:
                    return want
            return not want
        if name == "round" and 1 <= len(args) <= 2:
            if len(args) == 2 and (not isinstance(args[1], int) or isinstance(args[1], bool) or abs(args[1]) > 400):
                raise Fault("round-digits")
            return round(*args)
        raise Fault("builtin-arguments")

    def method(self, receiver, name, args):
        self.tick()
        if isinstance(receiver, str) and name in STR_METHODS:
            METER.charge(len(receiver) // 16)
            if name == "join":
                items = materialize(args[0]) if len(args) == 1 else None
                if items is None or any(not isinstance(item, str) for item in items):
                    raise Fault("join-arguments")
                if sum(len(item) for item in items) + len(receiver) * max(0, len(items) - 1) > MAX_LEN:
                    raise Budget("value-too-large", "A value grew past the size limit.")
                return receiver.join(items)
            if name == "replace":
                if len(args) != 2 or not all(isinstance(arg, str) for arg in args):
                    raise Fault("replace-arguments")
                old, new = args
                count = len(receiver) + 1 if old == "" else receiver.count(old)
                if len(receiver) + count * max(0, len(new) - len(old)) > MAX_LEN:
                    raise Budget("value-too-large", "A value grew past the size limit.")
                return receiver.replace(old, new)
            if any(not isinstance(arg, (str, int)) or isinstance(arg, bool) for arg in args if arg is not None):
                raise Fault("method-arguments")
            return check_size(getattr(receiver, name)(*args))
        if isinstance(receiver, list) and name in LIST_METHODS:
            if name in ("append", "insert") and len(receiver) + 1 > MAX_LEN:
                raise Budget("value-too-large", "A value grew past the size limit.")
            if name == "extend":
                if len(args) != 1:
                    raise Fault("method-arguments")
                items = materialize(args[0])
                if len(receiver) + len(items) > MAX_LEN:
                    raise Budget("value-too-large", "A value grew past the size limit.")
                receiver.extend(items)
                return None
            if name == "sort":
                if args:
                    raise Fault("method-arguments")
                METER.charge(len(receiver))
            return getattr(receiver, name)(*args)
        if isinstance(receiver, dict) and name in DICT_METHODS:
            if name == "keys":
                return list(receiver.keys())
            if name == "values":
                return list(receiver.values())
            if name == "items":
                return [(key, value) for key, value in receiver.items()]
            if name == "update":
                if len(args) != 1 or not isinstance(args[0], dict):
                    raise Fault("method-arguments")
                receiver.update(args[0])
                check_size(receiver)
                return None
            return getattr(receiver, name)(*args)
        raise Fault("method-receiver")


# ---------------------------------------------------------------------------
# Process boundary
# ---------------------------------------------------------------------------

def apply_limits(limits):
    try:
        import resource
    except ImportError:
        return
    cpu = max(1, int(limits.get("cpu_seconds", 5)))

    def lower(kind, value):
        try:
            soft, hard = resource.getrlimit(kind)
            ceiling = value if hard == resource.RLIM_INFINITY else min(value, hard)
            resource.setrlimit(kind, (ceiling, ceiling))
        except (ValueError, OSError):
            pass

    lower(resource.RLIMIT_CPU, cpu)
    lower(resource.RLIMIT_FSIZE, 0)
    if hasattr(resource, "RLIMIT_NPROC"):
        lower(resource.RLIMIT_NPROC, 0)
    memory = limits.get("memory_bytes")
    if isinstance(memory, int) and memory > 0 and sys.platform.startswith("linux"):
        try:
            with open("/proc/self/statm", "rb") as handle:
                pages = int(handle.read().split()[0])
            import os
            baseline = pages * os.sysconf("SC_PAGE_SIZE")
            lower(resource.RLIMIT_AS, baseline + memory)
        except (OSError, ValueError, IndexError):
            pass


def emit(writer, payload):
    writer.write(json.dumps(payload, separators=(",", ":"), allow_nan=False) + "\n")
    writer.flush()


def fault(status, code, reason):
    return {"status": status, "error": {"code": code, "reason": reason}}


def read_request(reader):
    raw = reader.readline(MAX_REQUEST_BYTES + 1)
    if not raw or len(raw) > MAX_REQUEST_BYTES:
        return None
    try:
        request = json.loads(raw.decode("utf-8"))
    except (ValueError, UnicodeDecodeError):
        return None
    return request if isinstance(request, dict) else None


def execute(request, reader, writer):
    limits = request.get("limits") if isinstance(request.get("limits"), dict) else {}
    apply_limits(limits)
    output_bytes = limits.get("output_bytes", DEFAULT_OUTPUT_BYTES)
    steps = limits.get("steps", DEFAULT_STEPS)
    if not isinstance(output_bytes, int) or output_bytes < 1:
        output_bytes = DEFAULT_OUTPUT_BYTES
    if not isinstance(steps, int) or steps < 1:
        steps = DEFAULT_STEPS
    operation = request.get("operation")
    if not isinstance(operation, str):
        return fault("refused", "operation-missing", "The request does not name an operation.")
    try:
        tree, _ = check_artifact(request.get("artifact"), operation)
    except Rejected as error:
        return fault("refused", error.code, error.reason)
    host = Host(reader, writer)
    entry = request["artifact"]["operations"][operation]["entry_fn"]
    try:
        vm = VM(tree, host, steps)
        value = vm.call_function(vm.functions[entry], [request.get("input")])
        outcome = {"status": "returned", "result": to_json(value)}
        delta = host.world_delta(include_reads=True)
    except DomainError as error:
        outcome = {"status": "domain-error", "error": to_json(error.error)}
        delta = host.world_delta(include_reads=False)
    except Stop as stop:
        # After a dispatch that may have had an effect, no stop status can promise "nothing happened".
        return {"status": "unknown" if host.dispatched else stop.status, "error": to_json(stop.error)}
    except Budget as error:
        return fault("unknown", error.code, error.reason)
    except HostFault:
        return fault("unknown", "host-reply-malformed", "The host reply was missing or malformed.")
    except (RecursionError, MemoryError):
        return fault("unknown", "resource-limit", "The artifact exceeded a resource limit.")
    except (Fault, TypeError, ValueError, KeyError, IndexError, ZeroDivisionError, OverflowError,
            AttributeError, ReturnSignal, BreakSignal, ContinueSignal):
        status = "unknown" if host.dispatched else "unavailable"
        return fault(status, "artifact-fault", "The artifact failed while it ran.")
    if delta is not None:
        outcome["world_delta"] = delta
    try:
        text = json.dumps(outcome, separators=(",", ":"), allow_nan=False)
    except (ValueError, TypeError):
        return fault("unknown", "result-not-json", "The artifact result is not JSON.")
    if len(text.encode("utf-8")) > output_bytes:
        return fault("unknown", "output-limit", "The artifact result is larger than the output limit.")
    return outcome


def main():
    sys.setrecursionlimit(10_000)
    mode = sys.argv[1] if len(sys.argv) == 2 else ""
    reader = sys.stdin.buffer
    writer = sys.stdout
    request = read_request(reader)
    if mode == "--validate":
        if request is None:
            emit(writer, {"ok": False, "code": "request-invalid", "reason": "The request line is invalid."})
            return 0
        apply_limits({"cpu_seconds": 5})
        try:
            _, uses = check_artifact(request.get("artifact"), request.get("operation"))
        except Rejected as error:
            emit(writer, {"ok": False, "code": error.code, "reason": error.reason})
            return 0
        except (RecursionError, MemoryError):
            emit(writer, {"ok": False, "code": "ast-too-deep", "reason": "The artifact nests too deeply."})
            return 0
        emit(writer, {"ok": True, "uses": uses})
        return 0
    if mode == "--execute":
        if request is None:
            emit(writer, {"done": fault("unavailable", "request-invalid", "The request line is invalid.")})
            return 0
        emit(writer, {"done": execute(request, reader, writer)})
        return 0
    sys.stderr.write("usage: sim-ast-vm.py --validate|--execute\n")
    return 2


if __name__ == "__main__":
    sys.exit(main())
