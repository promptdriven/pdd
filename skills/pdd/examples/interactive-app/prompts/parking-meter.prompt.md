# Parking meter

`parking-meter` lets a driver add parking time in 15-minute steps and see the fee. Overcharging or exceeding the street limit causes unfair tickets.

**In short**
- Starts when a driver opens the meter screen.
- Adds `15` min for `50` cents per tap, up to `120` min.
- At `120` min, `+15 min` shows `Max time reached` and changes nothing.

## Appearance

Fidelity: Relational

![Ready meter](views/ready__panel.ui.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Controls

| Control | Tag#id | Takes | Returns | Calls |
|---|---|---|---|---|
| +15 min | `button#add-15` | `click` | `state.minutes`, `state.cents`, `state.notice` | — |
| Clear | `button#clear` | `click` | `state.minutes`, `state.cents`, `state.notice` | — |

Display-only: time `span#time`, fee `span#fee`, notice `p#notice`.

## Screen state

| Field | First value | What the person sees |
|---|---|---|
| `state.minutes` | `0` | `0 min` |
| `state.cents` | `0` | `$0.00` |
| `state.notice` | `"Ready"` | `Ready` |

</details>

## Adding parking time

Nadia opens the meter (`0 min`, `$0.00`, `Ready`), taps **+15 min** twice (`30 min`, `$1.00`), then taps **Clear** (`0 min`, `$0.00`, `Ready`).

**Every tap adds 15 minutes and 50 cents, never exceeding 120 minutes.**

- First open shows `0 min`, `$0.00`, `Ready`, and active **+15 min** and **Clear** buttons.
- **+15 min** below `120` adds `15` minutes and `50` cents (`$0.50`/step) and sets notice to `Ready`.
- **+15 min** at `120` keeps `120 min` and `$4.00` and shows `Max time reached`.
- **Clear** always resets to `0 min`, `$0.00`, and `Ready`.
