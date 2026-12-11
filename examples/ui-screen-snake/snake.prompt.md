# Snake

A one-player Snake game on a 10 by 10 board where the snake moves one cell each second and the player steers it to food.

An accidental reverse turn would crash the snake into itself on the next second, and random food spots would make runs hard to repeat. Clear turn rules and fixed food placement keep every round fair and predictable.

**In short**
- Starts when the player opens the board and taps `Start`.
- Limits: 10 by 10 board, 1 step every `1000ms`, and 1 point added for each piece of food eaten.
- When it fails: hitting a wall or the snake's own body stops the snake in place and shows `Game over`.

## Appearance

Fidelity: Relational

![Snake board](views/ready__board.ui.svg)

![Inputs, outputs and dependencies of ui-screen-snake/snake](snake.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Controls

| Control | Tag#id | Takes | Returns | Calls |
|---|---|---|---|---|
| Start | `button#start` | `click` | `state.status`, `state.snake`, `state.direction`, `state.food`, `state.score`, `state.running`, `state.run_generation` | — |
| Pause | `button#pause` | `click`, key `p` | `state.status`, `state.running`, `state.run_generation` | — |
| Up | `button#up` | `click`, key `ArrowUp` | `state.direction` | — |
| Down | `button#down` | `click`, key `ArrowDown` | `state.direction` | — |
| Left | `button#left` | `click`, key `ArrowLeft` | `state.direction` | — |
| Right | `button#right` | `click`, key `ArrowRight` | `state.direction` | — |
| Timer | — | `tick` | `state.snake`, `state.food`, `state.score`, `state.status`, `state.running` | — |

Each button carries its action name as `value` (`start`, `pause`, `up`, `down`, `left`, `right`). Handlers read `event.value` and fall back to `event.target` when `value` is `null`.

Display-only: score `span#score`, status `span#status`.

## Screen state

| Field | First value | What the person sees |
|---|---|---|
| `state.status` | `"ready"` | `Ready`, `Playing`, `Paused`, `Game over` or `You win` in the status badge |
| `state.snake` | `[{ row: 5, col: 4 }, { row: 5, col: 3 }, { row: 5, col: 2 }]` | dark green head and green body cells on the board |
| `state.direction` | `"right"` | the heading (`"up"`, `"down"`, `"left"` or `"right"`) for the next step |
| `state.food` | `{ row: 5, col: 7 }` | one red dot on the board, or no dot when `null` |
| `state.score` | `0` | the whole number next to `Score` |
| `state.running` | `false` | `true` while the timer runs |
| `state.run_generation` | `0` | goes up by 1 each time the timer starts or resumes |

</details>

## Maya plays one round

Maya opens the game and sees `Ready` with a score of `0`. Her 3-cell snake sits in row 5 facing right. The red food dot waits three cells ahead at row 5 column 7. She taps `Start`, and the badge changes to `Playing`. After 3 seconds the snake's head reaches row 5 column 7 and eats the food. The snake grows to 4 cells, the score becomes `1`, and new food appears at row 0 column 0. Maya presses `ArrowUp` to steer toward the top row. She taps `Pause` when she steps away.

## What the player sees

The top bar shows the title `Snake`, the label `Score` next to the current number, and a status badge. Below the top bar sits a 10 by 10 grid of square cells, numbered row 0 to 9 from top to bottom and column 0 to 9 from left to right. The snake's body is green, its head is dark green, and the food is a red dot.

Under the board sit `Start` and `Pause`. Underneath them sit the four arrow buttons `Up`, `Down`, `Left` and `Right` in a cross.

| Moment | Status badge | Pause button | Timer |
|---|---|---|---|
| First open | `Ready` | `Pause` | stopped |
| Playing | `Playing` | `Pause` | running |
| Paused | `Paused` | `Resume` | stopped |
| Hit wall or body | `Game over` | `Pause` | stopped |
| Board full | `You win` | `Pause` | stopped |

At first open the snake sits in row 5, with its head in column 4 and body in columns 3 and 2. It faces right, the food sits at row 5 column 7, and the score is `0`. **The status badge always shows one of five plain labels: `Ready`, `Playing`, `Paused`, `Game over` or `You win`.**

## Starting, pausing and steering

Tapping `Start` resets the game to the first-open layout. It changes the badge to `Playing` and starts the timer.

Tapping `Pause` or pressing `p` switches between playing and paused. While playing it stops the timer, changes the badge to `Paused`, and changes the button label to `Resume`. While paused it restarts the timer, changes the badge to `Playing`, and changes the button label back to `Pause`. In `Ready`, `Game over` and `You win`, it does nothing.

Tapping `Up`, `Down`, `Left` or `Right` sets the heading for the next step. Pressing `ArrowUp`, `ArrowDown`, `ArrowLeft` or `ArrowRight` does the same. **The game ignores all turns unless the badge reads `Playing`, and it ignores any turn that aims the head straight back into the second cell of the snake.**

For example: the snake moves right with its head at row 5 column 4 and its second cell at row 5 column 3. Pressing `ArrowLeft` changes nothing. Pressing `ArrowUp` turns the snake upward for the next second.

## Moving each second

timer: 1000ms

While the timer runs, each second moves the head one cell in the current heading.

- Wall or body hit: if the next cell is off the 10 by 10 board or holds another body cell, the badge becomes `Game over` and the timer stops. The snake stays where it is. The current tail cell counts as empty because the tail leaves it on the same tick.
- Eating food: if the next cell holds the food, the snake grows by 1 cell and the score rises by `1`. New food then appears in the first empty cell. If no empty cell remains anywhere on the board, the food disappears, the badge becomes `You win`, and the timer stops.
- Open cell: otherwise, the head moves into the next cell and the tail cell becomes empty.

**New food always appears in the first empty cell found by scanning rows from 0 to 9 and each row from column 0 to 9.**

For example: the snake eats the starting food at row 5 column 7 while row 0 is empty. The score becomes `1` and the next food dot appears at row 0 column 0.
