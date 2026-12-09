# Snake

A one-player Snake game on a 10 by 10 board. The snake moves one cell each second. The player steers it to the food.

## Appearance

Fidelity: Relational. The drawing shows the ready state at 360 by 608. Its values are examples.

![Snake board, ready to start](views/ready__board.ui.svg)

## Domain decisions

- The board has 10 rows and 10 columns. Row 0 is at the top. Column 0 is at the left.
- The state has these fields:
  - `status`: "ready", "playing", "paused", "over" or "won".
  - `snake`: a list of cells, head first. Each cell has a `row` and a `col`.
  - `direction`: "up", "down", "left" or "right".
  - `food`: one cell, or nothing when the board is full.
  - `score`: a whole number.
  - `running`: true only while the snake moves.
  - `run_generation`: a whole number that starts at 0.
- At first open, `status` is "ready". The snake is in row 5, with the head in column 4 and the body in columns 3 and 2. `direction` is "right". The food is in row 5, column 7. `score` is 0. `running` is false.
- New food goes in the first empty cell. Scan the rows from top to bottom, and each row from left to right.

## Controls

- Start (button, id `start`): reset the game to the first-open state. Then set `status` to "playing", set `running` to true and add 1 to `run_generation`.
- Pause (button, id `pause`, or the `p` key): while playing, set `status` to "paused" and `running` to false. While paused, set `status` to "playing", set `running` to true and add 1 to `run_generation`. At other times, do nothing.
- Up, Down, Left and Right (buttons with ids `up`, `down`, `left` and `right`, or the keys `ArrowUp`, `ArrowDown`, `ArrowLeft` and `ArrowRight`): set `direction`. Ignore a turn that points the head back into the second cell of the snake. Ignore all turns unless `status` is "playing".

## Movement

timer: 1000ms

On each tick, the head moves one cell in `direction`:

- If the head leaves the board or hits the body, set `status` to "over" and `running` to false. The snake does not move. The tail cell counts as empty, because the tail moves away on the same tick.
- If the head reaches the food, the snake grows by one cell, `score` goes up by 1 and new food appears. If no cell is empty, set `status` to "won" and `running` to false.
- Otherwise, the head moves forward and the tail cell becomes empty.

## Screen

- A top bar shows the title "Snake", the label "Score" with the number in a span with id `score`, and the status word in a span with id `status`: "Ready", "Playing", "Paused", "Game over" or "You win".
- The board is under the top bar: 10 by 10 square cells. The body is green, the head is dark green and the food is a red dot.
- The Start and Pause buttons are under the board. The Pause button reads "Resume" while paused. The four arrow buttons form a cross under them.
