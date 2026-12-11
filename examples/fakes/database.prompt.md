# Book lookup

Looks up a book's title by its number through a supplied database connection.

A lookup must never open a real database on the machine or change the books stored there. Otherwise a routine check can touch live data or break when no database server is running.

**In short**
- Starts when a caller asks for a book by its whole-number id.
- Limits: 1 read query per call, with 1 integer parameter (`id`) and 0 writes.
- When it fails: if no book matches that number, the caller gets an empty list of rows and the stored books stay unchanged.

![Inputs, outputs and dependencies of fakes/database](database.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Calls |
|---|---|---|---|
| `findBook` | `{ id: integer }` | `{ rows: { title: text }[] }` | `db.find` |

Module file: `database.mjs` exports `findBook(db, id)`.

## External ports

- `db.find` takes `{ id: integer }` and returns `{ rows }`, where each row is `{ title: text }`.

</details>

## Maya checks one book

Maya wants the title of book `1` from the catalog. Her seeded catalog holds book `1` titled `Dune`. She asks for book `1` through the supplied connection. The lookup asks the connection once and gets back one row with `Dune`. Book `1` stays untouched in the catalog.

## Looking up a title

### `findBook`

A caller asks for the book titles matching one whole-number `id`. The lookup runs `SELECT title FROM books WHERE id = :id` with integer `id` as the only SQL parameter. It returns `{ rows }` in the same order the query gives back, where each row holds `{ title }`.

**Every lookup calls the supplied connection once and never writes to the database.** It never opens a host database of its own. Stored rows in `books` stay unchanged after every call.

For example: the catalog holds `{ id: 1, title: "Dune" }`. When Maya looks up `1`, she gets `{ rows: [{ title: "Dune" }] }` and the stored row stays `{ id: 1, title: "Dune" }`. When she looks up `99`, she gets `{ rows: [] }`.
