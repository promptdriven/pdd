# Text fingerprint

Computes the lowercase hexadecimal SHA-256 digest of a text string through a supplied hashing port.

Even one added newline, stripped space, or extra quote changes a SHA-256 digest completely. Keeping the input bytes exact ensures two machines always get the same fingerprint for the same text.

**In short**
- Starts when a caller asks for the fingerprint of a text string.
- Limits: 1 hashing call per request, returning a 64-character lowercase hexadecimal SHA-256 digest.
- When it fails: any unintended change to the text changes the digest, so input bytes are passed through untouched.

![Inputs, outputs and dependencies of fakes/hash](hash.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Calls |
|---|---|---|---|
| `fingerprint` | `{ text: text }` | `{ value: text }` | `compute.hash_utf8` |

Module file: `hash.mjs` exports `fingerprint(compute, text)`.

## External ports

- `compute.hash_utf8` takes `{ text: text }` and returns `{ value: text }`.

</details>

## Maya fingerprints a string

Maya wants to confirm that a short string hashes identically everywhere. She passes `abc` to the fingerprinter. The fingerprinter sends `abc` once to the supplied hashing port without adding a newline or wrapping it in quotes. She gets back `ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad`.

## Hashing exact UTF-8 bytes

### `fingerprint`

A caller supplies `text` and gets back `{ value }`, its 64-character lowercase hexadecimal SHA-256 digest. The operation calls `compute.hash_utf8` once with `{ text }` unchanged.

**The text is hashed as exact UTF-8 bytes with no trimming, newline insertion, or JSON serialization.** The returned digest is always lowercase hexadecimal.

For example: passing `{ text: "abc" }` calls `compute.hash_utf8` once with `{ text: "abc" }` and returns `{ value: "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" }`.
