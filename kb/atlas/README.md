# The atlas of mathematics

The atlas is the map that 10 min math teaches from. It is organised by what a learner needs, not by what
the Lean library happens to contain. The library, and mathlib, are where a small idea gets its
kernel-checked anchor when one exists.

Three levels:

| Level | Count | Where | Example |
|---|---|---|---|
| Area | 7 | `areas.json` | Number |
| Big idea | about 50 | `areas.json` | Divisibility |
| Small idea | a few hundred | `ideas/<area>.json` | Division with remainder |

**The small idea is what gets taught and reviewed.** One issue introduces one or two. Each comes back
later as a warm-up question, on a widening schedule (spaced repetition through the publishing calendar).
That is why every small idea carries several retrieval prompts with different surfaces.

## Small idea schema (`ideas/<area>.json`)

```json
{
  "area": "number",
  "imports": ["Mathlib.Data.Nat.Prime.Infinite"],
  "ideas": [
    {
      "id": "number.divisibility.remainder",
      "big": "divisibility",
      "name": "Division with remainder",
      "kind": "fact",
      "level": 1,
      "idea": "Any whole number can be divided by a positive number to give a quotient and a remainder smaller than the divisor.",
      "needs": ["number.operations.multiplication"],
      "example": "17 = 3 × 5 + 2: quotient 3, remainder 2.",
      "prompts": [
        { "q": "What is the remainder when 23 is divided by 4?", "a": "3, because 23 = 5 × 4 + 3.", "checks": [{ "expression": "23 % 4", "expected": "3" }] }
      ],
      "anchors": [
        { "decl": "TDLean.Core.Division.divide_spec", "from": "td" },
        { "decl": "Nat.div_add_mod", "from": "mathlib" }
      ]
    }
  ]
}
```

- `id` is `<area>.<big>.<slug>`. `big` must be a big idea of that area.
- `kind`: `definition` (what a word means), `fact` (something true), `method` (a way of doing something).
- `level`: 1 needs only arithmetic, 2 needs a few earlier ideas, 3 is advanced.
- `idea`: one or two plain sentences, the thing to remember. No symbols a beginner cannot read.
- `needs`: small ideas that must come first; may cross areas. Must not form a cycle.
- `prompts`: at least two retrieval questions with answers, with different surfaces (different numbers,
  a different setting, a why question). They ask the reader to recall or use the idea, never to
  re-read it. Any number in an answer that can be computed should have a `checks` entry (integer
  arithmetic, see `kb/tools/lib/evaluate.mjs`).
- `anchors`: Lean declarations that state the idea. `td` anchors must be kernel-checked in
  `mcp/index.json`; `mathlib` anchors must compile under the file's `imports`. Leave empty rather than
  stretch: a weak anchor is worse than none.

## Checking

```
node kb/tools/atlas.mjs check            # schema, ids, needs (acyclic), prompt checks, anchors
node kb/tools/atlas.mjs check --no-lean  # skip compiling mathlib anchors
node kb/tools/atlas.mjs map              # write MAP.md: every area, big idea and small idea, with coverage
```
