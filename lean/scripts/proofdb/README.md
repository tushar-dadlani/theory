# The proof database

A SQLite index of every constant in the compiled library and its import closure (Lean core, mathlib, and the
TDLean towers), with the dependency graph, the axiom set of every constant, and a tree hash that changes
exactly when something below a constant changes. It exists to make audits fast and repeatable
(`docs/audit_plan.md`).

**It is derived data, never a source of trust.** The Lean kernel is the only judge. The database is checked
against the kernel's own axiom messages (the `#print axioms` checks in `TDLean/Audit`) every time it is built.

## Build

From `lean/`, after a full build (the extractor reads `.lake/build`):

```sh
find TDLean -name '*.lean' | sed 's|\.lean$||; s|/|.|g' | sort > /tmp/src.txt
(cd .lake/build/lib/lean && find TDLean -name '*.olean' | sed 's|\.olean$||; s|/|.|g' | sort) > /tmp/built.txt
comm -12 /tmp/src.txt /tmp/built.txt > /tmp/roots.txt          # source modules that are built
python3 scripts/proofdb/extract_all.py /tmp/roots.txt /tmp/proofdb.tsv
python3 scripts/proofdb/build_db.py /tmp/proofdb.tsv .lake/proofdb/proofdb.sqlite
```

The database lives in `.lake/proofdb/` (ignored by git, next to the build it is derived from). On
2026-11-15: 11,682 modules, about 1.7 million constants and 38 million edges; extraction about 63 minutes in
20 batches (the 64-bit structural hash walks every term), loading about 4 minutes at 4.7 GB peak, 2.2 GB on
disk.

`extract_all.py` walks the import closure and runs `Extract.lean` once per batch of about 3 GB of `.olean`
data, each process under an 8 GB address-space limit: the library's `.olean` files total about 26 GB, and the
memory regions of one batch are returned when its process ends. `Extract.lean` reads the `.olean` files one at a
time, without loading an environment. For modules compiled
with Lean's module system (Lean core) it reads the `.olean.private` part, where the theorem bodies are; the
public `.olean` exports theorems without bodies, and reading only that would turn every theorem into an
"axiom". The regions are not freed: freeing one while objects from it were still referenced crashed.

## What is in it

| table | contents |
|---|---|
| `meta` | commit, build time, counts, and the validation result |
| `modules` | module, tower (Constructive, PureReal, Factor, Audit, other TDLean areas, Mathlib, core), generated flag |
| `imports` | module → imported module |
| `decls` | name, kind, module, tower, statement hash, body hash, axiom set (text and bit mask), tree hash |
| `edges` | `src` uses `dst` |
| `guards` | each axiom check of the audit files: expected footprint, computed footprint, agreement |
| `claims` | identifiers cited in `docs/rh_status.md` and what they resolve to |

**Edges** are exactly the constants that Lean's `CollectAxioms.collect` (behind `#print axioms`) visits:
statement and body for theorems, definitions and opaque constants; statement only for axioms, constructors and
recursors; statement and constructors for inductive types; nothing for the quotient primitives. So the computed
axiom set of a constant is what `#print axioms` would print.

**Axiom sets and tree hashes** are computed once per strongly connected component (inductive types and their
constructors refer to each other), children before parents. The tree hash is SHA-256 over the component's own
data (names, kinds, statement and body hashes) and the tree hashes of everything it uses. Statement and body
hashes are 64-bit structural hashes computed by the extractor (`fullHash` in `Extract.lean`): constants by
their 64-bit name hash, numerals by all their digits, bound-variable names and metadata ignored. Lean's own
`Expr.hash` is not used: it is a 32-bit value and reduces numerals mod `2^64`, and both caused collisions
between different statements (found on 2026-11-15: 47 different `strip_tiles10_*` statements with one hash,
and 22 colliding groups among the duplicates, found by the stage E audit). The hashes detect change; they are
not a security device.

## Queries

`python3 scripts/proofdb/proofdb.py DB <command>`: `summary`, `axioms NAME`, `uses NAME [DEPTH]`,
`usedby NAME [DEPTH]`, `guards`, `dupes [TOWER]`, `unreachable`, `diff OLDDB`. Or plain SQL, for example

```sql
-- every Constructive declaration whose axioms include Classical.choice (expected: none)
SELECT name FROM decls WHERE tower = 'Constructive' AND axioms LIKE '%Classical.choice%';
```

## Validation

`build_db.py` compares every axiom check of the audit files with the computed axiom set and stores the result
(`meta.guards_ok`, `guards_mismatch`, `guards_absent`). A disagreement means a bug in the database, or an audit
file that the build did not check; either must be investigated before the database is used.
