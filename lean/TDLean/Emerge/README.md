# TDLean/Emerge — counting and order from minimal structure

Hypothesis (user, 2026-10-23): counting is an invariant of distinguishable repetition; ordering arises from
preserved succession; find the minimum structure for both, without assuming arithmetic. Guards:
`TDLean/Audit/EmergeWave1.lean`. Choice-free; S1 and S2 use no axioms at all.

| File | Obligation | Statement |
|---|---|---|
| `Succ` | S1, S3 (order) | A start `o`, a step `s`; order = reachability (`Reach`, inductive). With `Inj` (succession preserved), `NoRet` (never back to the start), `Gen` (everything reached): `le_antisymm`, `le_total`, `covering`, `lt_succ` — a linear order with immediate successors; `nat_reach_iff`. Each condition needed: `cycle_not_antisymm` (no `NoRet`), `split_not_total` (no `Gen`), `sat_not_inj`/`sat_stalls` (no `Inj`). |
| `Count` | S2, S3 (counting) | `cnt`: one step per copy. `count_invariant`: distinguishable repetitions (decidable equality, no repeats) with the same members have the same count; `count_mono`: inclusion gives order of counts; `count_faithful`: with `Inj`, `NoRet`, equal counts mean equal lengths. Needed: `dup_breaks` (undistinguished copies), `unit_count` (no distinction: at most one copy), `sat_collapse` (succession not preserved: 2 and 3 copies collide). |
| `Symbols` | S4 | One symbol: `unary_no_delimit` (a prefix-free code has at most one word), `unary_comm`/`unary_order_lost` (order of items lost). Two symbols: `code_prefix_free`, `encSeq_inj`, `order_preserved`; nesting `enc_prefix_free`, `enc_inj` (binary trees). Two symbols suffice for counting, delimitation, order and nesting. |

Not claimed: that three symbols are necessary — in the alphabet-size reading two suffice; a third appears only if
the blank (end of word) is counted. Decidability of the order is not proved (it needs a search bound).
