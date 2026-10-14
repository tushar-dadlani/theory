# Communication lower bounds -- the cost you cannot escape

Data movement, not arithmetic, bounds real matrix multiplication and inference. This
directory states that cost as theorems:

    time ≥ (words that must move) × (bits per word) / (channel bandwidth)

The first factor is combinatorics and is proved here. The last is physics: a chip
parameter (and Shannon capacity caps it), not formalised.

| File | Contents |
|---|---|
| `LoomisWhitney.lean` | **Discrete Loomis–Whitney in 3D:** for any finite set V of triples, `|V|² ≤ |π_A V|·|π_B V|·|π_C V|` (`loomis_whitney`). No finiteness assumptions on the index types. Not in mathlib. |
| `HongKung.lean` | The **two-level I/O model** (fast memory of M words; `load` costs 1, `evict` is free, `mul i j l` needs A i j, B j l, C i l resident); `Schedule.Valid`, `Schedule.Classical`; `mem_subset` (words only enter by loads); `card_segProducts_le` (a segment of M loads does ≤ √(8M³) products); **`hong_kung`**: `n·m·p ≤ (loads/M + 1)·⌊√(8M³)⌋`; **`hong_kung_real`**: `loads ≥ n·m·p/(2√2·√M) − M`; `tinySchedule_valid/classical` (the hypotheses are satisfiable) |

All headline theorems depend only on `propext, Classical.choice, Quot.sound`.

## What the model covers -- and what it does not

* **Covered:** algorithms that perform all n·m·p products, each with its C accumulator in
  fast memory (the Hong–Kung class). Cost counts loads only, so the bound is a lower bound
  on loads + stores.
* **Modelling choice:** C entries enter fast memory by a load. A real algorithm may create
  them (initialised to 0) for free, so its cost is at least this model's minus n·p.
* **Not covered:** Strassen-like algorithms (they skip products), recomputation-based
  algorithms, and any algorithm outside the class. A communication lower bound for *every*
  algorithm is open, like lower bounds on ω.

## Next

* A multi-level chip model: (capacity, bandwidth) per level from a real GPU's
  specification -- data, not theorems -- giving `time ≥ IO(n, M_level)·w / B_level`.
* The Ballard–Demmel–Holtz–Schwartz bound for recursive bilinear algorithms,
  Ω((n/√M)^{log_k r}·M), which ties the communication exponent to `Omega/`.
* Matrix–vector (decode): every weight must be read -- n·m words -- the trivial but
  binding bound for token-by-token inference.
