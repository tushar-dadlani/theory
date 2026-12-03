# Exploration scripts: Birch sums of y² = x³ − n²x

These scripts tabulate invariants, mine exact implications with formal concept analysis, and propose
targets for the Lean provers. Findings and their status are recorded in `docs/patterns.md`.

| script | what it does | typical run |
|---|---|---|
| `arith.py` | Birch sum `S(n)` (same κ recursion as Lean `K41.S` / `KN.SN`), Tunnell counts, Monsky Selmer rank, Iskra test | library |
| `table.py` | object/attribute table: all odd squarefree `n < N` + products of primes ≡ 3 (mod 8) below `M` | `python3 table.py 6000 120000 fca.json` (≈ 7 min; add a 4th argument E for even n = 2m, m < E) |
| `fca.py` | exact implications with minimal premises (≤ 2 attributes) | `python3 fca.py fca.json` |
| `classes.py` | class sums by Legendre vector; the pq reduction | `python3 classes.py` (≈ 1 min) |
| `discover.py` | discovery loop: fit the simplest exact formula on `n < split`, **reject unless it holds on all held-out** `split ≤ n < limit`, then **novelty** (OEIS lookup with `--oeis`, a literature field for hand-checking); also multiplicativity candidates | `python3 discover.py 1500 500 --oeis` (≈ 20 s; writes `discover_report.json` to the cwd) |
| `discover2.py` | round 2: ~560 generated multiplicative features (Dirichlet convolutions of primitives), richer κ targets (twists, moments, squares, Fricke products), odd and odd-squarefree domains, degeneracy flag | `python3 discover2.py 1000 400 --oeis` (≈ 3 min; writes `discover2_report.json` to the cwd) |
| `discover3.py` | round 3: 100 generated diagonal ternary-form theta counts; linear, `c·r_Q²` and Tunnell-shaped quadratic candidates behind a square-class prefilter; odd squarefree `n` by class mod 8 | `python3 discover3.py 900 350 --oeis` (≈ 30 s; writes `discover3_report.json` to the cwd) |
| `sha2.py` | the 2-adic excess `v₂(S_n) − 2k` (≈ `v₂|Ш|`) against the Selmer rank; primes `p ≡ 1 (8)` split by `x² + 32y²`; octic data inside the branch | `python3 sha2.py 4000 20000` (≈ 45 s) |
| `ep_points.py` | rational points on `E_p : y² = x³ − p²x` by 2-descent with a conic parametrization (the points for the rank-1 BSD instances `p ≡ 5 (8)`) | `python3 ep_points.py 53` (seconds) |
