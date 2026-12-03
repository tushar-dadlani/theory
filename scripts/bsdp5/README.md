# Generators for the rank-1 BSD instances `E_p : y² = x³ − p²x`, `p ≡ 5 (mod 8)`

Python generators for `lean/TDLean/Millennium/BSDp5E<p>{a,b}.lean` and `lean/TDLean/Audit/BridgeBSDp5E<p>.lean`.
They were written by agents during the runs for p ≤ 293 and are kept here so the remaining bridges can be finished.

| file | role |
|---|---|
| `gen4.py`, `cert.py` | exact-rational certificate computation for `BSDp5Gen4` (tables U, L, margin `Cc4`) |
| `mk.py`, `gen4_files.py` | emit the `…a` (sign table + `decide +kernel` blocks) and `…b` (certificate) files for `Gen4` |
| `gen3.py`, `gen3_files.py` | the same for `BSDp5Gen3` (used for p = 61, 101) |
| `gen_br.py` | emit the classical bridge from a rational point: `python3 gen_br.py <p> <x> <y> '<file list>' <bound>`; asserts the point is on the curve |

**Open:** for p = 173, 197, 269, 277, 293 the choice-free certificates (`BSDp5E<p>b`) are in the repo. Only the bridge is
missing, because no rational point is known yet. `scripts/explore/ep_points.py` and `ep_points_sieve.py` found nothing
up to their bounds (conic parameters ≤ 1500). The next step is a Heegner-point computation.
