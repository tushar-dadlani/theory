# Generators for the rank-1 BSD instances `E_p : y² = x³ − p²x`, `p ≡ 5 (mod 8)`

Python generators for `lean/TDLean/Millennium/BSDp5E<p>{a,b}.lean` and `lean/TDLean/Audit/BridgeBSDp5E<p>.lean`.
They were written by agents during the runs for p ≤ 293 and are kept here so the remaining bridges can be finished.

| file | role |
|---|---|
| `gen4.py`, `cert.py` | exact-rational certificate computation for `BSDp5Gen4` (tables U, L, margin `Cc4`) |
| `mk.py`, `gen4_files.py` | emit the `…a` (sign table + `decide +kernel` blocks) and `…b` (certificate) files for `Gen4` |
| `gen3.py`, `gen3_files.py` | the same for `BSDp5Gen3` (used for p = 61, 101) |
| `cert_tune.py` | **tuner and build planner**: `python3 cert_tune.py p [--T 1] [--budget 480] [--mem 12] [--tail]`. It picks the fastest-decaying `r`, finds the minimal head `N0` by exact bisection, predicts build time and memory from `cost_data.json`, and prints the `mk_v2.py` command with the module split (and whether the final check needs a `BSDp5Gen5` split). Calibration at p = 349: predicted sign table 24–25 min / measured 25 min; final check 15.4 GB / measured 15.6 GB |
| `cost_data.json` | per-module wall time and peak memory of the p = 317..389 builds, parsed from GNU time output |
| `gen_br.py` | emit the classical bridge from a rational point: `python3 gen_br.py <p> <x> <y> '<file list>' <bound>`; asserts the point is on the curve |

**Points:** small generators come from `scripts/explore/ep_points.py`. For large ones (p = 173, 197, 269, 277, 293), use
`scripts/explore/heegner_ep.py`: twisted Heegner points on X₀(32) at discriminant −3p, about 0.15 s per prime.

**What limits the head length** (`cert_tune.py --tail`): the head bound `Lw` is nearly constant in `N0` (≈ 360 at
p = 349), so the tail term `Kt·At·r^(N0+2)` alone decides `N0`, and lowering `T` from 50 to 1 shortens the head by only
about 2%. A sharper tail constant `At` (it comes from the crude `|aₙ|` bound `CBd c 6`) is the real lever: at p = 349,
`At/6` would shorten the head by 25% and make the sign table 44% cheaper; `At/36` would shorten it by 50% and make it 75%
cheaper. That would be a new generic file (`BSDp5Gen6`, a sharper coefficient bound on the tail).
`mk_v2.py`, `split_b.py` come with the p = 300..500 batch.
