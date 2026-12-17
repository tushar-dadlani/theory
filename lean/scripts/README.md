# lean/scripts

Generators of certificate modules, audit scripts and checking scripts. Nothing here proves the Riemann hypothesis
(which is open); the generators only produce data that Lean's kernel then checks.

All paths are computed from the location of each script (`lib/paths.py`: the Lake project is `lean/`, the repository
root is two levels above `lean/scripts`), so the scripts can be run from any directory of a clean clone. A generator
writes to the output directory given on its command line; where a default is needed it is `lean/.lake/gen/<family>`
(ignored by git), never the source tree. Generated modules are installed into `lean/TDLean/...` by hand, together
with their audit guards. Run the scripts that read generated or downloaded data with `python3 -I`.

Requirements: Python 3.10 or later (3.12 used). `mpmath` (1.3.0 used) for `genfar_pure.py` and `audit_numeric.py`
only; everything else is the standard library. The generators marked "Lean" also need the toolchain (`elan`,
`lake`) to evaluate data with `#eval` or to kernel-check the output; they never run `lake build`.

## Helpers

| file | what |
|---|---|
| `lib/paths.py` | repository paths from `__file__`; default output directories; the optional build-orchestration settings |
| `lib/conv_em.py` | parser of constructive certificate literals (`split_top`, `qval`, `plit`, `parse_list`, `strip_br`, `piece`); used by `genem_pure.py`, `genzh_pure.py`, `genph_pure.py` (moved into the repository, unchanged) |
| `lib/leanrun.py` | `leanrun.py FILE`: compile one file with `lake env lean` in `lean/`, write `FILE.log`, print the errors and a summary line (wall time, peak memory); used by `gentile.py` |
| `data/logd_roots_515.json` | the `_roots.json` that `genlogd.py plan` wrote for W780 (leaves and kernel calls per root); input of `genlogd_asm.py` |

## Workflow tools

The iteration cycle (docs/ARCHITECTURE.md): check single files, build a wave of at most a few hundred
affected modules, and let the nightly build keep main fully built.

| file | what |
|---|---|
| `check_core.py` | how many core modules (Core, PureReal, Constructive, TypeSys, Factor, Dynamics, Algorithms, Simulations) are Mathlib-free, and the gateway imports that pull Mathlib in |
| `sigcmp.py BASE` | signature comparison against a base commit; a refactor must print `changed 0 removed 0` |
| `guards_from_log.py LOG LEAN_DIR [--apply]` | rewrite axiom guards from a failed build log; refuses any guard that would gain an axiom |
| `status_report.py [LOG] [--tsv HISTORY]` | one-page Markdown status: build result, banned terms, Mathlib-free core, axiom guards by area |
| `nightly.sh [OUTDIR]` | full build under the build lock (20 GB, two threads) plus `status_report.py`; reports in `/var/tmp/td-nightly/` (`latest.md`, `history.tsv`). Installed as the user systemd timer `td-nightly.timer` (02:00 UTC) |

## Generator families

Times: "Python" is the generator alone on this machine; "kernel" is the checking cost of the produced modules where
it is recorded (module headers, `docs/rh_status.md`).

| family (output) | script | inputs | how to run | time |
|---|---|---|---|---|
| PureReal `ZE<fam>P<k>` (+ `…D` for 692 terms): Re ζ ≥ ½ on a σ-piece at 308/344 | `genem_pure.py` | `Constructive/CxZetaSeg<fam>P<k>.lean` | `python3 -I genem_pure.py FAM K OUTDIR` (FAM ∈ 308, 308f, 344, 344f) | Python < 0.2 s per piece; kernel ≈ 7 min per piece |
| PureReal `PZH<name>`: box of ζ(½ + iτ) | `genzh_pure.py` | `Constructive/CxZetaHalf<name>.lean` | `python3 -I genzh_pure.py NAME OUTDIR` | Python < 0.1 s per module |
| PureReal `PPH<name>`: phase box B(t) | `genph_pure.py` | `Constructive/CxPhaseHalf<name>.lean` | `python3 -I genph_pure.py NAME OUTDIR` | Python < 0.1 s per module |
| PureReal `CSide<T>`, `CSide<T>P<i>`: near side of Turing's rectangle | `genside_pure.py` (308), `genside_pure2.py` (344: one piece per chunk, `CSideBoxL`, `C.zcBoxNL`) | `Constructive/CxSide<T>.lean` | `python3 -I genside_pure.py T H [OUTDIR]` (default `lean/.lake/gen/side`, `…/side2`); refuses to overwrite | Python ≈ 1 s |
| PureReal `CFar<T>`, `CFar<T>P*`, `CFar<T>Tab`: far part of the side | `genfar_pure.py` | `Constructive/CxFar<T>.lean`, `PureReal/CZetaFarTab.lean`; mpmath | `python3 -I genfar_pure.py T H [OUTDIR]` (default `lean/.lake/gen/far`); refuses to overwrite | Python ≈ 1 s |
| PureReal `CZetaFarTab`: far table | `gen_fartab_pure.py` | none | `python3 -I gen_fartab_pure.py OUTFILE` | Python < 1 s |
| PureReal `CXiCert<K>`: the W282 certificate of centre K | `conv_xicert_pure.py`, then `gen_tabm_pure.py` | `Constructive/CxXiCert<K>.lean`; `PureReal/PThP<K>_*.lean` | `python3 -I conv_xicert_pure.py K H W [OUTDIR]` (default `TDLean/PureReal`; refuses to overwrite); then `python3 -I gen_tabm_pure.py K` prints the moment block that replaces the block starting at `/-- **The stored moments of centre K**` (same number of lines), and the import `TDLean.Constructive.CxTabSplit` becomes `TDLean.PureReal.PThP<K>All` (manual step) | Python < 5 s |
| PureReal `PThP<c>_<k>`, `PThP<c>All`, `PThE_<k>`, `PThEAll`: theta certificates | `gen_thetacert_pure.py`, `gen_errcert_pure.py` | `Constructive/CxThP<c>_*.lean`, `CxThE_*.lean` | run with the working directory `lean/` (paths `TDLean/...` are relative); they write straight into `TDLean/PureReal` | Python ≈ 2 s |
| PureReal `PXi15B<k>`: blocks of Re ∫₀³ g15 | `gen_xi15cert_pure.py` | `Constructive/CxXi15C*.lean` (or a data file) | from `lean/`: `python3 -I scripts/gen_xi15cert_pure.py --from-constructive OUT TDLean.PureReal.PXi15B<k> <200k> 200` | Python < 1 s |
| Constructive `CxThP*`, `CxThE*`, `CxXi15C*`, `CxXiCert*` | `gen_thetacert.py`, `gen_errcert.py`, `gen_xi15cert.py`, `gen_xicert.py` | data files from compiled evaluation (`data0..3.txt`, `err.txt`, a list of numerators, pickles of the quadtree); **not committed** | see each header; run from `lean/` | — |
| Constructive Riemann–Siegel certificates `CxRS*` (W592) | `gen_rscert.py` (Lean, 3 passes) | the height | `python3 gen_rscert.py T NAME OUTDIR [phi] [--cps F1] [--boxes F2]`; passes 1–2 write `#eval` files to run with `lake env lean` | ≈ 11 min kernel per certificate near t = 1000 |
| Constructive Gram points (W594) | `gen_gram.py` | N | `python3 gen_gram.py N NAME OUTDIR` | < 1 s |
| Constructive tile `CxZetaTile` instances (W757) | `gentile.py` (Lean) | the tile | `python3 gentile.py S1 S2 T1 T2 NAME [--out DIR] [--check]` (default `lean/.lake/gen/tile`) | minutes per tile |
| Constructive band covers `CxBand*`, `CxPoleZ*` (W758) | `genband.py` (Lean) | box index | `python3 genband.py N [--out DIR] [--check]` (default `lean/.lake/gen/band`) | superseded by W760 |
| Constructive shared expansions (W760) | `genband4.py` (Lean) | box indices | `python3 genband4.py N ... [--out DIR] [--check]` (default `lean/.lake/gen/band4`) | boxes 0–31 ≈ 70 min kernel |
| Constructive strip covers (W762/W763) | `genband5.py` (Lean) | `--top`, `--j` | `python3 genband5.py --top T [--out DIR] [--check]` (default `lean/.lake/gen/band5`) | W762 4.24 h, W763 6.07 h kernel |
| Constructive `CxZExpDL_*`, `CxZExpL_*`, `CxXiLd_*`: ξ′/ξ segments at 51.5 (W775–W780) | `genlogd.py` (Lean) | none | `python3 genlogd.py [--out OUT] list \| plan [NAME…] \| check [NAME…]` (default `$GENLOGD_OUT`, else `lean/.lake/gen/logd`) | ≈ 3,029 kernel calls in all |
| Constructive `CxRolle515U`: assembly of W780 | `genlogd_asm.py` | the `_roots.json` of `genlogd.py plan` | `python3 -I genlogd_asm.py --out OUT --roots data/logd_roots_515.json` | < 1 s |
| Constructive basic modules from templates | `cxgen/gen_*.py` with `cxgen/*.tmpl` | the templates | see `cxgen/README.md` | — |
| proof terms printed to stdout | `cxgen.py`, `cxre.py`, `cxalg_pure.py` | expressions / a Constructive file | see headers | — |

## Audit and checking scripts

| script | what |
|---|---|
| `audit_numeric.py` | numerical cross-checks of 936 certified values (ζ boxes, signs of Ξ, phases) and the 143 zero windows, counts, first zero against mpmath; `python3 -I audit_numeric.py [--skip-slow]`, ≈ 45 s; prints `TOTAL disagreements: N`, exit status 1 if N > 0 |
| `audit_trust.py`, `audit_section.py`, `refresh_guards.py`, `axiom_census.py`, `choice_report.py`, `trusted_base.py`, `check_sorry.sh`, `check_harness.sh`, `axioms.sh` | the trust base and axiom guards (stage A of the audit) |
| `proofdb/` | the proof database (see `proofdb/README.md`) |

## Machine-specific parts (not in the repository)

The generators that run Lean (`gentile.py`, `genband*.py`, `genlogd.py`) were used on a machine where every Lean
process ran under a shared compile lock, waited while a full build was running, and was watched by a memory
watchdog (8 GB per process). These are build-orchestration helpers for that machine and are deliberately not
committed. The scripts read them from the environment, and work without them:

| variable | meaning | default |
|---|---|---|
| `THEORY_LOCK` | file to `flock` around every Lean process | `lean/.lake/compile.lock` |
| `THEORY_FULLBUILD` | flag file; no Lean process starts while it exists | unset: no wait |
| `THEORY_WATCH` | executable started next to each Lean process and killed after it | unset: no watchdog |
| `GENTILE_PC` | a replacement for `lib/leanrun.py` (same interface) | unset: `lib/leanrun.py` |
| `GENBAND_REPO` | the Lake project | `lean/` of this checkout |
| `GENLOGD_OUT` | output directory of `genlogd.py` / `genlogd_asm.py` | `lean/.lake/gen/logd` |

On a machine with less than about 8 GB per Lean process, set a watchdog or check one module at a time.
