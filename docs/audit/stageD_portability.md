# Stage D, portability part: the generators made self-contained, determinism, numerical cross-checks

Date: 2026-11-15. Scope: the portability part of stage D in `docs/audit_plan.md` (stage E item 7 in
`docs/audit_2026-11.md`, section 6 of `docs/audit/stageE_hygiene.md`). The clean build from a fresh clone (the
other part of stage D) was not run here. No Lean was run, no `.lean` file was touched, and `lean/scripts/proofdb/`
was left alone. The Riemann hypothesis is open; nothing here bears on it.

## Summary

- `git grep -n "/home/dev\|/tmp/claude\|/shared/repos" -- lean/scripts` now finds **nothing** (before: 35 lines in
  14 scripts). Paths come from each script's own location (`lean/scripts/lib/paths.py`); output directories are
  arguments, defaulting to `lean/.lake/gen/<family>` (ignored by git).
- One helper moved into the repository unchanged (`conv_em.py` -> `lean/scripts/lib/conv_em.py`). `pc.sh` is
  replaced by `lib/leanrun.py`, which prints the same output. The data file that `genlogd_asm.py` needs is committed
  as `lean/scripts/data/logd_roots_515.json`. The compile lock, the full-build flag and the memory watchdog are
  build-orchestration helpers for this machine. They are left out of the repository and read from environment
  variables, and the scripts run without them.
- **Determinism:** 10 generator families (12 scripts) were re-run with Python alone, 701 generated files in all.
  **593 are byte-identical** to the committed modules. The other 108 differ **only in comment lines** (header text edited
  by hand after generation) **or in one `set_option maxRecDepth` value**. No certificate datum, statement or proof
  term differs. For one family (`CXiCert0/1`) the committed file is the output of two scripts plus one changed
  import line; it is reproduced exactly when the three steps are combined.
- **Numerical cross-checks:** the stage-B scripts are combined into `lean/scripts/audit_numeric.py`. It checks 936
  certified values, the 143 zero windows, 7 counts, the first zero, the simplicity bound and 3 slow checks against
  mpmath 1.3.0: **TOTAL disagreements: 0**, the same result as stage B. It runs in 43 s.

## 1. What changed, per script

All changes keep the generated text the same. Section 2 confirms this for every Python-only family.

| script | change |
|---|---|
| `genem_pure.py` | imports `conv_em` from `lib/` (was `/home/dev/pureport/gen`); source path from `paths.TDLEAN` |
| `genzh_pure.py`, `genph_pure.py` | same |
| `genfar_pure.py` | optional third argument `OUTDIR` (default `lean/.lake/gen/far`, created if missing; was fixed `/home/dev/pureport/wip/far/`); source paths from `paths.TDLEAN`; still refuses to overwrite |
| `genside_pure.py`, `genside_pure2.py` | optional third argument `OUTDIR` (defaults `lean/.lake/gen/side`, `…/side2`; were `/home/dev/pureport/wip/` and `wip/s344b/`); source path from `paths.TDLEAN`; docstring of `genside_pure2.py` corrected (it named itself `genside_pure.py`). Not merged into one script: the two differ in 15 lines that change the generated text, and merging them would add risk without changing what they generate |
| `conv_xicert_pure.py` | `TDLean` path from `__file__`; optional fourth argument `OUTDIR` (default `TDLean/PureReal`, as before) |
| `gen_tabm_pure.py` | `TDLean/PureReal` path from `__file__` |
| `gentile.py` | output default `lean/.lake/gen/tile` (was `/home/dev/pureport/wipC`), created if missing; Lean runs go through `lib/leanrun.py` unless `GENTILE_PC` names another script (was `/home/dev/pureport/wipC/pc.sh`); the file path is passed in absolute form |
| `genband.py` | `REPO` default = `lean/` of this checkout (env `GENBAND_REPO` still honoured); `LOCK`/`FULL`/`WATCH` from `THEORY_LOCK` (default `lean/.lake/compile.lock`), `THEORY_FULLBUILD`, `THEORY_WATCH` (unset: no wait, no watchdog); `--out` default `lean/.lake/gen/band` |
| `genband4.py`, `genband5.py` | `--out` defaults `lean/.lake/gen/band4`, `…/band5`; they inherit the run settings of `genband.py` |
| `genlogd.py` | `sys.path` from `__file__`; output `OUT` = `--out DIR` (first argument) or `$GENLOGD_OUT` or `lean/.lake/gen/logd` (was fixed `/home/dev/pureport/wipC/logd`); `set_out()` for importers; the output directory is created if missing |
| `genlogd_asm.py` | imports the **repository** `genlogd` (it used to import the copy in `/home/dev/pureport/wipC/logd`; the two were identical); options `--out` and `--roots` (default `OUT/_roots.json`) |
| new `lib/paths.py` | repository paths and default output directories; the optional build-orchestration variables |
| new `lib/conv_em.py` | `/home/dev/pureport/gen/conv_em.py`, read in full and copied unchanged (66 lines, standard library only) |
| new `lib/leanrun.py` | portable `pc.sh`: `lake env lean FILE` in `lean/`, `FILE.log`, the error lines, then the summary line `exit R errors E T s peakRSS G GB` (which `gentile.py` parses); lock, full-build wait and watchdog from the variables above |
| new `data/logd_roots_515.json` | `/home/dev/pureport/wipC/logd/_roots.json` (9 KB): what `genlogd.py plan` recorded for the 37 roots of W780 |
| new `audit_numeric.py` | section 3 |
| new `README.md` | one row per generator family, plus helpers, audit scripts and the machine-specific settings |

**Behaviour change on the owner's machine:** with no environment variables set, `genband*.py`, `gentile.py` and
`genlogd.py` now lock `lean/.lake/compile.lock` and run **without** the full-build wait and **without** the 8 GB
watchdog. To keep the old coordination with other builds on this machine, set:

```
export THEORY_LOCK=/home/dev/pureport/work/compile.lock
export THEORY_FULLBUILD=/home/dev/pureport/work/FULLBUILD
export THEORY_WATCH=/home/dev/pureport/work/rsswatch.sh
```

(or `GENTILE_PC=/home/dev/pureport/wipC/pc.sh` for `gentile.py` alone).

Checked without Lean: every script compiles (`py_compile`); `--help` of `genband.py`, `genband4.py`,
`genband5.py` and `gentile.py` works from `/tmp` with `python -I`; `genlogd.py list` works. The Lean-running paths
(`--check`, `#eval` rounds) were **not** exercised, because this audit runs no Lean.

## 2. Determinism

The scripts were run with `python -I` (Python 3.12, mpmath 1.3.0) into
`/home/dev/.claude/jobs/f1f97fc1/tmp/agents/d/` and compared with `cmp` against the committed files. Generators
that write into `TDLean/PureReal` relative to the working directory were run in a scratch tree whose
`TDLean/Constructive` is a symlink to the repository and whose `TDLean/PureReal` is empty, so nothing in the
repository was overwritten.

| family | command | files | identical | differing | nature of the difference |
|---|---|---|---|---|---|
| `PZH*` (ζ boxes, axiom-free) | `genzh_pure.py NAME OUT`, all 201 | 201 | **201** | 0 | — |
| `PPH*` (phase boxes) | `genph_pure.py NAME OUT`, all 201 | 201 | **201** | 0 | — |
| `ZE*` (EM pieces at 308/344) | `genem_pure.py FAM K OUT`, all 107 pieces | 160 | **106** (all of 344, 344f incl. the `…D` data files) | 54 (all 53 of `ZE308P*`, and `ZE308fP0`) | `ZE308P*`: two lines. The header line "Generated by `scripts/genem_pure.py`; guards are added …" was replaced by hand with "Guards: `TDLean/Audit/PureRealWave38.lean`", and `set_option maxRecDepth 100000` was committed where the current generator writes `1000000`. `ZE308fP0`: only the `maxRecDepth` line. The 308 files are older (11b6268) than the committed generator (0a38579, with 344), which raised the limit. The data and the theorems are identical |
| `CSide308*` | `genside_pure.py 308 243 OUT` | 26 | **26** | 0 | — |
| `CSide344*` | `genside_pure2.py 344 245 OUT` | 48 | 0 | 48 | one comment line each: the committed header says "generated by `scripts/genside_pure2.py`", the script writes `genside_pure.py` (the script misnames itself in its template). Everything else identical |
| `CFar308*`, `CFar344*` | `genfar_pure.py 308 247 OUT`, `genfar_pure.py 344 248 OUT` | 18 | **17** | 1 (`CFar308P53`) | the header comment of the piece-53 module was rewritten by hand to say that `(m, A, B, α, β)` are recomputed from the wider Dirichlet box (true: `OVR` in the script). Code identical |
| `CZetaFarTab` | `gen_fartab_pure.py OUT` | 1 | **1** | 0 | — |
| `CXiCert0`, `CXiCert1` | `conv_xicert_pure.py K H W OUT` | 2 | 0 directly | 2 | the committed file is a three-step product: conv output, the moment block of `gen_tabm_pure.py K` spliced in at `/-- **The stored moments of centre K**` (376 lines, same length), and `import TDLean.Constructive.CxTabSplit` -> `import TDLean.PureReal.PThP<K>All`. With these steps applied, **both are byte-identical**. The README documents the manual step |
| `PThP0_*`, `PThP1_*`, `PThE_*` + `…All` | `gen_errcert_pure.py`; `gen_thetacert_pure.py 0 1` (also 2 3, which were never committed) | 33 committed | **30** (all data blocks) | 3 (`PThEAll`, `PThP0All`, `PThP1All`) | header comment only (H number, "with no axioms at all" moved, guard line added by hand) |
| `PXi15B0–9` | `gen_xi15cert_pure.py --from-constructive OUT TDLean.PureReal.PXi15B<k> <200k> 200` | 10 | **10** | 0 | (the module-name argument must be the full name `TDLean.PureReal.PXi15B<k>`) |
| `CxRolle515U` (Constructive) | `genlogd_asm.py --out OUT --roots data/logd_roots_515.json` | 1 | **1** | 0 | — |

Total over the families run: 701 files, of which 593 are identical and 108 differ in comment lines or `maxRecDepth`
only. With the documented `CXiCert` steps, 595 are identical.

Not re-run (they need Lean or data that is not committed): `gentile.py`, `genband*.py`, `genlogd.py plan/check`
(Lean `#eval` rounds and kernel checks), `gen_rscert.py` (Lean passes), and the Constructive-side `gen_thetacert.py`,
`gen_errcert.py`, `gen_xi15cert.py` and `gen_xicert.py` (inputs from compiled evaluation: `data0..3.txt`,
`err.txt`, numerator lists, quadtree pickles; none is committed).

## 3. `audit_numeric.py`

`lean/scripts/audit_numeric.py` combines the four stage-B scripts (`pzh.py`, `cx.py`, `phase.py`, `counts.py`,
read in full). Paths come from the script's location and mpmath is the only dependency. The checks are those of
stage B section 7. Two changes: the zeros are computed once (144 of them) and shared, and the documentary prints
of `counts.py` and of the ρ₁ data became pass/fail checks against the claimed values:

1. 201 axiom-free ζ boxes (`PureReal/PZH*`); 2. 201 constructive ζ boxes (`CxZetaHalf*`); 3. 333 signs of Ξ
(every `R.Le (RXi (R.ofQ c)) 0` / converse in Constructive); 4. 201 phase boxes (`CxPhaseHalf*`, θ(t) itself);
5. the 143 windows `azW/bzW` of `CxRH308A` (each contains the k-th zero, and they are ordered and disjoint);
6. counts 1, 2, 3, 10, 29, 79, 143 at 15, 22.5, 29.25, 51.5, 100, 200, 308; 7. `rho15_loc` (distance from the
centre at most the radius) and `rho15_simple` (‖Xid(ρ₁/2)‖₁ = ‖2ξ′(ρ₁)‖₁ ≥ 1/96000); 8. (slow, `--skip-slow`
omits it) 10 sign changes of Ξ′ in (0, 51.5] on the 1/20 grid, a zero in [999.5, 1000.5], Ξ(10000.5) ≤ 0.

Run:

```
cd <repo> && <python with mpmath> -I lean/scripts/audit_numeric.py            # ≈ 45 s
```

Result on 2026-11-15 (repository at 3bd5cca plus the working-tree changes, none of which touch `.lean` files),
with `/tmp/claude-1000/-shared-repos-theory/0b8ee762-9185-42c2-9575-17bd0fe13f2c/scratchpad/venv/bin/python -I`:

```
mpmath 1.3.0
[PZH zeta boxes (axiom-free)] checked 201, disagreements 0 max width 0.009931, min margin 0.001236
[CxZetaHalf zeta boxes (constructive)] checked 201, disagreements 0
[signs of Xi (constructive)] checked 333, disagreements 0 t in [14.0, 10000.5], unresolved 0
[phase boxes theta(t) (constructive)] checked 201, disagreements 0
[zero windows at 308] checked 143, disagreements 0 max width 1.5; zero 143 at 307.2194961, zero 144 at 310.1094631
[zero counts 0 < gamma <= T] checked 7, disagreements 0
[first zero and simplicity] checked 2, disagreements 0 t1 = 14.1347251417, |t1 - centre| = 1.14e-06 <= radius 0.02543; |Xid(rho1/2)|_1 = 0.00276544 >= 1/96000
[slow checks] checked 3, disagreements 0 Xi' sign changes in (0, 51.5]: 10; zeros in [999.5, 1000.5]: ['999.791572']; sign Xi(10000.5) = -1.0
TOTAL disagreements: 0
```

This agrees with stage B (`docs/audit/stageB_part2.md` section 7: 936 values and 143 windows, no disagreement) and
resolves its risk R7. The exit status is 1 if any check disagrees, so the script can serve as a regression test.

## 4. What remains machine-specific or missing

1. **Build orchestration** (deliberately not committed): the compile lock, the full-build flag and the 8 GB
   watchdog `rsswatch.sh` under `/home/dev/pureport/work/`. They are reachable through `THEORY_LOCK`,
   `THEORY_FULLBUILD` and `THEORY_WATCH` (section 1). `~/.elan/bin` is still prepended to `PATH` by `genband.py`
   and `leanrun.py` (harmless when elan lives elsewhere and `lake` is on `PATH`).
2. **Generators of Constructive certificate families that are not in the repository.** The modules
   `CxZetaSeg*` (W739), `CxZetaHalf*`, `CxPhaseHalf*` (W571–W574), `CxSide*`, `CxFar*`, `CxSignSample51`
   (W766), the zero lists and the RS certificates' drivers name no generator in their headers. A search of
   `/home/dev/pureport` found only ad-hoc scripts (e.g. `wipW/gen.py` for `CxSignSample51`). These certificates
   are checked by the kernel as committed, so they can be **re-checked** from a clean clone, but not
   **regenerated**. The PureReal families derived from them can be regenerated (section 2).
3. **Correction to stage E section 6.** The files listed there as "not committed but used for committed
   families" (`/home/dev/pureport/gen/{genem.py, gen_fartab.py, genph.py, conv_xicert.py, cxalg.py}`) are not
   Constructive-side generators. They are byte-identical copies of the committed `genem_pure.py`,
   `gen_fartab_pure.py`, `genph_pure.py`, `conv_xicert_pure.py` and `cxalg_pure.py` (and `gen/genzh.py` is an
   older version of `genzh_pure.py`). Nothing from that directory is needed beyond `conv_em.py`, now in `lib/`.
   The out-of-repo copies can be deleted.
4. **Inputs from compiled evaluation**, not committed: `data0..3.txt` and `err.txt` (theta certificates), the
   numerator list of `CxXi15C*`, and the quadtree pickles of `gen_xicert.py`. The PureReal ports read the committed
   Constructive modules instead, so they do not need these inputs.
5. **Working-directory-relative scripts**: `gen_thetacert*.py`, `gen_errcert*.py`, `gen_xi15cert*.py` and
   `gen_xicert.py` use `TDLean/...` relative to the working directory and must be run from `lean/` (documented
   in the README). They write straight into the source tree, as they always did. They were left unchanged because
   they contain no absolute path.
6. **Hand edits after generation** (section 2): guard lines and H numbers in headers, one rewritten header, one
   `maxRecDepth` value, and the `CXiCert` splice. Re-generating these families gives a file that differs from the
   committed one in comments only, except `CXiCert` (documented steps) and `ZE308*` (`maxRecDepth` 1000000 instead
   of 100000, a limit and not a datum).
7. `docs/rh_status.md` (lines 961–966 at stage E) still names tooling under `/home/dev/pureport`. It was outside
   this task's write scope; it should point to `lean/scripts/README.md`.

## Method (for repeating)

```
git grep -n "/home/dev\|/tmp/claude\|/shared/repos" -- lean/scripts            # expect no output
S=<scratch>; PY="<python with mpmath> -I"; cd lean
for n in $(ls TDLean/PureReal | sed -n 's/^PZH\([0-9]*\)\.lean$/\1/p'); do $PY scripts/genzh_pure.py $n $S/zh; cmp $S/zh/PZH$n.lean TDLean/PureReal/PZH$n.lean; done
# likewise genph_pure.py (PPH), genem_pure.py FAM K (ZE), genside_pure.py 308 243, genside_pure2.py 344 245,
# genfar_pure.py 308 247 / 344 248, gen_fartab_pure.py, conv_xicert_pure.py 0 136 176 / 1 137 177 (+ gen_tabm_pure.py),
# gen_errcert_pure.py and gen_thetacert_pure.py 0 1 in a scratch tree with TDLean/Constructive symlinked,
# gen_xi15cert_pure.py --from-constructive, genlogd_asm.py --roots scripts/data/logd_roots_515.json
$PY scripts/audit_numeric.py
```
