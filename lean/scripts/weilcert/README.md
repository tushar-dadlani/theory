# Certificate generators for the Weil-positivity work (moves 10–16)

These scripts produced the certificate data that the kernel checks in the Constructive tower. They were developed
outside the repository (under `/home/dev/pureport/port308/weil/`, which some scripts and module headers still name in
absolute paths) and are committed here for reproducibility, as recommended by the 2026-11-21 stage-C re-run
(`docs/audit_2026-11.md`). Python 3 with `mpmath` (and `scipy` for the LP scripts); run with `python3 -I`.

Nothing here is trusted: every certificate is re-checked by the Lean kernel (`decide +kernel`) inside the modules
listed below. The scripts only find and emit the data.

| directory | what it generates | Lean modules |
|---|---|---|
| `weil.py`, `archexact.py`, `cert.py` | Weil functional, archimedean terms, Gram mirror (move 10) | `CxWeilPos`, `CxWeilGram2/3` |
| `fam/` | spectral weights, family entries, Gram data (move 10) | `CxSpec*`, `CxWeilFam*`, `CxWeilGram*` |
| `m11/` (`p15/`, `fast/`, `g3/`, `g4/`) | dual certificates for uniform positivity on PWL(a): LPs, rationalisation, exact mirrors of the checkers, block/chunk emitters (`mkrung*.py`, `run*.sh`) | `CxWeilP15*`, `CxWeilP14*`, `CxWeilP310*`, `CxWeilP720*` |
| `m13/` (`r38/` …) | semi-local numerics, the regularised LP (`r38/py/lp6.py`), sparse test functions, the 19/50 rung | `CxWeilPlace*`, `CxWeilP1950*`, `CxWeilPrime1950` |
| `m14/` | Li-coefficient numerics and moment certificates | `CxLi*` |
| `m15/` | Jensen/Turán numerics and log-concavity cells | `CxJg*` |
| `m16/` (`h1/`, `h2/z/`, `qs/`, `st/`) | fixed-mesh entries, the mean-zero rung at 11/25, the one-parameter function q(u) | `CxMesh*`, `CxOdd*`, `CxQShift*` |

Pipeline example (the 7/20 rung, move 11): `m11/g4/lp5.py` (LP) → `mkcert_f.py` (rationalise) → `gen_f.py` (blocks,
checked by the exact integer mirror `mirror_f.py`) → `mkrungF.py` (emit modules) → `run720.sh` (compile).
The mean-zero rung at 11/25: `m16/h2/z/mkcert_fz.py` → `gen_fz.py` (`mirror_fz.py`) → `mkrungZ.py` → `run1125.sh`.

Large intermediate files (logs, zero tables, files over 2 MB) are not committed.
