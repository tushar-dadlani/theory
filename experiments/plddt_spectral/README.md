# pLDDT vs. Gershgorin stability

Empirical test of the spectral order/disorder model in `td-theory/biology/`.

**Question:** does `stability_i = h_i - R_i` (from `bio_spectral_axioms.v`) predict
per-residue AlphaFold pLDDT — and does the coupling term `R_i` contribute anything
over raw Kyte-Doolittle hydrophobicity?

## Why

`bio_dirac_proofs.v` Section 16 declares `Variable plddt : nat -> Rat` and a theorem
`spectral_gap_is_plddt_lower_bound` billed as "the CASP14 hypothesis". It is currently
`A -> B -> B /\ A`: `plddt` and `spectral_gap` are unrelated free variables. This
experiment measures whether there is anything behind it.

Two facts from the Coq source make the test urgent:

- `Axiom PhysicochemicalObservable` puts `h_i` in `[-4500, 4500]`; `Axiom DiracOperator`
  puts `R_i` in `[100, 280]`. The coupling term can move the `is_ordered` threshold by at
  most 180 units in a 9000-unit range — **2%**.
- `protein_D` is tridiagonal with a *constant* off-diagonal, so `R_i = 2|c|` for every
  interior residue and `stability_i = h_i - 2|c|` is a rigid shift of the hydropathy
  curve. It cannot rank residues differently from Kyte-Doolittle (1982).

## Design

Two matrix variants, identical diagonal (`KD_MILLI`, window-smoothed +/-3):

| | off-diagonal `D[i][j]`, i != j | role |
|---|---|---|
| (a) `tridiag` | constant `c` for \|i-j\| = 1 | the current Coq definition. **null model** |
| (b) `contact` | `c` if CB-CB < 8A (CA for Gly) | un-defers "Claim D" from `bio_spectral_axioms.v` |

Per residue: `R_i = sum_{j != i} |D[i][j]|`, `stability_i = D[i][i] - R_i`.

## Run

```sh
uv venv --python 3.12
uv pip install biopython numpy scipy pandas matplotlib
.venv/bin/python fetch.py      # ~500 structures -> data/  (resumable)
.venv/bin/python analyze.py    # -> out/report.md
```

## Files

- `fetch.py` — sample UniProt accessions, download AlphaFold CIFs (resumable)
- `spectral.py` — KD table, CIF parsing, matrix construction, Gershgorin stability
- `analyze.py` — E1/E2/E3 + baselines
- `verify.py` — pipeline sanity checks
- `figures.py` — the four figures
- `crosscheck.py` — E4: Coq `Spec` vs the Python implementation, residue by residue
- `out/prereg.md` — pre-registered prediction, timestamped before analysis
- `out/report.md` — results
- `coq/` — standalone Rocq development (see `coq/README.md`)

## The Coq side

`coq/` proves *why* the experiment came out as it did. Two results are the formal
counterparts of the two empirical findings:

- **`rank_invariance`** — with a constant tridiagonal coupling the model induces
  exactly the ordering of the hydropathy profile, for any coupling constant
  whatsoever. It cannot re-rank residues relative to Kyte-Doolittle, which is why
  the measured rho matched the KD baseline to 4.8e-4.
- **`stability_antitone_in_coupling`** — adding contacts can only *lower* stability.
  Since coordination correlates positively with pLDDT in 500/500 proteins, the
  coupling term enters with the wrong sign by construction, not by accident.

It also proves **Gershgorin's circle theorem** itself, which the main repo only
assumes, and eliminates `Axiom PhysicochemicalObservable` by writing the
Kyte-Doolittle table down as a function.

```sh
cd coq && make && make audit
```

## Data

AlphaFold DB (https://alphafold.ebi.ac.uk), CC-BY 4.0. Structures are fetched per
accession via the API (`/api/prediction/{acc}` -> `cifUrl`); **the bulk proteome tarball
is deliberately not used** (~5 GB). Note AFDB is at **v6** — do not hardcode `_v4` URLs.
