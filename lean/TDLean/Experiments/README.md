# TDLean.Experiments — `experiments/plddt_spectral/coq/`

A port of the Rocq part of the pLDDT/Gershgorin experiment (4 files). Headlines are guarded in
`TDLean/Audit/ExperimentsWave1.lean`; verdicts and dispositions are in
`docs/migration/wave_aiml_physics_cascade.md`.

The Rocq development is honest (zero axioms, zero admits, negative results stated as
theorems), and every result is confirmed.

| Module | Rocq | Content |
|---|---|---|
| `PLDDT` | `AminoAcid.v`, `Spectral.v` | Kyte-Doolittle table (unique extremes, bound at every index); the tridiagonal model is a hydropathy threshold on interior residues; stability is antitone in coupling (the sign problem) |
| `Gershgorin` | `Gershgorin.v` | Gershgorin's theorem (mathlib's `eigenvalue_mem_ball`) and its corollaries; **absent in Rocq**: integer `stability > 0` at every residue certifies a positive real spectrum (`stability_pos_spectrum`) |

`Audit.v` (`Print Assumptions` list) is superseded by the guard file.
