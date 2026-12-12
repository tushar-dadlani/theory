# TDLean.Biology — the `biology/` directory

A port of all 14 Rocq files of `biology/`. Every headline is axiom-guarded in
`TDLean/Audit/BiologyWave1.lean` (123 headlines, all L1 or better; 15 axiom-free). The full
disposition of every file is in `docs/migration/wave_arc_biology.md`.

**What this is not.** No file contains biology beyond vocabulary. The "double helix" is a bit
paired with its complement (or a mixed-radix code on 2 × 3); protein "folding" is a product in
`({0, ±1}, ×)`; no functor, spectral triple, Dirac operator, limit or topos is ever constructed.
The genetic code itself never appears in Rocq: `codon_sign` is written by hand. Here the standard
64-codon table is explicit and the hand-written map is *derived* from it (`GeneticCode`).

| Module | Rocq | Content |
|---|---|---|
| `Helix` | `NANDDoubleHelix.v`, `double_helix.v` | NAND gates, full adder; **`the_law2` is NOR, not ℤ/2** and the Sym3 identity is `C`, not `A` (7 false admits; `double_helix_inconsistent`); the true CRT isomorphism ℤ/2 × ℤ/3 ≅ ℤ/6 (`crtPos_hom`, `crtPos_bij`) |
| `HelixArith` | `HelixArithClosed.v`, `HelixHigherOrder.v` | ripple-carry correctness; **5 false admits refuted** (two's complement at `n = 0`, reversed comparison, subtractor, `borrow = ¬carry`, division bit order) with true versions; binary GCD = `Nat.gcd`; two true admits proved |
| `Protein` | `ProteinPrime.v` | the sign monoid; stability ⇔ no `F` and an even number of `N`; the "protein primes" are exactly `N Iᵏ N`; the Admitted CRT condition is vacuous |
| `Drug` | `DrugDiscovery.v`, `dsm5.v` | Parameters as fields of a structure `Chem`; **`derive_molecule_correct` is inconsistent**; ADMET reduces to Lipinski; DSM severity monotone in all four domains |
| `GeneticCode` | `bio_genetic_code_functor.v`, `bio_nucleotide_spectral.v` | explicit codon and Kyte–Doolittle tables; `codon_sign = sign ∘ KD ∘ translate` on all 64 codons; the 58/64 and 60/64 counts; **"wobble is synonymous / sign-invisible" refuted** (TGT/TGA, TTT/TTA) |
| `BioCategory` | `bio_bioproto_category.v`, `bio_category_limits.v`, `bio_dirac_tower.v` | Kleisli category of partial maps; isomorphism keeps only the number of ordered positions; 3 admits proved; "G = Hom(G,G)" vacuous; "neg(core) = interface" refuted |
| `Spectral` | `bio_spectral_axioms.v` | 4 axioms proved; **`SelfReferentiality` false, so the axiom set is inconsistent**; a genuine Gershgorin certificate |
| `Dirac` | `bio_dirac_proofs.v` | of 9 admits, 3 proved and **6 refuted** (Jacobi, gap ≥ 0, risk ≤ 1, Connes bound, hydrophobicity ⇒ ordered, gap monotone); the "risk score" equals the perturbation norm |
