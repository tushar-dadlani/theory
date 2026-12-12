# TDLean.Packages — the shared libraries of `packages/`

A port of `packages/GHS/`, `packages/DIM/` and `packages/Stratum/` (21 Rocq files). Every
headline is axiom-guarded in `TDLean/Audit/PackagesWave1.lean` (tier L1 or better).
`packages/Stratum/TowerConstruction.v` was already ported as `TDLean/Spectral/TowerConstruction.lean`.
The full disposition of every file is in `docs/migration/wave_packages_category_higher.md`.

**What this is not.** None of these packages proves a theorem about any of the problems
their names cite. The GHS "meta-theorem", stated in Rocq as an `Axiom` said to imply the
Millennium problems, is provable because its records carry no constraint, and so it implies
nothing (`GHS.ghs_metaTheorem`). `GHS/RiemannHypothesis.v` counts the fibres of a
seven-letter squaring table. `Stratum` contains no incompleteness theorem.

| Module | Rocq | Content |
|---|---|---|
| `GHS` | `GHS/{InvolutionEquivalence,Core,RiemannHypothesis,Triple}.v` | `t ↦ 1 − t`; the affine involution `x ↦ c − x` conjugate to it by scaling (Rocq substituted the canonical space); fixed points preserved by intertwiners; **`GHS_MetaTheorem` proved**; **`UnitPerturbation` refuted**; the "RH" table as a fibre count; the 7-letter table is not associative |
| `DIM` | `DIM/*.v` (14 files) | **`snark_signer_anonymity` refutes itself**; snark soundness + completeness exclude key pairs; **`hash_preimage_hard` contradicts injectivity**; the signature axioms force one private key; the signature-binding admits are underivable; BFT quorum intersection, strengthened to `> |V|/3`; `finite_key_choice` and `cas_has_preimage` proved; delegation chains as `List.IsChain` |
| `Stratum` | `Stratum/{StratumTypes,StratumCore}.v` | the `GodelSystem` record and its one-line consequences; `has_godel_sentence` is independent (a complete system exists); **`StratumCore`'s reduction does not preserve types** |

## Rocq statements found false or inconsistent

| Rocq | Status | Lean |
|---|---|---|
| `DIM/dim_snark_threshold.v:68 Axiom snark_signer_anonymity` | **inconsistent** on its own | `DIM.snark_signer_anonymity_false` |
| `DIM/dim_snark_threshold.v:57, :80` (soundness + completeness) | no key pair can exist | `DIM.snark_no_keypair` |
| `DIM/dim_hash_safety.v:58, :98` + `dim_crypto.v:41` + `default_data` | **inconsistent** (with choice) | `DIM.preimage_hard_inconsistent` |
| `DIM/dim_crypto.v:30–48` | degenerate: at most one private key | `DIM.signature_axioms_degenerate` |
| 7 signature-binding `Admitted` lemmas in `DIM` | not derivable | `DIM.binding_not_derivable` |
| `GHS/Core.v:145 UnitPerturbation` (Admitted) | **false** at `t = 1` | `GHS.unitPerturbation_false` |
| `Stratum/StratumCore.v` "type soundness" (banner) | preservation **false** | `Stratum.preservation_false` |
