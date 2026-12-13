# Spectral Xi wave, group B: Hadamard factorisation and zero counting for Ξ

Ledger section: `lean/LEDGER.md` §3.14b. Guards: `lean/TDLean/Audit/SpectralXiWave1.lean` (59 headlines, all `[propext, Classical.choice, Quot.sound]`, the tier of every neighbouring `Spectral.Xi*` module).

This wave covers 16 files of `spectral-theory/` (about 3,150 lines of Rocq) that no Lean declaration cited before. Each is now a Lean module of the same name in `lean/TDLean/Spectral/`, and every ported declaration carries an `ORACLE: spectral-theory/<File>.v : <name>` line.

## Which Ξ

Everything here is about `RiemannXiEntire.XiC`. In Lean, `XiC` is **definitionally the repository's ξ**: `RiemannXiEntire.XiC_eq_xi : XiC = TDLean.FE.xi`, where `FE.xi s = s(s−1)/2 · FE.completedZeta s`.

The chain to the genuine zeta function is:
- off `{0, 1}`, the zeros of `FE.xi` are exactly those of `FE.completedZeta` (`FE.xi_eq_zero_iff`);
- `FE.completedZeta` continues the project's `Zeta.zetaCont` (`FE.zetaFE_eq_zetaCont`, `Re s > 0`);
- `zetaCont` agrees with mathlib's `riemannZeta` on `Re s > 0`, `s ≠ 1` (`Audit.BridgeMathlibRH.zetaCont_eq_riemannZeta`).

So the factorisation below is Hadamard's factorisation of Riemann's ξ, and its zeros are the nontrivial zeros of ζ. Nothing in this wave says where those zeros lie.

## Headline theorems

```lean
-- XiHadamardUncond.lean
theorem xi_hadamard_unconditional :
    ∃ (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (HZ : ZeroEnumG rho Gseq) (Hl : ∀ n, 1 ≤ ‖rho n‖)
      (A b : ℂ), A ≠ 0 ∧ ∀ z, XiC z = A * Complex.exp (b * z) * Pinf rho Gseq HZ Hl z

theorem xi_hadamard_unconditional_FE :
    (∀ z, TDLean.FE.xi z = 0 ↔ ∃ n, grho n = z) ∧
      ∃ A b : ℂ, A ≠ 0 ∧ ∀ z, TDLean.FE.xi z = A * Complex.exp (b * z) * hadProd grho z

-- XiLogDerivUncond.lean
theorem xi_logderiv_const :
    (∀ z, XiC z = 0 ↔ ∃ n, grho n = z) ∧ ∃ B : ℂ, ∀ z, (∀ n, z ≠ grho n) →
      Tendsto (Cpsum (lterm grho z)) atTop (𝓝 (deriv XiC z / XiC z - B))
```

Here `Pinf z` is the limit of `∏_{n ≤ N} (1 − z/ρₙ) e^{z/ρₙ}`, and `hadProd ρ` is the same product as a mathlib `tprod` (`XiHadamardLocal.Pinf_eq_hadProd`). `grho` is the greedy enumeration of `XiGreedyEnum`. It lists every zero of ξ, each one exactly `Mult` times in every disc.

### This was not the first Lean proof of the factorisation

`XiProdFactor.xi_hadamard` (for any `ZeroEnum`) and `XiProdFactor.xi_hadamard_exists` already proved it. They take a different route: split the zeros at `2R` and apply the maximum principle, with no minimum-modulus circle.

This wave adds two things:
- the Rocq route itself, end to end: `XiHadamardGlue` → `XiHDiskBound` → `XiSubQuadLog` → `XiHadamardOrderOne` → `XiHadamardUncond`;
- the Rocq-specific content: the zero count as data, multiplicity as a number, the greedy lex-sorted onto enumeration, attainment of the jump radii, and ξ′/ξ as a sum over zeros.

The `lean/LEDGER.md` row "mathlib gap: Hadamard *factorisation* is absent" (§3.1d) is now marked as superseded.

## Verdicts by file

| Coq file | Lean module | Verdict | Notes |
|---|---|---|---|
| `XiCountData.v` | `XiCountData`, `XiCountData50` | confirmed (all 18) | `Ncount` is defined with `Nat.find`. `Ncount_50_ge_9` (module `XiCountData50`, added in wave 2 of §3.14a) is the Rocq proof on the Lean nine-zero certificate `ZeroCountSandwich.zero_count_sandwich`; beyond Rocq, `Ncount_50_ge_18` (the mirrored zeros). The earlier stand-ins `Ncount_27_ge_6` and `Ncount_50_ge_6` stay. |
| `XiMultiplicity.v` | `XiMultiplicity` | confirmed, plus strengthened | Beyond Rocq: `Mult_eq_order` shows `Mult w` is the order of vanishing: `ξ = (z−w)^{Mult w} H` with `H` entire and `H w ≠ 0`. |
| `XiPeelBuild.v` | `XiPeelBuild` | confirmed | `prodfac_perm` duplicates `XiZeroEnum.prodfac_perm` and is ported as a thin wrapper. The `MultTransfers` definition is proved in the next file. |
| `XiMultTransfer.v` | `XiMultTransfer` | confirmed | `ptcont_eq_off_finite` becomes `Continuous.ext_on` on the dense set `{w}ᶜ`. `DivBy_distinct` becomes `dslope`. |
| `XiPeelExtend.v` | `XiPeelExtend` | confirmed | — |
| `XiLexCount.v` | `XiLexCount` | confirmed | `zero_determined` uses `0 < Re z` on zeros (`RiemannHypothesisXi.XiC_zeros_in_open_strip`). |
| `XiJumpRadius.v` | `XiJumpRadius` | confirmed | `rjump` is defined with `sSup`. `mingap` is the `‖·‖` instance of `XiLexCount.gapf`, the tidy-up the Rocq header suggests. |
| `XiGreedyEnum.v` | `XiGreedyEnum` | confirmed | `nextz` is defined with `Classical.choose`; it is unique by `next_uniq`. |
| `XiEnumOnto.v` | `XiEnumOnto` | confirmed; one theorem strengthened | `grho_lists_a_certified_zero` gives the window `14 < t < 15` (from `XirSignChange`) instead of `10 < t < 16`. The two Weil theorems are routing theorems, as the Rocq header admits. |
| `XiHadamardGlue.v` | `XiHadamardGlue` | confirmed, plus strengthened | Beyond Rocq: `Hglob_eq_exp` shows Rocq's `Hglob` is exactly `e^{A+Bz}`. |
| `XiHDiskBound.v` | `XiHDiskBound` | confirmed | Ported by the Rocq route: the circle bound, then `disk_value_bound`, then `XiM_ln_bound`. |
| `XiHadamardOrderOne.v` | `XiHadamardOrderOne` | confirmed | — |
| `XiSubQuadLog.v` | `XiSubQuadLog` | confirmed | The same majorant `Mf`. The `Lxi` piece is bounded via `XiLxiMajor.Lxi_le`. |
| `XiHadamardUncond.v` | `XiHadamardUncond` | confirmed, plus strengthened | Adds `_strong` (greedy enumeration, onto, `hadProd`) and `_FE` (for `FE.xi`). `enum_Hlow` duplicates `XiZeroModulus.enum_Hlow`. |
| `XiLogDerivZeros.v` | `XiLogDerivZeros` | confirmed | `Pinf_logderiv` is proved through `CSpecDet.hadProd_logDeriv`. `Tdev_le` and `Td_bound` are ported by the Rocq route. |
| `XiLogDerivUncond.v` | `XiLogDerivUncond` | confirmed, plus strengthened | Beyond Rocq: `xi_logderiv_const` shows the cofactor term is a constant `B`. |

No Rocq statement in this group was found false. None is vacuous: each is instantiated by the greedy enumeration, which exists unconditionally.

## Not ported

**`XiCountData.Ncount_50_ge_9`** was listed here until the Lean nine-zero certificate existed (`NineZeros`, `ZeroCountSandwich`). It is now ported (`Spectral/XiCountData50.lean`, guard in `Audit/SpectralZerosWave2`), with `Ncount_50_ge_18` beyond Rocq. Nothing else of this group is unported.

**Decidability shims.** `Qpred_dec`, `Mpred_dec` and `Lpred_dec` are ported as `Classical.dec` definitions. Their Rocq role, deciding a `Prop` into `Type` inside a four-axiom budget, has no Lean counterpart at tier L1.

## Axiom tier

All 59 guarded headlines depend on exactly `[propext, Classical.choice, Quot.sound]` (tier L1). That is the same tier as `XiHadamardLocal`, `XiProdFactor`, `XiZeroEnum` and the rest of `Spectral/Xi*`.

The Rocq headers' "no choice: description, not choice" points concern Rocq's axiom budget and do not transfer:
- `Ncount`, `Mult` and `Nlex` use `Nat.find` on classical decidability;
- `rjump` uses `sSup`;
- `nextz` uses `Classical.choose`.
