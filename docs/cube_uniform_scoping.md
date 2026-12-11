# Scoping: uniform `L(E_p, 1) ≠ 0` for `x³ + y³ = p`, every prime `p ≡ 2, 5 (mod 9)`, `p ≠ 2`

Plan source: `docs/cube_l1_mod3_probe.md` (pieces U1–U7). This note fixes the Lean statements, the repo names reused,
and the status of each piece. Status is updated as milestones land.

## Pieces and Lean statements

| id | module | statement (Lean names) | reuses | status |
|---|---|---|---|---|
| U1 | `Millennium/BSDCube5Hecke` (choice-free) | `thetaFE_C5X : ThetaFEPE (scC p h5) 1 (thetaG (chiX (4k+1))) (tX_bd k)` (`p ≡ 5 mod 9`), `cube_lam_per5`, **`hecke_trick_cube5_aN`**: `π · 6 Λ_p(1) = √3 Σ_{a,b<3p} Re λ(a+bω) Re 𝓔(z_ab)` | `t1aTarget_proved`, `t1a_aN_of_agg`, `thetaFE_X`, `rootCS_prime`, `k3X_kD`, `SelfDual.per` | **done** (5e4d92b5): `hecke_trick_cube5`, `hecke_trick_cube5_aN` |
| U2+U3 | `Audit/RVZInert1` | `sq2_prim2` (primary classes `−p + 3y` for `p ≡ 2 mod 3`), `red_main2` (= `−` the `red_main` value), `cube_prim5` (`conj λ(−p + 3y) = chiC p y`, `chiX_cube`: the character is the inert cubic symbol `chiI p`), `chiC_sum5` (`Σχ = 0` via `χ(ω) ≠ 1`), **`red_cube5_real`**: `Σ Re λ Re E₁* = (3/2) · u²℘'(1/3) T_p` (real) | `RVZRed1–7` (`E1h`, `sum_chiE`, `sum_cvE`, `sum_vE'`, `sq2_lin`, `Tp`, `kappa`), `BSDCubeChar.chiX_cube`, `BSDSLocal.chiL_*` | **done** (5b2a9895): `red_cube5_ecal`, `lam_cube5_Tp`, `lam_cube5_ne` (`T_p ≠ 0 ⇒ Λ_p(1) ≠ 0`) |
| U4 | `Audit/RVZInert2` | `℘(ωz) = ω℘(z)` (`RVZGal.weierstrassP_hex_mul_omega`), **`wp_sqrt3`**: `℘((ω − ω²)z) = −(℘(z)³ − g₃)/(3℘(z)²)`; `℘(y/p) ≠ 0`, `℘'(y/p) ≠ 0` for `y ≢ 0 (p)` | `weierstrassP_add_formula`, `weierstrassP_eq_imp`, `add_self_mem_of_derivWeierstrassP_eq_zero` | **done** (5379dbc5): `wp_ne_zero`, `wp_sqrt3` (endomorphism `1 + 2ω`), `Xs_phi`: `X ↦ −(X³ − 64)/(3X²)` for `X = u²℘/3`, `Xs_cube_ne` |
| U5 | `Audit/RVZInert3` | abstract valuation dynamics: `v : Valuation K Γ₀`, `v 3 < 1`, `v 2 = 1`, `R` finite, `φ(R) ⊆ R`, `0 ∉ R`, `X³ ≠ 16` on `R` ⇒ `v X = 1` and `v(X³ − 16) < v 3`; hence `v(3x/(x³ − 1) + 4) < 1`, `x = X/4` | Mathlib `Valuation`, `Ideal.image_subset_nonunits_valuationSubring` | **done** (0c2163f8): `exists_val3`, `val3_unit`, `dyn_unit`, `dyn_eps`, `dyn_t4`: `v(48X/(X³ − 64) + 4) < 1` |
| U6 | `Audit/RVZInert4` | collapse `12 T_p = Σ_{χ(y)=1} 3x_y/(x_y³ − 1)`, count `3 #B₀ = p² − 1`, `T_p ≠ 0`, `Λ_p(1) ≠ 0`, **`BSD_cube5_all`** | `bsdRank_Ecs_iff`, `BridgeBSDCubeE.cont_kC`, `BridgeBSDeL.FE` | **done** (`Audit/RVZInert4`, `Audit/RVZInert5`): no orbit representatives needed -- `Tp_main5`: `36 T_p = Σ_y (χ+χ²+χ³)(48X/(X³−64)+4) − 4(p²−1)` (twisted sums vanish by `sq2_twist`), `Tp_ne_zero5`, `lam_cube5_ne'`, **`BSD_cube5_all`**, `ledger_cube5_all`, `L_cube5_ne` -- all `[propext, Classical.choice, Quot.sound]` |
| U7 | `Millennium/BSDRVZG1`, `Millennium/BSDCube2Hecke` (choice-free); `Audit/RVZInert6–8` | `p ≡ 2 (mod 9)`, `p ≥ 11`: generic Hecke trick at any scale **`t1aTargetR`** (factor `r = e^κ/(2Q)`), conductor `Q²` case **`t1bTarget_proved`** (factor `1`); instance **`hecke_trick_cube2_aN`** (`Q = 3p`, `λ = lamC p`, scale `scK p`): `π · 6 Λ_p(1) = Σ_{a,b<3p} Re λ Re 𝓔(z_ab)`; `lam_cube2_Tp`, `Tp_main2` (`144 T_p = Σ (χ+χ²+χ³)(48X²/(X³−64)+4) − 4(p²−1)`), `Tp_ne_zero2`, **`BSD_cube2_all`**, `ledger_cube2_all`, `L_cube2_ne`, `BSD_cube25_all` | `hecke_hJ` pieces (`jl_class`, `jl_class0`, `ie_value`, `h_value0`, `ie_hE`, `lam_line_split`), `thetaFE_CK`, `cUK_TC_circK`, `red_main2`, `c_real5`, `dyn_unit`/`dyn_eps`, `cont_kK2` | **done** |

## Notes

- The inert character is the repo's `chiC p c d = toCW (chiL p (c + dω))` itself: for `p ≡ 2 (mod 3)`,
  `chiL p = chiI p` (`BSDSLocal.chiL`), the cubic residue symbol of `F_{p²}`.
- `T_p` is `RVZGal.Tp u (chiC p) p` with `u² ℘(1/3) = 12` (`RVZRed6.exists_hex_u`).

## Status (U1–U7 done)

`RVZInert.BSD_cube5_all : ∀ p, IsPrime p → p % 9 = 5 → ∃ W, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p)`,
unconditional, axioms `[propext, Classical.choice, Quot.sound]` (Audit). The only change from the plan: the
collapse uses the weights `χ + χ² + χ³ ∈ {0, 3}` in place of a choice of `ω`-orbit representatives, and the
count is `Σ_y χ(y)³ = p² − 1`; then `v(4(p² − 1)) = v 3` (`p² − 1 ≡ 6 mod 9`) against a sum of valuation `< v 3`.

## U7 (`p ≡ 2 mod 9`): done

`RVZInert.BSD_cube2_all : ∀ p, IsPrime p → p % 9 = 2 → 11 ≤ p → ∃ W, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p)`
and `BSD_cube25_all` (`p % 9 ∈ {2, 5}`, `p ≠ 2`), unconditional, axioms `[propext, Classical.choice, Quot.sound]`
(Audit). The minimal model is `y² + y = x³ − (27p² + 1)/4`, as in `BridgeBSDCube2E.BSD_Ecs2_of_apart`.

- **The scale.** `T1aTarget` was not tied to `Q` in an essential way: its proof uses the scale only through
  `scDual` (`ℓ ≤ log 2Q`) and the shift `κ = ℓ + log 4 + (3/2) log 2` of the whole-line class integral
  `J_g = e^κ · jV` (`jl_class`, `jl_class0`, valid at every scale). So `BSDRVZG1.t1aTargetR` states Hecke's trick
  at every scale with `ℓ ≤ log 2Q`, with the factor `r = e^κ/(2Q)` in place of `√3`. At `ℓ = log Q − ½ log 32`
  (conductor `Q²`) the factor is `1` (`t1bTarget_proved`). For `p ≡ 2 (mod 9)` the modulus stays `Q = 3p`:
  `λ = lamC p` has conductor `κp` but is periodic mod `3p`, and `scK p` is exactly `log 3p − ½ log 32`
  (`cube2_scale`). The old `T1aTarget` is the case `r = √3` (`t1aTarget_of_R`).
- **Check.** `6π Λ_{9p²}(1) = Σ_{a,b<3p} Re λ(a + bω) Re 𝓔(z_ab)` to `10⁻¹⁵` for `p = 11, 29`. The ratio is `1/√3`
  at `27p²` for `p ≡ 5`.
- **U2+U3.** On the primary classes `−p + 3y`, `conj λ = χ(y)`, the same inert symbol `chiC p` as for `p ≡ 5`.
  So `red_main2` applies unchanged, with `Σχ = 0` from `χ(ω) = ω`.
- **U6.** With `χ(ω) = ω` the surviving twist is `χ X²/(X³ − 64)`. That gives
  `144 T_p = Σ (χ + χ² + χ³)(48X²/(X³ − 64) + 4) − 4(p² − 1)`, with `v(48X²/(X³ − 64) + 4) < 1` (`dyn_t4b`) and
  `p² − 1 = 3(27q² + 12q + 1)`.
