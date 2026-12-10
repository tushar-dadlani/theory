# Scoping: uniform `L(E_p, 1) ≠ 0` for `x³ + y³ = p`, every prime `p ≡ 5 (mod 9)` (then `p ≡ 2`)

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
| U7 | — | `p ≡ 2 (mod 9)`: scale `scK`, conductor `9p²`; `T1aTarget` is tied to `ℓ = log Q + ½ log(3/32)` with `Q` a rational integer | — | not started (see below) |

## Notes

- The inert character is the repo's `chiC p c d = toCW (chiL p (c + dω))` itself: for `p ≡ 2 (mod 3)`,
  `chiL p = chiI p` (`BSDSLocal.chiL`), the cubic residue symbol of `F_{p²}`.
- `T_p` is `RVZGal.Tp u (chiC p) p` with `u² ℘(1/3) = 12` (`RVZRed6.exists_hex_u`).

## Status (U1–U6 done)

`RVZInert.BSD_cube5_all : ∀ p, IsPrime p → p % 9 = 5 → ∃ W, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p)`,
unconditional, axioms `[propext, Classical.choice, Quot.sound]` (Audit). The only change from the plan: the
collapse uses the weights `χ + χ² + χ³ ∈ {0, 3}` in place of a choice of `ω`-orbit representatives, and the
count is `Σ_y χ(y)³ = p² − 1`; then `v(4(p² − 1)) = v 3` (`p² − 1 ≡ 6 mod 9`) against a sum of valuation `< v 3`.

## U7 (`p ≡ 2 mod 9`): what blocks

`T1aTarget` / `t1aTarget_proved` (the Hecke-trick reduction behind U1) is stated for the scale
`ℓ = log Q + ½ log(3/32)` with `Q` a rational integer, which is the shape of `scC p` (conductor `27p²`).
For `p ≡ 2 (mod 9)` the theta transformation lives at `scK` (conductor `9p²`, `BSDCube2*`), so a new
Hecke-trick reduction at that scale is needed first (a generalisation of `t1aTarget_proved`, not a wrapper),
followed by the analogue of U2+U3 with the character `χ` of `BSDCube2Gauss1` (`chiI_uWkK`: `χ(ω) = ω⁴ = ω`).
U4–U5 carry over unchanged; the U6 collapse goes through as long as `χ(ω) ≠ 1`.

