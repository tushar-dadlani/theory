# Migration wave: Newman contour bricks E5–E7 (`spectral-theory/`, group C)

Written in the format of `lean/LEDGER.md` §3.4. It is summarised in LEDGER §3.14c.

**Scope.** Seven Coq files, 2 077 lines, 105 results (`Theorem`/`Lemma`/`Corollary`):

| Coq file | Lines | Results | Covered in Lean | Not ported |
|---|---:|---:|---:|---:|
| `NewmanContour.v` (E5) | 426 | 26 | 20 | 6 |
| `NewmanCutoff.v` | 266 | 9 | 3 | 6 |
| `NewmanKernelCut.v` | 168 | 11 | 3 | 8 |
| `NewmanDeform.v` | 281 | 15 | 5 | 10 |
| `NewmanML.v` | 194 | 7 | 7 | 0 |
| `NewmanE6.v` (E6) | 503 | 31 | 19 | 12 |
| `NewmanE7.v` (E7) | 239 | 6 | 6 | 0 |
| **Total** | 2 077 | 105 | 63 | 42 |

**Module:** `lean/TDLean/PNT/NewmanBricks.lean`, namespace `TDLean.PNT.NewmanBricks`.
**Guards:** `lean/TDLean/Audit/SpectralNewmanWave1.lean`.

## Does Lean already have the PNT? Yes.

Lean proves the full Prime Number Theorem, by Newman's route, and nothing in the proof depends on these Coq files:

- `TDLean.PNT.tendsto_piCount : Tendsto (fun x : ℝ => piCount x * Real.log x / x) atTop (𝓝 1)`.
- The route:
  - `TDLean.Newman.newman_contour_identity`;
  - `newman_inequality`;
  - `newman_tauberian`;
  - `TDLean.PNT.tendsto_integral_fNewman` (the improper integral `∫₀^∞ (ψ(eᵗ)e^{−t} − 1) dt` converges);
  - `Transfer` / `Squeeze` / `PiCount`.

These Lean files describe themselves as "OVERTAKE: no Coq counterpart", because at the time `CNewman.v` did not exist. The seven files of this wave are that Coq counterpart. They end in `NewmanE7.PNT`.

So most of this wave is **subsumed**. The port therefore does three things:
- it adds bridges that make each subsumption a named Lean statement with an `ORACLE:` line;
- it ports the two Coq results that the Lean route does not state (`newman_bound`, `chord_to_arc`);
- it records honestly what is not ported and why.

## Headline findings

**1. The explicit contour estimate (E6), with every constant at least halved.** `newman_bound_explicit` (Coq `NewmanE6.newman_bound`) holds under the hypotheses of `newman_inequality`, plus two more:
- `R cos α = −d`;
- `‖g‖ ≤ M` on the strip `|Re z| ≤ d, |Im z| ≤ R`.

Under these, for every `T ≥ 0`:

```
2π ‖g(0) − g_T(0)‖ ≤ 4πB/R + 2πMd/R + 2MR(1/d + 1/R) e^{−dT}
```

Coq has `(24πB + 4πMd)/R + 4MR(1/d + 1/R)e^{−dT}`, where its `B` is `Kup + 1`. Two things account for the difference:
- Coq bounds `‖·‖` by `|Re| + |Im|`, which costs a factor 2 in every ML estimate;
- Coq bounds the `g_T` half of the left contour on the left arcs and the far arc, a total angle of up to `3π`. Lean bounds it on the left semicircle (`leftPart_kernel_deform`), an angle of `π`.

Lean's own `newman_inequality` leaves the `g`-part of the left contour as a limit term. The new lemmas bound it explicitly:
- `norm_arcPiece_g_le`: the arcs, `2Md/R²` pointwise;
- `norm_chord_g_le`: the chord, `M e^{−dT}(1/d + 1/R)` pointwise, length `≤ 2R`.

**Verdict: strengthened.**

**2. The chord-to-far-arc deformation without a primitive.** `chord_eq_farArc` (Coq `NewmanDeform.chord_to_arc`) states: for entire `W`,

```
∫_chord W·K_R = ∫_{θ∈[α, 2π−α]} W·K_R
```

The Coq proof needs three pieces of machinery:
- a primitive on the cut disc `{|z| < R+1, Re z < −d/2}` (`LeftDisk`, `PrimC`, `pathint_FTC`);
- the cut kernel `Kcut`, because `PrimC` demands global continuity;
- 10 supporting lemmas.

In Lean the deformation is two lines of algebra:
- `leftPart_kernel_deform` is the contour identity at `α` and at `π`;
- three applications of `arcIntegralOn_add` and the `2π`-periodicity of `circleMap` do the rest.

**Verdict: confirmed.**

**3. The cut-off layer is an artefact; this confirms the LEDGER `Newman.trunc_cauchy` finding.** `NewmanCutoff.v` (`tcut`, `gtrunc`) and `NewmanKernelCut.v` (`chir`, `Kcut`) exist only because the Coq path-integral infrastructure demands *global* `CcontC` continuity:
- `gext` is discontinuous at the zeta zeros;
- `K_R` has a pole at `0`.

mathlib's Cauchy theory takes `DifferentiableOn` on an open region, and Bochner integrals have no global-continuity side condition. So none of these 20 results (cut-offs, their Lipschitz bounds, agreement and holomorphy lemmas) has a Lean counterpart, and none is needed.

The one reusable idea is `cutprod_ptcont`. It is ported as `continuous_mul_cutoff`, without the Coq hypothesis `0 ≤ c ≤ 1`.

**4. Coq's E7 needs a uniformity that Lean's route avoids.** Coq's triple limit `gext_LTN_cv` must choose `R`, then `d`, then `T`. That ordering only works because the strip bound `M` is independent of `d` (`CStripBound.strip_bounded`).

Lean's `newman_tauberian` fixes `R` and sends `T → ∞` in the `g`-part of the left contour by dominated convergence (`tendsto_leftPart_g_zero`). So no `d`, no `M` and no strip bound appear.

The Coq E7 statements are recovered as follows:
- `gT_zero_tendsto` is `tendsto_integral_fNewman`;
- `fNewman_integral_cauchy` (Coq `newman_nf_cauchy`): the Cauchy form `|∫_a^b f| < ε` for `T₀ ≤ a ≤ b`;
- `pnt_nat` (Coq `PNT`): `π(N)/(N/log N) → 1` along `ℕ`. It is derived from `tendsto_piCount`.

## Verdicts, per Coq file

### `NewmanContour.v` (E5)

| Coq | Lean | Verdict |
|---|---|---|
| `PtcontC_sub`, `PtcontC_mul` | `continuous_sub_mul_add` (mathlib) | subsumed |
| `holo_PtcontC` | `continuous_of_entire` (mathlib) | subsumed |
| `Etf_holo`, `Etf_at0` | `expT_entire_at0` | confirmed |
| `gTr_holo` | `gT_entire` (= `Newman.differentiable_gT`) | subsumed |
| `newman_contour`, `U_Gdt_holo`, `HfaK_wit`, `HfcK_wit` | `newman_contour_gT` (from `Newman.newman_contour_identity`) | strengthened: no cut-off, no `Hagree`/`Hptc`/`Hstrip`/`Hchord`, any star-shaped region |
| `arc_ne0`, `chord_ne0`, `Kcont_arc`, `Kcont_chord`, `U_C0`, `U_arc`, `U_chord` | `contour_geometry` (from `zero_not_mem_contourSet`, `continuousOn_kernel_mul`, `PNT.contourSet_subset`) | subsumed |
| `alpha_of_delta` | `alpha_of_delta` (`α = arccos(−d/R)`) | confirmed |
| `newman_contour_params`, `U_gext_holo` | `newman_region_params` (= `PNT.hregion_gNewman`) | subsumed |
| `Gdt_eq`, `Gdt_ptcont`, `U_agree`, `U_gtrunc_holo`, `Gdt_arc`, `Gdt_chord` | — | not ported: these are about the cut-off `gtrunc`; see finding 3 |

### `NewmanCutoff.v`

| Coq | Lean | Verdict |
|---|---|---|
| `cutprod_ptcont` | `continuous_mul_cutoff` | strengthened (no `0 ≤ c ≤ 1`) |
| `Rabs_Im_le3`, `Rabs_Re_le3` | `abs_re_im_le_norm` (mathlib) | subsumed |
| `PtcontC` (definition) | `ptcontC_iff_continuous`: Coq's `PtcontC` is `Continuous` | subsumed |
| `tcut_bounds`, `tcut_lip`, `tcut_ptcont`, `tcut_one`, `gtrunc_ptcont`, `gtrunc_CcontC` | — | not ported: cut-off artefact (finding 3). The mathematical content, `g` continuous on the truncated disc, is `PNT.differentiableOn_gNewman` |

### `NewmanKernelCut.v`

| Coq | Lean | Verdict |
|---|---|---|
| `PtcontC_add` | `continuous_sub_mul_add` | subsumed |
| `Cinv_ptcont_off0` | `continuousAt_inv_of_ne` (mathlib `continuousAt_inv₀`) | subsumed |
| `newman_kernel_holo` | `differentiableAt_newmanKernel` | confirmed |
| `chir_bounds`, `chir_one`, `chir_zero`, `chir_ptcont`, `Kcut_ptcont`, `Kcut_CcontC`, `Kcut_eq`, `Kcut_holo` | — | not ported: the cut kernel exists only to feed `PrimC`; Lean's deformation needs no primitive (finding 2) |

### `NewmanDeform.v`

| Coq | Lean | Verdict |
|---|---|---|
| `chord_to_arc` | `chord_eq_farArc` | confirmed (new proof route) |
| `cos_2PI_minus`, `sin_2PI_minus` | `cos_sin_two_pi_sub` (mathlib) | subsumed |
| `cos_le_far` | `cos_le_far` | confirmed |
| `arc_far_end` | `arc_far_end` | confirmed |
| `LeftDisk_convex`, `LeftDisk_open`, `d_le_Rr`, `G_CcontC`, `G_holo`, `V_base`, `V_arc`, `V_chord`, `Kcut_on_arc`, `Kcut_on_chord` | — | not ported: scaffolding of the primitive-based proof, which Lean does not use |

### `NewmanML.v`

| Coq | Lean | Verdict |
|---|---|---|
| `kern_bound` | `norm_newman_integrand_le` (both signs of `Re z`, and `Re z = 0`) | confirmed |
| `kern_nearaxis` | `norm_newman_integrand_nearaxis` | confirmed |
| `LTN_tail_ne`, `LTN_tail_left` | `norm_gT_left` (= `Newman.norm_gT_le_of_re_neg`, constant `B` for Coq's `2B`) | subsumed |
| `gext_LTN_bound` | `norm_sub_gT_right` (`sub_gT_eq_tail` + `norm_laplaceTail_le`) | subsumed |
| `seg_ML` | `chord_ML` (= `Newman.norm_chordIntegral_le`, `‖Q−P‖·M` for Coq's `2·M·‖Q−P‖`) | subsumed |
| `Cmod_newman_kernel_le` | `norm_newmanKernel_le` | strengthened (no hypotheses) |

### `NewmanE6.v` (E6)

| Coq | Lean | Verdict |
|---|---|---|
| `newman_bound`, `mid_bound`, `far_bound`, `piece_mid`, `piece_left1`, `piece_left2`, `piece_far`, `chord_split`, `chord_gT_deform` | `newman_bound_explicit` | strengthened (finding 1) |
| `left_bound`, `left_cos`, `Re_arc`, `Cmod_arcRc` | `norm_arcPiece_g_le` (+ `norm_newman_integrand_le` for the `g_T` half) | confirmed |
| `chord_g_bound`, `piece_chord`, `Cmod_QP`, `Cmod_chord_ge`, `Cmod_chord_le`, `Re_chord` | `norm_chord_g_le` | confirmed |
| `HPI`, `HB`, `HRR`, `dl_le_Rc`, `Gdt_split`, `Wg_CcontC`, `Wt_holo`, `Wt_CcontC`, `Ccont_sub`, `Hcg_wit`, `Hct_wit`, `Hfa_wit` | — | not ported: positivity one-liners, unfoldings, and continuity witnesses for Coq's proof-carrying `pathint` (mathlib's interval integral takes no witness) |

### `NewmanE7.v` (E7)

| Coq | Lean | Verdict |
|---|---|---|
| `exp_decay_below` | `exp_decay_below` | confirmed |
| `lintN_at0`, `Re_LTN0` | `gT_at_zero` (= `PNT.gT_zero`) | subsumed |
| `gext_LTN_cv` | `gT_zero_tendsto` (= `PNT.tendsto_integral_fNewman`) | subsumed (finding 4) |
| `newman_nf_cauchy` | `fNewman_integral_cauchy` | confirmed |
| `PNT` | `pnt_nat` (from `PNT.tendsto_piCount`) | subsumed |

## Headline statements

All of them are in `TDLean.PNT.NewmanBricks` and all are at tier **L1** (`[propext, Classical.choice, Quot.sound]`), like every neighbouring `Newman`/`PNT` module. No `sorry`, `axiom`, `opaque` or `native_decide` is used.

```lean
theorem newman_bound_explicit {f : ℝ → ℂ} {g : ℂ → ℂ} {B R α T d M : ℝ} {U : Set ℂ}
    (hfi : IntervalIntegrable f volume 0 T) (hB : ∀ t, 0 ≤ t → ‖f t‖ ≤ B) (hT : 0 ≤ T)
    (hint : ∀ z : ℂ, 0 < z.re →
      IntegrableOn (fun t : ℝ => f t * Complex.exp (-z * (t : ℂ))) (Ioi 0))
    (hgL : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ)))
    (hR : 0 < R) (hα : π / 2 < α) (hα2 : α ≤ π)
    (hU : IsOpen U) (hstar : StarAboutZero U) (h0 : (0 : ℂ) ∈ U)
    (hsub : contourSet R α ⊆ U) (hgd : DifferentiableOn ℂ g U)
    (hd : R * Real.cos α = -d) (hM : ∀ z : ℂ, |z.re| ≤ d → |z.im| ≤ R → ‖g z‖ ≤ M) :
    2 * π * ‖g 0 - gT f T 0‖
      ≤ 4 * π * B / R + 2 * π * M * d / R
        + 2 * M * R * (1 / d + 1 / R) * Real.exp (-(d * T))

theorem chord_eq_farArc {R α : ℝ} {W : ℂ → ℂ} (hR : 0 < R) (hα : π / 2 < α) (hα2 : α ≤ π)
    (hW : Differentiable ℂ W) :
    chordIntegral (fun z => W z * newmanKernel R z) (arcTop R α) (arcBot R α)
      = arcIntegralOn (fun z => W z * newmanKernel R z) R α (2 * π - α)

theorem newman_contour_gT … :
    truncContour (fun z => (g z - gT f T z) * Complex.exp (z * (T : ℂ)) * newmanKernel R z) R α
      = 2 * π * I * (g 0 - gT f T 0)

theorem fNewman_integral_cauchy :
    ∀ ε > 0, ∃ T0, 0 ≤ T0 ∧ ∀ a b : ℝ, T0 ≤ a → a ≤ b → |∫ t in a..b, fNewman t| < ε

theorem pnt_nat :
    Tendsto (fun N : ℕ => piCount N / ((N : ℝ) / Real.log N)) atTop (𝓝 1)
```

Non-vacuity witnesses:
- `newman_bound_explicit_nonvacuous`: all hypotheses of `newman_bound_explicit` hold at once;
- `continuous_mul_cutoff_nonvacuous`: the "cut-off vanishes nearby" branch, with a discontinuous `g`.

## What is not ported, and why

42 of the 105 results have no Lean counterpart. They fall into three groups:

1. **The cut-off layer (20).** `tcut`, `gtrunc`, `chir`, `Kcut` and every lemma about them. These are needed only because Coq's path integrals demand global continuity (finding 3). Porting them would reproduce an artefact of the bespoke `ComplexField` development, not mathematics.
2. **The scaffolding of the primitive-based deformation (10 in `NewmanDeform.v`).** This is the `LeftDisk` region and the path-in-region lemmas. Lean's deformation goes through the contour identity instead (finding 2).
3. **Proof plumbing in `NewmanE6.v` (12).** Positivity one-liners (`HPI`, `HB`, `HRR`), unfoldings (`Gdt_split`), and continuity witnesses that Coq's `pathint` takes as arguments (`Hcg_wit`, …). mathlib's interval integral takes no witness.

No Coq `Axiom`, `Admitted` or `Hypothesis` was turned into a Lean axiom. The Coq `Section` hypotheses of `NewmanContour`/`NewmanE6` are explicit theorem hypotheses in Lean. Most of them disappear (`Hagree`, `Hptc`, `Hstrip`).
