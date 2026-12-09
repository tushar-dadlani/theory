import TDLean.Millennium.BSDRVZQ3
import TDLean.Millennium.BSDRVZB3

/-!
# Route T, M1, piece (b5), part 5: the whole-line bridge for the real classes, choice-free

The `b = 0` mirror of `BSDRVZB2`/`BSDRVZB3`. For a real class `g = a mod Q` (`0 < a < Q`) and any left package `L`:

* **`jl_point0`**: `G(x + κ) = e^κ (1/N)(R₀_M(x) + (G⁺_M(x) + G⁻_M(x)))` for `|x| ≤ M` (`jlG_eq`, `jPhi_lat`,
  `BSDRVZQ3.jrows0`);
* **`jl_class0`**: `JlinePE sc (clsT Q a 0) _ L = e^κ · jV0` (truncation, the real shift by `κ`, `jG_lim0`);
* **`jl_class0_T`**: at the self-dual scale, `JlinePE … (clsLeft sc (scDual …) …) = √3 (V₀ + (V⁺ + V⁻))`,
  `V₀ = rrV0` (`π V₀ = cot(2πa/(2Q))`, `rr_V0_cot`);
* **`jl_hJ_of0`**: `hJ` for a real class from `π (V₀ + (V⁺ + V⁻)) = Re E`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

section Cls0

variable (sc : ScaleE) {Q a : ℕ} (hQ : 0 < Q) (ha : a < Q) (ha0 : 0 < a)
  (L : ClsLeft sc (clsT Q a 0) (clsT_bd hQ a 0))

include ha in
/-- **The glued integrand in the row variable**: `G(x + κ) = e^κ jG0_M(x)` (real class) for `|x| ≤ M`. -/
theorem jl_point0 (M : ℕ) {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    Eqv (jlG L (x + jκ sc)) (ofR (R.exp (jκ sc)) * jG0 Q a M x) := by
  refine eqv_trans (jlG_eq L _) ?_
  have eP : Eqv (MCx.Phi (clsT Q a 0) (clsT_bd hQ a 0) (x + jκ sc + -sc.ℓ))
      (SXT.LatS (Q * 2 * 1) 0 2 (AD.TL (lamI Q a 0)) x) :=
    eqv_trans (MCx.Phi_respects _ _ (jκ_e1 x sc.ℓ (R.lnat 3) jκd))
      (eqv_trans (jPhi_lat hQ a 0 _) (SXT.LatS_resp _ _ _ _ (jκ_e2 x)))
  refine eqv_trans (mul_respects (jl_exp_split x (jκ sc)) eP) (eqv_trans (jl_rearr _ _ _) ?_)
  exact mul_respects (eqv_refl _) (jrows0 hQ ha M hx)

include ha ha0 in
/-- **The whole-line integral of a real class**: `∫_ℝ eᵘ Ψ_{c_g}(u) du = e^κ · jV0` (`b = 0`, `0 < a < Q`). -/
theorem jl_class0 : Eqv (JlinePE sc (clsT Q a 0) (clsT_bd hQ a 0) L) (ofR (R.exp (jκ sc)) * jV0 ha0 ha) := by
  have hU := jlG_locuc L
  have hD := jlG_decay L
  refine eqv_trans (eqv_symm (jlG_LInt L)) (eqv_of_norm_sub (R.le_of_le_add_small (c := 6) fun k => ?_))
  obtain ⟨Rb, hRb⟩ : ∃ Rb, R.bound (jκ sc) = Rb := ⟨_, rfl⟩
  have hr : R.Le (R.abs (jκ sc)) (R.ofQ (mq Rb)) := hRb ▸ R.abs_le_bound _
  obtain ⟨E, hE⟩ : ∃ E, cxM (ofR (R.exp (jκ sc))) = E := ⟨_, rfl⟩
  have hX : R.Le (norm (ofR (R.exp (jκ sc)))) (R.ofQ (mq E)) := hE ▸ norm_le_cxM _
  obtain ⟨N0, hN0⟩ := jG_lim0 ha0 ha (E * (k + 1))
  obtain ⟨P, hP⟩ : ∃ P, 4 * jlK L * (Rb + 1) * (k + 1) = P := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, dμ (2 * jlK L) 0 k + N0 + P + Rb + 2 = N := ⟨_, rfl⟩
  -- truncation of the line integral to `[−(N+1), N+1]`
  have b1 := LInt_trunc hU hD k N (by omega)
  -- the real shift by `κ`
  have hf : UCI (jlG L) (N + 1 + (Rb + 1)) (jlω L (N + 1 + (Rb + 1))) := hU _
  have b2 := intI_shiftR_close (S := N + 1) (Rb := Rb) hf (fun x y h => jlG_resp L h) (jκ sc) hr (by omega) (by omega)
    (Be := R.ofQ (mq (jlK L)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) (N + 1 - (Rb + 1)))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (fun u hu _ => hD _ u hu)
  have b2' := R.le_trans b2 (jl_tail (jlK L) Rb k (N + 1 - (Rb + 1)) P hP (by omega))
  have eT : Eqv (intI (jlG L) hf (negmq_abs_le' (show N + 1 ≤ N + 1 + (Rb + 1) by omega))
      (mq_abs_le' (show N + 1 ≤ N + 1 + (Rb + 1) by omega)))
      (intI (jlG L) (hU (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))) :=
    intI_congr _ _ _ _ _ _ fun _ => eqv_refl _
  -- the shifted integrand is `e^κ jG`
  have U1 := uci_rshift hf (jκ sc) hr (show N + 1 + Rb ≤ N + 1 + (Rb + 1) by omega)
  have U2 := uci_cmul (ofR (R.exp (jκ sc))) (jG0_uci Q a (N + 1))
  have pt : jlPt (N + 1) (fun x => jlG L (x + jκ sc)) (fun x => ofR (R.exp (jκ sc)) * jG0 Q a (N + 1) x) :=
    fun q h1 h2 => jl_point0 sc hQ ha L (N + 1) (jl_qabs h1 h2)
  have e1 := intI_congr_on U1 U2 (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))
    (jl_hab (N + 1)) pt
  have e2 := intI_cmul (ofR (R.exp (jκ sc))) (jG0_uci Q a (N + 1)) U2 (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))
  have hSX := eqv_trans e1 e2
  have b3 := hN0 (N + 1) (by omega)
  generalize intI (jlG L) (hU (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) = T at b1 eT
  generalize intI (jlG L) hf (negmq_abs_le' (show N + 1 ≤ N + 1 + (Rb + 1) by omega))
      (mq_abs_le' (show N + 1 ≤ N + 1 + (Rb + 1) by omega)) = T' at b2' eT
  generalize intI (fun x => jlG L (x + jκ sc)) (uci_rshift hf (jκ sc) hr (show N + 1 + Rb ≤ N + 1 + (Rb + 1) by omega))
      (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) = Sh at b2' hSX
  generalize intI (jG0 Q a (N + 1)) (jG0_uci Q a (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) = I at b3 hSX
  generalize LInt (jlG L) hU hD = A at b1 ⊢
  generalize ofR (R.exp (jκ sc)) = X at hX hSX ⊢
  generalize jV0 ha0 ha = V at b3 ⊢
  have c2 : R.Le (norm (-(X * I + -T))) (R.ofQ (invSucc k)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) (norm_respects (add_respects (eqv_symm hSX) (neg_respects (eqv_symm eT)))))
      b2'
  have c3 : R.Le (norm (X * (I + -V))) (R.ofQ (invSucc k)) := R.le_trans (norm_mul_le_of hX) (jl_E_le E k b3)
  exact R.le_of_eqv_of_le (norm_respects (jl_alg A T X I V)) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add b1 (R.le_trans (norm_add_le _ _) (R.add_le_add c2 c3))) (R.le_of_eqv (jl_sum k))))

end Cls0

/-- **The whole-line real class integral at the self-dual scale**: `∫_ℝ eᵘ Ψ_{c_g}(u) du = √3 (V₀ + (V⁺ + V⁻))`,
with the left package of `t1aAgg_of_linesT`. -/
theorem jl_class0_T (sc : ScaleE) {Q : ℕ} (hQ : 0 < Q)
    (hℓ : R.Eqv sc.ℓ (R.lnat (Q - 1) + R.ofQ (invSucc 1) * (R.lnat 2 + -R.lnat 31))) {a : ℕ}
    (ha : a < Q) (ha0 : 0 < a) :
    Eqv (JlinePE sc (clsT Q a 0) (clsT_bd hQ a 0) (clsLeft sc (scDual sc Q (ell_le_2Q hℓ)) hQ a 0 (R.eqv_refl _)))
      (ofR s3 * (rrV0 (j0_hc0 ha0) (j0_hc ha) + (rsVal (jP Q) jα0 (jφ_bd Q a 0 true) + rsVal (jP Q) jα0 (jφ_bd Q a 0 false)))) :=
  eqv_trans (jl_class0 sc hQ ha ha0 _) (jl_alg_T _ _ _ _ (jκ_exp hQ hℓ))

/-- **`hJ` for a real class** from `π (V₀ + (V⁺ + V⁻)) = Re E`. -/
theorem jl_hJ_of0 (sc : ScaleE) {Q : ℕ} (hQ : 0 < Q)
    (hℓ : R.Eqv sc.ℓ (R.lnat (Q - 1) + R.ofQ (invSucc 1) * (R.lnat 2 + -R.lnat 31))) {a : ℕ}
    (ha : a < Q) (ha0 : 0 < a) (E : Cx)
    (hV : Eqv (piC * (rrV0 (j0_hc0 ha0) (j0_hc ha) + (rsVal (jP Q) jα0 (jφ_bd Q a 0 true) + rsVal (jP Q) jα0 (jφ_bd Q a 0 false))))
      (ofR E.re)) :
    Eqv (piC * JlinePE sc (clsT Q a 0) (clsT_bd hQ a 0) (clsLeft sc (scDual sc Q (ell_le_2Q hℓ)) hQ a 0 (R.eqv_refl _)))
      (ofR s3 * ofR E.re) := by
  refine eqv_trans (mul_respects (eqv_refl _) (jl_class0_T sc hQ hℓ ha ha0)) ?_
  refine eqv_trans (CE.eqv [piC, ofR s3, rrV0 (j0_hc0 ha0) (j0_hc ha) + (rsVal (jP Q) jα0 (jφ_bd Q a 0 true) + rsVal (jP Q) jα0 (jφ_bd Q a 0 false))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun _ => by cering) (fun _ => by cering)) ?_
  exact mul_respects (eqv_refl _) hV

end TDLean.Millennium.BSD.RVZ

-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_point0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_point0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_class0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_class0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_class0_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_class0_T

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_hJ_of0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_hJ_of0
