/-
  TDLean.Constructive.CxPlanch5 -- **P1e (Selberg): equally spaced frequencies**.

  For the Riemann nodes `x_j` of `[−S, S]` with `SWP` steps (spacing `2/(WP)`) and `E + 1 = W²`, the Gaussian kernel at
  `x_j − x_l` is `≤ e^{1/4}e^{−|j−l|/(2P)}(16W + ε) + ε` (`gker_spaced`), so its row sums are `≤ R₀ = 2(2P+1)e^{1/4}(16W+ε)
  + (J+1)ε` and **`|∫ e^{−t²/W²}|Σ_j a_j e^{itx_j/2}|² dt| ≤ R₀ Σ_j |a_j|²`** (`gmvt_spaced`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPlanch4

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `−d²/(4P²) ≤ 1/4 − d/(2P)`, i.e. `(d − P)² ≥ 0`. -/
theorem sq_dist_q (d P : Nat) (hP : 1 ≤ P) :
    Q.Le (mq d * invSucc (2 * P - 1) + -(invSucc 3)) (mq (d * d) * invSucc (4 * P * P - 1)) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast
  have h1 : ((2 * P - 1 : Nat) : Int) + 1 = 2 * (P : Int) := by omega
  have h2 : ((4 * P * P - 1 : Nat) : Int) + 1 = 4 * (P : Int) * P := by
    have : 1 ≤ 4 * P * P := by have := Nat.mul_le_mul (show 1 ≤ 4 * P by omega) hP; omega
    push_cast [Int.natCast_sub this]; iring
  rw [h1, h2]
  have hk : 0 ≤ ((d : Int) - P) * ((d : Int) - P) := isq_nonneg _
  have e : (d : Int) * d * 1 * (1 * (2 * P) * 4) - ((d : Int) * 1 * 4 + -1 * (1 * (2 * P))) * (1 * (4 * P * P)) =
      (8 * (P : Int)) * (((d : Int) - P) * ((d : Int) - P)) := by iring
  have hP0 : (0 : Int) ≤ 8 * (P : Int) := by omega
  have := Int.mul_nonneg hP0 hk
  omega

/-- `e^{−d²/(4P²)} ≤ e^{1/4}·ρ^d`, `ρ = e^{−1/(2P)}`. -/
theorem exp_sq_le (d P : Nat) (hP : 1 ≤ P) :
    R.Le (R.exp (-R.ofQ (mq (d * d) * invSucc (4 * P * P - 1))))
      (R.exp (R.ofQ (invSucc 3)) * R.pw (R.exp (-(R.ofQ (invSucc (2 * P - 1))))) d) := by
  refine R.le_trans (R.exp_mono ?_) (R.le_of_eqv (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_neg_mq_mul _ d))))
  refine R.le_trans (R.neg_le_neg (R.ofQ_le (sq_dist_q d P hP))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .neg (.const (mq d * invSucc (2 * P - 1) + -(invSucc 3))))
    (e2 := .add (.const (invSucc 3)) (.neg (.mul (.const (mq d)) (.const (invSucc (2 * P - 1)))))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast; iring

/-- The `j`-th Riemann node of `[−S, S]` with `Nn + 1` steps. -/
abbrev xnode (S Nn j : Nat) : R := R.ofQ (R.pt (-mq S) (mq S) Nn j)

theorem ndist_sq (j l : Nat) : ((ndist j l : Nat) : Int) * (ndist j l : Nat) = ((j : Int) - l) * ((j : Int) - l) := by
  show (((if l ≤ j then j - l else l - j : Nat)) : Int) * ((if l ≤ j then j - l else l - j : Nat) : Int) = _
  by_cases h : l ≤ j
  · rw [if_pos h]; push_cast [Int.natCast_sub h]; iring
  · rw [if_neg h]; push_cast [Int.natCast_sub (show j ≤ l by omega)]; iring

/-- **The exponent at the nodes**: `aY² = |j − l|²/(4P²)` when `E + 1 = W²` and the spacing is `2/(WP)`. -/
theorem aY_spaced {E W S P Nn : Nat} (hE : E + 1 = W * W) (hN : Nn + 1 = S * W * P) (hS : 1 ≤ S) (hW : 1 ≤ W) (hP : 1 ≤ P)
    (j l : Nat) :
    R.Eqv (R.ofQ (invSucc E) * (gY E (xnode S Nn j + -xnode S Nn l) * gY E (xnode S Nn j + -xnode S Nn l)))
      (R.ofQ (mq (ndist j l * ndist j l) * invSucc (4 * P * P - 1))) := by
  have hE' : (E : Int) + 1 = (W : Int) * W := by have := congrArg (fun n : Nat => (n : Int)) hE; push_cast at this; exact this
  have hN' : (Nn : Int) + 1 = (S : Int) * W * P := by have := congrArg (fun n : Nat => (n : Int)) hN; push_cast at this; exact this
  have h4 : ((4 * P * P - 1 : Nat) : Int) + 1 = 4 * (P : Int) * P := by
    have : 1 ≤ 4 * P * P := by have := Nat.mul_le_mul (show 1 ≤ 4 * P by omega) hP; omega
    push_cast [Int.natCast_sub this]; iring
  have hd := ndist_sq j l
  generalize ndist j l = d at hd ⊢
  refine RE.eqv [] (e1 := .mul (.const (invSucc E)) (.mul
      (.neg (.mul (.add (.const (R.pt (-mq S) (mq S) Nn j)) (.neg (.const (R.pt (-mq S) (mq S) Nn l)))) (.const (mq (E + 1) * invSucc 3))))
      (.neg (.mul (.add (.const (R.pt (-mq S) (mq S) Nn j)) (.neg (.const (R.pt (-mq S) (mq S) Nn l)))) (.const (mq (E + 1) * invSucc 3))))))
    (e2 := .const (mq (d * d) * invSucc (4 * P * P - 1))) fun _ => ?_
  simp only [RE.ev]
  unfold Q.Eqv R.pt R.step mq ofInt invSucc
  simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, sub_def]
  push_cast
  rw [h4]
  have hNn : ((Nn : Int) + 1) = (S : Int) * W * P := hN'
  rw [hd, hNn, hE']
  iring

theorem ndist_comm (j l : Nat) : ndist j l = ndist l j := by
  show (if l ≤ j then j - l else l - j) = (if j ≤ l then l - j else j - l)
  by_cases h1 : l ≤ j
  · by_cases h2 : j ≤ l
    · rw [if_pos h1, if_pos h2]; omega
    · rw [if_pos h1, if_neg h2]
  · rw [if_neg h1, if_pos (by omega)]

/-- The nodes, clamped at `Nn`. -/
abbrev xn (S Nn j : Nat) : R := xnode S Nn (min j Nn)

theorem pt_le_S (S Nn i : Nat) (hi : i ≤ Nn + 1) : Q.Le (R.pt (-mq S) (mq S) Nn i) (mq S) := by
  unfold Q.Le R.pt R.step mq ofInt invSucc
  simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, sub_def]
  push_cast
  have h := Int.mul_le_mul_of_nonneg_right (show (i : Int) ≤ (Nn : Int) + 1 by omega) (Int.natCast_nonneg S)
  have e1 : (-(S : Int) * (1 * (1 * ((Nn : Int) + 1))) + (i : Int) * (((S : Int) * 1 + - -(S : Int) * 1) * 1) * 1) * 1 =
      2 * ((i : Int) * S) - ((Nn : Int) + 1) * S := by iring
  have e2 : (S : Int) * (1 * (1 * (1 * ((Nn : Int) + 1)))) = ((Nn : Int) + 1) * S := by iring
  rw [e1, e2]; omega

theorem S_le_pt (S Nn i : Nat) : Q.Le (-mq S) (R.pt (-mq S) (mq S) Nn i) := by
  unfold Q.Le R.pt R.step mq ofInt invSucc
  simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, sub_def]
  push_cast
  have h := Int.mul_nonneg (Int.natCast_nonneg i) (Int.natCast_nonneg S)
  have e1 : (-(S : Int) * (1 * (1 * ((Nn : Int) + 1))) + (i : Int) * (((S : Int) * 1 + - -(S : Int) * 1) * 1) * 1) * 1 =
      2 * ((i : Int) * S) - ((Nn : Int) + 1) * S := by iring
  have e2 : -(S : Int) * (1 * (1 * (1 * ((Nn : Int) + 1)))) = -(((Nn : Int) + 1) * S) := by iring
  rw [e1, e2]; omega

theorem xnode_abs (S Nn i : Nat) (hi : i ≤ Nn + 1) : R.Le (R.abs (xnode S Nn i)) (R.ofQ (mq S)) :=
  R.abs_le_of_both (R.ofQ_le (pt_le_S S Nn i hi)) (R.le_trans (R.neg_le_neg (R.ofQ_le (S_le_pt S Nn i)))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-mq S))) (e2 := .const (mq S)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))

/-- `|x_j − x_l| ≤ 2S`. -/
theorem xn_diff (S Nn j l : Nat) : R.Le (R.abs (xn S Nn j + -xn S Nn l)) (R.ofQ (mq (2 * S))) := by
  have h1 := xnode_abs S Nn (min j Nn) (by have := Nat.min_le_right j Nn; omega)
  have h2 := xnode_abs S Nn (min l Nn) (by have := Nat.min_le_right l Nn; omega)
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add h1 (R.le_of_eqv_of_le (R.abs_neg_eqv _) h2)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (mq S)) (.const (mq S))) (e2 := .const (mq (2 * S))) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring

section Spaced
variable {E W q N S P Nn : Nat} (hE : E + 1 = W * W) (hW : 1 ≤ W) (hN : N + 1 = q * W + W) (hEN : E ≤ N)
  (hNn : Nn + 1 = S * W * P) (hS : 1 ≤ S) (hP : 1 ≤ P)

/-- `ρ = e^{−1/(2P)}`. -/
abbrev rhoP (P : Nat) : R := R.exp (-(R.ofQ (invSucc (2 * P - 1))))

/-- `A = e^{1/4}(16W + ε)`. -/
abbrev Aker (W E N : Nat) : R := R.exp (R.ofQ (invSucc 3)) * (R.ofQ (mq (16 * W)) + gw8 E N)

/-- The kernel bound `g_{jl} = A ρ^{|j−l|} + ε`. -/
abbrev gsp (W E N P : Nat) (j l : Nat) : R := Aker W E N * R.pw (rhoP P) (ndist j l) + gw8 E N

/-- The row-sum constant `R₀ = 2(2P+1)A + (J+1)ε`. -/
abbrev R0sp (W E N P J : Nat) : R :=
  Aker W E N * R.ofQ (mq (2 * P - 1 + 2)) + Aker W E N * R.ofQ (mq (2 * P - 1 + 2)) + R.ofQ (mq (J + 1)) * gw8 E N

theorem Aker_nonneg (W E N : Nat) : R.Le (R.ofQ 0) (Aker W E N) :=
  R.mul_nonneg (R.exp_nonneg _) (R.add_nonneg' (R.ofQ_le (ofInt_nonneg _)) (gw8_nonneg E N))

theorem gsp_nonneg (W E N P j l : Nat) : R.Le (R.ofQ 0) (gsp W E N P j l) :=
  R.add_nonneg' (R.mul_nonneg (Aker_nonneg W E N) (pw_nonneg' (R.exp_nonneg _) _)) (gw8_nonneg E N)

theorem gsp_row (W E N P J j : Nat) : R.Le (R.sumR (fun l => gsp W E N P j l) J) (R0sp W E N P J) := by
  have hA := Aker_nonneg W E N
  have hF : ∀ n, R.Le (R.sumR (fun m => Aker W E N * R.pw (rhoP P) m) n) (Aker W E N * R.ofQ (mq (2 * P - 1 + 2))) := fun n =>
    R.le_trans (R.le_of_eqv (R.sumR_smul _ _ n)) (R.mul_le_mul_left' hA (geo_bound (2 * P - 1) n))
  have hd := dist_sum_le (fun m => Aker W E N * R.pw (rhoP P) m) (fun m => R.mul_nonneg hA (pw_nonneg' (R.exp_nonneg _) m)) hF j J
  refine R.le_trans (R.le_of_eqv (R.sumR_add _ _ J)) (R.add_le_add hd (R.le_of_eqv (R.sumR_constR _ J)))

theorem gsp_col (W E N P J l : Nat) : R.Le (R.sumR (fun j => gsp W E N P j l) J) (R0sp W E N P J) := by
  refine R.le_trans (R.le_of_eqv (R.sumR_congr fun j _ => ?_)) (gsp_row W E N P J l)
  show R.Eqv (Aker W E N * R.pw (rhoP P) (ndist j l) + gw8 E N) (Aker W E N * R.pw (rhoP P) (ndist l j) + gw8 E N)
  rw [ndist_comm]; exact R.eqv_refl _

include hE hW hN hEN hNn hS hP in
/-- **The kernel at the nodes**: `|G(x_j − x_l)| ≤ Aρ^{|j−l|} + ε` for `j, l ≤ Nn`. -/
theorem gker_spaced {M : Nat} (hM : N + 1 ≤ M) (j l : Nat) (hj : j ≤ Nn) (hl : l ≤ Nn) :
    R.Le (norm (intI (gPh E (xn S Nn j + -xn S Nn l)) (gPh_loc E _ (xn_diff S Nn j l) M) (negmq_abs_le' hM) (mq_abs_le' hM)))
      (gsp W E N P j l) := by
  have hY := gY_bd E (2 * S) (xn S Nn j + -xn S Nn l) (R.le_trans (xn_diff S Nn j l) (R.ofQ_le (by
    unfold Q.Le mq ofInt; push_cast; omega)))
  refine R.le_trans (gker_bd hE hW hN hEN _ (xn_diff S Nn j l) hY hM) (R.add_le_add ?_ (R.le_refl _))
  have hmj : min j Nn = j := Nat.min_eq_left hj
  have hml : min l Nn = l := Nat.min_eq_left hl
  have ea := aY_spaced hE hNn hS hW hP (min j Nn) (min l Nn)
  rw [hmj, hml] at ea
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (16 * W)) + gw8 E N) := R.add_nonneg' (R.ofQ_le (ofInt_nonneg _)) (gw8_nonneg E N)
  refine R.le_trans (R.mul_le_mul_nonneg (b := R.exp (R.ofQ (invSucc 3)) * R.pw (rhoP P) (ndist j l)) ?_ hC) (R.le_of_eqv ?_)
  · show R.Le (R.exp (-(R.ofQ (invSucc E) * (gY E (xnode S Nn (min j Nn) + -xnode S Nn (min l Nn)) *
      gY E (xnode S Nn (min j Nn) + -xnode S Nn (min l Nn)))))) _
    rw [hmj, hml]
    exact R.le_trans (R.exp_mono (R.le_of_eqv (R.neg_respects ea))) (exp_sq_le (ndist j l) P hP)
  · exact RE.eqv [R.exp (R.ofQ (invSucc 3)), R.pw (rhoP P) (ndist j l), R.ofQ (mq (16 * W)) + gw8 E N]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) fun _ => by
        simp only [RE.ev]; qeqA

include hE hW hN hEN hNn hS hP in
/-- **The Gaussian mean-value inequality at the nodes**: `|∫ e^{−t²/W²}|Σ_j a_j e^{itx_j/2}|²| ≤ R₀ Σ_j |a_j|²`. -/
theorem gmvt_spaced (a : Nat → Cx) (J : Nat) (hJ : J ≤ Nn) {M : Nat} (hM : N + 1 ≤ M) {ω : Nat → Nat}
    (h : UCI (fun t => gEa (R.ofQ (invSucc E)) t * (TSh a (xn S Nn) J t * conj (TSh a (xn S Nn) J t))) M ω) :
    R.Le (norm (intI _ h (negmq_abs_le' hM) (mq_abs_le' hM))) (R0sp W E N P J * R.sumR (fun j => norm (a j) * norm (a j)) J) :=
  gmvt_le E a (xn S Nn) J (xn_diff S Nn) h (negmq_abs_le' hM) (mq_abs_le' hM) (gsp W E N P) (gsp_nonneg W E N P)
    (fun j l hj hl => gker_spaced hE hW hN hEN hNn hS hP hM j l (by omega) (by omega))
    (fun j _ => gsp_row W E N P J j) (fun l _ => gsp_col W E N P J l)

end Spaced

end Cx

end TDLean.Constructive
