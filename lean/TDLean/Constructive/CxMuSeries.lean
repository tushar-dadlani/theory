/-
  TDLean.Constructive.CxMuSeries -- **`ζ(s) · Σ μ(n) n^{−s} = 1` on `Re s > 1`**.

  `μ` is the Möbius function through the INF monoid (`TDLean.Factor.FactorGraph.muNat`).
  * `muT s n = μ(n+1)(n+1)^{−s}`; `muT_dbound`: bounded like `ζ`'s terms, so `U(s) = Σ μ(n)n^{−s}` is a
    `dLim` (`Cx.muSer`).
  * `dconv_mu`: the Dirichlet product of `n^{−s}` and `μ(n)n^{−s}` is the unit sequence. In `c_n` every
    surviving term is `μ(e+1)(n+1)^{−s}` (`npow_mul`); after a swap, the `d`-sum picks the unique cofactor
    when `(e+1) ∣ (n+1)`; and `Σ_{e'∣n+1} μ(e') = [n = 0]` is Möbius inversion (`TDLean.Factor.mobius_inversion`).
  * **`zeta_muSer`: `ζ(s)·U(s) = 1`** (`Cx.dmul_lim`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDirMul
import TDLean.Constructive.CxMellin
import TDLean.Constructive.CxPoisson2
import TDLean.Factor.Mertens
import Mathlib.Tactic.Ring
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- An integer as a complex number. -/
abbrev cxInt (n : Int) : Cx := ofR (R.ofQ (ofInt n))

theorem cxInt_mul (a b : Int) : Eqv (cxInt a * cxInt b) (cxInt (a * b)) :=
  ⟨RE.eqv [] (e1 := .add (.mul (.const (ofInt a)) (.const (ofInt b))) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .const (ofInt (a * b))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring,
    RE.eqv [] (e1 := .add (.mul (.const (ofInt a)) (.const 0)) (.mul (.const 0) (.const (ofInt b)))) (e2 := .const 0) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

theorem cxInt_add (a b : Int) : Eqv (cxInt a + cxInt b) (cxInt (a + b)) :=
  ⟨RE.eqv [] (e1 := .add (.const (ofInt a)) (.const (ofInt b))) (e2 := .const (ofInt (a + b))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, ofInt]; push_cast; iring,
    RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => by
      show Q.Eqv (0 + 0) 0; decide⟩

theorem cxInt_zero : Eqv (cxInt 0) (ofR (R.ofQ 0)) := ⟨R.ofQ_eqv (by unfold Q.Eqv ofInt; decide), R.eqv_refl _⟩
theorem cxInt_one : Eqv (cxInt 1) (ofR (R.ofQ 1)) := ⟨R.ofQ_eqv (by unfold Q.Eqv ofInt; decide), R.eqv_refl _⟩

/-- A constant comparison: both sides are definitionally constant sequences. -/
theorem cle' {x y : R} {a b : Q} (hx : ∀ n, x.seq n = a) (hy : ∀ n, y.seq n = b) (h : Q.Le a b) : R.Le x y := by
  intro n; rw [hx, hy]; exact Q.le_trans h (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem norm_cxInt_mu (n : Nat) : R.Le (norm (cxInt (TDLean.Factor.FactorGraph.muNat n))) (R.ofQ 1) := by
  have h := TDLean.Factor.val_cases (TDLean.Factor.FactorGraph.muSym (TDLean.Factor.FactorGraph.ofNat n))
  change TDLean.Factor.FactorGraph.muNat n = 1 ∨ TDLean.Factor.FactorGraph.muNat n = -1 ∨
    TDLean.Factor.FactorGraph.muNat n = 0 at h
  rcases h with h | h | h <;> rw [h] <;>
  exact cle' (a := Q.abs (ofInt _) + Q.abs 0) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold Q.abs Q.Le ofInt; decide)

/-! ## The series `Σ μ(n) n^{−s}` -/

/-- `μ(n+1)(n+1)^{−s}`. -/
def muT (s : Cx) (n : Nat) : Cx := cxInt (TDLean.Factor.FactorGraph.muNat (n + 1)) * npow s n

theorem muT_dbound {j : Nat} {s : Cx} (hs : ZHalf j s) : DBound (muT s) 2 j := fun m =>
  R.le_trans (norm_mul_le_of (norm_cxInt_mu (m + 1))) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide))
    (npow_dbound hs m)) (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m]
      (e1 := .mul (.const 1) (.mul (.const (mq 2)) (.var 0))) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qringc)))

/-- **`U(s) = Σ μ(n) n^{−s}`** on `Re s ≥ 1 + 1/(j+1)`. -/
def muSer (j : Nat) (s : Cx) (hs : ZHalf j s) : Cx := dLim (muT s) (muT_dbound hs)

/-! ## The Dirichlet product is the unit sequence -/

/-- `Σ_{e<N} h(e+1)` as an integer sum. -/
theorem esum_cxInt_shift (h : Nat → Int) : ∀ N, Eqv (esum (fun e => cxInt (h (e + 1))) N) (cxInt (TDLean.Factor.zsum h N))
  | 0 => eqv_symm cxInt_zero
  | N + 1 => eqv_trans (add_respects (esum_cxInt_shift h N) (eqv_refl _)) (cxInt_add _ _)

/-- The `d`-sum picks the unique cofactor. -/
theorem dsum_pick (G : Cx) (n e : Nat) :
    Eqv (esum (fun d => cond (decide ((d + 1) * (e + 1) = n + 1)) G (ofR (R.ofQ 0))) (n + 1))
      (cond (decide ((n + 1) % (e + 1) = 0)) G (ofR (R.ofQ 0))) := by
  by_cases h : (n + 1) % (e + 1) = 0
  · rw [decide_eq_true h]
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, Nat.mul_zero] at hc; omega
      · exact h0
    have hcle : c ≤ n + 1 := by
      have : c * 1 ≤ c * (e + 1) := Nat.mul_le_mul_left c (by omega)
      rw [Nat.mul_comm (e + 1)] at hc; omega
    refine eqv_trans (esum_single (q := c - 1) (n + 1) (by omega) (fun d _ hd => ?_)) ?_
    · have hne : ¬ ((d + 1) * (e + 1) = n + 1) := fun he => hd (by
        have h2 : (d + 1) * (e + 1) = c * (e + 1) := by rw [he, hc, Nat.mul_comm]
        have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos e) h2
        omega)
      rw [decide_eq_false hne]; exact eqv_refl _
    · rw [decide_eq_true (by rw [hc, Nat.sub_add_cancel hc1, Nat.mul_comm])]; exact eqv_refl _
  · rw [decide_eq_false h]
    refine esum_zero (fun d _ => ?_) (n + 1) (Nat.le_refl _)
    have hne : ¬ ((d + 1) * (e + 1) = n + 1) := fun he => h (Nat.mod_eq_zero_of_dvd ⟨d + 1, by rw [← he, Nat.mul_comm]⟩)
    rw [decide_eq_false hne]; exact eqv_refl _

/-- **`c_n = [n = 0]`**: `Σ_{(d+1)(e+1) = n+1} (d+1)^{−s} μ(e+1)(e+1)^{−s} = [n = 0]`. -/
theorem dconv_mu (s : Cx) (n : Nat) : Eqv (dconv (npow s) (muT s) n) (cxInt (if n = 0 then 1 else 0)) := by
  -- each surviving term is `μ(e+1) (n+1)^{−s}`
  have h1 : Eqv (dconv (npow s) (muT s) n)
      (esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1))
        (cxInt (TDLean.Factor.FactorGraph.muNat (e + 1)) * npow s n) (ofR (R.ofQ 0))) (n + 1)) (n + 1)) := by
    refine esum_congr (fun d _ => esum_congr (fun e _ => ?_) _ (Nat.le_refl _)) _ (Nat.le_refl _)
    by_cases h : (d + 1) * (e + 1) = n + 1
    · rw [decide_eq_true h]
      show Eqv (npow s d * (cxInt _ * npow s e)) (cxInt _ * npow s n)
      have hn : d + e + d * e = n := by
        have : (d + 1) * (e + 1) = d * e + d + e + 1 := by iring
        omega
      refine eqv_trans (eqv_trans (mul_respects (eqv_refl _) (mul_comm' _ _)) ?_) (mul_comm' _ _)
      refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects ?_ (eqv_refl _))
      exact eqv_trans (npow_mul s d e) (by rw [hn]; exact eqv_refl _)
    · rw [decide_eq_false h]; exact eqv_refl _
  refine eqv_trans h1 (eqv_trans (esum_swap _ (n + 1) (n + 1)) ?_)
  -- the `d`-sum, then the factor `(n+1)^{−s}`
  refine eqv_trans (esum_congr (fun e _ => dsum_pick _ n e) _ (Nat.le_refl _)) ?_
  have h2 : Eqv (esum (fun e => cond (decide ((n + 1) % (e + 1) = 0)) (cxInt (TDLean.Factor.FactorGraph.muNat (e + 1)) * npow s n)
      (ofR (R.ofQ 0))) (n + 1))
      (esum (fun e => cxInt ((fun d => if (n + 1) % d = 0 then TDLean.Factor.FactorGraph.muNat d else 0) (e + 1)) * npow s n) (n + 1)) := by
    refine esum_congr (fun e _ => ?_) _ (Nat.le_refl _)
    by_cases h : (n + 1) % (e + 1) = 0
    · rw [decide_eq_true h]; show Eqv _ (cxInt (if (n + 1) % (e + 1) = 0 then _ else 0) * npow s n); rw [if_pos h]; exact eqv_refl _
    · rw [decide_eq_false h]; show Eqv _ (cxInt (if (n + 1) % (e + 1) = 0 then _ else 0) * npow s n); rw [if_neg h]
      exact eqv_symm (eqv_trans (mul_respects cxInt_zero (eqv_refl _)) (zero_mul_eqv _))
  refine eqv_trans h2 (eqv_trans (esum_mul_right
    (fun e => cxInt ((fun d => if (n + 1) % d = 0 then TDLean.Factor.FactorGraph.muNat d else 0) (e + 1))) (npow s n) (n + 1)) ?_)
  refine eqv_trans (mul_respects (esum_cxInt_shift (fun d => if (n + 1) % d = 0 then TDLean.Factor.FactorGraph.muNat d else 0)
    (n + 1)) (eqv_refl _)) ?_
  rw [← TDLean.Factor.dsum_eq_range TDLean.Factor.FactorGraph.muNat (Nat.succ_pos n), TDLean.Factor.mobius_inversion (Nat.succ_pos n)]
  by_cases hn : n = 0
  · subst hn; rw [if_pos rfl, if_pos rfl]
    exact eqv_trans (mul_respects (eqv_refl _) (npow_zero s)) (mul_one _)
  · rw [if_neg (by omega), if_neg hn]
    exact eqv_trans (mul_respects cxInt_zero (eqv_refl _)) (eqv_trans (zero_mul_eqv _) (eqv_symm cxInt_zero))

theorem rpowNeg_zero (σ : R) : R.Eqv (R.rpowNeg σ 0) (R.ofQ 1) :=
  R.eqv_trans (R.exp_respects (R.eqv_trans (R.neg_respects (R.eqv_trans (R.mul_respects (R.eqv_refl σ) R.lnat_zero)
    (RE.eqv [σ] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qringc)))
    (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by show Q.Eqv (-0) 0; decide))) R.exp_zero

theorem norm_cxInt_delta (n : Nat) : R.Le (norm (cxInt (if n = 0 then 1 else 0))) (R.ofQ (mq 1) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  by_cases hn : n = 0
  · subst hn; rw [if_pos rfl]
    refine R.le_trans (cle' (y := R.ofQ 1) (a := Q.abs (ofInt 1) + Q.abs 0) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold Q.abs Q.Le ofInt; decide)) ?_
    exact R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (rpowNeg_zero _))
      (RE.eqv [] (e1 := .mul (.const (mq 1)) (.const 1)) (e2 := .const 1) fun _ => by show Q.Eqv (mq 1 * 1) 1; decide)))
  · rw [if_neg hn]
    refine R.le_trans (cle' (y := R.ofQ 0) (a := Q.abs (ofInt 0) + Q.abs 0) (b := 0) (fun _ => rfl) (fun _ => rfl) (by unfold Q.abs Q.Le ofInt; decide)) ?_
    exact R.mul_nonneg (R.ofQ_le (ofInt_nonneg 1)) (R.exp_nonneg _)

/-- The unit sequence is bounded. -/
theorem dconv_dbound (s : Cx) : DBound (dconv (npow s) (muT s)) 1 0 := fun n =>
  R.le_of_eqv_of_le (norm_respects (dconv_mu s n)) (norm_cxInt_delta n)

theorem dsum_dconv (s : Cx) : ∀ N, Eqv (dsum (dconv (npow s) (muT s)) N) (ofR (R.ofQ 1))
  | 0 => eqv_trans (dconv_mu s 0) cxInt_one
  | N + 1 => eqv_trans (add_respects (dsum_dconv s N) (dconv_mu s (N + 1)))
      (eqv_trans (add_respects (eqv_refl _) cxInt_zero) (eqv_symm (add_zero' _)))

theorem one_sub_one : Eqv (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun _ => by show Q.Eqv (1 + -1) 0; decide,
    RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => by show Q.Eqv (0 + -0) 0; decide⟩

theorem dLim_dconv (s : Cx) : Eqv (dLim (dconv (npow s) (muT s)) (dconv_dbound s)) (ofR (R.ofQ 1)) :=
  dLim_eqv_of (dconv_dbound s) (C := 0) (fun _ => 0) fun k N _ => by
    refine R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (dsum_dconv s N) (eqv_refl _))
      one_sub_one))) (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .const (ofInt ((0 : Nat) : Int) * invSucc k))
        fun _ => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, ofInt, invSucc,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))

/-- **`ζ(s) · Σ μ(n) n^{−s} = 1`** on `Re s ≥ 1 + 1/(j+1)`. -/
theorem zeta_muSer {j : Nat} {s : Cx} (hs : ZHalf j s) : Eqv (zeta j s hs * muSer j s hs) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_symm (dLim_zeta hs)) (eqv_refl _))
    (eqv_trans (dmul_lim (npow_dbound hs) (muT_dbound hs) (dconv_dbound s)) (dLim_dconv s))

end Cx

end TDLean.Constructive
