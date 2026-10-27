/-
  TDLean.Constructive.CxCountMain -- **C5 (Selberg): the counting inequality for sliding windows of an integral**.

  For `g` with a modulus, on the clamped grid with windows `W_k = [t_k, t_{k+m′+1}]`, `k ≤ K′ = m′ + L`:
  `Σa_k ≥ (m′+1)∫_mid|Re g|` (`Cx.sum_a`), `ΣA_k ≤ (m′+1)Re∫gḡ` (`Cx.sum_A`), `2λΣb_k ≤ λ²(K′+1) + Σ|J_k|²`
  (`Cx.sum_b`), and with `Cx.cnt_lb`:
  **`2νλ(m′+1)·Low − ν(λ²(K′+1) + P) − 2νλ(K′+1)τ − λ(m′+1)Q₂ ≤ λν²h·#good`** (`Cx.count_ineq`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZeroList

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section CM
variable {M : Nat} {T0 δ : Q} {Jm : Nat} (hb : ∀ j, Q.Le (Q.abs (tgc T0 δ Jm j)) (mq M))

include hb in
/-- A window's real part is the sum of its cells' real parts. -/
theorem win_re {f : R → Cx} {ωf : Nat → Nat} (hf : UCI f M ωf) (hfe : ∀ x y, R.Eqv x y → Eqv (f x) (f y)) (hδ : Q.Lt 0 δ)
    (k m' e : Nat) (he : e = k + m' + 1) (hJ : e ≤ Jm) :
    R.Eqv (intI f hf (hb k) (hb e)).re (R.sumR (fun j => (intI f hf (hb (k + j)) (hb (k + j + 1))).re) m') := by
  subst he
  exact R.eqv_trans (win_split hf hfe hδ hb k m' hJ).1 (dsum_re _ m')

include hb in
theorem cell_nonneg {f : R → Cx} {ωf : Nat → Nat} (hf : UCI f M ωf) (hM : 1 ≤ M) (hδ : Q.Le 0 δ)
    (hpos : ∀ t, R.Le (R.ofQ 0) (f t).re) (i j : Nat) (hij : i ≤ j) : R.Le (R.ofQ 0) (intI f hf (hb i) (hb j)).re := by
  have h0 := uciC (ofR (R.ofQ 0)) M
  have hm := intI_re_mono' h0 hf hM (hb i) (hb j) (tgc_le T0 hδ Jm hij) fun t _ _ => hpos t
  refine R.le_trans (R.le_of_eqv ?_) hm
  exact R.eqv_symm (R.eqv_trans (intI_const _ hM (hb i) (hb j)).1 (RE.eqv [R.ofQ (tgc T0 δ Jm j) + -R.ofQ (tgc T0 δ Jm i)]
    (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .const 0) fun _ => by qfm))

/-- The window length `t_{k+m′+1} − t_k = (m′+1)δ`. -/
theorem win_len (k m' : Nat) (hJ : k + m' + 1 ≤ Jm) :
    R.Eqv (R.ofQ (tgc T0 δ Jm (k + m' + 1)) + -R.ofQ (tgc T0 δ Jm k)) (R.ofQ (mq (m' + 1) * δ)) := by
  have h1 : min (k + m' + 1) Jm = k + m' + 1 := Nat.min_eq_left hJ
  have h2 : min k Jm = k := Nat.min_eq_left (by omega)
  show R.Eqv (R.ofQ (T0 + mq (min (k + m' + 1) Jm) * δ) + -R.ofQ (T0 + mq (min k Jm) * δ)) _
  rw [h1, h2]
  exact RE.eqv [] (e1 := .add (.const (T0 + mq (k + m' + 1) * δ)) (.neg (.const (T0 + mq k * δ))))
    (e2 := .const (mq (m' + 1) * δ)) fun _ => by qfm

/-- Clamped windows are no longer than `(m′+1)δ`. -/
theorem len_le (hδ : Q.Le 0 δ) (k m' : Nat) :
    R.Le (R.ofQ (tgc T0 δ Jm (k + m' + 1)) + -R.ofQ (tgc T0 δ Jm k)) (R.ofQ (mq (m' + 1) * δ)) := by
  have hBA : min k Jm ≤ min (k + m' + 1) Jm := by
    rcases Nat.le_total k Jm with h | h
    · rw [Nat.min_eq_left h]; rcases Nat.le_total (k + m' + 1) Jm with h' | h'
      · rw [Nat.min_eq_left h']; omega
      · rw [Nat.min_eq_right h']; exact h
    · rw [Nat.min_eq_right h, Nat.min_eq_right (by omega)]
  have hAB : min (k + m' + 1) Jm ≤ min k Jm + (m' + 1) := by
    rcases Nat.le_total k Jm with h | h
    · rw [Nat.min_eq_left h]; rcases Nat.le_total (k + m' + 1) Jm with h' | h'
      · rw [Nat.min_eq_left h']; omega
      · rw [Nat.min_eq_right h']; omega
    · rw [Nat.min_eq_right h, Nat.min_eq_right (by omega)]; omega
  show R.Le (R.ofQ (T0 + mq (min (k + m' + 1) Jm) * δ) + -R.ofQ (T0 + mq (min k Jm) * δ)) _
  generalize min (k + m' + 1) Jm = A at hBA hAB ⊢
  generalize min k Jm = B at hBA hAB ⊢
  have e : R.Eqv (R.ofQ (T0 + mq A * δ) + -R.ofQ (T0 + mq B * δ)) (R.ofQ ((mq A + -mq B) * δ)) :=
    RE.eqv [] (e1 := .add (.const (T0 + mq A * δ)) (.neg (.const (T0 + mq B * δ))))
      (e2 := .const ((mq A + -mq B) * δ)) fun _ => by qfm
  refine R.le_trans (R.le_of_eqv e) (R.ofQ_le (Q.mul_le_mul ?_ ?_ hδ (Q.le_refl δ)))
  · have h0 : (B : Int) ≤ A := Int.ofNat_le.mpr hBA
    unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  · have h0 : (A : Int) ≤ B + (m' + 1) := by have := Int.ofNat_le.mpr hAB; push_cast at this; exact this
    unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega

end CM

section CM2
variable {M : Nat} {T0 δ : Q} {Jm : Nat} (hb : ∀ j, Q.Le (Q.abs (tgc T0 δ Jm j)) (mq M))
  {g : R → Cx} {ω ω2 : Nat → Nat} (hg : UCI g M ω) (h2 : UCI (fun t => g t * conj (g t)) M ω2)
  (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) (hM : 1 ≤ M) (hδ : Q.Lt 0 δ)

theorem resp_abs (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) :
    ∀ x y, R.Eqv x y → Eqv (ofR (R.abs (g x).re)) (ofR (R.abs (g y).re)) := fun x y h =>
  ofR_respects' (R.abs_respects (hge x y h).1)

theorem resp_sq (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) :
    ∀ x y, R.Eqv x y → Eqv (g x * conj (g x)) (g y * conj (g y)) := fun x y h =>
  mul_respects (hge x y h) (conj_resp (hge x y h))

theorem sq_re_nonneg (z : Cx) : R.Le (R.ofQ 0) (z * conj z).re :=
  R.le_trans (R.add_nonneg' (R.mul_self_nonneg z.re) (R.mul_self_nonneg z.im)) (R.le_of_eqv (R.eqv_symm (mulconj_re z)))

include hb hge hM hδ in
/-- **`(m′+1)∫_mid|Re g| ≤ Σ_k a_k`.** -/
theorem sum_a (m' L : Nat) (hJ : m' + L + m' + 1 ≤ Jm) :
    R.Le (R.ofQ (mq (m' + 1)) * (intI _ (uci_absre hg) (hb m') (hb (m' + L + 1))).re)
      (R.sumR (fun k => (intI _ (uci_absre hg) (hb k) (hb (k + m' + 1))).re) (m' + L)) := by
  have hc : ∀ j, R.Le (R.ofQ 0) ((fun j => (intI _ (uci_absre hg) (hb j) (hb (j + 1))).re) j) := fun j =>
    cell_nonneg hb (uci_absre hg) hM (Q.le_of_lt hδ) (fun t => R.abs_nonneg _) j (j + 1) (Nat.le_succ j)
  have wl := win_lo hc m' (m' + L) (by omega)
  rw [Nat.add_sub_cancel_left] at wl
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (win_re hb (uci_absre hg) (resp_abs hge) hδ m' L
    (m' + L + 1) rfl (by omega)))) (R.le_trans wl (R.le_of_eqv (R.sumR_congr fun k hk => ?_)))
  exact R.eqv_symm (win_re hb (uci_absre hg) (resp_abs hge) hδ k m' (k + m' + 1) rfl (by omega))

include hb hge hM hδ in
/-- **`Σ_k A_k ≤ (m′+1)·Re∫ gḡ`** over the whole range. -/
theorem sum_A (m' L : Nat) (hJ : m' + L + m' + 1 ≤ Jm) :
    R.Le (R.sumR (fun k => (intI _ h2 (hb k) (hb (k + m' + 1))).re) (m' + L))
      (R.ofQ (mq (m' + 1)) * (intI _ h2 (hb 0) (hb (m' + L + m' + 1))).re) := by
  have hq : ∀ j, R.Le (R.ofQ 0) ((fun j => (intI _ h2 (hb j) (hb (j + 1))).re) j) := fun j =>
    cell_nonneg hb h2 hM (Q.le_of_lt hδ) (fun t => sq_re_nonneg _) j (j + 1) (Nat.le_succ j)
  have wh := win_hi hq m' (m' + L)
  refine R.le_trans (R.le_of_eqv (R.sumR_congr fun k hk => win_re hb h2 (resp_sq hge) hδ k m' (k + m' + 1) rfl (by omega)))
    (R.le_trans wh (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv ?_)))
  refine R.eqv_symm (R.eqv_trans (win_re hb h2 (resp_sq hge) hδ 0 (m' + L + m') (m' + L + m' + 1) (by omega) hJ) ?_)
  exact R.sumR_congr fun j _ => by simp only [Nat.zero_add]; exact R.eqv_refl _

/-- **`2λΣ_k b_k ≤ λ²(K′+1) + Σ_k Re J_kJ̄_k`.** -/
theorem sum_b (J : Nat → Cx) (lam : R) (K' : Nat) :
    R.Le (R.ofQ 2 * lam * R.sumR (fun k => R.abs (J k).re) K')
      (R.ofQ (mq (K' + 1)) * (lam * lam) + R.sumR (fun k => (J k * conj (J k)).re) K') := by
  have h1 : R.Eqv (R.ofQ 2 * lam * R.sumR (fun k => R.abs (J k).re) K') (R.sumR (fun k => R.ofQ 2 * lam * R.abs (J k).re) K') := by
    refine R.eqv_trans (RE.eqv [R.ofQ 2 * lam, R.sumR (fun k => R.abs (J k).re) K'] (e1 := .mul (.var 0) (.var 1))
      (e2 := .mul (.var 1) (.var 0)) fun _ => by qfm) (R.eqv_trans (R.eqv_symm (sumR_mulR _ _ K')) (R.sumR_congr fun k _ => ?_))
    exact RE.eqv [R.ofQ 2 * lam, R.abs (J k).re] (e1 := .mul (.var 1) (.var 0)) (e2 := .mul (.var 0) (.var 1)) fun _ => by qfm
  have h2 := R.sumR_le (n := K') (c := fun k => lam * lam + (J k * conj (J k)).re) fun k _ => amgm_b (J k) lam
  have h3 : R.Eqv (R.sumR (fun k => lam * lam + (J k * conj (J k)).re) K')
      (R.ofQ (mq (K' + 1)) * (lam * lam) + R.sumR (fun k => (J k * conj (J k)).re) K') :=
    R.eqv_trans (R.sumR_add _ _ K') (R.add_respects (R.sumR_constR _ K') (R.eqv_refl _))
  exact R.le_trans (R.le_of_eqv h1) (R.le_trans h2 (R.le_of_eqv h3))

include hb hge hM hδ in
/-- **The counting inequality for the windows of `g`.** -/
theorem count_ineq (m' L : Nat) (hJ : m' + L + m' + 1 ≤ Jm) (good : Nat → Bool) {τ ν lam : Q} {Low Q2 P : R}
    (hν : Q.Le 0 ν) (hlam : Q.Le 0 lam) (hτ : Q.Le 0 τ)
    (hLow : R.Le Low (intI _ (uci_absre hg) (hb m') (hb (m' + L + 1))).re)
    (hQ2 : R.Le (intI _ h2 (hb 0) (hb (m' + L + m' + 1))).re Q2)
    (hP : R.Le (R.sumR (fun k => (intI g hg (hb k) (hb (k + m' + 1)) * conj (intI g hg (hb k) (hb (k + m' + 1)))).re) (m' + L)) P)
    (hbad : ∀ k, good k = false → R.Le (intI _ (uci_absre hg) (hb k) (hb (k + m' + 1))).re
      (R.abs (intI g hg (hb k) (hb (k + m' + 1))).re + R.ofQ τ)) :
    R.Le (R.ofQ 2 * R.ofQ ν * R.ofQ lam * (R.ofQ (mq (m' + 1)) * Low) +
        -(R.ofQ ν * (R.ofQ (mq (m' + L + 1)) * (R.ofQ lam * R.ofQ lam) + P)) +
        -(R.ofQ 2 * R.ofQ ν * R.ofQ lam * (R.ofQ (mq (m' + L + 1)) * R.ofQ τ)) + -(R.ofQ lam * (R.ofQ (mq (m' + 1)) * Q2)))
      (R.ofQ lam * (R.ofQ ν * R.ofQ ν * R.ofQ (mq (m' + 1) * δ)) * R.sumR (indR good) (m' + L)) := by
  have hν' : R.Le (R.ofQ 0) (R.ofQ ν) := R.ofQ_le hν
  have hlam' : R.Le (R.ofQ 0) (R.ofQ lam) := R.ofQ_le hlam
  have hwin : ∀ k, R.Le (R.ofQ 2 * R.ofQ ν * (intI _ (uci_absre hg) (hb k) (hb (k + m' + 1))).re)
      (R.ofQ ν * R.ofQ ν * R.ofQ (mq (m' + 1) * δ) + (intI _ h2 (hb k) (hb (k + m' + 1))).re) := fun k =>
    R.le_trans (amgm_win hg h2 hM (hb k) (hb (k + m' + 1)) (tgc_le T0 (Q.le_of_lt hδ) Jm (by omega)) hν)
      (R.add_le_add (R.mul_le_mul_left' (R.mul_nonneg hν' hν') (len_le (Q.le_of_lt hδ) k m')) (R.le_refl _))
  have cnt := cnt_lb (a := fun k => (intI _ (uci_absre hg) (hb k) (hb (k + m' + 1))).re)
    (b := fun k => R.abs (intI g hg (hb k) (hb (k + m' + 1))).re) (A := fun k => (intI _ h2 (hb k) (hb (k + m' + 1))).re)
    (ι := good) hν' (R.ofQ_le hτ) (fun k => R.abs_nonneg _)
    (fun k => cell_nonneg hb h2 hM (Q.le_of_lt hδ) (fun t => sq_re_nonneg _) k (k + m' + 1) (by omega)) hbad hwin (m' + L)
  have sa := sum_a hb hg hge hM hδ m' L hJ
  have sA := sum_A hb h2 hge hM hδ m' L hJ
  have sb := sum_b (fun k => intI g hg (hb k) (hb (k + m' + 1))) (R.ofQ lam) (m' + L)
  generalize R.sumR (fun k => (intI _ (uci_absre hg) (hb k) (hb (k + m' + 1))).re) (m' + L) = X at cnt sa
  generalize R.sumR (fun k => R.abs (intI g hg (hb k) (hb (k + m' + 1))).re) (m' + L) = Y at cnt sb
  generalize R.sumR (fun k => (intI _ h2 (hb k) (hb (k + m' + 1))).re) (m' + L) = Z at cnt sA
  generalize R.sumR (indR good) (m' + L) = S at cnt ⊢
  have h2nl : R.Le (R.ofQ 0) (R.ofQ 2 * R.ofQ ν * R.ofQ lam) := R.mul_nonneg (R.mul_nonneg (R.ofQ_le (by decide)) hν') hlam'
  have i1 := R.mul_le_mul_left' h2nl (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hLow) sa)
  have i2 := R.mul_le_mul_left' hν' (R.le_trans sb (R.add_le_add (R.le_refl _) hP))
  have i3 := R.mul_le_mul_left' hlam' (R.le_trans sA (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hQ2))
  have i4 := R.mul_le_mul_left' hlam' cnt
  refine R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add i1 (R.neg_le_neg i2)) (R.le_refl _)) (R.neg_le_neg i3)) ?_
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add i4 (R.le_refl (-(R.ofQ lam * Z)))) (R.le_of_eqv ?_))
  · exact RE.eqv [R.ofQ ν, R.ofQ lam, X, Y, Z, R.ofQ τ, Low, Q2, P]
      (e1 := .add (.add (.add (.mul (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.var 2))
        (.neg (.mul (.var 0) (.mul (.mul (.const 2) (.var 1)) (.var 3)))))
        (.neg (.mul (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.mul (.const (mq (m' + L + 1))) (.var 5)))))
        (.neg (.mul (.var 1) (.var 4))))
      (e2 := .add (.mul (.var 1) (.mul (.mul (.const 2) (.var 0)) (.add (.add (.var 2) (.neg (.var 3)))
        (.neg (.mul (.const (mq (m' + L + 1))) (.var 5)))))) (.neg (.mul (.var 1) (.var 4)))) fun _ => by qfm
  · exact RE.eqv [R.ofQ ν, R.ofQ lam, Z, S, R.ofQ (mq (m' + 1) * δ)]
      (e1 := .add (.mul (.var 1) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 4)) (.var 3)) (.var 2))) (.neg (.mul (.var 1) (.var 2))))
      (e2 := .mul (.mul (.var 1) (.mul (.mul (.var 0) (.var 0)) (.var 4))) (.var 3)) fun _ => by qfm

end CM2

end Cx

end TDLean.Constructive
