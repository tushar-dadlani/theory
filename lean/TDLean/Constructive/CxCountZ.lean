/-
  TDLean.Constructive.CxCountZ -- **F9 (Selberg): from the counting inequality to a list of distinct zeros**.

  For `g` on the clamped grid, decide each window *approximately* on a rational reading of `a_k − |b_k|`
  (`Cx.decG`; no `Classical`): a window marked bad has `a_k ≤ |b_k| + τ`, and a window marked good has a gap large enough
  for `Cx.window_zero'` to produce a zero of `ζ(½+it)` in it (whenever `Re g ≥ θ ⇒ Ξ ≥ 0`, `Re g ≤ −θ ⇒ Ξ ≤ 0` on the range).
  With `Cx.count_ineq`, `Cx.pigeon_cls` and `Cx.zero_list`: **a list of zeros on the line, `δ`-separated, whose length `ℓ`
  satisfies `LHS ≤ λν²(m′+1)δ·(m′+2)ℓ`** (`Cx.count_zeros`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMolBd
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `Cx.window_zero` with the sign link needed only on the window. -/
theorem window_zero' {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) {u v : Q} (hu : Q.Le (Q.abs u) (mq M))
    (hv : Q.Le (Q.abs v) (mq M)) (huv : Q.Lt u v) {k N : Nat} (hmesh : Q.Le (Q.abs (R.step u v N)) (invSucc (ω (2 * k + 1))))
    {θ δ0 : Q} (hθ : Q.Lt 0 θ) (hδ : Q.Lt 0 δ0)
    (hgap : R.Le (R.abs (intI g hg hu hv).re +
        R.ofQ (mq 2 * (θ + invSucc k + invSucc k) * (v + -u) + mq 2 * (v + -u) * invSucc k + δ0)) (intI _ (uci_absre hg) hu hv).re)
    {Tb : Nat} (hTu : Q.Le (-(mq Tb)) u) (hTv : Q.Le v (mq Tb))
    (hpos : ∀ t : R, R.Le (R.ofQ u) t → R.Le t (R.ofQ v) → R.Le (R.ofQ θ) (g t).re → R.Le (R.ofQ 0) (RXi t))
    (hneg : ∀ t : R, R.Le (R.ofQ u) t → R.Le t (R.ofQ v) → R.Le (g t).re (R.ofQ (-θ)) → R.Le (RXi t) (R.ofQ 0)) :
    ∃ γ : R, R.Le (R.ofQ u) γ ∧ R.Le γ (R.ofQ v) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) := by
  have huv' := Q.le_of_lt huv
  obtain ⟨i, hi, hip⟩ := wsign_pos hg hu hv huv' hmesh (Q.le_of_lt hθ) hδ hgap
  obtain ⟨j, hj, hjn⟩ := wsign_neg hg hu hv huv' hmesh (Q.le_of_lt hθ) hδ hgap
  have lo : ∀ m, Q.Le (-(mq Tb)) (R.pt u v N m) := fun m => Q.le_trans hTu (pt_ge' huv' N m)
  have hiN : i ≤ N + 1 := by omega
  have hjN : j ≤ N + 1 := by omega
  have hP := hpos _ (R.ofQ_le (pt_ge' huv' N i)) (R.ofQ_le (pt_le' huv' hiN)) hip
  have hN := hneg _ (R.ofQ_le (pt_ge' huv' N j)) (R.ofQ_le (pt_le' huv' hjN)) hjn
  rcases Nat.lt_trichotomy i j with h | h | h
  · obtain ⟨γ, g1, g2, z⟩ := zero_between (pt_slt huv N h) (lo i) (Q.le_trans (pt_le' huv' hjN) hTv) (Or.inr ⟨hP, hN⟩)
    exact ⟨γ, R.le_trans (R.ofQ_le (pt_ge' huv' N i)) g1, R.le_trans g2 (R.ofQ_le (pt_le' huv' hjN)), z⟩
  · subst h
    exfalso
    have := R.ofQ_le_reflect (R.le_trans hip hjn)
    unfold Q.Lt at hθ; unfold Q.Le at this; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl, Int.zero_mul, Int.mul_one, Int.neg_mul] at hθ this
    have hd : (0 : Int) < (θ.den : Int) := Int.ofNat_lt.mpr θ.den_pos
    have hθ' : 0 < θ.num := by push_cast at hθ; omega
    have hp : 0 < θ.num * (θ.den : Int) := Int.mul_pos hθ' hd
    exact Int.lt_irrefl 0 (by omega)
  · obtain ⟨γ, g1, g2, z⟩ := zero_between (pt_slt huv N h) (lo j) (Q.le_trans (pt_le' huv' hiN) hTv) (Or.inl ⟨hN, hP⟩)
    exact ⟨γ, R.le_trans (R.ofQ_le (pt_ge' huv' N j)) g1, R.le_trans g2 (R.ofQ_le (pt_le' huv' hiN)), z⟩

/-- The approximate decision `a ≤ x`, read off `x.seq n`. -/
def decG (x : R) (a : Q) (n : Nat) : Bool := !decide (Q.Le (x.seq n) (a + invSucc n))

theorem decG_true {x : R} {a : Q} {n : Nat} (h : decG x a n = true) : R.Le (R.ofQ a) x := by
  have A := R.abs_sub_seq x n
  unfold decG at h
  cases hq : decide (Q.Le (x.seq n) (a + invSucc n)) with
  | true => rw [hq] at h; exact absurd h (by decide)
  | false =>
    have hq' := of_decide_eq_false hq
    have hlt : Q.Le (a + invSucc n) (x.seq n) := Q.le_of_lt (Q.lt_of_not_le hq')
    refine R.le_trans ?_ (hi_of_abs A)
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.ofQ_le hlt) (R.le_refl (-R.ofQ (invSucc n))))
    exact RE.eqv [] (e1 := .const a) (e2 := .add (.const (a + invSucc n)) (.neg (.const (invSucc n)))) fun _ => by qfm

theorem decG_false {x : R} {a : Q} {n : Nat} (h : decG x a n = false) :
    R.Le x (R.ofQ (a + invSucc n + invSucc n)) := by
  have A := R.abs_sub_seq x n
  unfold decG at h
  cases hq : decide (Q.Le (x.seq n) (a + invSucc n)) with
  | false => rw [hq] at h; exact absurd h (by decide)
  | true =>
    have hq' := of_decide_eq_true hq
    refine R.le_trans (aux_le (lo_of_abs A)) (R.le_trans (R.add_le_add (R.ofQ_le hq') (R.le_refl _)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (a + invSucc n)) (.const (invSucc n))) (e2 := .const (a + invSucc n + invSucc n))
      fun _ => Q.eqv_refl _

theorem cntN_congr {f f' : Nat → Bool} : ∀ n, (∀ k, k ≤ n → f k = f' k) → cntN f n = cntN f' n
  | 0, h => by simp only [cntN, h 0 (Nat.le_refl 0)]
  | n + 1, h => by simp only [cntN, h (n + 1) (Nat.le_refl _), cntN_congr n (fun k hk => h k (by omega))]

theorem tgc_eq (T0 δ : Q) {Jm j : Nat} (hj : j ≤ Jm) : tgc T0 δ Jm j = T0 + mq j * δ := by
  unfold tgc; rw [Nat.min_eq_left hj]

theorem grid_lt (T0 : Q) {δ : Q} (hδ : Q.Lt 0 δ) {i j : Nat} (h : i < j) : Q.Lt (T0 + mq i * δ) (T0 + mq j * δ) := by
  refine Q.lt_of_lt_of_le (Q.lt_add_of_pos hδ) (Q.le_trans (Q.le_of_eqv ?_) (Q.add_le_add (Q.le_refl T0)
    (Q.mul_le_mul (ofInt_nonneg _) (ofInt_le (Int.ofNat_le.mpr (show i + 1 ≤ j from h))) (Q.le_of_lt hδ) (Q.le_refl _))))
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem gap_eqv (θ a δ0 T0 δ : Q) (k m' : Nat) :
    Q.Eqv (mq 2 * (θ + a + a) * ((T0 + mq (k + m' + 1) * δ) + -(T0 + mq k * δ)) +
        mq 2 * ((T0 + mq (k + m' + 1) * δ) + -(T0 + mq k * δ)) * a + δ0)
      (mq 2 * (θ + a + a) * (mq (m' + 1) * δ) + mq 2 * (mq (m' + 1) * δ) * a + δ0) := by
  have e : Q.Eqv ((T0 + mq (k + m' + 1) * δ) + -(T0 + mq k * δ)) (mq (m' + 1) * δ) := by
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; iring
  exact Q.add_respects (Q.add_respects (Q.mul_respects (Q.eqv_refl _) e) (Q.mul_respects (Q.mul_respects (Q.eqv_refl _) e)
    (Q.eqv_refl _))) (Q.eqv_refl _)

/-- The window gap that `Cx.window_zero` needs, for windows of length `(m′+1)δ`. -/
abbrev tauG (θ δ0 δ : Q) (kk m' : Nat) : Q :=
  mq 2 * (θ + invSucc kk + invSucc kk) * (mq (m' + 1) * δ) + mq 2 * (mq (m' + 1) * δ) * invSucc kk + δ0

theorem tauG_nonneg {θ δ0 δ : Q} (hθ : Q.Le 0 θ) (hδ0 : Q.Le 0 δ0) (hδ : Q.Le 0 δ) (kk m' : Nat) : Q.Le 0 (tauG θ δ0 δ kk m') :=
  Q.add_nonneg (Q.add_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg 2) (Q.add_nonneg (Q.add_nonneg hθ (invSucc_nonneg _))
    (invSucc_nonneg _))) (Q.mul_nonneg (ofInt_nonneg _) hδ)) (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg 2)
      (Q.mul_nonneg (ofInt_nonneg _) hδ)) (invSucc_nonneg _))) hδ0

section CZ
variable {M : Nat} {T0 δ : Q} {Jm : Nat} (hb : ∀ j, Q.Le (Q.abs (tgc T0 δ Jm j)) (mq M))
  {g : R → Cx} {ω ω2 : Nat → Nat} (hg : UCI g M ω) (h2 : UCI (fun t => g t * conj (g t)) M ω2)
  (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) (hM : 1 ≤ M) (hδ : Q.Lt 0 δ)

include hb hge hM hδ in
/-- **The count of zeros on the line** from the windows of `g`. -/
theorem count_zeros (m' L : Nat) (hJ : m' + L + m' + 1 ≤ Jm) {ν lam θ δ0 : Q} {kk Nm n Tb : Nat} {Low Q2 P : R}
    (hν : Q.Le 0 ν) (hlam : Q.Le 0 lam) (hθ : Q.Lt 0 θ) (hδ0 : Q.Lt 0 δ0)
    (hLow : R.Le Low (intI _ (uci_absre hg) (hb m') (hb (m' + L + 1))).re)
    (hQ2 : R.Le (intI _ h2 (hb 0) (hb (m' + L + m' + 1))).re Q2)
    (hP : R.Le (R.sumR (fun k => (intI g hg (hb k) (hb (k + m' + 1)) * conj (intI g hg (hb k) (hb (k + m' + 1)))).re) (m' + L)) P)
    (hmesh : ∀ k, k ≤ m' + L →
      Q.Le (Q.abs (R.step (tgc T0 δ Jm k) (tgc T0 δ Jm (k + m' + 1)) Nm)) (invSucc (ω (2 * kk + 1))))
    (hTu : Q.Le (-(mq Tb)) (tgc T0 δ Jm 0)) (hTv : Q.Le (tgc T0 δ Jm Jm) (mq Tb))
    (hpos : ∀ t : R, R.Le (R.ofQ (-(mq Tb))) t → R.Le t (R.ofQ (mq Tb)) → R.Le (R.ofQ θ) (g t).re → R.Le (R.ofQ 0) (RXi t))
    (hneg : ∀ t : R, R.Le (R.ofQ (-(mq Tb))) t → R.Le t (R.ofQ (mq Tb)) → R.Le (g t).re (R.ofQ (-θ)) → R.Le (RXi t) (R.ofQ 0)) :
    ∃ l : List R, (∀ γ ∈ l, Eqv (zLine γ) (ofR (R.ofQ 0)) ∧ R.Le (R.ofQ (T0 + mq 0 * δ)) γ ∧
        R.Le γ (R.ofQ (T0 + mq (m' + L + m' + 1) * δ))) ∧ gapsDesc (R.ofQ δ) l ∧
      R.Le (R.ofQ 2 * R.ofQ ν * R.ofQ lam * (R.ofQ (mq (m' + 1)) * Low) +
          -(R.ofQ ν * (R.ofQ (mq (m' + L + 1)) * (R.ofQ lam * R.ofQ lam) + P)) +
          -(R.ofQ 2 * R.ofQ ν * R.ofQ lam * (R.ofQ (mq (m' + L + 1)) * R.ofQ (tauG θ δ0 δ kk m' + invSucc n + invSucc n))) +
          -(R.ofQ lam * (R.ofQ (mq (m' + 1)) * Q2)))
        (R.ofQ lam * (R.ofQ ν * R.ofQ ν * R.ofQ (mq (m' + 1) * δ)) * R.ofQ (mq ((m' + 2) * l.length))) := by
  let xk : Nat → R := fun k => (intI _ (uci_absre hg) (hb k) (hb (k + m' + 1))).re + -R.abs (intI g hg (hb k) (hb (k + m' + 1))).re
  let good : Nat → Bool := fun k => decG (xk k) (tauG θ δ0 δ kk m') n
  have hτ : Q.Le 0 (tauG θ δ0 δ kk m' + invSucc n + invSucc n) :=
    Q.add_nonneg (Q.add_nonneg (tauG_nonneg (Q.le_of_lt hθ) (Q.le_of_lt hδ0) (Q.le_of_lt hδ) kk m') (invSucc_nonneg n))
      (invSucc_nonneg n)
  have split : ∀ (a b : R), R.Eqv a (b + (a + -b)) := fun a b =>
    RE.eqv [a, b] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun _ => by qfm
  have hbad : ∀ k, good k = false → R.Le (intI _ (uci_absre hg) (hb k) (hb (k + m' + 1))).re
      (R.abs (intI g hg (hb k) (hb (k + m' + 1))).re + R.ofQ (tauG θ δ0 δ kk m' + invSucc n + invSucc n)) := fun k hk =>
    R.le_trans (R.le_of_eqv (split _ _)) (R.add_le_add (R.le_refl _) (decG_false hk))
  have ci := count_ineq hb hg h2 hge hM hδ m' L hJ good hν hlam hτ hLow hQ2 hP hbad
  let goodB : Nat → Bool := fun k => good k && decide (k ≤ m' + L)
  let W : Nat → Q := fun j => T0 + mq j * δ
  have hz : ∀ k, goodB k = true → ∃ γ, R.Le (R.ofQ (W k)) γ ∧ R.Le γ (R.ofQ (W (k + m' + 1))) ∧
      Eqv (zLine γ) (ofR (R.ofQ 0)) := by
    intro k hk
    have hk1 : good k = true := by simp only [goodB, Bool.and_eq_true] at hk; exact hk.1
    have hk2 : k ≤ m' + L := by simp only [goodB, Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.2
    have e1 : tgc T0 δ Jm k = W k := tgc_eq T0 δ (by omega)
    have e2 : tgc T0 δ Jm (k + m' + 1) = W (k + m' + 1) := tgc_eq T0 δ (by omega)
    have huv : Q.Lt (tgc T0 δ Jm k) (tgc T0 δ Jm (k + m' + 1)) := by rw [e1, e2]; exact grid_lt T0 hδ (by omega)
    have hlo : Q.Le (-(mq Tb)) (tgc T0 δ Jm k) := Q.le_trans hTu (tgc_le T0 (Q.le_of_lt hδ) Jm (Nat.zero_le _))
    have hhi : Q.Le (tgc T0 δ Jm (k + m' + 1)) (mq Tb) := Q.le_trans (tgc_le T0 (Q.le_of_lt hδ) Jm (by omega)) hTv
    have hgapQ : R.Eqv (R.ofQ (mq 2 * (θ + invSucc kk + invSucc kk) * (tgc T0 δ Jm (k + m' + 1) + -tgc T0 δ Jm k) +
        mq 2 * (tgc T0 δ Jm (k + m' + 1) + -tgc T0 δ Jm k) * invSucc kk + δ0)) (R.ofQ (tauG θ δ0 δ kk m')) :=
      R.ofQ_eqv (by rw [e1, e2]; exact gap_eqv θ (invSucc kk) δ0 T0 δ k m')
    have hgap := R.le_trans (R.add_le_add (R.le_refl (R.abs (intI g hg (hb k) (hb (k + m' + 1))).re))
      (R.le_trans (R.le_of_eqv hgapQ) (decG_true hk1))) (R.le_of_eqv (R.eqv_symm (split _ _)))
    obtain ⟨γ, g1, g2, z⟩ := window_zero' hg (hb k) (hb (k + m' + 1)) huv (hmesh k hk2) hθ hδ0 hgap hlo hhi
      (fun t h1 h2 => hpos t (R.le_trans (R.ofQ_le hlo) h1) (R.le_trans h2 (R.ofQ_le hhi)))
      (fun t h1 h2 => hneg t (R.le_trans (R.ofQ_le hlo) h1) (R.le_trans h2 (R.ofQ_le hhi)))
    rw [e1] at g1; rw [e2] at g2
    exact ⟨γ, g1, g2, z⟩
  have hW : ∀ i j, i ≤ j → Q.Le (W i) (W j) := fun i j h =>
    Q.add_le_add (Q.le_refl T0) (Q.mul_le_mul (ofInt_nonneg _) (ofInt_le (Int.ofNat_le.mpr h)) (Q.le_of_lt hδ) (Q.le_refl _))
  have hWδ : ∀ j, R.Le (R.ofQ (W j) + R.ofQ δ) (R.ofQ (W (j + 1))) := fun j =>
    R.le_of_eqv (R.eqv_trans (RE.eqv [] (e1 := .add (.const (W j)) (.const δ)) (e2 := .const (W j + δ)) fun _ => Q.eqv_refl _)
      (R.ofQ_eqv (by
        show Q.Eqv (T0 + mq j * δ + δ) (T0 + mq (j + 1) * δ)
        unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring)))
  obtain ⟨r, _, hcnt⟩ := pigeon_cls good (d := m' + 2) (by omega) (m' + L)
  obtain ⟨l, hlen, hmem, hgp, _⟩ := zero_list (Z := fun γ => Eqv (zLine γ) (ofR (R.ofQ 0))) (good := goodB) (W := W)
    (δ := R.ofQ δ) (m' := m') (d := m' + 2) rfl hz hW hWδ r (m' + L)
  have hcong : cntN (fun k => good k && decide (k % (m' + 2) = r)) (m' + L) =
      cntN (fun k => goodB k && decide (k % (m' + 2) = r)) (m' + L) := cntN_congr _ fun k hk => by
    have : decide (k ≤ m' + L) = true := decide_eq_true hk
    simp only [goodB, this, Bool.and_true]
  have hle : cntN good (m' + L) ≤ (m' + 2) * l.length := by rw [hlen, ← hcong]; exact hcnt
  refine ⟨l, fun γ hγ => hmem γ hγ, hgp, R.le_trans ci (R.mul_le_mul_left' ?_ ?_)⟩
  · exact R.mul_nonneg (R.ofQ_le hlam) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le hν) (R.ofQ_le hν))
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.le_of_lt hδ))))
  · exact R.le_trans (R.le_of_eqv (R.eqv_symm (cntN_ind good (m' + L)))) (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hle)))

end CZ

end Cx

end TDLean.Constructive
