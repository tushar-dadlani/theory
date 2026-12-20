/-
  TDLean.Constructive.CxLem13U -- **A5c (Selberg): `F_S` is differentiable, hence uniformly continuous on lines**.

  Term by term (`series_hasDeriv`, with `zterm_rem`/`gterm_bound` scaled by `|α_S| ≤ 1`): `F_S` has a derivative on
  `Re w ≥ 1 + 1/(j+1)` (`alS_hasDeriv`), so along `w(t) = w₀ + η(c + it)` it is Lipschitz with an explicit modulus
  (`uci_alLine`), and so is `F_S(w(t))·g(t)` (`uci_alg`), the integrand of W480's Perron formula.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLem13
import TDLean.Constructive.CxAlPerron
import TDLean.Constructive.CxZetaDeriv
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The coefficient `α_S(n+1)` as a complex number. -/
abbrev alc (S : Nat → Bool) (n : Nat) : Cx := cxInt (alC S (n + 1)) * ofR (R.ofQ (invF4 (n + 1)))

theorem alc_le (S : Nat → Bool) (n : Nat) : R.Le (norm (alc S n)) (R.ofQ (mq 1)) := norm_cxInt_invF4 (alC_le S (n + 1))

theorem alT_eqc (S : Nat → Bool) (w : Cx) (n : Nat) : Eqv (alT S w n) (alc S n * npow w n) := eqv_symm (mul_assoc _ _ _)

theorem one_mul_le {a b : R} (h : R.Le a b) : R.Le (R.ofQ (mq 1) * a) b :=
  R.le_trans (R.le_of_eqv (RE.eqv [a] (e1 := .mul (.const (mq 1)) (.var 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA)) h

theorem alf_dbound (S : Nat → Bool) {j : Nat} {s : Cx} (hs : ZHalf j s) :
    DBound (fun n => alc S n * npow s n) 2 (2 * j + 1) := fun n => by
  refine R.le_trans (norm_mul_le_of (alc_le S n)) (one_mul_le (R.le_trans (npow_dbound hs n)
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.rpow_anti (R.add_le_add (R.le_refl _) (R.ofQ_le
      (invSucc_anti (by omega)))) n))))

theorem alfd_dbound (S : Nat → Bool) {j : Nat} {s : Cx} (hs : ZHalf j s) :
    DBound (fun n => alc S n * gterm s n) (2 * (8 * j + 8)) (2 * j + 1) := fun n =>
  R.le_trans (norm_mul_le_of (alc_le S n)) (one_mul_le (gterm_bound hs n))

theorem cfac3_alg (c A B G h : Cx) : Eqv (c * A + -(c * B) + -((c * G) * h)) (c * (A + -B + -(G * h))) := by
  exact ⟨RE.eqv [c.re, c.im, A.re, A.im, B.re, B.im, G.re, G.im, h.re, h.im]
      (e1 := .add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
        (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
        (.neg (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8))
          (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9))))))
      (e2 := .add (.mul (.var 0) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))))
        (.neg (.mul (.var 1) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))))))
      fun v => by simp only [RE.ev]; qeqA,
    RE.eqv [c.re, c.im, A.re, A.im, B.re, B.im, G.re, G.im, h.re, h.im]
      (e1 := .add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
        (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
        (.neg (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9))
          (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8)))))
      (e2 := .add (.mul (.var 0) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))))
        (.mul (.var 1) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))))))
      fun v => by simp only [RE.ev]; qeqA⟩

theorem alf_rem (S : Nat → Bool) {j : Nat} (n : Nat) (s h : Cx) (hs : ZHalf j s) (_ : ZHalf j (s + h))
    (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3)))) :
    R.Le (norm (alc S n * npow (s + h) n + -(alc S n * npow s n) + -((alc S n * gterm s n) * h)))
      ((norm h * norm h * R.ofQ (mq (zC0 j))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n) := by
  refine R.le_of_eqv_of_le (norm_respects (cfac3_alg _ _ _ _ _)) (R.le_trans (norm_mul_le_of (alc_le S n))
    (one_mul_le (R.le_trans (zterm_rem hs hh n) (R.le_of_eqv ?_))))
  exact RE.eqv [norm h, R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n]
    (e1 := .mul (.mul (.const (mq (zC0 j))) (.mul (.var 0) (.var 0))) (.var 1))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (zC0 j)))) (.var 1)) fun _ => by simp only [RE.ev]; qeqA

/-- **`F_S` is differentiable** on `Re w ≥ 1 + 1/(j+1)`. -/
theorem alS_hasDeriv (S : Nat → Bool) (j : Nat) :
    HasDerivOnD (ZHalf j)
      (fun s hs => sF (fun n s => alc S n * npow s n) (fun s hs => alf_dbound S hs) s hs)
      (fun s hs => sF' (fun n s => alc S n * gterm s n) (fun s hs => alfd_dbound S hs) s hs)
      (fun k => zC0 j * (2 * j + 1 + 2) * (k + 1) + (4 * j + 3)) :=
  series_hasDeriv (fun n s => alc S n * npow s n) (fun n s => alc S n * gterm s n)
    (fun s hs => alf_dbound S hs) (fun s hs => alfd_dbound S hs) (fun n s h hs hsh hh => alf_rem S n s h hs hsh hh)

theorem alSer_eq_sF (S : Nat → Bool) {j : Nat} {s : Cx} (hs : ZHalf j s) :
    Eqv (alSer S s hs) (sF (fun n s => alc S n * npow s n) (fun s hs => alf_dbound S hs) s hs) :=
  dLim_congr _ _ (alT_eqc S s)

theorem split_algQ' (X Y : Cx) : Eqv ((X + -Y) + Y) X :=
  ⟨RE.eqv [X.re, Y.re] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeqA,
   RE.eqv [X.im, Y.im] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeqA⟩

theorem qle_frac {a b c : Nat} (h : a * (c + 1) ≤ b + 1) : Q.Le (mq a * invSucc b) (invSucc c) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
  have h' : ((a * (c + 1) : Nat) : Int) ≤ ((b + 1 : Nat) : Int) := Int.ofNat_le.mpr h
  show (a : Int) * 1 * ((c + 1 : Nat) : Int) ≤ 1 * ((1 * (b + 1) : Nat) : Int)
  rw [Int.mul_one, Int.one_mul, Nat.one_mul, ← Int.natCast_mul]; exact h'

theorem alSer_resp (S : Nat → Bool) {j j' : Nat} {a b : Cx} (ha : ZHalf j a) (hb : ZHalf j' b) (h : Eqv a b) :
    Eqv (alSer S a ha) (alSer S b hb) :=
  dLim_congr _ _ fun n => mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (npow_respects h n))

theorem wz_diff_alg (w0 η p p' : Cx) : Eqv ((w0 + η * p) + -(w0 + η * p')) (η * (p + -p')) :=
  ⟨RE.eqv [w0.re, w0.im, η.re, η.im, p.re, p.im, p'.re, p'.im]
      (e1 := .add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
        (.neg (.add (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))
      (e2 := .add (.mul (.var 2) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.var 3) (.add (.var 5) (.neg (.var 7))))))
      fun v => by simp only [RE.ev]; qeqA,
   RE.eqv [w0.re, w0.im, η.re, η.im, p.re, p.im, p'.re, p'.im]
      (e1 := .add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
        (.neg (.add (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))
      (e2 := .add (.mul (.var 2) (.add (.var 5) (.neg (.var 7)))) (.mul (.var 3) (.add (.var 4) (.neg (.var 6)))))
      fun v => by simp only [RE.ev]; qeqA⟩

theorem pz_diff_norm (c : Q) (T : Nat) (t t' : R) :
    R.Le (norm (pz c T t + -pz c T t')) (R.abs (t + -t')) := by
  show R.Le (R.abs (R.ofQ c + -R.ofQ c) + R.abs (R.clampQ (-mq (T + 2)) (mq (T + 2)) t + -R.clampQ (-mq (T + 2)) (mq (T + 2)) t'))
    (R.abs (t + -t'))
  refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.sub_self_eqv _)) (R.abs_of_nonneg (R.le_refl _))))
    (R.abs_clampQ_sub _ _ t t')) (R.le_of_eqv (RE.eqv [R.abs (t + -t')] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
      fun _ => by simp only [RE.ev]; qeqA))

/-- **`t ↦ F_S(w(t))` is uniformly continuous.** -/
theorem uci_alLine (S : Nat → Bool) {w0 η c : Q} {j : Nat} (hj : Q.Le (1 + invSucc j) (w0 + η * c))
    (hη0 : Q.Le 0 η) (hη1 : Q.Le η 1) (T M : Nat) :
    UCI (fun t => alSer S (wzA w0 η c T t) (wzA_half hj T t)) M
      (fun k => (zC0 j * (2 * j + 1 + 2) * (0 + 1) + (4 * j + 3)) +
        (2 * (8 * j + 8) * (2 * j + 1 + 2) + 2 + 1) * (k + 1)) := by
  intro k t t' _ _ htt
  iset B' := 2 * (8 * j + 8) * (2 * j + 1 + 2) + 2
  iset ω0 := zC0 j * (2 * j + 1 + 2) * (0 + 1) + (4 * j + 3)
  iset z := wzA w0 η c T t'
  iset h := wzA w0 η c T t + -wzA w0 η c T t'
  have hz : ZHalf j z := wzA_half hj T t'
  have ezh : Eqv (z + h) (wzA w0 η c T t) := split_algQ _ _
  have hzh : ZHalf j (z + h) := R.le_trans (wzA_half hj T t) (R.le_of_eqv (R.eqv_symm ezh.1))
  have hh : R.Le (norm h) (R.abs (t + -t')) := by
    refine R.le_of_eqv_of_le (norm_respects (wz_diff_alg _ _ _ _)) (R.le_of_eqv_of_le (norm_ofR_mul _ _) ?_)
    refine R.le_trans (R.mul_le_mul_nonneg (absQle (show Q.Le (Q.abs η) 1 by
      unfold Q.Le Q.abs at *; simp only at *; rw [Int.natAbs_of_nonneg (by
        have := hη0; unfold Q.Le at this; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at this; omega)]
      exact hη1)) (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) (pz_diff_norm c T t t')) ?_)
    exact R.le_of_eqv (RE.eqv [R.abs (t + -t')] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA)
  have hstep : R.Le (R.abs (t + -t')) (R.ofQ (invSucc ω0)) :=
    R.le_trans htt (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have hD := alS_hasDeriv S j 0 z h hz hzh (R.le_trans hh hstep)
  have hG := dLim_bd (alfd_dbound S hz)
  -- `‖F(z+h) − F z‖ ≤ (B'+1)‖h‖`
  have hdiff : R.Le (norm (sF (fun n s => alc S n * npow s n) (fun s hs => alf_dbound S hs) (z + h) hzh +
      -sF (fun n s => alc S n * npow s n) (fun s hs => alf_dbound S hs) z hz)) (R.ofQ (mq (B' + 1)) * norm h) := by
    iset A := sF (fun n s => alc S n * npow s n) (fun s hs => alf_dbound S hs) (z + h) hzh
    iset B := sF (fun n s => alc S n * npow s n) (fun s hs => alf_dbound S hs) z hz
    iset G := sF' (fun n s => alc S n * gterm s n) (fun s hs => alfd_dbound S hs) z hz
    have e : Eqv (A + -B) ((A + -B + -(G * h)) + G * h) := eqv_symm (split_algQ' _ _)
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hD
      (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg hG (norm_nonneg _)))) (R.le_of_eqv ?_)))
    exact RE.eqv [norm h] (e1 := .add (.mul (.const (invSucc 0)) (.var 0)) (.mul (.const (mq B')) (.var 0)))
      (e2 := .mul (.const (mq (B' + 1))) (.var 0)) fun _ => by simp only [RE.ev]; qeqA
  have e1 : Eqv (alSer S (wzA w0 η c T t) (wzA_half hj T t)) (sF (fun n s => alc S n * npow s n) (fun s hs => alf_dbound S hs) (z + h) hzh) :=
    eqv_trans (alSer_resp S _ hzh (eqv_symm ezh)) (alSer_eq_sF S hzh)
  have e2 : Eqv (alSer S (wzA w0 η c T t') (wzA_half hj T t')) (sF (fun n s => alc S n * npow s n) (fun s hs => alf_dbound S hs) z hz) :=
    alSer_eq_sF S hz
  refine R.le_of_eqv_of_le (norm_respects (add_respects e1 (neg_respects e2))) (R.le_trans hdiff ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans hh htt))
    (R.le_of_eqv_of_le (R.eqv_symm (ofQ_mulA _ _)) (R.ofQ_le (qle_frac ?_)))
  exact Nat.le_succ_of_le (Nat.le_add_left _ _)

end Cx

end TDLean.Constructive
