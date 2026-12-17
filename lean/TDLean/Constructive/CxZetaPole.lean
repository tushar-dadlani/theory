/-
  TDLean.Constructive.CxZetaPole -- `ζ` is differentiable away from `1`, with a simple pole of
  residue `1`.

  * **`‖1/z‖ ≤ 2(k+1)`** for `‖z‖ ≥ 1/(k+1)` (`Cx.norm_inv_le`): `(|re| + |im|)² ≤ 2|z|²` and
    `|z|² · (1/|z|²) = 1`.
  * **`1/(s−1)` is differentiable** on `‖s − 1‖ ≥ 1/(k+1)` (`Cx.pinv_hasDeriv`), with derivative
    `−1/(s−1)²`: `B − A + A² h = A² B h²` for `A = 1/u`, `B = 1/(u+h)`, using only `u A = 1`,
    `(u+h) B = 1` (`Cx.inv_rem`).
  * **`ζ = 1/(s−1) + η` is differentiable** on the strip `Re s ≥ 1/(j+1)`, the disk `‖s‖ ≤ S`,
    away from `1` (`Cx.zetaC_hasDeriv`), with `ζ' = −1/(s−1)² + η'`.
  * **The residue**: `‖η(s)‖ ≤ B` on strip `∩` disk (`Cx.eta_norm_le`), so
    `‖(s − 1) ζ(s) − 1‖ ≤ B ‖s − 1‖` (`Cx.zetaC_residue`): a simple pole with residue `1`,
    quantitatively.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEtaDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `‖1/z‖ ≤ 2(k+1)` -/

theorem norm_inv_eqv (z : Cx) (a : Apart0 z) :
    R.Eqv (norm (inv z a)) ((R.abs z.re + R.abs z.im) * R.inv (normSq z) (normSqPB a)) := by
  have hI := R.inv_nonneg (normSq z) (normSqPB a)
  change R.Eqv (R.abs (z.re * R.inv (normSq z) (normSqPB a)) +
    R.abs (-(z.im * R.inv (normSq z) (normSqPB a)))) _
  generalize R.inv (normSq z) (normSqPB a) = I at hI ⊢
  exact R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects
    (R.eqv_refl _) (R.abs_of_nonneg hI))) (R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans
      (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg hI)))))
    (RE.eqv [R.abs z.re, R.abs z.im, I] (e1 := .add (.mul (.var 0) (.var 2))
      (.mul (.var 1) (.var 2))) (e2 := .mul (.add (.var 0) (.var 1)) (.var 2)) fun v => by qring)

/-- **`‖1/z‖ ≤ 2(k+1)`** for `‖z‖ ≥ 1/(k+1)`. -/
theorem norm_inv_le (z : Cx) (a : Apart0 z) :
    R.Le (norm (inv z a)) (R.ofQ (mq (2 * (a.k + 1)))) := by
  have hI := R.inv_nonneg (normSq z) (normSqPB a)
  have hNI := R.mul_inv (normSq z) (normSqPB a)
  have hc : R.Le (R.ofQ (invSucc a.k)) (R.abs z.re + R.abs z.im) := a.bound
  have hX2 := R.le_of_le_of_eqv (sq_le_two_sq (R.abs z.re) (R.abs z.im)) (R.add_respects
    (R.add_respects (abs_sq_eqv _) (abs_sq_eqv _)) (R.add_respects (abs_sq_eqv _) (abs_sq_eqv _)))
  have hX0 := R.add_le_add (R.abs_nonneg z.re) (R.abs_nonneg z.im)
  refine R.le_of_eqv_of_le (norm_inv_eqv z a) ?_
  generalize R.inv (normSq z) (normSqPB a) = I at hI hNI ⊢
  unfold normSq at hNI
  generalize z.re * z.re + z.im * z.im = N at hNI hX2
  generalize R.abs z.re + R.abs z.im = X at hc hX2 hX0 ⊢
  generalize a.k = k at hc ⊢
  have hX0' : R.Le (R.ofQ 0) X := R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const 0) (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide) hX0
  have hXI := R.mul_nonneg hX0' hI
  -- `(X I) c ≤ (X I) X = (X X) I ≤ 2 N I = 2`
  have h1 : R.Le (X * I * R.ofQ (invSucc k)) (R.ofQ 2) :=
    R.le_trans (R.mul_le_mul_left' hXI hc) (R.le_trans (R.le_of_eqv (RE.eqv [X, I]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 0)) (e2 := .mul (.mul (.var 0) (.var 0))
        (.var 1)) fun v => by qring)) (R.le_trans (R.mul_le_mul_nonneg hX2 hI)
          (R.le_of_eqv (R.eqv_trans (RE.eqv [N, I] (e1 := .mul (.add (.var 0) (.var 0)) (.var 1))
            (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) fun v => by qring)
            (R.eqv_trans (R.add_respects hNI hNI) (RE.eqv [] (e1 := .add (.const 1) (.const 1))
              (e2 := .const 2) fun v => by
                simp only [RE.ev]; unfold Q.Eqv; decide))))))
  exact R.le_of_eqv_of_le (RE.eqv [X * I] (e1 := .var 0)
    (e2 := .mul (.mul (.var 0) (.const (invSucc k))) (.const (mq (k + 1)))) fun v => by
      simp only [RE.ev]; generalize v 0 = x
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
      first | iring | (push_cast; iring))
    (R.le_trans (R.mul_le_mul_nonneg h1 (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const 2) (.const (mq (k + 1)))) (e2 := .const (mq (2 * (k + 1))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
          Int.natCast_mul, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
        first | iring | (push_cast; iring))))

/-! ## `1/(s−1)` is differentiable -/

theorem inv_i1_alg (A B s h : Cx) :
    Eqv (B * ((s + -ofR (R.ofQ 1)) * A) + -(A * (((s + h) + -ofR (R.ofQ 1)) * B)) +
      -((-(A * A)) * h)) ((A * h) * (A + -B)) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, s.re, s.im, h.re, h.im]
    (e1 := (.add (.add (.add (.mul (.var 2) (.add (.mul (.add (.var 4) (.neg (.const 1))) (.var
      0)) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.var 1))))) (.neg (.mul (.var 3) (.add
      (.mul (.add (.var 4) (.neg (.const 1))) (.var 1)) (.mul (.add (.var 5) (.neg (.const 0)))
      (.var 0)))))) (.neg (.add (.mul (.var 0) (.add (.mul (.add (.add (.var 4) (.var 6)) (.neg
      (.const 1))) (.var 2)) (.neg (.mul (.add (.add (.var 5) (.var 7)) (.neg (.const 0))) (.var
      3))))) (.neg (.mul (.var 1) (.add (.mul (.add (.add (.var 4) (.var 6)) (.neg (.const 1)))
      (.var 3)) (.mul (.add (.add (.var 5) (.var 7)) (.neg (.const 0))) (.var 2)))))))) (.neg
      (.add (.mul (.neg (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (.var 6))
      (.neg (.mul (.neg (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) (.var 7)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.var
      0) (.neg (.var 2)))) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))
      (.add (.var 1) (.neg (.var 3)))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [A.re, A.im, B.re, B.im, s.re, s.im, h.re, h.im]
    (e1 := (.add (.add (.add (.mul (.var 2) (.add (.mul (.add (.var 4) (.neg (.const 1))) (.var
      1)) (.mul (.add (.var 5) (.neg (.const 0))) (.var 0)))) (.mul (.var 3) (.add (.mul (.add
      (.var 4) (.neg (.const 1))) (.var 0)) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.var
      1)))))) (.neg (.add (.mul (.var 0) (.add (.mul (.add (.add (.var 4) (.var 6)) (.neg (.const
      1))) (.var 3)) (.mul (.add (.add (.var 5) (.var 7)) (.neg (.const 0))) (.var 2)))) (.mul
      (.var 1) (.add (.mul (.add (.add (.var 4) (.var 6)) (.neg (.const 1))) (.var 2)) (.neg (.mul
      (.add (.add (.var 5) (.var 7)) (.neg (.const 0))) (.var 3)))))))) (.neg (.add (.mul (.neg
      (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (.var 7)) (.mul (.neg (.add
      (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) (.var 6))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.var
      1) (.neg (.var 3)))) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.add
      (.var 0) (.neg (.var 2))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem inv_i2_alg (A B s h : Cx) :
    Eqv (A * (((s + h) + -ofR (R.ofQ 1)) * B) + -(B * ((s + -ofR (R.ofQ 1)) * A)))
      ((A * B) * h) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, s.re, s.im, h.re, h.im]
    (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.add (.add (.var 4) (.var 6)) (.neg (.const
      1))) (.var 2)) (.neg (.mul (.add (.add (.var 5) (.var 7)) (.neg (.const 0))) (.var 3)))))
      (.neg (.mul (.var 1) (.add (.mul (.add (.add (.var 4) (.var 6)) (.neg (.const 1))) (.var 3))
      (.mul (.add (.add (.var 5) (.var 7)) (.neg (.const 0))) (.var 2)))))) (.neg (.add (.mul
      (.var 2) (.add (.mul (.add (.var 4) (.neg (.const 1))) (.var 0)) (.neg (.mul (.add (.var 5)
      (.neg (.const 0))) (.var 1))))) (.neg (.mul (.var 3) (.add (.mul (.add (.var 4) (.neg
      (.const 1))) (.var 1)) (.mul (.add (.var 5) (.neg (.const 0))) (.var 0)))))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 6))
      (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 7)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [A.re, A.im, B.re, B.im, s.re, s.im, h.re, h.im]
    (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.add (.add (.var 4) (.var 6)) (.neg (.const
      1))) (.var 3)) (.mul (.add (.add (.var 5) (.var 7)) (.neg (.const 0))) (.var 2)))) (.mul
      (.var 1) (.add (.mul (.add (.add (.var 4) (.var 6)) (.neg (.const 1))) (.var 2)) (.neg (.mul
      (.add (.add (.var 5) (.var 7)) (.neg (.const 0))) (.var 3)))))) (.neg (.add (.mul (.var 2)
      (.add (.mul (.add (.var 4) (.neg (.const 1))) (.var 1)) (.mul (.add (.var 5) (.neg (.const
      0))) (.var 0)))) (.mul (.var 3) (.add (.mul (.add (.var 4) (.neg (.const 1))) (.var 0))
      (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.var 1)))))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 7))
      (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 6))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-- The domain `‖s − 1‖ ≥ 1/(k+1)`. -/
abbrev PDom (k : Nat) (s : Cx) : Prop := R.Le (R.ofQ (invSucc k)) (norm (s + -ofR (R.ofQ 1)))

/-- `1/(s−1)` on `‖s − 1‖ ≥ 1/(k+1)`. -/
def pinv (k : Nat) (s : Cx) (hs : PDom k s) : Cx := inv (s + -ofR (R.ofQ 1)) ⟨k, hs⟩

/-- The constant `(2(k+1))³`. -/
def pC (k : Nat) : Nat := 2 * (k + 1) * (2 * (k + 1)) * (2 * (k + 1))

theorem cube_bound {k : Nat} {a b H : R} (ha0 : R.Le (R.ofQ 0) a) (hb0 : R.Le (R.ofQ 0) b)
    (ha : R.Le a (R.ofQ (mq (2 * (k + 1)))))
    (hb : R.Le b (R.ofQ (mq (2 * (k + 1))))) :
    R.Le ((a * H) * ((a * b) * H)) (R.ofQ (mq (pC k)) * (H * H)) := by
  have hc := R.ofQ_le (ofInt_nonneg (2 * (k + 1)))
  have hab : R.Le (a * b) (R.ofQ (mq (2 * (k + 1))) * R.ofQ (mq (2 * (k + 1)))) :=
    R.le_trans (R.mul_le_mul_nonneg ha hb0) (R.mul_le_mul_left' hc hb)
  have haab : R.Le (a * (a * b)) (R.ofQ (mq (2 * (k + 1))) *
      (R.ofQ (mq (2 * (k + 1))) * R.ofQ (mq (2 * (k + 1))))) :=
    R.le_trans (R.mul_le_mul_nonneg ha (R.mul_nonneg ha0 hb0)) (R.mul_le_mul_left' hc hab)
  refine R.le_of_eqv_of_le (RE.eqv [a, b, H] (e1 := .mul (.mul (.var 0) (.var 2))
    (.mul (.mul (.var 0) (.var 1)) (.var 2))) (e2 := .mul (.mul (.var 0) (.mul (.var 0) (.var 1)))
      (.mul (.var 2) (.var 2))) fun v => by qring)
    (R.le_trans (R.mul_le_mul_nonneg haab (R.mul_self_nonneg H)) (R.le_of_eqv ?_))
  exact RE.eqv [H] (e1 := .mul (.mul (.const (mq (2 * (k + 1)))) (.mul (.const (mq (2 * (k + 1))))
    (.const (mq (2 * (k + 1)))))) (.mul (.var 0) (.var 0)))
    (e2 := .mul (.const (mq (pC k))) (.mul (.var 0) (.var 0))) fun v => by
      simp only [RE.ev]; unfold pC; generalize v 0 = x
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **`‖1/(s+h−1) − 1/(s−1) + h/(s−1)²‖ ≤ (2(k+1))³ ‖h‖²`.** -/
theorem inv_rem {k : Nat} {s h : Cx} (hs : PDom k s) (hsh : PDom k (s + h)) :
    R.Le (norm (pinv k (s + h) hsh + -pinv k s hs + -((-(pinv k s hs * pinv k s hs)) * h)))
      (R.ofQ (mq (pC k)) * (norm h * norm h)) := by
  have hA : R.Le (norm (pinv k s hs)) (R.ofQ (mq (2 * (k + 1)))) := norm_inv_le _ ⟨k, hs⟩
  have hB : R.Le (norm (pinv k (s + h) hsh)) (R.ofQ (mq (2 * (k + 1)))) := norm_inv_le _ ⟨k, hsh⟩
  have uA : Eqv ((s + -ofR (R.ofQ 1)) * pinv k s hs) (ofR (R.ofQ 1)) := mul_inv _ _
  have uB : Eqv (((s + h) + -ofR (R.ofQ 1)) * pinv k (s + h) hsh) (ofR (R.ofQ 1)) := mul_inv _ _
  generalize pinv k s hs = A at hA uA ⊢
  generalize pinv k (s + h) hsh = B at hB uB ⊢
  have hA' : Eqv (A * (((s + h) + -ofR (R.ofQ 1)) * B)) A :=
    eqv_trans (mul_respects (eqv_refl _) uB) (mul_one_eqv _)
  have hB' : Eqv (B * ((s + -ofR (R.ofQ 1)) * A)) B :=
    eqv_trans (mul_respects (eqv_refl _) uA) (mul_one_eqv _)
  have e : Eqv (B + -A + -((-(A * A)) * h)) ((A * h) * ((A * B) * h)) :=
    eqv_trans (add_respects (add_respects (eqv_symm hB') (neg_respects (eqv_symm hA')))
      (eqv_refl _)) (eqv_trans (inv_i1_alg A B s h) (mul_respects (eqv_refl _)
        (eqv_trans (add_respects (eqv_symm hA') (neg_respects (eqv_symm hB')))
          (inv_i2_alg A B s h))))
  have hh0 := norm_nonneg h
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (R.mul_le_mul_nonneg (norm_mul_le A h) (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left'
      (R.mul_nonneg (norm_nonneg A) hh0) (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg
        (norm_mul_le A B) hh0))) (cube_bound (norm_nonneg A) (norm_nonneg B) hA hB))))

/-! ## `ζ` away from `1` -/

/-- The domain of `ζ` away from `1`: strip `∩` disk `∩ {‖s − 1‖ ≥ 1/(k+1)}`. -/
abbrev CDom (j S k : Nat) (s : Cx) : Prop := EDom j S s ∧ PDom k s

/-- `ζ' = −1/(s−1)² + η'`. -/
def zetaCD (j S k : Nat) (s : Cx) (hs : CDom j S k s) : Cx :=
  -(pinv k s hs.2 * pinv k s hs.2) + etaD j S s hs.1.1 hs.1.2

/-- The constant `(2(k+1))³ + eC`. -/
def zpC (j S k : Nat) : Nat := pC k + eC j S

/-- `q (‖h‖²)` with `‖h‖ ≤ 1/(ω k + 1)` gives `≤ ‖h‖/(k+1)`, for `ω k = q (k+1) + c`. -/
theorem quad_to_lin {q c : Nat} (m : Nat) {η : R} (hn : R.Le (R.ofQ 0) η)
    (hsm : R.Le η (R.ofQ (invSucc (q * (m + 1) + c)))) :
    R.Le (R.ofQ (mq q) * (η * η)) (R.ofQ (invSucc m) * η) := by
  have hs2 : R.Le η (R.ofQ (invSucc (q * (m + 1)))) :=
    R.le_trans hsm (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.mul_le_mul_nonneg hs2 hn)) ?_
  exact R.le_trans (R.le_of_eqv (RE.eqv [η]
    (e1 := .mul (.const (mq q)) (.mul (.const (invSucc (q * (m + 1)))) (.var 0)))
    (e2 := .mul (.const (ofInt ((q : Nat) : Int) * invSucc (q * (m + 1)))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
      first | iring | (push_cast; iring)))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) hn)

/-- **`1/(s−1)` is differentiable** on `‖s − 1‖ ≥ 1/(k+1)`, with derivative `−1/(s−1)²`. -/
theorem pinv_hasDeriv (k : Nat) :
    HasDerivOnD (PDom k) (pinv k) (fun s hs => -(pinv k s hs * pinv k s hs))
      (fun m => pC k * (m + 1) + 0) := fun _ _ _ hs hsh hsm =>
  R.le_trans (inv_rem hs hsh) (quad_to_lin _ (norm_nonneg _) hsm)

/-- **`ζ = 1/(s−1) + η` is differentiable** away from `1` on strip `∩` disk, with
  `ζ' = −1/(s−1)² + η'` and the modulus `ω m = ((2(k+1))³ + eC)(m+1) + 4j + 3`. -/
theorem zetaC_hasDeriv (j S k : Nat) :
    HasDerivOnD (CDom j S k) (fun s hs => zetaC j S s hs.1.1 hs.1.2 ⟨k, hs.2⟩) (zetaCD j S k)
      (fun m => zpC j S k * (m + 1) + (4 * j + 3)) := by
  intro m s h hs hsh hsm
  have hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3))) :=
    R.le_trans hsm (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
  have r1 := inv_rem hs.2 hsh.2
  have r2 := eta_rem hs.1.1 hs.1.2 hsh.1.1 hsh.1.2 hh
  have hn := norm_nonneg h
  refine R.le_of_eqv_of_le (norm_respects (sum_id_alg _ _ _ _ _ _ _)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add r1 r2) (R.le_trans (R.le_of_eqv ?_)
      (quad_to_lin _ hn hsm))))
  generalize norm h * norm h = H
  exact RE.eqv [H] (e1 := .add (.mul (.const (mq (pC k))) (.var 0))
    (.mul (.const (mq (eC j S))) (.var 0))) (e2 := .mul (.const (mq (zpC j S k))) (.var 0))
    fun v => by
      simp only [RE.ev]; unfold zpC; generalize pC k = A; generalize eC j S = B
      generalize v 0 = x
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]
      first | iring | (push_cast; iring)

/-! ## The residue -/

/-- The bound `‖η‖ ≤ K + K(j+1) + 2`, `K = 2 Kb S`. -/
def etaB (j S : Nat) : Nat := 2 * Kb S + 2 * Kb S * (j + 1) + 2

/-- **`‖η(s)‖ ≤ etaB`** on strip `∩` disk. -/
theorem eta_norm_le {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) :
    R.Le (norm (eta j S s hs hS)) (R.ofQ (mq (etaB j S))) := by
  have e := eta_spec hs hS 0 (dμ (2 * Kb S) j 0) (Nat.le_refl _)
  have t := R.le_trans (dclose (cterm_le hs hS) (Nat.zero_le (dμ (2 * Kb S) j 0)))
    (R.mul_le_mul_ofQ (ofInt_nonneg _) (rpow_le_one _ (R.ofQ_le (invSucc_nonneg j)) 0))
  have c0 : R.Le (norm (dsum (cterm s) 0)) (R.ofQ (mq (2 * Kb S)) * R.ofQ 1) :=
    R.le_trans (cterm_le hs hS 0) (R.mul_le_mul_ofQ (ofInt_nonneg _) (rpow_le_one _
      (R.le_trans (R.ofQ_le (invSucc_nonneg j)) (R.le_of_eqv_of_le (RE.eqv []
        (e1 := .const (invSucc j)) (e2 := .add (.const 0) (.const (invSucc j))) fun v => by
          simp only [RE.ev]; exact Q.eqv_symm (Q.zero_add_eqv _))
        (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.le_refl _)))) 0))
  have hZ : R.Le (norm (dsum (cterm s) (dμ (2 * Kb S) j 0)))
      (R.ofQ (mq (2 * Kb S)) * R.ofQ 1 + R.ofQ (mq (2 * Kb S * (j + 1))) * R.ofQ 1) :=
    R.le_of_eqv_of_le (norm_respects (sub_back (dsum (cterm s) 0)
      (dsum (cterm s) (dμ (2 * Kb S) j 0)))) (R.le_trans (norm_add_le _ _) (R.add_le_add c0
        (R.le_of_eqv_of_le (norm_neg _) (R.le_of_eqv_of_le (norm_sub_comm _ _) t))))
  generalize dsum (cterm s) (dμ (2 * Kb S) j 0) = Sv at e hZ
  generalize eta j S s hs hS = W at e ⊢
  refine R.le_of_eqv_of_le (norm_respects (sub_back Sv W)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add hZ (R.le_of_eqv_of_le (norm_neg _) e)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.mul (.const (mq (2 * Kb S))) (.const 1))
    (.mul (.const (mq (2 * Kb S * (j + 1)))) (.const 1))) (.const (invSucc 0 + invSucc 0)))
    (e2 := .const (mq (etaB j S))) fun v => by
      simp only [RE.ev]; unfold etaB; generalize Kb S = B
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      first | iring | (push_cast; iring)

theorem res_alg (u I E : Cx) :
    Eqv (u * (I + E) + -ofR (R.ofQ 1)) ((u * I + -ofR (R.ofQ 1)) + u * E) :=
  ⟨RE.eqv [u.re, u.im, I.re, I.im, E.re, E.im]
    (e1 := (.add (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var
      3) (.var 5))))) (.neg (.const 1))))
    (e2 := (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg
      (.const 1))) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [u.re, u.im, I.re, I.im, E.re, E.im]
    (e1 := (.add (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2)
      (.var 4)))) (.neg (.const 0))))
    (e2 := (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.const 0)))
      (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-- **The residue**: `‖(s − 1) ζ(s) − 1‖ ≤ etaB ‖s − 1‖` -- a simple pole with residue `1`. -/
theorem zetaC_residue {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))) :
    R.Le (norm ((s + -ofR (R.ofQ 1)) * zetaC j S s hs hS a + -ofR (R.ofQ 1)))
      (R.ofQ (mq (etaB j S)) * norm (s + -ofR (R.ofQ 1))) := by
  have h0 : R.Le (norm ((s + -ofR (R.ofQ 1)) * inv (s + -ofR (R.ofQ 1)) a + -ofR (R.ofQ 1)))
      (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (mul_inv _ a) (eqv_refl _))
      (sub_self_zero _)))
  refine R.le_of_eqv_of_le (norm_respects (res_alg _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add h0 (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left'
      (norm_nonneg _) (eta_norm_le hs hS)))) (R.le_of_eqv ?_)))
  exact RE.eqv [norm (s + -ofR (R.ofQ 1))] (e1 := .add (.const 0)
    (.mul (.var 0) (.const (mq (etaB j S))))) (e2 := .mul (.const (mq (etaB j S))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize mq (etaB j S) = B; generalize v 0 = x
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring

end Cx

end TDLean.Constructive
