/-
  TDLean.Constructive.CxPoly -- **complex polynomials** as coefficient lists (lowest degree first),
  toward the fundamental theorem of algebra.

  * `peval` (Horner), `padd`, `pscale`, `pmulLin` (multiplication by `c + X`), and the **Taylor
    shift** `pshift p c` with `peval (pshift p c) w = peval p (c + w)` (`Cx.peval_pshift`);
  * coefficients `pcoef`, `peval p x = Σ_j pcoef p j · xʲ` (`Cx.peval_dsum`);
  * the shift keeps the length and the leading coefficient (`Cx.pshift_length`, `Cx.pshift_lead`),
    and its constant term is the value `p(c)` (`Cx.pshift_const`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStirling

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Horner evaluation of a coefficient list `[a₀, a₁, …]`. -/
def peval : List Cx → Cx → Cx
  | [], _ => ofR (R.ofQ 0)
  | a :: p, x => a + x * peval p x

/-- Coefficientwise sum. -/
def padd : List Cx → List Cx → List Cx
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Multiplication by a constant. -/
def pscale (c : Cx) : List Cx → List Cx
  | [] => []
  | a :: p => (c * a) :: pscale c p

/-- Multiplication by `c + X`. -/
def pmulLin (c : Cx) (p : List Cx) : List Cx := padd (pscale c p) (ofR (R.ofQ 0) :: p)

/-- **The Taylor shift**: the coefficients of `w ↦ p(c + w)`. -/
def pshift : List Cx → Cx → List Cx
  | [], _ => []
  | a :: p, c => padd [a] (pmulLin c (pshift p c))

/-- The `j`-th coefficient (zero beyond the list). -/
def pcoef : List Cx → Nat → Cx
  | [], _ => ofR (R.ofQ 0)
  | a :: _, 0 => a
  | _ :: p, j + 1 => pcoef p j

theorem pi1 (q : Cx) : Eqv (ofR (R.ofQ 0) + q) q := ⟨RE.eqv [q.re, q.im]
      (e1 := (.add (.const 0) (.var 0)))
      (e2 := (.var 0)) fun v => by qringc,
    RE.eqv [q.re, q.im]
      (e1 := (.add (.const 0) (.var 1)))
      (e2 := (.var 1)) fun v => by qringc⟩
theorem pi2 (a b x P Q : Cx) : Eqv ((a + b) + x * (P + Q)) ((a + x * P) + (b + x * Q)) := ⟨RE.eqv [a.re, a.im, b.re, b.im, x.re, x.im, P.re, P.im, Q.re, Q.im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.add (.mul (.var 4) (.add (.var 6) (.var 8))) (.neg (.mul (.var 5) (.add (.var 7) (.var 9)))))))
      (e2 := (.add (.add (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.add (.var 2) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))))) fun v => by qringc,
    RE.eqv [a.re, a.im, b.re, b.im, x.re, x.im, P.re, P.im, Q.re, Q.im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.add (.mul (.var 4) (.add (.var 7) (.var 9))) (.mul (.var 5) (.add (.var 6) (.var 8))))))
      (e2 := (.add (.add (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.add (.var 3) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))))) fun v => by qringc⟩
theorem pi3 (c a x P : Cx) : Eqv (c * a + x * (c * P)) (c * (a + x * P)) := ⟨RE.eqv [c.re, c.im, a.re, a.im, x.re, x.im, P.re, P.im]
      (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.neg (.mul (.var 5) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))) (.neg (.mul (.var 1) (.add (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))) fun v => by qringc,
    RE.eqv [c.re, c.im, a.re, a.im, x.re, x.im, P.re, P.im]
      (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.mul (.var 5) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))) (.mul (.var 1) (.add (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))) fun v => by qringc⟩
theorem pi4 (c E x : Cx) : Eqv (c * E + (ofR (R.ofQ 0) + x * E)) ((c + x) * E) := ⟨RE.eqv [c.re, c.im, E.re, E.im, x.re, x.im]
      (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.const 0) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))))))
      (e2 := (.add (.mul (.add (.var 0) (.var 4)) (.var 2)) (.neg (.mul (.add (.var 1) (.var 5)) (.var 3))))) fun v => by qringc,
    RE.eqv [c.re, c.im, E.re, E.im, x.re, x.im]
      (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.const 0) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))))))
      (e2 := (.add (.mul (.add (.var 0) (.var 4)) (.var 3)) (.mul (.add (.var 1) (.var 5)) (.var 2)))) fun v => by qringc⟩
theorem pi5 (a w c E : Cx) : Eqv ((a + w * ofR (R.ofQ 0)) + (c + w) * E) (a + (c + w) * E) := ⟨RE.eqv [a.re, a.im, w.re, w.im, c.re, c.im, E.re, E.im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.const 0)) (.neg (.mul (.var 3) (.const 0))))) (.add (.mul (.add (.var 4) (.var 2)) (.var 6)) (.neg (.mul (.add (.var 5) (.var 3)) (.var 7))))))
      (e2 := (.add (.var 0) (.add (.mul (.add (.var 4) (.var 2)) (.var 6)) (.neg (.mul (.add (.var 5) (.var 3)) (.var 7)))))) fun v => by qringc,
    RE.eqv [a.re, a.im, w.re, w.im, c.re, c.im, E.re, E.im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 0)))) (.add (.mul (.add (.var 4) (.var 2)) (.var 7)) (.mul (.add (.var 5) (.var 3)) (.var 6)))))
      (e2 := (.add (.var 1) (.add (.mul (.add (.var 4) (.var 2)) (.var 7)) (.mul (.add (.var 5) (.var 3)) (.var 6))))) fun v => by qringc⟩
theorem pi6 (q : Cx) : Eqv (q + ofR (R.ofQ 0)) q := ⟨RE.eqv [q.re, q.im]
      (e1 := (.add (.var 0) (.const 0)))
      (e2 := (.var 0)) fun v => by qringc,
    RE.eqv [q.re, q.im]
      (e1 := (.add (.var 1) (.const 0)))
      (e2 := (.var 1)) fun v => by qringc⟩
theorem pi7 (a P : Cx) : Eqv (a + ofR (R.ofQ 0) * P) a := ⟨RE.eqv [a.re, a.im, P.re, P.im]
      (e1 := (.add (.var 0) (.add (.mul (.const 0) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))
      (e2 := (.var 0)) fun v => by qringc,
    RE.eqv [a.re, a.im, P.re, P.im]
      (e1 := (.add (.var 1) (.add (.mul (.const 0) (.var 3)) (.mul (.const 0) (.var 2)))))
      (e2 := (.var 1)) fun v => by qringc⟩
theorem pi9 (x b y : Cx) : Eqv (x * (b * y)) (b * (y * x)) := ⟨RE.eqv [x.re, x.im, b.re, b.im, y.re, y.im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))))) fun v => by qringc,
    RE.eqv [x.re, x.im, b.re, b.im, y.re, y.im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))))) fun v => by qringc⟩
theorem pi10 (x A B : Cx) : Eqv (x * (A + B)) (x * A + x * B) := ⟨RE.eqv [x.re, x.im, A.re, A.im, B.re, B.im]
      (e1 := (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3) (.var 5))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))) fun v => by qringc,
    RE.eqv [x.re, x.im, A.re, A.im, B.re, B.im]
      (e1 := (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4)))))
      (e2 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))) fun v => by qringc⟩
theorem pi11 (c L : Cx) : Eqv (c * ofR (R.ofQ 0) + L) L := ⟨RE.eqv [c.re, c.im, L.re, L.im]
      (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))) (.var 2)))
      (e2 := (.var 2)) fun v => by qringc,
    RE.eqv [c.re, c.im, L.re, L.im]
      (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (.var 3)))
      (e2 := (.var 3)) fun v => by qringc⟩

theorem peval_padd : ∀ (p q : List Cx) (x : Cx), Eqv (peval (padd p q) x) (peval p x + peval q x)
  | [], q, x => eqv_symm (pi1 _)
  | a :: p, [], x => eqv_symm (pi6 _)
  | a :: p, b :: q, x => eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (peval_padd p q x))) (pi2 _ _ _ _ _)

theorem peval_pscale (c : Cx) : ∀ (p : List Cx) (x : Cx), Eqv (peval (pscale c p) x) (c * peval p x)
  | [], x => eqv_symm (mul_zero_eqv _)
  | a :: p, x => eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (peval_pscale c p x)))
      (pi3 _ _ _ _)

theorem peval_pmulLin (c : Cx) (p : List Cx) (x : Cx) :
    Eqv (peval (pmulLin c p) x) ((c + x) * peval p x) :=
  eqv_trans (peval_padd _ _ x) (eqv_trans (add_respects (peval_pscale c p x) (eqv_refl _)) (pi4 _ _ _))

/-- **`peval (pshift p c) w = peval p (c + w)`.** -/
theorem peval_pshift : ∀ (p : List Cx) (c w : Cx), Eqv (peval (pshift p c) w) (peval p (c + w))
  | [], c, w => eqv_refl _
  | a :: p, c, w => by
    refine eqv_trans (peval_padd _ _ w) (eqv_trans (add_respects (eqv_refl _) (eqv_trans
      (peval_pmulLin c _ w) (mul_respects (eqv_refl _) (peval_pshift p c w)))) (pi5 _ _ _ _))

/-- The value at `0` is the constant coefficient. -/
theorem peval_zero : ∀ (p : List Cx), Eqv (peval p (ofR (R.ofQ 0))) (pcoef p 0)
  | [] => eqv_refl _
  | a :: p => pi7 _ _

theorem peval_respects_arg : ∀ (p : List Cx) {x y : Cx}, Eqv x y → Eqv (peval p x) (peval p y)
  | [], _, _, _ => eqv_refl _
  | a :: p, _, _, h => add_respects (eqv_refl _) (mul_respects h (peval_respects_arg p h))

/-- **The constant term of the shift is `p(c)`.** -/
theorem pshift_const (p : List Cx) (c : Cx) : Eqv (pcoef (pshift p c) 0) (peval p c) :=
  eqv_trans (eqv_symm (peval_zero _)) (eqv_trans (peval_pshift p c _) (peval_respects_arg p (pi6 c)))

theorem pcoef_padd : ∀ (p q : List Cx) (j : Nat), Eqv (pcoef (padd p q) j) (pcoef p j + pcoef q j)
  | [], q, j => eqv_symm (pi1 _)
  | a :: p, [], j => eqv_symm (pi6 _)
  | a :: p, b :: q, 0 => eqv_refl _
  | a :: p, b :: q, j + 1 => pcoef_padd p q j

theorem pcoef_pscale (c : Cx) : ∀ (p : List Cx) (j : Nat), Eqv (pcoef (pscale c p) j) (c * pcoef p j)
  | [], j => eqv_symm (mul_zero_eqv _)
  | a :: p, 0 => eqv_refl _
  | a :: p, j + 1 => pcoef_pscale c p j

theorem pcoef_ge : ∀ (p : List Cx) (j : Nat), p.length ≤ j → pcoef p j = ofR (R.ofQ 0)
  | [], _, _ => rfl
  | a :: p, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a :: p, j + 1, h => pcoef_ge p j (Nat.le_of_succ_le_succ h)

theorem padd_length : ∀ (p q : List Cx), (padd p q).length = Nat.max p.length q.length
  | [], q => (Nat.zero_max _).symm
  | a :: p, [] => (Nat.max_zero _).symm
  | a :: p, b :: q => by
    show (padd p q).length + 1 = Nat.max (p.length + 1) (q.length + 1)
    rw [padd_length p q]; exact (Nat.succ_max_succ _ _).symm

theorem pscale_length (c : Cx) : ∀ (p : List Cx), (pscale c p).length = p.length
  | [] => rfl
  | a :: p => congrArg (· + 1) (pscale_length c p)

theorem pmulLin_length (c : Cx) (p : List Cx) : (pmulLin c p).length = p.length + 1 := by
  unfold pmulLin; rw [padd_length, pscale_length]; exact Nat.max_eq_right (Nat.le_succ _)

/-- **The shift keeps the length.** -/
theorem pshift_length (c : Cx) : ∀ (p : List Cx), (pshift p c).length = p.length
  | [] => rfl
  | a :: p => by
    show (padd [a] (pmulLin c (pshift p c))).length = p.length + 1
    rw [padd_length, pmulLin_length, pshift_length c p]
    exact Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le _))

/-- **The shift keeps the leading coefficient.** -/
theorem pshift_lead (c : Cx) : ∀ (p : List Cx) (m : Nat), p.length = m + 1 →
    Eqv (pcoef (pshift p c) m) (pcoef p m)
  | [], _, h => absurd h (Nat.succ_ne_zero _).symm
  | [a], 0, _ => pi6 a
  | a :: b :: p, 0, h => absurd (Nat.succ.inj h) (Nat.succ_ne_zero _)
  | a :: p, m + 1, h => by
    have hp : p.length = m + 1 := Nat.succ.inj h
    have e1 := pcoef_padd [a] (pmulLin c (pshift p c)) (m + 1)
    have e2 := pcoef_padd (pscale c (pshift p c)) (ofR (R.ofQ 0) :: pshift p c) (m + 1)
    have e3 := pcoef_pscale c (pshift p c) (m + 1)
    have e4 : pcoef (pshift p c) (m + 1) = ofR (R.ofQ 0) :=
      pcoef_ge _ _ (by rw [pshift_length, hp])
    have ih := pshift_lead c p m hp
    show Eqv (pcoef (padd [a] (pmulLin c (pshift p c))) (m + 1)) (pcoef p m)
    refine eqv_trans e1 (eqv_trans (pi1 _) (eqv_trans e2 (eqv_trans (add_respects (eqv_trans e3
      (by rw [e4]; exact eqv_refl _)) (eqv_refl _)) (eqv_trans (pi11 c _) ih))))

theorem dsum_zeros : ∀ N, Eqv (dsum (fun _ => ofR (R.ofQ 0)) N) (ofR (R.ofQ 0))
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (dsum_zeros N) (eqv_refl _)) (pi6 _)

/-- **`peval p x = Σ_{j ≤ N} pcoef p j · xʲ`** whenever the list has at most `N + 1` entries. -/
theorem peval_dsum : ∀ (p : List Cx) (x : Cx) (N : Nat), p.length ≤ N + 1 →
    Eqv (peval p x) (dsum (fun j => pcoef p j * pow x j) N)
  | [], x, N, _ => eqv_symm (eqv_trans (dsum_respects (fun j => eqv_trans (mul_comm' _ _)
      (mul_zero_eqv _)) N) (dsum_zeros N))
  | [a], x, 0, _ => eqv_trans (add_respects (eqv_refl a) (mul_zero_eqv x)) (eqv_trans (pi6 a)
      (eqv_symm (mul_one_eqv a)))
  | a :: b :: p, x, 0, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | a :: p, x, M + 1, h => by
    have ih := peval_dsum p x M (Nat.le_of_succ_le_succ h)
    refine eqv_trans ?_ (eqv_symm (dsum_succ _ M))
    refine add_respects (eqv_symm (mul_one_eqv a)) (eqv_trans (mul_respects (eqv_refl _) ih)
      (eqv_trans (eqv_symm (dsum_cmul x _ M)) (dsum_respects (fun j => pi9 x _ _) M)))

end Cx

end TDLean.Constructive
