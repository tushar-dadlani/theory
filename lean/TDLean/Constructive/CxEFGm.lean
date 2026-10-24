/-
  TDLean.Constructive.CxEFGm -- **EF7d-c: the test function `X^{s+1}/(s(s+1))` near the left edge**.

  `g_m(s) = X·X^s·k₀(s)k₋₁(s)` with the kernels `k_p = 1/(s − p)` clamped at radius `1/(m+1)`; on a rectangle with
  `Re s ≥ 1/(X+1)` and `m = 2X + 2` the kernels are exact, and `g_m` with its derivative
  `g_m′ = X·(X^s log X·k₀k₋₁ + X^s(−k₀²k₋₁ − k₀k₋₁²))` is `HoloR` data (`Cx.gm_holoR`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFConj

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem gmD_alg (c E l z i0 i1 : Cx) : Eqv ((ofR (R.ofQ 0) * E + c * (E * (ofR (R.ofQ 1) * l + z * ofR (R.ofQ 0)))) * (i0 * i1) + (c * E) * (-((ofR (R.ofQ 1) + ofR (R.ofQ 0)) * (i0 * i0)) * i1 + i0 * -((ofR (R.ofQ 1) + ofR (R.ofQ 0)) * (i1 * i1)))) (c * (E * l * (i0 * i1) + E * (-(i0 * i0) * i1 + i0 * -(i1 * i1)))) :=
  ⟨RE.eqv [(E).re, (E).im, (c).re, (c).im, (l).re, (l).im, (z).re, (z).im, (i0).re, (i0).im, (i1).re, (i1).im]
      (e1 := (.add (.add (.mul (.add (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.add (.mul (.var 2) (.add (.mul (.var 0) (.add (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5)))) (.add (.mul (.var 6) (.const 0)) (.neg (.mul (.var 7) (.const 0)))))) (.neg (.mul (.var 1) (.add (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4))) (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.const 0)))))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.add (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4))) (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.const 0))))) (.mul (.var 1) (.add (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5)))) (.add (.mul (.var 6) (.const 0)) (.neg (.mul (.var 7) (.const 0))))))))))) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.add (.add (.mul (.const 0) (.var 1)) (.mul (.const 0) (.var 0))) (.add (.mul (.var 2) (.add (.mul (.var 0) (.add (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4))) (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.const 0))))) (.mul (.var 1) (.add (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5)))) (.add (.mul (.var 6) (.const 0)) (.neg (.mul (.var 7) (.const 0)))))))) (.mul (.var 3) (.add (.mul (.var 0) (.add (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5)))) (.add (.mul (.var 6) (.const 0)) (.neg (.mul (.var 7) (.const 0)))))) (.neg (.mul (.var 1) (.add (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4))) (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.const 0)))))))))) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))) (.add (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))) (.add (.add (.mul (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))) (.neg (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8))))))) (.var 10)) (.neg (.mul (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8)))) (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))))) (.var 11)))) (.add (.mul (.var 8) (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11))))) (.neg (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10)))))))) (.neg (.mul (.var 9) (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10)))) (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11)))))))))))) (.neg (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.add (.add (.mul (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))) (.neg (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8))))))) (.var 11)) (.mul (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8)))) (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))))) (.var 10))) (.add (.mul (.var 8) (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10)))) (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11)))))))) (.mul (.var 9) (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11))))) (.neg (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10)))))))))))))))
      (e2 := (.add (.mul (.var 2) (.add (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))) (.add (.mul (.var 0) (.add (.add (.mul (.neg (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))) (.var 10)) (.neg (.mul (.neg (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8)))) (.var 11)))) (.add (.mul (.var 8) (.neg (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11)))))) (.neg (.mul (.var 9) (.neg (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10))))))))) (.neg (.mul (.var 1) (.add (.add (.mul (.neg (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))) (.var 11)) (.mul (.neg (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8)))) (.var 10))) (.add (.mul (.var 8) (.neg (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10))))) (.mul (.var 9) (.neg (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11))))))))))))) (.neg (.mul (.var 3) (.add (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))) (.add (.mul (.var 0) (.add (.add (.mul (.neg (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))) (.var 11)) (.mul (.neg (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8)))) (.var 10))) (.add (.mul (.var 8) (.neg (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10))))) (.mul (.var 9) (.neg (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11))))))))) (.mul (.var 1) (.add (.add (.mul (.neg (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))) (.var 10)) (.neg (.mul (.neg (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8)))) (.var 11)))) (.add (.mul (.var 8) (.neg (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11)))))) (.neg (.mul (.var 9) (.neg (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10)))))))))))))))
      fun v => by qr2,
   RE.eqv [(E).re, (E).im, (c).re, (c).im, (l).re, (l).im, (z).re, (z).im, (i0).re, (i0).im, (i1).re, (i1).im]
      (e1 := (.add (.add (.mul (.add (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.add (.mul (.var 2) (.add (.mul (.var 0) (.add (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5)))) (.add (.mul (.var 6) (.const 0)) (.neg (.mul (.var 7) (.const 0)))))) (.neg (.mul (.var 1) (.add (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4))) (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.const 0)))))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.add (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4))) (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.const 0))))) (.mul (.var 1) (.add (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5)))) (.add (.mul (.var 6) (.const 0)) (.neg (.mul (.var 7) (.const 0))))))))))) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.add (.add (.mul (.const 0) (.var 1)) (.mul (.const 0) (.var 0))) (.add (.mul (.var 2) (.add (.mul (.var 0) (.add (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4))) (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.const 0))))) (.mul (.var 1) (.add (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5)))) (.add (.mul (.var 6) (.const 0)) (.neg (.mul (.var 7) (.const 0)))))))) (.mul (.var 3) (.add (.mul (.var 0) (.add (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5)))) (.add (.mul (.var 6) (.const 0)) (.neg (.mul (.var 7) (.const 0)))))) (.neg (.mul (.var 1) (.add (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4))) (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.const 0)))))))))) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))) (.add (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))) (.add (.add (.mul (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))) (.neg (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8))))))) (.var 11)) (.mul (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8)))) (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))))) (.var 10))) (.add (.mul (.var 8) (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10)))) (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11)))))))) (.mul (.var 9) (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11))))) (.neg (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10))))))))))) (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.add (.add (.mul (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))) (.neg (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8))))))) (.var 10)) (.neg (.mul (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8)))) (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))))) (.var 11)))) (.add (.mul (.var 8) (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11))))) (.neg (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10)))))))) (.neg (.mul (.var 9) (.neg (.add (.mul (.add (.const 1) (.const 0)) (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10)))) (.mul (.add (.const 0) (.const 0)) (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11)))))))))))))))
      (e2 := (.add (.mul (.var 2) (.add (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))) (.add (.mul (.var 0) (.add (.add (.mul (.neg (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))) (.var 11)) (.mul (.neg (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8)))) (.var 10))) (.add (.mul (.var 8) (.neg (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10))))) (.mul (.var 9) (.neg (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11))))))))) (.mul (.var 1) (.add (.add (.mul (.neg (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))) (.var 10)) (.neg (.mul (.neg (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8)))) (.var 11)))) (.add (.mul (.var 8) (.neg (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11)))))) (.neg (.mul (.var 9) (.neg (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10)))))))))))) (.mul (.var 3) (.add (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))) (.add (.mul (.var 0) (.add (.add (.mul (.neg (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))) (.var 10)) (.neg (.mul (.neg (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8)))) (.var 11)))) (.add (.mul (.var 8) (.neg (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11)))))) (.neg (.mul (.var 9) (.neg (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10))))))))) (.neg (.mul (.var 1) (.add (.add (.mul (.neg (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))) (.var 11)) (.mul (.neg (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var 8)))) (.var 10))) (.add (.mul (.var 8) (.neg (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10))))) (.mul (.var 9) (.neg (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11)))))))))))))))
      fun v => by qr2⟩


/-- `1/(s(s+1))`, clamped at radius `1/(m+1)`. -/
def pkm (m : Nat) (s : Cx) : Cx := kern 0 0 m s * kern (-1) 0 m s

/-- **`g_m(s) = X·X^s/(s(s+1))`**, `X = N+1`. -/
def gm (N m : Nat) (s : Cx) : Cx := ofR (R.ofQ (mq (N + 1))) * ePow (R.lnat N) s * pkm m s

/-- Its derivative. -/
def gmD (N m : Nat) (s : Cx) : Cx :=
  ofR (R.ofQ (mq (N + 1))) * (ePow (R.lnat N) s * ofR (R.lnat N) * (kern 0 0 m s * kern (-1) 0 m s) +
    ePow (R.lnat N) s * (-(kern 0 0 m s * kern 0 0 m s) * kern (-1) 0 m s +
      kern 0 0 m s * -(kern (-1) 0 m s * kern (-1) 0 m s)))

theorem gm_respects (N m : Nat) {a b : Cx} (h : Eqv a b) : Eqv (gm N m a) (gm N m b) :=
  mul_respects (mul_respects (eqv_refl _) (ePow_respects _ h)) (mul_respects (kern_respects _ _ _ h) (kern_respects _ _ _ h))

theorem gmD_respects (N m : Nat) {a b : Cx} (h : Eqv a b) : Eqv (gmD N m a) (gmD N m b) := by
  have e0 := kern_respects 0 0 m h
  have e1 := kern_respects (-1) 0 m h
  have eE := ePow_respects (R.lnat N) h
  exact mul_respects (eqv_refl _) (add_respects (mul_respects (mul_respects eE (eqv_refl _)) (mul_respects e0 e1))
    (mul_respects eE (add_respects (mul_respects (neg_respects (mul_respects e0 e0)) e1)
      (mul_respects e0 (neg_respects (mul_respects e1 e1))))))

section
variable {X M : Nat} {r : Rct} (hx : Q.Le (invSucc X) r.x1) (hM : r.Bd M)
include hx

theorem far0X {z : Cx} (hz : r.In z) : R.Le (R.ofQ (invSucc X)) (norm z) :=
  R.le_trans (R.ofQ_le hx) (R.le_trans hz.1.1 (R.le_trans (R.le_abs_self' _) (abs_re_le z)))

theorem farm1X {z : Cx} (hz : r.In z) : R.Le (R.ofQ (invSucc 0)) (norm (z + -ctr (-1) 0)) := by
  have h0 : R.Le (R.ofQ 0) z.re := R.le_trans (R.ofQ_le (Q.le_trans (invSucc_nonneg X) hx)) hz.1.1
  refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (abs_re_le _))
  show R.Le (R.ofQ (invSucc 0)) (z.re + -R.ofQ (-1))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .add (.const 0) (.neg (.const (-1))))
    fun _ => by show Q.Eqv (invSucc 0) (0 + -(-1)); decide)) (R.add_le_add h0 (R.le_refl _))

theorem k0_eq {z : Cx} (hz : r.In z) (a : Apart0 (z + -ctr 0 0)) :
    Eqv (kern 0 0 (2 * X + 2) z) (inv (z + -ctr 0 0) a) :=
  kern_eq_inv (dsq_of_far (invSucc_nonneg X) (far0X hx hz) (hmG_mono (Nat.le_refl _))) a

theorem k1_eq {z : Cx} (hz : r.In z) (a : Apart0 (z + -ctr (-1) 0)) :
    Eqv (kern (-1) 0 (2 * X + 2) z) (inv (z + -ctr (-1) 0) a) := by
  have h := dsq_of_far (u := z + -ctr (-1) 0) (m := 2 * X + 2) (invSucc_nonneg 0) (farm1X hx hz)
    (hmG_mono (kg := 0) (by omega))
  refine kern_eq_inv (R.le_trans h (R.le_of_eqv (R.mul_respects (R.eqv_refl _) ?_))) a
  exact RE.eqv [z.re, z.im] (e1 := .add (.mul (.add (.add (.var 0) (.neg (.const (-1)))) (.neg (.const 0)))
      (.add (.add (.var 0) (.neg (.const (-1)))) (.neg (.const 0))))
      (.mul (.add (.add (.var 1) (.neg (.const 0))) (.neg (.const 0))) (.add (.add (.var 1) (.neg (.const 0))) (.neg (.const 0)))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.const (-1)))) (.add (.var 0) (.neg (.const (-1)))))
      (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0))))) fun v => by qrpr

end


section
variable {X M : Nat} {r : Rct} (hx : Q.Le (invSucc X) r.x1) (hM : r.Bd M) (N : Nat)

/-- **`g_m` with its derivative on the rectangle, as `HoloR` data.** -/
def gm_holoR : HoloR r (gm N (2 * X + 2)) (gmD N (2 * X + 2)) :=
  have hB : ∀ z, r.In z → R.Le (norm z) (R.ofQ (mq (2 * M))) := fun z hz => in_ballR hM hz
  have a0 : ∀ z (hz : r.In z), R.Le (R.ofQ (invSucc X)) (norm (z + -ctr 0 0)) :=
    fun z hz => R.le_trans (far0X hx hz) (R.le_of_eqv (norm_respects (eqv_symm (wsub0 z))))
  have a1 : ∀ z (hz : r.In z), R.Le (R.ofQ (invSucc 0)) (norm (z + -ctr (-1) 0)) := fun z hz => farm1X hx hz
  have l0 := addD (D := r.In) (id_hasDerivOnD r.In) (const_hasDerivOnD r.In (-ctr 0 0))
  have l1 := addD (D := r.In) (id_hasDerivOnD r.In) (const_hasDerivOnD r.In (-ctr (-1) 0))
  have b1 : ∀ z (hz : r.In z), R.Le (norm (ofR (R.ofQ 1) + ofR (R.ofQ 0))) (R.ofQ (mq (1 + 0))) :=
    fun _ _ => bd_add one_le_mq1 zero_le_mq0
  have hk0 := invD l0 b1 a0
  have hk1 := invD l1 b1 a1
  have ib0 : ∀ z (hz : r.In z), R.Le (norm (inv (z + -ctr 0 0) ⟨X, a0 z hz⟩)) (R.ofQ (mq (2 * (X + 1)))) :=
    fun z hz => inv_bdK _ rfl
  have ib1 : ∀ z (hz : r.In z), R.Le (norm (inv (z + -ctr (-1) 0) ⟨0, a1 z hz⟩)) (R.ofQ (mq (2 * (0 + 1)))) :=
    fun z hz => inv_bdK _ rfl
  have hP := mulD hk0 hk1 ib0 (fun z hz => bd_neg (bd_mul (b1 z hz) (bd_mul (ib0 z hz) (ib0 z hz))))
    ib1 (fun z hz => bd_neg (bd_mul (b1 z hz) (bd_mul (ib1 z hz) (ib1 z hz))))
  have hl := mulD (D := r.In) (id_hasDerivOnD r.In) (const_hasDerivOnD r.In (ofR (R.lnat N))) hB
    (fun _ _ => one_le_mq1) (fun _ _ => ofRL_bd _) (fun _ _ => zero_le_mq0)
  have hKE : ∀ z (hz : r.In z), R.Le (norm (z * ofR (R.lnat N))) (R.ofQ (mq (2 * M * R.bound (R.lnat N)))) :=
    fun z hz => bd_mul (hB z hz) (ofRL_bd _)
  have hE := compD (E := fun y => R.Le (norm y) (R.ofQ (mq (2 * M * R.bound (R.lnat N)))))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (exp_hasDerivOnD _) (fun e => exp_respects e) hl hKE
    (B := 2 * eB (2 * M * R.bound (R.lnat N)) + (1 * R.bound (R.lnat N) + 2 * M * 0))
    (fun z hz => R.le_trans (norm_exp_ball (hKE z hz)) (mq_cast_le (Nat.le_add_right _ _)))
    (fun z hz => R.le_trans (bd_add (bd_mul one_le_mq1 (ofRL_bd _)) (bd_mul (hB z hz) zero_le_mq0))
      (mq_cast_le (Nat.le_add_left _ _)))
  have hcE := mulD (const_hasDerivOnD r.In (ofR (R.ofQ (mq (N + 1))))) hE (fun _ _ => norm_le_cxM _) (fun _ _ => zero_le_mq0)
    (fun z hz => norm_exp_ball (hKE z hz))
    (fun z hz => bd_mul (norm_exp_ball (hKE z hz)) (bd_add (bd_mul one_le_mq1 (ofRL_bd _)) (bd_mul (hB z hz) zero_le_mq0)))
  have Eb : ∀ z (hz : r.In z), R.Le (norm (exp (z * ofR (R.lnat N)))) (R.ofQ (mq (2 * eB (2 * M * R.bound (R.lnat N))))) :=
    fun z hz => norm_exp_ball (hKE z hz)
  have lb : ∀ z (hz : r.In z), R.Le (norm (ofR (R.ofQ 1) * ofR (R.lnat N) + z * ofR (R.ofQ 0)))
      (R.ofQ (mq (1 * R.bound (R.lnat N) + 2 * M * 0))) :=
    fun z hz => bd_add (bd_mul one_le_mq1 (ofRL_bd _)) (bd_mul (hB z hz) zero_le_mq0)
  have hG := mulD hcE hP (fun z hz => bd_mul (norm_le_cxM _) (Eb z hz))
    (fun z hz => bd_add (bd_mul zero_le_mq0 (Eb z hz)) (bd_mul (norm_le_cxM _) (bd_mul (Eb z hz) (lb z hz))))
    (fun z hz => bd_mul (ib0 z hz) (ib1 z hz))
    (fun z hz => bd_add (bd_mul (bd_neg (bd_mul (b1 z hz) (bd_mul (ib0 z hz) (ib0 z hz)))) (ib1 z hz))
      (bd_mul (ib0 z hz) (bd_neg (bd_mul (b1 z hz) (bd_mul (ib1 z hz) (ib1 z hz))))))
  have k0e : ∀ z (hz : r.In z), Eqv (kern 0 0 (2 * X + 2) z) (inv (z + -ctr 0 0) ⟨X, a0 z hz⟩) :=
    fun z hz => k0_eq hx hz _
  have k1e : ∀ z (hz : r.In z), Eqv (kern (-1) 0 (2 * X + 2) z) (inv (z + -ctr (-1) 0) ⟨0, a1 z hz⟩) :=
    fun z hz => k1_eq hx hz _
  have der : HasDerivOnD r.In (fun z _ => gm N (2 * X + 2) z) (fun z _ => gmD N (2 * X + 2) z) _ :=
    hasDerivOnD_congrG (hasDerivOnD_congr hG fun z hz =>
      mul_respects (eqv_refl _) (mul_respects (eqv_symm (k0e z hz)) (eqv_symm (k1e z hz))))
      fun z hz => eqv_trans (gmD_alg _ _ _ _ _ _) (mul_respects (eqv_refl _) (add_respects
        (mul_respects (eqv_refl _) (mul_respects (eqv_symm (k0e z hz)) (eqv_symm (k1e z hz))))
        (mul_respects (eqv_refl _) (add_respects (mul_respects (neg_respects (mul_respects (eqv_symm (k0e z hz))
          (eqv_symm (k0e z hz)))) (eqv_symm (k1e z hz))) (mul_respects (eqv_symm (k0e z hz))
            (neg_respects (mul_respects (eqv_symm (k1e z hz)) (eqv_symm (k1e z hz)))))))))
  have kb0 : ∀ z, r.In z → R.Le (norm (kern 0 0 (2 * X + 2) z)) (R.ofQ (mq (2 * (X + 1)))) :=
    fun z hz => R.le_of_eqv_of_le (norm_respects (k0e z hz)) (ib0 z hz)
  have kb1 : ∀ z, r.In z → R.Le (norm (kern (-1) 0 (2 * X + 2) z)) (R.ofQ (mq (2 * (0 + 1)))) :=
    fun z hz => R.le_of_eqv_of_le (norm_respects (k1e z hz)) (ib1 z hz)
  have eP : ∀ z, r.In z → R.Le (norm (ePow (R.lnat N) z)) (R.ofQ (mq (2 * eB (2 * M * R.bound (R.lnat N))))) :=
    fun z hz => Eb z hz
  have cb : ∀ z, r.In z → R.Le (norm (ofR (R.ofQ (mq (N + 1))))) (R.ofQ (mq (cxM (ofR (R.ofQ (mq (N + 1))))))) :=
    fun _ _ => norm_le_cxM _
  have lbl : ∀ z, r.In z → R.Le (norm (ofR (R.lnat N))) (R.ofQ (mq (R.bound (R.lnat N)))) := fun _ _ => ofRL_bd _
  have bF : ∀ z, r.In z → R.Le (norm (gm N (2 * X + 2) z)) _ :=
    fun z hz => bd_mul (bd_mul (cb z hz) (eP z hz)) (bd_mul (kb0 z hz) (kb1 z hz))
  have bF' : ∀ z, r.In z → R.Le (norm (gmD N (2 * X + 2) z)) _ :=
    fun z hz => bd_mul (cb z hz) (bd_add (bd_mul (bd_mul (eP z hz) (lbl z hz)) (bd_mul (kb0 z hz) (kb1 z hz)))
      (bd_mul (eP z hz) (bd_add (bd_mul (bd_neg (bd_mul (kb0 z hz) (kb0 z hz))) (kb1 z hz))
        (bd_mul (kb0 z hz) (bd_neg (bd_mul (kb1 z hz) (kb1 z hz)))))))
  have hDe : ∀ {a b : Cx}, Eqv a b → r.In a → r.In b := fun h ha => Rct.In_respects h ha
  have uF := ucs_of_deriv hDe (fun h => gm_respects N _ h) der bF'
  have uE := ucs_of_deriv hDe (F := ePow (R.lnat N)) (fun h => ePow_respects _ h) hE (fun z hz => bd_mul (Eb z hz) (lb z hz))
  have uk0 := ucs_of_deriv hDe (F := kern 0 0 (2 * X + 2)) (fun h => kern_respects _ _ _ h)
    (hasDerivOnD_congr hk0 fun z hz => eqv_symm (k0e z hz)) (fun z hz => bd_neg (bd_mul (b1 z hz) (bd_mul (ib0 z hz) (ib0 z hz))))
  have uk1 := ucs_of_deriv hDe (F := kern (-1) 0 (2 * X + 2)) (fun h => kern_respects _ _ _ h)
    (hasDerivOnD_congr hk1 fun z hz => eqv_symm (k1e z hz)) (fun z hz => bd_neg (bd_mul (b1 z hz) (bd_mul (ib1 z hz) (ib1 z hz))))
  have t1 := ucs_mul (ucs_mul uE (ucs_const r.In (ofR (R.lnat N))) eP lbl) (ucs_mul uk0 uk1 kb0 kb1)
    (fun z hz => bd_mul (eP z hz) (lbl z hz)) (fun z hz => bd_mul (kb0 z hz) (kb1 z hz))
  have t2a := ucs_mul (ucs_neg (ucs_mul uk0 uk0 kb0 kb0)) uk1 (fun z hz => bd_neg (bd_mul (kb0 z hz) (kb0 z hz))) kb1
  have t2b := ucs_mul uk0 (ucs_neg (ucs_mul uk1 uk1 kb1 kb1)) kb0 (fun z hz => bd_neg (bd_mul (kb1 z hz) (kb1 z hz)))
  have t2 := ucs_mul uE (ucs_add t2a t2b) eP (fun z hz => bd_add (bd_mul (bd_neg (bd_mul (kb0 z hz) (kb0 z hz))) (kb1 z hz))
    (bd_mul (kb0 z hz) (bd_neg (bd_mul (kb1 z hz) (kb1 z hz)))))
  have uF' := ucs_mul (ucs_const r.In (ofR (R.ofQ (mq (N + 1))))) (ucs_add t1 t2) cb
    (fun z hz => bd_add (bd_mul (bd_mul (eP z hz) (lbl z hz)) (bd_mul (kb0 z hz) (kb1 z hz)))
      (bd_mul (eP z hz) (bd_add (bd_mul (bd_neg (bd_mul (kb0 z hz) (kb0 z hz))) (kb1 z hz))
        (bd_mul (kb0 z hz) (bd_neg (bd_mul (kb1 z hz) (kb1 z hz)))))))
  ⟨_, _, _, _, _, der, uF, uF', bF, bF', fun h => gm_respects N _ h, fun h => gmD_respects N _ h⟩

end


/-- `g_m = g_z` where both kernels are exact (`|s|, |s+1| ≥ 1/2`). -/
theorem gm_gz {N E' : Nat} (hE : 1 ≤ E') {s : Cx} (h0 : Far 0 0 1 s) (h1 : Far (-1) 0 1 s) :
    Eqv (gm N (E' + 1) s) (gz N s) := by
  have k0 := kern_eq_inv (far_dsq hE h0) ⟨1, far_norm h0⟩
  have k0' := kern_eq_inv (far_dsq (Nat.le_refl 1) h0) ⟨1, far_norm h0⟩
  have k1 := kern_eq_inv (far_dsq hE h1) ⟨1, far_norm h1⟩
  have k1' := kern_eq_inv (far_dsq (Nat.le_refl 1) h1) ⟨1, far_norm h1⟩
  exact mul_respects (eqv_refl _) (mul_respects (eqv_trans k0 (eqv_symm k0')) (eqv_trans k1 (eqv_symm k1')))

/-- **`g_m(1) = X²/2`.** -/
theorem gm_one (N : Nat) {E' : Nat} (hE : 1 ≤ E') :
    Eqv (gm N (E' + 1) (ctr 1 0)) (ofR (R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1))) :=
  eqv_trans (gm_gz hE (Or.inl (farLo (q := 0) (a := 1) (show Q.Le (0 + invSucc 1) 1 by decide) (R.le_refl _)))
    (Or.inl (farLo (q := -1) (a := 1) (show Q.Le (-1 + invSucc 1) 1 by decide) (R.le_refl _)))) (gz_one N)

/-- **`g_m(s̄) = conj g_m(s)`.** -/
theorem gm_conj (N m : Nat) (s : Cx) : Eqv (gm N m (conj s)) (conj (gm N m s)) :=
  eqv_symm (eqv_trans (cj_mul _ _) (mul_respects (eqv_trans (cj_mul _ _) (mul_respects (cj_ofR _)
    (eqv_symm (ePow_conj _ s)))) (eqv_trans (cj_mul _ _) (mul_respects (eqv_symm (kern_conj 0 m s))
      (eqv_symm (kern_conj (-1) m s))))))

end Cx

end TDLean.Constructive
