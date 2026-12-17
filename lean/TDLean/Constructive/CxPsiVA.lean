/-
  TDLean.Constructive.CxPsiVA -- **W898: the residue values `V_{m,k}` in closed form** (Move 10, digamma identity,
  stage C, part 4).

  The values of W897 are `V_{m,k} = b⁴·2πi(e^{ca} − 1 − ac − a²c²/2 − a³c³/6)` with `a = ip`, `b = iq`, `c = im`,
  all on the imaginary axis. Evaluating the expression tree with the rules `i·i = −1` on pairs `⟨0, x⟩`, `⟨x, 0⟩`
  (`Cx.iq_ii`, `iq_ir`, `iq_ri`, `iq_rr`, `iq_add`, `iq_ineg`, `iq_rneg`):
  * **`Cx.VA_eval`**: `paVA (im) (ip) (iq) = i·Vr(m, p, q)`, `Vr = q⁴·2π(e^{−mp} − 1 + pm − p²m²/2 + p³m³/6)` (as the
    tree `Cx.VAr`);
  * **`Cx.JA_val`**: `i·(4V_{−1,k} − V_{−2,k}) = Jr k = −2π q⁴(4e^{p} − e^{2p} − 3 − 2p + (2/3)p³)`, with `p = p_k`,
    `q = 2/(4k+1)` (`Cx.Jr`; numerically `J₀ ≈ 2.5223`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiShiftA
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "qk" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-! ## Arithmetic on the two axes -/

section Ax
variable {u v : Cx} {x y : R}

theorem iq_ii (h1 : Eqv u ⟨R.ofQ 0, x⟩) (h2 : Eqv v ⟨R.ofQ 0, y⟩) : Eqv (u * v) (ofR (-(x * y))) :=
  eqv_trans (mul_respects h1 h2)
    ⟨RE.eqv [x, y] (e1 := .add (.mul (.const 0) (.const 0)) (.neg (.mul (.var 0) (.var 1))))
        (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qk,
     RE.eqv [x, y] (e1 := .add (.mul (.const 0) (.var 1)) (.mul (.var 0) (.const 0))) (e2 := .const 0) fun v => by qk⟩

theorem iq_ir (h1 : Eqv u ⟨R.ofQ 0, x⟩) (h2 : Eqv v (ofR y)) : Eqv (u * v) ⟨R.ofQ 0, x * y⟩ :=
  eqv_trans (mul_respects h1 h2)
    ⟨RE.eqv [x, y] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.var 0) (.const 0)))) (e2 := .const 0)
        fun v => by qk,
     RE.eqv [x, y] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.var 1))
        fun v => by qk⟩

theorem iq_ri (h1 : Eqv u (ofR x)) (h2 : Eqv v ⟨R.ofQ 0, y⟩) : Eqv (u * v) ⟨R.ofQ 0, x * y⟩ :=
  eqv_trans (mul_respects h1 h2)
    ⟨RE.eqv [x, y] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.const 0) (.var 1)))) (e2 := .const 0)
        fun v => by qk,
     RE.eqv [x, y] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.const 0) (.const 0))) (e2 := .mul (.var 0) (.var 1))
        fun v => by qk⟩

theorem iq_rr (h1 : Eqv u (ofR x)) (h2 : Eqv v (ofR y)) : Eqv (u * v) (ofR (x * y)) :=
  eqv_trans (mul_respects h1 h2)
    ⟨RE.eqv [x, y] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
        (e2 := .mul (.var 0) (.var 1)) fun v => by qk,
     RE.eqv [x, y] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (e2 := .const 0) fun v => by qk⟩

theorem iq_add (h1 : Eqv u ⟨R.ofQ 0, x⟩) (h2 : Eqv v ⟨R.ofQ 0, y⟩) : Eqv (u + v) ⟨R.ofQ 0, x + y⟩ :=
  eqv_trans (add_respects h1 h2)
    ⟨RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by qk, R.eqv_refl _⟩

theorem iq_ineg (h1 : Eqv u ⟨R.ofQ 0, x⟩) : Eqv (-u) ⟨R.ofQ 0, -x⟩ :=
  eqv_trans (neg_respects h1) ⟨RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qk, R.eqv_refl _⟩

theorem iq_rneg (h1 : Eqv u (ofR x)) : Eqv (-u) (ofR (-x)) :=
  eqv_trans (neg_respects h1) ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qk⟩

end Ax

theorem cIm_i (m : R) : Eqv (cIm m) ⟨R.ofQ 0, m⟩ :=
  ⟨RE.eqv [m] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (e2 := .const 0) fun v => by qk,
   RE.eqv [m] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (e2 := .var 0) fun v => by qk⟩

theorem iq_refl (x : R) : Eqv (⟨R.ofQ 0, x⟩ : Cx) ⟨R.ofQ 0, x⟩ := eqv_refl _

theorem rq_refl (x : R) : Eqv (ofR x) (ofR x) := eqv_refl _

theorem pS1_r : Eqv (paS1c 0) (ofR (R.ofQ 1)) := ⟨R.ofQ_eqv (by unfold Q.Eqv; decide), R.eqv_refl _⟩

theorem pS2_r : Eqv (paS2c 0) (ofR (R.ofQ (invSucc 1))) := ⟨R.ofQ_eqv (by unfold Q.Eqv; decide), R.eqv_refl _⟩

theorem pS3_r : Eqv (rsS3c 0) (ofR (R.ofQ (invSucc 5))) := ⟨R.ofQ_eqv (by unfold Q.Eqv; decide), R.eqv_refl _⟩

theorem pX_r (m p : R) : Eqv (exp (cIm m * ⟨R.ofQ 0, p⟩)) (ofR (R.exp (-(m * p)))) :=
  eqv_trans (exp_respects (iq_ii (cIm_i m) (iq_refl p))) (exp_ofR _)

/-! ## The value of `paVA` on the imaginary axis -/

/-- The real tree of `paVA (im) (ip) (iq) / i` (`E = e^{−mp}`). -/
abbrev VAr (m p q E : R) : R :=
  -((-(q * q) * q) * q) *
    ((((R.ofQ 2 * R.pi * E + R.ofQ (-mq 1) * (R.ofQ 2 * R.pi)) +
      -p * -(R.ofQ 2 * R.pi * (m * R.ofQ 1))) +
      -(-(p * p)) * (R.ofQ 2 * R.pi * (-(m * m) * R.ofQ (invSucc 1)))) +
      -(-(p * p) * p) * -(R.ofQ 2 * R.pi * (-(m * m) * m * R.ofQ (invSucc 5))))

/-- **`paVA (im) (ip) (iq) = i·Vr`.** -/
theorem VA_eval (m p q : R) :
    Eqv (paVA (cIm m) ⟨R.ofQ 0, p⟩ ⟨R.ofQ 0, q⟩) ⟨R.ofQ 0, VAr m p q (R.exp (-(m * p)))⟩ := by
  have hb := iq_refl q
  have ha := iq_refl p
  have hT := iq_refl (R.ofQ 2 * R.pi)
  have hc := cIm_i m
  have b2 := iq_ii hb hb
  have b3 := iq_ri b2 hb
  have b4 := iq_ii b3 hb
  have t1 := iq_ir hT (pX_r m p)
  have t2 := iq_ri (rq_refl (R.ofQ (-mq 1))) hT
  have a12 := iq_add t1 t2
  have p1 := iq_ii hT (iq_ir hc pS1_r)
  have q1 := iq_ir (iq_ineg ha) p1
  have a3 := iq_add a12 q1
  have aa := iq_ii ha ha
  have cc := iq_ii hc hc
  have p2 := iq_ir hT (iq_rr cc pS2_r)
  have q2 := iq_ri (iq_rneg aa) p2
  have a4 := iq_add a3 q2
  have aaa := iq_ri aa ha
  have ccc := iq_ri cc hc
  have p3 := iq_ii hT (iq_ir ccc pS3_r)
  have q3 := iq_ir (iq_ineg aaa) p3
  have a5 := iq_add a4 q3
  exact iq_ri b4 a5

theorem paVA_resp {c c' : Cx} (a b : Cx) (h : Eqv c c') : Eqv (paVA c a b) (paVA c' a b) :=
  mul_respects (eqv_refl _) (add_respects (add_respects (add_respects (add_respects
    (mul_respects (eqv_refl _) (exp_respects (mul_respects h (eqv_refl _)))) (eqv_refl _))
    (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects h (eqv_refl _)))))
    (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (mul_respects h h) (eqv_refl _)))))
    (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (mul_respects (mul_respects h h) h) (eqv_refl _)))))

theorem ofR_respR {x y : R} (h : R.Eqv x y) : Eqv (ofR x) (ofR y) := ⟨h, R.eqv_refl _⟩

/-! ## The combination `i(4V_{−1} − V_{−2})` -/

/-- `p_k` as a real. -/
abbrev pR (k : Nat) : R := R.ofQ (pyk k)

/-- `q_k = 2/(4k+1) = −1/p_k` as a real. -/
abbrev qR (k : Nat) : R := R.ofQ (mq 2 * invSucc (4 * k))

/-- `−2π Q⁴(4E₁ − E₂ − 3 − 2P + (2/3)P³)`. -/
abbrev JrF (P Qv E1 E2 : R) : R :=
  -(R.ofQ (mq 2) * R.pi * (Qv * Qv * Qv * Qv) *
    (R.ofQ (mq 4) * E1 + -E2 + R.ofQ (-mq 3) + R.ofQ (-mq 2) * P + R.ofQ (mq 2 * invSucc 2) * (P * P * P)))

/-- **`J_k = −2π q⁴(4e^{p} − e^{2p} − 3 − 2p + (2/3)p³)`** (the exponentials as `e^{−m p}`, `m = −1, −2`). -/
abbrev Jr (k : Nat) : R := JrF (pR k) (qR k) (R.exp (-(R.ofQ (-1) * pR k))) (R.exp (-(R.ofQ (-mq 2) * pR k)))

theorem J_real (P Qv E1 E2 : R) :
    R.Eqv (-(R.ofQ 1 * (R.ofQ (mq 4) * VAr (R.ofQ (-1)) P Qv E1 + -VAr (R.ofQ (-mq 2)) P Qv E2))) (JrF P Qv E1 E2) :=
  RE.eqv [P, Qv, R.pi, E1, E2] (e1 := (.neg (.mul (.const (1)) (.add (.mul (.const (mq 4)) (.mul (.neg (.mul (.mul (.neg (.mul (.var 1) (.var 1))) (.var 1)) (.var 1))) (.add (.add (.add (.add (.mul (.mul (.const (2)) (.var 2)) (.var 3)) (.mul (.const (-mq 1)) (.mul (.const (2)) (.var 2)))) (.mul (.neg (.var 0)) (.neg (.mul (.mul (.const (2)) (.var 2)) (.mul (.const (-1)) (.const (1))))))) (.mul (.neg (.neg (.mul (.var 0) (.var 0)))) (.mul (.mul (.const (2)) (.var 2)) (.mul (.neg (.mul (.const (-1)) (.const (-1)))) (.const (invSucc 1)))))) (.mul (.neg (.mul (.neg (.mul (.var 0) (.var 0))) (.var 0))) (.neg (.mul (.mul (.const (2)) (.var 2)) (.mul (.mul (.neg (.mul (.const (-1)) (.const (-1)))) (.const (-1))) (.const (invSucc 5))))))))) (.neg (.mul (.neg (.mul (.mul (.neg (.mul (.var 1) (.var 1))) (.var 1)) (.var 1))) (.add (.add (.add (.add (.mul (.mul (.const (2)) (.var 2)) (.var 4)) (.mul (.const (-mq 1)) (.mul (.const (2)) (.var 2)))) (.mul (.neg (.var 0)) (.neg (.mul (.mul (.const (2)) (.var 2)) (.mul (.const (-mq 2)) (.const (1))))))) (.mul (.neg (.neg (.mul (.var 0) (.var 0)))) (.mul (.mul (.const (2)) (.var 2)) (.mul (.neg (.mul (.const (-mq 2)) (.const (-mq 2)))) (.const (invSucc 1)))))) (.mul (.neg (.mul (.neg (.mul (.var 0) (.var 0))) (.var 0))) (.neg (.mul (.mul (.const (2)) (.var 2)) (.mul (.mul (.neg (.mul (.const (-mq 2)) (.const (-mq 2)))) (.const (-mq 2))) (.const (invSucc 5))))))))))))) (e2 := (.neg (.mul (.mul (.mul (.const (mq 2)) (.var 2)) (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1))) (.add (.add (.add (.add (.mul (.const (mq 4)) (.var 3)) (.neg (.var 4))) (.const (-mq 3))) (.mul (.const (-mq 2)) (.var 0))) (.mul (.const (mq 2 * invSucc 2)) (.mul (.mul (.var 0) (.var 0)) (.var 0))))))) fun v => by qk

theorem JA_v (k : Nat) (m : R) :
    Eqv (VAk k m) ⟨R.ofQ 0, VAr m (pR k) (qR k) (R.exp (-(m * pR k)))⟩ := VA_eval m (pR k) (qR k)

theorem JA_s (k : Nat) :
    Eqv (ofR (R.ofQ (mq 4)) * VAk k (R.ofQ (-1)) + -VAk k (R.ofQ (-mq 2)))
      ⟨R.ofQ 0, R.ofQ (mq 4) * VAr (R.ofQ (-1)) (pR k) (qR k) (R.exp (-(R.ofQ (-1) * pR k))) +
        -VAr (R.ofQ (-mq 2)) (pR k) (qR k) (R.exp (-(R.ofQ (-mq 2) * pR k)))⟩ :=
  iq_add (iq_ri (rq_refl (R.ofQ (mq 4))) (JA_v k _)) (iq_ineg (JA_v k _))

/-- **`i(4V_{−1,k} − V_{−2,k}) = J_k`.** -/
theorem JA_val (k : Nat) :
    Eqv (cI * (ofR (R.ofQ (mq 4)) * VAk k (R.ofQ (-1)) + -VAk k (R.ofQ (-mq 2)))) (ofR (Jr k)) :=
  eqv_trans (iq_ii (iq_refl (R.ofQ 1)) (JA_s k)) (ofR_respR (J_real _ _ _ _))

end Cx

end TDLean.Constructive
