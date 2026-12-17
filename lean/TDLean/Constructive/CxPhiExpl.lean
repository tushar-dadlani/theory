/-
  TDLean.Constructive.CxPhiExpl -- **W939: the weight of the dual certificate in explicit real form** (move 11).

  With `θ = 2au`, `C = cos θ`, `S = sin θ` and `w_p(u) = 1/(u² + p²)` (the factor `wK` of `Cx.kern`):
  **`Cx.px_expl`**: `Re W(u) = e^{a} w_{1/2}(C + 2uS) + c₀ + Σ_{k ≤ K} (1/(k+1) − (4k+1) w_{2k+½})
    + Σ_j c_j w_{β_j}(β_j C − uS)` for every real `u` (`W = Cx.wbWt`);
  **`Cx.px_even`**: the right side is even in `u`; `Cx.pxw_dsq`: `w_p(u)·(u² + p²) = 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilFourierB
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `w_p(u)`, the factor `wK` of the kernel at `p = (0, py)` on the real line. -/
abbrev pxw (py : Q) (m : Nat) (u : R) : R := wK 0 py m ⟨u, R.ofQ 0⟩

abbrev pxc (a : Q) (u : R) : R := R.cos (R.ofQ (a + a) * u)
abbrev pxs (a : Q) (u : R) : R := R.sin (R.ofQ (a + a) * u)

/-- The pole part. -/
abbrev pxP (a : Q) (u : R) : R := R.exp (R.ofQ a) * (pxw (invSucc 1) (3 + 1) u * (pxc a u + R.ofQ (mq 2) * (u * pxs a u)))

/-- The Weierstrass part. -/
def pxWs : Nat → R → R
  | 0 => fun u => R.ofQ (invSucc 0) + R.ofQ (-(mq (4 * 0) + 1)) * pxw (psy 0) (1 + 1) u
  | K + 1 => fun u => pxWs K u + (R.ofQ (invSucc (K + 1)) + R.ofQ (-(mq (4 * (K + 1)) + 1)) * pxw (psy (K + 1)) (1 + 1) u)

/-- The extension part. -/
def pxXs (a : Q) : List WbX → R → R
  | [] => fun _ => R.ofQ 0
  | e :: L => fun u => R.ofQ e.c * (pxw e.py (e.E + 1) u * (R.ofQ (-e.py) * pxc a u + -(u * pxs a u))) + pxXs a L u

/-- **The explicit weight.** -/
abbrev pxR (a : Q) (K : Nat) (L : List WbX) (u : R) : R := pxP a u + (wbc0 K + (pxWs K u + pxXs a L u))

/-! ## The pieces -/

theorem px_paE (a : Q) (u : R) : R.Eqv (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩).re (pxc a u) ∧
    R.Eqv (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩).im (pxs a u) := by
  have e := eqv_symm (paE_eqv (spFr (a + a)) ⟨u, R.ofQ 0⟩)
  have hre : R.Eqv (spFr (a + a) * ⟨u, R.ofQ 0⟩).re (R.ofQ 0) :=
    RE.eqv [u] (e1 := (.add (.mul (.add (.mul (.const (0)) (.const (a + a))) (.neg (.mul (.const (1)) (.const (0))))) (.var 0)) (.neg (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.const (a + a)))) (.const (0))))))
      (e2 := .const 0) fun v => by qrc
  have him : R.Eqv (spFr (a + a) * ⟨u, R.ofQ 0⟩).im (R.ofQ (a + a) * u) :=
    RE.eqv [u] (e1 := (.add (.mul (.add (.mul (.const (0)) (.const (a + a))) (.neg (.mul (.const (1)) (.const (0))))) (.const (0))) (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.const (a + a)))) (.var 0))))
      (e2 := .mul (.const (a + a)) (.var 0)) fun v => by qrc
  have ex1 : R.Eqv (R.exp (spFr (a + a) * ⟨u, R.ofQ 0⟩).re) (R.ofQ 1) := R.eqv_trans (R.exp_respects hre) R.exp_zero
  refine ⟨R.eqv_trans e.1 ?_, R.eqv_trans e.2 ?_⟩
  · show R.Eqv (R.exp (spFr (a + a) * ⟨u, R.ofQ 0⟩).re * R.cos (spFr (a + a) * ⟨u, R.ofQ 0⟩).im) _
    refine R.eqv_trans (R.mul_respects ex1 (R.cos_respects him)) ?_
    exact RE.eqv [pxc a u] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc
  · show R.Eqv (R.exp (spFr (a + a) * ⟨u, R.ofQ 0⟩).re * R.sin (spFr (a + a) * ⟨u, R.ofQ 0⟩).im) _
    refine R.eqv_trans (R.mul_respects ex1 (R.sin_respects him)) ?_
    exact RE.eqv [pxs a u] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc

theorem px_pole_re (P Kc : Cx) (E : R) : R.Eqv ((-(ofR (R.ofQ (mq 2)) * cI) * ofR E) * (P * Kc)).re
    (R.ofQ (mq 2) * E * (P.re * Kc.im + P.im * Kc.re)) :=
  RE.eqv [P.re, P.im, Kc.re, Kc.im, E]
    (e1 := (.add (.mul (.add (.mul (.neg (.add (.mul (.const (mq 2)) (.const (0))) (.neg (.mul (.const (0)) (.const (1)))))) (.var 4)) (.neg (.mul (.neg (.add (.mul (.const (mq 2)) (.const (1))) (.mul (.const (0)) (.const (0))))) (.const (0))))) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.neg (.mul (.add (.mul (.neg (.add (.mul (.const (mq 2)) (.const (0))) (.neg (.mul (.const (0)) (.const (1)))))) (.const (0))) (.mul (.neg (.add (.mul (.const (mq 2)) (.const (1))) (.mul (.const (0)) (.const (0))))) (.var 4))) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))))
    (e2 := .mul (.mul (.const (mq 2)) (.var 4)) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) fun v => by qrc

theorem px_ext_re (P Kc : Cx) (c : Q) : R.Eqv ((ofR (R.ofQ c) * cI) * (P * Kc)).re
    (-(R.ofQ c * (P.re * Kc.im + P.im * Kc.re))) :=
  RE.eqv [P.re, P.im, Kc.re, Kc.im]
    (e1 := (.add (.mul (.add (.mul (.const (c)) (.const (0))) (.neg (.mul (.const (0)) (.const (1))))) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.neg (.mul (.add (.mul (.const (c)) (.const (1))) (.mul (.const (0)) (.const (0)))) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))))
    (e2 := .neg (.mul (.const c) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))) fun v => by qrc

theorem px_ws_re (Kc : Cx) (k : Nat) : R.Eqv (ofR (R.ofQ (invSucc k)) + -(ofR (R.ofQ (mq 2)) * cI) * Kc).re
    (R.ofQ (invSucc k) + R.ofQ (mq 2) * Kc.im) :=
  RE.eqv [Kc.re, Kc.im]
    (e1 := (.add (.const (invSucc k)) (.add (.mul (.neg (.add (.mul (.const (mq 2)) (.const (0))) (.neg (.mul (.const (0)) (.const (1)))))) (.var 0)) (.neg (.mul (.neg (.add (.mul (.const (mq 2)) (.const (1))) (.mul (.const (0)) (.const (0))))) (.var 1))))))
    (e2 := .add (.const (invSucc k)) (.mul (.const (mq 2)) (.var 1))) fun v => by qrc

theorem px_kre (py : Q) (m : Nat) (u : R) : R.Eqv (kern 0 py m ⟨u, R.ofQ 0⟩).re (u * pxw py m u) :=
  RE.eqv [u, pxw py m u] (e1 := .mul (.add (.var 0) (.neg (.const 0))) (.var 1)) (e2 := .mul (.var 0) (.var 1)) fun v => by qrc

theorem px_kim (py : Q) (m : Nat) (u : R) : R.Eqv (kern 0 py m ⟨u, R.ofQ 0⟩).im (R.ofQ py * pxw py m u) :=
  RE.eqv [pxw py m u] (e1 := .neg (.mul (.add (.const 0) (.neg (.const py))) (.var 0))) (e2 := .mul (.const py) (.var 0))
    fun v => by qrc

/-! ## The explicit form -/

theorem px_W (a : Q) (u : R) : ∀ K, R.Eqv (wtW K u).re (pxWs K u)
  | 0 => by
    refine R.eqv_trans (px_ws_re _ 0) (R.add_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (px_kim _ _ u)) ?_))
    exact RE.eqv [pxw (psy 0) (1 + 1) u] (e1 := .mul (.const (mq 2)) (.mul (.const (psy 0)) (.var 0)))
      (e2 := .mul (.const (-(mq (4 * 0) + 1))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold psy; unfold Q.Eqv mq ofInt invSucc
        simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; iring
  | K + 1 => by
    show R.Eqv ((wtW K u).re + (ofR (R.ofQ (invSucc (K + 1))) + -(ofR (R.ofQ (mq 2)) * cI) * kern 0 (psy (K + 1)) (1 + 1) ⟨u, R.ofQ 0⟩).re) _
    refine R.add_respects (px_W a u K) (R.eqv_trans (px_ws_re _ (K + 1)) (R.add_respects (R.eqv_refl _)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (px_kim _ _ u)) ?_)))
    exact RE.eqv [pxw (psy (K + 1)) (1 + 1) u] (e1 := .mul (.const (mq 2)) (.mul (.const (psy (K + 1))) (.var 0)))
      (e2 := .mul (.const (-(mq (4 * (K + 1)) + 1))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold psy; unfold Q.Eqv mq ofInt invSucc
        simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem px_X (a : Q) (u : R) : ∀ L : List WbX, R.Eqv (wtX a L u).re (pxXs a L u)
  | [] => R.eqv_refl _
  | e :: L => by
    show R.Eqv (((ofR (R.ofQ e.c) * cI) * (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩ * kern 0 e.py (e.E + 1) ⟨u, R.ofQ 0⟩)).re +
      (wtX a L u).re) _
    refine R.add_respects (R.eqv_trans (px_ext_re _ _ e.c) ?_) (px_X a u L)
    have h1 := (px_paE a u).1
    have h2 := (px_paE a u).2
    have k1 := px_kre e.py (e.E + 1) u
    have k2 := px_kim e.py (e.E + 1) u
    generalize (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩).re = pr at h1 ⊢
    generalize (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩).im = pi at h2 ⊢
    generalize (kern 0 e.py (e.E + 1) ⟨u, R.ofQ 0⟩).re = kr at k1 ⊢
    generalize (kern 0 e.py (e.E + 1) ⟨u, R.ofQ 0⟩).im = ki at k2 ⊢
    refine R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects h1 k2)
      (R.mul_respects h2 k1)))) ?_
    exact RE.eqv [pxc a u, pxs a u, u, pxw e.py (e.E + 1) u]
      (e1 := .neg (.mul (.const e.c) (.add (.mul (.var 0) (.mul (.const e.py) (.var 3))) (.mul (.var 1) (.mul (.var 2) (.var 3))))))
      (e2 := .mul (.const e.c) (.mul (.var 3) (.add (.mul (.const (-e.py)) (.var 0)) (.neg (.mul (.var 2) (.var 1)))))) fun v => by qrc

/-- **`Re W(u)` in explicit form.** -/
theorem px_expl (a : Q) (K : Nat) (L : List WbX) (u : R) : R.Eqv (wbWt a K L u).re (pxR a K L u) := by
  show R.Eqv (((-(ofR (R.ofQ (mq 2)) * cI) * ofR (R.exp (R.ofQ a))) *
      (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩ * kern 0 (invSucc 1) (3 + 1) ⟨u, R.ofQ 0⟩)).re + (wbc0 K + ((wtW K u).re + (wtX a L u).re))) _
  refine R.add_respects (R.eqv_trans (px_pole_re _ _ _) ?_) (R.add_respects (R.eqv_refl _) (R.add_respects (px_W a u K) (px_X a u L)))
  have h1 := (px_paE a u).1
  have h2 := (px_paE a u).2
  have k1 := px_kre (invSucc 1) (3 + 1) u
  have k2 := px_kim (invSucc 1) (3 + 1) u
  generalize (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩).re = pr at h1 ⊢
  generalize (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩).im = pi at h2 ⊢
  generalize (kern 0 (invSucc 1) (3 + 1) ⟨u, R.ofQ 0⟩).re = kr at k1 ⊢
  generalize (kern 0 (invSucc 1) (3 + 1) ⟨u, R.ofQ 0⟩).im = ki at k2 ⊢
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects h1 k2) (R.mul_respects h2 k1))) ?_
  exact RE.eqv [pxc a u, pxs a u, u, pxw (invSucc 1) (3 + 1) u, R.exp (R.ofQ a)]
    (e1 := .mul (.mul (.const (mq 2)) (.var 4)) (.add (.mul (.var 0) (.mul (.const (invSucc 1)) (.var 3))) (.mul (.var 1) (.mul (.var 2) (.var 3)))))
    (e2 := .mul (.var 4) (.mul (.var 3) (.add (.var 0) (.mul (.const (mq 2)) (.mul (.var 2) (.var 1)))))) fun v => by qrc


/-! ## Evenness and the factor identity -/

theorem pxw_even (py : Q) (m : Nat) (u : R) : R.Eqv (pxw py m (-u)) (pxw py m u) :=
  R.mul_respects (R.eqv_refl _) (R.invC0_respects (R.mul_respects (R.eqv_refl _) (R.add_respects
    (RE.eqv [u] (e1 := .mul (.add (.neg (.var 0)) (.neg (.const 0))) (.add (.neg (.var 0)) (.neg (.const 0))))
      (e2 := .mul (.add (.var 0) (.neg (.const 0))) (.add (.var 0) (.neg (.const 0)))) fun v => by qrc) (R.eqv_refl _))))

theorem pxc_even (a : Q) (u : R) : R.Eqv (pxc a (-u)) (pxc a u) :=
  R.eqv_trans (R.cos_respects (RE.eqv [u] (e1 := .mul (.const (a + a)) (.neg (.var 0))) (e2 := .neg (.mul (.const (a + a)) (.var 0)))
    fun v => by qrc)) (R.cos_neg _)

theorem pxs_odd (a : Q) (u : R) : R.Eqv (pxs a (-u)) (-pxs a u) :=
  R.eqv_trans (R.sin_respects (RE.eqv [u] (e1 := .mul (.const (a + a)) (.neg (.var 0))) (e2 := .neg (.mul (.const (a + a)) (.var 0)))
    fun v => by qrc)) (R.sin_neg _)

theorem px_us (a : Q) (u : R) : R.Eqv (-u * pxs a (-u)) (u * pxs a u) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (pxs_odd a u)) (RE.eqv [u, pxs a u] (e1 := .mul (.neg (.var 0)) (.neg (.var 1)))
    (e2 := .mul (.var 0) (.var 1)) fun v => by qrc)

theorem pxWs_even (u : R) : ∀ K, R.Eqv (pxWs K (-u)) (pxWs K u)
  | 0 => R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (pxw_even _ _ u))
  | K + 1 => R.add_respects (pxWs_even u K) (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (pxw_even _ _ u)))

theorem pxXs_even (a : Q) (u : R) : ∀ L : List WbX, R.Eqv (pxXs a L (-u)) (pxXs a L u)
  | [] => R.eqv_refl _
  | e :: L => R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (pxw_even _ _ u)
      (R.add_respects (R.mul_respects (R.eqv_refl _) (pxc_even a u)) (R.neg_respects (px_us a u))))) (pxXs_even a u L)

/-- **The explicit weight is even.** -/
theorem px_even (a : Q) (K : Nat) (L : List WbX) (u : R) : R.Eqv (pxR a K L (-u)) (pxR a K L u) :=
  R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (pxw_even _ _ u) (R.add_respects (pxc_even a u)
    (R.mul_respects (R.eqv_refl _) (px_us a u))))) (R.add_respects (R.eqv_refl _) (R.add_respects (pxWs_even u K) (pxXs_even a u L)))

/-- **`w_p(u)·(u² + p²) = 1`** where `m²(u² + p²) ≥ 1`. -/
theorem pxw_dsq {py : Q} {m : Nat} {u : R} (h : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * dsq 0 py ⟨u, R.ofQ 0⟩)) :
    R.Eqv (pxw py m u * (u * u + R.ofQ py * R.ofQ py)) (R.ofQ 1) := by
  refine R.eqv_trans ?_ (R.mul_invC0 h)
  exact RE.eqv [R.invC 0 (R.ofQ (mq (m * m)) * dsq 0 py ⟨u, R.ofQ 0⟩), u]
    (e1 := .mul (.mul (.const (mq (m * m))) (.var 0)) (.add (.mul (.var 1) (.var 1)) (.mul (.const py) (.const py))))
    (e2 := .mul (.mul (.const (mq (m * m))) (.add (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0))))
      (.mul (.add (.const 0) (.neg (.const py))) (.add (.const 0) (.neg (.const py)))))) (.var 0)) fun v => by qrc

theorem pxw_nn (py : Q) (m : Nat) (u : R) : R.Le (R.ofQ 0) (pxw py m u) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (wf_invC_nn _)

/-- The hypothesis of `pxw_dsq` from a rational bound `m²p² ≥ 1`. -/
theorem pxw_hyp {py : Q} {m : Nat} (h : Q.Le (invSucc 0) (mq (m * m) * (py * py))) (u : R) :
    R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * dsq 0 py ⟨u, R.ofQ 0⟩) := by
  refine R.le_trans (R.ofQ_le h) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m * m) * (py * py)))
    (e2 := .mul (.const (mq (m * m))) (.add (.const 0) (.mul (.add (.const 0) (.neg (.const py))) (.add (.const 0) (.neg (.const py))))))
    fun v => by qrc)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.add_le_add (R.mul_self_nonneg _) (R.le_refl _))))


end Cx

end TDLean.Constructive
