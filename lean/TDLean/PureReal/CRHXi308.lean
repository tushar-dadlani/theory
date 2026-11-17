/-
  TDLean.PureReal.CRHXi308 -- **H348: the Riemann hypothesis (literal transcription of `Cx.RiemannHypothesis`) puts
  every zero of `ξ` on the critical line, so `Θ ≤ ½`, with no axioms at all** (from `TDLean.Constructive.CxRH`,
  `CxRHGood` and `CxXiA1`; one direction of W808/W809, RH stays open).

  * **`C.zeta1`** `= 1 + (s − 1)η(s)` (`= (s − 1)ζ(s)` away from `s = 1`, `C.zeta1_eq`) and
    **`C.RiemannHypothesis`**: on `Re s > 0`, if `Re s` is apart from `½` then `(s − 1)ζ(s)` is apart from `0` (the
    constructive form of the Constructive tower, word for word).
  * Near `w = ½`, `|ξ(w)| ≥ ¼` (`C.xi_near_half`); away from it, `ξ(w) = w·π^{−w}Γ(w)·(2w − 1)ζ(2w)` and every
    factor is bounded below, the last one by RH at the single point `s = 2w` (`C.gd_xi_far`). So no zero of `ξ` lies
    to the right of the line (`C.gd_no_right`), and by the mirror image none to the left (`C.gd_re_of_zero`).
  * **`C.rh_xi_online : RiemannHypothesis → XiOnLine`** and **`C.rh_zcut`**: under RH no rational above `1/4` (in
    `w = s/2`) is in the lower cut `C.ZCut`, i.e. `Θ ≤ ½` in `s`. The converse is `CXiOnRH308`.

  Guards: `TDLean/Audit/PureRealWave448.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaCut308
import TDLean.PureReal.CGamAll308
import TDLean.PureReal.CZPtGen308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## The Riemann hypothesis -/

/-- **`(s−1) ζ(s) = 1 + (s−1) η(s)`**, defined on `Re s > 0` including `s = 1`. -/
def zeta1 (j S : Nat) (s : C) (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) : C :=
  ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hs hS

/-- **`zeta1 = (s−1) ζ(s)`** away from `s = 1`. -/
theorem zeta1_eq {j S : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S)))
    (a : Apart s (ofR (R.ofQ 1))) :
    Eqv ((s + -ofR (R.ofQ 1)) * zetaC j S s hs hS a) (zeta1 j S s hs hS) :=
  eqv_trans (ldist_alg _ _ _) (add_respects (mul_invA _ a) (eqv_refl _))

/-- **The Riemann hypothesis** (constructive form, as `Cx.RiemannHypothesis`): on `Re s > 0`, if `Re s` is apart
  from `1/2` then `(s−1) ζ(s)` is apart from `0`. -/
def RiemannHypothesis : Prop :=
  ∀ (j S : Nat) (s : C) (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) (m : Nat),
    R.Le (R.ofQ (invSucc m)) (R.abs (s.re + -R.ofQ (invSucc 1))) →
      ∃ k, R.Le (R.ofQ (invSucc k)) (n1 (zeta1 j S s hs hS))

/-! ## Bounds of the form `1 ≤ c·x` -/

/-- `1 ≤ (c+1)·x` from `1/(c+1) ≤ x`. -/
theorem one_le_of_inv {x : R} {c : Nat} (h : R.Le (R.ofQ (invSucc c)) x) :
    R.Le (R.ofQ 1) (R.ofQ (qn (c + 1)) * x) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
    (e2 := .mul (.const (qn (c + 1))) (.const (invSucc c))) fun _ => by dsimp only [RE.ev]; pring))
    (R.mul_le_mul_left' (R.ofQ_le (Q.ofNat_nonneg _)) h)

/-- Multiplying two bounds of the form `1 ≤ c·x`. -/
theorem one_le_mul2 {x y : R} {a b : Nat} (hx : R.Le (R.ofQ 1) (R.ofQ (qn a) * x))
    (hy : R.Le (R.ofQ 1) (R.ofQ (qn b) * y)) : R.Le (R.ofQ 1) (R.ofQ (qn (a * b)) * (x * y)) := by
  have h := rmul_le2 hx hy (R.le_trans (R.ofQ_le (by decide : Q.Le 0 1)) hx) (R.ofQ_le (by decide : Q.Le 0 1))
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) (by decide +kernel)))
    (R.le_trans h (R.le_of_eqv ?_))
  exact RE.eqv [x, y] (e1 := .mul (.mul (.const (qn a)) (.var 0)) (.mul (.const (qn b)) (.var 1)))
    (e2 := .mul (.const (qn (a * b))) (.mul (.var 0) (.var 1))) fun v => by
      dsimp only [RE.ev]; generalize v 0 = u; generalize v 1 = t; pring

/-- `|z| ≥ 1/(k+1)` gives `1 ≤ 2(k+1)²·|z|²`. -/
theorem one_le_nsq {z : C} {k : Nat} (h : R.Le (R.ofQ (invSucc k)) (n1 z)) :
    R.Le (R.ofQ 1) (R.ofQ (qn (2 * ((k + 1) * (k + 1)))) * normSq z) := by
  have hsq : R.Le (R.ofQ (invSucc k) * R.ofQ (invSucc k)) (R.ofQ (qn 2) * normSq z) :=
    R.le_trans (rmul_le2 h h (n1_nonneg z) (R.ofQ_le (Q.invSucc_nonneg k))) (norm_sq_le_two z)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
    (e2 := .mul (.const (qn ((k + 1) * (k + 1)))) (.mul (.const (invSucc k)) (.const (invSucc k)))) fun _ => by
      dsimp only [RE.ev]; pring))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.ofNat_nonneg _)) hsq) (R.le_of_eqv ?_))
  exact RE.eqv [normSq z] (e1 := .mul (.const (qn ((k + 1) * (k + 1)))) (.mul (.const (qn 2)) (.var 0)))
    (e2 := .mul (.const (qn (2 * ((k + 1) * (k + 1))))) (.var 0)) fun v => by
      dsimp only [RE.ev]; generalize v 0 = u; pring

/-- `R.Le (R.ofQ 1) (R.ofQ (qn C) * normSq z)` is impossible at a zero of `z`. -/
theorem gd_false_of_zero {z : C} {Cn : Nat} (h0 : Eqv z (ofR (R.ofQ 0)))
    (h : R.Le (R.ofQ 1) (R.ofQ (qn Cn) * normSq z)) : False := by
  have e0 : R.Eqv (normSq z) (R.ofQ 0) :=
    R.eqv_trans (normSq_respects h0) (RE.eqvQ [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0)))
      (e2 := .const 0) (by decide +kernel))
  have e : R.Eqv (R.ofQ (qn Cn) * normSq z) (R.ofQ 0) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) e0)
      (RE.eqv [] (e1 := .mul (.const (qn Cn)) (.const 0)) (e2 := .const 0) fun _ => by dsimp only [RE.ev]; pring)
  exact absurd (R.le_of_ofQ_le (R.le_trans h (R.le_of_eqv e))) (by decide)

/-! ## Algebra -/

def pw_factL : CE := .mul (.ofQ 2) (.mul (.var 0) (.add (.var 0) (.neg (.ofQ (invSucc 1)))))
def pw_factR : CE := .mul (.var 0) (.add (.add (.var 0) (.var 0)) (.neg (.ofQ 1)))

/-- **`2w(w − ½) = w·(2w − 1)`.** -/
theorem pw_fact (w : C) : Eqv (ofR (R.ofQ 2) * (w * (w + -hf))) (w * ((w + w) + -ofR (R.ofQ 1))) := by
  have e : Eqv (pw_factL.toC [w]) (pw_factR.toC [w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def swap4L : CE := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))
def swap4R : CE := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))

/-- `(w·D)·(X·Z) = (w·X)·(D·Z)`. -/
theorem swap4 (w D X Z : C) : Eqv ((w * D) * (X * Z)) ((w * X) * (D * Z)) := by
  have e : Eqv (swap4L.toC [w, D, X, Z]) (swap4R.toC [w, D, X, Z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def xa1_cancelL : CE := .add (.add (.var 0) (.var 1)) (.neg (.var 0))

theorem xa1_cancel_add_alg (a b : C) : Eqv ((a + b) + -a) b := by
  have e : Eqv (xa1_cancelL.toC [a, b]) ((CE.var 1).toC [a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gd_wL : CE := .add (.add (.var 0) (.neg (.var 1))) (.var 1)

theorem gd_w_alg (w : C) : Eqv w ((w + -hf) + hf) := by
  have e : Eqv ((CE.var 0).toC [w, hf]) (gd_wL.toC [w, hf]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- `c ≤ X` from `a ≤ X + b` and `c = a − b`. -/
theorem le_of_add_le' {X : R} {a b c : Q} (h : R.Le (R.ofQ a) (X + R.ofQ b)) (hc : Q.Eqv c (a + -b)) :
    R.Le (R.ofQ c) X := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const c) (e2 := .add (.const a) (.neg (.const b)))
    fun _ => hc)) (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [X] (e1 := .add (.add (.var 0) (.const b)) (.neg (.const b))) (e2 := .var 0) fun v => by
    dsimp only [RE.ev]; generalize v 0 = u; pring

/-! ## Near `w = ½` -/

/-- The radius of the near case: `N = 64·(IB 5 + IB 5)`. -/
abbrev nHalf : Nat := 64 * (IB 5 + IB 5)

theorem near_qa (N : Nat) : Q.Le (qn 2 * (qn 4 * invSucc (64 * N)) * qn N) (invSucc 3) := by
  have e : Q.Eqv (qn 2 * (qn 4 * invSucc (64 * N)) * qn N) (Q.ofZ (Z.ofNat (8 * N)) * invSucc (64 * N)) := by pring
  refine Q.le_of_eqv_of_le (Q.eqv_symm' e) (Q.ofNat_mul_invSucc_le ?_)
  exact Nat.le_trans (Nat.le_of_eq (show 8 * N * (3 + 1) = 32 * N by nring))
    (Nat.le_trans (Nat.le_add_right (32 * N) (32 * N))
      (Nat.le_trans (Nat.le_of_eq (show 32 * N + 32 * N = 64 * N by nring)) (Nat.le_add_right (64 * N) 1)))

/-- **Near `w = ½`, `|ξ(w)| ≥ 1/4`**, for any bound `B` of `Λ₀(w)`: `ξ(w) = 2w(w − ½)Λ₀(w) + ½` and the first
  term is at most `1/4` when `‖w − ½‖ ≤ 1/(64B + 1)`. -/
theorem xi_near_gen {w : C} {B : Nat} (hL : R.Le (n1 (Lz w)) (R.ofQ (qn B))) (hw : R.Le (n1 w) (R.ofQ (qn 4)))
    (hn : R.Le (n1 (w + -hf)) (R.ofQ (invSucc (64 * B)))) : R.Le (R.ofQ (invSucc 3)) (n1 (Xi w)) := by
  have hP : R.Le (n1 (ofR (R.ofQ 2) * (w * (w + -hf))))
      (R.ofQ (qn 2) * (R.ofQ (qn 4) * R.ofQ (invSucc (64 * B)))) :=
    R.le_trans (n1_mul_le _ _) (rmul_le2 norm_two_le (R.le_trans (n1_mul_le _ _)
      (rmul_le2 hw hn (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))) (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))
  have hPL : R.Le (n1 ((ofR (R.ofQ 2) * (w * (w + -hf))) * Lz w)) (R.ofQ (invSucc 3)) := by
    refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hP hL ?_ (n1_nonneg _)) ?_)
    · exact R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 2)) (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 4))
        (R.ofQ_le (Q.invSucc_nonneg _)))
    · refine R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.mul (.const (qn 2)) (.mul (.const (qn 4)) (.const (invSucc (64 * B))))) (.const (qn B)))
        (e2 := .const (qn 2 * (qn 4 * invSucc (64 * B)) * qn B)) fun _ => Q.eqv_refl' _)) (R.ofQ_le ?_)
      exact near_qa B
  have hX : Eqv (Xi w + -((ofR (R.ofQ 2) * (w * (w + -hf))) * Lz w)) hf :=
    xa1_cancel_add_alg ((ofR (R.ofQ 2) * (w * (w + -hf))) * Lz w) hf
  have t : R.Le (n1 hf) (n1 (Xi w) + R.ofQ (invSucc 3)) :=
    R.le_trans (R.le_of_eqv (n1_respects (eqv_symm hX))) (R.le_trans (n1_add_le _ _)
      (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (R.eqv_symm (n1_neg _)) hPL)))
  have t2 : R.Le (R.ofQ (invSucc 1)) (n1 (Xi w) + R.ofQ (invSucc 3)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg 1)))))) t
  exact le_of_add_le' t2 (by decide)

/-- **Near `w = ½`, `|ξ(w)| ≥ 1/4`**, with the explicit radius `1/(nHalf + 1)`. -/
theorem xi_near_half {w : C} (hw : R.Le (n1 w) (R.ofQ (qn 4)))
    (hn : R.Le (n1 (w + -hf)) (R.ofQ (invSucc nHalf))) : R.Le (R.ofQ (invSucc 3)) (n1 (Xi w)) := by
  have q45 : Q.Le (qn 4) (qn 5) := by decide
  have q145 : Q.Le (qn (1 + 4)) (qn 5) := by decide
  have hB5 : R.Le (n1 w) (R.ofQ (qn 5)) := R.le_trans hw (R.ofQ_le q45)
  have hB5' : R.Le (n1 (hf + -w)) (R.ofQ (qn 5)) := R.le_trans (norm_hfw hw) (R.ofQ_le q145)
  have hL : R.Le (n1 (Lz w)) (R.ofQ (qn (IB 5 + IB 5))) :=
    R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (Iw_bd hB5) (Iw_bd hB5')) (R.le_of_eqv (mq_add _ _)))
  exact xi_near_gen hL hw hn

/-! ## Away from `w = ½`, under RH -/

/-- **Away from `w = ½`, under RH**: every factor of `ξ(w) = w·π^{−w}Γ(w)·(2w − 1)ζ(2w)` is bounded below, so
`1 ≤ C·|ξ(w)|²` for some `C`. -/
theorem gd_xi_far (hRH : RiemannHypothesis) {S k m : Nat} {w : C}
    (hq : R.Le (R.ofQ (invSucc 3)) w.re) (hw : R.Le (n1 w) (R.ofQ (qn S)))
    (hk : R.Le (R.ofQ (invSucc k)) (n1 (w + -hf)))
    (hm : R.Le (R.ofQ (invSucc 1 + invSucc m)) (w + w).re) :
    ∃ Cn : Nat, R.Le (R.ofQ 1) (R.ofQ (qn Cn) * normSq (Xi w)) := by
  have hfd : FD 3 S k w := ⟨hq, hw, hk⟩
  have hc := FD_cdom hfd
  have hX := Xi_strip hfd
  have e1 := zeta1_eq hc.1.1 hc.1.2 ⟨k, hc.2⟩
  have hX2 : Eqv (Xi w) ((w * (cexp (-(w * ofR R.lpi)) * Gam 3 S w hq hw)) *
      zeta1 3 (S + S) (w + w) hc.1.1 hc.1.2) :=
    eqv_trans hX (eqv_trans (mul_respects (pw_fact w) (eqv_refl _)) (eqv_trans (swap4 _ _ _ _)
      (mul_respects (eqv_refl _) e1)))
  have hN : R.Eqv (normSq (Xi w)) ((normSq w * (normSq (cexp (-(w * ofR R.lpi))) * normSq (Gam 3 S w hq hw))) *
      normSq (zeta1 3 (S + S) (w + w) hc.1.1 hc.1.2)) :=
    R.eqv_trans (normSq_respects hX2) (R.eqv_trans (normSq_mul _ _)
      (R.mul_respects (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_mul _ _))) (R.eqv_refl _)))
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (Q.invSucc_nonneg 3)) hq
  have hreS : R.Le w.re (R.ofQ (qn S)) := R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le w) hw)
  have b1 := one_le_nsq (k := 3) (R.le_trans hq (R.le_trans (R.le_abs_self' _) (abs_re_le w)))
  have b2 := one_le_of_inv (exp_lpi_low h0 hreS)
  have b3 := one_le_of_inv (gam_low_all hq hw)
  have hm' : R.Le (R.ofQ (invSucc m)) (R.abs ((w + w).re + -R.ofQ (invSucc 1))) := by
    refine R.le_trans ?_ (R.le_abs_self' _)
    have t := R.add_le_add hm (R.le_refl (-R.ofQ (invSucc 1)))
    refine R.le_trans (R.le_of_eqv ?_) t
    exact RE.eqv [] (e1 := .const (invSucc m))
      (e2 := .add (.const (invSucc 1 + invSucc m)) (.neg (.const (invSucc 1)))) fun _ => by
        dsimp only [RE.ev]; pring
  obtain ⟨kz, hz⟩ := hRH 3 (S + S) (w + w) hc.1.1 hc.1.2 m hm'
  have b4 := one_le_nsq hz
  have b := one_le_mul2 (one_le_mul2 b1 (one_le_mul2 b2 b3)) b4
  exact ⟨_, R.le_trans b (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hN)))⟩

theorem gd_qhalf (M : Nat) :
    Q.Le (invSucc 1 + invSucc M) ((invSucc 3 + invSucc M) + (invSucc 3 + invSucc M)) :=
  Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg M))) (Q.le_of_eqv (by pring))

/-- **No zero of `ξ` to the right of the line, under RH**: a zero `w` with `‖w‖ ≤ S` cannot have
`Re w ≥ ¼ + 1/(M+1)`. -/
theorem gd_no_right (hRH : RiemannHypothesis) {S M : Nat} {w : C} (h0 : Eqv (Xi w) (ofR (R.ofQ 0)))
    (hw : R.Le (n1 w) (R.ofQ (qn S))) (hg : R.Le (R.ofQ (invSucc 3 + invSucc M)) w.re) : False := by
  have hq : R.Le (R.ofQ (invSucc 3)) w.re :=
    R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right (Q.invSucc_nonneg M))) hg
  have hm : R.Le (R.ofQ (invSucc 1 + invSucc M)) (w + w).re :=
    R.le_trans (R.ofQ_le (gd_qhalf M)) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hg hg))
  match (ltQ_margin nHalf).cotrans (n1 (w + -hf)) with
  | .inl hl =>
    obtain ⟨Cn, hC⟩ := gd_xi_far hRH hq hw (R.le_of_lt hl) hm
    exact gd_false_of_zero h0 hC
  | .inr hr =>
    have hn := R.le_of_lt hr
    have h1 : R.Le (n1 (w + -hf)) (R.ofQ (qn 1)) :=
      R.le_trans hn (R.ofQ_le (Q.le_trans (Q.invSucc_le_one nHalf) (by decide)))
    have hw4 : R.Le (n1 w) (R.ofQ (qn 4)) :=
      R.le_trans (R.le_of_eqv (n1_respects (gd_w_alg w)))
        (R.le_trans (bd_add h1 norm_hf_le) (R.ofQ_le (by decide)))
    have hx := xi_near_half hw4 hn
    have e : R.Eqv (n1 (Xi w)) (R.ofQ 0) :=
      R.eqv_trans (n1_respects h0) (R.eqv_trans (n1_ofR _) R.abs_zero_eqv)
    exact absurd (R.le_of_ofQ_le (R.le_trans hx (R.le_of_eqv e))) (by decide)

/-- **Under RH every zero of `ξ` is on the critical line**: `ξ(w) = 0`, `‖w‖ ≤ S` give `Re w = ¼`. -/
theorem gd_re_of_zero (hRH : RiemannHypothesis) {S : Nat} {w : C} (h0 : Eqv (Xi w) (ofR (R.ofQ 0)))
    (hw : R.Le (n1 w) (R.ofQ (qn S))) : R.Eqv w.re (R.ofQ (invSucc 3)) := by
  refine R.le_antisymm (R.le_of_not_lt fun hl => ?_) (R.le_of_not_lt fun hl => ?_)
  · exact gd_no_right hRH h0 hw (gd_gap hl)
  · have hv0 : Eqv (Xi (hf + -w)) (ofR (R.ofQ 0)) := eqv_trans (Xi_symm w) h0
    exact gd_no_right hRH hv0 (norm_hfw hw) (tc_mirror_re hl.n (gd_gap2 hl))

/-- **RH ⇒ every zero of `ξ` is on the critical line.** -/
theorem rh_xi_online (hRH : RiemannHypothesis) : XiOnLine :=
  fun w h0 => gd_re_of_zero hRH h0 (le_bound_mq (n1 w))

/-- **RH ⇒ `Θ ≤ ½`**: under RH no rational above `1/4` (in `w = s/2`) is in the lower cut. -/
theorem rh_zcut (hRH : RiemannHypothesis) : ∀ q, Q.Lt (invSucc 3) q → ¬ ZCut q :=
  zcut_of_online (rh_xi_online hRH)

end C

end TDLean.PureReal
