/-
  TDLean.Constructive.CxOddSinc -- **W1142: the free atom `−sin(2au)/u` of the mean-zero certificate**
  (move 16, H2 option A).

  With `θ = 2au` and `S₅` of W1140, `sinc θ = 1 − θ²/6 + θ⁴(S₅(iθ) + S₅(−iθ))/2` (`Cx.sncC`, entire), and
  * **`Cx.snc_id`**: `e^{iθ} − e^{−iθ} = 2iθ·sinc θ` (for every complex `θ`);
  * the weight term `Cx.ozW a c₀ u = c₀·(−2a)·sinc(2au)` (`= −c₀ sin(2au)/u`) and the integrand
    `Cx.ozF f a c₀ u = c₀(i/2)·H₅(u)(e^{2iau} − e^{−2iau})`;
  * **`Cx.ozF_pt`**: `ozF = |f̂|²·ozW` pointwise on `ℝ` for mean-zero `f` (`|f̂|² = u·H₅`, W1140);
  * **`Cx.ozF_int`**: `∫_ℝ ozF = 0` (W1141), for `f ∈ PWL a`, `∫ f = 0`, either sign of `c₀`;
  * the real part `Cx.ozR a c₀ u = Re ozW` and the facts the checker uses: **`Cx.oz_mul`** (`u·ozR(u) = −c₀ sin(2au)`),
    **`Cx.oz_far`** (`ozR(u) = −c₀·w(u)·u sin(2au)` when `w·u² = 1`), **`Cx.oz_near`** (`|ozR(u) − (−2ac₀ +
    c₀(2a)³u²/6)| ≤ 2a|c₀|·B₅(2au)⁴` for `|2au| ≤ 1`), **`Cx.oz_tail`** (`|ozR(u)| ≤ |c₀|/T` for `|u| ≥ T`),
    **`Cx.oz_even`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddUp
import TDLean.Constructive.CxPhiExpl
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `e^w` to fifth order and the sinc -/

theorem rs_exp5 (w : Cx) :
    Eqv (exp w) (ecoef 0 + w * (ecoef 1 + w * (ecoef 2 + w * (ecoef 3 + w * (ecoef 4 + w * rsS5 w))))) := by
  have h0 := rs_head ecoef_exp w
  have h1 := rs_head (expC_rstl ecoef_exp) w
  have h2 := rs_head (expC_rstl (expC_rstl ecoef_exp)) w
  have h3 := rs_head (expC_rstl (expC_rstl (expC_rstl ecoef_exp))) w
  have h4 := rs_head (expC_rstl (expC_rstl (expC_rstl (expC_rstl ecoef_exp)))) w
  refine eqv_trans (exp_eqv_expS w) (eqv_trans h0 (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (eqv_trans h1 (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans h2 (add_respects (eqv_refl _)
      (mul_respects (eqv_refl _) (eqv_trans h3 (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans h4 ?_)))))))))))))
  exact add_respects (eqv_refl _) (mul_respects (eqv_refl _) (psum_coeff _ _ (fun _ => eqv_refl _) w))

theorem ecoef_q (n : Nat) : Eqv (ecoef n) (ofR (R.ofQ (tm (mq 1) n))) := eqv_refl _

theorem oc_q {q r : Q} (h : Q.Eqv q r) : Eqv (ofR (R.ofQ q)) (ofR (R.ofQ r)) :=
  CE.eqv [] (e1 := .const q) (e2 := .const r) (fun v => by simp only [CE.ri, RE.ev]; exact h) (fun v => by pwcer)

/-- **`sinc θ = 1 − θ²/6 + θ⁴(S₅(iθ) + S₅(−iθ))/2`.** -/
def sncC (θ : Cx) : Cx :=
  ofR (R.ofQ 1) + ofR (R.ofQ (-invSucc 5)) * (θ * θ) +
    θ * θ * θ * θ * (ofR (R.ofQ (invSucc 1)) * (rsS5 (cI * θ) + rsS5 (-(cI * θ))))

/-- **`e^{iθ} − e^{−iθ} = 2iθ·sinc θ`.** -/
theorem snc_id (θ : Cx) : Eqv (exp (cI * θ) + -exp (-(cI * θ))) (ofR (R.ofQ (mq 2)) * cI * θ * sncC θ) := by
  have e1 := rs_exp5 (cI * θ)
  have e2 := rs_exp5 (-(cI * θ))
  have q0 : Eqv (ecoef 0) (ofR (R.ofQ 1)) := oc_q (by decide)
  have q1 : Eqv (ecoef 1) (ofR (R.ofQ 1)) := oc_q (by decide)
  have q2 : Eqv (ecoef 2) (ofR (R.ofQ (invSucc 1))) := oc_q (by decide)
  have q3 : Eqv (ecoef 3) (ofR (R.ofQ (invSucc 5))) := oc_q (by decide)
  have q4 : Eqv (ecoef 4) (ofR (R.ofQ (invSucc 23))) := oc_q (by decide)
  have hrs : ∀ w : Cx, Eqv (ecoef 0 + w * (ecoef 1 + w * (ecoef 2 + w * (ecoef 3 + w * (ecoef 4 + w * rsS5 w)))))
      (ofR (R.ofQ 1) + w * (ofR (R.ofQ 1) + w * (ofR (R.ofQ (invSucc 1)) + w * (ofR (R.ofQ (invSucc 5)) +
        w * (ofR (R.ofQ (invSucc 23)) + w * rsS5 w))))) := fun w =>
    add_respects q0 (mul_respects (eqv_refl _) (add_respects q1 (mul_respects (eqv_refl _) (add_respects q2
      (mul_respects (eqv_refl _) (add_respects q3 (mul_respects (eqv_refl _) (add_respects q4 (eqv_refl _)))))))))
  refine eqv_trans (add_respects (eqv_trans e1 (hrs _)) (neg_respects (eqv_trans e2 (hrs _)))) ?_
  exact CE.eqv [θ, rsS5 (cI * θ), rsS5 (-(cI * θ))]
    (e1 := .add (.add (.const 1) (.mul (.mul .ci (.var 0)) (.add (.const 1) (.mul (.mul .ci (.var 0)) (.add (.const (invSucc 1))
        (.mul (.mul .ci (.var 0)) (.add (.const (invSucc 5)) (.mul (.mul .ci (.var 0)) (.add (.const (invSucc 23))
          (.mul (.mul .ci (.var 0)) (.var 1)))))))))))
      (.neg (.add (.const 1) (.mul (.neg (.mul .ci (.var 0))) (.add (.const 1) (.mul (.neg (.mul .ci (.var 0)))
        (.add (.const (invSucc 1)) (.mul (.neg (.mul .ci (.var 0))) (.add (.const (invSucc 5)) (.mul (.neg (.mul .ci (.var 0)))
          (.add (.const (invSucc 23)) (.mul (.neg (.mul .ci (.var 0))) (.var 2)))))))))))))
    (e2 := .mul (.mul (.mul (.const (mq 2)) .ci) (.var 0)) (.add (.add (.const 1) (.mul (.const (-invSucc 5)) (.mul (.var 0) (.var 0))))
      (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.mul (.const (invSucc 1)) (.add (.var 1) (.var 2))))))
    (fun v => by pwcer) (fun v => by pwcer)

/-! ## The weight term and the integrand -/

/-- `θ = 2a·u` as a complex number. -/
abbrev ozTh (a : Q) (u : R) : Cx := ofR (R.ofQ (a + a)) * ⟨u, R.ofQ 0⟩

/-- **The weight term** `c₀·(−2a)·sinc(2au)` (`= −c₀ sin(2au)/u`). -/
abbrev ozW (a c0 : Q) (u : R) : Cx := ofR (R.ofQ c0) * (ofR (R.ofQ (-(a + a))) * sncC (ozTh a u))

/-- **The integrand** `c₀(i/2)·H₅(u)(e^{2iau} − e^{−2iau})`. -/
abbrev ozF (L : List (Q × Q)) (a c0 : Q) (u : R) : Cx :=
  ofR (R.ofQ c0) * (cI * ofR (R.ofQ (invSucc 1))) * (ouG L (a + a) ⟨u, R.ofQ 0⟩ + ofR (R.ofQ (-1)) * ouGN L (a + a) u)

theorem oz_e1 (a : Q) (u : R) : Eqv (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩) (exp (cI * ozTh a u)) :=
  eqv_trans (eqv_symm (paE_eqv _ _)) (exp_respects (CE.eqv [ofR (R.ofQ (a + a)), ⟨u, R.ofQ 0⟩]
    (e1 := .mul (.mul .ci (.var 0)) (.var 1)) (e2 := .mul .ci (.mul (.var 0) (.var 1))) (fun v => by pwcer) (fun v => by pwcer)))

theorem oz_e2 (a : Q) (u : R) : Eqv (paE (-spFr (a + a)) ⟨u, R.ofQ 0⟩) (exp (-(cI * ozTh a u))) :=
  eqv_trans (eqv_symm (paE_eqv _ _)) (exp_respects (CE.eqv [ofR (R.ofQ (a + a)), ⟨u, R.ofQ 0⟩]
    (e1 := .mul (.neg (.mul .ci (.var 0))) (.var 1)) (e2 := .neg (.mul .ci (.mul (.var 0) (.var 1)))) (fun v => by pwcer)
    (fun v => by pwcer)))

/-- **`ozF = |f̂|²·ozW`** on the real line (mean-zero `f`). -/
theorem ozF_pt {a : Q} (f : PWL a) (hz : f.MZ) (c0 : Q) (u : R) :
    Eqv (ozF f.spec.L a c0 u) (psP f.spec.adm 0 u * ozW a c0 u) := by
  have hH : Eqv (psP f.spec.adm 0 u) (⟨u, R.ofQ 0⟩ * spH5 f.spec.L ⟨u, R.ofQ 0⟩) := f.h5 hz _
  have hS := snc_id (ozTh a u)
  show Eqv (ofR (R.ofQ c0) * (cI * ofR (R.ofQ (invSucc 1))) * (spH5 f.spec.L ⟨u, R.ofQ 0⟩ * paE (spFr (a + a)) ⟨u, R.ofQ 0⟩ +
    ofR (R.ofQ (-1)) * (spH5 f.spec.L ⟨u, R.ofQ 0⟩ * paE (-spFr (a + a)) ⟨u, R.ofQ 0⟩))) _
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _) (oz_e1 a u))
    (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (oz_e2 a u))))) ?_
  have e : Eqv (ofR (R.ofQ c0) * (cI * ofR (R.ofQ (invSucc 1))) * (spH5 f.spec.L ⟨u, R.ofQ 0⟩ * exp (cI * ozTh a u) +
      ofR (R.ofQ (-1)) * (spH5 f.spec.L ⟨u, R.ofQ 0⟩ * exp (-(cI * ozTh a u)))))
      (ofR (R.ofQ c0) * (cI * ofR (R.ofQ (invSucc 1))) * spH5 f.spec.L ⟨u, R.ofQ 0⟩ *
        (exp (cI * ozTh a u) + -exp (-(cI * ozTh a u)))) :=
    CE.eqv [spH5 f.spec.L ⟨u, R.ofQ 0⟩, exp (cI * ozTh a u), exp (-(cI * ozTh a u))]
      (e1 := .mul (.mul (.const c0) (.mul .ci (.const (invSucc 1)))) (.add (.mul (.var 0) (.var 1))
        (.mul (.const (-1)) (.mul (.var 0) (.var 2)))))
      (e2 := .mul (.mul (.mul (.const c0) (.mul .ci (.const (invSucc 1)))) (.var 0)) (.add (.var 1) (.neg (.var 2))))
      (fun v => by pwcer) (fun v => by pwcer)
  refine eqv_trans e (eqv_trans (mul_respects (eqv_refl _) hS) (eqv_trans ?_ (mul_respects (eqv_symm hH) (eqv_refl _))))
  exact CE.eqv [spH5 f.spec.L ⟨u, R.ofQ 0⟩, ⟨u, R.ofQ 0⟩, sncC (ozTh a u)]
    (e1 := .mul (.mul (.mul (.const c0) (.mul .ci (.const (invSucc 1)))) (.var 0))
      (.mul (.mul (.mul (.const (mq 2)) .ci) (.mul (.const (a + a)) (.var 1))) (.var 2)))
    (e2 := .mul (.mul (.var 1) (.var 0)) (.mul (.const c0) (.mul (.const (-(a + a))) (.var 2))))
    (fun v => by pwcer) (fun v => by pwcer)

section Int
variable {a : Q} (f : PWL a) (hz : f.MZ) (ha : Q.Le 0 a) (c0 : Q)

theorem oz_hb (ha : Q.Le 0 a) : Q.Le 0 (a + a) := Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide)) (Q.add_le_add ha ha)

/-- Line data of the inner sum. -/
def ozI_loc : (ω : Nat → Nat → Nat) ×' LocUC (fun u => ouG f.spec.L (a + a) ⟨u, R.ofQ 0⟩ + ofR (R.ofQ (-1)) * ouGN f.spec.L (a + a) u) ω :=
  ⟨_, locuc_add (ou_loc0 f.spec.L (a + a)).2 (locuc_cmul (ofR (R.ofQ (-1))) (ouGN_loc f.spec.L (a + a)).2)⟩

def ozI_dec : (D : Nat) ×' TDecay (fun u => ouG f.spec.L (a + a) ⟨u, R.ofQ 0⟩ + ofR (R.ofQ (-1)) * ouGN f.spec.L (a + a) u) D :=
  ⟨_, tdecay_add' (ou_dec0 f hz (oz_hb ha) (Q.le_refl _)) (decay_cmul (ofR (R.ofQ (-1))) (ouGN_dec f hz (oz_hb ha) (Q.le_refl _)))⟩

def ozF_loc : (ω : Nat → Nat → Nat) ×' LocUC (ozF f.spec.L a c0) ω :=
  ⟨_, locuc_cmul (ofR (R.ofQ c0) * (cI * ofR (R.ofQ (invSucc 1)))) (ozI_loc f).2⟩

def ozF_dec : (D : Nat) ×' TDecay (ozF f.spec.L a c0) D :=
  ⟨_, decay_cmul (ofR (R.ofQ c0) * (cI * ofR (R.ofQ (invSucc 1)))) (ozI_dec f hz ha).2⟩

include hz ha in
/-- **`∫_ℝ ozF = 0`**: the new atom is free on the mean-zero class. -/
theorem ozF_int : Eqv (LInt (ozF f.spec.L a c0) (ozF_loc f c0).2 (ozF_dec f hz ha c0).2) (ofR (R.ofQ 0)) := by
  have z1 := odd_pw_zero f hz (oz_hb ha) (Q.le_refl _)
  have z2 := odd_pw_zeroN f hz (oz_hb ha) (Q.le_refl _)
  have c1 := LInt_cmul (ofR (R.ofQ c0) * (cI * ofR (R.ofQ (invSucc 1)))) (ozI_loc f).2 (ozI_dec f hz ha).2
    (ozF_loc f c0).2 (ozF_dec f hz ha c0).2
  have c2 := LInt_add' (ou_loc0 f.spec.L (a + a)).2 (ou_dec0 f hz (oz_hb ha) (Q.le_refl _))
    (locuc_cmul (ofR (R.ofQ (-1))) (ouGN_loc f.spec.L (a + a)).2)
    (decay_cmul (ofR (R.ofQ (-1))) (ouGN_dec f hz (oz_hb ha) (Q.le_refl _))) (ozI_loc f).2 (ozI_dec f hz ha).2
  have c3 := LInt_cmul (ofR (R.ofQ (-1))) (ouGN_loc f.spec.L (a + a)).2 (ouGN_dec f hz (oz_hb ha) (Q.le_refl _))
    (locuc_cmul (ofR (R.ofQ (-1))) (ouGN_loc f.spec.L (a + a)).2)
    (decay_cmul (ofR (R.ofQ (-1))) (ouGN_dec f hz (oz_hb ha) (Q.le_refl _)))
  refine eqv_trans c1 (eqv_trans (mul_respects (eqv_refl _) (eqv_trans c2 (add_respects z1 (eqv_trans c3
    (mul_respects (eqv_refl _) z2))))) ?_)
  exact CE.eqv [] (e1 := .mul (.mul (.const c0) (.mul .ci (.const (invSucc 1)))) (.add (.const 0) (.mul (.const (-1)) (.const 0))))
    (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer)

end Int

/-! ## The real part -/

/-- **The real weight term** `ozR(u) = Re ozW(u)` (`= −c₀ sin(2au)/u`). -/
abbrev ozR (a c0 : Q) (u : R) : R := (ozW a c0 u).re

theorem oz_th_re (a : Q) (u : R) : Eqv (ozTh a u) (ofR (R.ofQ (a + a) * u)) :=
  ⟨RE.eqv [u] (e1 := .add (.mul (.const (a + a)) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .mul (.const (a + a)) (.var 0)) fun v => by qrc,
    RE.eqv [u] (e1 := .add (.mul (.const (a + a)) (.const 0)) (.mul (.const 0) (.var 0))) (e2 := .const 0) fun v => by qrc⟩

/-- `Re (e^{iθ} − e^{−iθ}) = 0` and `Im = 2 sin θ` for real `θ = 2au`. -/
theorem oz_sin (a : Q) (u : R) :
    R.Eqv (exp (cI * ozTh a u) + -exp (-(cI * ozTh a u))).re (R.ofQ 0) ∧
    R.Eqv (exp (cI * ozTh a u) + -exp (-(cI * ozTh a u))).im (R.ofQ (mq 2) * pxs a u) := by
  have p1 := px_paE a u
  have p2 := px_paE a (-u)
  have hA : Eqv (exp (cI * ozTh a u)) (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩) := eqv_symm (oz_e1 a u)
  have hB : Eqv (exp (-(cI * ozTh a u))) (paE (spFr (a + a)) ⟨-u, R.ofQ 0⟩) := by
    refine eqv_trans (exp_respects ?_) (paE_eqv _ _)
    exact ⟨RE.eqv [u] (e1 := .neg (.add (.mul (.const 0) (.add (.mul (.const (a + a)) (.var 0)) (.neg (.mul (.const 0) (.const 0)))))
          (.neg (.mul (.const 1) (.add (.mul (.const (a + a)) (.const 0)) (.mul (.const 0) (.var 0)))))))
        (e2 := .add (.mul (.add (.mul (.const 0) (.const (a + a))) (.neg (.mul (.const 1) (.const 0)))) (.neg (.var 0)))
          (.neg (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const (a + a)))) (.const 0)))) fun v => by qrc,
      RE.eqv [u] (e1 := .neg (.add (.mul (.const 0) (.add (.mul (.const (a + a)) (.const 0)) (.mul (.const 0) (.var 0))))
          (.mul (.const 1) (.add (.mul (.const (a + a)) (.var 0)) (.neg (.mul (.const 0) (.const 0)))))))
        (e2 := .add (.mul (.add (.mul (.const 0) (.const (a + a))) (.neg (.mul (.const 1) (.const 0)))) (.const 0))
          (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const (a + a)))) (.neg (.var 0)))) fun v => by qrc⟩
  have cn : R.Eqv (pxc a (-u)) (pxc a u) := R.eqv_trans (R.cos_respects (RE.eqv [u] (e1 := .mul (.const (a + a)) (.neg (.var 0)))
    (e2 := .neg (.mul (.const (a + a)) (.var 0))) fun v => by qrc)) (R.cos_neg _)
  have sn : R.Eqv (pxs a (-u)) (-pxs a u) := R.eqv_trans (R.sin_respects (RE.eqv [u] (e1 := .mul (.const (a + a)) (.neg (.var 0)))
    (e2 := .neg (.mul (.const (a + a)) (.var 0))) fun v => by qrc)) (R.sin_neg _)
  constructor
  · show R.Eqv ((exp (cI * ozTh a u)).re + -(exp (-(cI * ozTh a u))).re) _
    refine R.eqv_trans (R.add_respects (R.eqv_trans hA.1 p1.1) (R.neg_respects (R.eqv_trans hB.1 (R.eqv_trans p2.1 cn)))) ?_
    exact RE.eqv [pxc a u] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qrc
  · show R.Eqv ((exp (cI * ozTh a u)).im + -(exp (-(cI * ozTh a u))).im) _
    refine R.eqv_trans (R.add_respects (R.eqv_trans hA.2 p1.2) (R.neg_respects (R.eqv_trans hB.2 (R.eqv_trans p2.2 sn)))) ?_
    exact RE.eqv [pxs a u] (e1 := .add (.var 0) (.neg (.neg (.var 0)))) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc

/-- **`u·ozR(u) = −c₀ sin(2au)`.** -/
theorem oz_mul (a c0 : Q) (u : R) : R.Eqv (u * ozR a c0 u) (-(R.ofQ c0 * pxs a u)) := by
  have hS := snc_id (ozTh a u)
  have hs := oz_sin a u
  -- `2iθ·sinc θ` with `θ = ofR x`: its imaginary part is `2x·Re sinc θ`
  have ht := oz_th_re a u
  have h2 : Eqv (ofR (R.ofQ (mq 2)) * cI * ozTh a u * sncC (ozTh a u))
      (ofR (R.ofQ (mq 2)) * cI * ofR (R.ofQ (a + a) * u) * sncC (ozTh a u)) :=
    mul_respects (mul_respects (eqv_refl _) ht) (eqv_refl _)
  have him : R.Eqv (ofR (R.ofQ (mq 2)) * cI * ofR (R.ofQ (a + a) * u) * sncC (ozTh a u)).im
      (R.ofQ (mq 2) * (R.ofQ (a + a) * u) * (sncC (ozTh a u)).re) :=
    RE.eqv [R.ofQ (a + a) * u, (sncC (ozTh a u)).re, (sncC (ozTh a u)).im]
      (e1 := .add (.mul (.add (.mul (.add (.mul (.const (mq 2)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))) (.var 0))
          (.neg (.mul (.add (.mul (.const (mq 2)) (.const 1)) (.mul (.const 0) (.const 0))) (.const 0)))) (.var 2))
        (.mul (.add (.mul (.add (.mul (.const (mq 2)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))) (.const 0))
          (.mul (.add (.mul (.const (mq 2)) (.const 1)) (.mul (.const 0) (.const 0))) (.var 0))) (.var 1)))
      (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) fun v => by qrc
  have key : R.Eqv (R.ofQ (mq 2) * (R.ofQ (a + a) * u) * (sncC (ozTh a u)).re) (R.ofQ (mq 2) * pxs a u) :=
    R.eqv_trans (R.eqv_symm (R.eqv_trans (eqv_trans hS h2).2 him)) hs.2
  show R.Eqv (u * (ofR (R.ofQ c0) * (ofR (R.ofQ (-(a + a))) * sncC (ozTh a u))).re) _
  have r1 : R.Eqv (ofR (R.ofQ c0) * (ofR (R.ofQ (-(a + a))) * sncC (ozTh a u))).re
      (R.ofQ c0 * (R.ofQ (-(a + a)) * (sncC (ozTh a u)).re)) :=
    RE.eqv [(sncC (ozTh a u)).re, (sncC (ozTh a u)).im]
      (e1 := .add (.mul (.const c0) (.add (.mul (.const (-(a + a))) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
        (.neg (.mul (.const 0) (.add (.mul (.const (-(a + a))) (.var 1)) (.mul (.const 0) (.var 0))))))
      (e2 := .mul (.const c0) (.mul (.const (-(a + a))) (.var 0))) fun v => by qrc
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) r1) ?_
  generalize (sncC (ozTh a u)).re = s at key ⊢
  generalize pxs a u = S at key ⊢
  -- from `2·(2a u)·s = 2S` deduce `u·c₀·(−2a)·s = −c₀ S`
  have k2 : R.Eqv (R.ofQ (a + a) * u * s) S := by
    have h := R.mul_respects (R.eqv_refl (R.ofQ (invSucc 1))) key
    refine R.eqv_trans (RE.eqv [u, s] (e1 := .mul (.mul (.const (a + a)) (.var 0)) (.var 1))
      (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.const (mq 2)) (.mul (.const (a + a)) (.var 0))) (.var 1))) fun v => by qrc)
      (R.eqv_trans h (RE.eqv [S] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .var 0) fun v => by qrc))
  refine R.eqv_trans (RE.eqv [u, s] (e1 := .mul (.var 0) (.mul (.const c0) (.mul (.const (-(a + a))) (.var 1))))
    (e2 := .neg (.mul (.const c0) (.mul (.mul (.const (a + a)) (.var 0)) (.var 1)))) fun v => by qrc) ?_
  exact R.neg_respects (R.mul_respects (R.eqv_refl _) k2)

/-- **The far form**: `ozR(u) = −c₀·w·(u sin 2au)` whenever `w·u² = 1`. -/
theorem oz_far (a c0 : Q) {u w : R} (hw : R.Eqv (w * (u * u)) (R.ofQ 1)) :
    R.Eqv (ozR a c0 u) (-(R.ofQ c0) * w * (u * pxs a u)) := by
  have m := oz_mul a c0 u
  generalize ozR a c0 u = X at m ⊢
  generalize pxs a u = S at m ⊢
  refine R.eqv_trans (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrc)
    (R.eqv_trans (R.mul_respects (R.eqv_symm hw) (R.eqv_refl X)) ?_)
  refine R.eqv_trans (RE.eqv [w, u, X] (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.var 2))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 2))) fun v => by qrc)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) m) ?_)
  exact RE.eqv [w, u, S] (e1 := .mul (.mul (.var 0) (.var 1)) (.neg (.mul (.const c0) (.var 2))))
    (e2 := .mul (.mul (.neg (.const c0)) (.var 0)) (.mul (.var 1) (.var 2))) fun v => by qrc

/-- **The tail**: `|ozR(u)| ≤ |c₀|/(T+1)` for `|u| ≥ T + 1`. -/
theorem oz_tail (a c0 : Q) {T : Nat} {u : R} (hu : R.Le (R.ofQ (mq (T + 1))) (R.abs u)) :
    R.Le (R.abs (ozR a c0 u)) (R.ofQ (Q.abs c0 * invSucc T)) := by
  have m := oz_mul a c0 u
  have hX := R.abs_nonneg (ozR a c0 u)
  have h1 : R.Le (R.abs u * R.abs (ozR a c0 u)) (R.ofQ (Q.abs c0)) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_respects m))) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_neg_eqv _) (R.abs_mul_eqv _ _))) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) (R.abs_sin_le_one _)) (R.le_of_eqv ?_)
    exact R.eqv_trans (R.mul_respects (R.abs_ofQ_eqv c0) (R.eqv_refl _)) (RE.eqv [] (e1 := .mul (.const (Q.abs c0)) (.const 1))
      (e2 := .const (Q.abs c0)) fun v => by qrc)
  have h2 : R.Le (R.ofQ (mq (T + 1)) * R.abs (ozR a c0 u)) (R.ofQ (Q.abs c0)) := R.le_trans (R.mul_le_mul_nonneg hu hX) h1
  generalize R.abs (ozR a c0 u) = X at hX h2 ⊢
  have e : Q.Eqv (mq (T + 1) * invSucc T) 1 := by
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; iring
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.mul (.const (mq (T + 1))) (.var 0)) (.const (invSucc T)))
    fun v => by simp only [RE.ev]; exact Q.eqv_trans (Q.eqv_symm (Q.eqv_trans (Q.mul_respects (Q.mul_comm _ _) (Q.eqv_refl _))
      (Q.eqv_trans (Q.mul_assoc _ _ _) (Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) e) (qmul1 _))))) (Q.eqv_refl _)))
    (R.le_trans (R.mul_le_mul_nonneg h2 (R.ofQ_le (invSucc_nonneg _))) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))

/-- **Even.** -/
theorem oz_even (a c0 : Q) (u : R) : R.Eqv (ozR a c0 (-u)) (ozR a c0 u) := by
  have e0 : Eqv (ozTh a (-u)) (-ozTh a u) := ⟨RE.eqv [u] (e1 := .add (.mul (.const (a + a)) (.neg (.var 0))) (.neg (.mul (.const 0) (.const 0))))
        (e2 := .neg (.add (.mul (.const (a + a)) (.var 0)) (.neg (.mul (.const 0) (.const 0))))) fun v => by qrc,
      RE.eqv [u] (e1 := .add (.mul (.const (a + a)) (.const 0)) (.mul (.const 0) (.neg (.var 0))))
        (e2 := .neg (.add (.mul (.const (a + a)) (.const 0)) (.mul (.const 0) (.var 0)))) fun v => by qrc⟩
  have hs : ∀ θ θ' : Cx, Eqv θ' (-θ) → Eqv (sncC θ') (sncC θ) := by
    intro θ θ' h
    have a1 : Eqv (rsS5 (cI * θ')) (rsS5 (-(cI * θ))) := rsS5Ent.eF (eqv_trans (mul_respects (eqv_refl _) h)
      (CE.eqv [θ] (e1 := .mul .ci (.neg (.var 0))) (e2 := .neg (.mul .ci (.var 0))) (fun v => by pwcer) (fun v => by pwcer)))
    have a2 : Eqv (rsS5 (-(cI * θ'))) (rsS5 (cI * θ)) := rsS5Ent.eF (eqv_trans (neg_respects (mul_respects (eqv_refl _) h))
      (CE.eqv [θ] (e1 := .neg (.mul .ci (.neg (.var 0)))) (e2 := .mul .ci (.var 0)) (fun v => by pwcer) (fun v => by pwcer)))
    show Eqv (ofR (R.ofQ 1) + ofR (R.ofQ (-invSucc 5)) * (θ' * θ') + θ' * θ' * θ' * θ' * (ofR (R.ofQ (invSucc 1)) *
      (rsS5 (cI * θ') + rsS5 (-(cI * θ'))))) _
    refine eqv_trans (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects h h)))
      (mul_respects (mul_respects (mul_respects (mul_respects h h) h) h) (mul_respects (eqv_refl _) (add_respects a1 a2)))) ?_
    exact CE.eqv [θ, rsS5 (cI * θ), rsS5 (-(cI * θ))]
      (e1 := .add (.add (.const 1) (.mul (.const (-invSucc 5)) (.mul (.neg (.var 0)) (.neg (.var 0)))))
        (.mul (.mul (.mul (.mul (.neg (.var 0)) (.neg (.var 0))) (.neg (.var 0))) (.neg (.var 0)))
          (.mul (.const (invSucc 1)) (.add (.var 2) (.var 1)))))
      (e2 := .add (.add (.const 1) (.mul (.const (-invSucc 5)) (.mul (.var 0) (.var 0))))
        (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.mul (.const (invSucc 1)) (.add (.var 1) (.var 2)))))
      (fun v => by pwcer) (fun v => by pwcer)
  exact (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (hs _ _ e0))).1

theorem oc_mulR (x y : R) : Eqv (ofR (x * y)) (ofR x * ofR y) :=
  ⟨RE.eqv [x, y] (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
      fun v => by qrc,
   RE.eqv [x, y] (e1 := .const 0) (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) fun v => by qrc⟩

theorem sncC_resp {θ θ' : Cx} (h : Eqv θ θ') : Eqv (sncC θ) (sncC θ') := by
  have a1 : Eqv (rsS5 (cI * θ)) (rsS5 (cI * θ')) := rsS5Ent.eF (mul_respects (eqv_refl _) h)
  have a2 : Eqv (rsS5 (-(cI * θ))) (rsS5 (-(cI * θ'))) := rsS5Ent.eF (neg_respects (mul_respects (eqv_refl _) h))
  exact add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects h h)))
    (mul_respects (mul_respects (mul_respects (mul_respects h h) h) h) (mul_respects (eqv_refl _) (add_respects a1 a2)))

/-- The constant of the near-zero bound: `2·B₅`. -/
abbrev ocB : Nat := 2 * (1 * Cbd 1 + 2)

/-- **Near zero**: `|ozR(u) − (−2ac₀ + c₀(2a)³u²/6)| ≤ |2ac₀|·2B₅·(2au)⁴` for `|2au| ≤ 1`. -/
theorem oz_near (a c0 : Q) {u : R} (hx : R.Le (R.abs (R.ofQ (a + a) * u)) (R.ofQ (mq 1))) :
    R.Le (R.abs (ozR a c0 u + -(R.ofQ (-(a + a) * c0) + R.ofQ (c0 * (a + a) * (a + a) * (a + a) * invSucc 5) * (u * u))))
      (R.ofQ (Q.abs (c0 * (a + a)) * mq ocB) * ((R.ofQ (a + a) * u) * (R.ofQ (a + a) * u) * (R.ofQ (a + a) * u) *
        (R.ofQ (a + a) * u))) := by
  generalize hX : R.ofQ (a + a) * u = x at hx
  have ht : Eqv (ozTh a u) (ofR x) := hX ▸ oz_th_re a u
  -- `‖iθ‖ ≤ 1`
  have hw : R.Le (norm (cI * ofR x)) (R.ofQ (mq 1)) := by
    show R.Le (R.abs (R.ofQ 0 * x + -(R.ofQ 1 * R.ofQ 0)) + R.abs (R.ofQ 0 * R.ofQ 0 + R.ofQ 1 * x)) _
    refine R.le_trans (R.le_of_eqv (R.add_respects (R.eqv_trans (R.abs_respects (RE.eqv [x] (e1 := .add (.mul (.const 0) (.var 0))
      (.neg (.mul (.const 1) (.const 0)))) (e2 := .const 0) fun v => by qrc)) (R.abs_ofQ_eqv 0))
      (R.abs_respects (RE.eqv [x] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (e2 := .var 0) fun v => by qrc)))) ?_
    exact R.le_trans (R.le_of_eqv (RE.eqv [R.abs x] (e1 := .add (.const (Q.abs 0)) (.var 0)) (e2 := .var 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, show (Q.abs 0).num = 0 from rfl,
        show (Q.abs 0).den = 1 from rfl]; push_cast; iring)) hx
  have b1 := rsS5_bd hw
  have b2 := rsS5_bd (R.le_trans (R.le_of_eqv (norm_neg _)) hw)
  generalize hZ : ofR (R.ofQ (invSucc 1)) * (rsS5 (cI * ofR x) + rsS5 (-(cI * ofR x))) = Z
  have hZb : R.Le (norm Z) (R.ofQ (mq ocB)) := by
    rw [← hZ]
    refine R.le_trans (bd_mul (spq_bd _) (bd_add b1 b2)) (R.ofQ_le (mq_le_of ?_))
    show 1 * (1 * Cbd 1 + 2 + (1 * Cbd 1 + 2)) ≤ 2 * (1 * Cbd 1 + 2); omega
  have hZr : R.Le (R.abs Z.re) (R.ofQ (mq ocB)) := R.le_trans (abs_re_le Z) hZb
  have hs : Eqv (sncC (ozTh a u)) (ofR (R.ofQ 1) + ofR (R.ofQ (-invSucc 5)) * (ofR x * ofR x) + ofR (x * x * x * x) * Z) := by
    refine eqv_trans (sncC_resp ht) ?_
    show Eqv (ofR (R.ofQ 1) + ofR (R.ofQ (-invSucc 5)) * (ofR x * ofR x) + ofR x * ofR x * ofR x * ofR x *
      (ofR (R.ofQ (invSucc 1)) * (rsS5 (cI * ofR x) + rsS5 (-(cI * ofR x))))) _
    rw [hZ]
    refine add_respects (eqv_refl _) (mul_respects (eqv_symm (eqv_trans (oc_mulR _ _) (mul_respects (eqv_trans (oc_mulR _ _)
      (mul_respects (oc_mulR _ _) (eqv_refl _))) (eqv_refl _)))) (eqv_refl _))
  have hre : R.Eqv (sncC (ozTh a u)).re (R.ofQ 1 + R.ofQ (-invSucc 5) * (x * x) + x * x * x * x * Z.re) := by
    refine R.eqv_trans hs.1 ?_
    exact RE.eqv [x, Z.re, Z.im] (e1 := .add (.add (.const 1) (.add (.mul (.const (-invSucc 5)) (.add (.mul (.var 0) (.var 0))
        (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 0)))))))
        (.add (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
      (e2 := .add (.add (.const 1) (.mul (.const (-invSucc 5)) (.mul (.var 0) (.var 0))))
        (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 1))) fun v => by qrc
  have r1 : R.Eqv (ozR a c0 u) (R.ofQ c0 * (R.ofQ (-(a + a)) * (sncC (ozTh a u)).re)) :=
    RE.eqv [(sncC (ozTh a u)).re, (sncC (ozTh a u)).im]
      (e1 := .add (.mul (.const c0) (.add (.mul (.const (-(a + a))) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
        (.neg (.mul (.const 0) (.add (.mul (.const (-(a + a))) (.var 1)) (.mul (.const 0) (.var 0))))))
      (e2 := .mul (.const c0) (.mul (.const (-(a + a))) (.var 0))) fun v => by qrc
  have hu2 : R.Eqv (x * x) (R.ofQ ((a + a) * (a + a)) * (u * u)) := by
    rw [← hX]; exact RE.eqv [u] (e1 := .mul (.mul (.const (a + a)) (.var 0)) (.mul (.const (a + a)) (.var 0)))
      (e2 := .mul (.const ((a + a) * (a + a))) (.mul (.var 0) (.var 0))) fun v => by qrc
  have hdiff : R.Eqv (ozR a c0 u + -(R.ofQ (-(a + a) * c0) + R.ofQ (c0 * (a + a) * (a + a) * (a + a) * invSucc 5) * (u * u)))
      (R.ofQ (-(c0 * (a + a))) * (x * x * x * x * Z.re)) := by
    refine R.eqv_trans (R.add_respects (R.eqv_trans r1 (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) hre)))
      (R.eqv_refl _)) ?_
    have hq : R.Eqv (R.ofQ (c0 * (a + a) * (a + a) * (a + a) * invSucc 5) * (u * u))
        (R.ofQ (c0 * (a + a) * invSucc 5) * (R.ofQ ((a + a) * (a + a)) * (u * u))) :=
      RE.eqv [u] (e1 := .mul (.const (c0 * (a + a) * (a + a) * (a + a) * invSucc 5)) (.mul (.var 0) (.var 0)))
        (e2 := .mul (.const (c0 * (a + a) * invSucc 5)) (.mul (.const ((a + a) * (a + a))) (.mul (.var 0) (.var 0)))) fun v => by qrc
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.add_respects (R.eqv_refl _)
      (R.eqv_trans hq (R.mul_respects (R.eqv_refl _) (R.eqv_symm hu2)))))) ?_
    exact RE.eqv [x, Z.re] (e1 := .add (.mul (.const c0) (.mul (.const (-(a + a))) (.add (.add (.const 1)
        (.mul (.const (-invSucc 5)) (.mul (.var 0) (.var 0)))) (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 1)))))
        (.neg (.add (.const (-(a + a) * c0)) (.mul (.const (c0 * (a + a) * invSucc 5)) (.mul (.var 0) (.var 0))))))
      (e2 := .mul (.const (-(c0 * (a + a)))) (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 1))) fun v => by qrc
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects hdiff) (R.abs_mul_eqv _ _))) ?_
  have x4 : R.Le (R.ofQ 0) (x * x * x * x) :=
    R.le_trans (R.mul_nonneg (R.mul_self_nonneg x) (R.mul_self_nonneg x)) (R.le_of_eqv (RE.eqv [x]
      (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))
      fun v => by qrc))
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.abs_ofQ_eqv _) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.abs_of_nonneg x4) (R.eqv_refl _))))) ?_
  have qa : Q.Eqv (Q.abs (-(c0 * (a + a)))) (Q.abs (c0 * (a + a))) := Q.abs_neg _
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.abs_nonneg _)) (R.mul_le_mul_left' x4 hZr)) (R.le_of_eqv ?_)
  exact RE.eqv [x * x * x * x] (e1 := .mul (.const (Q.abs (-(c0 * (a + a))))) (.mul (.var 0) (.const (mq ocB))))
    (e2 := .mul (.const (Q.abs (c0 * (a + a)) * mq ocB)) (.var 0)) fun v => by
      simp only [RE.ev]; exact Q.eqv_trans (Q.mul_respects qa (Q.eqv_refl _)) (by unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring)

end Cx


end TDLean.Constructive
