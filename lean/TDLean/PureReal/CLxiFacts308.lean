/-
  TDLean.PureReal.CLxiFacts308 -- **H320: two facts about the Stirling logarithm `L = Lxi` of the `Γ`-factor, with no axioms at all** (the parts of `TDLean.Constructive.CxLxiFacts` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave420.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaIBP308
import TDLean.PureReal.CArctanInv308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-! ## `arctan (b/a) + arctan (a/b) = π/2` (from `TDLean.Constructive.LogAgree`) -/

theorem R.arctan_nonneg_on {M : Nat} (hM : 1 ≤ M) {y : R} (hy : R.Le (R.abs y) (R.ofQ (qn M)))
    (h0 : R.Le (R.ofQ 0) y) : R.Le (R.ofQ 0) (R.arctan y) := by
  obtain ⟨ω, hA⟩ := R.arctan_hasDeriv hM
  have c := R.mean_value_cmp (F := R.arctan) (F' := R.atanF) (G := R.arctan) (G' := R.atanF)
    hA hA (fun h => R.arctan_respects h) (fun h => R.arctan_respects h)
    (fun t _ _ => R.le_of_eqv (R.abs_of_nonneg' (R.atanF_nonneg t))) hM (R.abs_zero_le M) hy h0
  have z := R.arctan_zero
  generalize R.arctan y = A at c ⊢
  generalize R.arctan (R.ofQ 0) = A0 at c z
  have k := R.le_trans (R.abs_nonneg _) c
  exact R.le_of_le_of_eqv k (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects z))
    (RE.eqvQ [A] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel)))

theorem R.arctan_nonneg {y : R} (h0 : R.Le (R.ofQ 0) y) : R.Le (R.ofQ 0) (R.arctan y) :=
  R.arctan_nonneg_on (M := R.bound y + 1) (Nat.le_add_left 1 _) (R.abs_le_bound1 y) h0

theorem R.div_nonneg {a b : R} (ha : R.PosBound a) (hb : R.Le (R.ofQ 0) b) :
    R.Le (R.ofQ 0) (b * R.inv a ha) := R.mul_nonneg hb (R.inv_nonneg ha)

/-- The algebra: `u + v − π/2` from `sin u = t cos u`, `sin v = s cos v`, `t s = 1`. -/
theorem R.arctan_add_alg {u v t s : R} (hts : R.Eqv (t * s) (R.ofQ 1))
    (su : R.Eqv (R.sin u) (t * R.cos u)) (sv : R.Eqv (R.sin v) (s * R.cos v))
    (cu : R.Le (R.ofQ 0) (R.cos u)) (cv : R.Le (R.ofQ 0) (R.cos v))
    (t0 : R.Le (R.ofQ 0) t) (s0 : R.Le (R.ofQ 0) s)
    (u0 : R.Le (R.ofQ 0) u) (v0 : R.Le (R.ofQ 0) v)
    (u1 : R.Le (R.abs u) R.piHalf) (v1 : R.Le (R.abs v) R.piHalf) :
    R.Eqv (u + v) R.piHalf := by
  have sd := R.sin_sub (u + v) R.piHalf
  have cd := R.cos_sub (u + v) R.piHalf
  have sa := R.sin_add u v
  have ca := R.cos_add u v
  have e1 : R.Eqv (R.cos u * R.cos v + -((t * R.cos u) * (s * R.cos v)))
      (R.cos u * R.cos v + -(R.cos u * R.cos v * (t * s))) :=
    RE.eqvQ [R.cos u, R.cos v, t, s]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1)))))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))) (by decide +kernel)
  have e2 : R.Eqv (R.cos u * R.cos v + -(R.cos u * R.cos v * R.ofQ 1)) (R.ofQ 0) :=
    RE.eqvQ [R.cos u * R.cos v] (e1 := .add (.var 0) (.neg (.mul (.var 0) (.const 1)))) (e2 := .const 0) (by decide +kernel)
  have c0 : R.Eqv (R.cos (u + v)) (R.ofQ 0) :=
    R.eqv_trans ca (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects su sv)))
      (R.eqv_trans e1 (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) hts))) e2)))
  have e3 : R.Eqv ((t * R.cos u) * R.cos v + R.cos u * (s * R.cos v)) ((R.cos u * R.cos v) * (t + s)) :=
    RE.eqvQ [R.cos u, R.cos v, t, s]
      (e1 := .add (.mul (.mul (.var 2) (.var 0)) (.var 1)) (.mul (.var 0) (.mul (.var 3) (.var 1))))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (by decide +kernel)
  have z00 : R.Eqv (R.ofQ 0) (R.ofQ 0 + R.ofQ 0) :=
    RE.eqvQ [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) (by decide +kernel)
  have s0' : R.Le (R.ofQ 0) (R.sin (u + v)) :=
    R.le_of_le_of_eqv (R.mul_nonneg (R.mul_nonneg cu cv) (R.le_of_eqv_of_le z00 (R.add_le_add t0 s0)))
      (R.eqv_symm (R.eqv_trans sa (R.eqv_trans (R.add_respects (R.mul_respects su (R.eqv_refl _))
        (R.mul_respects (R.eqv_refl _) sv)) e3)))
  have e4 : ∀ S : R, R.Eqv (S * R.ofQ 0 + -(R.ofQ 0 * R.ofQ 1)) (R.ofQ 0) := fun S =>
    RE.eqvQ [S] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.const 0) (.const 1)))) (e2 := .const 0) (by decide +kernel)
  have sd0 : R.Eqv (R.sin (u + v + -R.piHalf)) (R.ofQ 0) :=
    R.eqv_trans sd (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _)
      R.cos_piHalf) (R.neg_respects (R.mul_respects c0 R.sin_piHalf))) (e4 _))
  have e5 : ∀ S : R, R.Eqv (R.ofQ 0 * R.ofQ 0 + S * R.ofQ 1) S := fun S =>
    RE.eqvQ [S] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.var 0) (.const 1))) (e2 := .var 0) (by decide +kernel)
  have cd0 : R.Le (R.ofQ 0) (R.cos (u + v + -R.piHalf)) :=
    R.le_of_le_of_eqv s0' (R.eqv_symm (R.eqv_trans cd (R.eqv_trans (R.add_respects
      (R.mul_respects c0 R.cos_piHalf) (R.mul_respects (R.eqv_refl _) R.sin_piHalf)) (e5 _))))
  have hu := R.le_trans (R.le_abs_self' u) u1
  have hv := R.le_trans (R.le_abs_self' v) v1
  have P2 : R.Le R.piHalf (R.ofQ (qn 2)) := R.le_trans R.piHalf_le_two (R.ofQ_le (by decide))
  generalize R.piHalf = P at hu hv u1 v1 sd0 cd0 P2 ⊢
  have hd : R.Le (R.abs (u + v + -P)) (R.ofQ (qn 4)) := by
    refine R.le_trans (R.abs_le_of_both' (x := u + v + -P) (c := P) ?_ ?_)
      (R.le_trans P2 (R.ofQ_le (by decide)))
    · exact R.le_of_le_of_eqv (R.add_le_add (R.add_le_add hu hv) (R.le_refl _))
        (RE.eqvQ [P] (e1 := .add (.add (.var 0) (.var 0)) (.neg (.var 0))) (e2 := .var 0) (by decide +kernel))
    · refine R.le_of_eqv_of_le (RE.eqvQ [u, v, P] (e1 := .neg (.add (.add (.var 0) (.var 1))
          (.neg (.var 2)))) (e2 := .add (.var 2) (.neg (.add (.var 0) (.var 1)))) (by decide +kernel)) ?_
      refine R.le_trans (R.add_le_add (R.le_refl P) (R.neg_le_neg (R.add_le_add u0 v0)))
        (R.le_of_eqv ?_)
      exact RE.eqvQ [P] (e1 := .add (.var 0) (.neg (.add (.const 0) (.const 0)))) (e2 := .var 0) (by decide +kernel)
  have d0 := R.eqv_zero_of_sin_cos hd sd0 cd0
  exact R.eqv_trans (RE.eqvQ [u + v, P] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (by decide +kernel))
    (R.eqv_trans (R.add_respects d0 (R.eqv_refl _)) (RE.eqvQ [P]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (by decide +kernel)))

/-- **`arctan (b/a) + arctan (a/b) = π/2`** for `a, b > 0`. -/
theorem R.arctan_add_inv {a b : R} (ha : R.PosBound a) (hb : R.PosBound b) :
    R.Eqv (R.arctan (b * R.inv a ha) + R.arctan (a * R.inv b hb)) R.piHalf := by
  have hts : R.Eqv (b * R.inv a ha * (a * R.inv b hb)) (R.ofQ 1) :=
    R.eqv_trans (RE.eqvQ [a, b, R.inv a ha, R.inv b hb]
      (e1 := .mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (by decide +kernel))
      (R.eqv_trans (R.mul_respects (R.mul_inv a ha) (R.mul_inv b hb)) (RE.eqvQ []
        (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) (by decide +kernel)))
  exact R.arctan_add_alg hts (R.sin_arctan _) (R.sin_arctan _)
    (R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) (R.cos_arctan_ge _))
    (R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) (R.cos_arctan_ge _))
    (R.div_nonneg ha hb.nonneg) (R.div_nonneg hb ha.nonneg)
    (R.arctan_nonneg (R.div_nonneg ha hb.nonneg)) (R.arctan_nonneg (R.div_nonneg hb ha.nonneg))
    (R.abs_arctan_le_piHalf _) (R.abs_arctan_le_piHalf _)

/-- **`L₁` is real on the real axis.** -/
theorem Lxi_real_im {j S e' S' : Nat} {w : C} (h1 : LD (2 * j + 1) S w) (h2 : LD e' S' (ofR (R.ofQ 1) * (w + -hf)))
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) (h0 : R.Eqv w.im (R.ofQ 0)) :
    R.Eqv (Lxi (ofR (R.ofQ 1)) w h1 h2 hZ).im (R.ofQ 0) := by
  have z0 : ∀ (x : R) (hx : R.PosBound x) (y : R), R.Eqv y (R.ofQ 0) → R.Eqv (R.arctan (y * R.inv x hx)) (R.ofQ 0) :=
    fun x hx y hy => R.eqv_trans (R.arctan_respects (R.eqv_trans (R.mul_respects hy (R.eqv_refl _))
      (RE.eqvQ [R.inv x hx] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) (by decide +kernel)))) R.arctan_zero
  have i1 : R.Eqv (lgD (2 * j + 1) S w h1).im (R.ofQ 0) := z0 _ _ _ h0
  have i2 : R.Eqv (lgD e' S' (ofR (R.ofQ 1) * (w + -hf)) h2).im (R.ofQ 0) :=
    z0 _ _ _ (R.eqv_trans (RE.eqvQ [w.re, w.im, R.ofQ C.qhalf]
      (e1 := .add (.mul (.const 1) (.add (.var 1) (.neg (.const 0))))
      (.mul (.const 0) (.add (.var 0) (.neg (.var 2)))))
      (e2 := .var 1)
      (by decide +kernel)) h0)
  have i3 : R.Eqv (-(w * ofR R.lpi)).im (R.ofQ 0) :=
    R.eqv_trans (RE.eqvQ [w.re, w.im, R.lpi] (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))))
      (e2 := .neg (.mul (.var 1) (.var 2))) (by decide +kernel)) (R.eqv_trans (R.neg_respects
      (R.eqv_trans (R.mul_respects h0 (R.eqv_refl _)) (RE.eqvQ [R.lpi] (e1 := .mul (.const 0) (.var 0))
      (e2 := .const 0) (by decide +kernel)))) (RE.eqvQ [] (e1 := .neg (.const 0)) (e2 := .const 0)
      (by decide +kernel)))
  have i4 := phk0_im_real h1.1 h0
  have i5 : R.Eqv (rhoS w h1.1 hZ).im (R.ofQ 0) := dLim_im_zero (rk_dbound h1.1 hZ) fun n => rk_im_real h1.1 h0 n
  show R.Eqv ((((lgD (2 * j + 1) S w h1).im + (lgD e' S' (ofR (R.ofQ 1) * (w + -hf)) h2).im) +
    (-(w * ofR R.lpi)).im) + ((phk w h1.1 0).im + (rhoS w h1.1 hZ).im)) (R.ofQ 0)
  exact R.eqv_trans (R.add_respects (R.add_respects (R.add_respects i1 i2) i3) (R.add_respects i4 i5))
    (RE.eqvQ [] (e1 := .add (.add (.add (.const 0) (.const 0)) (.const 0)) (.add (.const 0) (.const 0)))
      (e2 := .const 0) (by decide +kernel))

/-- **The two branches differ by `π/2`**: `Im L₁(w) = Im L_{−i}(w) + π/2` for `Re w > ½`, `Im w > 0`. -/
theorem Lxi_rot_im {j S e' S' e'' S'' : Nat} {w : C} (h1 : LD (2 * j + 1) S w)
    (h2 : LD e' S' (ofR (R.ofQ 1) * (w + -hf))) (h2' : LD e'' S'' (-I * (w + -hf)))
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) {kT : Nat} (him : R.Le (R.ofQ (invSucc kT)) w.im) :
    R.Eqv (Lxi (ofR (R.ofQ 1)) w h1 h2 hZ).im ((Lxi (-I) w h1 h2' hZ).im + R.piHalf) := by
  have pa : R.PosBound (w + -hf).re := R.posBound_of_ge e' (R.le_trans h2.1 (R.le_of_eqv (RE.eqvQ
    [(w + -hf).re, (w + -hf).im] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .var 0) (by decide +kernel))))
  have pb : R.PosBound (w + -hf).im := R.posBound_of_ge kT (R.le_trans him (R.le_of_eqv (RE.eqvQ [w.im]
    (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) (by decide +kernel))))
  have hrot := R.arctan_add_inv pa pb
  have i2 : R.Eqv (lgD e' S' (ofR (R.ofQ 1) * (w + -hf)) h2).im
      (R.arctan ((w + -hf).im * R.inv (w + -hf).re pa)) :=
    R.arctan_respects (R.mul_respects (RE.eqvQ [(w + -hf).re, (w + -hf).im]
      (e1 := .add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (e2 := .var 1) (by decide +kernel))
      (R.inv_resp _ _ (RE.eqvQ [(w + -hf).re, (w + -hf).im]
        (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (e2 := .var 0) (by decide +kernel))))
  have e_im : R.Eqv (-I * (w + -hf)).im (-(w + -hf).re) :=
    RE.eqvQ [(w + -hf).re, (w + -hf).im] (e1 := .add (.mul (.neg (.const 0)) (.var 1)) (.mul (.neg (.const 1)) (.var 0)))
      (e2 := .neg (.var 0)) (by decide +kernel)
  have e_re : R.Eqv (-I * (w + -hf)).re (w + -hf).im :=
    RE.eqvQ [(w + -hf).re, (w + -hf).im]
      (e1 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1)))) (e2 := .var 1)
      (by decide +kernel)
  have i2' : R.Eqv (lgD e'' S'' (-I * (w + -hf)) h2').im
      (-R.arctan ((w + -hf).re * R.inv (w + -hf).im pb)) :=
    R.eqv_trans (R.arctan_respects (R.mul_respects e_im (R.inv_resp _ pb e_re)))
      (R.eqv_trans (R.arctan_respects (RE.eqvQ [(w + -hf).re, R.inv (w + -hf).im pb]
        (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1))) (by decide +kernel)))
        (R.arctan_neg (Nat.succ_pos _) (R.abs_le_bound1 _)))
  show R.Eqv ((((lgD (2 * j + 1) S w h1).im + (lgD e' S' (ofR (R.ofQ 1) * (w + -hf)) h2).im) +
      (-(w * ofR R.lpi)).im) + (Sx w h1.1 hZ).im)
    (((((lgD (2 * j + 1) S w h1).im + (lgD e'' S'' (-I * (w + -hf)) h2').im) +
      (-(w * ofR R.lpi)).im) + (Sx w h1.1 hZ).im) + R.piHalf)
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _) i2) (R.eqv_refl _)) (R.eqv_refl _)) ?_
  refine R.eqv_symm (R.eqv_trans (R.add_respects (R.add_respects (R.add_respects
    (R.add_respects (R.eqv_refl _) i2') (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_refl _)) ?_)
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.eqv_symm hrot)) ?_
  exact RE.eqvQ [(lgD (2 * j + 1) S w h1).im, R.arctan ((w + -hf).re * R.inv (w + -hf).im pb),
      (-(w * ofR R.lpi)).im, (Sx w h1.1 hZ).im, R.arctan ((w + -hf).im * R.inv (w + -hf).re pa)]
    (e1 := .add (.add (.add (.add (.var 0) (.neg (.var 1))) (.var 2)) (.var 3)) (.add (.var 4) (.var 1)))
    (e2 := .add (.add (.add (.var 0) (.var 4)) (.var 2)) (.var 3)) (by decide +kernel)

end C

end TDLean.PureReal
