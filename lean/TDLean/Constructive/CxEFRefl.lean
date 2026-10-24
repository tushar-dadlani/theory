/-
  TDLean.Constructive.CxEFRefl -- **EF6a: `|ζ(s)|` from `|ζ(1 − s)|` across the critical strip**.

  `ξ(s) = s(s−1)/2·π^{−s/2}Γ(s/2)ζ(s)` on `Re s > 0` (`Cx.Xi_strip`, `w = s/2`) and `ξ(1 − s) = ξ(s)` (`Cx.Xi_symm`).
  Cancelling the common factor `2w(w − ½)`: **`π^{−w}Γ(w)ζ(2w) = π^{−w′}Γ(w′)ζ(2w′)`**, `w′ = ½ − w`
  (`Cx.refl_eqv`). With `|π^{−w}|² ≤ 1` (`Re w ≥ 0`), `|π^{−w′}|² ≥ E₁^{−8}`, an explicit bound for `Γ` from its
  two series (`Cx.Gam_le`) and a lower bound for `|Γ(w′)|` at every height (`Cx.gam_low_all`), this turns a lower bound for `|ζ(1 − s)|` into one for
  `|ζ(s)|` (`Cx.refl_low`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGamRatio

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem efcl_alg (X A I : Cx) : Eqv (I * (X * A)) (X * I * A) :=
  ⟨RE.eqv [(I).re, (I).im, (X).re, (X).im, (A).re, (A).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
      (e2 := (.add (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))) (.var 4)) (.neg (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.var 5)))))
      fun v => by qr2,
   RE.eqv [(I).re, (I).im, (X).re, (X).im, (A).re, (A).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))) (.var 5)) (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.var 4))))
      fun v => by qr2⟩

theorem efas3_alg (C W V A : Cx) : Eqv (C * (W * V) * A) (C * (W * (V * A))) :=
  ⟨RE.eqv [(C).re, (C).im, (W).re, (W).im, (V).re, (V).im, (A).re, (A).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.var 7)))))
      (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))))
      fun v => by qr2,
   RE.eqv [(C).re, (C).im, (W).re, (W).im, (V).re, (V).im, (A).re, (A).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.var 7)) (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.var 6))))
      (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))))
      fun v => by qr2⟩


/-- An explicit bound for `Γ`, from its two series. -/
abbrev GamB (j S : Nat) : Nat :=
  (4 * fact (S + 2) + 4 * fact (S + 2) * (0 + 1) + 2) + (24 * (j + 1) * (j + 1) + 24 * (j + 1) * (j + 1) * (0 + 1) + 2)

theorem Gam_le {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) :
    R.Le (norm (Gam j S s hs hS)) (R.ofQ (mq (GamB j S))) :=
  bd_add (dlim_norm_le (gR_bound hS)) (dlim_norm_le (gL_bound hs))

/-- `|π^{−w}|² ≤ 1` for `Re w ≥ 0`. -/
theorem exp_lpi_up {w : Cx} (h0 : R.Le (R.ofQ 0) w.re) : R.Le (normSq (exp (-(w * ofR R.lpi)))) (R.ofQ 1) := by
  refine R.le_of_eqv_of_le (normSq_exp _) (R.le_trans (R.exp_mono ?_) (R.le_of_eqv R.exp_zero))
  have hp : R.Le (R.ofQ 0) (w.re * R.lpi) := R.mul_nonneg h0 R.lpi_nonneg
  have e : R.Eqv ((-(w * ofR R.lpi)).re + (-(w * ofR R.lpi)).re) (-(w.re * R.lpi) + -(w.re * R.lpi)) :=
    RE.eqv [w.re, w.im, R.lpi] (e1 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
        (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))))
      (e2 := .add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 0) (.var 2)))) fun v => by qrpr
  refine R.le_of_eqv_of_le e (R.le_trans (R.add_le_add (R.neg_le_neg hp) (R.neg_le_neg hp)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.neg (.const 0)) (.neg (.const 0))) (e2 := .const 0) fun v => by qrpr; decide

theorem cancel_ap {X A B : Cx} (a : Apart0 X) (h : Eqv (X * A) (X * B)) : Eqv A B := by
  have k : ∀ Y, Eqv (inv X a * (X * Y)) Y := fun Y =>
    eqv_trans (efcl_alg X Y (inv X a)) (eqv_trans (mul_respects (mul_inv X a) (eqv_refl Y)) (efone_alg Y))
  exact eqv_trans (eqv_symm (k A)) (eqv_trans (mul_respects (eqv_refl _) h) (k B))

def two_ap : Apart0 (ofR (R.ofQ 2)) :=
  ⟨0, R.le_of_eqv_of_le (R.eqv_refl _) (R.le_trans (R.ofQ_le (by unfold invSucc Q.Le; decide))
    (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide)))))))⟩

/-- **The reflection identity**: `π^{−w}Γ(w)ζ(2w) = π^{−w′}Γ(w′)ζ(2w′)`, `w′ = ½ − w`. -/
theorem refl_eqv {j S k j' S' k' : Nat} {w : Cx} (hw : FD j S k w) (hw' : FD j' S' k' (hf + -w)) :
    Eqv ((exp (-(w * ofR R.lpi)) * Gam j S w (FD_gd hw).1 (FD_gd hw).2) *
        zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)
      ((exp (-((hf + -w) * ofR R.lpi)) * Gam j' S' (hf + -w) (FD_gd hw').1 (FD_gd hw').2) *
        zetaC j' (S' + S') ((hf + -w) + (hf + -w)) (FD_cdom hw').1.1 (FD_cdom hw').1.2 ⟨k', (FD_cdom hw').2⟩) := by
  have x1 := Xi_strip hw
  have x2 := Xi_strip hw'
  have hP : Eqv (ofR (R.ofQ 2) * ((hf + -w) * ((hf + -w) + -hf))) (ofR (R.ofQ 2) * (w * (w + -hf))) :=
    mul_respects (eqv_refl _) (xi_sym_alg w)
  have e : Eqv ((ofR (R.ofQ 2) * (w * (w + -hf))) * ((exp (-(w * ofR R.lpi)) * Gam j S w (FD_gd hw).1 (FD_gd hw).2) *
        zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩))
      ((ofR (R.ofQ 2) * (w * (w + -hf))) * ((exp (-((hf + -w) * ofR R.lpi)) * Gam j' S' (hf + -w) (FD_gd hw').1 (FD_gd hw').2) *
        zetaC j' (S' + S') ((hf + -w) + (hf + -w)) (FD_cdom hw').1.1 (FD_cdom hw').1.2 ⟨k', (FD_cdom hw').2⟩)) :=
    eqv_trans (eqv_symm x1) (eqv_trans (eqv_symm (Xi_symm w)) (eqv_trans x2 (mul_respects hP (eqv_refl _))))
  generalize (exp (-(w * ofR R.lpi)) * Gam j S w (FD_gd hw).1 (FD_gd hw).2) *
      zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩ = A at e ⊢
  generalize (exp (-((hf + -w) * ofR R.lpi)) * Gam j' S' (hf + -w) (FD_gd hw').1 (FD_gd hw').2) *
      zetaC j' (S' + S') ((hf + -w) + (hf + -w)) (FD_cdom hw').1.1 (FD_cdom hw').1.2 ⟨k', (FD_cdom hw').2⟩ = B at e ⊢
  have e2 := eqv_trans (eqv_symm (efas3_alg _ _ _ A)) (eqv_trans e (efas3_alg _ _ _ B))
  exact cancel_ap ⟨k, hw.2.2⟩ (cancel_ap ⟨j, FD_apart0 hw⟩ (cancel_ap two_ap e2))

theorem rf_dbl_alg (s : Cx) : Eqv (hf * s + hf * s) (s) :=
  ⟨RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))))
      (e2 := (.var 0))
      fun v => by qrpr,
   RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))) (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))))
      (e2 := (.var 1))
      fun v => by qrpr⟩

theorem rf_ref_alg (s : Cx) : Eqv ((hf + -(hf * s)) + (hf + -(hf * s))) (ofR (R.ofQ 1) + -s) :=
  ⟨RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.const (invSucc 1)) (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))) (.add (.const (invSucc 1)) (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))))))
      (e2 := (.add (.const 1) (.neg (.var 0))))
      fun v => by qrpr,
   RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.const 0) (.neg (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))))) (.add (.const 0) (.neg (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))))))
      (e2 := (.add (.const 0) (.neg (.var 1))))
      fun v => by qrpr⟩

theorem rf_wsub_alg (s : Cx) : Eqv (hf * s + -hf) (hf * (s + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.const (invSucc 1)))))
      (e2 := (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const 0)))))))
      fun v => by qrpr,
   RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.const 0))))
      (e2 := (.add (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 0) (.neg (.const 1))))))
      fun v => by qrpr⟩

theorem rf_wp_alg (s : Cx) : Eqv (hf + -(hf * s)) (hf * (ofR (R.ofQ 1) + -s)) :=
  ⟨RE.eqv [(s).re, (s).im]
      (e1 := (.add (.const (invSucc 1)) (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))))
      (e2 := (.add (.mul (.const (invSucc 1)) (.add (.const 1) (.neg (.var 0)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.var 1)))))))
      fun v => by qrpr,
   RE.eqv [(s).re, (s).im]
      (e1 := (.add (.const 0) (.neg (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))))))
      (e2 := (.add (.mul (.const (invSucc 1)) (.add (.const 0) (.neg (.var 1)))) (.mul (.const 0) (.add (.const 1) (.neg (.var 0))))))
      fun v => by qrpr⟩

theorem rf_wpsub_alg (s : Cx) : Eqv ((hf + -(hf * s)) + -hf) (hf * (-s)) :=
  ⟨RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.const (invSucc 1)) (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))) (.neg (.const (invSucc 1)))))
      (e2 := (.add (.mul (.const (invSucc 1)) (.neg (.var 0))) (.neg (.mul (.const 0) (.neg (.var 1))))))
      fun v => by qrpr,
   RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.const 0) (.neg (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))))) (.neg (.const 0))))
      (e2 := (.add (.mul (.const (invSucc 1)) (.neg (.var 1))) (.mul (.const 0) (.neg (.var 0)))))
      fun v => by qrpr⟩


/-- `‖½z‖ ≥ Y` from `|Im z| ≥ 2Y`. -/
theorem half_im_ge {z : Cx} {Y : Nat} (h : R.Le (R.ofQ (mq (2 * Y))) (R.abs z.im)) :
    R.Le (R.ofQ (mq Y)) (norm (hf * z)) := by
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (invSucc_nonneg 1)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR_mul _ z)
    (R.mul_respects (R.abs_of_nonneg h0) (R.eqv_refl _)))))
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' h0 (R.le_trans h (abs_im_le z)))
  exact RE.eqv [] (e1 := .const (mq Y)) (e2 := .mul (.const (invSucc 1)) (.const (mq (2 * Y)))) fun v => by qrpr

theorem abs_im_sub1 (s : Cx) : R.Eqv (R.abs (s + -ofR (R.ofQ 1)).im) (R.abs s.im) :=
  R.abs_respects (RE.eqv [s.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrpr)

theorem abs_im_one_sub (s : Cx) : R.Eqv (R.abs (ofR (R.ofQ 1) + -s).im) (R.abs s.im) :=
  R.eqv_trans (R.abs_respects (RE.eqv [s.im] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
    fun v => by qrpr)) (R.abs_neg_eqv _)

/-- The constant of `Cx.refl_low`. -/
abbrev RC (j S c : Nat) : Nat :=
  GamB (2 * j + 1) S * GamB (2 * j + 1) S * (E1 ^ (8 * 1) * (GLA (S + 1) + 1) * (2 * ((c + 1) * (c + 1)))) - 1

theorem refl_key {G G' E E' Z Z' Ga Gb : R} (GR : R.Le (G * Gb) (G' * Ga))
    (eN : R.Eqv ((E * G) * Z) ((E' * G') * Z')) (hE' : R.Le (R.ofQ 0) E') (hZ' : R.Le (R.ofQ 0) Z') :
    R.Le (G * ((E' * Gb) * Z')) (G * ((E * Ga) * Z)) := by
  refine R.le_of_eqv_of_le (RE.eqv [G, E', Gb, Z']
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) fun v => by qrpr)
    (R.le_trans (R.mul_le_mul_nonneg GR (R.mul_nonneg hE' hZ')) ?_)
  refine R.le_of_eqv (R.eqv_trans (RE.eqv [G', Ga, E', Z']
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.var 1) (.mul (.mul (.var 2) (.var 0)) (.var 3))) fun v => by qrpr)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm eN)) ?_))
  exact RE.eqv [Ga, E, G, Z]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.var 2) (.mul (.mul (.var 1) (.var 0)) (.var 3))) fun v => by qrpr

/-- **The constant of the sharp reflection**: independent of the height (`S₀ ≥ 2` only bounds the real points
`Re(s/2)`, `Re((1−s)/2)`; it is kept a variable so that no astronomically large closed constant is ever formed). -/
abbrev RCs (j S0 c : Nat) : Nat :=
  GamB (2 * j + 1) S0 * GamB (2 * j + 1) S0 * (E1 ^ (8 * 1) * (GLA S0 + 1) * (2 * ((c + 1) * (c + 1)))) - 1

/-- **`|ζ(s)|` from `|ζ(1 − s)|`** for `1/(j+1) ≤ Re s ≤ 1/2`, `|Im s| ≥ 4`, `‖s‖ ≤ S`. -/
theorem refl_low {j S c : Nat} {s : Cx} (hj : R.Le (R.ofQ (invSucc j)) s.re) (hh : R.Le s.re (R.ofQ (invSucc 1)))
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hY : R.Le (R.ofQ (mq (2 * 2))) (R.abs s.im))
    (hz : ∀ {j' S' : Nat} (u : Cx), Eqv u (ofR (R.ofQ 1) + -s) → ∀ (hs : ZStrip j' u)
      (hS : R.Le (norm u) (R.ofQ (mq S'))) (a : Apart u (ofR (R.ofQ 1))),
        R.Le (R.ofQ (invSucc c)) (norm (zetaC j' S' u hs hS a)))
    {j' S' : Nat} (hs : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))) (a : Apart s (ofR (R.ofQ 1))) :
    R.Le (R.ofQ (invSucc (RC j S c))) (norm (zetaC j' S' s hs hS' a)) := by
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (invSucc_nonneg 1)
  have hs0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (invSucc_nonneg j)) hj
  have ewr : R.Eqv (hf * s).re (R.ofQ (invSucc 1) * s.re) :=
    RE.eqv [s.re, s.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qrpr
  have ew'r : R.Eqv (hf + -(hf * s)).re (R.ofQ (invSucc 1) + -(R.ofQ (invSucc 1) * s.re)) :=
    RE.eqv [s.re, s.im] (e1 := .add (.const (invSucc 1)) (.neg (.add (.mul (.const (invSucc 1)) (.var 0))
        (.neg (.mul (.const 0) (.var 1))))))
      (e2 := .add (.const (invSucc 1)) (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun v => by qrpr
  -- `w = s/2`
  have hw1 : ZStrip (2 * j + 1) (hf * s) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * j + 1)))
      (e2 := .mul (.const (invSucc 1)) (.const (invSucc j))) fun v => by qrpr))
      (R.le_trans (R.mul_le_mul_left' h0 hj) (R.le_of_eqv (R.eqv_symm ewr)))
  have hw2 : R.Le (norm (hf * s)) (R.ofQ (mq S)) := by
    have h := R.le_trans (R.le_trans (norm_mul_le _ _) (rmul_le2 norm_hf_le hS (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg s))) (R.le_of_eqv (mq_mul 1 S))
    rwa [Nat.one_mul] at h
  have hZ1 : Q.Le (invSucc 0) (mq 2) := by unfold Q.Le invSucc mq ofInt; decide
  have hw3 : R.Le (R.ofQ (invSucc 0)) (norm (hf * s + -hf)) :=
    R.le_trans (R.ofQ_le hZ1) (R.le_of_le_of_eqv (half_im_ge (z := s + -ofR (R.ofQ 1)) (R.le_trans hY (R.le_of_eqv (R.eqv_symm (abs_im_sub1 s)))))
      (norm_respects (eqv_symm (rf_wsub_alg s))))
  have hw : FD (2 * j + 1) S 0 (hf * s) := ⟨hw1, hw2, hw3⟩
  -- `w' = 1/2 − w`
  have hw'1 : ZStrip 3 (hf + -(hf * s)) := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm ew'r))
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_le_mul_left' h0 hh)))
    exact RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 1)) (.neg (.mul (.const (invSucc 1))
      (.const (invSucc 1))))) fun v => by qrpr; decide
  have hw'2 : R.Le (norm (hf + -(hf * s))) (R.ofQ (mq (S + 1))) := by
    have h := R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add norm_hf_le (R.le_of_eqv_of_le (norm_neg _) hw2))
      (R.le_of_eqv (mq_addR 1 S)))
    rwa [Nat.add_comm] at h
  have hw'3 : R.Le (R.ofQ (invSucc 0)) (norm ((hf + -(hf * s)) + -hf)) :=
    R.le_trans (R.ofQ_le hZ1) (R.le_of_le_of_eqv (half_im_ge (z := -s) (R.le_trans hY (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv _)))))
      (norm_respects (eqv_symm (rf_wpsub_alg s))))
  have hw' : FD 3 (S + 1) 0 (hf + -(hf * s)) := ⟨hw'1, hw'2, hw'3⟩
  have hK' : R.Le (hf + -(hf * s)).re (R.ofQ (mq 1)) := by
    refine R.le_trans (R.le_of_eqv ew'r) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg
      (R.mul_le_mul_left' h0 hs0))) (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (show Q.Le (invSucc 1) (mq 1) by unfold Q.Le invSucc mq ofInt; decide))))
    exact RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.mul (.const (invSucc 1)) (.const 0))))
      (e2 := .const (invSucc 1)) fun v => by qrpr; decide
  -- the four factors
  have e := refl_eqv hw hw'
  have hE := exp_lpi_up (R.le_trans (R.ofQ_le (invSucc_nonneg _)) hw1)
  have hE' := exp_lpi_low (K := 1) (R.le_trans (R.ofQ_le (invSucc_nonneg _)) hw'1) hK'
  have hG := Gam_le (FD_gd hw).1 (FD_gd hw).2
  have hG' := gam_low_all hw'1 hw'2
  have hz' := hz ((hf + -(hf * s)) + (hf + -(hf * s))) (rf_ref_alg s) (FD_cdom hw').1.1 (FD_cdom hw').1.2
    ⟨0, (FD_cdom hw').2⟩
  have eZ : Eqv (zetaC (2 * j + 1) (S + S) (hf * s + hf * s) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨0, (FD_cdom hw).2⟩)
      (zetaC j' S' s hs hS' a) := zetaC_eqv2 (rf_dbl_alg s) _ _ _ _ _ _
  refine R.le_of_le_of_eqv ?_ (norm_respects eZ)
  generalize zetaC (2 * j + 1) (S + S) (hf * s + hf * s) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨0, (FD_cdom hw).2⟩ = Z at e ⊢
  generalize zetaC 3 ((S + 1) + (S + 1)) ((hf + -(hf * s)) + (hf + -(hf * s))) (FD_cdom hw').1.1 (FD_cdom hw').1.2
    ⟨0, (FD_cdom hw').2⟩ = Z' at e hz'
  generalize Gam (2 * j + 1) S (hf * s) (FD_gd hw).1 (FD_gd hw).2 = Γ at e hG
  generalize Gam 3 (S + 1) (hf + -(hf * s)) (FD_gd hw').1 (FD_gd hw').2 = Γ' at e hG'
  generalize exp (-(hf * s * ofR R.lpi)) = E at e hE
  generalize exp (-((hf + -(hf * s)) * ofR R.lpi)) = E' at e hE'
  have hGB : 1 ≤ GamB (2 * j + 1) S := by unfold GamB; omega
  unfold RC
  generalize GamB (2 * j + 1) S = B at hG hGB ⊢
  have i0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := h0
  have ic : R.Le (R.ofQ 0) (R.ofQ (invSucc c)) := R.ofQ_le (invSucc_nonneg c)
  have nZ' : R.Le (R.ofQ (invSucc 1) * (R.ofQ (invSucc c) * R.ofQ (invSucc c))) (normSq Z') :=
    R.le_trans (R.mul_le_mul_left' i0 (rmul_le2 hz' hz' (norm_nonneg Z') ic)) (normSq_ge_half Z')
  have inner := rmul_le2 hE' hG' (normSq_nonneg' E') (R.ofQ_le (invSucc_nonneg _))
  have low := rmul_le2 inner nZ' (R.mul_nonneg (normSq_nonneg' E') (normSq_nonneg' Γ'))
    (R.mul_nonneg i0 (R.mul_nonneg ic ic))
  have up : R.Le ((normSq E * normSq Γ) * normSq Z) ((R.ofQ 1 * (R.ofQ (mq B) * R.ofQ (mq B))) * normSq Z) :=
    R.mul_le_mul_nonneg (rmul_le2 hE (normSq_le_of_norm hG) (R.ofQ_le (by unfold Q.Le; decide)) (normSq_nonneg' Γ))
      (normSq_nonneg' Z)
  have eN : R.Eqv ((normSq E * normSq Γ) * normSq Z) ((normSq E' * normSq Γ') * normSq Z') :=
    R.eqv_trans (R.eqv_symm (R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_mul _ _) (R.eqv_refl _))))
      (R.eqv_trans (normSq_respects e) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_mul _ _) (R.eqv_refl _))))
  have hA : 1 ≤ E1 ^ (8 * 1) := Nat.pow_pos E1_pos
  have hB : 1 ≤ GLA (S + 1) + 1 := Nat.succ_pos _
  have hP : 1 ≤ E1 ^ (8 * 1) * (GLA (S + 1) + 1) * (2 * ((c + 1) * (c + 1))) :=
    Nat.mul_pos (Nat.mul_pos hA hB) (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  have hB1 : 1 ≤ B * B := Nat.mul_pos hGB hGB
  have hx := xinv4_eqv (c := c) hA hB
  rw [Nat.add_sub_cancel] at hx
  have h1 : R.Le (R.ofQ (invSucc (E1 ^ (8 * 1) * (GLA (S + 1) + 1) * (2 * ((c + 1) * (c + 1))) - 1)))
      (R.ofQ (mq (B * B)) * normSq Z) := by
    refine R.le_trans (R.le_of_eqv hx) (R.le_trans (R.le_of_eqv ?_) (R.le_trans low
      (R.le_trans (R.le_of_eqv (R.eqv_symm eN)) (R.le_trans up (R.le_of_eqv ?_)))))
    · exact RE.eqv [(R.ofQ (invSucc (E1 ^ (8 * 1) - 1)) * R.ofQ (invSucc (GLA (S + 1)))) *
        (R.ofQ (invSucc 1) * (R.ofQ (invSucc c) * R.ofQ (invSucc c)))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
        fun v => by qringc
    · exact RE.eqv [normSq Z] (e1 := .mul (.mul (.const 1) (.mul (.const (mq B)) (.const (mq B)))) (.var 0))
        (e2 := .mul (.const (mq (B * B))) (.var 0)) fun v => by qringc
  exact norm_ge_of_normSq (inv_div hB1 hP h1)

theorem R.le_cancel {c : Nat} {X P Q : R} (hX : R.Le (R.ofQ (invSucc c)) X) (h : R.Le (X * Q) (X * P)) :
    R.Le Q P := by
  have hm := R.mul_invC hX
  have hi : R.Le (R.ofQ 0) (R.invC c X) := R.inv_nonneg _ _
  have e : ∀ Y : R, R.Eqv Y (R.invC c X * (X * Y)) := fun Y =>
    R.eqv_trans (RE.eqv [Y] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrpr)
      (R.eqv_trans (R.mul_respects (R.eqv_symm hm) (R.eqv_refl _)) (RE.eqv [X, R.invC c X, Y]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qrpr))
  exact R.le_of_eqv_of_le (e Q) (R.le_of_le_of_eqv (R.mul_le_mul_left' hi h) (R.eqv_symm (e P)))

theorem rmul_assoc (a b c : R) : R.Eqv (a * (b * c)) ((a * b) * c) :=
  RE.eqv [a, b, c] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    fun v => by qrpr

theorem norm_ofR_nn {x : R} {K : Nat} (h0 : R.Le (R.ofQ 0) x) (h1 : R.Le x (R.ofQ (mq K))) :
    R.Le (norm (ofR x)) (R.ofQ (mq K)) :=
  R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_of_nonneg h0)) (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))))
    (R.le_of_eqv_of_le (RE.eqv [x] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrpr) h1)

theorem re_le_add1 {w : Cx} (h : R.Le (R.ofQ 0) w.re) : R.Le w.re (w + ofR (R.ofQ 1)).re :=
  R.le_of_eqv_of_le (RE.eqv [w.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrpr)
    (R.add_le_add (R.le_refl _) (R.ofQ_le (by decide)))

theorem one_le_add1 {w : Cx} (h : R.Le (R.ofQ 0) w.re) : R.Le (R.ofQ 1) (w + ofR (R.ofQ 1)).re :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const 1)) fun v => by qrpr; decide)
    (R.add_le_add h (R.le_refl _))

theorem refl_sharp {j S c : Nat} (S0 : Nat) (hS0 : 2 ≤ S0) {s : Cx} (hj : R.Le (R.ofQ (invSucc j)) s.re) (hh : R.Le s.re (R.ofQ (invSucc 1)))
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hY : R.Le (R.ofQ (mq (2 * 2))) (R.abs s.im))
    (hz : ∀ {j' S' : Nat} (u : Cx), Eqv u (ofR (R.ofQ 1) + -s) → ∀ (hs : ZStrip j' u)
      (hS : R.Le (norm u) (R.ofQ (mq S'))) (a : Apart u (ofR (R.ofQ 1))),
        R.Le (R.ofQ (invSucc c)) (norm (zetaC j' S' u hs hS a)))
    {j' S' : Nat} (hs : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))) (a : Apart s (ofR (R.ofQ 1))) :
    R.Le (R.ofQ (invSucc (RCs j S0 c))) (norm (zetaC j' S' s hs hS' a)) := by
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (invSucc_nonneg 1)
  have hs0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (invSucc_nonneg j)) hj
  have ewr : R.Eqv (hf * s).re (R.ofQ (invSucc 1) * s.re) :=
    RE.eqv [s.re, s.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qrpr
  have ew'r : R.Eqv (hf + -(hf * s)).re (R.ofQ (invSucc 1) + -(R.ofQ (invSucc 1) * s.re)) :=
    RE.eqv [s.re, s.im] (e1 := .add (.const (invSucc 1)) (.neg (.add (.mul (.const (invSucc 1)) (.var 0))
        (.neg (.mul (.const 0) (.var 1))))))
      (e2 := .add (.const (invSucc 1)) (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun v => by qrpr
  -- `w = s/2`
  have hw1 : ZStrip (2 * j + 1) (hf * s) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * j + 1)))
      (e2 := .mul (.const (invSucc 1)) (.const (invSucc j))) fun v => by qrpr))
      (R.le_trans (R.mul_le_mul_left' h0 hj) (R.le_of_eqv (R.eqv_symm ewr)))
  have hw2 : R.Le (norm (hf * s)) (R.ofQ (mq S)) := by
    have h := R.le_trans (R.le_trans (norm_mul_le _ _) (rmul_le2 norm_hf_le hS (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg s))) (R.le_of_eqv (mq_mul 1 S))
    rwa [Nat.one_mul] at h
  have hZ1 : Q.Le (invSucc 0) (mq 2) := by unfold Q.Le invSucc mq ofInt; decide
  have hw3 : R.Le (R.ofQ (invSucc 0)) (norm (hf * s + -hf)) :=
    R.le_trans (R.ofQ_le hZ1) (R.le_of_le_of_eqv (half_im_ge (z := s + -ofR (R.ofQ 1)) (R.le_trans hY (R.le_of_eqv (R.eqv_symm (abs_im_sub1 s)))))
      (norm_respects (eqv_symm (rf_wsub_alg s))))
  have hw : FD (2 * j + 1) S 0 (hf * s) := ⟨hw1, hw2, hw3⟩
  -- `w' = 1/2 − w`
  have hw'1 : ZStrip 3 (hf + -(hf * s)) := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm ew'r))
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_le_mul_left' h0 hh)))
    exact RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 1)) (.neg (.mul (.const (invSucc 1))
      (.const (invSucc 1))))) fun v => by qrpr; decide
  have hw'2 : R.Le (norm (hf + -(hf * s))) (R.ofQ (mq (S + 1))) := by
    have h := R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add norm_hf_le (R.le_of_eqv_of_le (norm_neg _) hw2))
      (R.le_of_eqv (mq_addR 1 S)))
    rwa [Nat.add_comm] at h
  have hw'3 : R.Le (R.ofQ (invSucc 0)) (norm ((hf + -(hf * s)) + -hf)) :=
    R.le_trans (R.ofQ_le hZ1) (R.le_of_le_of_eqv (half_im_ge (z := -s) (R.le_trans hY (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv _)))))
      (norm_respects (eqv_symm (rf_wpsub_alg s))))
  have hw' : FD 3 (S + 1) 0 (hf + -(hf * s)) := ⟨hw'1, hw'2, hw'3⟩
  have hK' : R.Le (hf + -(hf * s)).re (R.ofQ (mq 1)) := by
    refine R.le_trans (R.le_of_eqv ew'r) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg
      (R.mul_le_mul_left' h0 hs0))) (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (show Q.Le (invSucc 1) (mq 1) by unfold Q.Le invSucc mq ofInt; decide))))
    exact RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.mul (.const (invSucc 1)) (.const 0))))
      (e2 := .const (invSucc 1)) fun v => by qrpr; decide
  -- the Γ ratio along the horizontal line
  have hu1 : R.Le (hf * s).re (R.ofQ (invSucc 3)) :=
    R.le_of_eqv_of_le ewr (R.le_trans (R.mul_le_mul_left' h0 hh) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (invSucc 1)) (.const (invSucc 1))) (e2 := .const (invSucc 3)) fun v => by qrpr; decide)))
  have hu0 : R.Le (R.ofQ 0) (hf * s).re :=
    R.le_of_le_of_eqv (R.mul_nonneg h0 hs0) (R.eqv_symm ewr)
  have hv0 : R.Le (R.ofQ 0) (hf + -(hf * s)).re := R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hw'1
  have hab : R.Le (hf * s).re (hf + -(hf * s)).re := R.le_trans hu1 hw'1
  have him : R.Eqv ((hf + -(hf * s)).im * (hf + -(hf * s)).im) ((hf * s).im * (hf * s).im) :=
    RE.eqv [(hf * s).im] (e1 := .mul (.add (.const 0) (.neg (.var 0))) (.add (.const 0) (.neg (.var 0))))
      (e2 := .mul (.var 0) (.var 0)) fun v => by qrpr
  have hS01 : 1 ≤ S0 := Nat.le_trans (Nat.le_succ 1) hS0
  have hSu : R.Le (norm (hf * s)) (R.ofQ (mq (S + S0))) := R.le_trans hw2 (mq_cast_le (Nat.le_add_right S S0))
  have hSv : R.Le (norm (hf + -(hf * s))) (R.ofQ (mq (S + S0))) :=
    R.le_trans hw'2 (mq_cast_le (Nat.add_le_add_left hS01 S))
  have hSur : R.Le (norm (ofR (hf * s).re)) (R.ofQ (mq S0)) :=
    norm_ofR_nn hu0 (R.le_trans hu1 (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide)) (mq_cast_le hS01)))
  have hSvr : R.Le (norm (ofR (hf + -(hf * s)).re)) (R.ofQ (mq S0)) :=
    norm_ofR_nn hv0 (R.le_trans hK' (mq_cast_le hS01))
  have hSur' : R.Le (norm (ofR (hf * s).re)) (R.ofQ (mq (S + S0))) := R.le_trans hSur (mq_cast_le (Nat.le_add_left S0 S))
  have hSvr' : R.Le (norm (ofR (hf + -(hf * s)).re)) (R.ofQ (mq (S + S0))) :=
    R.le_trans hSvr (mq_cast_le (Nat.le_add_left S0 S))
  have GR := gam_hratio (j := j) (S := S + S0) (u := hf * s) (v := hf + -(hf * s)) hw1 (R.le_trans hw1 hab) hw1
    (R.le_trans hw1 hab) hSu hSv hSur' hSvr' hab him
  have eG1 := normSq_respects (Gam_resp (eqv_refl (hf * s)) hw1 hSu (FD_gd hw).1 (FD_gd hw).2)
  have eG2 := normSq_respects (Gam_resp (eqv_refl (hf + -(hf * s))) (R.le_trans hw1 hab) hSv (FD_gd hw').1 (FD_gd hw').2)
  have hGb : R.Le (R.ofQ (invSucc (GLA S0))) (normSq (Gam (2 * j + 1) (S + S0) (ofR (hf + -(hf * s)).re)
      (R.le_trans hw1 hab) hSvr')) :=
    R.le_of_le_of_eqv (gam_low_all (S := S0) (w := ofR (hf + -(hf * s)).re) hw'1 hSvr)
      (normSq_respects (Gam_resp (s := ofR (hf + -(hf * s)).re) (s' := ofR (hf + -(hf * s)).re) (eqv_refl _) _ _ _ _))
  have hGa : R.Le (normSq (Gam (2 * j + 1) (S + S0) (ofR (hf * s).re) hw1 hSur'))
      (R.ofQ (mq (GamB (2 * j + 1) S0)) * R.ofQ (mq (GamB (2 * j + 1) S0))) :=
    normSq_le_of_norm (R.le_of_eqv_of_le (norm_respects (Gam_resp (s := ofR (hf * s).re) (s' := ofR (hf * s).re)
      (eqv_refl _) _ _ hw1 hSur)) (Gam_le (j := 2 * j + 1) (S := S0) (s := ofR (hf * s).re) hw1 hSur))
  -- `|w|²|Γ(w)|² = |Γ(w+1)|²` is bounded below
  have hs1 : ZStrip (2 * j + 1) (hf * s + ofR (R.ofQ 1)) := R.le_trans hw1 (re_le_add1 hu0)
  have hS1 : R.Le (norm (hf * s + ofR (R.ofQ 1))) (R.ofQ (mq (S + 1))) := by
    have h := R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hw2 norm_one_le) (R.le_of_eqv (mq_addR S 1)))
    exact h
  have hd3 : R.Le (R.ofQ (invSucc 3)) (hf * s + ofR (R.ofQ 1)).re :=
    R.le_trans (R.ofQ_le (show Q.Le (invSucc 3) 1 by unfold Q.Le invSucc; decide)) (one_le_add1 hu0)
  have hX : R.Le (R.ofQ (invSucc (GLA (S + 1)))) (normSq (hf * s) * normSq (Gam (2 * j + 1) S (hf * s) (FD_gd hw).1 (FD_gd hw).2)) :=
    R.le_of_le_of_eqv (gam_low_all hd3 hS1) (R.eqv_trans (normSq_respects (eqv_trans (Gam_resp (eqv_refl _) hd3 hS1 hs1 hS1)
      (Gam_succ (FD_gd hw).1 (FD_gd hw).2 hs1 hS1))) (normSq_mul _ _))
  -- the reflection
  have e := refl_eqv hw hw'
  have hE := exp_lpi_up (R.le_trans (R.ofQ_le (invSucc_nonneg _)) hw1)
  have hE' := exp_lpi_low (K := 1) (R.le_trans (R.ofQ_le (invSucc_nonneg _)) hw'1) hK'
  have hz' := hz ((hf + -(hf * s)) + (hf + -(hf * s))) (rf_ref_alg s) (FD_cdom hw').1.1 (FD_cdom hw').1.2
    ⟨0, (FD_cdom hw').2⟩
  have eZ : Eqv (zetaC (2 * j + 1) (S + S) (hf * s + hf * s) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨0, (FD_cdom hw).2⟩)
      (zetaC j' S' s hs hS' a) := zetaC_eqv2 (rf_dbl_alg s) _ _ _ _ _ _
  refine R.le_of_le_of_eqv ?_ (norm_respects eZ)
  generalize zetaC (2 * j + 1) (S + S) (hf * s + hf * s) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨0, (FD_cdom hw).2⟩ = Z at e ⊢
  generalize zetaC 3 ((S + 1) + (S + 1)) ((hf + -(hf * s)) + (hf + -(hf * s))) (FD_cdom hw').1.1 (FD_cdom hw').1.2
    ⟨0, (FD_cdom hw').2⟩ = Z' at e hz'
  generalize Gam (2 * j + 1) (S + S0) (ofR (hf + -(hf * s)).re) (R.le_trans hw1 hab) hSvr' = Gb at GR hGb
  generalize Gam (2 * j + 1) (S + S0) (ofR (hf * s).re) hw1 hSur' = Ga at GR hGa
  generalize Gam (2 * j + 1) (S + S0) (hf * s) hw1 hSu = Γ1 at GR eG1
  generalize Gam (2 * j + 1) (S + S0) (hf + -(hf * s)) (R.le_trans hw1 hab) hSv = Γ2 at GR eG2
  generalize Gam (2 * j + 1) S (hf * s) (FD_gd hw).1 (FD_gd hw).2 = Γ at e eG1 hX
  generalize Gam 3 (S + 1) (hf + -(hf * s)) (FD_gd hw').1 (FD_gd hw').2 = Γ' at e eG2
  generalize exp (-(hf * s * ofR R.lpi)) = E at e hE
  generalize exp (-((hf + -(hf * s)) * ofR R.lpi)) = E' at e hE'
  have hGB : 1 ≤ GamB (2 * j + 1) S0 := by unfold GamB; omega
  unfold RCs
  generalize GamB (2 * j + 1) S0 = B at hGa hGB ⊢
  have GR' : R.Le (normSq Γ * normSq Gb) (normSq Γ' * normSq Ga) :=
    R.le_of_eqv_of_le (R.mul_respects (R.eqv_symm eG1) (R.eqv_refl _))
      (R.le_of_le_of_eqv GR (R.mul_respects eG2 (R.eqv_refl _)))
  have i0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := h0
  have ic : R.Le (R.ofQ 0) (R.ofQ (invSucc c)) := R.ofQ_le (invSucc_nonneg c)
  have nZ' : R.Le (R.ofQ (invSucc 1) * (R.ofQ (invSucc c) * R.ofQ (invSucc c))) (normSq Z') :=
    R.le_trans (R.mul_le_mul_left' i0 (rmul_le2 hz' hz' (norm_nonneg Z') ic)) (normSq_ge_half Z')
  have eN : R.Eqv ((normSq E * normSq Γ) * normSq Z) ((normSq E' * normSq Γ') * normSq Z') :=
    R.eqv_trans (R.eqv_symm (R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_mul _ _) (R.eqv_refl _))))
      (R.eqv_trans (normSq_respects e) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_mul _ _) (R.eqv_refl _))))
  -- `|Γ|²·Q ≤ |Γ|²·P`, then cancel `|Γ|²` (times `|w|²`)
  have key0 := refl_key GR' eN (normSq_nonneg' E') (normSq_nonneg' Z')
  have key1 := R.mul_le_mul_left' (normSq_nonneg (hf * s)) key0
  have key : R.Le ((normSq E' * normSq Gb) * normSq Z') ((normSq E * normSq Ga) * normSq Z) :=
    R.le_cancel hX (R.le_of_eqv_of_le (R.eqv_symm (rmul_assoc _ _ _)) (R.le_of_le_of_eqv key1 (rmul_assoc _ _ _)))
  have inner := rmul_le2 hE' hGb (normSq_nonneg' E') (R.ofQ_le (invSucc_nonneg _))
  have low := rmul_le2 inner nZ' (R.mul_nonneg (normSq_nonneg' E') (normSq_nonneg' Gb))
    (R.mul_nonneg i0 (R.mul_nonneg ic ic))
  have up : R.Le ((normSq E * normSq Ga) * normSq Z) ((R.ofQ 1 * (R.ofQ (mq B) * R.ofQ (mq B))) * normSq Z) :=
    R.mul_le_mul_nonneg (rmul_le2 hE hGa (R.ofQ_le (by unfold Q.Le; decide)) (normSq_nonneg' Ga))
      (normSq_nonneg' Z)
  have hA : 1 ≤ E1 ^ (8 * 1) := Nat.pow_pos E1_pos
  have hB : 1 ≤ GLA S0 + 1 := Nat.succ_pos _
  have hP : 1 ≤ E1 ^ (8 * 1) * (GLA S0 + 1) * (2 * ((c + 1) * (c + 1))) :=
    Nat.mul_pos (Nat.mul_pos hA hB) (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  have hB1 : 1 ≤ B * B := Nat.mul_pos hGB hGB
  have hx := xinv4_eqv (c := c) hA hB
  rw [Nat.add_sub_cancel] at hx
  have h1 : R.Le (R.ofQ (invSucc (E1 ^ (8 * 1) * (GLA S0 + 1) * (2 * ((c + 1) * (c + 1))) - 1)))
      (R.ofQ (mq (B * B)) * normSq Z) := by
    refine R.le_trans (R.le_of_eqv hx) (R.le_trans (R.le_of_eqv ?_) (R.le_trans low
      (R.le_trans key (R.le_trans up (R.le_of_eqv ?_)))))
    · exact RE.eqv [(R.ofQ (invSucc (E1 ^ (8 * 1) - 1)) * R.ofQ (invSucc (GLA S0))) *
        (R.ofQ (invSucc 1) * (R.ofQ (invSucc c) * R.ofQ (invSucc c)))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
        fun v => by qringc
    · exact RE.eqv [normSq Z] (e1 := .mul (.mul (.const 1) (.mul (.const (mq B)) (.const (mq B)))) (.var 0))
        (e2 := .mul (.const (mq (B * B))) (.var 0)) fun v => by qringc
  exact norm_ge_of_normSq (inv_div hB1 hP h1)

end Cx

end TDLean.Constructive
