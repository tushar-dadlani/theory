/-
  TDLean.Constructive.CxZetaArg -- **Backlund's bound for `ζ`**, the local data.

  * derivatives depending on the membership proof make functions Lipschitz at small scales and uniformly
    continuous (`Cx.deriv_lip_dep`, `Cx.deriv_ucF_dep`);
  * the sharper approximation `‖F − ηq‖ ≤ 2c_R + η (4m+4)^{−N}` (`Cx.poly_approx2`);
  * **`ζ` on a small rectangle** at the centre of a box: the clamped `ζ` with its derivative as `HoloR`
    (`Cx.zetaHolo`), `ζ'` uniformly continuous from the bound on `ζ''` (`Cx.Sdd_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBacklund

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Derivatives depending on the proof -/

theorem deriv_lip_dep {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {F : Cx → Cx}
    {G : (z : Cx) → D z → Cx} {ω : Nat → Nat} {B : Nat} (hF : HasDerivOnD D (fun z _ => F z) G ω)
    (hB : ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq B)))
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {a b : Cx} (ha : D a) (hb : D b)
    (hab : R.Le (norm (a + -b)) (R.ofQ (invSucc (ω 0)))) :
    R.Le (norm (F a + -F b)) (R.ofQ (mq (B + 1)) * norm (a + -b)) := by
  have hsh := shift_eqv a b
  have rem := hF 0 b (a + -b) hb (hDe hsh ha) hab
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (hFe hsh) (eqv_refl _))
    (diff_alg' _ _ (G b hb) (a + -b)))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      rem (norm_mul_le_of (hB b hb))) (R.le_of_eqv ?_)))
  exact RE.eqv [norm (a + -b)] (e1 := .add (.mul (.const (invSucc 0)) (.var 0))
    (.mul (.const (mq B)) (.var 0))) (e2 := .mul (.const (mq (B + 1))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; push_cast; ring

theorem deriv_ucF_dep {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {F : Cx → Cx}
    {G : (z : Cx) → D z → Cx} {ω : Nat → Nat} {B : Nat} (hF : HasDerivOnD D (fun z _ => F z) G ω)
    (hB : ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq B)))
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) :
    ∀ k z w, D z → D w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ω 0 + (B + 1) * (k + 1)))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)) := fun _ _ _ hz hw hzw =>
  R.le_trans (deriv_lip_dep hDe hF hB hFe hz hw (R.le_trans hzw (R.ofQ_le (invSucc_anti
    (Nat.le_add_right _ _))))) (small_mul (R.le_trans hzw (R.ofQ_le (invSucc_anti
      (Nat.le_add_left _ _)))))

theorem D8_respects (z0 : Cx) (m : Nat) {a b : Cx} (h : Eqv a b) (ha : D8 z0 m a) : D8 z0 m b :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm h) (eqv_refl _))) ha

/-! ## The sharper approximation -/

theorem eta_pow_bd {u : Cx} {m K N : Nat} (hu : R.Le (norm u) (R.ofQ (invSucc (4 * m + 3)))) :
    R.Le (norm (ofR (R.ofQ (invSucc K)) * pow u N)) (R.ofQ (invSucc K * Q.qpw (invSucc (4 * m + 3)) N)) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_of_eqv (R.eqv_trans (norm_ofR _)
    (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg K))))) (R.le_trans (norm_pow_le_pw _ N)
      (R.le_trans (R.pw_mono (norm_nonneg _) hu N) (R.le_of_eqv (pw_ofQ _ N)))) (R.ofQ_le (invSucc_nonneg K))
      (norm_nonneg _)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))

theorem approx_combine {A T E : Cx} {X Y : R} (hT : R.Le (norm (A + -T)) X) (hE : R.Le (norm E) Y) :
    R.Le (norm (A + -(T + E))) (X + Y) :=
  R.le_trans (R.le_of_eqv (norm_respects (pa3 _ _ _))) (R.le_trans (norm_add_le _ _)
    (R.add_le_add hT (R.le_trans (R.le_of_eqv (norm_neg _)) hE)))

/-- **`‖F(z) − η q(z − z₀)‖ ≤ 2 c_R + η (4m+4)^{−N}`.** -/
theorem poly_approx2 {m : Nat} {z0 z : Cx}
    (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) {F F' : Cx → Cx}
    {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
    (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS))) (K N : Nat) :
    R.Le (norm (F z + -(ofR (R.ofQ (invSucc K)) * peval (mpoly (tcoef hFuc hFB) K N) (z + -z0))))
      (R.ofQ (cR m BS N + cR m BS N) + R.ofQ (invSucc K * Q.qpw (invSucc (4 * m + 3)) N)) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (peval_mpoly _ K N _))))
    (approx_combine (taylor_rep hz4 hF hFe hF'e hBF hBF' hFuc hFB N) (eta_pow_bd hz4))

/-! ## `ζ` on a small rectangle -/

/-- The half-length `d = 1/(16m+16)` of a piece. -/
abbrev pd (m : Nat) : Q := invSucc (2 * (8 * m + 7) + 1)

theorem pd_pos (m : Nat) : Q.Lt 0 (pd m) := by
  unfold Q.Lt pd invSucc; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega

/-- The piece rectangle `[x₀ − d, x₀ + d] × [y₀, y₀ + d]`. -/
abbrev zrect (x0 y0 : Q) (m : Nat) : Rct :=
  ⟨x0 + -pd m, x0 + pd m, y0, y0 + pd m, Q.sq_lt x0 (2 * (8 * m + 7) + 1), Q.lt_add_of_pos (pd_pos m)⟩

theorem zrect_D8 {x0 y0 : Q} {m : Nat} {z : Cx} (hz : (zrect x0 y0 m).In z) : D8 (ctr x0 y0) m z := by
  have hd := Q.le_of_lt (pd_pos m)
  have hre : R.Le (R.abs (z.re + -R.ofQ x0)) (R.ofQ (pd m)) := R.abs_le_of_both
    (R.le_trans (R.add_le_add hz.1.2 (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (x0 + pd m)) (.neg (.const x0)))
      (e2 := .const (pd m)) fun v => by qringc)))
    (R.le_trans (R.le_of_eqv (RE.eqv [z.re] (e1 := .neg (.add (.var 0) (.neg (.const x0)))) (e2 := .add (.const x0) (.neg (.var 0)))
      fun v => by qringc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hz.1.1)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const x0) (.neg (.const (x0 + -pd m)))) (e2 := .const (pd m)) fun v => by qringc))))
  have him : R.Le (R.abs (z.im + -R.ofQ y0)) (R.ofQ (pd m)) := R.abs_le_of_both
    (R.le_trans (R.add_le_add hz.2.2 (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (y0 + pd m)) (.neg (.const y0)))
      (e2 := .const (pd m)) fun v => by qringc)))
    (R.le_trans (R.le_of_eqv (RE.eqv [z.im] (e1 := .neg (.add (.var 0) (.neg (.const y0)))) (e2 := .add (.const y0) (.neg (.var 0)))
      fun v => by qringc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hz.2.1)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const y0) (.neg (.const y0))) (e2 := .const 0) fun v => by qringc)) (R.ofQ_le hd))))
  change R.Le (R.abs (z.re + -R.ofQ x0) + R.abs (z.im + -R.ofQ y0)) _
  exact R.le_trans (R.add_le_add hre him) (R.le_of_eqv (R.eqv_trans (RE.eqv [] (e1 := .add (.const (pd m)) (.const (pd m)))
    (e2 := .const (pd m + pd m)) fun _ => Q.eqv_refl _) (R.ofQ_eqv (invSucc_double (8 * m + 7)))))

theorem D8_DS' {z0 : Cx} {m : Nat} {z : Cx} (h : D8 z0 m z) : DS z0 m z :=
  R.le_trans h (R.ofQ_le (by unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega))

theorem D8_hz4 {z0 : Cx} {m : Nat} {z : Cx} (h : D8 z0 m z) : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3))) :=
  R.le_trans h (R.ofQ_le (invSucc_anti (by omega)))

section ZP
variable {j S k : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w)
  (hbox : ∀ s, Box x0 y0 w s → CDom j S k s) {m : Nat} (hDB : Q.Le (mq 4 * rho m) w)

include hDB in
theorem zeta_uF : UCS (zrect x0 y0 m).In (zT hw hbox)
    (fun n => (fun n => zpC j S k * (n + 1) + (4 * j + 3)) 0 + (2 * (k + 1) * (2 * (k + 1)) + etaDB j S + 1) * (n + 1)) :=
  fun n z z' hz hz' h => zT_uc hw hbox hDB n z z' (D8_DS' (zrect_D8 hz)) (D8_DS' (zrect_D8 hz')) h

include hDB in
theorem zeta_uF' : UCS (zrect x0 y0 m).In (zTD hw hbox)
    (fun n => (fun n => dC (2 * ((2 * (k + 1) + etaB j S) * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (n + 1)) 0 +
      (BSdd j S k m + 1) * (n + 1)) :=
  fun n z z' hz hz' h => deriv_ucF_dep (D8_respects _ m) (zetaCD_holo hw hbox hDB) (fun s hs => Sdd_bd hw hbox hDB s hs)
    (fun h => zTD_resp hw hbox h) n z z' (zrect_D8 hz) (zrect_D8 hz') h

include hDB in
theorem zeta_der : HasDerivOnD (zrect x0 y0 m).In (fun z _ => zT hw hbox z) (fun z _ => zTD hw hbox z)
    (fun n => zpC j S k * (n + 1) + (4 * j + 3)) :=
  fun n z h hz hzh hh => zT_hasDeriv hw hbox hDB n z h (D8_DB (zrect_D8 hz)) (D8_DB (zrect_D8 hzh)) hh

/-- **`ζ` on the piece rectangle** as `HoloR`. -/
def zetaHolo : HoloR (zrect x0 y0 m) (zT hw hbox) (zTD hw hbox) where
  ωd := fun n => zpC j S k * (n + 1) + (4 * j + 3)
  ωF := fun n => (fun n => zpC j S k * (n + 1) + (4 * j + 3)) 0 + (2 * (k + 1) * (2 * (k + 1)) + etaDB j S + 1) * (n + 1)
  ωF' := fun n => (fun n => dC (2 * ((2 * (k + 1) + etaB j S) * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (n + 1)) 0 +
      (BSdd j S k m + 1) * (n + 1)
  B := 2 * (k + 1) + etaB j S
  B' := 2 * (k + 1) * (2 * (k + 1)) + etaDB j S
  der := zeta_der hw hbox hDB
  uF := zeta_uF hw hbox hDB
  uF' := zeta_uF' hw hbox hDB
  bF := fun z _ => zT_bd hw hbox z
  bF' := fun z _ => zTD_bd hw hbox z
  eF := fun h => zT_resp hw hbox h
  eF' := fun h => zTD_resp hw hbox h

end ZP

end Cx

end TDLean.Constructive
