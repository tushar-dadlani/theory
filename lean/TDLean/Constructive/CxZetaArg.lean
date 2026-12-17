/-
  TDLean.Constructive.CxZetaArg -- **Backlund's bound for `ζ`**, the local data.

  * derivatives depending on the membership proof make functions Lipschitz at small scales and uniformly
    continuous (`Cx.deriv_lip_dep`, `Cx.deriv_ucF_dep`);
  * the sharper approximation `‖F − ηq‖ ≤ 2c_R + η (4m+4)^{−N}` (`Cx.poly_approx2`);
  * **`ζ` on a small rectangle** at the centre of a box: the clamped `ζ` with its derivative as `HoloR`
    (`Cx.zetaHolo`), `ζ'` uniformly continuous from the bound on `ζ''` (`Cx.Sdd_bd`);
  * exact powers `(1/(a+1))ᴺ = 1/(a+1)ᴺ` and the degree `N = log₂(A(2D+2)) + 1` meeting the error budget
    (`Cx.z_budget`);
  * **Backlund's bound for `ζ`**: for `T ≥ 2`, each of the `192` pieces `[xᵢ − 1/256, xᵢ + 1/256] + iT` of
    `[1/2, 2] + iT` (`Cx.xc`, `Cx.xc_adj`, `Cx.xc_ends`) on which `|ζ| ≥ 1/(c+1)` carries a change of argument at
    most `(L + 2) π`, `L = log₂(A(2D+2)) = O(log T + log c)` (`Cx.backlund_piece`, via `Cx.zeta_piece`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBacklund
import TDLean.Core.Ring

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
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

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

/-! ## Exact powers of `1/(a+1)` -/

theorem Q_qpw_inv (a : Nat) : ∀ N, (Q.qpw (invSucc a) N).num = 1 ∧ (Q.qpw (invSucc a) N).den = (a + 1) ^ N
  | 0 => ⟨rfl, rfl⟩
  | N + 1 => by
    have ih := Q_qpw_inv a N
    show (Q.qpw (invSucc a) N * invSucc a).num = 1 ∧ (Q.qpw (invSucc a) N * invSucc a).den = (a + 1) ^ (N + 1)
    rw [mul_num, mul_den, ih.1, ih.2]; exact ⟨rfl, by rw [Nat.pow_succ]; rfl⟩

theorem qpw_invE (a : Nat) : ∀ N, (qpw (invSucc a) N).num = 1 ∧ (qpw (invSucc a) N).den = (a + 1) ^ N
  | 0 => ⟨rfl, rfl⟩
  | N + 1 => by
    have ih := qpw_invE a N
    show (qpw (invSucc a) N * invSucc a).num = 1 ∧ (qpw (invSucc a) N * invSucc a).den = (a + 1) ^ (N + 1)
    rw [mul_num, mul_den, ih.1, ih.2]; exact ⟨rfl, by rw [Nat.pow_succ]; rfl⟩

theorem Q_qpw_inv_le {a N L : Nat} (h : L + 1 ≤ (a + 1) ^ N) : Q.Le (Q.qpw (invSucc a) N) (invSucc L) := by
  have e := Q_qpw_inv a N
  unfold Q.Le; rw [e.1, e.2]; unfold invSucc; simp only
  have := Int.ofNat_le.2 h; push_cast at this ⊢; omega

theorem qpw_invE_le {a N L : Nat} (h : L + 1 ≤ (a + 1) ^ N) : Q.Le (qpw (invSucc a) N) (invSucc L) := by
  have e := qpw_invE a N
  unfold Q.Le; rw [e.1, e.2]; unfold invSucc; simp only
  have := Int.ofNat_le.2 h; push_cast at this ⊢; omega

/-! ## The degree -/

/-- The constant `A = 2B · 2(2m+2) · 16` of the Taylor remainder. -/
abbrev zAc (m BS : Nat) : Nat := 2 * BS * (2 * (2 * m + 1 + 1)) * 16
/-- The degree `log₂(A (2D+2)) + 1` -- logarithmic in the bounds. -/
abbrev zDeg (m BS D : Nat) : Nat := Nat.log2 (zAc m BS * (2 * D + 1 + 1)) + 1

theorem zDeg_spec (m BS D : Nat) : zAc m BS * (2 * D + 1 + 1) + 1 ≤ 2 ^ zDeg m BS D := Nat.lt_log2_self

/-- **The error budget**: `2 c_R + (4m+4)^{−N} ≤ 1/(D+1)` at the degree `zDeg`. -/
theorem z_budget (m BS D : Nat) (hBS : 1 ≤ BS) :
    Q.Le (cR m BS (zDeg m BS D) + cR m BS (zDeg m BS D) + invSucc 0 * Q.qpw (invSucc (4 * m + 3)) (zDeg m BS D))
      (invSucc D) := by
  have hs := zDeg_spec m BS D
  have hA : 1 ≤ zAc m BS := by
    unfold zAc
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have h1 : Q.Le (cR m BS (zDeg m BS D) + cR m BS (zDeg m BS D)) (invSucc (2 * D + 1)) := by
    have hq := qpw_invE_le (a := 1) (L := zAc m BS * (2 * D + 1 + 1)) (N := zDeg m BS D) hs
    refine R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (cR m BS (zDeg m BS D) + cR m BS (zDeg m BS D)))
      (e2 := .mul (.const (mq (zAc m BS))) (.const (qpw (invSucc 1) (zDeg m BS D)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv cR zAc mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]
        first | iring | (push_cast; iring))) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le hq)) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (mq (zAc m BS))) (.const (invSucc (zAc m BS * (2 * D + 1 + 1)))))
          (e2 := .const (ofInt ((zAc m BS : Nat) : Int) * invSucc (zAc m BS * (2 * D + 1 + 1)))) fun _ => Q.eqv_refl _))
          (R.ofQ_le (ofInt_mul_invSucc_le (by omega))))))
  have h2 : Q.Le (invSucc 0 * Q.qpw (invSucc (4 * m + 3)) (zDeg m BS D)) (invSucc (2 * D + 1)) := by
    have hp : 2 ^ zDeg m BS D ≤ (4 * m + 3 + 1) ^ zDeg m BS D := Nat.pow_le_pow_left (by omega) _
    have hL : 2 * D + 1 + 1 ≤ zAc m BS * (2 * D + 1 + 1) := Nat.le_mul_of_pos_left _ hA
    have hq := Q_qpw_inv_le (a := 4 * m + 3) (L := 2 * D + 1) (N := zDeg m BS D) (by omega)
    exact Q.le_of_eqv_of_le (Q.eqv_symm (show Q.Eqv (invSucc 0 * Q.qpw (invSucc (4 * m + 3)) (zDeg m BS D))
      (Q.qpw (invSucc (4 * m + 3)) (zDeg m BS D)) by unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; iring)) hq
  exact Q.le_trans (Q.add_le_add h1 h2) (Q.le_of_eqv_of_le (Q.eqv_symm (invSucc_double D)) (Q.le_refl _))

/-! ## One piece of the segment, for `ζ` -/

/-- The polynomial bound of `ζ` on the box. -/
abbrev zBS (N0 : Nat) : Nat := 2 * (N0 + 1) + 4 * (N0 + 2) + 1
/-- The approximation precision `1/(8(c+1))`. -/
abbrev zDc (c : Nat) : Nat := 2 * ((0 + 1) * (2 * (2 * c + 1 + 1)))
/-- The degree of the piece polynomial, minus one: `log₂(A(2D+2))`. -/
abbrev zLg (m N0 c : Nat) : Nat := Nat.log2 (zAc m (zBS N0) * (2 * zDc c + 1 + 1))

section ZP2
variable {j S k : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → CDom j S k s)
  (him : ∀ s, Box x0 y0 w s → R.Le (R.ofQ 1) (R.abs s.im)) {m : Nat} (hDB : Q.Le (mq 4 * rho m) w)
  {N0 : Nat} (hN : S ≤ N0) (hNK : (2 * Kb1 S * (j + 1) + 1) ^ (j + 1) ≤ N0 + 1)

/-- The monic Taylor polynomial of `ζ` at the box centre, of degree `zLg + 1`. -/
def zq (c : Nat) : List Cx :=
  mpoly (tcoef (zT_uc hw hbox hDB) (fun w _ => zT_poly_bd hw hbox him hN hNK w)) 0 (zDeg m (zBS N0) (zDc c))

include him hN hNK in
/-- **One piece of Backlund's bound for `ζ`**: if `|ζ| ≥ 1/(c+1)` along the piece side, the argument of
  `ζ` changes there by at most `(log₂(A(2D+2)) + 2) π`. -/
theorem zeta_piece {M c : Nat} (hM : (zrect x0 y0 m).Bd M) (hM1 : 1 ≤ M)
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (zT hw hbox (hp y0 (x0 + -pd m) (x0 + pd m) t)))) :
    R.Le (R.abs (intI _ (sideU (zetaHolo hw hbox hDB) hlow M).2 hM.x1 hM.x2).im)
      (R.ofQ (mq (zLg m N0 c + 2)) * (R.piHalf + R.piHalf)) := by
  have hql := mpoly_length (tcoef (zT_uc hw hbox hDB) (fun w _ => zT_poly_bd hw hbox him hN hNK w)) 0 (zDeg m (zBS N0) (zDc c))
  have hlen : (pshift (zq hw hbox him hDB hN hNK c) (-ctr x0 y0)).length = zLg m N0 c + 2 := by
    rw [pshift_length]; exact hql
  have hlead : Eqv (pcoef (pshift (zq hw hbox him hDB hN hNK c) (-ctr x0 y0)) (zLg m N0 c + 1)) (ofR (R.ofQ 1)) :=
    eqv_trans (pshift_lead _ _ (zLg m N0 c + 1) hql) (mpoly_lead _ _ _)
  refine piece_arg (zetaHolo hw hbox hDB) hM hM1 hlow hlen hlead (K := 0) fun t => ?_
  have hx := zrect_D8 (hp_in (zrect x0 y0 m) (Q.le_refl _) (Q.le_of_lt (zrect x0 y0 m).hy) t)
  have pa := poly_approx2 (D8_hz4 hx) (zT_hasDeriv hw hbox hDB) (fun h => zT_resp hw hbox h) (fun h => zTD_resp hw hbox h)
    (fun w _ => zT_bd hw hbox w) (fun w _ => zTD_bd hw hbox w) (zT_uc hw hbox hDB)
    (fun w _ => zT_poly_bd hw hbox him hN hNK w) 0 (zDeg m (zBS N0) (zDc c))
  have hb := z_budget m (zBS N0) (zDc c) (by show 1 ≤ 2 * (N0 + 1) + 4 * (N0 + 2) + 1; omega)
  have e : Eqv (peval (pshift (zq hw hbox him hDB hN hNK c) (-ctr x0 y0)) (hp y0 (x0 + -pd m) (x0 + pd m) t))
      (peval (zq hw hbox him hDB hN hNK c) (hp y0 (x0 + -pd m) (x0 + pd m) t + -ctr x0 y0)) :=
    eqv_trans (peval_pshift _ _ _) (peval_respects_arg _ (jl3 _ _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) e))))
    (R.le_trans pa (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (cR m (zBS N0) (zDeg m (zBS N0) (zDc c)) +
      cR m (zBS N0) (zDeg m (zBS N0) (zDc c)))) (.const (invSucc 0 * Q.qpw (invSucc (4 * m + 3)) (zDeg m (zBS N0) (zDc c)))))
      (e2 := .const (cR m (zBS N0) (zDeg m (zBS N0) (zDc c)) + cR m (zBS N0) (zDeg m (zBS N0) (zDc c)) +
        invSucc 0 * Q.qpw (invSucc (4 * m + 3)) (zDeg m (zBS N0) (zDc c)))) fun _ => Q.eqv_refl _)) (R.ofQ_le hb)))

end ZP2

/-! ## The segment `[1/2, 2] + iT` -/

theorem box_lo {x : R} {c w : Q} (h : R.Le (R.abs (x + -R.ofQ c)) (R.ofQ w)) : R.Le (R.ofQ (c + -w)) x :=
  R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.neg_le_neg h) (neg_abs_le _)))
    (R.le_of_eqv (RE.eqv [x] (e1 := .add (.const c) (.add (.var 0) (.neg (.const c)))) (e2 := .var 0) fun v => by qringc)))

theorem q_quarter_lo {x0 : Q} (hx1 : Q.Le (invSucc 1) x0) : R.Le (R.ofQ (invSucc 3)) (R.ofQ (x0 + -invSucc 3)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.le_trans (R.add_le_add (R.ofQ_le hx1) (R.le_refl _))
      (R.le_of_eqv (R.eqv_symm (ofQ_sub _ _))))

theorem q_one_lo {T : Q} (hT : Q.Le (mq 2) T) : R.Le (R.ofQ 1) (R.ofQ (T + -invSucc 3)) :=
  R.le_trans (R.ofQ_le (show Q.Le 1 (mq 2 + -invSucc 3) by unfold Q.Le mq ofInt invSucc; decide))
    (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans (R.add_le_add (R.ofQ_le hT) (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (ofQ_sub _ _)))))

/-- The strip, disk and pole conditions on the boxes along the segment. -/
theorem seg_box {T x0 : Q} {ST : Nat} (hT : Q.Le (mq 2) T) (hTS : Q.Le (Q.abs T) (mq ST))
    (hx1 : Q.Le (invSucc 1) x0) (hx2 : Q.Le x0 (mq 2)) (s : Cx) (hs : Box x0 T (invSucc 3) s) :
    CDom 3 (ST + 3) 0 s ∧ R.Le (R.ofQ 1) (R.abs s.im) := by
  have him1 : R.Le (R.ofQ 1) s.im := R.le_trans (q_one_lo hT) (box_lo hs.2)
  have hx0 : Q.Le (Q.abs x0) (mq 2) :=
    abs_between (Q.le_trans (invSucc_nonneg 1) hx1) hx2 (by unfold Q.Le Q.abs; decide) (by unfold Q.Le Q.abs mq ofInt; decide)
  have hc : R.Le (norm (ctr x0 T)) (R.ofQ (mq 2) + R.ofQ (mq ST)) :=
    R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le hx0)) (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le hTS))
  have hd : R.Le (norm (s + -ctr x0 T)) (R.ofQ (invSucc 3) + R.ofQ (invSucc 3)) := R.add_le_add hs.1 hs.2
  have eq1 : Q.Eqv ((invSucc 3 + invSucc 3) + (mq 2 + mq ST)) (invSucc 3 + invSucc 3 + mq 2 + mq ST) := by
    unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring
  have le1 : Q.Le (invSucc 3 + invSucc 3 + mq 2 + mq ST) (mq (ST + 3)) := by
    unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den]; push_cast; omega
  have hn : R.Le (norm s) (R.ofQ (mq (ST + 3))) :=
    R.le_trans (R.le_of_eqv (norm_respects (bk3 s (ctr x0 T)))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hd hc)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (invSucc 3)) (.const (invSucc 3))) (.add (.const (mq 2)) (.const (mq ST))))
        (e2 := .const (invSucc 3 + invSucc 3 + mq 2 + mq ST)) fun _ => eq1)) (R.ofQ_le le1))))
  have hp : R.Le (R.ofQ (invSucc 0)) (norm (s + -ofR (R.ofQ 1))) := by
    change R.Le _ (R.abs (s.re + -R.ofQ 1) + R.abs (s.im + -R.ofQ 0))
    refine R.le_trans (R.ofQ_le (show Q.Le (invSucc 0) 1 by unfold Q.Le invSucc; decide)) (R.le_trans him1
      (R.le_trans (R.le_of_eqv (RE.eqv [s.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qringc))
        (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (s.im + -R.ofQ 0)] (e1 := .var 0)
          (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.add_le_add (R.abs_nonneg _) (R.le_refl _))))))
  exact ⟨⟨⟨R.le_trans (q_quarter_lo hx1) (box_lo hs.1), hn⟩, hp⟩, R.le_trans him1 (R.le_abs_self' _)⟩

theorem abs_le_of_01 {q : Q} {M : Nat} (h0 : Q.Le 0 q) (h1 : Q.Le q (mq M)) : Q.Le (Q.abs q) (mq M) :=
  abs_between h0 h1 (by unfold Q.Le Q.abs mq ofInt; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega)
    (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg (ofInt_nonneg _))) (Q.le_refl _))

/-- The piece rectangles along the segment lie in `[−(S+3), S+3]²`. -/
theorem zrect_bd {T x0 : Q} {ST : Nat} (hT : Q.Le (mq 2) T) (hTS : Q.Le (Q.abs T) (mq ST))
    (hx1 : Q.Le (invSucc 1) x0) (hx2 : Q.Le x0 (mq 2)) : (zrect x0 T 15).Bd (ST + 3) := by
  have hpd0 := Q.le_of_lt (pd_pos 15)
  have hpd1 : Q.Le (pd 15) 1 := invSucc_le_one _
  have hpdx : Q.Le (pd 15) x0 := Q.le_trans (invSucc_anti (by omega)) hx1
  have h2M : Q.Le (mq 2 + 1) (mq (ST + 3)) := by
    unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  have hSM : Q.Le (mq ST + 1) (mq (ST + 3)) := by
    unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  have hT0 : Q.Le 0 T := Q.le_trans (ofInt_nonneg 2) hT
  have hTM : Q.Le T (mq ST) := Q.le_trans (Q.le_abs_self T) hTS
  exact ⟨abs_le_of_01 (Q.sub_nonneg' hpdx) (Q.le_trans (Q.sub_le_nn hpd0) (Q.le_trans hx2 (Q.le_trans
      (Q.le_add_of_nonneg_right (by unfold Q.Le; decide)) h2M))),
    abs_le_of_01 (Q.le_trans (Q.le_trans (invSucc_nonneg 1) hx1) (Q.le_add_of_nonneg_right hpd0))
      (Q.le_trans (Q.add_le_add hx2 hpd1) h2M),
    abs_le_of_01 hT0 (Q.le_trans hTM (Q.le_trans (Q.le_add_of_nonneg_right (by unfold Q.Le; decide)) hSM)),
    abs_le_of_01 (Q.le_trans hT0 (Q.le_add_of_nonneg_right hpd0)) (Q.le_trans (Q.add_le_add hTM hpd1) hSM)⟩

theorem hDB15 : Q.Le (mq 4 * rho 15) (invSucc 3) := by unfold Q.Le mq ofInt rho invSucc; decide

/-- The disk-bound index of `ζ` at height `≤ S`: `N₀ = (8 K₁(S+3) + 1)⁴ + S + 3`. -/
abbrev zN0 (ST : Nat) : Nat := (2 * Kb1 (ST + 3) * (3 + 1) + 1) ^ (3 + 1) + (ST + 3)

/-- **Backlund's bound for `ζ`, one piece**: for `T ≥ 2` and a centre `x₀ ∈ [1/2, 2]`, if `|ζ| ≥ 1/(c+1)` along
  `[x₀ − 1/256, x₀ + 1/256] + iT`, the argument of `ζ` changes there by at most `(L + 2) π` with
  `L = log₂(A(2D+2)) = O(log T + log c)` (`A`, `D` polynomial in `T` and `c`). -/
theorem backlund_piece {T x0 : Q} {ST c : Nat} (hT : Q.Le (mq 2) T) (hTS : Q.Le (Q.abs T) (mq ST))
    (hx1 : Q.Le (invSucc 1) x0) (hx2 : Q.Le x0 (mq 2))
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (zT (invSucc_nonneg 3) (fun s hs => (seg_box hT hTS hx1 hx2 s hs).1)
      (hp T (x0 + -pd 15) (x0 + pd 15) t)))) :
    R.Le (R.abs (intI _ (sideU (zetaHolo (invSucc_nonneg 3) (fun s hs => (seg_box hT hTS hx1 hx2 s hs).1) hDB15) hlow
      (ST + 3)).2 (zrect_bd hT hTS hx1 hx2).x1 (zrect_bd hT hTS hx1 hx2).x2).im)
      (R.ofQ (mq (zLg 15 (zN0 ST) c + 2)) * (R.piHalf + R.piHalf)) :=
  zeta_piece (invSucc_nonneg 3) (fun s hs => (seg_box hT hTS hx1 hx2 s hs).1) (fun s hs => (seg_box hT hTS hx1 hx2 s hs).2)
    hDB15 (N0 := zN0 ST) (Nat.le_add_left _ _) (by show _ ≤ (2 * Kb1 (ST + 3) * (3 + 1) + 1) ^ (3 + 1) + (ST + 3) + 1; omega)
    (zrect_bd hT hTS hx1 hx2) (by omega) hlow

/-! ## The pieces cover the segment -/

/-- The centres `xᵢ = 1/2 + (2i+1)/256`, `i < 192`. -/
abbrev xc (i : Nat) : Q := invSucc 1 + mq (2 * i + 1) * pd 15

-- (core `push_cast` needs a deeper recursion limit here than with Mathlib)
set_option maxRecDepth 8192 in
theorem xc_ok {i : Nat} (hi : i < 192) : Q.Le (invSucc 1) (xc i) ∧ Q.Le (xc i) (mq 2) := by
  refine ⟨Q.le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) (Q.le_of_lt (pd_pos 15))), ?_⟩
  unfold xc pd Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; omega

/-- Neighbouring pieces meet: `xᵢ + d = xᵢ₊₁ − d`. -/
theorem xc_adj (i : Nat) : Q.Eqv (xc i + pd 15) (xc (i + 1) + -pd 15) := by
  unfold xc pd Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; first | iring | (push_cast; iring)

/-- The ends: `x₀ − d = 1/2`, `x₁₉₁ + d = 2`. -/
theorem xc_ends : Q.Eqv (xc 0 + -pd 15) (invSucc 1) ∧ Q.Eqv (xc 191 + pd 15) (mq 2) := by
  constructor <;> (unfold xc pd Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; decide)

end Cx

end TDLean.Constructive
