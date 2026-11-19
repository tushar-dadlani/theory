/-
  TDLean.Constructive.CxJgTur1 -- **W1080: the Turán quadratic form as an iterated integral** (move 15, P4).

  For the truncated kernel `P_M(u) = Σ_{m≤M} φ_{A_m}(u)` (`Cx.jP0`) and its derivative `P_M′ = Σ φ′` (`Cx.jP1`) put

      `W_M(u,v) = (v² − u²)·(v·P_M′(u)·P_M(v) − u·P_M(u)·P_M′(v))`   (`Cx.jW`),

  symmetric in `(u, v)`; `W ≥ 0` for the full kernel is CNV's log-concavity of `Φ(√s)`. Writing `B_k = Σ β_k(A_m)`,
  `B'_k = Σ β'_k(A_m)` for the truncated moments (`Cx.jBP`, `Cx.jBQ`), the double integral
  `∬ uᵃvᵃ W_M(u,v) du dv` equals `2(B_{a+3}B'_a − B'_{a+2}B_{a+1})`. **No Fubini theorem is needed**: `W_M` is a finite
  sum of products, the inner integral (in `v`, at fixed `u`) is a linear combination of `B`'s with coefficients
  `P_M(u), P_M′(u)`, and the outer integral is again linear. Positivity passes through both integrals pointwise
  (`Cx.jt_hint_mono`). With a slack `W_M ≥ −ε·ω(u)ω(v)`, `ω(u) = e^{u/4 − eᵘ}` (`Cx.jωt`):

      **`−ε·Ω_a² ≤ 2(B_{a+3}B'_a − B'_{a+2}B_{a+1})`**, `Ω_a = ∫₀^∞ uᵃ ω`   (`Cx.jt_trunc`).

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgTur0

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Explicit integrability data for one term -/

def jtHU (A : R) (k : Nat) :=
  locuc_add (locuc_cmul (ofR A * ofR A) (jm_locuc jmc2 A k))
    (locuc_cmul (-(ofR (R.ofQ (1 + invSucc 1)) * ofR A)) (jm_locuc jmc1 A k))

def jtHD {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) (k : Nat) :=
  rdecay_add (rdecay_cmul' (ofR A * ofR A) (jm_rdecay jmc2 hA k))
    (rdecay_cmul' (-(ofR (R.ofQ (1 + invSucc 1)) * ofR A)) (jm_rdecay jmc1 hA k))

theorem jt_hint {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) (k : Nat) :
    Eqv (HInt (jmH A k) (jtHU A k) (jtHD hA k)) (jtB hA k) := by
  have s := HInt_add (locuc_cmul (ofR A * ofR A) (jm_locuc jmc2 A k)) (rdecay_cmul' (ofR A * ofR A) (jm_rdecay jmc2 hA k))
    (locuc_cmul (-(ofR (R.ofQ (1 + invSucc 1)) * ofR A)) (jm_locuc jmc1 A k))
    (rdecay_cmul' (-(ofR (R.ofQ (1 + invSucc 1)) * ofR A)) (jm_rdecay jmc1 hA k)) (jtHU A k) (jtHD hA k)
  have c1 := HInt_cmul (ofR A * ofR A) (jm_locuc jmc2 A k) (jm_rdecay jmc2 hA k)
    (locuc_cmul (ofR A * ofR A) (jm_locuc jmc2 A k)) (rdecay_cmul' (ofR A * ofR A) (jm_rdecay jmc2 hA k))
  have c2 := HInt_cmul (-(ofR (R.ofQ (1 + invSucc 1)) * ofR A)) (jm_locuc jmc1 A k) (jm_rdecay jmc1 hA k)
    (locuc_cmul (-(ofR (R.ofQ (1 + invSucc 1)) * ofR A)) (jm_locuc jmc1 A k))
    (rdecay_cmul' (-(ofR (R.ofQ (1 + invSucc 1)) * ofR A)) (jm_rdecay jmc1 hA k))
  exact eqv_trans s (eqv_trans (add_respects c1 c2) (jm_HInt_alg _ _ _))

def jtQU (A : R) (k : Nat) :=
  locuc_add (locuc_add (locuc_cmul (-(ofR A * (ofR A * ofR A))) (jm_locuc jmc3 A k))
    (locuc_cmul (ofR (R.ofQ (mq 15 * invSucc 3)) * (ofR A * ofR A)) (jm_locuc jmc2 A k)))
    (locuc_cmul (-(ofR (R.ofQ (mq 15 * invSucc 7)) * ofR A)) (jm_locuc jmc1 A k))

def jtQD {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) (k : Nat) :=
  rdecay_add (rdecay_add (rdecay_cmul' (-(ofR A * (ofR A * ofR A))) (jm_rdecay jmc3 hA k))
    (rdecay_cmul' (ofR (R.ofQ (mq 15 * invSucc 3)) * (ofR A * ofR A)) (jm_rdecay jmc2 hA k)))
    (rdecay_cmul' (-(ofR (R.ofQ (mq 15 * invSucc 7)) * ofR A)) (jm_rdecay jmc1 hA k))

theorem jt_qint {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) (k : Nat) :
    Eqv (HInt (jQf A k) (jtQU A k) (jtQD hA k)) (jtQ hA k) := by
  have hU3 := locuc_cmul (-(ofR A * (ofR A * ofR A))) (jm_locuc jmc3 A k)
  have hD3 := rdecay_cmul' (-(ofR A * (ofR A * ofR A))) (jm_rdecay jmc3 hA k)
  have hU2 := locuc_cmul (ofR (R.ofQ (mq 15 * invSucc 3)) * (ofR A * ofR A)) (jm_locuc jmc2 A k)
  have hD2 := rdecay_cmul' (ofR (R.ofQ (mq 15 * invSucc 3)) * (ofR A * ofR A)) (jm_rdecay jmc2 hA k)
  have hU1 := locuc_cmul (-(ofR (R.ofQ (mq 15 * invSucc 7)) * ofR A)) (jm_locuc jmc1 A k)
  have hD1 := rdecay_cmul' (-(ofR (R.ofQ (mq 15 * invSucc 7)) * ofR A)) (jm_rdecay jmc1 hA k)
  have s1 := HInt_add (locuc_add hU3 hU2) (rdecay_add hD3 hD2) hU1 hD1 (jtQU A k) (jtQD hA k)
  have s2 := HInt_add hU3 hD3 hU2 hD2 (locuc_add hU3 hU2) (rdecay_add hD3 hD2)
  have c3 := HInt_cmul (-(ofR A * (ofR A * ofR A))) (jm_locuc jmc3 A k) (jm_rdecay jmc3 hA k) hU3 hD3
  have c2 := HInt_cmul (ofR (R.ofQ (mq 15 * invSucc 3)) * (ofR A * ofR A)) (jm_locuc jmc2 A k) (jm_rdecay jmc2 hA k)
    hU2 hD2
  have c1 := HInt_cmul (-(ofR (R.ofQ (mq 15 * invSucc 7)) * ofR A)) (jm_locuc jmc1 A k) (jm_rdecay jmc1 hA k) hU1 hD1
  exact eqv_trans s1 (eqv_trans (add_respects (eqv_trans s2 (add_respects c3 c2)) c1) (jt_Q_alg _ _ _ _))

/-! ## The truncated kernel and its moments -/

/-- `uᵏ P_M(u)`. -/
abbrev jSP (M k : Nat) (u : R) : Cx := dsum (fun m => jmH (jmA m) k u) M
/-- `uᵏ P_M′(u)`. -/
abbrev jSQ (M k : Nat) (u : R) : Cx := dsum (fun m => jQf (jmA m) k u) M

/-- `B_k = Σ_{m≤M} β_k(A_m)`. -/
abbrev jBP (M k : Nat) : Cx := dsum (fun m => jtB (jmAh m) k) M
/-- `B'_k = Σ_{m≤M} β'_k(A_m)`. -/
abbrev jBQ (M k : Nat) : Cx := dsum (fun m => jtQ (jmAh m) k) M

theorem jt_SP_int (M k : Nat) :
    Eqv (HInt (fun u => jSP M k u) (locuc_dsum (fun m => jtHU (jmA m) k) M)
      (ls_rdecay_dsum (fun m => jtHD (jmAh m) k) M)) (jBP M k) :=
  eqv_trans (ls_HInt_dsum (fun m => jtHU (jmA m) k) (fun m => jtHD (jmAh m) k) M)
    (dsum_respects (fun m => jt_hint (jmAh m) k) M)

theorem jt_SQ_int (M k : Nat) :
    Eqv (HInt (fun u => jSQ M k u) (locuc_dsum (fun m => jtQU (jmA m) k) M)
      (ls_rdecay_dsum (fun m => jtQD (jmAh m) k) M)) (jBQ M k) :=
  eqv_trans (ls_HInt_dsum (fun m => jtQU (jmA m) k) (fun m => jtQD (jmAh m) k) M)
    (dsum_respects (fun m => jt_qint (jmAh m) k) M)

/-- `P_M(u)`. -/
abbrev jP0 (M : Nat) (u : R) : R := (jSP M 0 u).re
/-- `P_M′(u)`. -/
abbrev jP1 (M : Nat) (u : R) : R := (jSQ M 0 u).re

/-- **`W_M(u,v) = (v² − u²)(v P_M′(u) P_M(v) − u P_M(u) P_M′(v))`.** -/
abbrev jW (M : Nat) (u v : R) : R :=
  (v * v + -(u * u)) * (v * (jP1 M u * jP0 M v) + -(u * (jP0 M u * jP1 M v)))

theorem jh1 : R.Le (R.ofQ (invSucc 0)) (R.ofQ 1) := R.ofQ_le (by decide)

/-- The slack weight `ω(u) = e^{u/4 − eᵘ}`. -/
abbrev jωt (u : R) : R := (jmF jq (R.ofQ 1) 0 u).re
/-- `Ω_a = ∫₀^∞ uᵃ ω`. -/
abbrev jΩ (a : Nat) : R := (jmu jq jh1 a).re

/-! ## Powers split off -/

theorem jt_re_mul (r : R) (z : Cx) : R.Eqv (ofR r * z).re (r * z.re) :=
  RE.eqv [r, z.re, z.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
    (e2 := .mul (.var 0) (.var 1)) fun v => by qr2

theorem jt_pwF (c : Cx) (A : R) (k : Nat) (v : R) : Eqv (jmF c A k v) (ofR (R.pw v k) * jmF c A 0 v) :=
  CE.eqv [ofR (R.pw v k), eE c (-(ofR A)) v] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 0) (.mul (.const 1) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem jt_p2_alg (a b p X Y : Cx) : Eqv (a * (p * X) + b * (p * Y)) (p * (a * X + b * Y)) :=
  CE.eqv [a, b, p, X, Y] (e1 := .add (.mul (.var 0) (.mul (.var 2) (.var 3))) (.mul (.var 1) (.mul (.var 2) (.var 4))))
    (e2 := .mul (.var 2) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4)))) (fun v => by cering) (fun v => by cering)

theorem jt_p3_alg (a b c p X Y Z : Cx) :
    Eqv (a * (p * X) + b * (p * Y) + c * (p * Z)) (p * (a * X + b * Y + c * Z)) :=
  CE.eqv [a, b, c, p, X, Y, Z]
    (e1 := .add (.add (.mul (.var 0) (.mul (.var 3) (.var 4))) (.mul (.var 1) (.mul (.var 3) (.var 5))))
      (.mul (.var 2) (.mul (.var 3) (.var 6))))
    (e2 := .mul (.var 3) (.add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))))
    (fun v => by cering) (fun v => by cering)

theorem jt_pwH (A : R) (k : Nat) (v : R) : Eqv (jmH A k v) (ofR (R.pw v k) * jmH A 0 v) :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) (jt_pwF _ _ _ _)) (mul_respects (eqv_refl _) (jt_pwF _ _ _ _)))
    (jt_p2_alg _ _ _ _ _)

theorem jt_pwQ (A : R) (k : Nat) (v : R) : Eqv (jQf A k v) (ofR (R.pw v k) * jQf A 0 v) :=
  eqv_trans (add_respects (add_respects (mul_respects (eqv_refl _) (jt_pwF _ _ _ _))
    (mul_respects (eqv_refl _) (jt_pwF _ _ _ _))) (mul_respects (eqv_refl _) (jt_pwF _ _ _ _)))
    (jt_p3_alg _ _ _ _ _ _ _)

theorem jt_padd_alg (p X Y : Cx) : Eqv (p * X + p * Y) (p * (X + Y)) :=
  CE.eqv [p, X, Y] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)

theorem jt_dsum_p {f g : Nat → Cx} (p : Cx) (h : ∀ m, Eqv (f m) (p * g m)) : ∀ M, Eqv (dsum f M) (p * dsum g M)
  | 0 => h 0
  | M + 1 => eqv_trans (add_respects (jt_dsum_p p h M) (h (M + 1))) (jt_padd_alg _ _ _)

theorem jt_reSP (M k : Nat) (v : R) : R.Eqv (jSP M k v).re (R.pw v k * jP0 M v) :=
  R.eqv_trans (jt_dsum_p (ofR (R.pw v k)) (fun m => jt_pwH (jmA m) k v) M).1 (jt_re_mul _ _)

theorem jt_reSQ (M k : Nat) (v : R) : R.Eqv (jSQ M k v).re (R.pw v k * jP1 M v) :=
  R.eqv_trans (jt_dsum_p (ofR (R.pw v k)) (fun m => jt_pwQ (jmA m) k v) M).1 (jt_re_mul _ _)

theorem jt_reω (k : Nat) (v : R) : R.Eqv (jmF jq (R.ofQ 1) k v).re (R.pw v k * jωt v) :=
  R.eqv_trans (jt_pwF jq (R.ofQ 1) k v).1 (jt_re_mul _ _)

/-! ## Monotonicity of the half-line integral -/

theorem jt_sub_alg (X Y : Cx) : R.Eqv (X + -(ofR (R.ofQ 1)) * Y).re (X.re + -Y.re) :=
  RE.eqv [X.re, Y.re, Y.im] (e1 := .add (.var 0) (.add (.mul (.neg (.const 1)) (.var 1)) (.neg (.mul (.neg (.const 0))
    (.var 2))))) (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qr2

/-- **`Re ∫ g ≤ Re ∫ f`** from `Re g ≤ Re f` on `[0, ∞)`. -/
theorem jt_hint_mono {f g : R → Cx} {ωf ωg : Nat → Nat → Nat} {Kf Kg : Nat} (hUf : LocUC f ωf) (hDf : RDecay f Kf)
    (hUg : LocUC g ωg) (hDg : RDecay g Kg) (h : ∀ u, R.Le (R.ofQ 0) u → R.Le (g u).re (f u).re) :
    R.Le (HInt g hUg hDg).re (HInt f hUf hDf).re := by
  have hU2 := locuc_cmul (-(ofR (R.ofQ 1))) hUg
  have hD2 := rdecay_cmul' (-(ofR (R.ofQ 1))) hDg
  have hU := locuc_add hUf hU2
  have hD := rdecay_add hDf hD2
  have s := HInt_add hUf hDf hU2 hD2 hU hD
  have c := HInt_cmul (-(ofR (R.ofQ 1))) hUg hDg hU2 hD2
  have hge := jm_hint_ge hU hD (δ := R.ofQ 0)
    (fun u hu => R.le_trans (R.sub_nonneg (h u hu)) (R.le_of_eqv (R.eqv_symm (jt_sub_alg _ _))))
    (fun u hu1 _ => R.le_trans (R.sub_nonneg (h u (R.le_trans (R.ofQ_le (by decide)) hu1)))
      (R.le_of_eqv (R.eqv_symm (jt_sub_alg _ _))))
  exact R.le_of_sub_nonneg (R.le_trans hge (R.le_of_eqv (R.eqv_trans
    (eqv_trans s (add_respects (eqv_refl _) c)).1 (jt_sub_alg _ _))))

/-! ## Linear combinations of four integrals -/

theorem jt_lin4_ge {f1 f2 f3 f4 g : R → Cx} {ω1 ω2 ω3 ω4 ωg : Nat → Nat → Nat} {K1 K2 K3 K4 Kg : Nat}
    (hU1 : LocUC f1 ω1) (hD1 : RDecay f1 K1) (hU2 : LocUC f2 ω2) (hD2 : RDecay f2 K2)
    (hU3 : LocUC f3 ω3) (hD3 : RDecay f3 K3) (hU4 : LocUC f4 ω4) (hD4 : RDecay f4 K4)
    (hUg : LocUC g ωg) (hDg : RDecay g Kg) (c1 c2 c3 c4 : Cx)
    (h : ∀ u, R.Le (R.ofQ 0) u → R.Le (g u).re (c1 * f1 u + c2 * f2 u + c3 * f3 u + c4 * f4 u).re) :
    R.Le (HInt g hUg hDg).re
      (c1 * HInt f1 hU1 hD1 + c2 * HInt f2 hU2 hD2 + c3 * HInt f3 hU3 hD3 + c4 * HInt f4 hU4 hD4).re := by
  have u1 := locuc_cmul c1 hU1
  have d1 := rdecay_cmul' c1 hD1
  have u2 := locuc_cmul c2 hU2
  have d2 := rdecay_cmul' c2 hD2
  have u3 := locuc_cmul c3 hU3
  have d3 := rdecay_cmul' c3 hD3
  have u4 := locuc_cmul c4 hU4
  have d4 := rdecay_cmul' c4 hD4
  have u12 := locuc_add u1 u2
  have d12 := rdecay_add d1 d2
  have u123 := locuc_add u12 u3
  have d123 := rdecay_add d12 d3
  have uA := locuc_add u123 u4
  have dA := rdecay_add d123 d4
  have m := jt_hint_mono uA dA hUg hDg h
  have s1 := HInt_add u123 d123 u4 d4 uA dA
  have s2 := HInt_add u12 d12 u3 d3 u123 d123
  have s3 := HInt_add u1 d1 u2 d2 u12 d12
  have e1 := HInt_cmul c1 hU1 hD1 u1 d1
  have e2 := HInt_cmul c2 hU2 hD2 u2 d2
  have e3 := HInt_cmul c3 hU3 hD3 u3 d3
  have e4 := HInt_cmul c4 hU4 hD4 u4 d4
  exact R.le_trans m (R.le_of_eqv (eqv_trans s1 (add_respects (eqv_trans s2 (add_respects (eqv_trans s3
    (add_respects e1 e2)) e3)) e4)).1)

/-! ## The inner integral -/

theorem jt_l1_alg (X v u Pu Qu Pv Qv : R) :
    R.Eqv (Qu * (((X * v) * v) * v * Pv) + -(u * Pu) * ((X * v) * v * Qv) + -((u * u) * Qu) * ((X * v) * Pv) +
        ((u * u) * u * Pu) * (X * Qv))
      (X * ((v * v + -(u * u)) * (v * (Qu * Pv) + -(u * (Pu * Qv))))) :=
  RE.eqv [X, v, u, Pu, Qu, Pv, Qv]
    (e1 := .add (.add (.add (.mul (.var 4) (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 1)) (.var 5)))
      (.mul (.neg (.mul (.var 2) (.var 3))) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 6))))
      (.mul (.neg (.mul (.mul (.var 2) (.var 2)) (.var 4))) (.mul (.mul (.var 0) (.var 1)) (.var 5))))
      (.mul (.mul (.mul (.mul (.var 2) (.var 2)) (.var 2)) (.var 3)) (.mul (.var 0) (.var 6))))
    (e2 := .mul (.var 0) (.mul (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2))))
      (.add (.mul (.var 1) (.mul (.var 4) (.var 5))) (.neg (.mul (.var 2) (.mul (.var 3) (.var 6)))))))
    fun v => by qring

theorem jt_sl_alg (X e a b : R) : R.Eqv (-(e * a) * (X * b)) (X * -(e * (a * b))) :=
  RE.eqv [X, e, a, b] (e1 := .mul (.neg (.mul (.var 1) (.var 2))) (.mul (.var 0) (.var 3)))
    (e2 := .mul (.var 0) (.neg (.mul (.var 1) (.mul (.var 2) (.var 3))))) fun v => by qring

theorem jt_re4 (c1 c2 c3 c4 : R) (z1 z2 z3 z4 : Cx) :
    R.Eqv (ofR c1 * z1 + ofR c2 * z2 + ofR c3 * z3 + ofR c4 * z4).re (c1 * z1.re + c2 * z2.re + c3 * z3.re + c4 * z4.re) :=
  R.add_respects (R.add_respects (R.add_respects (jt_re_mul _ _) (jt_re_mul _ _)) (jt_re_mul _ _)) (jt_re_mul _ _)

/-- The inner (`v`-)integral at fixed `u`, as a combination of moments. -/
abbrev jL1 (M a : Nat) (u : R) : R :=
  jP1 M u * (jBP M (a + 1 + 1 + 1)).re + -(u * jP0 M u) * (jBQ M (a + 1 + 1)).re +
    -((u * u) * jP1 M u) * (jBP M (a + 1)).re + ((u * u) * u * jP0 M u) * (jBQ M a).re

/-- **Inner integral: `−ε ω(u) Ω_a ≤ ∫₀^∞ vᵃ W_M(u,v) dv`.** -/
theorem jt_inner (M a e : Nat) (u : R)
    (hW : ∀ v, R.Le (R.ofQ 0) v → R.Le (-(R.ofQ (invSucc e) * (jωt u * jωt v))) (jW M u v)) :
    R.Le (-(R.ofQ (invSucc e) * jωt u) * jΩ a) (jL1 M a u) := by
  have m := jt_lin4_ge (locuc_dsum (fun m => jtHU (jmA m) (a + 1 + 1 + 1)) M)
    (ls_rdecay_dsum (fun m => jtHD (jmAh m) (a + 1 + 1 + 1)) M)
    (locuc_dsum (fun m => jtQU (jmA m) (a + 1 + 1)) M) (ls_rdecay_dsum (fun m => jtQD (jmAh m) (a + 1 + 1)) M)
    (locuc_dsum (fun m => jtHU (jmA m) (a + 1)) M) (ls_rdecay_dsum (fun m => jtHD (jmAh m) (a + 1)) M)
    (locuc_dsum (fun m => jtQU (jmA m) a) M) (ls_rdecay_dsum (fun m => jtQD (jmAh m) a) M)
    (locuc_cmul (ofR (-(R.ofQ (invSucc e) * jωt u))) (jm_locuc jq (R.ofQ 1) a))
    (rdecay_cmul' (ofR (-(R.ofQ (invSucc e) * jωt u))) (jm_rdecay jq jh1 a))
    (ofR (jP1 M u)) (ofR (-(u * jP0 M u))) (ofR (-((u * u) * jP1 M u))) (ofR ((u * u) * u * jP0 M u))
    (fun v hv => by
      refine R.le_trans (R.le_of_eqv (R.eqv_trans (jt_re_mul _ _) (R.mul_respects (R.eqv_refl _) (jt_reω a v))))
        (R.le_trans (R.le_of_eqv (jt_sl_alg _ _ _ _)) (R.le_trans (R.mul_le_mul_left' (R.pw_nonneg hv a) (hW v hv))
          (R.le_of_eqv (R.eqv_symm (R.eqv_trans (jt_re4 _ _ _ _ _ _ _ _) (R.eqv_trans
            (R.add_respects (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (jt_reSP M _ v))
              (R.mul_respects (R.eqv_refl _) (jt_reSQ M _ v))) (R.mul_respects (R.eqv_refl _) (jt_reSP M _ v)))
              (R.mul_respects (R.eqv_refl _) (jt_reSQ M _ v))) (jt_l1_alg _ _ _ _ _ _ _))))))))
  have eg := HInt_cmul (ofR (-(R.ofQ (invSucc e) * jωt u))) (jm_locuc jq (R.ofQ 1) a) (jm_rdecay jq jh1 a)
    (locuc_cmul (ofR (-(R.ofQ (invSucc e) * jωt u))) (jm_locuc jq (R.ofQ 1) a))
    (rdecay_cmul' (ofR (-(R.ofQ (invSucc e) * jωt u))) (jm_rdecay jq jh1 a))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (jt_re_mul _ _)) (R.eqv_symm eg.1))) (R.le_trans m
    (R.le_of_eqv (R.eqv_trans (jt_re4 _ _ _ _ _ _ _ _) ?_)))
  exact R.add_respects (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (jt_SP_int M _).1)
    (R.mul_respects (R.eqv_refl _) (jt_SQ_int M _).1)) (R.mul_respects (R.eqv_refl _) (jt_SP_int M _).1))
    (R.mul_respects (R.eqv_refl _) (jt_SQ_int M _).1)

/-! ## The outer integral -/

theorem jt_l2_alg (X u Pu Qu r3 q2 r1 q0 : R) :
    R.Eqv (r3 * (X * Qu) + -q2 * ((X * u) * Pu) + -r1 * (((X * u) * u) * Qu) + q0 * ((((X * u) * u) * u) * Pu))
      (X * (Qu * r3 + -(u * Pu) * q2 + -((u * u) * Qu) * r1 + ((u * u) * u * Pu) * q0)) :=
  RE.eqv [X, u, Pu, Qu, r3, q2, r1, q0]
    (e1 := .add (.add (.add (.mul (.var 4) (.mul (.var 0) (.var 3)))
      (.mul (.neg (.var 5)) (.mul (.mul (.var 0) (.var 1)) (.var 2))))
      (.mul (.neg (.var 6)) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 3))))
      (.mul (.var 7) (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 1)) (.var 2))))
    (e2 := .mul (.var 0) (.add (.add (.add (.mul (.var 3) (.var 4)) (.mul (.neg (.mul (.var 1) (.var 2))) (.var 5)))
      (.mul (.neg (.mul (.mul (.var 1) (.var 1)) (.var 3))) (.var 6)))
      (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 2)) (.var 7))))
    fun v => by qring

theorem jt_sl2_alg (X e w O : R) : R.Eqv (-(e * O) * (X * w)) (X * (-(e * w) * O)) :=
  RE.eqv [X, e, w, O] (e1 := .mul (.neg (.mul (.var 1) (.var 3))) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.var 0) (.mul (.neg (.mul (.var 1) (.var 2))) (.var 3))) fun v => by qring

/-- **The truncated Turán form: `−ε Ω_a² ≤ B_{a+3}B'_a − B'_{a+2}B_{a+1} − B_{a+1}B'_{a+2} + B'_aB_{a+3}`.** -/
theorem jt_trunc (M a e : Nat)
    (hW : ∀ u v, R.Le (R.ofQ 0) u → R.Le (R.ofQ 0) v → R.Le (-(R.ofQ (invSucc e) * (jωt u * jωt v))) (jW M u v)) :
    R.Le (-(R.ofQ (invSucc e) * jΩ a) * jΩ a)
      ((jBP M (a + 1 + 1 + 1)).re * (jBQ M a).re + -(jBQ M (a + 1 + 1)).re * (jBP M (a + 1)).re +
        -(jBP M (a + 1)).re * (jBQ M (a + 1 + 1)).re + (jBQ M a).re * (jBP M (a + 1 + 1 + 1)).re) := by
  have m := jt_lin4_ge (locuc_dsum (fun m => jtQU (jmA m) a) M) (ls_rdecay_dsum (fun m => jtQD (jmAh m) a) M)
    (locuc_dsum (fun m => jtHU (jmA m) (a + 1)) M) (ls_rdecay_dsum (fun m => jtHD (jmAh m) (a + 1)) M)
    (locuc_dsum (fun m => jtQU (jmA m) (a + 1 + 1)) M) (ls_rdecay_dsum (fun m => jtQD (jmAh m) (a + 1 + 1)) M)
    (locuc_dsum (fun m => jtHU (jmA m) (a + 1 + 1 + 1)) M)
    (ls_rdecay_dsum (fun m => jtHD (jmAh m) (a + 1 + 1 + 1)) M)
    (locuc_cmul (ofR (-(R.ofQ (invSucc e) * jΩ a))) (jm_locuc jq (R.ofQ 1) a))
    (rdecay_cmul' (ofR (-(R.ofQ (invSucc e) * jΩ a))) (jm_rdecay jq jh1 a))
    (ofR (jBP M (a + 1 + 1 + 1)).re) (ofR (-(jBQ M (a + 1 + 1)).re)) (ofR (-(jBP M (a + 1)).re)) (ofR (jBQ M a).re)
    (fun u hu => by
      refine R.le_trans (R.le_of_eqv (R.eqv_trans (jt_re_mul _ _) (R.mul_respects (R.eqv_refl _) (jt_reω a u))))
        (R.le_trans (R.le_of_eqv (jt_sl2_alg _ _ _ _)) (R.le_trans (R.mul_le_mul_left' (R.pw_nonneg hu a)
          (jt_inner M a e u (fun v hv => hW u v hu hv)))
          (R.le_of_eqv (R.eqv_symm (R.eqv_trans (jt_re4 _ _ _ _ _ _ _ _) (R.eqv_trans
            (R.add_respects (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (jt_reSQ M _ u))
              (R.mul_respects (R.eqv_refl _) (jt_reSP M _ u))) (R.mul_respects (R.eqv_refl _) (jt_reSQ M _ u)))
              (R.mul_respects (R.eqv_refl _) (jt_reSP M _ u))) (jt_l2_alg _ _ _ _ _ _ _ _))))))))
  have eg := HInt_cmul (ofR (-(R.ofQ (invSucc e) * jΩ a))) (jm_locuc jq (R.ofQ 1) a) (jm_rdecay jq jh1 a)
    (locuc_cmul (ofR (-(R.ofQ (invSucc e) * jΩ a))) (jm_locuc jq (R.ofQ 1) a))
    (rdecay_cmul' (ofR (-(R.ofQ (invSucc e) * jΩ a))) (jm_rdecay jq jh1 a))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (jt_re_mul _ _)) (R.eqv_symm eg.1))) (R.le_trans m
    (R.le_of_eqv (R.eqv_trans (jt_re4 _ _ _ _ _ _ _ _) ?_)))
  exact R.add_respects (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (jt_SQ_int M _).1)
    (R.mul_respects (R.eqv_refl _) (jt_SP_int M _).1)) (R.mul_respects (R.eqv_refl _) (jt_SQ_int M _).1))
    (R.mul_respects (R.eqv_refl _) (jt_SP_int M _).1)

end Cx

end TDLean.Constructive
