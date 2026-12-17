/-
  TDLean.Constructive.CxEllLinkB -- **C3-4, the analytic link, part 2: `D` is holomorphic off the lattice,
  with bounds**, choice-free.

  On `LAB k B = {z off L with rate k, ‖z‖ ≤ B}`:
  * bounds `‖Hs‖`, `‖ζ_H‖`, `‖hsA‖ = ‖ζ_H′‖` (`Cx.Hs_bdB`, `Cx.zH_bdB`, `Cx.hsA_bdB`), from the
    product dominations of `CxSplitH`/`CxSplitH2` (`Cx.ls2_bd`);
  * the entire functions `θ₁(πz)`, `θ₁′(πz)` (`Cx.lnkTEnt`, `Cx.lnkTdEnt`) and `e^{ijπz}` (`Cx.lnkPEnt`);
  * **`Cx.lnkDM_der`**: for every entire `M`, `z ↦ D(z)M(z)` has a derivative on `LAB k B` with a bound
    (product rule with `ζ_H′ = hsA`, `CxSplitH3.zH_hasDeriv`), hence (`Cx.duc_of_der`) it is uniformly
    continuous there (`Cx.lnkDM_uc`). Used with `M = 1` (`D` itself) and `M(z) = e^{−πi(2n+1)z}`
    (the Fourier integrands `G_n = D·e^{−πi(2n+1)z}`, `Cx.lnkG`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllLinkD
import TDLean.Constructive.CxEllCoef
import TDLean.Constructive.CxDerivRulesD
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Bounds of the split series on `LAB k B` -/

/-- A product-dominated lattice sum is bounded by `16 KA KB`. -/
theorem ls2_bd {t : Int → Int → Cx} {KA KB : Nat} (h : LPD t KA KB) :
    R.Le (norm (LS2 t h)) (R.ofQ (mq (16 * (KA * KB)))) := by
  have e := LS2_norm_le h (η := R.ofQ 1) (R.ofQ_le (by unfold Q.Le; decide)) (CA := KA) (CB := KB)
    fun a b => R.le_trans (h a b) (R.le_of_eqv (RE.eqv [bRp 0 (zi a), bRp 0 (zi b)]
      (e1 := .mul (.mul (.const (mq KA)) (.var 0)) (.mul (.const (mq KB)) (.var 1)))
      (e2 := .mul (.const 1) (.mul (.mul (.const (mq KA)) (.var 0)) (.mul (.const (mq KB)) (.var 1))))
      fun v => by qrell))
  exact R.le_trans e (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (mq (16 * (KA * KB)))))
    (e2 := .const (mq (16 * (KA * KB)))) fun v => by qrell))

theorem Hs1_bdB (k : Nat) {B : Nat} {z : Cx} (hB : R.Le (norm z) (R.ofQ (mq B))) (hz : LA k z) :
    R.Le (norm (Hs1 k z hz)) (R.ofQ (mq (16 * (hsKA k B * hsKB B)))) :=
  R.le_of_eqv_of_le (norm_respects (LS2_congr (hsT_dom k (norm_le_cxM z) hz) (hsT_dom k hB hz)
    fun _ _ => eqv_refl _)) (ls2_bd _)

theorem Hs2_bdB (z : Cx) : R.Le (norm (Hs2 z)) (R.ofQ (mq (16 * (duKA * duKB)))) := ls2_bd (duT_dom z)

/-- The bound of `Hs` on `LAB k B`. -/
abbrev lnkHB (k B : Nat) : Nat := 16 * (hsKA k B * hsKB B) + 1 * (16 * (duKA * duKB))

theorem Hs_bdB (k : Nat) {B : Nat} {z : Cx} (hB : R.Le (norm z) (R.ofQ (mq B))) (hz : LA k z) :
    R.Le (norm (Hs k z hz)) (R.ofQ (mq (lnkHB k B))) :=
  bd_add (Hs1_bdB k hB hz) (bd_neg (bd_mul sh3_cI_le (Hs2_bdB z)))

theorem lnk_conj_bd {B : Nat} {z : Cx} (hB : R.Le (norm z) (R.ofQ (mq B))) :
    R.Le (norm (conj z)) (R.ofQ (mq B)) := R.le_of_eqv_of_le (sh_norm_conj z) hB

/-- The bound of `ζ_H` on `LAB k B`. -/
abbrev lnkZB (k B : Nat) : Nat := lnkHB k B + 4 * B

theorem zH_bdB (k : Nat) {B : Nat} {z : Cx} (hB : R.Le (norm z) (R.ofQ (mq B))) (hz : LA k z) :
    R.Le (norm (zH k z hz)) (R.ofQ (mq (lnkZB k B))) :=
  bd_add (Hs_bdB k hB hz) (bd_mul sh3_pi_le (lnk_conj_bd hB))

/-- The bound of `hsA = ζ_H′` on `LAB k B`. -/
abbrev lnkAB (k B : Nat) : Nat :=
  16 * (((4 * (2 * (k + 1)) + 2 * (k + 1) * (2 * (k + 1))) * (2 * gsCK B)) * gsCK B) +
    1 * (16 * ((16 * duCK) * duCK))

theorem hsA_bdB (k : Nat) {B : Nat} {z : Cx} (hB : R.Le (norm z) (R.ofQ (mq B))) (hz : LA k z) :
    R.Le (norm (hsA k z hz)) (R.ofQ (mq (lnkAB k B))) := by
  have h1 := R.le_of_eqv_of_le (norm_respects (LS2_congr (gsA_dom k (norm_le_cxM z) hz) (gsA_dom k hB hz)
    fun _ _ => eqv_refl _)) (ls2_bd _)
  have h2 := bd_neg (bd_mul sh3_cI_le (ls2_bd (duA_dom z)))
  have h := bd_add h1 h2
  exact h

/-! ## Derivatives on sets: restriction, congruence, constants -/

theorem hd_mono {D1 D2 : Cx → Prop} (sub : ∀ z, D1 z → D2 z) {F G : Cx → Cx} {ω : Nat → Nat}
    (h : HasDerivOnD D2 (fun z _ => F z) (fun z _ => G z) ω) :
    HasDerivOnD D1 (fun z _ => F z) (fun z _ => G z) ω :=
  fun k z h' hz hzh hh => h k z h' (sub _ hz) (sub _ hzh) hh

theorem hd_congrD {D : Cx → Prop} {F F2 G G2 : (z : Cx) → D z → Cx} {ω : Nat → Nat}
    (h : HasDerivOnD D F G ω) (eF : ∀ z hz, Eqv (F z hz) (F2 z hz)) (eG : ∀ z hz, Eqv (G z hz) (G2 z hz)) :
    HasDerivOnD D F2 G2 ω := fun k z h' hz hzh hh =>
  R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (eqv_symm (eF _ _)) (neg_respects (eqv_symm (eF _ _))))
    (neg_respects (mul_respects (eqv_symm (eG _ _)) (eqv_refl _))))) (h k z h' hz hzh hh)

theorem lnk_lin_alg (P z h : Cx) : Eqv (-(P * (z + h)) + -(-(P * z)) + -(-P * h)) (ofR (R.ofQ 0)) :=
  CE.eqv [P, z, h] (e1 := .add (.add (.neg (.mul (.var 0) (.add (.var 1) (.var 2)))) (.neg (.neg (.mul (.var 0) (.var 1)))))
      (.neg (.mul (.neg (.var 0)) (.var 2))))
    (e2 := .const 0) (fun v => by cering) (fun v => by cering)

/-- `z ↦ −πz` has the derivative `−π`. -/
theorem lnk_lin_der (D : Cx → Prop) :
    HasDerivOnD D (fun z _ => -(ofR R.pi * z)) (fun _ _ => -ofR R.pi) (fun _ => 0) := fun k z h _ _ _ =>
  R.le_trans (R.le_of_eqv (norm_zero_eqv (lnk_lin_alg _ z h))) (R.ofQ_mul_nonneg (invSucc_nonneg k) (norm_nonneg _))

/-- **`ζ_H − πz` is holomorphic on `LAB k B`.** -/
theorem zHm_der (k B : Nat) : ∃ ω : Nat → Nat,
    HasDerivOnD (LAB k B) (fun z hz => zH k z hz.1 + -(ofR R.pi * z)) (fun z hz => hsA k z hz.1 + -ofR R.pi) ω := by
  have h := addD (zH_hasDeriv k B) (lnk_lin_der (LAB k B))
  exact ⟨_, h⟩

/-! ## Uniform continuity from a bounded derivative, for functions depending on the proof -/

theorem duc_lip {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {F G : (z : Cx) → D z → Cx}
    (hFc : ∀ z w hz hw, Eqv z w → Eqv (F z hz) (F w hw)) {ω : Nat → Nat} {C : Nat}
    (hF : HasDerivOnD D F G ω) (hC : ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq C))) {a b : Cx} (ha : D a) (hb : D b)
    (hab : R.Le (norm (a + -b)) (R.ofQ (invSucc (ω 0)))) :
    R.Le (norm (F a ha + -F b hb)) (R.ofQ (mq (C + 1)) * norm (a + -b)) := by
  have hsh := shift_eqv a b
  have hab' : D (b + (a + -b)) := hDe hsh ha
  have rem := hF 0 b (a + -b) hb hab' hab
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (hFc _ _ ha hab' hsh) (eqv_refl _))
    (diff_alg' _ _ (G b hb) (a + -b)))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      rem (norm_mul_le_of (hC b hb))) (R.le_of_eqv ?_)))
  exact RE.eqv [norm (a + -b)] (e1 := .add (.mul (.const (invSucc 0)) (.var 0))
    (.mul (.const (mq C)) (.var 0))) (e2 := .mul (.const (mq (C + 1))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; push_cast; iring

/-- **Uniform continuity** of a proof-dependent function with a bounded derivative. -/
theorem duc_of_der {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {F G : (z : Cx) → D z → Cx}
    (hFc : ∀ z w hz hw, Eqv z w → Eqv (F z hz) (F w hw)) {ω : Nat → Nat} {C : Nat}
    (hF : HasDerivOnD D F G ω) (hC : ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq C))) :
    ∀ j z w (hz : D z) (hw : D w), R.Le (norm (z + -w)) (R.ofQ (invSucc (ω 0 + (C + 1) * (j + 1)))) →
      R.Le (norm (F z hz + -F w hw)) (R.ofQ (invSucc j)) := fun _ _ _ hz hw hzw =>
  R.le_trans (duc_lip hDe hFc hF hC hz hw (R.le_trans hzw (R.ofQ_le (invSucc_anti
    (Nat.le_add_right _ _))))) (small_mul (R.le_trans hzw (R.ofQ_le (invSucc_anti
      (Nat.le_add_left _ _)))))

theorem lab_respects {k B : Nat} {a b : Cx} (e : Eqv a b) (h : LAB k B a) : LAB k B b :=
  ⟨fun x y => R.le_of_le_of_eqv (h.1 x y) (norm_respects (add_respects e (eqv_refl _))),
   R.le_of_eqv_of_le (norm_respects (eqv_symm e)) h.2⟩

/-! ## Entire functions: `θ₁(πz)`, `θ₁′(πz)`, `e^{ijπz}` -/

theorem lnk_ball_imB {S : Nat} {z : Cx} (h : Ball S z) : ImB S z := R.le_trans (abs_im_le z) h

/-- **`θ₁` is entire.** -/
def thEnt : Ent ellTh1 ellTh1d where
  ω S := fun k => ellDω 0 S (1 * (k + 1))
  B S := ellDB 0 S
  B' S := ellDB 1 S
  der S := hd_mono (fun _ h => lnk_ball_imB h) (ellTh1_hasDeriv S)
  bF _ _ hw := ellTh1_bd (lnk_ball_imB hw)
  bF' _ _ hw := ellTh1d_bd (lnk_ball_imB hw)
  eF e := ellTh1_congr e
  eF' e := ellTh1d_congr e

/-- **`θ₁′` is entire.** -/
def thdEnt : Ent ellTh1d ellTh1dd where
  ω S := fun k => ellDω 1 S (1 * (k + 1))
  B S := ellDB 1 S
  B' S := ellDB 2 S
  der S := hd_mono (fun _ h => lnk_ball_imB h) (ellTh1d_hasDeriv S)
  bF _ _ hw := ellTh1d_bd (lnk_ball_imB hw)
  bF' _ _ hw := ellTh1dd_bd (lnk_ball_imB hw)
  eF e := ellTh1d_congr e
  eF' e := ellTh1dd_congr e

theorem lnk_sc0 (z : Cx) : Eqv (ofR R.pi * z + ofR (R.ofQ 0)) (ofR R.pi * z) := eqv_symm (add_zero' _)

/-- **`θ₁(πz)` is entire.** -/
def lnkTEnt := (thEnt.affine (ofR R.pi) (ofR (R.ofQ 0)) sh3_pi_le zero_le_mq0).congrEl (G := lnkT)
  fun z => ellTh1_congr (lnk_sc0 z)

/-- **`θ₁′(πz)` is entire.** -/
def lnkTdEnt := (thdEnt.affine (ofR R.pi) (ofR (R.ofQ 0)) sh3_pi_le zero_le_mq0).congrEl (G := lnkTd)
  fun z => ellTh1d_congr (lnk_sc0 z)

/-- `e^{ijπz}`. -/
abbrev lnkPh (j : Int) (z : Cx) : Cx := ellPh j (ofR R.pi * z)

theorem lnk_ph_alg (j : Int) (z : Cx) : Eqv (exp ((ofZ j * (cI * ofR R.pi)) * z)) (lnkPh j z) :=
  exp_respects (CE.eqv [ofZ j, ofR R.pi, z] (e1 := .mul (.mul (.var 0) (.mul .ci (.var 1))) (.var 2))
    (e2 := .mul (.var 0) (.mul .ci (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering))

/-- **`e^{ijπz}` is entire.** -/
def lnkPEnt (j : Int) := (elExpEnt (ofZ j * (cI * ofR R.pi)) (norm_le_cxM _)).congrEl (G := lnkPh j)
  fun z => lnk_ph_alg j z

/-- The constant `1` is entire. -/
def lnkOneEnt := (elExpEnt (ofR (R.ofQ 0)) zero_le_mq0).congrEl (G := fun _ => ofR (R.ofQ 1))
  fun z => eqv_trans (exp_respects (zero_mul_eqv z)) exp_zero

/-! ## `D·M` is holomorphic off the lattice -/

theorem lnk_DM_alg (T M Z P Td : Cx) :
    Eqv ((T * M) * Z + -(P * (Td * M))) ((T * Z + -(P * Td)) * M) :=
  CE.eqv [T, M, Z, P, Td] (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.neg (.mul (.var 3) (.mul (.var 4) (.var 1)))))
    (e2 := .mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 3) (.var 4)))) (.var 1)) (fun v => by cering)
    (fun v => by cering)

theorem lnk_lab_ball {k B : Nat} {z : Cx} (h : LAB k B z) : Ball B z := h.2

/-- **`z ↦ D(z)M(z)` has a bounded derivative on `LAB k B`**, for every entire `M`. -/
theorem lnkDM_der {M M' : Cx → Cx} (EM : Ent M M') (k B : Nat) :
    ∃ (G' : (z : Cx) → LAB k B z → Cx) (ω : Nat → Nat) (C : Nat),
      HasDerivOnD (LAB k B) (fun z hz => lnkD k z hz.1 * M z) G' ω ∧ ∀ z hz, R.Le (norm (G' z hz)) (R.ofQ (mq C)) := by
  have EA := lnkTEnt.mul EM
  have EB := lnkTdEnt.mul EM
  have dA := hd_mono (D1 := LAB k B) (fun _ h => lnk_lab_ball h) (EA.der B)
  have dB := hd_mono (D1 := LAB k B) (fun _ h => lnk_lab_ball h) (EB.der B)
  have bZ : ∀ z (hz : LAB k B z), R.Le (norm (zH k z hz.1 + -(ofR R.pi * z))) (R.ofQ (mq (lnkZB k B + 4 * B))) :=
    fun z hz => bd_add (zH_bdB k hz.2 hz.1) (bd_neg (bd_mul sh3_pi_le hz.2))
  have bZ' : ∀ z (hz : LAB k B z), R.Le (norm (hsA k z hz.1 + -ofR R.pi)) (R.ofQ (mq (lnkAB k B + 4))) :=
    fun z hz => bd_add (hsA_bdB k hz.2 hz.1) (bd_neg sh3_pi_le)
  obtain ⟨ωZ, dZ⟩ := zHm_der k B
  have d1 := mulD dA dZ (fun z hz => EA.bF B z hz.2) (fun z hz => EA.bF' B z hz.2) bZ bZ'
  have d2 := negD (ell_hdC dB (ofR R.pi) sh3_pi_le)
  have d := addD d1 d2
  exact ⟨_, _, _, hd_congrD d (fun z hz => lnk_DM_alg _ _ _ _ _) (fun _ _ => eqv_refl _), fun z hz =>
    bd_add (bd_add (bd_mul (EA.bF' B z hz.2) (bZ z hz)) (bd_mul (EA.bF B z hz.2) (bZ' z hz)))
      (bd_neg (bd_mul sh3_pi_le (EB.bF' B z hz.2)))⟩

/-- **`z ↦ D(z)M(z)` is uniformly continuous on `LAB k B`.** -/
theorem lnkDM_uc {M M' : Cx → Cx} (EM : Ent M M') (k B : Nat) :
    ∃ ω : Nat → Nat, ∀ j z w (hz : LAB k B z) (hw : LAB k B w), R.Le (norm (z + -w)) (R.ofQ (invSucc (ω j))) →
      R.Le (norm (lnkD k z hz.1 * M z + -(lnkD k w hw.1 * M w))) (R.ofQ (invSucc j)) := by
  obtain ⟨G', ω, C, hd, hC⟩ := lnkDM_der EM k B
  exact ⟨_, duc_of_der lab_respects (fun z w hz hw e => mul_respects (lnkD_congr e _ _) (EM.eF e)) hd hC⟩

/-- The Fourier integrand `G_n(z) = D(z)e^{−πi(2n+1)z}`. -/
def lnkG (n : Int) (k : Nat) (z : Cx) (hz : LA k z) : Cx := lnkD k z hz * lnkPh (-(2 * n + 1)) z

theorem lnkG_congr (n : Int) {k k' : Nat} {z z' : Cx} (e : Eqv z z') (hz : LA k z) (hz' : LA k' z') :
    Eqv (lnkG n k z hz) (lnkG n k' z' hz') :=
  mul_respects (lnkD_congr e hz hz') (exp_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl _) e))))

end Cx

end TDLean.Constructive
