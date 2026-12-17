/-
  TDLean.Constructive.CxGWTerms -- **W913: the arithmetic side of the explicit formula for an admissible weight**
  (move 10, family certificates).

  For an admissible weight `A` (`Cx.AdmW`, W909), on the right edge `rE t = 3/4 + it`, the W865–W868 terms made generic:
  * `Cx.gwFh_split`: the kernel integrand is `adW A (rE t)·splitE t` where `|ξ(rE t)| ≥ 1/(c+1)`;
  * `Cx.gW_rE_bd3`, `Cx.gpsiW_loc`, `Cx.gpsiW_dec`, **`Cx.gwPsi A`** `= ∫ adW A (rE t)·ψ(rE t) dt`;
  * **`Cx.gwInt0 A`** `= ∫ adW A (rE t) dt`, **`Cx.gwLogPi A`** `= −log π·gwInt0 A`;
  * **`Cx.gwPole A`** `= ∫ adW A (rE t)·(1/w + 1/(w − ½)) dt` and **`Cx.gwPole_val`**: `= π·(adW A 0 + adW A ½)` (residues
    at `0` and `½` on the rectangles `[−¼, ¾] × [−(N+1), N+1]`, oddness about `¼`, the bottom side `O(1/N)` by
    **`Cx.gW_hz`**);
  * **`Cx.gwLam A`** `= ∫ adW A (rE t)·L(2 rE t) dt` (`L = −ζ′/ζ`), `Cx.gwLam_sum` (`= Σ_{m ≤ M} gwPrimeT A m` when the
    terms beyond `M` vanish);
  * **`Cx.gWArith A`** `= gwPole A + gwLogPi A + gwPsi A − 2·gwLam A` and **`Cx.gedgeF_int`**: the right-edge line
    function integrates to `gWArith A`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGWPrime
import TDLean.Constructive.CxWeilArith
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The right-edge split -/

theorem gwFh_split (A : AdmW) {c m : Nat} (hm : 2 * (2 * c + 1) + 1 ≤ m) (t : R)
    (hX : R.Le (R.ofQ (invSucc c)) (norm (Xi (rE t)))) :
    Eqv (wFh (adW A) Xi Xid (m + 1) (rE t)) (adW A (rE t) * splitE t) :=
  mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) (kern0_inv hm hX)) (xi_split t ⟨c, hX⟩))

/-! ## The weight on the right edge -/

/-- **`‖(adW A)(3/4 + it)‖·(1 + |t|) ≤ 4·A.CH/(n+1)²`** for `|t| ≥ n`. -/
theorem gW_rE_bd3 (A : AdmW) {t : R} {n : Nat} (hn : R.Le (R.ofQ (mq n)) (R.abs t)) :
    R.Le (norm ((adW A) (rE t)) * (R.ofQ 1 + R.abs t)) (R.ofQ (mq (4 * A.CH) * (invSucc n * invSucc n))) := by
  refine R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (norm_respects (adW_rE A t)))
    (R.le_trans (R.ofQ_le (by decide)) (wp_le_add _ (R.abs_nonneg t)))) ?_
  generalize hz : (⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ : Cx) = z
  have hzre : R.Eqv z.re (R.ofQ (qr 2 0) * -t) := by rw [← hz]; exact R.eqv_refl _
  have hzim : R.Eqv z.im (R.ofQ (mq 1)) := by rw [← hz]; exact R.eqv_refl _
  have hd := A.dec z (R.le_trans (R.le_of_eqv (R.abs_respects hzim)) gw_im1)
  -- `1 + x² = 1 + 4a²`, `a = |t|`
  have eY : R.Eqv (R.ofQ 1 + z.re * z.re) (R.ofQ 1 + R.ofQ (mq 4) * (R.abs t * R.abs t)) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects hzre hzre)) ?_
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (abs_sq_eqv t))))
    exact RE.eqv [t] (e1 := .add (.const 1) (.mul (.mul (.const (qr 2 0)) (.neg (.var 0))) (.mul (.const (qr 2 0)) (.neg (.var 0)))))
      (e2 := .add (.const 1) (.mul (.const (mq 4)) (.mul (.var 0) (.var 0)))) fun v => by qrc
  generalize R.abs t = a at hn eY ⊢
  generalize R.ofQ 1 + z.re * z.re = Y at hd eY
  have ha0 : R.Le (R.ofQ 0) a := R.le_trans (R.ofQ_le (ofInt_nonneg n)) hn
  have h1a : R.Le (R.ofQ 0) (R.ofQ 1 + a) := R.le_trans (R.ofQ_le (by decide)) (wp_le_add _ ha0)
  have s1 := R.le_trans (sq1_le a) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm eY)))
  have s2 := R.le_trans (lin1_le a) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm eY)))
  have h2Y : R.Le (R.ofQ 0) (R.ofQ (mq 2) * Y) := R.le_trans h1a s2
  have s3 := rmul_le2 s1 s2 h2Y h1a
  have s4 : R.Le (R.ofQ (mq (n + 1))) (R.ofQ 1 + a) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (n + 1))) (e2 := .add (.const 1) (.const (mq n))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring))
      (R.add_le_add (R.le_refl _) hn)
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (mq (n + 1))) := R.ofQ_le (ofInt_nonneg _)
  have s5 : R.Le ((R.ofQ 1 + a) * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))))
      ((R.ofQ 1 + a) * ((R.ofQ 1 + a) * (R.ofQ 1 + a))) :=
    R.mul_le_mul_left' h1a (rmul_le2 s4 s4 h1a hq0)
  have hN := norm_nonneg (A.H z)
  have s6 : R.Le (norm (A.H z) * ((R.ofQ 1 + a) * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))))
      (R.ofQ (mq (4 * A.CH))) := by
    have e3 : R.Eqv ((R.ofQ 1 + a) * ((R.ofQ 1 + a) * (R.ofQ 1 + a))) ((R.ofQ 1 + a) * (R.ofQ 1 + a) * (R.ofQ 1 + a)) :=
      RE.eqv [R.ofQ 1 + a] (e1 := .mul (.var 0) (.mul (.var 0) (.var 0))) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 0))
        fun v => by qrc
    refine R.le_trans (R.mul_le_mul_left' hN (R.le_trans s5 (R.le_of_eqv e3))) ?_
    refine R.le_trans (R.mul_le_mul_left' hN s3) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (A.H z), Y] (e1 := .mul (.var 0) (.mul (.mul (.const (mq 2)) (.var 1))
      (.mul (.const (mq 2)) (.var 1)))) (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.mul (.var 1) (.var 1)))) fun v => by qrc))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) hd) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq 4)) (.const (mq A.CH))) (e2 := .const (mq (4 * A.CH))) fun v => by
      simp only [RE.ev]; generalize A.CH = c; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  generalize norm (A.H z) = X at s6 hN ⊢
  have e : R.Eqv (X * (R.ofQ 1 + a))
      (X * ((R.ofQ 1 + a) * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))) * R.ofQ (invSucc n * invSucc n)) :=
    RE.eqv [X, a] (e1 := .mul (.var 0) (.add (.const 1) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.mul (.add (.const 1) (.var 1)) (.mul (.const (mq (n + 1))) (.const (mq (n + 1))))))
      (.const (invSucc n * invSucc n))) fun v => by qrc
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_nonneg s6 (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _)
    (invSucc_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (4 * A.CH))) (.const (invSucc n * invSucc n)))
    (e2 := .const (mq (4 * A.CH) * (invSucc n * invSucc n))) fun v => by qrc

/-! ## The digamma term -/

/-- The kernel integrand `(adW A)·ξ′·kern(ξ)` at `rE t` is uniformly continuous on `|t| ≤ Aa`. -/
theorem gP1_uc (A : AdmW) (Aa k : Nat) (x y : R) (hx : R.Le (R.abs x) (R.ofQ (mq Aa))) (hy : R.Le (R.abs y) (R.ofQ (mq Aa)))
    (hxy : R.Le (R.abs (x + -y)) (R.ofQ (invSucc ((ucs_wFh ((adWEnt A).holo (rWA_bd Aa)) (xiHolo (rWA_bd Aa)) (mX Aa + 1)).1 k)))) :
    R.Le (norm (wFh (adW A) Xi Xid (mX Aa + 1) (rE x) + -wFh (adW A) Xi Xid (mX Aa + 1) (rE y))) (R.ofQ (invSucc k)) :=
  (ucs_wFh ((adWEnt A).holo (rWA_bd Aa)) (xiHolo (rWA_bd Aa)) (mX Aa + 1)).2 k (rE x) (rE y) (rWA_in hx) (rWA_in hy)
    (R.le_trans (rE_sub_norm x y) hxy)

/-- `−(adW A)·(1/w + 1/(w − 1/2)) + log π·(adW A) + 2·(adW A)·L(2w)` on the right edge. -/
abbrev gQfE (A : AdmW) (t : R) : Cx :=
  -((adW A) (rE t) * polE t) + (ofR R.lpi * (adW A) (rE t) + ofR (R.ofQ 2) * ((adW A) (rE t) * lamE t))

def gQfE_loc (A : AdmW) : (ω : Nat → Nat → Nat) ×' LocUC (gQfE A) ω :=
  have U3 := locuc_rE_ent (adWEnt A)
  have U2 := locuc_mul U3 polE_loc (adW_rE_bd0 A) polE_bd
  have U4 := locuc_congr (gwpF_sum A) (locuc_tsum (fun m => (gwpF_loc A m).2) (gwpF_tpb A))
  ⟨_, locuc_add (locuc_negf U2) (locuc_add (locuc_cmul (ofR R.lpi) U3) (locuc_cmul (ofR (R.ofQ 2)) U4))⟩

/-- On `|t| ≤ Aa`: `(adW A)·ψ = wFh (adW A) ξ ξ′ (mX Aa + 1) + (gQfE A)`. -/
theorem gpsiW_split (A : AdmW) {Aa : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq Aa))) :
    Eqv ((adW A) (rE t) * psiRE t) (wFh (adW A) Xi Xid (mX Aa + 1) (rE t) + (gQfE A) t) :=
  eqv_trans (psw_alg _ _ _ _ _) (add_respects (eqv_symm (gwFh_split A (Nat.le_refl _) t (xiE_low ht))) (eqv_refl _))

/-- **`t ↦ (adW A)(3/4 + it)·ψ(3/4 + it)` is locally uniformly continuous** (modulus as data). -/
def gpsiW_loc (A : AdmW) : (ω : Nat → Nat → Nat) ×' LocUC (fun t => (adW A) (rE t) * psiRE t) ω :=
  ⟨_, locuc_loc (gQfE_loc A).2 (g := fun Aa t => wFh (adW A) Xi Xid (mX Aa + 1) (rE t)) (gP1_uc A) (fun _ _ hx => (gpsiW_split A) hx)⟩

/-- **The decay of `(adW A)·ψ` on the right edge.** -/
theorem gpsiW_bd (A : AdmW) {t : R} {n : Nat} (hn : R.Le (R.ofQ (mq n)) (R.abs t)) :
    R.Le (norm ((adW A) (rE t) * psiRE t)) (R.ofQ (mq ((Kps + 1) * (4 * A.CH)) * (invSucc n * invSucc n))) := by
  have hW := (gW_rE_bd3 A) hn
  have hP := psiRE_bd t
  have ha := R.abs_nonneg t
  have hN := norm_nonneg ((adW A) (rE t))
  refine R.le_trans (norm_mul_le _ _) ?_
  generalize R.abs t = a at hW hP ha
  generalize norm ((adW A) (rE t)) = X at hW hN ⊢
  have h1 : R.Le (R.ofQ (mq Kps) + a) (R.ofQ (mq (Kps + 1)) * (R.ofQ 1 + a)) := by
    refine R.le_trans (wp_le_add _ (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
      fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.ofQ_le (by decide : Q.Le 0 1))
        (R.mul_nonneg (R.ofQ_le (ofInt_nonneg Kps)) ha)))) (R.le_of_eqv ?_)
    generalize Kps = K
    exact RE.eqv [a] (e1 := .add (.add (.const (mq K)) (.var 0)) (.add (.const 1) (.mul (.const (mq K)) (.var 0))))
      (e2 := .mul (.const (mq (K + 1))) (.add (.const 1) (.var 0))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  refine R.le_trans (R.mul_le_mul_left' hN (R.le_trans hP h1)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [X, a] (e1 := .mul (.var 0) (.mul (.const (mq (Kps + 1))) (.add (.const 1) (.var 1))))
    (e2 := .mul (.const (mq (Kps + 1))) (.mul (.var 0) (.add (.const 1) (.var 1)))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hW) (R.le_of_eqv ?_))
  generalize Kps = K
  generalize A.CH = c
  exact RE.eqv [] (e1 := .mul (.const (mq (K + 1))) (.const (mq (4 * c) * (invSucc n * invSucc n))))
    (e2 := .const (mq ((K + 1) * (4 * c)) * (invSucc n * invSucc n))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- **`t ↦ (adW A)(3/4 + it)·ψ(3/4 + it)` has two-sided decay.** -/
def gpsiW_dec (A : AdmW) : (K : Nat) ×' TDecay (fun t => (adW A) (rE t) * psiRE t) K :=
  ⟨(Kps + 1) * (4 * A.CH), fun n u hu => R.le_trans ((gpsiW_bd A) hu) (R.le_of_eqv (R.eqv_trans
    (RE.eqv [] (e1 := .const (mq ((Kps + 1) * (4 * A.CH)) * (invSucc n * invSucc n)))
      (e2 := .mul (.const (mq ((Kps + 1) * (4 * A.CH)))) (.const (invSucc n * invSucc n))) fun v => by
        simp only [RE.ev]; exact Q.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv n)))))⟩

/-- **The digamma term of the explicit formula**: `(gwPsi A) = ∫_ℝ (adW A)(3/4 + it)·ψ(3/4 + it) dt`. -/
def gwPsi (A : AdmW) : Cx := LInt (fun t => (adW A) (rE t) * psiRE t) (gpsiW_loc A).2 (gpsiW_dec A).2

/-! ## The log pi term -/

def gw0_loc (A : AdmW) : (ω : Nat → Nat → Nat) ×' LocUC (fun t => (adW A) (rE t)) ω := ⟨_, locuc_rE_ent (adWEnt A)⟩

theorem gw0_dec (A : AdmW) : TDecay (fun t => (adW A) (rE t)) A.CH := fun n u hu =>
  R.le_trans (adW_rE_bd A hu) (R.le_of_eqv (R.eqv_trans
    (RE.eqv [] (e1 := .const (mq A.CH * (invSucc n * invSucc n))) (e2 := .mul (.const (mq A.CH)) (.const (invSucc n * invSucc n)))
      fun v => by simp only [RE.ev]; exact Q.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv n)))))

/-- **`∫_ℝ (adW A)(3/4 + it) dt`.** -/
def gwInt0 (A : AdmW) : Cx := LInt (fun t => (adW A) (rE t)) (gw0_loc A).2 (gw0_dec A)

theorem gw1_pt (A : AdmW) (t : R) : Eqv ((adW A) (rE t)) ((adW A) (rE t) * npow (rE t + rE t) 0) :=
  eqv_symm (eqv_trans (mul_respects (eqv_refl _) (npow_zeroW _)) (mul_one_eqv _))

/-- **The `log π` term**: `(gwLogPi A) = −log π·∫_ℝ (adW A)(3/4 + it) dt`. -/
def gwLogPi (A : AdmW) : Cx := -(ofR R.lpi * (gwInt0 A))

/-! ## The pole term -/

def gpol_loc (A : AdmW) : (ω : Nat → Nat → Nat) ×' LocUC (fun t => (adW A) (rE t) * polE t) ω :=
  ⟨_, locuc_mul (locuc_rE_ent (adWEnt A)) polE_loc (adW_rE_bd0 A) polE_bd⟩

theorem gpol_dec (A : AdmW) : TDecay (fun t => (adW A) (rE t) * polE t) (A.CH * 16) := fun n u hu =>
  R.le_trans (R.le_trans (norm_mul_le _ _) (rmul_le2 (adW_rE_bd A hu) (polE_bd u)
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))) (norm_nonneg _)))
    (R.le_of_eqv (R.eqv_trans
      (RE.eqv [] (e1 := .mul (.const (mq A.CH * (invSucc n * invSucc n))) (.const (mq 16)))
        (e2 := .mul (.const (mq (A.CH * 16))) (.const (invSucc n * invSucc n))) fun v => by
          simp only [RE.ev]; generalize A.CH = c; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv n)))))

/-- **The pole term**: `(gwPole A) = ∫_ℝ (adW A)(3/4 + it)·(1/w + 1/(w − 1/2)) dt`, `w = 3/4 + it`. -/
def gwPole (A : AdmW) : Cx := LInt (fun t => (adW A) (rE t) * polE t) (gpol_loc A).2 (gpol_dec A)

/-! ## The pole term by residues -/

/-- **`|(adW A)(x + iy)| ≤ A.CH/(N+1)`** for `−1/4 ≤ x ≤ 3/4`, `|y| ≥ N + 1`. -/
theorem gW_hz (A : AdmW) {z : Cx} {N : Nat} (h1 : R.Le (R.ofQ (-invSucc 3)) z.re) (h2 : R.Le z.re (R.ofQ (invSucc 3 + invSucc 1)))
    (hy : R.Le (R.ofQ (mq (N + 1))) (R.abs z.im)) : R.Le (norm ((adW A) z)) (R.ofQ (mq A.CH * invSucc N)) := by
  have e : Eqv (wC * z + wD) ⟨R.ofQ (mq 2) * z.im, R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)⟩ :=
    ⟨RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const (-mq 2)) (.var 1)))) (.const 0))
        (e2 := .mul (.const (mq 2)) (.var 1)) fun v => by qrc,
      RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.var 1)) (.mul (.const (-mq 2)) (.var 0))) (.const (invSucc 1)))
        (e2 := .add (.const (invSucc 1)) (.neg (.mul (.const (mq 2)) (.var 0)))) fun v => by qrc⟩
  have hT : Eqv ((adW A) z) (A.H ⟨R.ofQ (mq 2) * z.im, R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)⟩) := A.ent.eF e
  refine R.le_trans (R.le_of_eqv (norm_respects hT)) ?_
  generalize hu : (⟨R.ofQ (mq 2) * z.im, R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)⟩ : Cx) = u
  have hure : R.Eqv u.re (R.ofQ (mq 2) * z.im) := by rw [← hu]; exact R.eqv_refl _
  have huim : R.Eqv u.im (R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)) := by rw [← hu]; exact R.eqv_refl _
  -- `|Im u| ≤ 1`
  have hm2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg 2)
  have a1 : R.Le u.im (R.ofQ (mq 1)) := by
    refine R.le_trans (R.le_of_eqv huim) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg
      (R.mul_le_mul_left' hm2 h1))) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.mul (.const (mq 2)) (.const (-invSucc 3)))))
      (e2 := .const (mq 1)) fun v => by simp only [RE.ev]; decide
  have a2 : R.Le (-u.im) (R.ofQ (mq 1)) := by
    refine R.le_trans (R.le_of_eqv (R.neg_respects huim)) (R.le_trans (R.le_of_eqv (RE.eqv [z.re]
      (e1 := .neg (.add (.const (invSucc 1)) (.neg (.mul (.const (mq 2)) (.var 0)))))
      (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.const (invSucc 1)))) fun v => by qrc))
      (R.le_trans (R.add_le_add (R.mul_le_mul_left' hm2 h2) (R.le_refl _)) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.mul (.const (mq 2)) (.const (invSucc 3 + invSucc 1))) (.neg (.const (invSucc 1))))
      (e2 := .const (mq 1)) fun v => by simp only [RE.ev]; decide
  have him := R.abs_le_of_both a1 a2
  have hd := A.dec u him
  -- `N + 1 ≤ 1 + (Re u)²`
  have hab : R.Le (R.ofQ (mq (N + 1))) (R.abs u.re) := by
    refine R.le_trans hy (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.abs z.im] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.abs_nonneg z.im)))
      (R.le_of_eqv ?_))
    refine R.eqv_trans ?_ (R.eqv_symm (R.eqv_trans (R.abs_respects hure) (R.abs_mul_eqv _ _)))
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_symm (R.eqv_trans (RE.eqv [] (e1 := .abs (.const (mq 2)))
      (e2 := .const (Q.abs (mq 2))) fun _ => Q.eqv_refl _) (R.ofQ_eqv (show Q.Eqv (Q.abs (mq 2)) (mq 2) by decide))))
      (R.eqv_refl _))
    exact RE.eqv [R.abs z.im] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc
  have hsq := sq_ge (ofInt_nonneg _) hab
  have hY : R.Le (R.ofQ (mq (N + 1))) (R.ofQ 1 + u.re * u.re) :=
    R.le_trans (R.ofQ_le (sq_ge_succ N)) (R.le_trans hsq (R.le_trans (R.le_of_eqv (RE.eqv [u.re * u.re]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _)
      (R.ofQ_le (by decide : Q.Le 0 1))) (R.le_of_eqv (RE.eqv [u.re * u.re] (e1 := .add (.var 0) (.const 1))
      (e2 := .add (.const 1) (.var 0)) fun v => by qrc)))))
  generalize R.ofQ 1 + u.re * u.re = Y at hd hY
  have hY1 : R.Le (R.ofQ 1) Y := R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le 1 (mq 1)) (mq_le_of (Nat.le_add_left 1 N)))) hY
  have hYY : R.Le (R.ofQ (mq (N + 1))) (Y * Y) := R.le_trans hY (sq_ge_self hY1)
  have hN := norm_nonneg (A.H u)
  have h3 : R.Le (norm (A.H u) * R.ofQ (mq (N + 1))) (R.ofQ (mq A.CH)) :=
    R.le_trans (R.mul_le_mul_left' hN hYY) hd
  generalize norm (A.H u) = X at h3 hN
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.mul (.var 0) (.const (mq (N + 1)))) (.const (invSucc N))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_nonneg h3 (R.ofQ_le (invSucc_nonneg _))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq A.CH)) (.const (invSucc N))) (e2 := .const (mq A.CH * invSucc N)) fun v => by qrc

/-- The integrand `(adW A)·(kern₀ + kern_{1/2})`. -/
abbrev gGP (A : AdmW) (z : Cx) : Cx := (adW A) z * kern 0 0 8 z + (adW A) z * kern hfQ 0 8 z

theorem gGP_resp (A : AdmW) {a b : Cx} (h : Eqv a b) : Eqv ((gGP A) a) ((gGP A) b) :=
  add_respects (mul_respects ((adWEnt A).eF h) (kern_respects _ _ _ h)) (mul_respects ((adWEnt A).eF h) (kern_respects _ _ _ h))

theorem gGP_odd (A : AdmW) (z : Cx) : Eqv ((gGP A) (hf + -z)) (-(gGP A) z) :=
  eqv_trans (add_respects (mul_respects (adW_refl A z) (kern_refl0 8 z)) (mul_respects (adW_refl A z) (kern_refl1 8 z)))
    (gp_alg _ _ _)

def gucs_tk (A : AdmW) {N : Nat} (px : Q) (hb : ∀ z, (rWP N).In z → PBox px 0 (N + 2) z) :
    {ω : Nat → Nat // UCS (rWP N).In (fun z => (adW A) z * kern px 0 8 z) ω} :=
  ⟨_, ucs_mul ((adWEnt A).holo (rWP_bd N)).uF ((kern_ucs px 0 8 (N + 2)).mono hb) ((adWEnt A).holo (rWP_bd N)).bF
    (fun z hz => kern_bd_box (hb z hz))⟩

theorem gcif0 (A : AdmW) (N : Nat) :
    Eqv (rint (fun z => (adW A) z * kern 0 0 (7 + 1) z) (rWP N) ((gucs_tk A) 0 (fun _ hz => pbox0 hz)).2 (rWP_bd N))
      (c2pi * (adW A) (ctr 0 0)) :=
  rect_cif (fun e => (adWEnt A).eF e) ((adWEnt A).holo (rWP_bd N)).uF ((adWEnt A).holo (rWP_bd N)).der
    ((adWEnt A).holo (rWP_bd N)).bF (fun z hz => ((adWEnt A).holo (rWP_bd N)).bF' z hz) (Nat.le_add_left 1 N)
    (C := 1) (by decide) (by decide) (rWP N) (fun _ h => h) (rWP_bd N) (fun _ hz => pbox0 hz)
    (show Q.Lt (-invSucc 3) (0 + -invSucc 7) by decide) (show Q.Lt (0 + invSucc 7) (invSucc 3 + invSucc 1) by decide)
    (y_lt1 N) (y_lt2 N) _

theorem gcif1 (A : AdmW) (N : Nat) :
    Eqv (rint (fun z => (adW A) z * kern hfQ 0 (7 + 1) z) (rWP N) ((gucs_tk A) hfQ (fun _ hz => pbox1 hz)).2 (rWP_bd N))
      (c2pi * (adW A) (ctr hfQ 0)) :=
  rect_cif (fun e => (adWEnt A).eF e) ((adWEnt A).holo (rWP_bd N)).uF ((adWEnt A).holo (rWP_bd N)).der
    ((adWEnt A).holo (rWP_bd N)).bF (fun z hz => ((adWEnt A).holo (rWP_bd N)).bF' z hz) (Nat.le_add_left 1 N)
    (C := 1) (by decide) (by decide) (rWP N) (fun _ h => h) (rWP_bd N) (fun _ hz => pbox1 hz)
    (show Q.Lt (-invSucc 3) (hfQ + -invSucc 7) by decide) (show Q.Lt (hfQ + invSucc 7) (invSucc 3 + invSucc 1) by decide)
    (y_lt1 N) (y_lt2 N) _

def gucs_GP (A : AdmW) (N : Nat) : {ω : Nat → Nat // UCS (rWP N).In (gGP A) ω} :=
  ⟨_, ucs_add ((gucs_tk A) 0 (fun _ hz => pbox0 hz)).2 ((gucs_tk A) hfQ (fun _ hz => pbox1 hz)).2⟩

/-- **`∮_{∂R_N} (adW A)·(kern₀ + kern_{1/2}) = 2πi ((adW A)(0) + (adW A)(1/2))`.** -/
theorem gcifP (A : AdmW) (N : Nat) :
    Eqv (rint (gGP A) (rWP N) ((gucs_GP A) N).2 (rWP_bd N)) (c2pi * ((adW A) (ctr 0 0) + (adW A) (ctr hfQ 0))) :=
  eqv_trans (rint_add _ _ _ _) (eqv_trans (add_respects ((gcif0 A) N) ((gcif1 A) N))
    (CE.eqv [c2pi, (adW A) (ctr 0 0), (adW A) (ctr hfQ 0)] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
      (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)))

theorem gGP_rE (A : AdmW) (t : R) : Eqv ((gGP A) (rE t)) ((adW A) (rE t) * polE t) :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) (k0_rE t)) (mul_respects (eqv_refl _) (k1_rE t)))
    (CE.eqv [(adW A) (rE t), inv (rE t) ⟨3, FD_apart0 (rE_fd t)⟩, inv (rE t + -hf) ⟨3, (rE_fd t).2.2⟩]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (e2 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (fun v => by cering) (fun v => by cering))

/-- The right edge of `∮_{∂R_N}` is `i·∫_{−(N+1)}^{N+1} (adW A)·(1/w + 1/(w − 1/2))`. -/
theorem gright_W (A : AdmW) (N : Nat) :
    Eqv (intI (fun t => (gGP A) (vp (rWP N).x2 (rWP N).y1 (rWP N).y2 t) * cI)
        (vp_uci ((gucs_GP A) N).2 (Q.le_of_lt (rWP N).hx) (Q.le_refl _) (N + 1)) (rWP_bd N).y1 (rWP_bd N).y2)
      (cI * intI (fun t => (adW A) (rE t) * polE t) ((gpol_loc A).2 (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))) := by
  have U := locuc_cmul cI (gpol_loc A).2
  refine eqv_trans (intI_congr_on _ (U (N + 1)) (rWP_bd N).y1 (rWP_bd N).y2 (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))
    (Q.le_of_lt (negmq_lt_mq N)) fun q h0 h1 => ?_) (intI_cmul cI ((gpol_loc A).2 (N + 1)) (U (N + 1)) _ _)
  have ev : Eqv (vp (rWP N).x2 (rWP N).y1 (rWP N).y2 (R.ofQ q)) (rE (R.ofQ q)) := ⟨R.eqv_refl _, clamp_self h0 h1⟩
  exact eqv_trans (mul_respects (eqv_trans ((gGP_resp A) ev) ((gGP_rE A) _)) (eqv_refl _)) (mul_comm _ _)

theorem gGP_hz_bd (A : AdmW) {N : Nat} (t : R) :
    R.Le (norm ((gGP A) (hp (rWP N).y1 (rWP N).x1 (rWP N).x2 t))) (R.ofQ (mq (32 * A.CH) * invSucc N)) := by
  have hre1 : R.Le (R.ofQ (-invSucc 3)) (hp (rWP N).y1 (rWP N).x1 (rWP N).x2 t).re := R.clampQ_lo _ _ _
  have hre2 : R.Le (hp (rWP N).y1 (rWP N).x1 (rWP N).x2 t).re (R.ofQ (invSucc 3 + invSucc 1)) :=
    R.clampQ_hi (Q.le_of_lt (rWP N).hx) _
  have him : R.Le (R.ofQ (mq (N + 1))) (R.abs (hp (rWP N).y1 (rWP N).x1 (rWP N).x2 t).im) := by
    show R.Le _ (R.abs (R.ofQ (-mq (N + 1))))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (N + 1))) (e2 := .neg (.const (-mq (N + 1))))
      fun v => by qrc)) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))
  have hW := (gW_hz A) hre1 hre2 him
  have hfar : ∀ px : Q, Far px 0 7 (hp (rWP N).y1 (rWP N).x1 (rWP N).x2 t) := fun px =>
    Or.inr (R.le_trans (R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le (invSucc 7) (mq 1))
      (mq_le_of (Nat.le_add_left 1 N)))) him) (R.le_of_eqv (R.abs_respects (RE.eqv [(hp (rWP N).y1 (rWP N).x1 (rWP N).x2 t).im]
        (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qrc))))
  have hk0 := kern_far_bd (hfar 0)
  have hk1 := kern_far_bd (hfar hfQ)
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le _ _)
    (rmul_le2 hW hk0 (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (norm_nonneg _)))
    (R.le_trans (norm_mul_le _ _) (rmul_le2 hW hk1 (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
      (norm_nonneg _)))) (R.le_of_eqv ?_))
  generalize A.CH = c
  exact RE.eqv [] (e1 := .add (.mul (.const (mq c * invSucc N)) (.const (mq (2 * (7 + 1)))))
      (.mul (.const (mq c * invSucc N)) (.const (mq (2 * (7 + 1))))))
    (e2 := .const (mq (32 * c) * invSucc N)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem gbottom_W (A : AdmW) (N : Nat) :
    R.Le (norm (intI (fun t => (gGP A) (hp (rWP N).y1 (rWP N).x1 (rWP N).x2 t))
        (hp_uci ((gucs_GP A) N).2 (Q.le_refl _) (Q.le_of_lt (rWP N).hy) (N + 1)) (rWP_bd N).x1 (rWP_bd N).x2))
      (R.ofQ (mq (64 * A.CH) * invSucc N)) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq (32 * A.CH) * invSucc N)) :=
    R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  refine R.le_trans (intI_bound_R _ _ _ hc fun y _ => (gGP_hz_bd A) y) (R.le_of_eqv ?_)
  show R.Eqv (_ * R.ofQ (Q.abs (invSucc 3 + invSucc 1 - -invSucc 3)) + _ * R.ofQ (Q.abs (invSucc 3 + invSucc 1 - -invSucc 3))) _
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (show Q.Eqv (Q.abs (invSucc 3 + invSucc 1 -
    -invSucc 3)) 1 by decide))) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (show Q.Eqv (Q.abs (invSucc 3 + invSucc 1 -
    -invSucc 3)) 1 by decide)))) ?_
  generalize A.CH = c
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (32 * c) * invSucc N)) (.const 1)) (.mul (.const (mq (32 * c) * invSucc N))
      (.const 1))) (e2 := .const (mq (64 * c) * invSucc N)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- **The pole term by residues**: `∫_ℝ (adW A)(3/4 + it)·(1/w + 1/(w − 1/2)) dt = π·((adW A)(0) + (adW A)(1/2))`. -/
theorem gwPole_val (A : AdmW) : Eqv (gwPole A) (ofR R.pi * ((adW A) (ctr 0 0) + (adW A) (ctr hfQ 0))) := by
  refine pole_alg (edge_lim (gpol_loc A).2 (gpol_dec A) (C := 64 * A.CH) fun N => ⟨_, _, ?_, (gbottom_W A) N, eqv_refl _⟩)
  exact eqv_trans (eqv_symm ((gcifP A) N)) (eqv_trans (rint_odd (fun e => (gGP_resp A) e) (gGP_odd A)
    (show Q.Eqv (hfQ - (invSucc 3 + invSucc 1)) (-invSucc 3) by decide)
    (show Q.Eqv (hfQ - -invSucc 3) (invSucc 3 + invSucc 1) by decide) (ys_eqv N) (ys_eqv' N) ((gucs_GP A) N).2 (rWP_bd N))
    (add_respects (add_respects (eqv_refl _) ((gright_W A) N)) (add_respects (eqv_refl _) ((gright_W A) N))))

/-! ## The arithmetic side -/

/-- **The kernel integrand on the right edge** (the line function of `Cx.gwFh_split A`). -/
abbrev gedgeF (A : AdmW) (t : R) : Cx := (adW A) (rE t) * splitE t

/-- The four pieces. -/
abbrev gedgeG (A : AdmW) (t : R) : Cx :=
  (adW A) (rE t) * polE t + (-(ofR R.lpi) * (adW A) (rE t) + ((adW A) (rE t) * psiRE t + -(ofR (R.ofQ 2)) * ((adW A) (rE t) * lamE t)))

theorem gedgeF_pt (A : AdmW) (t : R) : Eqv ((gedgeF A) t) ((gedgeG A) t) := ea_alg _ _ _ _ _

def glam_loc (A : AdmW) : (ω : Nat → Nat → Nat) ×' LocUC (fun t => (adW A) (rE t) * lamE t) ω :=
  ⟨_, locuc_congr (gwpF_sum A) (locuc_tsum (fun m => (gwpF_loc A m).2) (gwpF_tpb A))⟩

theorem glam_dec (A : AdmW) : TDecay (fun t => (adW A) (rE t) * lamE t) (A.CH * (2 * (8 * 1 + 8)) * (2 * 1 + 1 + 2)) :=
  decay_congr (gwpF_sum A) (tdecay_tsum (gwpF_tpb A))

def gedgeG_loc (A : AdmW) : (ω : Nat → Nat → Nat) ×' LocUC (gedgeG A) ω :=
  ⟨_, locuc_add (gpol_loc A).2 (locuc_add (locuc_cmul _ (gw0_loc A).2) (locuc_add (gpsiW_loc A).2 (locuc_cmul _ (glam_loc A).2)))⟩

def gedgeG_dec (A : AdmW) : (K : Nat) ×' TDecay (gedgeG A) K :=
  ⟨_, tdecay_add' (gpol_dec A) (tdecay_add' (decay_cmul _ (gw0_dec A)) (tdecay_add' (gpsiW_dec A).2 (decay_cmul _ (glam_dec A))))⟩

/-- Continuity data of the right-edge line function. -/
def gedgeF_loc (A : AdmW) : (ω : Nat → Nat → Nat) ×' LocUC (gedgeF A) ω :=
  ⟨_, locuc_congr (fun t => eqv_symm ((gedgeF_pt A) t)) (gedgeG_loc A).2⟩

/-- Decay data of the right-edge line function. -/
def gedgeF_dec (A : AdmW) : (K : Nat) ×' TDecay (gedgeF A) K :=
  ⟨_, decay_congr (fun t => eqv_symm ((gedgeF_pt A) t)) (gedgeG_dec A).2⟩

/-- **The prime term on the right edge**: `gwLam A = ∫_ℝ adW A (3/4 + it)·L(3/2 + 2it) dt`. -/
def gwLam (A : AdmW) : Cx := LInt (fun t => adW A (rE t) * lamE t) (glam_loc A).2 (glam_dec A)

/-- **`gwLam A = Σ_{m ≤ M} gwPrimeT A m`** when the prime terms beyond `M` vanish. -/
theorem gwLam_sum (A : AdmW) {M : Nat} (hz : ∀ m, M < m → Eqv (gwPrimeT A m) (ofR (R.ofQ 0))) :
    Eqv (gwLam A) (dsum (gwPrimeT A) M) :=
  gprime_sum A hz (glam_loc A).2 (glam_dec A)

/-- **The arithmetic side for an admissible weight**: `gwPole A + gwLogPi A + gwPsi A − 2·gwLam A`. -/
def gWArith (A : AdmW) : Cx := gwPole A + gwLogPi A + gwPsi A + -(ofR (R.ofQ 2) * gwLam A)

/-- **`∫_ℝ gedgeF A = gWArith A`.** -/
theorem gedgeF_int (A : AdmW) : Eqv (LInt (gedgeF A) (gedgeF_loc A).2 (gedgeF_dec A).2) (gWArith A) := by
  have c0 := LInt_congr (gedgeF_loc A).2 (gedgeF_dec A).2 (gedgeG_loc A).2 (gedgeG_dec A).2 (gedgeF_pt A)
  have U2 := locuc_cmul (-(ofR R.lpi)) (gw0_loc A).2
  have D2 := decay_cmul (-(ofR R.lpi)) (gw0_dec A)
  have U4 := locuc_cmul (-(ofR (R.ofQ 2))) (glam_loc A).2
  have D4 := decay_cmul (-(ofR (R.ofQ 2))) (glam_dec A)
  have U34 := locuc_add (gpsiW_loc A).2 U4
  have D34 := tdecay_add' (gpsiW_dec A).2 D4
  have U234 := locuc_add U2 U34
  have D234 := tdecay_add' D2 D34
  have a1 := LInt_add' (gpol_loc A).2 (gpol_dec A) U234 D234 (gedgeG_loc A).2 (gedgeG_dec A).2
  have a2 := LInt_add' U2 D2 U34 D34 U234 D234
  have a3 := LInt_add' (gpsiW_loc A).2 (gpsiW_dec A).2 U4 D4 U34 D34
  have m2 := LInt_cmul (-(ofR R.lpi)) (gw0_loc A).2 (gw0_dec A) U2 D2
  have m4 := LInt_cmul (-(ofR (R.ofQ 2))) (glam_loc A).2 (glam_dec A) U4 D4
  refine eqv_trans c0 (eqv_trans a1 (eqv_trans (add_respects (eqv_refl _) (eqv_trans a2 (add_respects m2
    (eqv_trans a3 (add_respects (eqv_refl _) m4))))) ?_))
  exact wa_alg _ _ _ _ _

end Cx

end TDLean.Constructive
