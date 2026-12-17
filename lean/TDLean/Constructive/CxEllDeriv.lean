/-
  TDLean.Constructive.CxEllDeriv -- **C3-2b: termwise derivatives of the theta series at complex
  argument**, on the strips `|Im x| ≤ B`, of every order, choice-free.

  * The `p`-th termwise derivative of a theta term is `Cx.ellK p w j x = (ij)^p e^{−πwj²/4} e^{ijx}`.
  * **The weighted Gaussian bound** (`Cx.ellTm_wbd`): for `|Im x| ≤ B` and `c : ℕ`,
    `‖e^{−πwj²/4}e^{ijx}‖ · e^{c|j|} ≤ 2e^{(B+c)²+1} e^{−π(j²+1)/8}`, from `ell_expo` with the shifted
    imaginary part `Im x − c·sgn j`. With `|j| ≤ e^{|j|}` it dominates `ellK p` (`Cx.ellK_le`) and the
    second-order remainders `‖ellK p(x+h) − ellK p(x) − ellK (p+1)(x)·h‖ ≤ ‖h‖² e^{(p+3)|j|}‖ellTm‖`
    (`Cx.ellK_rem`, from `exp_rem_sharp`).
  * A theta family `Cx.EllFam` is a sign `σ`, an index map `φ` (`2n` or `2n+1`) and a weight `w ∈ {1, 2}`;
    `Cx.ellD F p x = Σ_n σ(n) ellK p w (φ n) x`. **`Cx.ellD_hasDeriv`**: on `|Im x| ≤ B`,
    `ellD F p` has the derivative `ellD F (p+1)` (by `series_hasDeriv`), with an explicit modulus, and
    `‖ellD F p x‖ ≤ ellDB F p B` there (`Cx.ellD_bd`).
  * The six families give `θ₃, θ₂, θ₄, θ̃₃, θ̃₂` and `iθ₁` (`Cx.ellD3_eq`, …, `Cx.ellD1_eq`), so
    **`θ_k' = ellTh_kd`, `θ_k'' = ellTh_kdd`** (`Cx.ellTh1_hasDeriv`, `Cx.ellTh1d_hasDeriv`, …), with
    `θ₁' = −i·ellD F₁ 1`, `θ₁'' = −i·ellD F₁ 2`.
  * `θ₃'(0) = 0` (`Cx.ellTh3d_zero`): the derivative series of an even family is odd at `0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllSym
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Strips -/

/-- The strip `|Im x| ≤ B`. -/
abbrev ImB (B : Nat) (x : Cx) : Prop := R.Le (R.abs x.im) (R.ofQ (mq B))

theorem imB_cxM (x : Cx) : ImB (cxM x) x := R.le_trans (abs_im_le x) (norm_le_cxM x)

theorem imB_respects {B : Nat} {x y : Cx} (e : Eqv x y) (h : ImB B x) : ImB B y :=
  R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm e.2)) h

theorem ell_mq_add (B C : Nat) : R.Eqv (R.ofQ (mq B) + R.ofQ (mq C)) (R.ofQ (mq (B + C))) :=
  RE.eqv [] (e1 := .add (.const (mq B)) (.const (mq C))) (e2 := .const (mq (B + C))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring

theorem imB_add {B C : Nat} {x c : Cx} (hx : ImB B x) (hc : ImB C c) : ImB (B + C) (x + c) :=
  R.le_trans (R.abs_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add hx hc) (ell_mq_add B C))

theorem imB_neg {B : Nat} {x : Cx} (hx : ImB B x) : ImB B (-x) :=
  R.le_of_eqv_of_le (R.abs_neg_eqv x.im) hx

theorem imB_mono {B C : Nat} (h : B ≤ C) {x : Cx} (hx : ImB B x) : ImB C x :=
  R.le_trans hx (R.ofQ_le (ofInt_le (Int.ofNat_le.2 h)))

theorem imB_shift {B : Nat} {x : Cx} (hx : ImB B x) (M : Nat) : ImB B (x + ofR (R.ofQ (invSucc M))) :=
  R.le_of_eqv_of_le (R.abs_respects (RE.eqv [x.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
    fun v => by qrell)) hx

/-! ## The weighted Gaussian bound -/

/-- The weight `e^{c|j|}`. -/
abbrev ellW (c : Nat) (j : Int) : R := R.exp (R.ofQ (mq (c * j.natAbs)))

theorem ellW_nn (c : Nat) (j : Int) : R.Le (R.ofQ 0) (ellW c j) := R.exp_nonneg _

-- Rational identities over a variable `N` (instantiated at `|j|`; `push_cast` on `natAbs` would leak choice).
theorem ell_mqN_add (a b N : Nat) : R.Eqv (R.ofQ (mq (a * N)) + R.ofQ (mq (b * N))) (R.ofQ (mq ((a + b) * N))) :=
  RE.eqv [] (e1 := .add (.const (mq (a * N))) (.const (mq (b * N)))) (e2 := .const (mq ((a + b) * N)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring

theorem ell_mqN_one (N : Nat) : R.Eqv (R.ofQ (mq N) * R.ofQ 1) (R.ofQ (mq N)) :=
  RE.eqv [] (e1 := .mul (.const (mq N)) (.const 1)) (e2 := .const (mq N)) fun v => by qrell

theorem ell_mqN_zadd (N : Nat) : R.Eqv (R.ofQ (mq N)) (R.ofQ 0 + R.ofQ (mq N)) :=
  RE.eqv [] (e1 := .const (mq N)) (e2 := .add (.const 0) (.const (mq N))) fun v => by qrell

theorem ellW_mul (a b : Nat) (j : Int) : R.Eqv (ellW a j * ellW b j) (ellW (a + b) j) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (ell_mqN_add a b j.natAbs))

theorem ell_absj_le (j : Int) : R.Le (R.ofQ (mq j.natAbs)) (ellW 1 j) := by
  refine R.le_trans ?_ (R.one_add_le_exp (R.ofQ_le (ofInt_nonneg _)))
  rw [Nat.one_mul]
  exact R.le_of_eqv_of_le (ell_mqN_zadd j.natAbs) (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.le_refl _))

theorem ell_sgn_abs (j : Int) (c : Nat) : ((c : Int) * j.sign).natAbs ≤ c := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  rcases Int.sign_trichotomy j with h | h | h <;> rw [h]
  · exact Nat.le_of_eq (Nat.mul_one c)
  · exact Nat.le_of_eq_of_le (Nat.mul_zero c) (Nat.zero_le c)
  · exact Nat.le_of_eq (Nat.mul_one c)
where Nat.le_of_eq_of_le {a b c : Nat} (h : a = b) (h' : b ≤ c) : a ≤ c := h ▸ h'

theorem ell_sgn_mul (j : Int) (c : Nat) : j * ((c : Int) * j.sign) = ((c * j.natAbs : Nat) : Int) := by
  rw [Int.natCast_mul, ← Int.mul_sign_self j]; iring

/-- The exponent with the shifted imaginary part. -/
theorem ell_wre (j s : Int) (c : Nat) (hjs : j * s = ((c * j.natAbs : Nat) : Int)) (x : Cx) :
    R.Eqv ((ofZ j * (cI * x)).re + R.ofQ (mq (c * j.natAbs))) (-(R.ofQ (ofInt j) * (x.im + -R.ofQ (ofInt s)))) := by
  refine R.eqv_trans (R.add_respects (ell_re j x) (R.eqv_refl _)) ?_
  have e : mq (c * j.natAbs) = ofInt (j * s) := by rw [hjs]
  rw [e]
  exact RE.eqv [x.im] (e1 := .add (.neg (.mul (.const (ofInt j)) (.var 0))) (.const (ofInt (j * s))))
    (e2 := .neg (.mul (.const (ofInt j)) (.add (.var 0) (.neg (.const (ofInt s)))))) fun v => by qrell

theorem ell_wc_alg (_E : Nat) (X Y Z : R) :
    R.Eqv (X * (R.ofQ (mq 2) * Y) * Z) (R.ofQ (mq 2) * (X * (Y * Z))) :=
  RE.eqv [X, Y, Z] (e1 := .mul (.mul (.var 0) (.mul (.const (mq 2)) (.var 1))) (.var 2))
    (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.mul (.var 1) (.var 2)))) fun v => by qrell

/-- **The weighted term bound**: `‖e^{−πwj²/4}e^{ijx}‖ e^{c|j|} ≤ 2e^{(B+c)²+1}e^{−π(j²+1)/8}` on `|Im x| ≤ B`. -/
theorem ellTm_wbd {w : Int} (hw : 1 ≤ w) {B : Nat} (c : Nat) {x : Cx} (hx : ImB B x) (j : Int) :
    R.Le (norm (ellTm w j x) * ellW c j)
      (R.ofQ (mq (ellC (B + c))) * norm (gq (R.ofQ (invSucc 7)) (j * j + 1))) := by
  have hD : 0 ≤ (w - 1) * (j * j) := Int.mul_nonneg (by omega) (bsq_nn j)
  have hN : w * (j * j) = j * j + (w - 1) * (j * j) := by iring
  have hs : R.Le (R.abs (R.ofQ (ofInt ((c : Int) * j.sign)))) (R.ofQ (mq c)) :=
    abs_ofQ_le (by
      unfold Q.Le Q.abs mq ofInt
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (ell_sgn_abs j c)) (Int.natCast_nonneg _))
  have ht : R.Le (R.abs (x.im + -R.ofQ (ofInt ((c : Int) * j.sign)))) (R.ofQ (mq (B + c))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add hx
      (R.le_of_eqv_of_le (R.abs_neg_eqv _) hs)) (ell_mq_add B c))
  have ex := ell_expo j _ hD ht
  have hE : R.Le (R.exp (R.ofQ (mq ((B + c) * (B + c) + 1)))) (R.ofQ (mq (eB ((B + c) * (B + c) + 1)))) :=
    R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)
  change R.Le (norm (gq (R.ofQ (invSucc 3)) (w * (j * j)) * ellPh j x) * ellW c j) _
  rw [hN]
  have h1 : R.Le (norm (gq (R.ofQ (invSucc 3)) (j * j + (w - 1) * (j * j)) * ellPh j x))
      (R.exp (-(R.pi * R.ofQ (ofInt (j * j + (w - 1) * (j * j))) * R.ofQ (invSucc 3))) *
        (R.ofQ (mq 2) * R.exp (ofZ j * (cI * x)).re)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _))
      (R.eqv_refl _))) (R.mul_le_mul_left' (R.exp_nonneg _) (norm_exp_le2 _))
  refine R.le_trans (R.mul_le_mul_nonneg h1 (ellW_nn c j)) ?_
  refine R.le_trans (R.le_of_eqv (ell_wc_alg 0 _ _ _)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
    (R.eqv_symm (R.exp_add _ _))))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_of_eqv (R.eqv_symm (R.exp_add _ _)))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.exp_mono
    (R.le_of_eqv_of_le (R.add_respects (R.eqv_refl _) (ell_wre j _ c (ell_sgn_mul j c) x)) ex))) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.exp_add _ _))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.mul_le_mul_nonneg hE (R.exp_nonneg _))) ?_
  refine R.le_of_eqv (R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (gq_norm _ _))))
  exact ell_c_alg _ _

/-! ## Termwise derivatives of a theta term -/

/-- **The `p`-th termwise derivative** `(ij)^p e^{−πwj²/4} e^{ijx}`. -/
def ellK : Nat → Int → Int → Cx → Cx
  | 0, w, j, x => ellTm w j x
  | p + 1, w, j, x => (ofZ j * cI) * ellK p w j x

theorem ellK_zero (w j : Int) (x : Cx) : ellK 0 w j x = ellTm w j x := rfl
theorem ellK_succ (p : Nat) (w j : Int) (x : Cx) : ellK (p + 1) w j x = (ofZ j * cI) * ellK p w j x := rfl

theorem ellK_congr (p : Nat) (w j : Int) {x x' : Cx} (h : Eqv x x') : Eqv (ellK p w j x) (ellK p w j x') := by
  induction p with
  | zero => exact ellTm_congr w j h
  | succ p ih => exact mul_respects (eqv_refl _) ih

theorem ellK_add (p : Nat) (w j : Int) (x y : Cx) : Eqv (ellK p w j (x + y)) (ellK p w j x * ellPh j y) := by
  induction p with
  | zero => exact ellTm_add w j x y
  | succ p ih =>
    rw [ellK_succ, ellK_succ]
    exact eqv_trans (mul_respects (eqv_refl _) ih) (ell_assoc3 _ _ _)

theorem norm_ofZcI_le (j : Int) : R.Le (norm (ofZ j * cI)) (R.ofQ (mq j.natAbs)) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (ofZ_nat_le (Nat.le_refl _)) norm_cI_le
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (ell_mqN_one j.natAbs)))

/-- `‖ellK p w j x‖ ≤ e^{p|j|}‖ellTm w j x‖`. -/
theorem ellK_le (p : Nat) (w j : Int) (x : Cx) : R.Le (norm (ellK p w j x)) (ellW p j * norm (ellTm w j x)) := by
  induction p with
  | zero =>
    refine R.le_of_eqv_of_le ?_ (R.mul_le_mul_nonneg (R.one_le_exp (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))
    exact RE.eqv [norm (ellTm w j x)] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrell
  | succ p ih =>
    rw [ellK_succ]
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (norm_ofZcI_le j) (ell_absj_le j)) ih
      (ellW_nn 1 j) (norm_nonneg _)) (R.le_of_eqv ?_))
    refine R.eqv_trans (RE.eqv [ellW 1 j, ellW p j, norm (ellTm w j x)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2))
      fun v => by qrell) (R.mul_respects (ellW_mul p 1 j) (R.eqv_refl _))

theorem ellK_rem_alg (K P u h : Cx) :
    Eqv (K * P + -K + -((u * K) * h)) (K * (P + -(ofR (R.ofQ 1) + u * h))) :=
  CE.eqv [K, P, u, h] (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.mul (.mul (.var 2) (.var 0)) (.var 3))))
    (e2 := .mul (.var 0) (.add (.var 1) (.neg (.add (.const 1) (.mul (.var 2) (.var 3))))))
    (fun v => by cering) (fun v => by cering)

theorem ell_uh (j : Int) (h : Cx) : Eqv ((ofZ j * cI) * h) (ofZ j * (cI * h)) :=
  CE.eqv [ofZ j, h] (e1 := .mul (.mul (.var 0) .ci) (.var 1)) (e2 := .mul (.var 0) (.mul .ci (.var 1)))
    (fun v => by cering) (fun v => by cering)

/-- **The second-order remainder of `ellK p`**: `≤ ‖h‖² e^{(p+3)|j|}‖ellTm w j x‖` for `‖h‖ ≤ 1`. -/
theorem ellK_rem (p : Nat) (w j : Int) (x h : Cx) (hh : R.Le (norm h) (R.ofQ (invSucc 0))) :
    R.Le (norm (ellK p w j (x + h) + -ellK p w j x + -(ellK (p + 1) w j x * h)))
      ((norm h * norm h) * (ellW (p + 3) j * norm (ellTm w j x))) := by
  have hn := norm_nonneg h
  have hA0 : R.Le (R.ofQ 0) (R.ofQ (mq j.natAbs)) := R.ofQ_le (ofInt_nonneg _)
  have hz : R.Le (norm (ofZ j * (cI * h))) (R.ofQ (mq j.natAbs) * norm h) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (R.le_trans (norm_mul_le _ _)
      (R.le_of_le_of_eqv (R.mul_le_mul_nonneg norm_cI_le hn) (RE.eqv [norm h] (e1 := .mul (.const 1) (.var 0))
        (e2 := .var 0) fun v => by qrell)))) (R.mul_le_mul_nonneg (ofZ_nat_le (Nat.le_refl _)) hn))
  have hz1 : R.Le (norm (ofZ j * (cI * h))) (R.ofQ (mq j.natAbs)) :=
    R.le_trans hz (R.le_of_le_of_eqv (R.mul_le_mul_left' hA0 (R.le_trans hh (R.ofQ_le (by unfold Q.Le invSucc; decide))))
      (ell_mqN_one j.natAbs))
  have hr := exp_rem_sharp (ofZ j * (cI * h))
  have hexp : R.Le (R.exp (norm (ofZ j * (cI * h)))) (ellW 1 j) := by
    change R.Le _ (R.exp (R.ofQ (mq (1 * j.natAbs)))); rw [Nat.one_mul]; exact R.exp_mono hz1
  have hsq : R.Le (norm (ofZ j * (cI * h)) * norm (ofZ j * (cI * h)))
      ((R.ofQ (mq j.natAbs) * norm h) * (R.ofQ (mq j.natAbs) * norm h)) :=
    rmul_le2 hz hz (R.mul_nonneg hA0 hn) (norm_nonneg _)
  have hR : R.Le (norm (exp (ofZ j * (cI * h)) + -(ofR (R.ofQ 1) + ofZ j * (cI * h))))
      (((R.ofQ (mq j.natAbs) * norm h) * (R.ofQ (mq j.natAbs) * norm h)) * ellW 1 j) :=
    R.le_trans hr (rmul_le2 hsq hexp (R.mul_nonneg (R.mul_nonneg hA0 hn) (R.mul_nonneg hA0 hn)) (R.exp_nonneg _))
  have e1 : Eqv (ellK p w j (x + h) + -ellK p w j x + -(ellK (p + 1) w j x * h))
      (ellK p w j x * (exp (ofZ j * (cI * h)) + -(ofR (R.ofQ 1) + ofZ j * (cI * h)))) := by
    rw [ellK_succ]
    refine eqv_trans (add_respects (add_respects (ellK_add p w j x h) (eqv_refl _)) (eqv_refl _))
      (eqv_trans (ellK_rem_alg _ _ _ _) (mul_respects (eqv_refl _) (add_respects (eqv_refl _)
        (neg_respects (add_respects (eqv_refl _) (ell_uh j h))))))
  refine R.le_of_eqv_of_le (norm_respects e1) (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (ellK_le p w j x) hR
    (R.mul_nonneg (ellW_nn _ _) (norm_nonneg _)) (norm_nonneg _)) ?_))
  have hAW := ell_absj_le j
  have hX := norm_nonneg (ellTm w j x)
  have hW3 : R.Eqv (ellW p j * ellW 1 j * ellW 1 j * ellW 1 j) (ellW (p + 3) j) :=
    R.eqv_trans (R.mul_respects (R.mul_respects (ellW_mul p 1 j) (R.eqv_refl _)) (R.eqv_refl _))
      (R.eqv_trans (R.mul_respects (ellW_mul (p + 1) 1 j) (R.eqv_refl _)) (ellW_mul (p + 1 + 1) 1 j))
  have hW1 := ellW_nn 1 j
  have hWp := ellW_nn p j
  generalize ellW (p + 3) j = W3 at hW3 ⊢
  generalize ellW 1 j = W1 at hW1 hW3 hAW ⊢
  generalize ellW p j = Wp at hWp hW3 ⊢
  generalize R.ofQ (mq j.natAbs) = A at hAW hA0 ⊢
  generalize norm h = H at hn ⊢
  generalize norm (ellTm w j x) = X at hX ⊢
  have hAH : R.Le (A * H) (W1 * H) := R.mul_le_mul_nonneg hAW hn
  have hAH0 : R.Le (R.ofQ 0) (A * H) := R.mul_nonneg hA0 hn
  refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hWp hX) (R.mul_le_mul_nonneg (rmul_le2 hAH hAH
    (R.mul_nonneg hW1 hn) hAH0) hW1)) (R.le_of_eqv ?_)
  refine R.eqv_trans (RE.eqv [Wp, X, W1, H]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.mul (.var 2) (.var 3)) (.mul (.var 2) (.var 3))) (.var 2)))
    (e2 := .mul (.mul (.var 3) (.var 3)) (.mul (.mul (.mul (.mul (.var 0) (.var 2)) (.var 2)) (.var 2)) (.var 1)))
    fun v => by qrell) (R.mul_respects (R.eqv_refl _) (R.mul_respects hW3 (R.eqv_refl _)))

/-! ## Theta families -/

/-- **A theta family**: sign `σ` (`|σ| ≤ 1`), index map `φ` (with the folding inequality of `zd_ellG`) and
weight `w ≥ 1`; its terms are `σ(n) e^{−πw φ(n)²/4} e^{iφ(n)x}`. -/
structure EllFam where
  σ : Int → Int
  φ : Int → Int
  w : Int
  hσ : ∀ n, (σ n).natAbs ≤ 1
  hφ : ∀ n, (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) ≤ 16 * (φ n * φ n + 1)
  hw : 1 ≤ w

/-- The `p`-th derivative terms of a family. -/
abbrev ellT (F : EllFam) (p : Nat) (x : Cx) (n : Int) : Cx := ofZ (F.σ n) * ellK p F.w (F.φ n) x

theorem ell_sig_le (F : EllFam) (n : Int) (X : Cx) : R.Le (norm (ofZ (F.σ n) * X)) (norm X) :=
  R.le_trans (norm_mul_le_of (ofZ_nat_le (F.hσ n))) (R.le_of_eqv
    (RE.eqv [norm X] (e1 := .mul (.const (mq 1)) (.var 0)) (e2 := .var 0) fun v => by qrell))

theorem ellT_le (F : EllFam) (p : Nat) {B : Nat} {x : Cx} (hx : ImB B x) (n : Int) :
    R.Le (norm (ellT F p x n)) (R.ofQ (mq (ellC (B + p))) * norm (gq (R.ofQ (invSucc 7)) (F.φ n * F.φ n + 1))) :=
  R.le_trans (ell_sig_le F n _) (R.le_trans (ellK_le p F.w (F.φ n) x) (R.le_of_eqv_of_le
    (RE.eqv [ellW p (F.φ n), norm (ellTm F.w (F.φ n) x)] (e1 := .mul (.var 0) (.var 1))
      (e2 := .mul (.var 1) (.var 0)) fun v => by qrell) (ellTm_wbd F.hw p hx (F.φ n))))

/-- **Domination of the derivative terms** on `|Im x| ≤ B`. -/
theorem zd_ellT (F : EllFam) (p : Nat) {B : Nat} {x : Cx} (hx : ImB B x) :
    BZD (ellT F p x) (ellC (B + p) * latKP 7) 0 :=
  zd_ellG F.hφ (ellT_le F p hx)

/-- **The `p`-th termwise derivative series** `Σ_n σ(n) (iφ(n))^p e^{−πwφ(n)²/4} e^{iφ(n)x}`. -/
def ellD (F : EllFam) (p : Nat) (x : Cx) : Cx := bzs (ellT F p x) (zd_ellT F p (imB_cxM x))

theorem ellD_any (F : EllFam) (p : Nat) {B : Nat} {x : Cx} (hx : ImB B x) :
    Eqv (bzs (ellT F p x) (zd_ellT F p hx)) (ellD F p x) := bzs_congr _ _ fun _ => eqv_refl _

theorem ellD_congr (F : EllFam) (p : Nat) {x x' : Cx} (h : Eqv x x') : Eqv (ellD F p x) (ellD F p x') :=
  bzs_congr _ _ fun _ => mul_respects (eqv_refl _) (ellK_congr p _ _ h)

/-- The bound of `ellD F p` on `|Im x| ≤ B`. -/
abbrev ellDB (p B : Nat) : Nat := 4 * (ellC (B + p) * latKP 7)

theorem ell_bzs_bd {g : Int → Cx} {K : Nat} (h : BZD g K 0) : R.Le (norm (bzs g h)) (R.ofQ (mq (4 * K))) := by
  have hb := bzs_norm_le h (R.ofQ_le (ofInt_nonneg K)) h
  refine R.le_of_le_of_eqv hb ?_
  exact RE.eqv [] (e1 := .mul (.add (.const (mq K)) (.const (mq K))) (.const (mq (0 + 2))))
    (e2 := .const (mq (4 * K))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem ellD_bd (F : EllFam) (p : Nat) {B : Nat} {x : Cx} (hx : ImB B x) :
    R.Le (norm (ellD F p x)) (R.ofQ (mq (ellDB p B))) :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm (ellD_any F p hx))) (ell_bzs_bd (zd_ellT F p hx))

/-! ## The derivative of a family series -/

theorem ell_bzt_alg (a1 b1 a0 b0 a' b' h : Cx) :
    Eqv ((a1 + b1) + -(a0 + b0) + -((a' + b') * h)) ((a1 + -a0 + -(a' * h)) + (b1 + -b0 + -(b' * h))) :=
  CE.eqv [a1, b1, a0, b0, a', b', h]
    (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3)))) (.neg (.mul (.add (.var 4) (.var 5)) (.var 6))))
    (e2 := .add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.mul (.var 4) (.var 6))))
      (.add (.add (.var 1) (.neg (.var 3))) (.neg (.mul (.var 5) (.var 6))))) (fun v => by cering) (fun v => by cering)

theorem ellT_rem_alg (s K1 K0 K' h : Cx) : Eqv (s * K1 + -(s * K0) + -((s * K') * h)) (s * (K1 + -K0 + -(K' * h))) :=
  CE.eqv [s, K1, K0, K', h]
    (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (.neg (.mul (.mul (.var 0) (.var 3)) (.var 4))))
    (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.mul (.var 3) (.var 4)))))
    (fun v => by cering) (fun v => by cering)

/-- The remainder of one derivative term, against the Jacobi weight at `zi n`. -/
theorem ellT_rem (F : EllFam) (p : Nat) {B : Nat} {x : Cx} (hx : ImB B x) (h : Cx)
    (hh : R.Le (norm h) (R.ofQ (invSucc 0))) (n : Int) :
    R.Le (norm (ellT F p (x + h) n + -ellT F p x n + -(ellT F (p + 1) x n * h)))
      ((norm h * norm h) * (R.ofQ (mq (ellC (B + (p + 3)) * latKP 7)) * bRp 0 (zi n))) := by
  have r := ellK_rem p F.w (F.φ n) x h hh
  have g := R.le_trans (R.mul_le_mul_left' (c := R.ofQ (mq (ellC (B + (p + 3))))) (R.ofQ_le (ofInt_nonneg _))
    (gq_le_pt (R.ofQ_le (invSucc_nonneg 7)) (F.hφ n)))
    (R.mul_le_mul_left' (c := R.ofQ (mq (ellC (B + (p + 3))))) (R.ofQ_le (ofInt_nonneg _))
      (lat_dP ell_hy7 (zi n)))
  have hw := R.le_trans (R.le_of_eqv_of_le (RE.eqv [ellW (p + 3) (F.φ n), norm (ellTm F.w (F.φ n) x)]
    (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun v => by qrell)
    (ellTm_wbd F.hw (p + 3) hx (F.φ n))) g
  refine R.le_of_eqv_of_le (norm_respects (ellT_rem_alg _ _ _ _ _)) (R.le_trans (ell_sig_le F n _)
    (R.le_trans r (R.mul_le_mul_left' (R.mul_self_nonneg _) (R.le_trans hw (R.le_of_eqv ?_)))))
  exact RE.eqv [bRp 0 (zi n)] (e1 := .mul (.const (mq (ellC (B + (p + 3))))) (.mul (.const (mq (latKP 7))) (.var 0)))
    (e2 := .mul (.const (mq (ellC (B + (p + 3)) * latKP 7))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize ellC (B + (p + 3)) = C; generalize latKP 7 = L; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den]; push_cast; iring

theorem ell_two_alg (H b : R) (K : Nat) :
    R.Eqv ((H * H) * (R.ofQ (mq K) * b) + (H * H) * (R.ofQ (mq K) * b)) ((H * H * R.ofQ (mq (2 * K))) * b) :=
  RE.eqv [H, b] (e1 := .add (.mul (.mul (.var 0) (.var 0)) (.mul (.const (mq K)) (.var 1)))
      (.mul (.mul (.var 0) (.var 0)) (.mul (.const (mq K)) (.var 1))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (2 * K)))) (.var 1))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- The remainder of a paired term. -/
theorem ellT_remP (F : EllFam) (p : Nat) {B : Nat} {x : Cx} (hx : ImB B x) (h : Cx)
    (hh : R.Le (norm h) (R.ofQ (invSucc 0))) (m : Nat) :
    R.Le (norm (bzt (ellT F p (x + h)) m + -bzt (ellT F p x) m + -(bzt (ellT F (p + 1) x) m * h)))
      ((norm h * norm h * R.ofQ (mq (2 * (ellC (B + (p + 3)) * latKP 7)))) * bRp 0 m) := by
  have r1 := ellT_rem F p hx h hh ((m : Nat) : Int)
  have r2 := ellT_rem F p hx h hh (Int.negSucc m)
  refine R.le_of_eqv_of_le (norm_respects (ell_bzt_alg _ _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add r1 r2) (R.le_of_eqv ?_)))
  exact ell_two_alg _ _ _

/-- The modulus of `ellD F p` on `|Im x| ≤ B`. -/
abbrev ellDω (p B : Nat) (k : Nat) : Nat := 2 * (ellC (B + (p + 3)) * latKP 7) * (0 + 2) * (k + 1) + 0

/-- **Termwise differentiation of a theta family**: on `|Im x| ≤ B`, `(ellD F p)' = ellD F (p+1)`. -/
theorem ellD_hasDeriv (F : EllFam) (p B : Nat) :
    HasDerivOnD (ImB B) (fun x _ => ellD F p x) (fun x _ => ellD F (p + 1) x) (ellDω p B) := by
  have H := series_hasDeriv (D := ImB B) (fun m x => bzt (ellT F p x) m) (fun m x => bzt (ellT F (p + 1) x) m)
    (fun x hx => zd_bzt (zd_ellT F p hx)) (fun x hx => zd_bzt (zd_ellT F (p + 1) hx))
    (fun m x h hx _ hh => ellT_remP F p hx h hh m)
  intro k z h hz hzh hh
  have e := H k z h hz hzh hh
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects ?_ (neg_respects ?_))
    (neg_respects (mul_respects ?_ (eqv_refl _))))) e
  · exact eqv_symm (ellD_any F p hzh)
  · exact eqv_symm (ellD_any F p hz)
  · exact eqv_symm (ellD_any F (p + 1) hz)

/-! ## Congruence and constant factors for derivatives of total functions -/

theorem ell_hdF {D : Cx → Prop} {F F2 G G2 : Cx → Cx} {ω : Nat → Nat}
    (h : HasDerivOnD D (fun x _ => F x) (fun x _ => G x) ω) (eF : ∀ x, Eqv (F x) (F2 x)) (eG : ∀ x, Eqv (G x) (G2 x)) :
    HasDerivOnD D (fun x _ => F2 x) (fun x _ => G2 x) ω := fun k z h' hz hzh hh =>
  R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (eqv_symm (eF _)) (neg_respects (eqv_symm (eF _))))
    (neg_respects (mul_respects (eqv_symm (eG _)) (eqv_refl _))))) (h k z h' hz hzh hh)

/-- **A constant factor `C`**: `(cF)' = cF'` with the modulus `ω (C(k+1))`. -/
theorem ell_hdC {D : Cx → Prop} {F G : Cx → Cx} {ω : Nat → Nat}
    (hF : HasDerivOnD D (fun x _ => F x) (fun x _ => G x) ω) (c : Cx) {C : Nat} (hc : R.Le (norm c) (R.ofQ (mq C))) :
    HasDerivOnD D (fun x _ => c * F x) (fun x _ => c * G x) (fun k => ω (C * (k + 1))) := by
  intro k z h hz hzh hh
  have d := hF _ z h hz hzh hh
  have hn := norm_nonneg h
  refine R.le_of_eqv_of_le (norm_respects (ellT_rem_alg _ _ _ _ _)) (R.le_trans (norm_mul_le_of hc)
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) d) ?_))
  generalize norm h = n at hn ⊢
  exact R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .mul (.const (mq C)) (.mul (.const (invSucc (C * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (ofInt ((C : Nat) : Int) * invSucc (C * (k + 1)))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; push_cast; iring))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) hn)

theorem ell_negcI_le (X : Cx) : R.Le (norm (-(cI * X))) (norm X) :=
  R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv
    (R.mul_le_mul_nonneg norm_cI_le (norm_nonneg _)) (RE.eqv [norm X] (e1 := .mul (.const 1) (.var 0))
      (e2 := .var 0) fun v => by qrell)))

theorem ell_negcI_C : R.Le (norm (-cI)) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_neg _) (R.le_trans norm_cI_le (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))

theorem ell_negcI_alg (X : Cx) : Eqv (-cI * X) (-(cI * X)) :=
  CE.eqv [X] (e1 := .mul (.neg .ci) (.var 0)) (e2 := .neg (.mul .ci (.var 0))) (fun v => by cering) (fun v => by cering)

/-! ## The six families and the named derivatives -/

theorem ell_one_abs : ∀ _n : Int, ((fun _ => (1 : Int)) _n).natAbs ≤ 1 := fun _ => Nat.le_refl 1
theorem ell_bsg_abs : ∀ n : Int, (bsgn n).natAbs ≤ 1 := fun n => Nat.le_of_eq (bsg_abs n)

/-- `θ₃`. -/
def ellF3 : EllFam := ⟨fun _ => 1, fun n => 2 * n, 1, ell_one_abs, ell_zi0, ell_w1⟩
/-- `θ₂`. -/
def ellF2 : EllFam := ⟨fun _ => 1, fun n => 2 * n + 1, 1, ell_one_abs, ell_zi1, ell_w1⟩
/-- `iθ₁`. -/
def ellF1 : EllFam := ⟨bsgn, fun n => 2 * n + 1, 1, ell_bsg_abs, ell_zi1, ell_w1⟩
/-- `θ₄`. -/
def ellF4 : EllFam := ⟨bsgn, fun n => 2 * n, 1, ell_bsg_abs, ell_zi0, ell_w1⟩
/-- `θ̃₃`. -/
def ellFq3 : EllFam := ⟨fun _ => 1, fun n => 2 * n, 2, ell_one_abs, ell_zi0, ell_w2⟩
/-- `θ̃₂`. -/
def ellFq2 : EllFam := ⟨fun _ => 1, fun n => 2 * n + 1, 2, ell_one_abs, ell_zi1, ell_w2⟩

theorem ellD3_eq (x : Cx) : Eqv (ellD ellF3 0 x) (ellTh3 x) := bzs_congr _ _ fun _ => ell_one_mul _
theorem ellD2_eq (x : Cx) : Eqv (ellD ellF2 0 x) (ellTh2 x) := bzs_congr _ _ fun _ => ell_one_mul _
theorem ellD4_eq (x : Cx) : Eqv (ellD ellF4 0 x) (ellTh4 x) := bzs_congr _ _ fun _ => eqv_refl _
theorem ellDq3_eq (x : Cx) : Eqv (ellD ellFq3 0 x) (ellTq3 x) := bzs_congr _ _ fun _ => ell_one_mul _
theorem ellDq2_eq (x : Cx) : Eqv (ellD ellFq2 0 x) (ellTq2 x) := bzs_congr _ _ fun _ => ell_one_mul _
/-- `θ₁ = −i·ellD F₁ 0`. -/
theorem ellD1_eq (x : Cx) : Eqv (-(cI * ellD ellF1 0 x)) (ellTh1 x) :=
  neg_respects (mul_respects (eqv_refl _) (bzs_congr _ _ fun _ => eqv_refl _))

/-- `θ₃'`. -/
def ellTh3d (x : Cx) : Cx := ellD ellF3 1 x
/-- `θ₃''`. -/
def ellTh3dd (x : Cx) : Cx := ellD ellF3 2 x
/-- `θ₂'`. -/
def ellTh2d (x : Cx) : Cx := ellD ellF2 1 x
/-- `θ₂''`. -/
def ellTh2dd (x : Cx) : Cx := ellD ellF2 2 x
/-- `θ₄'`. -/
def ellTh4d (x : Cx) : Cx := ellD ellF4 1 x
/-- `θ₄''`. -/
def ellTh4dd (x : Cx) : Cx := ellD ellF4 2 x
/-- `θ̃₃'`. -/
def ellTq3d (x : Cx) : Cx := ellD ellFq3 1 x
/-- `θ̃₃''`. -/
def ellTq3dd (x : Cx) : Cx := ellD ellFq3 2 x
/-- `θ̃₂'`. -/
def ellTq2d (x : Cx) : Cx := ellD ellFq2 1 x
/-- `θ̃₂''`. -/
def ellTq2dd (x : Cx) : Cx := ellD ellFq2 2 x
/-- `θ₁' = −i Σ (−1)ⁿ i(2n+1) q^{(n+½)²} e^{i(2n+1)x}`. -/
def ellTh1d (x : Cx) : Cx := -(cI * ellD ellF1 1 x)
/-- `θ₁''`. -/
def ellTh1dd (x : Cx) : Cx := -(cI * ellD ellF1 2 x)

/-- **`θ₃' = ellTh3d`** on `|Im x| ≤ B`. -/
theorem ellTh3_hasDeriv (B : Nat) :
    HasDerivOnD (ImB B) (fun x _ => ellTh3 x) (fun x _ => ellTh3d x) (ellDω 0 B) :=
  ell_hdF (ellD_hasDeriv ellF3 0 B) ellD3_eq fun _ => eqv_refl _
/-- **`θ₃'' = ellTh3dd`** on `|Im x| ≤ B`. -/
theorem ellTh3d_hasDeriv (B : Nat) :
    HasDerivOnD (ImB B) (fun x _ => ellTh3d x) (fun x _ => ellTh3dd x) (ellDω 1 B) := ellD_hasDeriv ellF3 1 B
theorem ellTh2_hasDeriv (B : Nat) :
    HasDerivOnD (ImB B) (fun x _ => ellTh2 x) (fun x _ => ellTh2d x) (ellDω 0 B) :=
  ell_hdF (ellD_hasDeriv ellF2 0 B) ellD2_eq fun _ => eqv_refl _
theorem ellTh2d_hasDeriv (B : Nat) :
    HasDerivOnD (ImB B) (fun x _ => ellTh2d x) (fun x _ => ellTh2dd x) (ellDω 1 B) := ellD_hasDeriv ellF2 1 B
theorem ellTh4_hasDeriv (B : Nat) :
    HasDerivOnD (ImB B) (fun x _ => ellTh4 x) (fun x _ => ellTh4d x) (ellDω 0 B) :=
  ell_hdF (ellD_hasDeriv ellF4 0 B) ellD4_eq fun _ => eqv_refl _
theorem ellTh4d_hasDeriv (B : Nat) :
    HasDerivOnD (ImB B) (fun x _ => ellTh4d x) (fun x _ => ellTh4dd x) (ellDω 1 B) := ellD_hasDeriv ellF4 1 B
theorem ellTq3_hasDeriv (B : Nat) :
    HasDerivOnD (ImB B) (fun x _ => ellTq3 x) (fun x _ => ellTq3d x) (ellDω 0 B) :=
  ell_hdF (ellD_hasDeriv ellFq3 0 B) ellDq3_eq fun _ => eqv_refl _
theorem ellTq3d_hasDeriv (B : Nat) :
    HasDerivOnD (ImB B) (fun x _ => ellTq3d x) (fun x _ => ellTq3dd x) (ellDω 1 B) := ellD_hasDeriv ellFq3 1 B
theorem ellTq2_hasDeriv (B : Nat) :
    HasDerivOnD (ImB B) (fun x _ => ellTq2 x) (fun x _ => ellTq2d x) (ellDω 0 B) :=
  ell_hdF (ellD_hasDeriv ellFq2 0 B) ellDq2_eq fun _ => eqv_refl _
theorem ellTq2d_hasDeriv (B : Nat) :
    HasDerivOnD (ImB B) (fun x _ => ellTq2d x) (fun x _ => ellTq2dd x) (ellDω 1 B) := ellD_hasDeriv ellFq2 1 B

/-- **`θ₁' = ellTh1d`** on `|Im x| ≤ B`. -/
theorem ellTh1_hasDeriv (B : Nat) :
    HasDerivOnD (ImB B) (fun x _ => ellTh1 x) (fun x _ => ellTh1d x) (fun k => ellDω 0 B (1 * (k + 1))) :=
  ell_hdF (ell_hdC (ellD_hasDeriv ellF1 0 B) (-cI) ell_negcI_C) (fun x => eqv_trans (ell_negcI_alg _) (ellD1_eq x))
    fun _ => ell_negcI_alg _
/-- **`θ₁'' = ellTh1dd`** on `|Im x| ≤ B`. -/
theorem ellTh1d_hasDeriv (B : Nat) :
    HasDerivOnD (ImB B) (fun x _ => ellTh1d x) (fun x _ => ellTh1dd x) (fun k => ellDω 1 B (1 * (k + 1))) :=
  ell_hdF (ell_hdC (ellD_hasDeriv ellF1 1 B) (-cI) ell_negcI_C) (fun _ => ell_negcI_alg _) fun _ => ell_negcI_alg _

/-! ## Bounds on strips -/

theorem ellTh3_bd {B : Nat} {x : Cx} (hx : ImB B x) : R.Le (norm (ellTh3 x)) (R.ofQ (mq (ellDB 0 B))) :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm (ellD3_eq x))) (ellD_bd ellF3 0 hx)
theorem ellTh3d_bd {B : Nat} {x : Cx} (hx : ImB B x) : R.Le (norm (ellTh3d x)) (R.ofQ (mq (ellDB 1 B))) :=
  ellD_bd ellF3 1 hx
theorem ellTh3dd_bd {B : Nat} {x : Cx} (hx : ImB B x) : R.Le (norm (ellTh3dd x)) (R.ofQ (mq (ellDB 2 B))) :=
  ellD_bd ellF3 2 hx
theorem ellTh1_bd {B : Nat} {x : Cx} (hx : ImB B x) : R.Le (norm (ellTh1 x)) (R.ofQ (mq (ellDB 0 B))) :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm (ellD1_eq x))) (R.le_trans (ell_negcI_le _) (ellD_bd ellF1 0 hx))
theorem ellTh1d_bd {B : Nat} {x : Cx} (hx : ImB B x) : R.Le (norm (ellTh1d x)) (R.ofQ (mq (ellDB 1 B))) :=
  R.le_trans (ell_negcI_le _) (ellD_bd ellF1 1 hx)
theorem ellTh1dd_bd {B : Nat} {x : Cx} (hx : ImB B x) : R.Le (norm (ellTh1dd x)) (R.ofQ (mq (ellDB 2 B))) :=
  R.le_trans (ell_negcI_le _) (ellD_bd ellF1 2 hx)

theorem ellTh3d_congr {x x' : Cx} (h : Eqv x x') : Eqv (ellTh3d x) (ellTh3d x') := ellD_congr ellF3 1 h
theorem ellTh3dd_congr {x x' : Cx} (h : Eqv x x') : Eqv (ellTh3dd x) (ellTh3dd x') := ellD_congr ellF3 2 h
theorem ellTh1d_congr {x x' : Cx} (h : Eqv x x') : Eqv (ellTh1d x) (ellTh1d x') :=
  neg_respects (mul_respects (eqv_refl _) (ellD_congr ellF1 1 h))
theorem ellTh1dd_congr {x x' : Cx} (h : Eqv x x') : Eqv (ellTh1dd x) (ellTh1dd x') :=
  neg_respects (mul_respects (eqv_refl _) (ellD_congr ellF1 2 h))

/-! ## `θ₃'(0) = 0` -/

theorem ell_d0_alg (s a T : Cx) : Eqv (s * ((-a * cI) * T)) (-(s * ((a * cI) * T))) :=
  CE.eqv [s, a, T] (e1 := .mul (.var 0) (.mul (.mul (.neg (.var 1)) .ci) (.var 2)))
    (e2 := .neg (.mul (.var 0) (.mul (.mul (.var 1) .ci) (.var 2)))) (fun v => by cering) (fun v => by cering)

theorem ellTm_negj0 (w j : Int) : Eqv (ellTm w (-j) (ofR (R.ofQ 0))) (ellTm w j (ofR (R.ofQ 0))) :=
  eqv_trans (eqv_symm (ellTm_neg w j _)) (ellTm_congr w j neg_zero_eqv)

/-- **`θ₃'(0) = 0`.** -/
theorem ellTh3d_zero : Eqv (ellTh3d (ofR (R.ofQ 0))) (ofR (R.ofQ 0)) := by
  unfold ellTh3d ellD
  refine bzs_odd (zd_ellT ellF3 1 (imB_cxM _)) fun n => ?_
  change Eqv (ofZ 1 * ((ofZ (2 * -n) * cI) * ellTm 1 (2 * -n) (ofR (R.ofQ 0))))
    (-(ofZ 1 * ((ofZ (2 * n) * cI) * ellTm 1 (2 * n) (ofR (R.ofQ 0)))))
  have e1 : Eqv (ofZ (2 * -n)) (-ofZ (2 * n)) := by rw [show 2 * -n = -(2 * n) by iring]; exact ofZ_negE _
  have e2 : Eqv (ellTm 1 (2 * -n) (ofR (R.ofQ 0))) (ellTm 1 (2 * n) (ofR (R.ofQ 0))) := by
    rw [show 2 * -n = -(2 * n) by iring]; exact ellTm_negj0 _ _
  exact eqv_trans (mul_respects (eqv_refl _) (mul_respects (mul_respects e1 (eqv_refl _)) e2)) (ell_d0_alg _ _ _)

end Cx

end TDLean.Constructive
