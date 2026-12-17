/-
  TDLean.Constructive.CxThetaShift -- **the theta transformation at a real shift**
  (docs/c3_scoping.md §2.1 step 2, §2.3; route C, C3-3), choice-free.

  For every real `x`:

    **`Cx.theta_shift`**: `Σ_n e^{−π(x+n)²} = Σ_k e^{−πk²} e(kx)`   (`Cx.tsS x ≈ Cx.tsD x`).

  * **Rational shifts** (`Cx.theta_shift_rat`): at `x = c/M` (`M = P + 1`, `c ∈ ℤ`) the left side is the
    class sum `Σ_{z ≡ c (M)} e^{−πz²/M²}` (sparse reindexing `Cx.bzs_sparse`, `z = Mn + c`), and the theta
    transformation of the residue-class sums (`Cx.Ecl41_transform` at `u = log M`) turns it into
    `Σ_{l<M} e(lc/M) Σ_{z≡l} e^{−πz²} = Σ_z e(zc/M) e^{−πz²}` (`Cx.bzs_esum`, one surviving class per `z`,
    and `e(zc/M) = e(lc/M)` for `z ≡ l` by `Cx.ee_int`).
  * **Lipschitz bounds** (`Cx.thS_lip`, `Cx.thD_lip`): for `|x| ≤ B`, `|h| ≤ 1`,
    `‖tsS(x+h) − tsS(x)‖ ≤ K_B |h|` and `‖tsD(x+h) − tsD(x)‖ ≤ K |h|`, termwise from
    `|e^V − 1| ≤ 2|h|e^{3A}` for `|V| ≤ A|h|` (`Cx.ts_exp1`, from `Cx.exp_rem_sharp`) and the weighted Gaussian
    bound `Cx.sh_w1'` of `CxSplitH`.
  * **Density**: `x` is within `1/(N+1)` of the rational `x.seq N`, so `‖tsS x − tsD x‖ ≤ K/(N+1)` for all `N`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSplitH2
import TDLean.Constructive.CxEllSpecial
import TDLean.Constructive.CxDist3
import TDLean.Constructive.CxWindInt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The two sides -/

/-- The term `e^{−π(x+n)²}`. -/
abbrev tsG (x : R) (n : Int) : Cx := ofR (R.exp (-(R.pi * ((x + R.ofQ (ofInt n)) * (x + R.ofQ (ofInt n))))))

/-- The term `e^{−πk²} e(kx)`. -/
abbrev tsE (x : R) (k : Int) : Cx := gq (R.ofQ 1) (k * k) * ee (R.ofQ (ofInt k) * x)

theorem ts_nG (x : R) (n : Int) :
    R.Eqv (norm (tsG x n)) (R.exp (-(R.pi * ((x + R.ofQ (ofInt n)) * (x + R.ofQ (ofInt n)))))) :=
  R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _))

theorem zd_tsG {B : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq B))) : BZD (tsG x) (shKc B 0 * latKP 7) 0 :=
  fun n => R.le_of_eqv_of_le (ts_nG x n) (R.le_trans (R.le_of_eqv (R.exp_respects
    (RE.eqv [R.pi, x + R.ofQ (ofInt n), R.abs (x + R.ofQ (ofInt n))]
      (e1 := .neg (.mul (.var 0) (.mul (.var 1) (.var 1))))
      (e2 := .add (.neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) (.mul (.const (mq 0)) (.var 2)))
      fun v => by qrell))) (sh_w1' hx 0 n))

theorem zd_tsE (x : R) : BZD (tsE x) (2 * (latKP 0 + 1)) 0 := fun n =>
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans
    (R.mul_le_mul_nonneg (norm_ee_le _) (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) (zd_gE sh_hy1 n)) (R.le_of_eqv (RE.eqv [bRp 0 (zi n)]
        (e1 := .mul (.const (mq 2)) (.mul (.const (mq (latKP 0 + 1))) (.var 0)))
        (e2 := .mul (.const (mq (2 * (latKP 0 + 1)))) (.var 0)) fun v => by qrell)))))

/-- **`Σ_n e^{−π(x+n)²}`**. -/
def tsS (x : R) : Cx := bzs (tsG x) (zd_tsG (R.abs_le_bound1 x))

/-- **`Σ_k e^{−πk²} e(kx)`**. -/
def tsD (x : R) : Cx := bzs (tsE x) (zd_tsE x)

theorem tsS_any {B : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq B))) :
    Eqv (bzs (tsG x) (zd_tsG hx)) (tsS x) := bzs_congr _ _ fun _ => eqv_refl _

theorem tsG_congr {x x' : R} (h : R.Eqv x x') (n : Int) : Eqv (tsG x n) (tsG x' n) :=
  ofR_respects' (R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.add_respects h (R.eqv_refl _)) (R.add_respects h (R.eqv_refl _))))))

theorem tsE_congr {x x' : R} (h : R.Eqv x x') (n : Int) : Eqv (tsE x n) (tsE x' n) :=
  mul_respects (eqv_refl _) (ee_respects (R.mul_respects (R.eqv_refl _) h))

theorem tsS_congr {x x' : R} (h : R.Eqv x x') : Eqv (tsS x) (tsS x') := bzs_congr _ _ (tsG_congr h)

theorem tsD_congr {x x' : R} (h : R.Eqv x x') : Eqv (tsD x) (tsD x') := bzs_congr _ _ (tsE_congr h)

/-! ## Rational shifts -/

/-- `e^{−2 log M} = 1/M²`. -/
theorem ts_y (P : Nat) : R.Eqv (R.exp (-R.lnat P + -R.lnat P)) (R.ofQ (invSucc P * invSucc P)) := by
  have e1 : R.Eqv (R.exp (-R.lnat P + -R.lnat P) * R.exp (R.lnat P + R.lnat P)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat P]
      (e1 := .add (.add (.neg (.var 0)) (.neg (.var 0))) (.add (.var 0) (.var 0))) (e2 := .const 0)
      fun v => by qrell)) R.exp_zero)
  have e2 : R.Eqv (R.exp (R.lnat P + R.lnat P)) (R.ofQ (mq (P + 1) * mq (P + 1))) :=
    R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat P) (R.exp_lnat P))
      (RE.eqv [] (e1 := .mul (.const (mq (P + 1))) (.const (mq (P + 1)))) (e2 := .const (mq (P + 1) * mq (P + 1)))
        fun v => Q.eqv_refl _))
  have e3 := R.eqv_trans (R.mul_respects (R.eqv_refl (R.exp (-R.lnat P + -R.lnat P))) (R.eqv_symm e2)) e1
  generalize R.exp (-R.lnat P + -R.lnat P) = X at e3 ⊢
  refine R.eqv_trans (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.mul (.var 0) (.const (mq (P + 1) * mq (P + 1)))) (.const (invSucc P * invSucc P)))
    fun v => by qrell) (R.eqv_trans (R.mul_respects e3 (R.eqv_refl _)) ?_)
  exact RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc P * invSucc P))) (e2 := .const (invSucc P * invSucc P))
    fun v => by qrell

theorem ts_hy (P : Nat) : R.Le (R.ofQ (invSucc (P * P + 2 * P))) (R.exp (-R.lnat P + -R.lnat P)) :=
  R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (by unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring))
    (R.eqv_symm (ts_y P)))

theorem ts_exp0 (P : Nat) : R.Eqv (R.exp (R.lnat P + -R.lnat P)) (R.ofQ 1) :=
  R.eqv_trans (R.exp_respects (RE.eqv [R.lnat P] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
    fun v => by qrell)) R.exp_zero

theorem ts_hy1 (P : Nat) : R.Le (R.ofQ (invSucc 0)) (R.exp (R.lnat P + -R.lnat P)) :=
  R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (by unfold Q.Eqv invSucc; decide)) (R.eqv_symm (ts_exp0 P)))

theorem ts_lhs_t (P : Nat) (c n : Int) :
    Eqv (tsG (R.ofQ (ofInt c * invSucc P)) n)
      (gq (R.exp (-R.lnat P + -R.lnat P)) ((((P : Int) + 1) * n + c) * (((P : Int) + 1) * n + c))) := by
  refine ofR_respects' (R.exp_respects ?_)
  refine R.eqv_trans ?_ (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ts_y P))))
  exact RE.eqv [R.pi]
    (e1 := .neg (.mul (.var 0) (.mul (.add (.const (ofInt c * invSucc P)) (.const (ofInt n)))
      (.add (.const (ofInt c * invSucc P)) (.const (ofInt n))))))
    (e2 := .neg (.mul (.mul (.var 0) (.const (ofInt ((((P : Int) + 1) * n + c) * (((P : Int) + 1) * n + c)))))
      (.const (invSucc P * invSucc P)))) fun v => by qrell

theorem ts_imod_iff (P : Nat) (z c : Int) : imod P z = imod P c ↔ (z - c) % ((P : Int) + 1) = 0 := by
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← imod_cast, ← imod_cast]
  exact Int.ofNat_inj.symm

theorem ts_imod_lt (P : Nat) (c : Int) : imod P c < P + 1 := by
  cases c with
  | ofNat m => exact Nat.mod_lt _ (Nat.succ_pos P)
  | negSucc m => exact cng_lt P _

theorem ts_dvI_icl (P : Nat) (c z : Int) (X : Cx) :
    Eqv (dvI ((P : Int) + 1) (z - c) * X) (icl P (imod P c) z * X) := by
  unfold dvI icl
  by_cases h : imod P z = imod P c
  · rw [if_pos ((ts_imod_iff P z c).1 h), if_pos h]; exact eqv_refl _
  · rw [if_neg (fun h' => h ((ts_imod_iff P z c).2 h')), if_neg h]; exact eqv_refl _

/-- The left side at `c/M` is the class sum `Σ_{z≡c} e^{−πz²/M²}`. -/
theorem ts_lhs (P : Nat) (c : Int) :
    Eqv (tsS (R.ofQ (ofInt c * invSucc P))) (Ecl41 P (imod P c) (-R.lnat P + -R.lnat P)) := by
  have hy := ts_hy P
  have hg : BZD (fun n => (fun z => gq (R.exp (-R.lnat P + -R.lnat P)) (z * z)) (((P : Int) + 1) * n + c))
      (shKc (R.bound (R.ofQ (ofInt c * invSucc P)) + 1) 0 * latKP 7) 0 :=
    zd_of_eqv (zd_tsG (R.abs_le_bound1 _)) fun n => eqv_symm (ts_lhs_t P c n)
  have hI := zd_dvI ((P : Int) + 1) (fun z => z - c) (zd_gE hy)
  have hM : ((P : Int) + 1) ≠ 0 := Int.ne_of_gt (Int.add_pos_of_nonneg_of_pos (Int.natCast_nonneg P) Int.one_pos)
  have S := bzs_sparse (g := fun z => gq (R.exp (-R.lnat P + -R.lnat P)) (z * z)) ((P : Int) + 1) c hM hg hI
  have C1 : Eqv (tsS (R.ofQ (ofInt c * invSucc P))) (bzs _ hg) := bzs_congr _ _ (ts_lhs_t P c)
  have C2 : Eqv (bzs _ hI) (Eb hy P (imod P c)) := bzs_congr _ _ fun z => ts_dvI_icl P c z _
  exact eqv_trans C1 (eqv_trans S (eqv_trans C2 (Eb_Ecl P _ (ts_imod_lt P c) _ hy)))

/-- `zc/M ≡ (z mod M)(c mod M)/M` modulo integers. -/
theorem ts_phase (P : Nat) (z c : Int) :
    Eqv (eQ P (imod P z * imod P c)) (ee (R.ofQ (ofInt z) * R.ofQ (ofInt c * invSucc P))) := by
  have ha := imod_cast P z
  have hb := imod_cast P c
  have e1 := Int.emod_add_mul_ediv z ((P : Int) + 1)
  have e2 := Int.emod_add_mul_ediv c ((P : Int) + 1)
  generalize imod P z = a at ha ⊢
  generalize imod P c = b at hb ⊢
  rw [← ha] at e1
  rw [← hb] at e2
  generalize z / ((P : Int) + 1) = za at e1
  generalize c / ((P : Int) + 1) = cb at e2
  have hk : R.Eqv (R.ofQ (ofInt z) * R.ofQ (ofInt c * invSucc P))
      (R.ofQ (mq (a * b) * invSucc P) + R.ofQ (ofInt ((a : Int) * cb + za * (b : Int) + ((P : Int) + 1) * za * cb))) := by
    refine R.eqv_trans (rq_mul _ _) (R.eqv_trans (R.ofQ_eqv ?_) (RE.eqv []
      (e1 := .const (mq (a * b) * invSucc P + ofInt ((a : Int) * cb + za * (b : Int) + ((P : Int) + 1) * za * cb)))
      (e2 := .add (.const (mq (a * b) * invSucc P)) (.const (ofInt ((a : Int) * cb + za * (b : Int) + ((P : Int) + 1) * za * cb))))
      fun _ => Q.eqv_refl _))
    unfold Q.Eqv
    simp only [mul_num, mul_den, add_num, add_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add]
    push_cast
    ilinear_combination ((P : Int) + 1) * (c * e1.symm + ((a : Int) + ((P : Int) + 1) * za) * e2.symm)
  refine eqv_symm (eqv_trans (ee_respects hk) (eqv_trans (eqv_symm (ee_add _ _)) ?_))
  exact eqv_trans (mul_respects (eqv_refl _) (ee_int _)) (mul_one_eqv' _)

theorem ts_eQ_le (P n : Nat) : R.Le (norm (eQ P n)) (R.ofQ (mq 2)) := norm_ee_le _

/-- The uniform domination of the class terms `e(lc/M)[z≡l]e^{−πz²}`. -/
theorem zd_tsC (P r : Nat) {y : R} (hy : R.Le (R.ofQ (invSucc 0)) y) (l : Nat) :
    BZD (fun z => eQ P (l * r) * (icl P l z * gq y (z * z))) (2 * (latKP 0 + 1)) 0 := fun z =>
  R.le_trans (norm_mul_le_of (ts_eQ_le P _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (icl_mul_le P l z _) (zd_gE hy z))) (R.le_of_eqv (RE.eqv [bRp 0 (zi z)]
      (e1 := .mul (.const (mq 2)) (.mul (.const (mq (latKP 0 + 1))) (.var 0)))
      (e2 := .mul (.const (mq (2 * (latKP 0 + 1)))) (.var 0)) fun v => by qrell)))

theorem ts_icl_off {P l : Nat} {z : Int} (h : l ≠ imod P z) (X Y : Cx) : Eqv (X * (icl P l z * Y)) (ofR (R.ofQ 0)) := by
  unfold icl; rw [if_neg (fun h' => h h'.symm)]
  exact eqv_trans (mul_respects (eqv_refl _) (zero_mul_eqv Y)) (mul_zero_eqv X)

theorem ts_icl_on (P : Nat) (z : Int) (X Y : Cx) : Eqv (X * (icl P (imod P z) z * Y)) (X * Y) := by
  unfold icl; rw [if_pos rfl]; exact mul_respects (eqv_refl _) (one_mul_eqv' Y)

/-- The final dual term. -/
theorem ts_rhs_t (P : Nat) (c z : Int) :
    Eqv (eQ P (imod P z * imod P c) * gq (R.exp (R.lnat P + -R.lnat P)) (z * z)) (tsE (R.ofQ (ofInt c * invSucc P)) z) := by
  refine eqv_trans (mul_comm _ _) (mul_respects ?_ (ts_phase P z c))
  exact elsp_gq (R.mul_respects (R.eqv_refl _) (ts_exp0 P))

/-- The dual side: `Σ_{l<M} e(lc/M) Σ_{z≡l} e^{−πz²} = Σ_z e(zc/M) e^{−πz²}`. -/
theorem ts_rhs (P : Nat) (c : Int) :
    Eqv (esum (fun l => eQ P (l * imod P c) * Ecl41 P l (R.lnat P + -R.lnat P)) (P + 1))
      (tsD (R.ofQ (ofInt c * invSucc P))) := by
  have hy1 := ts_hy1 P
  have hc := zd_tsC P (imod P c) hy1
  have E1 : Eqv (esum (fun l => eQ P (l * imod P c) * Ecl41 P l (R.lnat P + -R.lnat P)) (P + 1))
      (esum (fun l => bzs _ (hc l)) (P + 1)) := by
    refine esum_congr (fun l hl => ?_) (P + 1) (Nat.le_refl _)
    exact eqv_trans (mul_respects (eqv_refl _) (eqv_symm (Eb_Ecl P l hl _ hy1)))
      (eqv_symm (bzs_cmul _ (zd_icl P l (zd_gE hy1)) (hc l)))
  have tz : ∀ z, Eqv (esum (fun l => eQ P (l * imod P c) * (icl P l z * gq (R.exp (R.lnat P + -R.lnat P)) (z * z))) (P + 1))
      (tsE (R.ofQ (ofInt c * invSucc P)) z) := fun z =>
    eqv_trans (esum_one_term (F := fun l => eQ P (l * imod P c) * (icl P l z * gq (R.exp (R.lnat P + -R.lnat P)) (z * z)))
      (ts_imod_lt P z) (fun k _ hk => ts_icl_off hk _ _)) (eqv_trans (ts_icl_on P z _ _) (ts_rhs_t P c z))
  have hS : BZD (fun z => esum (fun l => eQ P (l * imod P c) * (icl P l z * gq (R.exp (R.lnat P + -R.lnat P)) (z * z))) (P + 1))
      (2 * (latKP 0 + 1)) 0 := zd_of_eqv (zd_tsE _) tz
  exact eqv_trans E1 (eqv_trans (bzs_esum hc (P + 1) hS) (bzs_congr _ _ tz))

/-- **The theta transformation at a rational shift** `x = c/M`: `Σ_n e^{−π(x+n)²} = Σ_k e^{−πk²}e(kx)`. -/
theorem theta_shift_rat (P : Nat) (c : Int) :
    Eqv (tsS (R.ofQ (ofInt c * invSucc P))) (tsD (R.ofQ (ofInt c * invSucc P))) := by
  have T := Ecl41_transform P (imod P c) (ts_imod_lt P c) (R.lnat P)
  have hf : R.Eqv (R.exp (R.ofQ (invSucc 1) * (R.lnat P + -R.lnat P))) (R.ofQ 1) :=
    R.eqv_trans (R.exp_respects (RE.eqv [R.lnat P] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 0))))
      (e2 := .const 0) fun v => by qrell)) R.exp_zero
  refine eqv_trans (ts_lhs P c) (eqv_trans T (eqv_trans (mul_respects (ofR_respects' hf) (ts_rhs P c)) ?_))
  exact one_mul_eqv' _

/-! ## Lipschitz bounds -/

theorem ts_pi_nn : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi

theorem ts_three (A : R) (hA : R.Le (R.ofQ 0) A) : R.Le A (R.ofQ (mq 3) * A) :=
  R.le_trans (R.le_of_eqv (RE.eqv [A] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrell))
    (R.le_trans (R.add_le_add (R.le_refl _) (ell_add_nn hA hA)) (R.le_of_eqv (RE.eqv [A]
      (e1 := .add (.var 0) (.add (.var 0) (.var 0))) (e2 := .mul (.const (mq 3)) (.var 0)) fun v => by qrell)))

/-- **`|e^V − 1| ≤ 2H e^{3A}`** for `‖V‖ ≤ AH`, `0 ≤ H ≤ 1`. -/
theorem ts_exp1 (V : Cx) {A H : R} (hA : R.Le (R.ofQ 0) A) (hH : R.Le (R.ofQ 0) H) (hH1 : R.Le H (R.ofQ 1))
    (hV : R.Le (norm V) (A * H)) :
    R.Le (norm (exp V + -ofR (R.ofQ 1))) (H * (R.ofQ 2 * R.exp (R.ofQ (mq 3) * A))) := by
  have r := exp_rem_sharp V
  have e : Eqv (exp V + -ofR (R.ofQ 1)) ((exp V + -(ofR (R.ofQ 1) + V)) + V) :=
    CE.eqv [exp V, V] (e1 := .add (.var 0) (.neg (.const 1)))
      (e2 := .add (.add (.var 0) (.neg (.add (.const 1) (.var 1)))) (.var 1)) (fun v => by cering) (fun v => by cering)
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) ?_)
  have hN := norm_nonneg V
  have hNA : R.Le (norm V) A := R.le_trans hV (R.le_trans (R.mul_le_mul_left' hA hH1)
    (R.le_of_eqv (RE.eqv [A] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrell)))
  have hE := R.exp_mono hNA
  generalize norm V = N at r hN hNA hV hE ⊢
  generalize norm (exp V + -(ofR (R.ofQ 1) + V)) = X at r ⊢
  have h1 : R.Le (N * N * R.exp N) ((A * H) * A * R.exp A) :=
    rmul_le2 (rmul_le2 hV hNA (R.mul_nonneg hA hH) hN) hE (R.mul_nonneg (R.mul_nonneg hA hH) hA) (R.exp_nonneg _)
  have h3 : R.Le (R.ofQ 0) (R.ofQ (mq 3) * A) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hA
  have hA3 : R.Le A (R.exp (R.ofQ (mq 3) * A)) := R.le_trans (ts_three A hA) (R.le_exp_self h3)
  have hAA : R.Le (A * A * R.exp A) (R.exp (R.ofQ (mq 3) * A)) :=
    R.le_trans (R.mul_le_mul_nonneg (sh_sq_exp hA) (R.exp_nonneg _)) (R.le_of_eqv (R.eqv_trans
      (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [A] (e1 := .add (.add (.var 0) (.var 0)) (.var 0))
        (e2 := .mul (.const (mq 3)) (.var 0)) fun v => by qrell))))
  refine R.le_trans (R.add_le_add (R.le_trans r h1) hV) (R.le_trans (R.le_of_eqv (RE.eqv [A, H, R.exp A]
    (e1 := .add (.mul (.mul (.mul (.var 0) (.var 1)) (.var 0)) (.var 2)) (.mul (.var 0) (.var 1)))
    (e2 := .add (.mul (.var 1) (.mul (.mul (.var 0) (.var 0)) (.var 2))) (.mul (.var 1) (.var 0)))
    fun v => by qrell)) (R.le_trans (R.add_le_add (R.mul_le_mul_left' hH hAA) (R.mul_le_mul_left' hH hA3)) ?_))
  exact R.le_of_eqv (RE.eqv [H, R.exp (R.ofQ (mq 3) * A)] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.var 0) (.mul (.const 2) (.var 1))) fun v => by qrell)

/-- `|π(2w+h)h| ≤ (8|w| + 4)|h|` for `|h| ≤ 1`. -/
theorem ts_vb (w h : R) (hh : R.Le (R.abs h) (R.ofQ 1)) :
    R.Le (R.abs (-(R.pi * ((w + w + h) * h)))) ((R.ofQ (mq 8) * R.abs w + R.ofQ 4) * R.abs h) := by
  refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.abs_of_nonneg ts_pi_nn) (R.abs_mul_eqv _ _)))) ?_
  have h1 : R.Le (R.abs (w + w + h)) (R.abs w + R.abs w + R.ofQ 1) :=
    R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.abs_add_le _ _) hh)
  refine R.le_trans (rmul_le2 R.pi_le_four (R.mul_le_mul_nonneg h1 (R.abs_nonneg h))
    (R.ofQ_le (by unfold Q.Le; decide)) (R.mul_nonneg (R.abs_nonneg _) (R.abs_nonneg _))) (R.le_of_eqv ?_)
  exact RE.eqv [R.abs w, R.abs h] (e1 := .mul (.const 4) (.mul (.add (.add (.var 0) (.var 0)) (.const 1)) (.var 1)))
    (e2 := .mul (.add (.mul (.const (mq 8)) (.var 0)) (.const 4)) (.var 1)) fun v => by qrell

theorem ts_mexp (E F : Cx) : Eqv (E * F + -E) (E * (F + -ofR (R.ofQ 1))) :=
  CE.eqv [E, F] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 0)))
    (e2 := .mul (.var 0) (.add (.var 1) (.neg (.const 1)))) (fun v => by cering) (fun v => by cering)

theorem ts_eB (N : Nat) : R.Le (R.exp (R.ofQ (mq N))) (R.ofQ (mq (eB N))) :=
  R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)

/-- The Lipschitz constant of the terms of `tsS`. -/
abbrev tsKS (B : Nat) : Nat := 2 * eB 12 * (shKc B 24 * latKP 7)

/-- **Termwise Lipschitz bound for `e^{−π(x+n)²}`.** -/
theorem tsG_lip {B : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq B))) {h : R} (hh : R.Le (R.abs h) (R.ofQ 1))
    (n : Int) : R.Le (norm (tsG (x + h) n + -tsG x n)) (R.abs h * (R.ofQ (mq (tsKS B)) * bRp 0 (zi n))) := by
  generalize hw : x + R.ofQ (ofInt n) = w
  have ea : Eqv (tsG (x + h) n) (exp (ofR (-(R.pi * (w * w)))) * exp (ofR (-(R.pi * ((w + w + h) * h))))) := by
    refine eqv_trans (eqv_symm (exp_ofR _)) (eqv_trans (exp_respects (eqv_trans (ofR_respects' ?_) (ofR_add _ _)))
      (exp_add _ _))
    rw [← hw]
    exact RE.eqv [R.pi, x, h] (e1 := .neg (.mul (.var 0) (.mul (.add (.add (.var 1) (.var 2)) (.const (ofInt n)))
        (.add (.add (.var 1) (.var 2)) (.const (ofInt n))))))
      (e2 := .add (.neg (.mul (.var 0) (.mul (.add (.var 1) (.const (ofInt n))) (.add (.var 1) (.const (ofInt n))))))
        (.neg (.mul (.var 0) (.mul (.add (.add (.add (.var 1) (.const (ofInt n))) (.add (.var 1) (.const (ofInt n))))
          (.var 2)) (.var 2))))) fun v => by qrell
  have e0 : Eqv (tsG x n) (exp (ofR (-(R.pi * (w * w))))) := by rw [← hw]; exact eqv_symm (exp_ofR _)
  have hn0 : R.Eqv (norm (exp (ofR (-(R.pi * (w * w)))))) (R.exp (-(R.pi * (w * w)))) :=
    R.eqv_trans (norm_respects (exp_ofR _)) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _)))
  have hA : R.Le (R.ofQ 0) (R.ofQ (mq 8) * R.abs w + R.ofQ 4) :=
    ell_add_nn (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _)) (R.ofQ_le (by unfold Q.Le; decide))
  have hV : R.Le (norm (ofR (-(R.pi * ((w + w + h) * h))))) ((R.ofQ (mq 8) * R.abs w + R.ofQ 4) * R.abs h) :=
    R.le_of_eqv_of_le (norm_ofR _) (ts_vb w h hh)
  have X := ts_exp1 _ hA (R.abs_nonneg h) hh hV
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects ea (neg_respects e0)) (ts_mexp _ _)))
    (R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_respects hn0 (R.eqv_refl _)))
      (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) X) ?_)))
  have W := sh_w1' hx 24 n
  rw [hw] at W
  have eE : R.Eqv (R.exp (-(R.pi * (w * w))) * (R.abs h * (R.ofQ 2 * R.exp (R.ofQ (mq 3) * (R.ofQ (mq 8) * R.abs w + R.ofQ 4)))))
      (R.abs h * (R.ofQ 2 * (R.exp (-(R.pi * (w * w)) + R.ofQ (mq 24) * R.abs w) * R.exp (R.ofQ (mq 12))))) := by
    refine R.eqv_trans (RE.eqv [R.exp (-(R.pi * (w * w))), R.abs h, R.exp (R.ofQ (mq 3) * (R.ofQ (mq 8) * R.abs w + R.ofQ 4))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.const 2) (.var 2))))
      (e2 := .mul (.var 1) (.mul (.const 2) (.mul (.var 0) (.var 2)))) fun v => by qrell) ?_
    refine R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.eqv_symm (R.exp_add _ _))
      (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))))
    exact RE.eqv [R.pi, w, R.abs w] (e1 := .add (.neg (.mul (.var 0) (.mul (.var 1) (.var 1))))
        (.mul (.const (mq 3)) (.add (.mul (.const (mq 8)) (.var 2)) (.const 4))))
      (e2 := .add (.add (.neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) (.mul (.const (mq 24)) (.var 2)))
        (.const (mq 12))) fun v => by qrell
  refine R.le_trans (R.le_of_eqv eE) (R.mul_le_mul_left' (R.abs_nonneg h) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) (rmul_le2 W (ts_eB 12) (sh_nn _ _) (R.exp_nonneg _)))
    (R.le_of_eqv ?_)))
  exact RE.eqv [bRp 0 (zi n)] (e1 := .mul (.const 2) (.mul (.mul (.const (mq (shKc B 24 * latKP 7))) (.var 0))
      (.const (mq (eB 12))))) (e2 := .mul (.const (mq (tsKS B))) (.var 0)) fun v => by qrell

theorem ts_two_nn : R.Le (R.ofQ 0) (R.ofQ 2) := R.ofQ_le (by unfold Q.Le; decide)

/-- `‖2πi u‖ ≤ 8|u|`. -/
theorem ts_c2pi_le (u : R) : R.Le (norm (c2pi * ofR u)) (R.ofQ (mq 8) * R.abs u) := by
  have hre : R.Eqv (c2pi * ofR u).re (R.ofQ 0) := RE.eqv [R.pi, u]
    (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0)))) (e2 := .const 0)
    fun v => by qrell
  have him : R.Eqv (c2pi * ofR u).im ((R.ofQ 2 * R.pi) * u) := RE.eqv [R.pi, u]
    (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
    (e2 := .mul (.mul (.const 2) (.var 0)) (.var 1)) fun v => by qrell
  refine R.le_of_eqv_of_le (R.add_respects (R.eqv_trans (R.abs_respects hre) R.abs_zero_eqv)
    (R.eqv_trans (R.abs_respects him) (R.abs_mul_eqv _ _))) ?_
  have h2 : R.Le (R.abs (R.ofQ 2 * R.pi)) (R.ofQ (mq 8)) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg (R.mul_nonneg ts_two_nn ts_pi_nn)) (R.le_trans
      (R.mul_le_mul_left' ts_two_nn R.pi_le_four) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 2) (.const 4))
        (e2 := .const (mq 8)) fun v => by qrell)))
  exact R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ 2 * R.pi) * R.abs u] (e1 := .add (.const 0) (.var 0))
    (e2 := .var 0) fun v => by qrell)) (R.mul_le_mul_nonneg h2 (R.abs_nonneg u))

/-- The Lipschitz constant of the terms of `tsD`. -/
abbrev tsKT : Nat := 4 * (shKc 0 24 * latKP 7)

theorem ts_assoc3 (a b c : Cx) : Eqv (a * (b * c)) ((a * b) * c) :=
  CE.eqv [a, b, c] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (fun v => by cering) (fun v => by cering)

/-- **Termwise Lipschitz bound for `e^{−πk²}e(kx)`.** -/
theorem tsE_lip (x : R) {h : R} (hh : R.Le (R.abs h) (R.ofQ 1)) (k : Int) :
    R.Le (norm (tsE (x + h) k + -tsE x k)) (R.abs h * (R.ofQ (mq tsKT) * bRp 0 (zi k))) := by
  have ea : Eqv (tsE (x + h) k) ((gq (R.ofQ 1) (k * k) * ee (R.ofQ (ofInt k) * x)) * ee (R.ofQ (ofInt k) * h)) :=
    eqv_trans (mul_respects (eqv_refl _) (eqv_trans (ee_respects (RE.eqv [R.ofQ (ofInt k), x, h]
      (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
      fun v => by qrell)) (eqv_symm (ee_add _ _)))) (ts_assoc3 _ _ _)
  have hG : R.Le (norm (gq (R.ofQ 1) (k * k) * ee (R.ofQ (ofInt k) * x)))
      (R.ofQ 2 * R.exp (-(R.pi * R.ofQ (ofInt (k * k)) * R.ofQ 1))) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans
      (R.mul_le_mul_nonneg (norm_ee_le _) (norm_nonneg _)) (R.mul_le_mul_left' ts_two_nn
        (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _)))))))
  have hA : R.Le (R.ofQ 0) (R.ofQ (mq 8) * R.abs (R.ofQ (ofInt k))) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _)
  have hV : R.Le (norm (c2pi * ofR (R.ofQ (ofInt k) * h))) ((R.ofQ (mq 8) * R.abs (R.ofQ (ofInt k))) * R.abs h) :=
    R.le_trans (ts_c2pi_le _) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_mul_eqv _ _))
      (RE.eqv [R.abs (R.ofQ (ofInt k)), R.abs h] (e1 := .mul (.const (mq 8)) (.mul (.var 0) (.var 1)))
        (e2 := .mul (.mul (.const (mq 8)) (.var 0)) (.var 1)) fun v => by qrell)))
  have X := ts_exp1 _ hA (R.abs_nonneg h) hh hV
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects ea (eqv_refl _)) (ts_mexp _ _)))
    (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hG X (R.mul_nonneg ts_two_nn (R.exp_nonneg _))
      (norm_nonneg _)) ?_))
  have W := sh_w1' (x := R.ofQ 0) (B := 0) (R.le_of_eqv R.abs_zero_eqv) 24 k
  have hab : R.Eqv (R.abs (R.ofQ 0 + R.ofQ (ofInt k))) (R.abs (R.ofQ (ofInt k))) :=
    R.abs_respects (RE.eqv [] (e1 := .add (.const 0) (.const (ofInt k))) (e2 := .const (ofInt k)) fun v => by qrell)
  have eE : R.Eqv (R.exp (-(R.pi * R.ofQ (ofInt (k * k)) * R.ofQ 1)) * R.exp (R.ofQ (mq 3) * (R.ofQ (mq 8) * R.abs (R.ofQ (ofInt k)))))
      (R.exp (-(R.pi * ((R.ofQ 0 + R.ofQ (ofInt k)) * (R.ofQ 0 + R.ofQ (ofInt k)))) +
        R.ofQ (mq 24) * R.abs (R.ofQ 0 + R.ofQ (ofInt k)))) := by
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (R.eqv_trans ?_ (R.add_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm hab)))))
    exact RE.eqv [R.pi, R.abs (R.ofQ (ofInt k))] (e1 := .add (.neg (.mul (.mul (.var 0) (.const (ofInt (k * k)))) (.const 1)))
        (.mul (.const (mq 3)) (.mul (.const (mq 8)) (.var 1))))
      (e2 := .add (.neg (.mul (.var 0) (.mul (.add (.const 0) (.const (ofInt k))) (.add (.const 0) (.const (ofInt k))))))
        (.mul (.const (mq 24)) (.var 1))) fun v => by qrell
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-(R.pi * R.ofQ (ofInt (k * k)) * R.ofQ 1)), R.abs h,
      R.exp (R.ofQ (mq 3) * (R.ofQ (mq 8) * R.abs (R.ofQ (ofInt k))))]
    (e1 := .mul (.mul (.const 2) (.var 0)) (.mul (.var 1) (.mul (.const 2) (.var 2))))
    (e2 := .mul (.var 1) (.mul (.const 4) (.mul (.var 0) (.var 2)))) fun v => by qrell)) ?_
  refine R.mul_le_mul_left' (R.abs_nonneg h) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide))
    (R.le_trans (R.le_of_eqv eE) W)) (R.le_of_eqv ?_))
  exact RE.eqv [bRp 0 (zi k)] (e1 := .mul (.const 4) (.mul (.const (mq (shKc 0 24 * latKP 7))) (.var 0)))
    (e2 := .mul (.const (mq tsKT)) (.var 0)) fun v => by qrell

/-- A difference of two dominated series, bounded termwise. -/
theorem ts_bzs_diff {f g : Int → Cx} {K K' : Nat} (hf : BZD f K 0) (hg : BZD g K' 0) {c : R}
    (hc : R.Le (R.ofQ 0) c) (hb : ∀ n, R.Le (norm (f n + -g n)) (c * bRp 0 (zi n))) :
    R.Le (norm (bzs f hf + -bzs g hg)) ((c + c) * R.ofQ (mq (0 + 2))) := by
  have hd := zd_add hf (zd_neg hg)
  have S1 := bzs_add hf (zd_neg hg) hd
  have S2 := bzs_neg hg (zd_neg hg)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (eqv_symm S2)) (eqv_symm S1)))
    (bzs_norm_le hd hc hb)

theorem ts_reassoc (H : R) (K : Nat) (b : R) : R.Eqv (H * (R.ofQ (mq K) * b)) ((H * R.ofQ (mq K)) * b) :=
  RE.eqv [H, b] (e1 := .mul (.var 0) (.mul (.const (mq K)) (.var 1))) (e2 := .mul (.mul (.var 0) (.const (mq K))) (.var 1))
    fun v => by qrell

theorem ts_four (H : R) (K : Nat) : R.Eqv (((H * R.ofQ (mq K)) + (H * R.ofQ (mq K))) * R.ofQ (mq (0 + 2)))
    (H * R.ofQ (mq (4 * K))) :=
  RE.eqv [H] (e1 := .mul (.add (.mul (.var 0) (.const (mq K))) (.mul (.var 0) (.const (mq K)))) (.const (mq (0 + 2))))
    (e2 := .mul (.var 0) (.const (mq (4 * K)))) fun v => by qrell

/-- **`tsS` is Lipschitz**: `‖tsS(x+h) − tsS(x)‖ ≤ 4K_B|h|` for `|x| ≤ B`, `|h| ≤ 1`. -/
theorem tsS_lip {B : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq B))) {h : R} (hh : R.Le (R.abs h) (R.ofQ 1)) :
    R.Le (norm (tsS (x + h) + -tsS x)) (R.abs h * R.ofQ (mq (4 * tsKS B))) :=
  R.le_trans (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (tsS_any hx)))))
    (ts_bzs_diff _ _ (R.mul_nonneg (R.abs_nonneg h) (R.ofQ_le (ofInt_nonneg _)))
      fun n => R.le_of_le_of_eqv (tsG_lip hx hh n) (ts_reassoc _ _ _))) (R.le_of_eqv (ts_four _ _))

/-- **`tsD` is Lipschitz**: `‖tsD(x+h) − tsD(x)‖ ≤ 4K|h|` for `|h| ≤ 1`. -/
theorem tsD_lip (x : R) {h : R} (hh : R.Le (R.abs h) (R.ofQ 1)) :
    R.Le (norm (tsD (x + h) + -tsD x)) (R.abs h * R.ofQ (mq (4 * tsKT))) :=
  R.le_trans (ts_bzs_diff _ _ (R.mul_nonneg (R.abs_nonneg h) (R.ofQ_le (ofInt_nonneg _)))
    fun n => R.le_of_le_of_eqv (tsE_lip x hh n) (ts_reassoc _ _ _)) (R.le_of_eqv (ts_four _ _))

/-! ## Density -/

theorem ts_ofQ (q : Q) : R.Eqv (R.ofQ q) (R.ofQ (ofInt q.num * invSucc (q.den - 1))) := by
  have hd : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.den_pos
  refine R.ofQ_eqv ?_
  unfold Q.Eqv; simp only [mul_num, mul_den, ofInt, invSucc]; rw [hd]; push_cast; iring

/-- At every rational point. -/
theorem theta_shift_Q (q : Q) : Eqv (tsS (R.ofQ q)) (tsD (R.ofQ q)) :=
  eqv_trans (tsS_congr (ts_ofQ q)) (eqv_trans (theta_shift_rat _ _) (tsD_congr (R.eqv_symm (ts_ofQ q))))

theorem ts_split (S S' D D' : Cx) : Eqv (S + -D) ((S + -S') + (S' + -D') + -(D + -D')) :=
  CE.eqv [S, S', D, D'] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 3)))) (.neg (.add (.var 2) (.neg (.var 3)))))
    (fun v => by cering) (fun v => by cering)

theorem ts_of_sub {a b : Cx} (h : Eqv (a + -b) (ofR (R.ofQ 0))) : Eqv a b :=
  eqv_trans (CE.eqv [a, b] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (add_respects h (eqv_refl _)) (zero_add' _))

theorem ts_seq (x : R) (N : Nat) : R.Le (R.abs (x + -R.ofQ (x.seq N))) (R.ofQ (invSucc N)) :=
  R.abs_le_of_both (R.le_trans (R.add_le_add (R.upper_seq x N) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.add (.const (x.seq N)) (.const (invSucc N))) (.neg (.const (x.seq N)))) (e2 := .const (invSucc N))
    fun v => by qrell))) (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const (x.seq N)))))
      (e2 := .add (.const (x.seq N)) (.neg (.var 0))) fun v => by qrell)) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.neg_le_neg (R.lower_seq x N))) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (x.seq N)) (.neg (.add (.const (x.seq N)) (.neg (.const (invSucc N))))))
          (e2 := .const (invSucc N)) fun v => by qrell))))

/-- The density step, with abstract Lipschitz constants. -/
theorem ts_close (x : R) {C1 C2 : Nat}
    (LS : ∀ {y h : R}, R.Le (R.abs y) (R.ofQ (mq (R.bound x + 2))) → R.Le (R.abs h) (R.ofQ 1) →
      R.Le (norm (tsS (y + h) + -tsS y)) (R.abs h * R.ofQ (mq C1)))
    (LD : ∀ (y : R) {h : R}, R.Le (R.abs h) (R.ofQ 1) → R.Le (norm (tsD (y + h) + -tsD y)) (R.abs h * R.ofQ (mq C2)))
    (N : Nat) : R.Le (norm (tsS x + -tsD x)) (R.ofQ 0 + R.ofQ (ofInt ((C1 + C2 : Nat) : Int) * invSucc N)) := by
  have hseq := ts_seq x N
  generalize x.seq N = q at hseq
  generalize hh : x + -R.ofQ q = h at hseq
  have hx : R.Eqv x (R.ofQ q + h) := by
    rw [← hh]; exact RE.eqv [x] (e1 := .var 0) (e2 := .add (.const q) (.add (.var 0) (.neg (.const q)))) fun v => by qrell
  have h1 : R.Le (R.abs h) (R.ofQ 1) := R.le_trans hseq (R.ofQ_le (by unfold Q.Le invSucc; show (1 : Int) * 1 ≤ 1 * ((N + 1 : Nat) : Int); omega))
  have hqB : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq (R.bound x + 2))) := by
    have e : R.Eqv (R.ofQ q) (x + -h) := by
      rw [← hh]; exact RE.eqv [x] (e1 := .const q) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const q)))))
        fun v => by qrell
    refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
      (R.abs_le_bound1 x) (R.le_of_eqv_of_le (R.abs_neg_eqv _) h1)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq (R.bound x + 1))) (.const 1)) (e2 := .const (mq (R.bound x + 2))) fun v => by qrell))))
  have L1 := LS hqB h1
  have L2 := LD (R.ofQ q) h1
  have M := theta_shift_Q q
  have hM : R.Le (norm (tsS (R.ofQ q) + -tsD (R.ofQ q))) (R.ofQ 0) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects M (eqv_refl _)) (sub_self_zero _)))
      (R.le_of_eqv (R.eqv_trans (norm_ofR _) R.abs_zero_eqv))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (tsS_congr hx) (neg_respects (tsD_congr hx)))
    (ts_split _ (tsS (R.ofQ q)) _ (tsD (R.ofQ q))))) (R.le_trans (norm_add_le _ _) (R.le_trans
      (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add L1 hM)) (R.le_of_eqv_of_le (norm_neg _) L2)) ?_))
  have hH := R.abs_nonneg h
  generalize R.abs h = H at hH hseq ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [H] (e1 := .add (.add (.mul (.var 0) (.const (mq C1)))
      (.const 0)) (.mul (.var 0) (.const (mq C2))))
    (e2 := .mul (.var 0) (.const (mq (C1 + C2)))) fun v => by qrell))
    (R.le_trans (R.mul_le_mul_nonneg hseq (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (invSucc N)) (.const (mq (C1 + C2))))
    (e2 := .add (.const 0) (.const (ofInt ((C1 + C2 : Nat) : Int) * invSucc N)))
    fun v => by qrell

/-- **The theta transformation at a real shift**: `Σ_n e^{−π(x+n)²} = Σ_k e^{−πk²} e(kx)` for every real `x`. -/
theorem theta_shift (x : R) : Eqv (tsS x) (tsD x) :=
  ts_of_sub (eqv_zero_of_norm (R.le_of_le_add_small (ts_close x (fun hy hh => tsS_lip hy hh) (fun y _ hh => tsD_lip y hh))))

end Cx

end TDLean.Constructive
