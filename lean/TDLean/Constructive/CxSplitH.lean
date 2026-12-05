/-
  TDLean.Constructive.CxSplitH -- **C3-3, part 1: the Riemann split series `Hs` at a continuous point**
  (docs/c3_scoping.md §2.1, §2.3, §5 row 3), choice-free.

  Notation: `L = ℤ[i]`, `γ = a + bi` (`Cx.lgm a b`), the complex Gaussian `Cx.cgs w = e^{−π w w̄}`
  (`|cgs w| = e^{−π|w|²}`), and for a point `z` **off the lattice with rate `k`**
  (`Cx.LA k z : ∀ a b, ‖z + γ‖ ≥ 1/(k+1)`, a `Prop`):
  * the first series `Cx.Hs1 k z hz = Σ_a Σ_b e^{−π|z+γ|²}/(z+γ)` (terms `Cx.hsT`, `1/(z+γ)` the
    constructive inverse with the rate `k`);
  * the dual series `Cx.Hs2 z = Σ_a Σ_b e^{−π|λ|²} e(a x + b y)/λ` (`λ = a + bi`, `z = x + iy`; terms
    `Cx.duT`, `1/λ = conj(wA a b)` the rational inverse of `CxClassLimit2`, `0` at `λ = 0`), a total
    function of `z`;
  * **`Cx.Hs k z hz = Hs1 − i·Hs2`**, i.e.
    `Hs(z) = Σ_γ e^{−π|z+γ|²}/(z+γ) − i Σ_{λ≠0} e^{−π|λ|²} e(Re(λ̄z))/λ`, the closed form of C2's class
    limit (`CxClassLimit8`, `LgC = (1/M) conj(Hs(β/M))`).

  The dominations come from **the weighted Gaussian bound** (`Cx.sh_w1`): for `|x| ≤ B`, `c ∈ ℕ`,
  `e^{−π(x+a)² + c|x+a|} ≤ e^{c² + 16B² + 1} e^{−π(a²+1)/8}` (from `Cx.ell_expo`), and its two-dimensional
  form (`Cx.sh_gw`): `‖cgs(z+γ)‖ e^{c‖z+γ‖}` is product-dominated by `bRp 0 (zi a) · bRp 0 (zi b)`, with an
  explicit constant, for `‖z‖ ≤ B`. The weight `e^{c‖w‖}` absorbs the polynomial factors of the
  second-order remainders (`CxSplitH2`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllTheta
import TDLean.Constructive.CxClassLimit2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The weighted Gaussian bound in one variable -/

/-- **One-dimensional weighted Gaussian bound**: `−π(x+a)² + c|x+a| ≤ c² + 16B² + 1 − π(a²+1)/8`
for `|x| ≤ B`. -/
theorem sh_expo {B : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq B))) (c : Nat) (a : Int) :
    R.Le (-(R.pi * ((x + R.ofQ (ofInt a)) * (x + R.ofQ (ofInt a)))) + R.ofQ (mq c) * R.abs (x + R.ofQ (ofInt a)))
      (R.ofQ (mq (c * c + 16 * (B * B) + 1)) + -(R.pi * R.ofQ (ofInt (a * a + 1)) * R.ofQ (invSucc 7))) := by
  have ht : R.Le (R.abs (R.pi * x)) (R.ofQ (mq (4 * B))) := by
    refine R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_nonneg
      (R.le_of_eqv_of_le (R.abs_of_nonneg (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi))
        R.pi_le_four) (R.abs_nonneg _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hx)
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 4) (.const (mq B))) (e2 := .const (mq (4 * B)))
        fun v => by qrell))))
  have E := ell_expo a (a * a) (bsq_nn a) ht
  have N5 := R.sub_nonneg E
  generalize hu : x + R.ofQ (ofInt a) = u
  have hAA := abs_sq_eqv u
  generalize R.abs u = A at hAA ⊢
  have N1 : R.Le (R.ofQ 0) (u * u + -(R.ofQ (mq c) * A) + R.ofQ (mq c) * R.ofQ (mq c) * R.ofQ (invSucc 3)) :=
    R.le_of_le_of_eqv (R.mul_self_nonneg (A + -(R.ofQ (mq c) * R.ofQ (invSucc 1)))) (R.eqv_trans
      (RE.eqv [A] (e1 := .mul (.add (.var 0) (.neg (.mul (.const (mq c)) (.const (invSucc 1)))))
        (.add (.var 0) (.neg (.mul (.const (mq c)) (.const (invSucc 1))))))
        (e2 := .add (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const (mq c)) (.var 0))))
          (.mul (.mul (.const (mq c)) (.const (mq c))) (.const (invSucc 3)))) fun v => by qrell)
      (R.add_respects (R.add_respects hAA (R.eqv_refl _)) (R.eqv_refl _)))
  have N3 : R.Le (R.ofQ 0) ((R.pi + -R.ofQ 2) * R.ofQ (invSucc 1) * (u * u)) :=
    R.mul_nonneg (R.mul_nonneg (R.sub_nonneg R.two_le_pi) (R.ofQ_le (invSucc_nonneg 1))) (R.mul_self_nonneg u)
  have N4 : R.Le (R.ofQ 0) (R.pi * R.ofQ (invSucc 1) * (x * x)) :=
    R.mul_nonneg (R.mul_nonneg (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi)
      (R.ofQ_le (invSucc_nonneg 1))) (R.mul_self_nonneg x)
  have N2 : R.Le (R.ofQ 0) (R.ofQ (mq c) * R.ofQ (mq c) * R.ofQ (mq 3 * invSucc 3)) :=
    R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide))
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (ell_add_nn (ell_add_nn (ell_add_nn (ell_add_nn N1 N2) N3) N4) N5) ?_)
  rw [← hu]
  exact RE.eqv [R.pi, x, A]
    (e1 := .add (.add (.add (.add
      (.add (.add (.mul (.add (.var 1) (.const (ofInt a))) (.add (.var 1) (.const (ofInt a))))
        (.neg (.mul (.const (mq c)) (.var 2)))) (.mul (.mul (.const (mq c)) (.const (mq c))) (.const (invSucc 3))))
      (.mul (.mul (.const (mq c)) (.const (mq c))) (.const (mq 3 * invSucc 3))))
      (.mul (.mul (.add (.var 0) (.neg (.const 2))) (.const (invSucc 1)))
        (.mul (.add (.var 1) (.const (ofInt a))) (.add (.var 1) (.const (ofInt a))))))
      (.mul (.mul (.var 0) (.const (invSucc 1))) (.mul (.var 1) (.var 1))))
      (.add (.add (.const (mq (4 * B * (4 * B) + 1))) (.neg (.mul (.mul (.var 0) (.const (ofInt (a * a + 1))))
        (.const (invSucc 7))))) (.neg (.add (.neg (.mul (.mul (.var 0) (.const (ofInt (a * a + a * a))))
          (.const (invSucc 3)))) (.neg (.mul (.const (ofInt a)) (.mul (.var 0) (.var 1))))))))
    (e2 := .add (.add (.const (mq (c * c + 16 * (B * B) + 1))) (.neg (.mul (.mul (.var 0)
        (.const (ofInt (a * a + 1)))) (.const (invSucc 7)))))
      (.neg (.add (.neg (.mul (.var 0) (.mul (.add (.var 1) (.const (ofInt a))) (.add (.var 1) (.const (ofInt a))))))
        (.mul (.const (mq c)) (.var 2))))) fun v => by qrell

/-- The constant of the weighted bound. -/
abbrev shKc (B c : Nat) : Nat := eB (c * c + 16 * (B * B) + 1)

/-- **`e^{−π(x+a)² + c|x+a|} ≤ shKc · e^{−π(a²+1)/8}`** for `|x| ≤ B`. -/
theorem sh_w1 {B : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq B))) (c : Nat) (a : Int) :
    R.Le (R.exp (-(R.pi * ((x + R.ofQ (ofInt a)) * (x + R.ofQ (ofInt a)))) + R.ofQ (mq c) * R.abs (x + R.ofQ (ofInt a))))
      (R.ofQ (mq (shKc B c)) * norm (gq (R.ofQ (invSucc 7)) (a * a + 1))) := by
  have hE : R.Le (R.exp (R.ofQ (mq (c * c + 16 * (B * B) + 1)))) (R.ofQ (mq (shKc B c))) :=
    R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)
  refine R.le_trans (R.exp_mono (sh_expo hx c a)) (R.le_trans (R.le_of_eqv (R.exp_add _ _))
    (R.le_trans (R.mul_le_mul_nonneg hE (R.exp_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_of_eqv (R.eqv_symm (gq_norm _ _))))))

theorem sh_zi (a : Int) : (((zi a : Nat) : Int) + 1) * (((zi a : Nat) : Int) + 1) ≤ 16 * (a * a + 1) := by
  have h1 := zi_sq_le2 a
  have h2 := bsq_nn a
  generalize (((zi a : Nat) : Int) + 1) * (((zi a : Nat) : Int) + 1) = X at *
  generalize a * a = Y at *
  omega

/-- The Gaussian `e^{−π(a²+1)/8}` against the lattice rate `bRp 0 (zi a)`. -/
theorem sh_gq_le (a : Int) :
    R.Le (norm (gq (R.ofQ (invSucc 7)) (a * a + 1))) (R.ofQ (mq (latKP 7)) * bRp 0 (zi a)) :=
  R.le_trans (gq_le_pt (R.ofQ_le (invSucc_nonneg 7)) (sh_zi a)) (lat_dP (L := 7) (R.le_refl _) (zi a))

theorem sh_w1' {B : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq B))) (c : Nat) (a : Int) :
    R.Le (R.exp (-(R.pi * ((x + R.ofQ (ofInt a)) * (x + R.ofQ (ofInt a)))) + R.ofQ (mq c) * R.abs (x + R.ofQ (ofInt a))))
      (R.ofQ (mq (shKc B c * latKP 7)) * bRp 0 (zi a)) :=
  R.le_trans (sh_w1 hx c a) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (sh_gq_le a))
    (R.le_of_eqv (RE.eqv [bRp 0 (zi a)] (e1 := .mul (.const (mq (shKc B c))) (.mul (.const (mq (latKP 7))) (.var 0)))
      (e2 := .mul (.const (mq (shKc B c * latKP 7))) (.var 0)) fun v => by qrell)))

/-! ## The lattice, the complex Gaussian, the off-lattice condition -/

/-- The lattice point `γ = a + bi`. -/
abbrev lgm (a b : Int) : Cx := ⟨R.ofQ (ofInt a), R.ofQ (ofInt b)⟩

/-- **The complex Gaussian** `e^{−π w w̄}` (`= e^{−π|w|²}`). -/
abbrev cgs (w : Cx) : Cx := exp (-(ofR R.pi * (w * conj w)))

theorem cgs_re (w : Cx) : R.Eqv (-(ofR R.pi * (w * conj w))).re
    (-(R.pi * (w.re * w.re)) + -(R.pi * (w.im * w.im))) :=
  RE.eqv [R.pi, w.re, w.im]
    (e1 := .neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.neg (.var 2))))))
      (.neg (.mul (.const 0) (.add (.mul (.var 1) (.neg (.var 2))) (.mul (.var 2) (.var 1)))))))
    (e2 := .add (.neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) (.neg (.mul (.var 0) (.mul (.var 2) (.var 2)))))
    fun v => by qrell

/-- **The two-dimensional weighted Gaussian bound**: `‖cgs(z+γ)‖ e^{c‖z+γ‖}` is product-dominated. -/
theorem sh_gw {B : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq B))) (c : Nat) (a b : Int) :
    R.Le (norm (cgs (z + lgm a b)) * R.exp (R.ofQ (mq c) * norm (z + lgm a b)))
      ((R.ofQ (mq (2 * (shKc B c * latKP 7))) * bRp 0 (zi a)) * (R.ofQ (mq (shKc B c * latKP 7)) * bRp 0 (zi b))) := by
  have hx : R.Le (R.abs z.re) (R.ofQ (mq B)) := R.le_trans (abs_re_le z) hz
  have hy : R.Le (R.abs z.im) (R.ofQ (mq B)) := R.le_trans (abs_im_le z) hz
  have w1 := sh_w1' hx c a
  have w2 := sh_w1' hy c b
  have hg := norm_exp_le2 (-(ofR R.pi * ((z + lgm a b) * conj (z + lgm a b))))
  have e : R.Eqv (R.exp (-(ofR R.pi * ((z + lgm a b) * conj (z + lgm a b)))).re * R.exp (R.ofQ (mq c) * norm (z + lgm a b)))
      (R.exp (-(R.pi * ((z.re + R.ofQ (ofInt a)) * (z.re + R.ofQ (ofInt a)))) + R.ofQ (mq c) * R.abs (z.re + R.ofQ (ofInt a))) *
       R.exp (-(R.pi * ((z.im + R.ofQ (ofInt b)) * (z.im + R.ofQ (ofInt b)))) + R.ofQ (mq c) * R.abs (z.im + R.ofQ (ofInt b)))) := by
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))
    refine R.eqv_trans (R.add_respects (cgs_re _) (R.eqv_refl _)) ?_
    exact RE.eqv [R.pi, z.re + R.ofQ (ofInt a), z.im + R.ofQ (ofInt b), R.abs (z.re + R.ofQ (ofInt a)),
        R.abs (z.im + R.ofQ (ofInt b))]
      (e1 := .add (.add (.neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) (.neg (.mul (.var 0) (.mul (.var 2) (.var 2)))))
        (.mul (.const (mq c)) (.add (.var 3) (.var 4))))
      (e2 := .add (.add (.neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) (.mul (.const (mq c)) (.var 3)))
        (.add (.neg (.mul (.var 0) (.mul (.var 2) (.var 2)))) (.mul (.const (mq c)) (.var 4)))) fun v => by qrell
  refine R.le_trans (R.mul_le_mul_nonneg hg (R.exp_nonneg _)) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.exp (-(ofR R.pi * ((z + lgm a b) * conj (z + lgm a b)))).re,
      R.exp (R.ofQ (mq c) * norm (z + lgm a b))] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.var 1))
      (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qrell) (R.mul_respects (R.eqv_refl _) e))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_nonneg w1 (R.exp_nonneg _))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left'
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) w2)) (R.le_of_eqv ?_)
  exact RE.eqv [bRp 0 (zi a), bRp 0 (zi b)]
    (e1 := .mul (.const (mq 2)) (.mul (.mul (.const (mq (shKc B c * latKP 7))) (.var 0))
      (.mul (.const (mq (shKc B c * latKP 7))) (.var 1))))
    (e2 := .mul (.mul (.const (mq (2 * (shKc B c * latKP 7)))) (.var 0)) (.mul (.const (mq (shKc B c * latKP 7))) (.var 1)))
    fun v => by qrell

theorem sh_exp0 (X : R) : R.Eqv (R.exp (R.ofQ (mq 0) * X)) (R.ofQ 1) :=
  R.eqv_trans (R.exp_respects (RE.eqv [X] (e1 := .mul (.const (mq 0)) (.var 0)) (e2 := .const 0)
    fun v => by qrell)) R.exp_zero

/-- The unweighted form (`c = 0`). -/
theorem sh_g0 {B : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq B))) (a b : Int) :
    R.Le (norm (cgs (z + lgm a b)))
      ((R.ofQ (mq (2 * (shKc B 0 * latKP 7))) * bRp 0 (zi a)) * (R.ofQ (mq (shKc B 0 * latKP 7)) * bRp 0 (zi b))) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [norm (cgs (z + lgm a b))] (e1 := .var 0)
    (e2 := .mul (.var 0) (.const 1)) fun v => by qrell) (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm (sh_exp0 _))))) (sh_gw hz 0 a b)

/-- **`z` is off the lattice with rate `k`**: `‖z + γ‖ ≥ 1/(k+1)` for every `γ ∈ ℤ[i]`. -/
def LA (k : Nat) (z : Cx) : Prop := ∀ a b : Int, R.Le (R.ofQ (invSucc k)) (norm (z + lgm a b))

/-! ## The first series -/

/-- **The term `e^{−π|z+γ|²}/(z+γ)`.** -/
abbrev hsT (k : Nat) (z : Cx) (hz : LA k z) (a b : Int) : Cx := cgs (z + lgm a b) * inv (z + lgm a b) ⟨k, hz a b⟩

/-- The product-domination constants of the first series. -/
abbrev hsKA (k B : Nat) : Nat := 2 * (k + 1) * (2 * (shKc B 0 * latKP 7))
abbrev hsKB (B : Nat) : Nat := shKc B 0 * latKP 7

theorem hsT_dom (k : Nat) {B : Nat} {z : Cx} (hB : R.Le (norm z) (R.ofQ (mq B))) (hz : LA k z) (a b : Int) :
    R.Le (norm (hsT k z hz a b)) ((R.ofQ (mq (hsKA k B)) * bRp 0 (zi a)) * (R.ofQ (mq (hsKB B)) * bRp 0 (zi b))) := by
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans
    (R.mul_le_mul_nonneg (inv_bdK _ rfl) (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) (sh_g0 hB a b)) (R.le_of_eqv ?_))))
  exact RE.eqv [bRp 0 (zi a), bRp 0 (zi b)]
    (e1 := .mul (.const (mq (2 * (k + 1)))) (.mul (.mul (.const (mq (2 * (shKc B 0 * latKP 7)))) (.var 0))
      (.mul (.const (mq (shKc B 0 * latKP 7))) (.var 1))))
    (e2 := .mul (.mul (.const (mq (hsKA k B))) (.var 0)) (.mul (.const (mq (hsKB B))) (.var 1))) fun v => by qrell

/-- **`Σ_γ e^{−π|z+γ|²}/(z+γ)`** (iterated over `a`, then `b`). -/
def Hs1 (k : Nat) (z : Cx) (hz : LA k z) : Cx :=
  bzs (fun a => bzs (fun b => hsT k z hz a b) (pd_row (hsT_dom k (norm_le_cxM z) hz) a))
    (pd_R (hsT_dom k (norm_le_cxM z) hz))

/-! ## The dual series -/

/-- **The dual term** `e^{−π|λ|²} e(ax + by)/λ` (`λ = a + bi`, `1/λ = conj(wA a b)`, `0` at `λ = 0`). -/
abbrev duT (z : Cx) (a b : Int) : Cx :=
  conj (wA a b) * (gq (R.ofQ 1) (a * a) * gq (R.ofQ 1) (b * b)) * ee (R.ofQ (ofInt a) * z.re + R.ofQ (ofInt b) * z.im)

theorem sh_hy1 : R.Le (R.ofQ (invSucc 0)) (R.ofQ 1) := R.le_of_eqv (R.ofQ_eqv (by unfold Q.Eqv invSucc; decide))

abbrev duKA : Nat := 4 * (latKP 0 + 1)
abbrev duKB : Nat := latKP 0 + 1

theorem duT_dom (z : Cx) (a b : Int) :
    R.Le (norm (duT z a b)) ((R.ofQ (mq duKA) * bRp 0 (zi a)) * (R.ofQ (mq duKB) * bRp 0 (zi b))) := by
  have hw : R.Le (norm (conj (wA a b))) (R.ofQ (mq 2)) :=
    R.le_of_eqv_of_le (R.add_respects (R.eqv_refl _) (R.abs_neg_eqv _)) (wA_le a b)
  have hP : R.Le (R.ofQ 0) ((R.ofQ (mq (latKP 0 + 1)) * bRp 0 (zi a)) * (R.ofQ (mq (latKP 0 + 1)) * bRp 0 (zi b))) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))
  have hgg := R.le_trans (norm_mul_le _ _) (cl_mul_le (zd_gE sh_hy1 a) (zd_gE sh_hy1 b) (norm_nonneg _) (norm_nonneg _))
  have h1 := R.le_trans (norm_mul_le _ _) (rmul_le2 hw hgg (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 h1 (norm_ee_le _) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    hP) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [bRp 0 (zi a), bRp 0 (zi b)]
    (e1 := .mul (.mul (.const (mq 2)) (.mul (.mul (.const (mq (latKP 0 + 1))) (.var 0))
      (.mul (.const (mq (latKP 0 + 1))) (.var 1)))) (.const (mq 2)))
    (e2 := .mul (.mul (.const (mq duKA)) (.var 0)) (.mul (.const (mq duKB)) (.var 1))) fun v => by qrell

/-- **`Σ_{λ≠0} e^{−π|λ|²} e(Re(λ̄z))/λ`**, total in `z`. -/
def Hs2 (z : Cx) : Cx :=
  bzs (fun a => bzs (fun b => duT z a b) (pd_row (duT_dom z) a)) (pd_R (duT_dom z))

/-- **The split series** `Hs(z) = Σ_γ e^{−π|z+γ|²}/(z+γ) − i Σ_{λ≠0} e^{−π|λ|²} e(Re(λ̄z))/λ`. -/
def Hs (k : Nat) (z : Cx) (hz : LA k z) : Cx := Hs1 k z hz + -(cI * Hs2 z)

end Cx

end TDLean.Constructive
