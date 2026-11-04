/-
  TDLean.Constructive.CxSelSums -- **H1 (Selberg): the explicit sums of the race, bounded polynomially in `N`** (W701).

  The bounds `q2K`, `pKE`, `lowE` of `selberg_cond` (W561–W563) carry finite sums over the mollifier indices. Here
  each is bounded by a power of `N + 1` (or of `√(N₀+1)`), uniformly in the height:
  `Σ_{a,b ≤ N}|c_{ab}| ≤ (N+1)²` (`cMol_sum_le`); `|w_{ab,a′b′}| ≤ N + 1` from `|θ_{ab}| ≤ 2log(N+1)` (`wQ_abs_le`);
  `Σ⁴|w| ≤ (N+1)⁵` (`wQ_sum_le`), and with the weight `e^{ℓ/2}` for `ℓ ≤ 0` the same (`wQ_esum_le`);
  `Σ_{n ≤ N₀}|x_n| ≤ 2√(N₀+1)` and `Σ_{a ≤ N}|y_a| ≤ 2√(N+1)` (`xH_sum_le`, `yH_sum_le`, from `hsum_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPKInst

namespace TDLean.Constructive

open Q

namespace Cx

theorem rmul_one (x : R) : R.Eqv (x * R.ofQ 1) x :=
  RE.eqv [x] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc

theorem rmul_zero (x : R) : R.Eqv (x * R.ofQ 0) (R.ofQ 0) :=
  RE.eqv [x] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qringc

/-- A sum of terms `≤ c` is `≤ (n+1)c`. -/
theorem sumR_le_constR {g : Nat → R} {c : R} {n : Nat} (h : ∀ i, i ≤ n → R.Le (g i) c) :
    R.Le (R.sumR g n) (R.ofQ (mq (n + 1)) * c) :=
  R.le_trans (R.sumR_le h) (R.le_of_eqv (R.sumR_constR c n))

/-- A double sum of terms `≤ c` is `≤ (N+1)((N+1)c)`. -/
theorem sum2_le_const {F : Nat → Nat → R} {c : R} {N : Nat}
    (h : ∀ a b, a ≤ N → b ≤ N → R.Le (F a b) c) :
    R.Le (R.sumR (fun a => R.sumR (fun b => F a b) N) N) (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * c)) :=
  sumR_le_constR fun a ha => sumR_le_constR fun b hb => h a b ha hb

/-- A fourfold sum of terms `≤ c` is `≤ (N+1)⁴c`. -/
theorem sum4_le_const {F : Nat → Nat → Nat → Nat → R} {c : R} {N : Nat}
    (h : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (F a b a' b') c) :
    R.Le (R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' => F a b a' b') N) N) N) N)
      (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * c)))) :=
  sumR_le_constR fun a ha => sumR_le_constR fun b hb => sumR_le_constR fun a' ha' => sumR_le_constR fun b' hb' =>
    h a b a' b' ha hb ha' hb'

/-- **`Σ_{a,b ≤ N}|c_{ab}| ≤ (N+1)²`.** -/
theorem cMol_sum_le {η : Q} (hη : Q.Le 0 η) (N : Nat) :
    R.Le (R.sumR (fun a => R.sumR (fun b => R.abs (cMol (betaM η N) a b)) N) N)
      (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * R.ofQ (mq 1))) :=
  sum2_le_const fun a b _ _ => cMol_betaM_bd hη N a b

/-- `−¼(θ + θ′) ≤ log(N+1)` for `|θ|, |θ′| ≤ 2log(N+1)`. -/
theorem quarter_neg_le {θ θ' ℓ : R} (h1 : R.Le (R.abs θ) (ℓ + ℓ)) (h2 : R.Le (R.abs θ') (ℓ + ℓ)) :
    R.Le (-(R.ofQ (invSucc 3) * (θ + θ'))) ℓ := by
  have hs : R.Le (-(θ + θ')) (ℓ + ℓ + (ℓ + ℓ)) :=
    R.le_trans (R.neg_le_abs _) (R.le_trans (R.abs_add_le _ _) (R.add_le_add h1 h2))
  have e1 : R.Eqv (-(R.ofQ (invSucc 3) * (θ + θ'))) (R.ofQ (invSucc 3) * (-(θ + θ'))) :=
    RE.eqv [θ, θ'] (e1 := .neg (.mul (.const (invSucc 3)) (.add (.var 0) (.var 1))))
      (e2 := .mul (.const (invSucc 3)) (.neg (.add (.var 0) (.var 1)))) fun v => by qringc
  have e2 : R.Eqv (R.ofQ (invSucc 3) * (ℓ + ℓ + (ℓ + ℓ))) ℓ :=
    RE.eqv [ℓ] (e1 := .mul (.const (invSucc 3)) (.add (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0))))
      (e2 := .var 0) fun v => by qrpr
  exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) hs) (R.le_of_eqv e2))

/-- **`|w_{ab,a′b′}| ≤ N + 1`** for `a, b, a′, b′ ≤ N`. -/
theorem wQ_abs_le {η : Q} (hη : Q.Le 0 η) {N a b a' b' : Nat} (ha : a ≤ N) (hb : b ≤ N) (ha' : a' ≤ N) (hb' : b' ≤ N) :
    R.Le (R.abs (wQ η N a b a' b')) (R.ofQ (mq (N + 1))) := by
  have hc : R.Le (R.abs (cMol (betaM η N) a b * cMol (betaM η N) a' b')) (R.ofQ (mq (1 * 1))) :=
    R.abs_mul_mq (cMol_betaM_bd hη N a b) (cMol_betaM_bd hη N a' b')
  have hx : R.Le (R.exp (-(R.ofQ (invSucc 3) * (θab a b + θab a' b')))) (R.ofQ (mq (N + 1))) :=
    R.le_trans (R.exp_mono (quarter_neg_le (θab_abs_le ha hb) (θab_abs_le ha' hb'))) (R.le_of_eqv (R.exp_lnat N))
  refine R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (R.mul_le_mul_nonneg hc (R.abs_nonneg _)) ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.exp_nonneg _)) hx)) ?_
  exact R.le_of_eqv (R.eqv_trans (R.mul_respects (R.ofQ_eqv (by decide : Q.Eqv (mq (1 * 1)) 1)) (R.eqv_refl _))
    (R.eqv_trans (R.mul_comm _ _) (rmul_one _)))

/-- **`Σ⁴|w| ≤ (N+1)⁴(N+1)`.** -/
theorem wQ_sum_le {η : Q} (hη : Q.Le 0 η) (N : Nat) :
    R.Le (R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' => R.abs (wQ η N a b a' b')) N) N) N) N)
      (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * R.ofQ (mq (N + 1)))))) :=
  sum4_le_const fun _ _ _ _ ha hb ha' hb' => wQ_abs_le hη ha hb ha' hb'

/-- **The weighted sum** `Σ⁴|w|e^{ℓ/2} ≤ (N+1)⁵` when every exponent `ℓ_{ab,a′b′} ≤ 0`. -/
theorem wQ_esum_le {η : Q} (hη : Q.Le 0 η) (N : Nat) (ℓc : R)
    (hℓ : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc a b a' b') (R.ofQ 0)) :
    R.Le (R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
        R.abs (wQ η N a b a' b') * R.exp (R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) N) N) N) N)
      (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * R.ofQ (mq (N + 1)))))) := by
  refine sum4_le_const fun a b a' b' ha hb ha' hb' => ?_
  have he : R.Le (R.exp (R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) (R.ofQ 1) := by
    refine R.le_trans (R.exp_mono (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (hℓ a b a' b' ha hb ha' hb'))
      (R.le_of_eqv (rmul_zero _)))) (R.le_of_eqv R.exp_zero)
  refine R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) he) ?_
  exact R.le_trans (R.le_of_eqv (rmul_one _)) (wQ_abs_le hη ha hb ha' hb')

/-- **`Σ_{n ≤ N₀} |x_n| ≤ 2√(N₀+1)`**, `x_n = (n+1)^{−½}`. -/
theorem xH_sum_le (N0 : Nat) :
    R.Le (R.sumR (fun n => R.abs (xH n)) N0) (R.ofQ (mq 2) * R.rpowNeg (-R.ofQ (invSucc 1)) N0) :=
  R.le_trans (R.sumR_le fun _ _ => R.le_of_eqv (R.abs_of_nonneg (R.exp_nonneg _))) (hsum_le N0)

/-- **`Σ_{a ≤ N} |y_a| ≤ 2√(N+1)`**, `y_a = β_a x_a`, `|β_a| ≤ 1`. -/
theorem yH_sum_le {β : Nat → R} (hβ : ∀ k, R.Le (R.abs (β k)) (R.ofQ 1)) (N : Nat) :
    R.Le (R.sumR (fun a => R.abs (yH β a)) N) (R.ofQ (mq 2) * R.rpowNeg (-R.ofQ (invSucc 1)) N) := by
  refine R.le_trans (R.sumR_le fun a _ => ?_) (hsum_le N)
  refine R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (R.mul_le_mul_nonneg (hβ a) (R.abs_nonneg _)) ?_)
  exact R.le_of_eqv (R.eqv_trans (R.eqv_trans (R.mul_comm _ _) (rmul_one _)) (R.abs_of_nonneg (R.exp_nonneg _)))

end Cx

end TDLean.Constructive
