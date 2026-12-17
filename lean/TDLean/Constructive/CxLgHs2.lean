/-
  TDLean.Constructive.CxLgHs2 -- **heH′ step S1, part 2: the dual term and `LgC = (1/M)·conj(Hs)`**
  (docs/heH_scoping.md §2 L1, §5 S1), choice-free.

  For `M = P + 1`, a class `(r, s)`, `r, s < M`, and `z ≈ (r + si)/M`:
  * **`Cx.LS2_esum`**: finite sums of uniformly product-dominated lattice sums;
  * **`Cx.eQ_imod`**: `e((a mod M)·r/M) = e(a·r/M)`;
  * **`Cx.dual_Hs2`**: `Σ_{k,l<M} ẑ(k,l)·Cls1 P k l (1) = −conj(Hs2 z)` (the classes `(k, l) mod M`
    partition `ℤ²`, the phase depends only on the class; the result is `conj(Hs2(−z))`, `Cx.Hs2_neg`);
  * **`Cx.LgC_Hs`** (L1): for `(r, s) ≢ (0, 0)` and `z` off the lattice,
    `LgC P r s = (1/M)·conj(Hs k z)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLgHs
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Finite sums of lattice sums -/

theorem lpd_of_eqv {t t' : Int → Int → Cx} {KA KB : Nat} (h : LPD t KA KB) (e : ∀ a b, Eqv (t' a b) (t a b)) :
    LPD t' KA KB := fun a b => R.le_of_eqv_of_le (norm_respects (e a b)) (h a b)

theorem lpd_esum {t : Nat → Int → Int → Cx} {KA KB : Nat} (h : ∀ c, LPD (t c) KA KB) :
    ∀ n, LPD (fun a b => esum (fun c => t c a b) n) (n * KA) KB
  | 0 => fun a b => R.le_of_eqv_of_le (norm_zero_eqv (eqv_refl _))
      (R.mul_nonneg (sh_nn (0 * KA) (zi a)) (sh_nn KB (zi b)))
  | n + 1 => fun a b => by
      refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (lpd_esum h n a b) (h n a b)) (R.le_of_eqv ?_))
      exact RE.eqv [bRp 0 (zi a), bRp 0 (zi b)]
        (e1 := .add (.mul (.mul (.const (mq (n * KA))) (.var 0)) (.mul (.const (mq KB)) (.var 1)))
          (.mul (.mul (.const (mq KA)) (.var 0)) (.mul (.const (mq KB)) (.var 1))))
        (e2 := .mul (.mul (.const (mq ((n + 1) * KA))) (.var 0)) (.mul (.const (mq KB)) (.var 1))) fun v => by qrell

/-- **`Σ_{c<n} Σ_a Σ_b t_c(a,b) = Σ_a Σ_b Σ_{c<n} t_c(a,b)`** under a uniform product domination. -/
theorem LS2_esum {t : Nat → Int → Int → Cx} {KA KB K1 K2 : Nat} (h : ∀ c, LPD (t c) KA KB) (n : Nat)
    (hS : LPD (fun a b => esum (fun c => t c a b) n) K1 K2) :
    Eqv (esum (fun c => LS2 (t c) (h c)) n) (LS2 _ hS) := by
  unfold LS2
  have inner : ∀ a, Eqv (esum (fun c => bzs (t c a) (pd_row (h c) a)) n) (bzs _ (pd_row hS a)) := fun a =>
    bzs_esum (g := fun c b => t c a b) (fun c => pd_row (h c) a) n (pd_row hS a)
  have hX : BZD (fun a => esum (fun c => bzs (t c a) (pd_row (h c) a)) n) _ _ := zd_of_eqv (pd_R hS) inner
  exact eqv_trans (bzs_esum (g := fun c a => bzs (t c a) (pd_row (h c) a)) (fun c => pd_R (h c)) n hX)
    (bzs_congr hX (pd_R hS) inner)

/-! ## Characters of residues -/

theorem imod_lt (P : Nat) : ∀ a : Int, imod P a < P + 1
  | Int.ofNat m => Nat.mod_lt _ (Nat.succ_pos P)
  | Int.negSucc m => cng_lt P _

theorem icl_self (P : Nat) (a : Int) : Eqv (icl P (imod P a) a) (ofR (R.ofQ 1)) := by
  unfold icl; rw [if_pos rfl]; exact eqv_refl _

theorem icl_ne (P k : Nat) (a : Int) (h : k ≠ imod P a) (X : Cx) : Eqv (icl P k a * X) (ofR (R.ofQ 0)) := by
  unfold icl; rw [if_neg (fun h' => h h'.symm)]; exact zero_mul_eqv X

/-- `Σ_{k<M} [a ≡ k]·f(k) = f(a mod M)`. -/
theorem esum_icl (P : Nat) (a : Int) (f : Nat → Cx) :
    Eqv (esum (fun k => icl P k a * f k) (P + 1)) (f (imod P a)) :=
  eqv_trans (esum_single (f := fun k => icl P k a * f k) (P + 1) (imod_lt P a) fun i _ hne => icl_ne P i a hne _)
    (eqv_trans (mul_respects (icl_self P a) (eqv_refl _)) (one_mul_eqv' _))

theorem lgh2_q (P r i : Nat) (a q : Int) (hi : (i : Int) = a - ((P : Int) + 1) * q) :
    Q.Eqv (mq (i * r) * invSucc P) (ofInt a * (mq r * invSucc P) + ofInt (-(q * r))) := by
  unfold Q.Eqv mq ofInt invSucc
  simp only [add_num, add_den, mul_num, mul_den, Nat.cast_mul, hi]
  push_cast
  iring

theorem lgh2_add (x y : Q) : R.Eqv (R.ofQ (x + y)) (R.ofQ x + R.ofQ y) :=
  RE.eqv [] (e1 := .const (x + y)) (e2 := .add (.const x) (.const y)) fun _ => Q.eqv_refl _

theorem ee_addint (x : R) (n : Int) : Eqv (ee (x + R.ofQ (ofInt n))) (ee x) :=
  eqv_trans (eqv_symm (ee_add _ _)) (eqv_trans (mul_respects (eqv_refl _) (ee_int n)) (mul_one_eqv' _))

/-- **`e((a mod M)·r/M) = e(a·r/M)`**. -/
theorem eQ_imod (P r : Nat) (a : Int) : Eqv (eQ P (imod P a * r)) (ee (R.ofQ (ofInt a * (mq r * invSucc P)))) := by
  have hd := Int.emod_add_ediv a ((P : Int) + 1)
  have hi : ((imod P a : Nat) : Int) = a - ((P : Int) + 1) * (a / ((P : Int) + 1)) := by rw [imod_cast]; omega
  unfold eQ
  refine eqv_trans (ee_respects (R.eqv_trans (R.ofQ_eqv (lgh2_q P r _ a _ hi)) (lgh2_add _ _))) ?_
  exact ee_addint _ _

/-! ## The dual term -/

abbrev dCk (P r s k l : Nat) : Cx := eQ P (k * r) * eQ P (l * s)

theorem dCk_le (P r s k l : Nat) : R.Le (norm (dCk P r s k l)) (R.ofQ (mq 4)) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (cl_mul_le (norm_ee_le _) (norm_ee_le _) (norm_nonneg _) (norm_nonneg _))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq 2))) (e2 := .const (mq 4)) fun v => by qrell)))

/-- The summand `ẑ(k,l)·[a ≡ k][b ≡ l]·e^{−π|α|²}/ᾱ`. -/
abbrev dT (P r s k l : Nat) (a b : Int) : Cx := dCk P r s k l * cgS P k l (R.ofQ 1) a b

theorem dT_dom (P r s k l : Nat) : LPD (dT P r s k l) (4 * (2 * (latKP 0 + 1))) (latKP 0 + 1) :=
  lpd_cmul (cgS_dom sh_hy1 P k l) _ (dCk_le P r s k l)

theorem dT_l (P r s k : Nat) (a b : Int) :
    Eqv (esum (fun l => dT P r s k l a b) (P + 1))
      (eQ P (imod P b * s) * (icl P k a * eQ P (k * r) * cgT (R.ofQ 1) a b)) := by
  refine eqv_trans (esum_respects' (g := fun l => (icl P l b * eQ P (l * s)) * (icl P k a * eQ P (k * r) * cgT (R.ofQ 1) a b))
    fun l _ => ?_) (eqv_trans (esum_mulc _ _ _) (mul_respects (esum_icl P b (fun l => eQ P (l * s))) (eqv_refl _)))
  exact CE.eqv [eQ P (k * r), eQ P (l * s), icl P k a, icl P l b, cgT (R.ofQ 1) a b]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 3) (.var 4))))
    (e2 := .mul (.mul (.var 3) (.var 1)) (.mul (.mul (.var 2) (.var 0)) (.var 4))) (fun v => by cering) (fun v => by cering)

theorem dT_kl (P r s : Nat) (a b : Int) :
    Eqv (esum (fun k => esum (fun l => dT P r s k l a b) (P + 1)) (P + 1))
      (eQ P (imod P a * r) * (eQ P (imod P b * s) * cgT (R.ofQ 1) a b)) := by
  refine eqv_trans (esum_respects' (g := fun k => (icl P k a * eQ P (k * r)) * (eQ P (imod P b * s) * cgT (R.ofQ 1) a b))
    fun k _ => eqv_trans (dT_l P r s k a b) ?_)
    (eqv_trans (esum_mulc _ _ _) (mul_respects (esum_icl P a (fun k => eQ P (k * r))) (eqv_refl _)))
  exact CE.eqv [eQ P (imod P b * s), icl P k a * eQ P (k * r), cgT (R.ofQ 1) a b]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)

/-- The dual summand is `conj` of the dual term of `Hs2` at `−z`. -/
theorem dual_termH (P r s : Nat) (z : Cx) (hzE : Eqv z (ofR (R.ofQ (invSucc P)) * lgm r s)) (a b : Int) :
    Eqv (eQ P (imod P a * r) * (eQ P (imod P b * s) * cgT (R.ofQ 1) a b)) (conj (duT (-z) a b)) := by
  have hx : R.Eqv (-(R.ofQ (ofInt a) * (-z).re + R.ofQ (ofInt b) * (-z).im))
      (R.ofQ (ofInt a * (mq r * invSucc P)) + R.ofQ (ofInt b * (mq s * invSucc P))) := by
    refine R.eqv_trans (RE.eqv [z.re, z.im]
      (e1 := .neg (.add (.mul (.const (ofInt a)) (.neg (.var 0))) (.mul (.const (ofInt b)) (.neg (.var 1)))))
      (e2 := .add (.mul (.const (ofInt a)) (.var 0)) (.mul (.const (ofInt b)) (.var 1))) fun v => by qrell)
      (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) hzE.1) (R.mul_respects (R.eqv_refl _) hzE.2)) ?_)
    exact RE.eqv []
      (e1 := .add (.mul (.const (ofInt a)) (.add (.mul (.const (invSucc P)) (.const (ofInt r)))
          (.neg (.mul (.const 0) (.const (ofInt s))))))
        (.mul (.const (ofInt b)) (.add (.mul (.const (invSucc P)) (.const (ofInt s))) (.mul (.const 0) (.const (ofInt r))))))
      (e2 := .add (.const (ofInt a * (mq r * invSucc P))) (.const (ofInt b * (mq s * invSucc P)))) fun v => by qrell
  have hD : Eqv (conj (duT (-z) a b)) (wA a b * (gq (R.ofQ 1) (a * a) * gq (R.ofQ 1) (b * b)) *
      ee (R.ofQ (ofInt a * (mq r * invSucc P)) + R.ofQ (ofInt b * (mq s * invSucc P)))) := by
    refine eqv_trans (hc_conj_mul _ _) (mul_respects (eqv_trans (hc_conj_mul _ _) (mul_respects (Cx.conj_conj _)
      (eqv_trans (hc_conj_mul _ _) (mul_respects (hc_conj_ofR _) (hc_conj_ofR _))))) (eqv_trans (ee_conj _) (ee_respects hx)))
  refine eqv_trans ?_ (eqv_symm hD)
  refine eqv_trans (mul_respects (eQ_imod P r a) (mul_respects (eQ_imod P s b) (eqv_refl _))) ?_
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (ee_add _ _))
  unfold cgT
  exact CE.eqv [ee (R.ofQ (ofInt a * (mq r * invSucc P))), ee (R.ofQ (ofInt b * (mq s * invSucc P))), wA a b,
      gq (R.ofQ 1) (a * a) * gq (R.ofQ 1) (b * b)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.mul (.var 2) (.var 3)) (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)

/-- **The dual sums**: `Σ_{k,l<M} ẑ(k,l)·Cls1 P k l (1) = −conj(Hs2 z)` for `z ≈ (r + si)/M`. -/
theorem dual_Hs2 (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) (z : Cx)
    (hzE : Eqv z (ofR (R.ofQ (invSucc P)) * lgm r s)) :
    Eqv (DualS P r s hy0) (-conj (Hs2 z)) := by
  have hL : ∀ k l, Eqv (cgFt P (cgPt r s) k l * Cls1 P k l hy0) (LS2 (dT P r s k l) (dT_dom P r s k l)) := fun k l =>
    eqv_trans (mul_respects (cgFt_pt hr hs k l) (Cls1_resp P k l R.exp_zero hy0 sh_hy1))
      (eqv_symm (LS2_cmul _ (cgS_dom sh_hy1 P k l) (dT_dom P r s k l)))
  have h1 := fun k => lpd_esum (fun l => dT_dom P r s k l) (P + 1)
  have h2 := lpd_esum h1 (P + 1)
  have hDz := lpd_conj (duT_dom (-z))
  unfold DualS
  refine eqv_trans (esum_respects' fun k _ => esum_respects' fun l _ => hL k l) ?_
  refine eqv_trans (esum_respects' fun k _ => LS2_esum (fun l => dT_dom P r s k l) (P + 1) (h1 k)) ?_
  refine eqv_trans (LS2_esum h1 (P + 1) h2) ?_
  refine eqv_trans (LS2_congr h2 hDz fun a b => eqv_trans (dT_kl P r s a b) (dual_termH P r s z hzE a b)) ?_
  have e1 : Eqv (LS2 _ hDz) (conj (Hs2 (-z))) := LS2_conj (t := duT (-z)) (duT_dom (-z)) hDz
  have e2 : Eqv (conj (Hs2 (-z))) (-conj (Hs2 z)) := eqv_trans (sh_conj_resp (Hs2_neg z)) (shs_conj_neg _)
  exact eqv_trans e1 e2

/-! ## The closed form -/

/-- **L1: `LgC P r s = (1/M)·conj(Hs(z))`** for `z ≈ (r + si)/M` off the lattice, `(r, s) ≢ (0, 0)`. -/
theorem LgC_Hs (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) (hrs : r ≠ 0 ∨ s ≠ 0) (k : Nat) (z : Cx)
    (hz : LA k z) (hzE : Eqv z (ofR (R.ofQ (invSucc P)) * lgm r s)) :
    Eqv (LgC P r s) (ofR (R.ofQ (invSucc P)) * conj (Hs k z hz)) := by
  refine eqv_trans (LgC_sym P r s hr hs) (eqv_trans (add_respects (Cls1_Hs1 P r s hr hs hrs k z hz hzE)
    (mul_respects (eqv_refl _) (dual_Hs2 P r s hr hs z hzE))) ?_)
  unfold Hs
  exact CE.eqv [Hs1 k z hz, Hs2 z]
    (e1 := .add (.mul (.const (invSucc P)) (.conj (.var 0))) (.mul (.mul (.const (invSucc P)) (.neg .ci)) (.neg (.conj (.var 1)))))
    (e2 := .mul (.const (invSucc P)) (.conj (.add (.var 0) (.neg (.mul .ci (.var 1))))))
    (fun v => by cering) (fun v => by cering)

end Cx

end TDLean.Constructive

/-! ## Axiom audit -/

/-- info: 'TDLean.Constructive.Cx.LS2_esum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LS2_esum

/-- info: 'TDLean.Constructive.Cx.eQ_imod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eQ_imod

/-- info: 'TDLean.Constructive.Cx.dual_Hs2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dual_Hs2

/-- info: 'TDLean.Constructive.Cx.LgC_Hs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LgC_Hs
