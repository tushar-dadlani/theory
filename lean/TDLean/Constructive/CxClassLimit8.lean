/-
  TDLean.Constructive.CxClassLimit8 -- **C2, part 8: the tail bound and the class limit `Cls → LgC` as
  `y → 0`; the class modulo `g`; the self-dual split point**, choice-free.

  UNCONDITIONAL, for every class `(k, l) mod M` (`M = P + 1`, `ℓ = log M`) and `Y ≥ 1/(L+1)`:
  * **`Cx.cls_tail`**: `‖Cls1 P k l (Y)‖ ≤ 32 KEt(L)² · e^{−πY/2}`, `KEt L = latKP(2L+1) + 1`
    (the `α = 0` term vanishes; for `α ≠ 0`, `e^{−π|α|²Y} ≤ e^{−πY/2} e^{−π|α|²Y/2}`, `Cx.tail_exp`, then the
    Jacobi domination at `Y/2`, `Cx.cgS_tail`);
  * **`Cx.dual_tail`**: `‖(−i/M) DualS P r s (Y)‖ ≤ BB · e^{−πY/2}` with the explicit natural `Cx.BB`
    (`|ẑ| ≤ 4`, `Cx.zhat_le`);
  * **`Cx.cls_split`**: for `t ≤ 0` (`y = eᵗ`),
    `‖Cls1 P r s (eᵗ) − LgC P r s‖ ≤ BB · e^{−(π/2) e^{−t−2ℓ}}`  (`e^{−t−2ℓ} = 1/(M² y)`);
  * **`Cx.cls_lim`** (the class limit, in the style of `cuspP`): for every `e`, with `m = BB·(e+1)` and
    `T = 2m M²`, `‖Cls1 P r s (y) − LgC P r s‖ ≤ 1/(e+1)` for all `y` with `1/(k+1) ≤ y ≤ 1/(T+1)` (any `k`);
  * **`Cx.ClsG`, `Cx.LgG`, `Cx.clsG_lim`**: the same for the class `β = b₁ + b₂ i mod g` (`M = 4n`, `d = 2n`,
    `g = (2+2i)n`), the sum of the two classes mod `M` of `Cx.cgW`;
  * **`Cx.LgC_sym`**: at the self-dual split point `y = 1/M²`,
    `LgC P r s = Cls1 P r s (1/M²) + (−i/M) Σ_{k,l<M} ẑ(k,l) Cls1 P k l (1)`.
    Relation to the split series `Hs(z) = Σ_γ e^{−π|z+γ|²}/(z+γ) − i Σ_{λ≠0} e^{−π|λ|²} e(Re(λ̄z))/λ`: at
    `z = β/M`, `α = M(z+γ)` gives `Cls1 P r s (1/M²) = (1/M)·conj(Σ_γ e^{−π|z+γ|²}/(z+γ))`, and the dual sum is
    the class-grouped (`λ mod M`) form of the second series with its `M`-scaling (paper; not formalised: `Hs`
    as a function of a continuous `z` is not defined here).

  WHAT REMAINS for C2 / (Dist) / (Kg) (docs/c13_scoping.md §3.2–3.3):
  * `Hs` as a total function of a continuous `z` and the reindexing `LgC = (1/M) conj(Hs(β/M))`-type identity
    (C3 interface request, docs/c3_scoping.md §2) — needs shifted-lattice (non-integral) Gaussian sums;
  * (Dist-t): the lattice bijection `α ↦ π̄α` at fixed `y` (a rearrangement lemma for product-dominated
    `ℤ²` `bzs` sums under an explicit `ℤ`-linear bijection, templates `bzs_shift`, `bzs_fubini`), and then
    (Dist) from `Cx.clsG_lim` at `y` and `y/p`;
  * (Kg) from C1, `Cx.clsG_lim` and `cuspP` by uniqueness of limits, and C1 itself.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxClassLimit7
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The termwise tail bound -/

/-- The domination constant at `Y/2`. -/
abbrev KEt (L : Nat) : Nat := latKP (2 * L + 1) + 1

theorem hY2 {L : Nat} {Y : R} (hY : R.Le (R.ofQ (invSucc L)) Y) :
    R.Le (R.ofQ (invSucc (2 * L + 1))) (R.ofQ (invSucc 1) * Y) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * L + 1)))
    (e2 := .mul (.const (invSucc 1)) (.const (invSucc L))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring))
    (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hY)

theorem sq_pos_q (a b : Int) (h : a * a + b * b ≠ 0) :
    Q.Le 0 (invSucc 1 * (ofInt (a * a) + ofInt (b * b) + -1)) := by
  have h3 := bsq_nn a
  have h4 := bsq_nn b
  unfold Q.Le invSucc ofInt
  simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast
  generalize a * a = X at *
  generalize b * b = Z at *
  have : 1 ≤ X + Z := by omega
  have e2 : 1 * ((X * 1 + Z * 1) * 1 + -1) * 1 = X + Z - 1 := by iring
  rw [e2]; omega

/-- `e^{−πa²Y} e^{−πb²Y} ≤ e^{−πY/2} · e^{−πa²Y/2} e^{−πb²Y/2}` for `a² + b² ≥ 1`. -/
theorem tail_exp (a b : Int) (h : a * a + b * b ≠ 0) {Y : R} (hY : R.Le (R.ofQ 0) Y) :
    R.Le (R.exp (-(R.pi * R.ofQ (ofInt (a * a)) * Y)) * R.exp (-(R.pi * R.ofQ (ofInt (b * b)) * Y)))
      (R.exp (-(R.pi * (R.ofQ (invSucc 1) * Y))) *
        (R.exp (-(R.pi * R.ofQ (ofInt (a * a)) * (R.ofQ (invSucc 1) * Y))) *
          R.exp (-(R.pi * R.ofQ (ofInt (b * b)) * (R.ofQ (invSucc 1) * Y))))) := by
  have hD : R.Le (R.ofQ 0) ((R.pi * Y) * R.ofQ (invSucc 1 * (ofInt (a * a) + ofInt (b * b) + -1))) :=
    R.mul_nonneg (R.mul_nonneg bpi_nn hY) (R.ofQ_le (sq_pos_q a b h))
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.le_trans (R.exp_mono ?_)
    (R.le_of_eqv (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _)))))
  generalize hX : -(R.pi * R.ofQ (ofInt (a * a)) * Y) + -(R.pi * R.ofQ (ofInt (b * b)) * Y) = X
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
    (R.le_trans (R.add_le_add (R.le_refl X) hD) (R.le_of_eqv ?_))
  rw [← hX]
  exact RE.eqv [R.pi, Y]
    (e1 := .add (.add (.neg (.mul (.mul (.var 0) (.const (ofInt (a * a)))) (.var 1)))
      (.neg (.mul (.mul (.var 0) (.const (ofInt (b * b)))) (.var 1))))
      (.mul (.mul (.var 0) (.var 1)) (.const (invSucc 1 * (ofInt (a * a) + ofInt (b * b) + -1)))))
    (e2 := .add (.neg (.mul (.var 0) (.mul (.const (invSucc 1)) (.var 1))))
      (.add (.neg (.mul (.mul (.var 0) (.const (ofInt (a * a)))) (.mul (.const (invSucc 1)) (.var 1))))
        (.neg (.mul (.mul (.var 0) (.const (ofInt (b * b)))) (.mul (.const (invSucc 1)) (.var 1)))))) fun v => by
      simp only [RE.ev]; generalize ofInt (a * a) = A; generalize ofInt (b * b) = B
      generalize v 0 = x0; generalize v 1 = x1; unfold Q.Eqv invSucc
      simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem tail_alg8 (E x z : R) (K : Nat) :
    R.Eqv (R.ofQ (mq 2) * (E * ((R.ofQ (mq K) * x) * (R.ofQ (mq K) * z))))
      ((E * (R.ofQ (mq (2 * K)) * x)) * (R.ofQ (mq K) * z)) :=
  RE.eqv [E, x, z]
    (e1 := .mul (.const (mq 2)) (.mul (.var 0) (.mul (.mul (.const (mq K)) (.var 1)) (.mul (.const (mq K)) (.var 2)))))
    (e2 := .mul (.mul (.var 0) (.mul (.const (mq (2 * K))) (.var 1))) (.mul (.const (mq K)) (.var 2))) fun v => by
      simp only [RE.ev]; generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- `e^{−πY/2}`. -/
abbrev Eh (Y : R) : R := R.exp (-(R.pi * (R.ofQ (invSucc 1) * Y)))

/-- **The termwise tail bound**: `‖[a≡k][b≡l] e^{−π|α|²Y}/ᾱ‖ ≤ e^{−πY/2} (2KE (|a|′+1)^{−2}) (KEt (|b|′+1)^{−2})`. -/
theorem cgS_tail (P k l : Nat) {L : Nat} {Y : R} (hY : R.Le (R.ofQ (invSucc L)) Y) (a b : Int) :
    R.Le (norm (cgS P k l Y a b))
      ((Eh Y * (R.ofQ (mq (2 * KEt L)) * bRp 0 (zi a))) * (R.ofQ (mq (KEt L)) * bRp 0 (zi b))) := by
  have hY0 : R.Le (R.ofQ 0) Y := lat_y0 hY
  have hB0 : R.Le (R.ofQ 0) ((Eh Y * (R.ofQ (mq (2 * KEt L)) * bRp 0 (zi a))) * (R.ofQ (mq (KEt L)) * bRp 0 (zi b))) :=
    R.mul_nonneg (R.mul_nonneg (R.exp_nonneg _) (nn_bA _ _)) (nn_bA _ _)
  by_cases h : a * a + b * b = 0
  · have h1 := nat_le_sq a
    have h2 := nat_le_sq b
    have h3 := bsq_nn a
    have h4 := bsq_nn b
    have hab : a.natAbs = 0 ∧ b.natAbs = 0 := by
      generalize a * a = X at *
      generalize b * b = Z at *
      exact ⟨by omega, by omega⟩
    have ha : a = 0 := Int.natAbs_eq_zero.1 hab.1
    have hb : b = 0 := Int.natAbs_eq_zero.1 hab.2
    subst ha; subst hb
    have z : Eqv (cgS P k l Y 0 0) (ofR (R.ofQ 0)) := by
      unfold cgS cgT wA
      exact eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (mul_respects
        (eqv_trans (mul_respects (eqv_refl _) alpha_zero) (mul_zero_eqv _)) (eqv_refl _)) (zero_mul_eqv _))))
        (eqv_trans (mul_respects (eqv_refl _) (mul_zero_eqv _)) (mul_zero_eqv _))
    exact R.le_trans (R.le_of_eqv (norm_zero_eqv z)) hB0
  · have hg : BZD (fun n => gq (R.ofQ (invSucc 1) * Y) (n * n)) (latKP (2 * L + 1) + 1) 0 := zd_gE (hY2 hY)
    have hA : R.Le (R.exp (-(R.pi * R.ofQ (ofInt (a * a)) * (R.ofQ (invSucc 1) * Y))))
        (R.ofQ (mq (KEt L)) * bRp 0 (zi a)) :=
      R.le_of_eqv_of_le (R.eqv_symm (gq_norm (R.ofQ (invSucc 1) * Y) (a * a))) (hg a)
    have hB : R.Le (R.exp (-(R.pi * R.ofQ (ofInt (b * b)) * (R.ofQ (invSucc 1) * Y))))
        (R.ofQ (mq (KEt L)) * bRp 0 (zi b)) :=
      R.le_of_eqv_of_le (R.eqv_symm (gq_norm (R.ofQ (invSucc 1) * Y) (b * b))) (hg b)
    have H : R.Le (norm (gq Y (a * a) * gq Y (b * b)))
        (Eh Y * ((R.ofQ (mq (KEt L)) * bRp 0 (zi a)) * (R.ofQ (mq (KEt L)) * bRp 0 (zi b)))) :=
      R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_respects (gq_norm _ _) (gq_norm _ _)))
        (R.le_trans (tail_exp a b h hY0) (R.mul_le_mul_left' (R.exp_nonneg _)
          (cl_mul_le hA hB (R.exp_nonneg _) (R.exp_nonneg _)))))
    exact R.le_trans (icl_mul_le P k a _) (R.le_trans (icl_mul_le P l b _) (R.le_trans
      (norm_mul_le_of (wA_le a b)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) H)
        (R.le_of_eqv (tail_alg8 _ _ _ _)))))

/-- The tail constant `CT(L) = 32 KEt(L)²`. -/
abbrev CT (L : Nat) : Nat := 32 * KEt L * KEt L

theorem ctail_in_alg (E x : R) (A B : Nat) (z : R) :
    R.Eqv ((E * (R.ofQ (mq A) * x)) * (R.ofQ (mq B) * z)) (((E * (R.ofQ (mq A) * x)) * R.ofQ (mq B)) * z) :=
  RE.eqv [E, x, z] (e1 := .mul (.mul (.var 0) (.mul (.const (mq A)) (.var 1))) (.mul (.const (mq B)) (.var 2)))
    (e2 := .mul (.mul (.mul (.var 0) (.mul (.const (mq A)) (.var 1))) (.const (mq B))) (.var 2)) fun v => by qring

theorem ctail_mid_alg (E x : R) (A B : Nat) :
    R.Eqv (((E * (R.ofQ (mq A) * x)) * R.ofQ (mq B) + (E * (R.ofQ (mq A) * x)) * R.ofQ (mq B)) * R.ofQ (mq (0 + 2)))
      ((E * R.ofQ (mq (4 * A * B))) * x) :=
  RE.eqv [E, x]
    (e1 := .mul (.add (.mul (.mul (.var 0) (.mul (.const (mq A)) (.var 1))) (.const (mq B)))
      (.mul (.mul (.var 0) (.mul (.const (mq A)) (.var 1))) (.const (mq B)))) (.const (mq (0 + 2))))
    (e2 := .mul (.mul (.var 0) (.const (mq (4 * A * B)))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = x0; generalize v 1 = x1; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem ctail_out_alg (E : R) (A B : Nat) :
    R.Eqv (((E * R.ofQ (mq (4 * A * B))) + (E * R.ofQ (mq (4 * A * B)))) * R.ofQ (mq (0 + 2)))
      (R.ofQ (mq (16 * A * B)) * E) :=
  RE.eqv [E]
    (e1 := .mul (.add (.mul (.var 0) (.const (mq (4 * A * B)))) (.mul (.var 0) (.const (mq (4 * A * B)))))
      (.const (mq (0 + 2))))
    (e2 := .mul (.const (mq (16 * A * B))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x0; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **The tail bound of a class sum**: `‖Cls1 P k l (Y)‖ ≤ 16 · 2KE · KEt · e^{−πY/2}`. -/
theorem cls_tail (P k l : Nat) {L : Nat} {Y : R} (hY : R.Le (R.ofQ (invSucc L)) Y) :
    R.Le (norm (Cls1 P k l hY)) (R.ofQ (mq (16 * (2 * KEt L) * KEt L)) * Eh Y) := by
  have hE := R.exp_nonneg (-(R.pi * (R.ofQ (invSucc 1) * Y)))
  have inner : ∀ a, R.Le (norm (bzs (fun b => cgS P k l Y a b) (pd_row (cgS_dom hY P k l) a)))
      ((Eh Y * R.ofQ (mq (4 * (2 * KEt L) * KEt L))) * bRp 0 (zi a)) := fun a =>
    R.le_trans (bzs_norm_le (pd_row (cgS_dom hY P k l) a)
      (R.mul_nonneg (R.mul_nonneg hE (nn_bA _ _)) (R.ofQ_le (ofInt_nonneg _)))
      fun b => R.le_trans (cgS_tail P k l hY a b) (R.le_of_eqv (ctail_in_alg _ _ _ _ _)))
      (R.le_of_eqv (ctail_mid_alg _ _ _ _))
  unfold Cls1
  exact R.le_trans (bzs_norm_le (pd_R (cgS_dom hY P k l)) (R.mul_nonneg hE (R.ofQ_le (ofInt_nonneg _))) inner)
    (R.le_of_eqv (ctail_out_alg _ _ _))

/-! ## The dual tail and the split bound -/

/-- `‖ẑ(k,l)‖ ≤ 4`. -/
theorem zhat_le (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) (k l : Nat) :
    R.Le (norm (cgFt P (cgPt r s) k l)) (R.ofQ (mq 4)) := by
  refine R.le_of_eqv_of_le (norm_respects (cgFt_pt hr hs k l)) ?_
  have h1 : R.Le (norm (eQ P (k * r))) (R.ofQ (mq 2)) := by unfold eQ; exact norm_ee_le _
  have h2 : R.Le (norm (eQ P (l * s))) (R.ofQ (mq 2)) := by unfold eQ; exact norm_ee_le _
  refine R.le_trans (norm_mul_le_of h1) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h2)
    (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq 2))) (e2 := .const (mq 4)) fun v => by qr2

/-- The constant of the split bound. -/
abbrev BB (P L : Nat) : Nat := cxM (cDM P) * ((P + 1) * ((P + 1) * (4 * (16 * (2 * KEt L) * KEt L))))

theorem dual_alg (A B C D : Nat) (E : R) :
    R.Eqv (R.ofQ (mq A) * (R.ofQ (mq B) * (R.ofQ (mq C) * (R.ofQ (mq 4) * (R.ofQ (mq D) * E)))))
      (R.ofQ (mq (A * (B * (C * (4 * D))))) * E) :=
  RE.eqv [E] (e1 := .mul (.const (mq A)) (.mul (.const (mq B)) (.mul (.const (mq C))
      (.mul (.const (mq 4)) (.mul (.const (mq D)) (.var 0))))))
    (e2 := .mul (.const (mq (A * (B * (C * (4 * D)))))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x0; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **The dual tail**: `‖(−i/M) DualS P r s (Y)‖ ≤ BB · e^{−πY/2}`. -/
theorem dual_tail (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) {L : Nat} {Y : R}
    (hY : R.Le (R.ofQ (invSucc L)) Y) :
    R.Le (norm (cDM P * DualS P r s hY)) (R.ofQ (mq (BB P L)) * Eh Y) := by
  have hE := R.exp_nonneg (-(R.pi * (R.ofQ (invSucc 1) * Y)))
  have hT : ∀ k l, R.Le (norm (cgFt P (cgPt r s) k l * Cls1 P k l hY))
      (R.ofQ (mq 4) * (R.ofQ (mq (16 * (2 * KEt L) * KEt L)) * Eh Y)) := fun k l =>
    R.le_trans (norm_mul_le_of (zhat_le P r s hr hs k l))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (cls_tail P k l hY))
  have hD := bth_esum_le (P + 1) fun k _ => bth_esum_le (P + 1) fun l _ => hT k l
  unfold DualS
  exact R.le_trans (norm_mul_le_of (norm_le_cxM _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hD)
    (R.le_of_eqv (dual_alg _ _ _ _ _)))

theorem split_alg8 (C D G : Cx) (h : Eqv (C + D) G) : Eqv (C + -G) (-D) := by
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm h))) ?_
  exact CE.eqv [C, D] (e1 := .add (.var 0) (.neg (.add (.var 0) (.var 1)))) (e2 := .neg (.var 1))
    (fun v => by cering) (fun v => by cering)

/-- **The split bound** (`cls_split`): for `t ≤ 0`,
`‖Cls1 P r s (eᵗ) − Lg‖ ≤ BB · e^{−(π/2) e^{−t−2ℓ}}` (`e^{−t−2ℓ} = 1/(M² y)`). -/
theorem cls_split (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) {t : R} (ht : R.Le t (R.ofQ 0)) {L : Nat}
    (hy : R.Le (R.ofQ (invSucc L)) (R.exp t)) :
    R.Le (norm (Cls1 P r s hy + -LgC P r s))
      (R.ofQ (mq (BB P (P * P + 2 * P))) * Eh (R.exp (-t + -(R.lnat P + R.lnat P)))) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_respects (split_alg8 _ _ _ (cls_exact P r s hr hs ht hy))) (norm_neg _))
    (dual_tail P r s hr hs (hYt P ht))

/-! ## The limit -/

/-- `log(m+1) ≤ m`. -/
theorem lnat_le (m : Nat) : R.Le (R.lnat m) (R.ofQ (mq m)) := by
  refine R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.exp_lnat m)) (R.le_trans (R.le_of_eqv ?_)
    (R.one_add_le_exp (R.ofQ_le (ofInt_nonneg m)))))
  exact RE.eqv [] (e1 := .const (mq (m + 1))) (e2 := .add (.const 1) (.const (mq m))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt
    simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem q_lim1 (m P : Nat) :
    Q.Le (mq m) (invSucc 1 * (mq (2 * m * (P * P + 2 * P + 1) + 1) * (invSucc P * invSucc P))) := by
  unfold Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den]
  push_cast
  have e : (m : Int) * (2 * (1 * ((P + 1) * (P + 1)))) = 2 * m * (P * P + 2 * P + 1) := by iring
  have e2 : 1 * ((2 * (m : Int) * (P * P + 2 * P + 1) + 1) * 1) * 1 = 2 * m * (P * P + 2 * P + 1) + 1 := by iring
  rw [e, e2]
  omega

theorem q_lim2 (B e : Nat) : Q.Le (mq B * invSucc (B * (e + 1))) (invSucc e) := by
  unfold Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den]
  push_cast
  have e1 : ((B : Int) * 1) * ((e : Int) + 1) = B * (e + 1) := by iring
  have e2 : (1 : Int) * (1 * ((B * (e + 1) + 1 : Nat) : Int)) = B * (e + 1) + 1 := by push_cast; iring
  rw [e1]
  generalize (B : Int) * (e + 1) = X at *
  omega

/-- **The class limit** `Cls1 P r s (y) → LgC P r s` as `y → 0`, with explicit moduli: for every `e`, with
`m = BB·(e+1)` and `T = 2m M²`, `‖Cls1 P r s (y) − LgC P r s‖ ≤ 1/(e+1)` for `1/(k+1) ≤ y ≤ 1/(T+1)`. -/
theorem cls_lim (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) (e : Nat) :
    ∃ T : Nat, ∀ (y : R) (k : Nat) (hy : R.Le (R.ofQ (invSucc k)) y), R.Le y (R.ofQ (invSucc T)) →
      R.Le (norm (Cls1 P r s hy + -LgC P r s)) (R.ofQ (invSucc e)) := by
  refine ⟨2 * (BB P (P * P + 2 * P) * (e + 1)) * (P * P + 2 * P + 1), fun y k hy hT => ?_⟩
  generalize hm : BB P (P * P + 2 * P) * (e + 1) = m at hT
  have het := R.exp_log y (R.posBound_of_ge k hy)
  generalize R.log y (R.posBound_of_ge k hy) = t at het
  have hyt : R.Le (R.ofQ (invSucc k)) (R.exp t) := R.le_trans hy (R.le_of_eqv (R.eqv_symm het))
  have hyT : R.Le (R.exp t) (R.ofQ (invSucc (2 * m * (P * P + 2 * P + 1)))) := R.le_trans (R.le_of_eqv het) hT
  have ht : R.Le t (R.ofQ 0) := R.le_of_exp_le (R.le_trans hyT (R.le_trans (R.ofQ_le (invSucc_anti (Nat.zero_le _)))
    (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (by unfold Q.Eqv invSucc; decide : Q.Eqv (invSucc 0) 1))
      (R.eqv_symm R.exp_zero)))))
  -- `−t ≥ log(T+1)`
  have htT : R.Le (R.lnat (2 * m * (P * P + 2 * P + 1))) (-t) := by
    have h1 : R.Le t (-R.lnat (2 * m * (P * P + 2 * P + 1))) :=
      R.le_of_exp_le (R.le_trans hyT (R.le_of_eqv (R.eqv_symm (R.exp_neg_lnat _))))
    exact R.le_trans (R.le_of_eqv (RE.eqv [R.lnat (2 * m * (P * P + 2 * P + 1))] (e1 := .var 0)
      (e2 := .neg (.neg (.var 0))) fun v => by qring)) (R.neg_le_neg h1)
  -- `Y = e^{−t−2ℓ} ≥ (T+1)/M²`
  have hYq : R.Le (R.ofQ (mq (2 * m * (P * P + 2 * P + 1) + 1) * (invSucc P * invSucc P)))
      (R.exp (-t + -(R.lnat P + R.lnat P))) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.exp_mono (R.add_le_add htT (R.le_refl _)))
    refine R.eqv_symm (R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat _)
      (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat P] (e1 := .neg (.add (.var 0) (.var 0)))
        (e2 := .add (.neg (.var 0)) (.neg (.var 0))) fun v => by qring)) (R.eqv_trans (R.exp_add _ _)
          (R.mul_respects (R.exp_neg_lnat P) (R.exp_neg_lnat P))))) ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq (2 * m * (P * P + 2 * P + 1) + 1))) (.mul (.const (invSucc P))
      (.const (invSucc P)))) (e2 := .const (mq (2 * m * (P * P + 2 * P + 1) + 1) * (invSucc P * invSucc P)))
      fun _ => Q.eqv_refl _
  refine R.le_trans (R.le_of_eqv_of_le (norm_respects (add_respects (Cls1_resp P r s (R.eqv_symm het) hy hyt)
    (eqv_refl _))) (cls_split P r s hr hs ht hyt)) ?_
  generalize R.exp (-t + -(R.lnat P + R.lnat P)) = Y at hYq ⊢
  -- `πY/2 ≥ log(m+1)`
  have hpY : R.Le (R.lnat m) (R.pi * (R.ofQ (invSucc 1) * Y)) := by
    have hq : R.Le (R.ofQ (mq m)) (R.ofQ (invSucc 1) * Y) :=
      R.le_trans (R.ofQ_le (q_lim1 m P)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 *
        (mq (2 * m * (P * P + 2 * P + 1) + 1) * (invSucc P * invSucc P))))
        (e2 := .mul (.const (invSucc 1)) (.const (mq (2 * m * (P * P + 2 * P + 1) + 1) * (invSucc P * invSucc P))))
        fun _ => Q.eqv_refl _)) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hYq))
    have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * Y) := R.le_trans (R.ofQ_le (ofInt_nonneg m)) hq
    refine R.le_trans (lnat_le m) (R.le_trans hq (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc 1) * Y]
      (e1 := .var 0) (e2 := .mul (.const (invSucc 0)) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x0; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring))
      (R.mul_le_mul_nonneg R.one_le_pi h0)))
  have hEm : R.Le (Eh Y) (R.ofQ (invSucc m)) :=
    R.le_trans (R.exp_mono (R.neg_le_neg hpY)) (R.le_of_eqv (R.exp_neg_lnat m))
  rw [← hm] at hEm
  exact R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hEm)
    (R.le_trans (R.le_of_eqv (rq_mul _ _)) (R.ofQ_le (q_lim2 _ _)))

/-! ## The Gaussian class `β mod g` -/

/-- **The class sum modulo `g`** (`M = 4n`, `d = 2n`, `g = (2+2i)n`, `β = b₁ + b₂ i`): the two classes mod `M`
of `Cx.cgW`, `(b₁, b₂)` and `(b₁ + d, b₂ + d)`. -/
def ClsG (P d b1 b2 : Nat) {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) : Cx :=
  Cls1 P (b1 % (P + 1)) (b2 % (P + 1)) hy + Cls1 P ((b1 + d) % (P + 1)) ((b2 + d) % (P + 1)) hy

/-- **The class limit modulo `g`**, in closed form (sum of the two `Cx.LgC`). -/
def LgG (P d b1 b2 : Nat) : Cx :=
  LgC P (b1 % (P + 1)) (b2 % (P + 1)) + LgC P ((b1 + d) % (P + 1)) ((b2 + d) % (P + 1))

theorem addsub_alg8 (A B C D : Cx) : Eqv ((A + B) + -(C + D)) ((A + -C) + (B + -D)) :=
  CE.eqv [A, B, C, D] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) (fun v => by cering)
    (fun v => by cering)

theorem half_q8 (e : Nat) : R.Le (R.ofQ (invSucc (2 * e + 1)) + R.ofQ (invSucc (2 * e + 1))) (R.ofQ (invSucc e)) :=
  R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (2 * e + 1))) (.const (invSucc (2 * e + 1))))
    (e2 := .const (invSucc e)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring)

/-- **The class limit modulo `g`**: `ClsG P d b₁ b₂ (y) → LgG P d b₁ b₂` as `y → 0`, explicit moduli. -/
theorem clsG_lim (P d b1 b2 e : Nat) :
    ∃ T : Nat, ∀ (y : R) (k : Nat) (hy : R.Le (R.ofQ (invSucc k)) y), R.Le y (R.ofQ (invSucc T)) →
      R.Le (norm (ClsG P d b1 b2 hy + -LgG P d b1 b2)) (R.ofQ (invSucc e)) := by
  obtain ⟨T1, h1⟩ := cls_lim P (b1 % (P + 1)) (b2 % (P + 1)) (Nat.mod_lt _ (Nat.succ_pos P)) (Nat.mod_lt _ (Nat.succ_pos P)) (2 * e + 1)
  obtain ⟨T2, h2⟩ := cls_lim P ((b1 + d) % (P + 1)) ((b2 + d) % (P + 1)) (Nat.mod_lt _ (Nat.succ_pos P))
    (Nat.mod_lt _ (Nat.succ_pos P)) (2 * e + 1)
  refine ⟨T1 + T2, fun y k hy hT => ?_⟩
  have a1 := h1 y k hy (R.le_trans hT (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
  have a2 := h2 y k hy (R.le_trans hT (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  unfold ClsG LgG
  exact R.le_of_eqv_of_le (norm_respects (addsub_alg8 _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add a1 a2) (half_q8 e)))

/-! ## The self-dual split point -/

theorem DualS_resp (P r s : Nat) {L L' : Nat} {Y Y' : R} (e : R.Eqv Y Y') (hY : R.Le (R.ofQ (invSucc L)) Y)
    (hY' : R.Le (R.ofQ (invSucc L')) Y') : Eqv (DualS P r s hY) (DualS P r s hY') :=
  esum_respects' fun k _ => esum_respects' fun l _ => mul_respects (eqv_refl _) (Cls1_resp P k l e hY hY')

/-- `e^{−2ℓ} = 1/M² ≥ 1/(P² + 2P + 1)`. -/
theorem hyS (P : Nat) : R.Le (R.ofQ (invSucc (P * P + 2 * P))) (R.exp (-(R.lnat P + R.lnat P))) :=
  R.le_trans (hYt P zero_le_zero) (R.le_of_eqv (R.exp_respects (RE.eqv [R.lnat P]
    (e1 := .add (.neg (.const 0)) (.neg (.add (.var 0) (.var 0)))) (e2 := .neg (.add (.var 0) (.var 0)))
    fun v => by qringc)))

theorem ltwo_nonpos (P : Nat) : R.Le (-(R.lnat P + R.lnat P)) (R.ofQ 0) :=
  R.le_trans (R.neg_le_neg (R.add_le_add (R.lnat_nonneg P) (R.lnat_nonneg P)))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.add (.const 0) (.const 0))) (e2 := .const 0) fun v => by qr2))

/-- **The class limit at the self-dual split point** `y = 1/M²` (`Y = 1`):
`LgC P r s = Cls1 P r s (1/M²) + (−i/M) Σ_{k,l<M} ẑ(k,l) Cls1 P k l (1)`.
With `z = β/M` (`β = r + si`) and `α = M(z + γ)`: `Cls1 P r s (1/M²) = (1/M) conj(Σ_γ e^{−π|z+γ|²}/(z+γ))`, the
first series of the scoping doc's `H(z)`; the second is its dual series (`λ` running over the classes `(k,l)`). -/
theorem LgC_sym (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) :
    Eqv (LgC P r s) (Cls1 P r s (hyS P) + cDM P * DualS P r s hy0) := by
  refine eqv_trans (eqv_symm (cls_exact P r s hr hs (ltwo_nonpos P) (hyS P)))
    (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (DualS_resp P r s ?_ _ _)))
  exact R.exp_respects (RE.eqv [R.lnat P] (e1 := .add (.neg (.neg (.add (.var 0) (.var 0))))
    (.neg (.add (.var 0) (.var 0)))) (e2 := .const 0) fun v => by qringc)

end Cx

end TDLean.Constructive

/-! ## Axiom audit -/

/-- info: 'TDLean.Constructive.Cx.tail_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_exp

/-- info: 'TDLean.Constructive.Cx.cgS_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cgS_tail

/-- info: 'TDLean.Constructive.Cx.cls_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cls_tail

/-- info: 'TDLean.Constructive.Cx.dual_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dual_tail

/-- info: 'TDLean.Constructive.Cx.cls_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cls_split

/-- info: 'TDLean.Constructive.Cx.cls_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cls_lim

/-- info: 'TDLean.Constructive.Cx.clsG_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clsG_lim

/-- info: 'TDLean.Constructive.Cx.LgC_sym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LgC_sym
