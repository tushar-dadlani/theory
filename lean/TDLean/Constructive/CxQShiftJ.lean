/-
  TDLean.Constructive.CxQShiftJ -- **W1118: `Φ(s) = ∫ G(t)K_s(z_t) dt` is holomorphic on the strip `0 ≤ Re s ≤ 3/4`**
  (move 16, option B, step 2, T7 of route T, part 1).

  `Φ = ∫₀^∞ G K_s + ∫₀^∞ G(−·) K_s(−·)` is a sum of two series of unit pieces (`Cx.HInt`). The pieces are
  differentiated under the integral sign by `Cx.series_hasDeriv`:
  * global continuity data of the integrands for every `s` (`Cx.qΦloc`, `Cx.qΦlocD`, bounds through `‖s‖ ≤ cxM s`, so the
    pieces do not depend on a proof);
  * `K'_s = −½(I^{−2} + J^{−2})` (`Cx.qvKd`) and the second-order remainder **`Cx.qΦ_krem`**:
    `‖K_{s+h} − K_s − K'_s h‖ ≤ 512‖h‖²` on the strip (`1/(I+h) − 1/I + h/I² = h²/(I²(I+h))`);
  * the piece remainder from a pointwise one (`Cx.qΦ_prem`);
  * **`Cx.qΦ_holo`**: `HoloOn (qΦD) Φ` with `qΦD s := 0 ≤ Re s ≤ 3/4` (`Φ` stated with `‖s‖ ≤ cxM s`), and
    **`Cx.qΦ_resp`** (`Φ` respects equality of `s`, any data).

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftI
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Global continuity data -/

theorem qΦ_c00 (u : Cx) : Eqv (u + -ctr 0 0) u :=
  ⟨RE.eqv [u.re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc,
   RE.eqv [u.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc⟩

/-- `‖kern₁₆ u‖ ≤ 256‖u‖`. -/
theorem qΦ_kbd {u : Cx} {B : Nat} (h : R.Le (norm u) (R.ofQ (mq B))) :
    R.Le (norm (kern 0 0 (15 + 1) u)) (R.ofQ (mq (256 * B))) :=
  R.le_trans (kern_norm_le 0 0 _ u) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv_of_le (norm_respects (qΦ_c00 u)) h)
    (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq B)) (.const (mq ((15 + 1) * (15 + 1)))))
      (e2 := .const (mq (256 * B))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring)))

/-- The global bound of the kernels on `[−A, A]`. -/
abbrev qΦB (s : Cx) (A : Nat) : Nat := 256 * qvB (cxM s) A

theorem qΦ_kIb (s : Cx) (A : Nat) (t : R) (ht : R.Le (R.abs t) (R.ofQ (mq A))) :
    R.Le (norm (kern 0 0 (15 + 1) (qvI s t))) (R.ofQ (mq (qΦB s A))) := qΦ_kbd (qv_Ibd (norm_le_cxM s) A t ht)

theorem qΦ_kJb (s : Cx) (A : Nat) (t : R) (ht : R.Le (R.abs t) (R.ofQ (mq A))) :
    R.Le (norm (kern 0 0 (15 + 1) (qvJ s t))) (R.ofQ (mq (qΦB s A))) := qΦ_kbd (qv_Jbd (norm_le_cxM s) A t ht)

/-- **`K'_s(z_t) = −½(1/I² + 1/J²)`.** -/
abbrev qvKd (s : Cx) (t : R) : Cx :=
  ofR (R.ofQ (-invSucc 1)) * (kern 0 0 (15 + 1) (qvI s t) * kern 0 0 (15 + 1) (qvI s t) +
    kern 0 0 (15 + 1) (qvJ s t) * kern 0 0 (15 + 1) (qvJ s t))

def qΦ_kIloc (s : Cx) : (ω : Nat → Nat → Nat) ×' LocUC (fun t => kern 0 0 (15 + 1) (qvI s t)) ω :=
  ⟨_, qv_kern_loc (qv_Idiff s) (qv_Ibd (norm_le_cxM s)) (15 + 1)⟩

def qΦ_kJloc (s : Cx) : (ω : Nat → Nat → Nat) ×' LocUC (fun t => kern 0 0 (15 + 1) (qvJ s t)) ω :=
  ⟨_, qv_kern_loc (qv_Jdiff s) (qv_Jbd (norm_le_cxM s)) (15 + 1)⟩

theorem qΦ_Kgb (s : Cx) (A : Nat) (t : R) (ht : R.Le (R.abs t) (R.ofQ (mq A))) :
    R.Le (norm (qvK s t)) (R.ofQ (mq (qΦB s A))) :=
  qz_half_bd (qΦ_kIb s A t ht) (qΦ_kJb s A t ht)

/-- Global continuity data of `G·K_s`. -/
def qΦloc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (s : Cx) :
    (ω : Nat → Nat → Nat) ×' LocUC (fun t => gedgeF S0.adm t * qvK s t) ω :=
  ⟨_, li_locuc_mul (B1 := fun _ => K) (B2 := fun A => qΦB s A) (gedgeF_loc S0.adm).2
    (locuc_cmul _ (locuc_add (qΦ_kIloc s).2 (qΦ_kJloc s).2)) (fun _ u _ => qv_G0 hG u) (fun A u hu => qΦ_Kgb s A u hu)⟩

/-- Global continuity data of `G·K'_s`. -/
def qΦlocD {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (s : Cx) :
    (ω : Nat → Nat → Nat) ×' LocUC (fun t => gedgeF S0.adm t * qvKd s t) ω :=
  ⟨_, li_locuc_mul (B1 := fun _ => K) (B2 := fun A => (-invSucc 1).num.natAbs * (qΦB s A * qΦB s A + qΦB s A * qΦB s A))
    (gedgeF_loc S0.adm).2
    (locuc_cmul _ (locuc_add (li_locuc_mul (qΦ_kIloc s).2 (qΦ_kIloc s).2 (qΦ_kIb s) (qΦ_kIb s))
      (li_locuc_mul (qΦ_kJloc s).2 (qΦ_kJloc s).2 (qΦ_kJb s) (qΦ_kJb s))))
    (fun _ u _ => qv_G0 hG u)
    (fun A u hu => bd_mul (qy_nq _) (bd_add (bd_mul (qΦ_kIb s A u hu) (qΦ_kIb s A u hu))
      (bd_mul (qΦ_kJb s A u hu) (qΦ_kJb s A u hu))))⟩

/-! ## Bounds on the strip -/

/-- The strip `0 ≤ Re s ≤ 3/4`. -/
abbrev qΦD (s : Cx) : Prop := R.Le (R.ofQ 0) s.re ∧ R.Le s.re (R.ofQ (mq 3 * invSucc 3))

theorem qΦ_Kdbd {s : Cx} (hs : qΦD s) (t : R) : R.Le (norm (qvKd s t)) (R.ofQ (mq 64)) := by
  have kI := qy_kbd (c := 3) (E' := 15) (by decide) (qv_lowI hs.2 t)
  have kJ := qy_kbd (c := 3) (E' := 15) (by decide) (qv_lowJ hs.1 t)
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 qv_half_neg (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_trans (norm_mul_le _ _) (rmul_le2 kI kI (R.ofQ_le (by decide)) (norm_nonneg _)))
      (R.le_trans (norm_mul_le _ _) (rmul_le2 kJ kJ (R.ofQ_le (by decide)) (norm_nonneg _)))))
    (R.ofQ_le (invSucc_nonneg 1)) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.add (.mul (.const (mq (2 * (3 + 1)))) (.const (mq (2 * (3 + 1)))))
      (.mul (.const (mq (2 * (3 + 1)))) (.const (mq (2 * (3 + 1)))))))
    (e2 := .const (mq 64)) fun v => by simp only [RE.ev]; decide

theorem qΦ_decD {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {s : Cx} (hs : qΦD s) :
    TDecay (fun t => gedgeF S0.adm t * qvKd s t) (K * 64) := fun n u hu =>
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (hG n u hu) (qΦ_Kdbd hs u)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (r2_nonneg n)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv [r2 n]
      (e1 := .mul (.mul (.const (mq K)) (.var 0)) (.const (mq 64))) (e2 := .mul (.const (mq (K * 64))) (.var 0))
      fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]
        push_cast; iring)))

/-! ## The second-order remainder of the kernel -/

theorem qΦ_inv_rem {I h a a' : Cx} (ha : Eqv (I * a) (ofR (R.ofQ 1))) (ha' : Eqv ((I + h) * a') (ofR (R.ofQ 1))) :
    Eqv (a' + -a + a * a * h) (h * h * (a * a * a')) := by
  have e1 : Eqv a' ((I * a) * a') := eqv_symm (eqv_trans (mul_respects ha (eqv_refl _)) (one_mul_eqv _))
  have e2 : Eqv a (a * ((I + h) * a')) := eqv_symm (eqv_trans (mul_respects (eqv_refl _) ha') (mul_one_eqv _))
  have p1 : Eqv (a' + -a + a * h * a') (ofR (R.ofQ 0)) := by
    refine eqv_trans (add_respects (add_respects e1 (neg_respects e2)) (eqv_refl _)) ?_
    exact CE.eqv [I, h, a, a'] (e1 := .add (.add (.mul (.mul (.var 0) (.var 2)) (.var 3))
        (.neg (.mul (.var 2) (.mul (.add (.var 0) (.var 1)) (.var 3))))) (.mul (.mul (.var 2) (.var 1)) (.var 3)))
      (e2 := .const 0) (fun v => by cering) (fun v => by cering)
  have p2 : Eqv (-(a' + -a)) (a * h * a') :=
    eqv_trans (CE.eqv [a, a', h] (e1 := .neg (.add (.var 1) (.neg (.var 0))))
      (e2 := .add (.mul (.mul (.var 0) (.var 2)) (.var 1)) (.neg (.add (.add (.var 1) (.neg (.var 0))) (.mul (.mul (.var 0) (.var 2)) (.var 1)))))
      (fun v => by cering) (fun v => by cering))
      (eqv_trans (add_respects (eqv_refl _) (neg_respects p1)) (CE.eqv [a * h * a'] (e1 := .add (.var 0) (.neg (.const 0)))
        (e2 := .var 0) (fun v => by cering) (fun v => by cering)))
  refine eqv_trans (CE.eqv [a, a', h] (e1 := .add (.add (.var 1) (.neg (.var 0))) (.mul (.mul (.var 0) (.var 0)) (.var 2)))
    (e2 := .add (.mul (.mul (.var 0) (.var 2)) (.neg (.add (.var 1) (.neg (.var 0)))))
      (.add (.add (.var 1) (.neg (.var 0))) (.mul (.mul (.var 0) (.var 2)) (.var 1))))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (add_respects (mul_respects (eqv_refl _) p2) p1) ?_
  exact CE.eqv [a, a', h] (e1 := .add (.mul (.mul (.var 0) (.var 2)) (.mul (.mul (.var 0) (.var 2)) (.var 1))) (.const 0))
    (e2 := .mul (.mul (.var 2) (.var 2)) (.mul (.mul (.var 0) (.var 0)) (.var 1))) (fun v => by cering) (fun v => by cering)

theorem qΦ_Ish (s h : Cx) (t : R) : Eqv (qvI (s + h) t) (qvI s t + h) :=
  CE.eqv [qmA (qsZ t), s, h, ofR (R.ofQ 3)] (e1 := .add (.var 0) (.neg (.add (.var 3) (.neg (.add (.var 1) (.var 2))))))
    (e2 := .add (.add (.var 0) (.neg (.add (.var 3) (.neg (.var 1))))) (.var 2)) (fun v => by cering) (fun v => by cering)

theorem qΦ_Jsh (s h : Cx) (t : R) : Eqv (qvJ (s + h) t) (qvJ s t + h) :=
  CE.eqv [qmB (qsZ t), s, h, ofR (R.ofQ 3)] (e1 := .add (.var 0) (.neg (.add (.var 3) (.neg (.add (.var 1) (.var 2))))))
    (e2 := .add (.add (.var 0) (.neg (.add (.var 3) (.neg (.var 1))))) (.var 2)) (fun v => by cering) (fun v => by cering)

theorem qΦ_kalg (a a' b b' h : Cx) (hA : Eqv (a' + -a + a * a * h) (h * h * (a * a * a')))
    (hB : Eqv (b' + -b + b * b * h) (h * h * (b * b * b'))) :
    Eqv (ofR (R.ofQ (invSucc 1)) * (a' + b') + -(ofR (R.ofQ (invSucc 1)) * (a + b)) +
        -(ofR (R.ofQ (-invSucc 1)) * (a * a + b * b) * h))
      (ofR (R.ofQ (invSucc 1)) * (h * h * (a * a * a') + h * h * (b * b * b'))) := by
  refine eqv_trans (CE.eqv [a, a', b, b', h]
    (e1 := .add (.add (.mul (.const (invSucc 1)) (.add (.var 1) (.var 3))) (.neg (.mul (.const (invSucc 1)) (.add (.var 0) (.var 2)))))
      (.neg (.mul (.mul (.const (-invSucc 1)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 2)))) (.var 4))))
    (e2 := .mul (.const (invSucc 1)) (.add (.add (.add (.var 1) (.neg (.var 0))) (.mul (.mul (.var 0) (.var 0)) (.var 4)))
      (.add (.add (.var 3) (.neg (.var 2))) (.mul (.mul (.var 2) (.var 2)) (.var 4)))))
    (fun v => by cering) (fun v => by cering)) ?_
  exact mul_respects (eqv_refl _) (add_respects hA hB)

/-- **`‖K_{s+h} − K_s − K'_s h‖ ≤ 512‖h‖²`** on the strip. -/
theorem qΦ_krem {s h : Cx} (hs : qΦD s) (hsh : qΦD (s + h)) (t : R) :
    R.Le (norm (qvK (s + h) t + -qvK s t + -(qvKd s t * h))) (R.ofQ (mq 512) * (norm h * norm h)) := by
  have aI := qv_kI hs.2 t
  have aJ := qv_kJ hs.1 t
  have aI' : Eqv ((qvI s t + h) * kern 0 0 (15 + 1) (qvI (s + h) t)) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_symm (qΦ_Ish s h t)) (eqv_refl _)) (qv_kI hsh.2 t)
  have aJ' : Eqv ((qvJ s t + h) * kern 0 0 (15 + 1) (qvJ (s + h) t)) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_symm (qΦ_Jsh s h t)) (eqv_refl _)) (qv_kJ hsh.1 t)
  have e := qΦ_kalg _ _ _ _ h (qΦ_inv_rem aI aI') (qΦ_inv_rem aJ aJ')
  have kI := qy_kbd (c := 3) (E' := 15) (by decide) (qv_lowI hs.2 t)
  have kJ := qy_kbd (c := 3) (E' := 15) (by decide) (qv_lowJ hs.1 t)
  have kI' := qy_kbd (c := 3) (E' := 15) (by decide) (qv_lowI hsh.2 t)
  have kJ' := qy_kbd (c := 3) (E' := 15) (by decide) (qv_lowJ hsh.1 t)
  have hh := R.mul_self_nonneg (norm h)
  have b3 : ∀ {x y z : Cx}, R.Le (norm x) (R.ofQ (mq 8)) → R.Le (norm y) (R.ofQ (mq 8)) → R.Le (norm z) (R.ofQ (mq 8)) →
      R.Le (norm (h * h * (x * y * z))) ((norm h * norm h) * R.ofQ (mq 512)) := fun hx hy hz =>
    R.le_trans (norm_mul_le _ _) (rmul_le2 (norm_mul_le _ _) (R.le_trans (bd_mul (bd_mul hx hy) hz) (R.ofQ_le (by decide)))
      hh (norm_nonneg _))
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 qm_half_norm
    (R.le_trans (norm_add_le _ _) (R.add_le_add (b3 kI kI kI') (b3 kJ kJ kJ'))) (R.ofQ_le (invSucc_nonneg 1))
      (norm_nonneg _)) (R.le_of_eqv ?_)))
  generalize norm h * norm h = x
  exact RE.eqv [x] (e1 := .mul (.const (invSucc 1)) (.add (.mul (.var 0) (.const (mq 512))) (.mul (.var 0) (.const (mq 512)))))
    (e2 := .mul (.const (mq 512)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den]
      push_cast; iring

/-! ## Pieces -/

/-- **The remainder of a unit piece** from a pointwise remainder on `[n, n+1]`. -/
theorem qΦ_prem {f1 f0 f' : R → Cx} {ω1 ω0 ω' : Nat → Nat → Nat} (h1 : LocUC f1 ω1) (h0 : LocUC f0 ω0)
    (h' : LocUC f' ω') (h : Cx) (n : Nat) {c : R} (hc : R.Le (R.ofQ 0) c)
    (hb : ∀ u, R.Le (R.ofQ (mq n)) u → R.Le (norm (f1 u + -f0 u + -(f' u * h))) c) :
    R.Le (norm (hpiece f1 h1 n + -hpiece f0 h0 n + -(hpiece f' h' n * h))) (R.ofQ (mq 2) * c) := by
  have u1 := pc_uc h1 (argR_abs n)
  have u2 := pc_uc h0 (argR_abs n)
  have u3 := pc_uc h' (argR_abs n)
  have n2 := uci_neg u2
  have c3 := uci_cmul h u3
  have n3 := uci_neg c3
  have A12 := uci_add u1 n2
  have T := uci_add A12 n3
  have e1 := intI_add A12 n3 T q_abs0 q_abs1
  have e2 := intI_add u1 n2 A12 q_abs0 q_abs1
  have e3 := intI_neg u2 n2 q_abs0 q_abs1
  have e4 := intI_neg c3 n3 q_abs0 q_abs1
  have e5 := intI_cmul h u3 c3 q_abs0 q_abs1
  have hB := intI_bound_R T q_abs0 q_abs1 hc fun τ _ =>
    R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (mul_comm' _ _)))) (hb _ (argR_ge n τ))
  unfold hpiece
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_trans e2
    (add_respects (eqv_refl _) e3)) (eqv_trans e4 (neg_respects (eqv_trans e5 (mul_comm' _ _)))))))) ?_
  exact R.le_trans hB (R.le_of_eqv (q10_eqv _))

/-- The pointwise remainder of `G·K_s`. -/
theorem qΦ_prem_pt {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {s h : Cx} (hs : qΦD s) (hsh : qΦD (s + h)) (n : Nat)
    (t : R) (ht : R.Le (R.ofQ (mq n)) (R.abs t)) :
    R.Le (norm (gedgeF S0.adm t * qvK (s + h) t + -(gedgeF S0.adm t * qvK s t) + -(gedgeF S0.adm t * qvKd s t * h)))
      ((R.ofQ (mq K) * r2 n) * (R.ofQ (mq 512) * (norm h * norm h))) := by
  have e : Eqv (gedgeF S0.adm t * qvK (s + h) t + -(gedgeF S0.adm t * qvK s t) + -(gedgeF S0.adm t * qvKd s t * h))
      (gedgeF S0.adm t * (qvK (s + h) t + -qvK s t + -(qvKd s t * h))) :=
    CE.eqv [gedgeF S0.adm t, qvK (s + h) t, qvK s t, qvKd s t, h]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (.neg (.mul (.mul (.var 0) (.var 3)) (.var 4))))
      (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.mul (.var 3) (.var 4)))))
      (fun v => by cering) (fun v => by cering)
  exact R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_mul_le _ _) (rmul_le2 (hG n t ht) (qΦ_krem hs hsh t)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (r2_nonneg n)) (norm_nonneg _)))

theorem qΦ_c2 (K : Nat) (x y : R) :
    R.Eqv (R.ofQ (mq 2) * ((R.ofQ (mq K) * y) * (R.ofQ (mq 512) * x))) ((x * R.ofQ (mq (1024 * K))) * y) :=
  RE.eqv [x, y] (e1 := .mul (.const (mq 2)) (.mul (.mul (.const (mq K)) (.var 1)) (.mul (.const (mq 512)) (.var 0))))
    (e2 := .mul (.mul (.var 0) (.const (mq (1024 * K)))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem qΦ_c0 {K n : Nat} (h : Cx) : R.Le (R.ofQ 0) ((R.ofQ (mq K) * r2 n) * (R.ofQ (mq 512) * (norm h * norm h))) :=
  R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (r2_nonneg n))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_self_nonneg _))

/-! ## The two half-line series -/

/-- Value pieces, right half. -/
abbrev qΦp {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (n : Nat) (s : Cx) : Cx :=
  hpiece (fun t => gedgeF S0.adm t * qvK s t) (qΦloc hG s).2 n

abbrev qΦpD {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (n : Nat) (s : Cx) : Cx :=
  hpiece (fun t => gedgeF S0.adm t * qvKd s t) (qΦlocD hG s).2 n

/-- Value pieces, left half. -/
abbrev qΦm {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (n : Nat) (s : Cx) : Cx :=
  hpiece _ (locuc_neg (qΦloc hG s).2) n

abbrev qΦmD {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (n : Nat) (s : Cx) : Cx :=
  hpiece _ (locuc_neg (qΦlocD hG s).2) n

theorem qΦ_bp {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (s : Cx) (hs : qΦD s) :
    DBound (fun n => qΦp hG n s) (2 * (K * 8)) 0 := hpiece_bound _ (rdecay_of (qv_GKdec hG hs.1 hs.2))

theorem qΦ_bpD {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (s : Cx) (hs : qΦD s) :
    DBound (fun n => qΦpD hG n s) (2 * (K * 64)) 0 := hpiece_bound _ (rdecay_of (qΦ_decD hG hs))

theorem qΦ_bm {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (s : Cx) (hs : qΦD s) :
    DBound (fun n => qΦm hG n s) (2 * (K * 8)) 0 :=
  hpiece_bound (locuc_neg (qΦloc hG s).2) (rdecay_neg (f := fun t => gedgeF S0.adm t * qvK s t) (qv_GKdec hG hs.1 hs.2))

theorem qΦ_bmD {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (s : Cx) (hs : qΦD s) :
    DBound (fun n => qΦmD hG n s) (2 * (K * 64)) 0 :=
  hpiece_bound (locuc_neg (qΦlocD hG s).2) (rdecay_neg (f := fun t => gedgeF S0.adm t * qvKd s t) (qΦ_decD hG hs))

theorem qΦ_remp {K : Nat} (hG : TDecay (gedgeF S0.adm) K) : ∀ n s h, qΦD s → qΦD (s + h) →
    R.Le (norm h) (R.ofQ (invSucc 0)) →
    R.Le (norm (qΦp hG n (s + h) + -qΦp hG n s + -(qΦpD hG n s * h)))
      ((norm h * norm h * R.ofQ (mq (1024 * K))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := fun n s h hs hsh _ =>
  R.le_trans (qΦ_prem _ _ _ h n (qΦ_c0 h) fun u hu =>
    R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) (eqv_refl _)))))
      (qΦ_prem_pt hG hs hsh n u (R.le_trans hu (R.le_abs_self' u)))) (R.le_of_eqv (qΦ_c2 K _ _))

theorem qΦ_remm {K : Nat} (hG : TDecay (gedgeF S0.adm) K) : ∀ n s h, qΦD s → qΦD (s + h) →
    R.Le (norm h) (R.ofQ (invSucc 0)) →
    R.Le (norm (qΦm hG n (s + h) + -qΦm hG n s + -(qΦmD hG n s * h)))
      ((norm h * norm h * R.ofQ (mq (1024 * K))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := fun n s h hs hsh _ =>
  R.le_trans (qΦ_prem _ _ _ h n (qΦ_c0 h) fun u hu =>
    qΦ_prem_pt hG hs hsh n (-u) (R.le_trans hu (R.le_trans (R.le_abs_self' u) (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv u))))))
    (R.le_of_eqv (qΦ_c2 K _ _))

theorem qΦp_holo {K : Nat} (hG : TDecay (gedgeF S0.adm) K) :
    HoloOn qΦD (fun s hs => dLim (fun n => qΦp hG n s) (qΦ_bp hG s hs)) :=
  ⟨_, _, _, _, series_hasDeriv (D := qΦD) (fun n s => qΦp hG n s) (fun n s => qΦpD hG n s)
    (fun s hs => qΦ_bp hG s hs) (fun s hs => qΦ_bpD hG s hs) (qΦ_remp hG), fun _ _ => dLim_bd _, fun _ _ => dLim_bd _⟩

theorem qΦm_holo {K : Nat} (hG : TDecay (gedgeF S0.adm) K) :
    HoloOn qΦD (fun s hs => dLim (fun n => qΦm hG n s) (qΦ_bm hG s hs)) :=
  ⟨_, _, _, _, series_hasDeriv (D := qΦD) (fun n s => qΦm hG n s) (fun n s => qΦmD hG n s)
    (fun s hs => qΦ_bm hG s hs) (fun s hs => qΦ_bmD hG s hs) (qΦ_remm hG), fun _ _ => dLim_bd _, fun _ _ => dLim_bd _⟩

/-- **`Φ` with its natural data** (`‖s‖ ≤ cxM s`). -/
abbrev qΦ {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (s : Cx) (hs : qΦD s) : Cx :=
  qvPhi hG hs.1 hs.2 (norm_le_cxM s)

theorem qΦ_split {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (s : Cx) (hs : qΦD s) :
    Eqv (dLim (fun n => qΦp hG n s) (qΦ_bp hG s hs) + dLim (fun n => qΦm hG n s) (qΦ_bm hG s hs)) (qΦ hG s hs) :=
  add_respects (HInt_congr (qΦloc hG s).2 (rdecay_of (qv_GKdec hG hs.1 hs.2)) (qv_GKloc hG hs.1 hs.2 (norm_le_cxM s)).2
    (rdecay_of (qv_GKdec hG hs.1 hs.2)) fun _ => eqv_refl _)
    (HInt_congr (locuc_neg (qΦloc hG s).2) (rdecay_neg (f := fun t => gedgeF S0.adm t * qvK s t) (qv_GKdec hG hs.1 hs.2))
      (locuc_neg (qv_GKloc hG hs.1 hs.2 (norm_le_cxM s)).2)
      (rdecay_neg (f := fun t => gedgeF S0.adm t * qvK s t) (qv_GKdec hG hs.1 hs.2)) fun _ => eqv_refl _)

/-- **`Φ` is holomorphic on the strip `0 ≤ Re s ≤ 3/4`.** -/
theorem qΦ_holo {K : Nat} (hG : TDecay (gedgeF S0.adm) K) : HoloOn qΦD (fun s hs => qΦ hG s hs) :=
  holo_congr (holo_add (qΦp_holo hG) (qΦm_holo hG)) (qΦ_split hG)

theorem qvK_resp {s s' : Cx} (e : Eqv s s') (t : R) : Eqv (qvK s t) (qvK s' t) :=
  mul_respects (eqv_refl _) (add_respects
    (kern_respects 0 0 _ (add_respects (eqv_refl _) (neg_respects (add_respects (eqv_refl _) (neg_respects e)))))
    (kern_respects 0 0 _ (add_respects (eqv_refl _) (neg_respects (add_respects (eqv_refl _) (neg_respects e))))))

/-- **`Φ` respects equality of `s`**, whatever the data. -/
theorem qΦ_resp {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {s s' : Cx} (e : Eqv s s') (hs0 : R.Le (R.ofQ 0) s.re)
    (hs1 : R.Le s.re (R.ofQ (mq 3 * invSucc 3))) {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hs0' : R.Le (R.ofQ 0) s'.re) (hs1' : R.Le s'.re (R.ofQ (mq 3 * invSucc 3))) {S' : Nat}
    (hS' : R.Le (norm s') (R.ofQ (mq S'))) : Eqv (qvPhi hG hs0 hs1 hS) (qvPhi hG hs0' hs1' hS') :=
  LInt_congr _ _ _ _ fun t => mul_respects (eqv_refl _) (qvK_resp e t)

end Cx

end TDLean.Constructive
