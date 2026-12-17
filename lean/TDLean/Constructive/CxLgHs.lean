/-
  TDLean.Constructive.CxLgHs -- **heH′ step S1, part 1: the first term of C2's closed form is
  `(1/M)·conj(Hs1)`** (docs/heH_scoping.md §2 L1, §5 S1), choice-free.

  For `M = P + 1`, a class `(r, s)`, `r, s < M`, `(r, s) ≠ (0, 0)`, and `z ≈ (r + si)/M` off the lattice
  (rate `k`, `Cx.LA`):
  * **`Cx.icl_dvI`**: the class indicator `[a ≡ r (M)]` is the divisibility indicator `[M ∣ a − r]`;
  * **`Cx.cls_term`**: termwise, with `α = a + bi = M·w`, `e^{−π|α|²/M²}/ᾱ = (1/M)·conj(e^{−π|w|²}/w)`
    (the rational inverse `wA` against the constructive inverse with rate `k`);
  * **`Cx.Cls1_Hs1`**: `Cls1 P r s (1/M²) = (1/M)·conj(Hs1 k z)` (the sparse reindexing `a = Mm + r`,
    `b = Mn + s`, twice, `Cx.bzs_sparse`), at the split point `y = e^{−2 log M}` of `Cx.LgC_sym`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHsConj
import TDLean.Constructive.CxDist4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Class indicators as divisibility indicators -/

theorem lgh_emod_r (P r : Nat) (hr : r < P + 1) (m : Int) :
    ((r : Int) + ((P : Int) + 1) * m) % ((P : Int) + 1) = (r : Int) := by
  rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)

theorem lgh_icl_fwd (P r : Nat) (a : Int) (h : imod P a = r) : (a - r) % ((P : Int) + 1) = 0 := by
  have hc : a % ((P : Int) + 1) = (r : Int) := by rw [← imod_cast, h]
  have hd := Int.emod_add_ediv a ((P : Int) + 1)
  have e : a - r = ((P : Int) + 1) * (a / ((P : Int) + 1)) := by omega
  rw [e]; exact Int.mul_emod_right _ _

theorem lgh_icl_bwd (P r : Nat) (hr : r < P + 1) (a : Int) (h : (a - r) % ((P : Int) + 1) = 0) : imod P a = r := by
  have hd := Int.emod_add_ediv (a - r) ((P : Int) + 1)
  have e : a = (r : Int) + ((P : Int) + 1) * ((a - r) / ((P : Int) + 1)) := by omega
  have hc : ((imod P a : Nat) : Int) = (r : Int) := by rw [imod_cast, e]; exact lgh_emod_r P r hr _
  exact Int.ofNat_inj.mp hc

/-- **`[a ≡ r (M)] = [M ∣ a − r]`** for `r < M`. -/
theorem icl_dvI (P r : Nat) (hr : r < P + 1) (a : Int) : Eqv (icl P r a) (dvI ((P : Int) + 1) (a - r)) := by
  unfold icl dvI
  by_cases h : imod P a = r
  · rw [if_pos h, if_pos (lgh_icl_fwd P r a h)]; exact eqv_refl _
  · rw [if_neg h, if_neg (fun h' => h (lgh_icl_bwd P r hr a h'))]; exact eqv_refl _

/-! ## The termwise identity -/

theorem lgh_clnq (a b : Int) (hN : 1 ≤ a * a + b * b) : Q.Eqv (clnq a b * ofInt (a * a + b * b)) 1 := by
  unfold Q.Eqv clnq invSucc ofInt
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  have e2 : (((a * a + b * b).toNat - 1 + 1 : Nat) : Int) = a * a + b * b := by omega
  simp only [Nat.cast_mul, Nat.cast_one, e2]
  iring

/-- `y₀ = e^{−2 log M} = 1/M²`. -/
theorem lgh_y0 (P : Nat) : R.Eqv (R.exp (-(R.lnat P + R.lnat P))) (R.ofQ (invSucc (P * P + 2 * P))) := by
  refine R.eqv_trans (R.exp_respects (RE.eqv [R.lnat P] (e1 := .neg (.add (.var 0) (.var 0)))
    (e2 := .add (.neg (.var 0)) (.neg (.var 0))) fun v => by qring)) ?_
  refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_neg_lnat P) (R.exp_neg_lnat P)) ?_)
  exact RE.eqv [] (e1 := .mul (.const (invSucc P)) (.const (invSucc P))) (e2 := .const (invSucc (P * P + 2 * P)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem lgh_lgm (a b : Int) :
    Eqv (lgm a b) (ofR (R.ofQ (ofInt a)) + cI * ofR (R.ofQ (ofInt b))) :=
  ⟨RE.eqv [] (e1 := .const (ofInt a))
      (e2 := .add (.const (ofInt a)) (.add (.mul (.const 0) (.const (ofInt b))) (.neg (.mul (.const 1) (.const 0)))))
      fun v => by qrell,
    RE.eqv [] (e1 := .const (ofInt b)) (e2 := .add (.const 0) (.add (.mul (.const 0) (.const 0))
      (.mul (.const 1) (.const (ofInt b))))) fun v => by qrell⟩

/-- The Gaussian at `w = α/M`: `e^{−π|w|²} = e^{−πa²/M²} e^{−πb²/M²}`. -/
theorem lgh_cgs (P : Nat) (a b : Int) (w : Cx) (hw : Eqv w (ofR (R.ofQ (invSucc P)) * lgm a b)) :
    Eqv (cgs w) (gq (R.ofQ (invSucc (P * P + 2 * P))) (a * a) * gq (R.ofQ (invSucc (P * P + 2 * P))) (b * b)) := by
  have hu : Eqv w (ofR (R.ofQ (invSucc P)) * (ofR (R.ofQ (ofInt a)) + cI * ofR (R.ofQ (ofInt b)))) :=
    eqv_trans hw (mul_respects (eqv_refl _) (lgh_lgm a b))
  have E1 : Eqv (-(ofR R.pi * (w * conj w)))
      (-(ofR R.pi * ofR (R.ofQ (ofInt (a * a) * invSucc (P * P + 2 * P) + ofInt (b * b) * invSucc (P * P + 2 * P))))) := by
    refine eqv_trans (neg_respects (mul_respects (eqv_refl _) (mul_respects hu (sh_conj_resp hu)))) ?_
    exact CE.eqv [ofR R.pi]
      (e1 := .neg (.mul (.var 0) (.mul (.mul (.const (invSucc P)) (.add (.const (ofInt a)) (.mul .ci (.const (ofInt b)))))
        (.conj (.mul (.const (invSucc P)) (.add (.const (ofInt a)) (.mul .ci (.const (ofInt b)))))))))
      (e2 := .neg (.mul (.var 0) (.const (ofInt (a * a) * invSucc (P * P + 2 * P) + ofInt (b * b) * invSucc (P * P + 2 * P)))))
      (fun v => by cering) (fun v => by cering)
  have E2 : Eqv (-(ofR R.pi * ofR (R.ofQ (ofInt (a * a) * invSucc (P * P + 2 * P) + ofInt (b * b) * invSucc (P * P + 2 * P)))))
      (ofR (-(R.pi * R.ofQ (ofInt (a * a)) * R.ofQ (invSucc (P * P + 2 * P))) +
        -(R.pi * R.ofQ (ofInt (b * b)) * R.ofQ (invSucc (P * P + 2 * P))))) := by
    refine eqv_trans (neg_respects (eqv_symm (ofR_mul' _ _))) (eqv_trans (eqv_symm (ofR_neg_eqv _)) (ofR_respects' ?_))
    exact RE.eqv [R.pi]
      (e1 := .neg (.mul (.var 0) (.const (ofInt (a * a) * invSucc (P * P + 2 * P) + ofInt (b * b) * invSucc (P * P + 2 * P)))))
      (e2 := .add (.neg (.mul (.mul (.var 0) (.const (ofInt (a * a)))) (.const (invSucc (P * P + 2 * P)))))
        (.neg (.mul (.mul (.var 0) (.const (ofInt (b * b)))) (.const (invSucc (P * P + 2 * P)))))) fun v => by qrell
  exact eqv_trans (exp_respects (eqv_trans E1 E2)) (eqv_trans (exp_ofR _)
    (eqv_trans (ofR_respects' (R.exp_add _ _)) (ofR_mul' _ _)))

/-- The inverse at `w = α/M`: `conj(1/w) = M/ᾱ = M·wA(α)`. -/
theorem lgh_inv (P : Nat) (a b : Int) (hN : 1 ≤ a * a + b * b) (w : Cx) (aw : Apart0 w)
    (hw : Eqv w (ofR (R.ofQ (invSucc P)) * lgm a b)) :
    Eqv (conj (inv w aw)) (ofR (R.ofQ (mq (P + 1))) * wA a b) := by
  have h1 : Eqv (w * conj (ofR (R.ofQ (mq (P + 1))) * wA a b)) (ofR (R.ofQ 1)) := by
    refine eqv_trans (mul_respects hw (eqv_refl _)) ?_
    refine eqv_trans (CE.eqv [wA a b, lgm a b]
      (e1 := .mul (.mul (.const (invSucc P)) (.var 1)) (.conj (.mul (.const (mq (P + 1))) (.var 0))))
      (e2 := .mul (.const 1) (.mul (.conj (.var 0)) (.var 1))) (fun v => by cering) (fun v => by cering)) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (sh3_wl a b)) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (ofR_respects' (R.ofQ_eqv (lgh_clnq a b hN)))) ?_
    exact mul_one_eqv' _
  exact eqv_trans (sh_conj_resp (shs_inv_uniq w _ aw h1)) (Cx.conj_conj _)

/-- **The termwise identity**: `e^{−π|α|²/M²}/ᾱ = (1/M)·conj(e^{−π|w|²}/w)` for `α = M w ≠ 0`. -/
theorem cls_term (P : Nat) (a b : Int) (hN : 1 ≤ a * a + b * b) (w : Cx) (aw : Apart0 w)
    (hw : Eqv w (ofR (R.ofQ (invSucc P)) * lgm a b)) :
    Eqv (cgT (R.ofQ (invSucc (P * P + 2 * P))) a b) (ofR (R.ofQ (invSucc P)) * conj (cgs w * inv w aw)) := by
  have hG := lgh_cgs P a b w hw
  have hcG : Eqv (conj (cgs w)) (gq (R.ofQ (invSucc (P * P + 2 * P))) (a * a) * gq (R.ofQ (invSucc (P * P + 2 * P))) (b * b)) :=
    eqv_trans (sh_conj_resp hG) (eqv_trans (hc_conj_mul _ _) (mul_respects (hc_conj_ofR _) (hc_conj_ofR _)))
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (hc_conj_mul _ _)
    (mul_respects hcG (lgh_inv P a b hN w aw hw)))) ?_)
  unfold cgT
  exact CE.eqv [gq (R.ofQ (invSucc (P * P + 2 * P))) (a * a) * gq (R.ofQ (invSucc (P * P + 2 * P))) (b * b), wA a b]
    (e1 := .mul (.const (invSucc P)) (.mul (.var 0) (.mul (.const (mq (P + 1))) (.var 1))))
    (e2 := .mul (.var 1) (.var 0)) (fun v => by cering) (fun v => by cering)

/-! ## The sparse reindexing -/

theorem lgh_shift (P r s : Nat) (z : Cx) (hzE : Eqv z (ofR (R.ofQ (invSucc P)) * lgm r s)) (m n : Int) :
    Eqv (z + lgm m n) (ofR (R.ofQ (invSucc P)) * lgm (((P : Int) + 1) * m + r) (((P : Int) + 1) * n + s)) := by
  refine eqv_trans (add_respects hzE (eqv_refl _)) ⟨?_, ?_⟩
  · exact RE.eqv [] (e1 := .add (.add (.mul (.const (invSucc P)) (.const (ofInt r))) (.neg (.mul (.const 0) (.const (ofInt s)))))
      (.const (ofInt m)))
      (e2 := .add (.mul (.const (invSucc P)) (.const (ofInt (((P : Int) + 1) * m + r))))
        (.neg (.mul (.const 0) (.const (ofInt (((P : Int) + 1) * n + s)))))) fun v => by qrell
  · exact RE.eqv [] (e1 := .add (.add (.mul (.const (invSucc P)) (.const (ofInt s))) (.mul (.const 0) (.const (ofInt r))))
      (.const (ofInt n)))
      (e2 := .add (.mul (.const (invSucc P)) (.const (ofInt (((P : Int) + 1) * n + s))))
        (.mul (.const 0) (.const (ofInt (((P : Int) + 1) * m + r))))) fun v => by qrell

theorem lgh_nz (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) (hrs : r ≠ 0 ∨ s ≠ 0) (m n : Int) :
    1 ≤ (((P : Int) + 1) * m + r) * (((P : Int) + 1) * m + r) + (((P : Int) + 1) * n + s) * (((P : Int) + 1) * n + s) := by
  have h3 := bsq_nn (((P : Int) + 1) * m + r)
  have h4 := bsq_nn (((P : Int) + 1) * n + s)
  have hne : (((P : Int) + 1) * m + r) * (((P : Int) + 1) * m + r) + (((P : Int) + 1) * n + s) * (((P : Int) + 1) * n + s) ≠ 0 := by
    intro h
    obtain ⟨ha, hb⟩ := sq_zero_both h
    have er := lgh_emod_r P r hr m
    have es := lgh_emod_r P s hs n
    rw [show (r : Int) + ((P : Int) + 1) * m = ((P : Int) + 1) * m + r by iring, ha] at er
    rw [show (s : Int) + ((P : Int) + 1) * n = ((P : Int) + 1) * n + s by iring, hb] at es
    have er' : (r : Int) = 0 := by rw [← er]; rfl
    have es' : (s : Int) = 0 := by rw [← es]; rfl
    rcases hrs with h1 | h1
    · exact h1 (by omega)
    · exact h1 (by omega)
  omega

theorem lgh_c1 (P : Nat) : R.Le (norm (ofR (R.ofQ (invSucc P)))) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg P)))))
    (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; simp only; omega))

/-- **`Cls1 P r s (1/M²) = (1/M)·conj(Hs1 z)`** for `z ≈ (r + si)/M`, `(r, s) ≢ 0`. -/
theorem Cls1_Hs1 (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) (hrs : r ≠ 0 ∨ s ≠ 0) (k : Nat) (z : Cx)
    (hz : LA k z) (hzE : Eqv z (ofR (R.ofQ (invSucc P)) * lgm r s)) :
    Eqv (Cls1 P r s (hyS P)) (ofR (R.ofQ (invSucc P)) * conj (Hs1 k z hz)) := by
  have hD := hsT_dom k (norm_le_cxM z) hz
  have hD' := lpd_cmul (lpd_conj hD) (ofR (R.ofQ (invSucc P))) (lgh_c1 P)
  have RHS : Eqv (LS2 _ hD') (ofR (R.ofQ (invSucc P)) * conj (Hs1 k z hz)) :=
    eqv_trans (LS2_cmul _ (lpd_conj hD) hD') (mul_respects (eqv_refl _) (LS2_conj hD (lpd_conj hD)))
  refine eqv_trans ?_ RHS
  have hy0' : R.Le (R.ofQ (invSucc (P * P + 2 * P))) (R.ofQ (invSucc (P * P + 2 * P))) := R.le_refl _
  refine eqv_trans (Cls1_resp P r s (lgh_y0 P) (hyS P) hy0') ?_
  have T : ∀ m n, Eqv (cgT (R.ofQ (invSucc (P * P + 2 * P))) (((P : Int) + 1) * m + r) (((P : Int) + 1) * n + s))
      (ofR (R.ofQ (invSucc P)) * conj (hsT k z hz m n)) := fun m n =>
    cls_term P _ _ (lgh_nz P r s hr hs hrs m n) (z + lgm m n) ⟨k, hz m n⟩ (lgh_shift P r s z hzE m n)
  have hMne : (P : Int) + 1 ≠ 0 := by omega
  -- the inner sums
  have inner : ∀ m, Eqv (bzs (fun b => icl P s b * cgT (R.ofQ (invSucc (P * P + 2 * P))) (((P : Int) + 1) * m + r) b)
      (zd_icl P s (pd_row (cgT_dom hy0') (((P : Int) + 1) * m + r))))
      (bzs (fun n => ofR (R.ofQ (invSucc P)) * conj (hsT k z hz m n)) (pd_row hD' m)) := fun m => by
    have hI2 : BZD (fun b => dvI ((P : Int) + 1) (b - s) * cgT (R.ofQ (invSucc (P * P + 2 * P))) (((P : Int) + 1) * m + r) b) _ _ :=
      zd_of_eqv (zd_icl P s (pd_row (cgT_dom hy0') (((P : Int) + 1) * m + r)))
        fun b => mul_respects (eqv_symm (icl_dvI P s hs b)) (eqv_refl _)
    have hg2 : BZD (fun n => cgT (R.ofQ (invSucc (P * P + 2 * P))) (((P : Int) + 1) * m + r) (((P : Int) + 1) * n + s)) _ _ :=
      zd_of_eqv (pd_row hD' m) fun n => T m n
    have S := bzs_sparse ((P : Int) + 1) (s : Int) hMne
      (g := fun b => cgT (R.ofQ (invSucc (P * P + 2 * P))) (((P : Int) + 1) * m + r) b) hg2 hI2
    exact eqv_trans (bzs_congr _ hI2 fun b => mul_respects (icl_dvI P s hs b) (eqv_refl _))
      (eqv_trans (eqv_symm S) (bzs_congr _ _ fun n => T m n))
  -- the outer sum
  have step1 : ∀ a, Eqv (bzs (fun b => cgS P r s (R.ofQ (invSucc (P * P + 2 * P))) a b) (pd_row (cgS_dom hy0' P r s) a))
      (icl P r a * bzs (fun b => icl P s b * cgT (R.ofQ (invSucc (P * P + 2 * P))) a b) (zd_icl P s (pd_row (cgT_dom hy0') a))) :=
    fun a => bzs_cmul (icl P r a) (zd_icl P s (pd_row (cgT_dom hy0') a)) (pd_row (cgS_dom hy0' P r s) a)
  have step2 : ∀ a, Eqv (bzs (fun b => cgS P r s (R.ofQ (invSucc (P * P + 2 * P))) a b) (pd_row (cgS_dom hy0' P r s) a))
      (dvI ((P : Int) + 1) (a - r) *
        bzs (fun b => icl P s b * cgT (R.ofQ (invSucc (P * P + 2 * P))) a b) (zd_icl P s (pd_row (cgT_dom hy0') a))) :=
    fun a => eqv_trans (step1 a) (mul_respects (icl_dvI P r hr a) (eqv_refl _))
  have hI : BZD (fun a => dvI ((P : Int) + 1) (a - r) *
      bzs (fun b => icl P s b * cgT (R.ofQ (invSucc (P * P + 2 * P))) a b) (zd_icl P s (pd_row (cgT_dom hy0') a))) _ _ :=
    zd_of_eqv (pd_R (cgS_dom hy0' P r s)) fun a => eqv_symm (step2 a)
  have hg : BZD (fun m => bzs (fun b => icl P s b * cgT (R.ofQ (invSucc (P * P + 2 * P))) (((P : Int) + 1) * m + r) b)
      (zd_icl P s (pd_row (cgT_dom hy0') (((P : Int) + 1) * m + r)))) _ _ :=
    zd_of_eqv (pd_R hD') inner
  have S := bzs_sparse ((P : Int) + 1) (r : Int) hMne
    (g := fun a => bzs (fun b => icl P s b * cgT (R.ofQ (invSucc (P * P + 2 * P))) a b) (zd_icl P s (pd_row (cgT_dom hy0') a)))
    hg hI
  unfold Cls1
  exact eqv_trans (bzs_congr _ hI step2) (eqv_trans (eqv_symm S) (bzs_congr hg (pd_R hD') inner))

end Cx

end TDLean.Constructive

/-! ## Axiom audit -/

/-- info: 'TDLean.Constructive.Cx.icl_dvI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.icl_dvI

/-- info: 'TDLean.Constructive.Cx.cls_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cls_term

/-- info: 'TDLean.Constructive.Cx.Cls1_Hs1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Cls1_Hs1
