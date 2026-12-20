/-
  TDLean.Constructive.CxSpecGEnc -- **W1012: certified enclosures of the archimedean part of any nonnegative-frequency
  spectral weight** (move 13, semi-local Weil forms).

  For a pair list `L` with all `λ_j ≥ 0`:
  * the exponential sum of W1011 by recursion in `k`: `e^{−λ(2(k+1)+½)} = e^{−λ(2k+½)}·e^{−2λ}` (**`Cx.eLm_succ`**),
    so one interval per pair is carried along `k` (`Cx.geStep`, outward rounding to `2⁻⁶⁰`, **`Cx.geStep_inv`**);
  * **`Cx.geRun_in`**: the partial sums `Σ_{k ≤ K} (k+¼)^{−4}·spE k L` in a certified interval;
  * **`Cx.wGS_near`**: the tail beyond `K = 20 + m` is at most `B·cUZ4 K`, `B = Σ_j |c_j|·e^{−λ_j(2K+5/2)}` (the
    exponentials decrease in `k`; the Hurwitz tail certificate `cUZ4` of W883);
  * the pole term `Cx.geChP_in`/`Cx.geChM_in`, and **`Cx.geInf_in`**: for a spectral weight `S` with nonnegative
    frequencies, `Re gwInf S.adm` lies in an interval computed from `S.L` by one Boolean check (`Cx.geChk`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecPsiGen
import TDLean.Constructive.CxWeilPlace
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "qkE" : tactic =>
  `(tactic| ((try simp only [RE.ev]); unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

theorem inIv_respects {x y : R} {I : Q × Q} (e : R.Eqv x y) (h : InIv x I) : InIv y I :=
  ⟨R.le_of_le_of_eqv h.1 e, R.le_of_eqv_of_le (R.eqv_symm e) h.2⟩

/-! ## The exponentials along `k` -/

theorem eLm_succ (l : Q) (k : Nat) : R.Eqv (eLm l (k + 1)) (eLm l k * R.exp (-R.ofQ (2 * l))) :=
  R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.add (.const 0) (.const (-l))) (.const (pyk (k + 1)))))
    (e2 := .add (.neg (.mul (.add (.const 0) (.const (-l))) (.const (pyk k)))) (.neg (.const (2 * l))))
    fun v => by simp only [pyk]; generalize l = x; qkE)) (R.exp_add _ _)

theorem eLm_zero (l : Q) : R.Eqv (eLm l 0) (R.exp (-R.ofQ (l * invSucc 1))) :=
  R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.add (.const 0) (.const (-l))) (.const (pyk 0))))
    (e2 := .neg (.const (l * invSucc 1))) fun v => by simp only [pyk]; generalize l = x; qkE)

/-- Outward rounding to `2⁻⁶⁰`. -/
abbrev geRnd (I : Q × Q) : Q × Q := (rdn 60 I.1, rup 60 I.2)

theorem geRnd_in {x : R} {I : Q × Q} (h : InIv x I) : InIv x (geRnd I) :=
  ⟨R.le_trans (R.ofQ_le (rdn_le 60 _)) h.1, R.le_trans h.2 (R.ofQ_le (rup_ge 60 _))⟩

abbrev ge0I (l : Q) : Q × Q := (pnLo (l * invSucc 1), pnHi (l * invSucc 1))
abbrev geWI (l : Q) : Q × Q := (pnLo (2 * l), pnHi (2 * l))

/-- The checks for one pair: `λ ≥ 0` and the four exponential enclosures. -/
def geOK1 (l : Q) : Bool :=
  decide (Q.Le 0 l) && pnLoOK (l * invSucc 1) && pnHiOK (l * invSucc 1) && pnLoOK (2 * l) && pnHiOK (2 * l)

def geOK : List (Q × Q) → Bool
  | [] => true
  | p :: L => geOK1 p.1 && geOK L

theorem geOK1_spec {l : Q} (h : geOK1 l = true) :
    Q.Le 0 l ∧ InIv (eLm l 0) (ge0I l) ∧ InIv (R.exp (-R.ofQ (2 * l))) (geWI l) := by
  simp only [geOK1, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h0, inIv_respects (R.eqv_symm (eLm_zero l)) ⟨pnLo_spec h1, pnHi_spec h2⟩, ⟨pnLo_spec h3, pnHi_spec h4⟩⟩

/-- One interval per pair, for `e^{−λ_j(2k+½)}`. -/
def geInv (k : Nat) : List (Q × Q) → List (Q × Q) → Prop
  | [], [] => True
  | p :: L, I :: Is => InIv (eLm p.1 k) I ∧ geInv k L Is
  | _, _ => False

def geInit : List (Q × Q) → List (Q × Q)
  | [] => []
  | p :: L => ge0I p.1 :: geInit L

def geStep : List (Q × Q) → List (Q × Q) → List (Q × Q)
  | p :: L, I :: Is => geRnd (ivMulR I (geWI p.1)) :: geStep L Is
  | _, _ => []

theorem geInit_inv : ∀ L : List (Q × Q), geOK L = true → geInv 0 L (geInit L)
  | [], _ => trivial
  | p :: L, h => by
    simp only [geOK, Bool.and_eq_true] at h
    exact ⟨(geOK1_spec h.1).2.1, geInit_inv L h.2⟩

theorem geStep_inv (k : Nat) : ∀ (L Is : List (Q × Q)), geOK L = true → geInv k L Is → geInv (k + 1) L (geStep L Is)
  | [], [], _, _ => trivial
  | p :: L, I :: Is, h, hI => by
    simp only [geOK, Bool.and_eq_true] at h
    exact ⟨inIv_respects (R.eqv_symm (eLm_succ p.1 k)) (geRnd_in (ivMulR_spec hI.1 (geOK1_spec h.1).2.2)),
      geStep_inv k L Is h.2 hI.2⟩
  | [], _ :: _, _, hI => hI.elim
  | _ :: _, [], _, hI => hI.elim

/-- `Σ_j c_j·I_j`. -/
def geSpE : List (Q × Q) → List (Q × Q) → Q × Q
  | p :: L, I :: Is => iva (ivMulR (p.2, p.2) I) (geSpE L Is)
  | _, _ => (0, 0)

theorem geSpE_in (k : Nat) : ∀ (L Is : List (Q × Q)), geInv k L Is → InIv (spE k L) (geSpE L Is)
  | [], [], _ => const_in 0
  | p :: L, I :: Is, hI => iva_spec (ivMulR_spec (const_in _) hI.1) (geSpE_in k L Is hI.2)
  | [], _ :: _, hI => hI.elim
  | _ :: _, [], hI => hI.elim

/-! ## The partial sums -/

/-- The real term `(k+¼)^{−4}·spE k L`. -/
abbrev geTm (L : List (Q × Q)) (k : Nat) : R := R.ofQ ((hqS 2).t k) * spE k L

/-- `Σ_{i=k}^{k+n} geTm i`. -/
def geRs (L : List (Q × Q)) (k : Nat) : Nat → R
  | 0 => geTm L k
  | n + 1 => geTm L k + geRs L (k + 1) n

abbrev geTI (L Is : List (Q × Q)) (k : Nat) : Q × Q := geRnd (ivMulR (hqT 2 k, hqT 2 k) (geSpE L Is))

/-- The run: accumulated interval and the state after the last term. -/
def geRun (L : List (Q × Q)) : Nat → Nat → List (Q × Q) → Q × Q → (Q × Q) × List (Q × Q)
  | k, 0, Is, acc => (iva acc (geTI L Is k), geStep L Is)
  | k, n + 1, Is, acc => geRun L (k + 1) n (geStep L Is) (iva acc (geTI L Is k))

theorem ge_assoc (X a b : R) : R.Eqv (X + a + b) (X + (a + b)) :=
  RE.eqv [X, a, b] (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 1) (.var 2)))
    fun v => by qkE

theorem geRun_in (L : List (Q × Q)) (hL : geOK L = true) : ∀ (n k : Nat) (Is : List (Q × Q)) (acc : Q × Q) (X : R),
    geInv k L Is → InIv X acc → InIv (X + geRs L k n) (geRun L k n Is acc).1 ∧ geInv (k + n + 1) L (geRun L k n Is acc).2
  | 0, k, Is, acc, X, hI, hX =>
    ⟨iva_spec hX (geRnd_in (ivMulR_spec (const_in _) (geSpE_in k L Is hI))), geStep_inv k L Is hL hI⟩
  | n + 1, k, Is, acc, X, hI, hX => by
    have h := geRun_in L hL n (k + 1) (geStep L Is) (iva acc (geTI L Is k)) (X + geTm L k) (geStep_inv k L Is hL hI)
      (iva_spec hX (geRnd_in (ivMulR_spec (const_in _) (geSpE_in k L Is hI))))
    have e : k + 1 + n + 1 = k + (n + 1) + 1 := by rw [Nat.add_right_comm k 1 n]; rfl
    rw [e] at h
    exact ⟨inIv_respects (ge_assoc _ _ _) h.1, h.2⟩

theorem geRs_snoc (L : List (Q × Q)) : ∀ (n k : Nat), R.Eqv (geRs L k (n + 1)) (geRs L k n + geTm L (k + n + 1))
  | 0, k => R.eqv_refl _
  | n + 1, k => by
    have ih := geRs_snoc L n (k + 1)
    have e : k + 1 + n + 1 = k + (n + 1) + 1 := by rw [Nat.add_right_comm k 1 n]; rfl
    rw [e] at ih
    exact R.eqv_trans (R.add_respects (R.eqv_refl _) ih) (R.eqv_symm (ge_assoc _ _ _))

theorem dsum_geRs (L : List (Q × Q)) : ∀ N, R.Eqv (dsum (wfE L) N).re (geRs L 0 N)
  | 0 => R.eqv_refl _
  | N + 1 => by
    have h := geRs_snoc L N 0
    rw [Nat.zero_add] at h
    exact R.eqv_trans (R.add_respects (dsum_geRs L N) (R.eqv_refl _)) (R.eqv_symm h)

theorem ge_zero_add (X : R) : R.Eqv (R.ofQ 0 + X) X :=
  RE.eqv [X] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qkE

/-- **The partial sum `Σ_{k ≤ K} (k+¼)^{−4}·spE k L` in a certified interval.** -/
theorem geSum_in (L : List (Q × Q)) (hL : geOK L = true) (K : Nat) :
    InIv (dsum (wfE L) K).re (geRun L 0 K (geInit L) (0, 0)).1 ∧ geInv (K + 1) L (geRun L 0 K (geInit L) (0, 0)).2 := by
  have h := geRun_in L hL K 0 (geInit L) (0, 0) (R.ofQ 0) (geInit_inv L hL) (const_in 0)
  rw [Nat.zero_add] at h
  exact ⟨inIv_respects (R.eqv_trans (ge_zero_add _) (R.eqv_symm (dsum_geRs L K))) h.1, h.2⟩

/-! ## The tail -/

theorem eLm_nonneg (l : Q) (k : Nat) : R.Le (R.ofQ 0) (eLm l k) := R.exp_nonneg _

theorem eLm_anti {l : Q} (hl : Q.Le 0 l) (k : Nat) : ∀ d, R.Le (eLm l (k + d)) (eLm l k)
  | 0 => R.le_refl _
  | d + 1 => by
    have hw : R.Le (R.exp (-R.ofQ (2 * l))) (R.ofQ 1) :=
      exp_le_one_of (R.ofQ_le (Q.mul_nonneg (by decide) hl))
    refine R.le_trans (R.le_of_eqv (eLm_succ l (k + d))) (R.le_trans (R.mul_le_mul_left' (eLm_nonneg l _) hw) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [eLm l (k + d)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
      fun v => by qkE)) (eLm_anti hl k d)

/-- `Σ_j |c_j|·|hi_j|`. -/
def geTB : List (Q × Q) → List (Q × Q) → Q
  | p :: L, I :: Is => Q.abs p.2 * Q.abs I.2 + geTB L Is
  | _, _ => 0

theorem geTB_bd (K : Nat) : ∀ (L Is : List (Q × Q)), geOK L = true → geInv K L Is →
    ∀ d, R.Le (R.abs (spE (K + d) L)) (R.ofQ (geTB L Is))
  | [], [], _, _, d => R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))
  | p :: L, I :: Is, h, hI, d => by
    simp only [geOK, Bool.and_eq_true] at h
    have hl := (geOK1_spec h.1).1
    have t : R.Le (R.abs (R.ofQ p.2 * eLm p.1 (K + d))) (R.ofQ (Q.abs p.2 * Q.abs I.2)) := by
      refine R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (rmul_le2 (R.abs_ofQ_le (Q.le_refl _))
        (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (eLm_nonneg _ _))) (R.le_trans (eLm_anti hl K d)
          (R.le_trans hI.1.2 (R.le_abs_self' _)))) (R.ofQ_le (Q.abs_nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv ?_))
      exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_ofQ_eqv _)) (R.eqv_symm (ofQ_mul2 _ _))
    exact R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add t (geTB_bd K L Is h.2 hI.2 d)) (R.le_of_eqv R.ofQ_add))
  | [], _ :: _, _, hI, _ => hI.elim
  | _ :: _, [], _, hI, _ => hI.elim

theorem geTB_nn : ∀ (L Is : List (Q × Q)), Q.Le 0 (geTB L Is)
  | p :: L, I :: Is => Q.add_nonneg (Q.mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _)) (geTB_nn L Is)
  | [], _ => Q.le_refl _
  | _ :: _, [] => Q.le_refl _

theorem ge_tail_step (B T h : Q) : R.Eqv (R.ofQ (B * T) + R.ofQ (B * h)) (R.ofQ (B * (T + h))) :=
  RE.eqv [] (e1 := .add (.const (B * T)) (.const (B * h))) (e2 := .const (B * (T + h))) fun v => by
    simp only [RE.ev]; generalize B = b; generalize T = t; generalize h = x; qkE

theorem ge_tail (L : List (Q × Q)) (K : Nat) {B : Q} (hB : ∀ d, R.Le (R.abs (spE (K + 1 + d) L)) (R.ofQ B))
    (hB0 : Q.Le 0 B) : ∀ d, R.Le (norm (dsum (wfE L) (K + d) + -dsum (wfE L) K))
      (R.ofQ (B * (tqsum (hqT 2) (K + d) + -tqsum (hqT 2) K)))
  | 0 => R.le_trans (R.le_of_eqv (norm_zero_eqv (add_neg _))) (R.le_of_eqv (RE.eqv []
      (e1 := .const 0) (e2 := .const (B * (tqsum (hqT 2) (K + 0) + -tqsum (hqT 2) K))) fun v => by
        simp only [RE.ev, Nat.add_zero]; generalize B = b; generalize tqsum (hqT 2) K = t; qkE))
  | d + 1 => by
    have ih := ge_tail L K hB hB0 d
    have e : Eqv (dsum (wfE L) (K + d) + wfE L (K + d + 1) + -dsum (wfE L) K)
        ((dsum (wfE L) (K + d) + -dsum (wfE L) K) + wfE L (K + d + 1)) :=
      CE.eqv [dsum (wfE L) (K + d), wfE L (K + d + 1), dsum (wfE L) K]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1))
        (fun v => by cering) (fun v => by cering)
    have hd : K + 1 + d = K + d + 1 := by rw [Nat.add_right_comm]
    have tb : R.Le (norm (wfE L (K + d + 1))) (R.ofQ (B * hqT 2 (K + d + 1))) := by
      refine R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans
        (rmul_le2 (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le ((hqS 2).nonneg _)))) (hd ▸ hB d)
          (R.ofQ_le ((hqS 2).nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv ?_)))
      exact R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (ofQ_mul2 _ _))
    show R.Le (norm (dsum (wfE L) (K + d) + wfE L (K + d + 1) + -dsum (wfE L) K))
      (R.ofQ (B * (tqsum (hqT 2) (K + d) + hqT 2 (K + d + 1) + -tqsum (hqT 2) K)))
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ih tb)
      (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (B * (tqsum (hqT 2) (K + d) + -tqsum (hqT 2) K))) (.const (B * hqT 2 (K + d + 1))))
      (e2 := .const (B * (tqsum (hqT 2) (K + d) + hqT 2 (K + d + 1) + -tqsum (hqT 2) K))) fun v => by
        simp only [RE.ev]; generalize B = b; generalize tqsum (hqT 2) (K + d) = x; generalize hqT 2 (K + d + 1) = y
        generalize tqsum (hqT 2) K = z; qkE

theorem hq_tail (m : Nat) : ∀ d, Q.Le (tqsum (hqT 2) (20 + m + d) + -tqsum (hqT 2) (20 + m)) (cUZ4 (20 + m)) := by
  intro d
  have h := tele_up (t := hqT 2) (T := cUZ4) (N := 20 + m) (fun e => by
    have s := cUZ4_step (m + e); rw [← Nat.add_assoc] at s; exact s) d
  have n := cUZ4_nn (m + d); rw [← Nat.add_assoc] at n
  -- tqsum (N+d) + T(N+d) ≤ tqsum N + T N and T(N+d) ≥ 0
  have h2 : Q.Le (tqsum (hqT 2) (20 + m + d)) (tqsum (hqT 2) (20 + m) + cUZ4 (20 + m)) :=
    Q.le_trans (Q.le_add_of_nonneg_right n) h
  have e : Q.Eqv (tqsum (hqT 2) (20 + m) + cUZ4 (20 + m) + -tqsum (hqT 2) (20 + m)) (cUZ4 (20 + m)) := by
    generalize tqsum (hqT 2) (20 + m) = a; generalize cUZ4 (20 + m) = b; glq
  exact Q.le_of_le_of_eqv (Q.add_le_add h2 (Q.le_refl _)) e

/-- **The tail of `G_S`**: `|G_S − Σ_{k ≤ K}| ≤ B·cUZ4 K`, `K = 20 + m`, `B` from the run's final state. -/
theorem wGS_near {L : List (Q × Q)} (hp : SpecPos L) {Bn : Nat} (hBn : Q.Le (spAbsq L) (mq Bn)) (hL : geOK L = true)
    (m : Nat) :
    R.Le (R.abs (wGS hp hBn + -(dsum (wfE L) (20 + m)).re))
      (R.ofQ (geTB L (geRun L 0 (20 + m) (geInit L) (0, 0)).2 * cUZ4 (20 + m))) := by
  have hs := (geSum_in L hL (20 + m)).2
  have hB := geTB_bd (20 + m + 1) L _ hL hs
  have hB0 := geTB_nn L (geRun L 0 (20 + m) (geInit L) (0, 0)).2
  have h := dlim_tail (dbE hp hBn) (20 + m) (T := geTB L (geRun L 0 (20 + m) (geInit L) (0, 0)).2 * cUZ4 (20 + m))
    fun d => R.le_trans (ge_tail L (20 + m) hB hB0 d) (R.ofQ_le (Q.mul_le_mul_left' hB0 (hq_tail m d)))
  show R.Le (R.abs ((dLim (wfE L) (dbE hp hBn)).re + -(dsum (wfE L) (20 + m)).re)) _
  exact R.le_trans (abs_re_le (dLim (wfE L) (dbE hp hBn) + -dsum (wfE L) (20 + m))) h

/-- **`G_S` in a certified interval** (`K = 20 + m`). -/
abbrev geGI (L : List (Q × Q)) (m : Nat) : Q × Q :=
  ((geRun L 0 (20 + m) (geInit L) (0, 0)).1.1 + -(geTB L (geRun L 0 (20 + m) (geInit L) (0, 0)).2 * cUZ4 (20 + m)),
   (geRun L 0 (20 + m) (geInit L) (0, 0)).1.2 + geTB L (geRun L 0 (20 + m) (geInit L) (0, 0)).2 * cUZ4 (20 + m))

theorem wGS_in {L : List (Q × Q)} (hp : SpecPos L) {Bn : Nat} (hBn : Q.Le (spAbsq L) (mq Bn)) (hL : geOK L = true)
    (m : Nat) : InIv (wGS hp hBn) (geGI L m) :=
  abs_enc (wGS_near hp hBn hL m) (geSum_in L hL (20 + m)).1.1 (geSum_in L hL (20 + m)).1.2

/-! ## The pole term -/

abbrev geEM (l : Q) : Q × Q := (pnLo (l * invSucc 1), pnHi (l * invSucc 1))
abbrev geEP (l : Q) : Q × Q := (pnExpLo (l * invSucc 1) (pnK (l * invSucc 1)), pnExpHi (l * invSucc 1) (pnK (l * invSucc 1)))

def geChOK1 (l : Q) : Bool := pnLoOK (l * invSucc 1) && pnHiOK (l * invSucc 1) && pnExpOK (l * invSucc 1) (pnK (l * invSucc 1))

def geChOK : List (Q × Q) → Bool
  | [] => true
  | p :: L => geChOK1 p.1 && geChOK L

theorem geChOK1_spec {l : Q} (h : geChOK1 l = true) :
    InIv (R.exp (R.ofQ (-(l * invSucc 1)))) (geEM l) ∧ InIv (R.exp (R.ofQ (l * invSucc 1))) (geEP l) := by
  simp only [geChOK1, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e : R.Eqv (R.exp (-R.ofQ (l * invSucc 1))) (R.exp (R.ofQ (-(l * invSucc 1)))) :=
    R.exp_respects (RE.eqv [] (e1 := .neg (.const (l * invSucc 1))) (e2 := .const (-(l * invSucc 1))) fun v => Q.eqv_refl _)
  exact ⟨inIv_respects e ⟨pnLo_spec h1, pnHi_spec h2⟩, pnEnc_spec h3⟩

def geChPI : List (Q × Q) → Q × Q
  | [] => (0, 0)
  | p :: L => iva (ivMulR (p.2, p.2) (iva (geEM p.1) (geEP p.1))) (geChPI L)

def geChMI : List (Q × Q) → Q × Q
  | [] => (0, 0)
  | p :: L => iva (ivMulR (p.2, p.2) (iva (geEP p.1) (geEM p.1))) (geChMI L)

theorem geChP_in : ∀ L : List (Q × Q), geChOK L = true → InIv (spChP L) (geChPI L)
  | [], _ => const_in 0
  | p :: L, h => by
    simp only [geChOK, Bool.and_eq_true] at h
    have t := geChOK1_spec h.1
    exact iva_spec (ivMulR_spec (const_in _) (iva_spec t.1 t.2)) (geChP_in L h.2)

theorem geChM_in : ∀ L : List (Q × Q), geChOK L = true → InIv (spChM L) (geChMI L)
  | [], _ => const_in 0
  | p :: L, h => by
    simp only [geChOK, Bool.and_eq_true] at h
    have t := geChOK1_spec h.1
    exact iva_spec (ivMulR_spec (const_in _) (iva_spec t.2 t.1)) (geChM_in L h.2)

abbrev geC0 (L : List (Q × Q)) : Q := -(spM0q L * mq 2)

abbrev gePolR (L : List (Q × Q)) : R :=
  R.pi * (R.ofQ (mq 16) * (spChP L + R.ofQ (geC0 L)) + R.ofQ (mq 16) * (spChM L + R.ofQ (geC0 L)))

abbrev gePolI (L : List (Q × Q)) : Q × Q :=
  ivMulR (piL, piU) (iva (ivMulR (mq 16, mq 16) (iva (geChPI L) (geC0 L, geC0 L)))
    (ivMulR (mq 16, mq 16) (iva (geChMI L) (geC0 L, geC0 L))))

theorem gePol_in (L : List (Q × Q)) (h : geChOK L = true) : InIv (gePolR L) (gePolI L) :=
  ivMulR_spec pi_in (iva_spec (ivMulR_spec (const_in _) (iva_spec (geChP_in L h) (const_in _)))
    (ivMulR_spec (const_in _) (iva_spec (geChM_in L h) (const_in _))))

/-! ## The `log π` and digamma terms -/

abbrev geLogR (L : List (Q × Q)) : R := -(R.lpi * (R.pi * R.ofQ (gS0q L)))
abbrev geLogI (L : List (Q × Q)) : Q × Q := ivNegR (ivMulR logPiI (ivMulR (piL, piU) (gS0q L, gS0q L)))

theorem geLog_in (L : List (Q × Q)) : InIv (geLogR L) (geLogI L) :=
  iv_in_negR (ivMulR_spec (logpi_in R.piPB) (ivMulR_spec pi_in (const_in _)))

theorem gwLogPi_gen (S : Spec) (hp : SpecPos S.L) : Eqv (gwLogPi S.adm) (ofR (geLogR S.L)) :=
  eqv_trans (neg_respects (mul_respects (eqv_refl _) (spInt0_val S hp))) (iq_rneg (iq_rr (rq_refl _) (rq_refl _)))

abbrev gePsiI (L : List (Q × Q)) (GI : Q × Q) : Q × Q :=
  iva (iva (iva (ivMulR (ivMulR (gS0q L, gS0q L) (piL, piU)) (iva digSI (ivNegR gamI)))
    (ivNegR (ivMulR (ivMulR (spM1q L * invSucc 3, spM1q L * invSucc 3) (piL, piU)) h1I)))
    (ivMulR (ivMulR (spM0q L * invSucc 7, spM0q L * invSucc 7) (piL, piU)) h2I))
    (ivNegR (ivMulR (ivMulR (invSucc 7, invSucc 7) (piL, piU)) GI))

theorem gePsi_in (L : List (Q × Q)) {G : R} {GI : Q × Q} (hG : InIv G GI) : InIv (wPsiG L G) (gePsiI L GI) :=
  iva_spec (iva_spec (iva_spec (ivMulR_spec (ivMulR_spec (const_in _) pi_in) (iva_spec digS_in (iv_in_negR eulerGamma_in)))
    (iv_in_negR (ivMulR_spec (ivMulR_spec (const_in _) pi_in) hurQ1_in)))
    (ivMulR_spec (ivMulR_spec (const_in _) pi_in) hurQ2_in))
    (iv_in_negR (ivMulR_spec (ivMulR_spec (const_in _) pi_in) hG))

/-! ## The archimedean part -/

/-- The interval of `Re gwInf S.adm`. -/
abbrev geInfI (L : List (Q × Q)) (m : Nat) : Q × Q := iva (iva (gePolI L) (geLogI L)) (gePsiI L (geGI L m))

/-- **`gwInf S.adm ≈ pole + log π + digamma`, all real, for nonnegative frequencies.** -/
theorem gwInf_gen (S : Spec) (hp : SpecPos S.L) {B : Nat} (hB : Q.Le (spAbsq S.L) (mq B)) :
    Eqv (gwInf S.adm) (ofR (gePolR S.L + geLogR S.L + wPsiG S.L (wGS hp hB))) :=
  rq_add (rq_add (spPole S) (gwLogPi_gen S hp)) (gwPsi_gen S hp hB)

/-- **`Re gwInf S.adm` in a certified interval.** -/
theorem geInf_in (S : Spec) (hp : SpecPos S.L) {B : Nat} (hB : Q.Le (spAbsq S.L) (mq B)) (m : Nat)
    (hL : geOK S.L = true) (hC : geChOK S.L = true) :
    InIv (gwInf S.adm).re (geInfI S.L m) ∧ R.Eqv (gwInf S.adm).im (R.ofQ 0) :=
  ⟨inIv_respects (R.eqv_symm (gwInf_gen S hp hB).1)
    (iva_spec (iva_spec (gePol_in S.L hC) (geLog_in S.L)) (gePsi_in S.L (wGS_in hp hB hL m))), (gwInf_gen S hp hB).2⟩

/-! ## Nonnegative frequencies by a check -/

def gePosB : List (Q × Q) → Bool
  | [] => true
  | p :: L => decide (Q.Le 0 p.1) && gePosB L

theorem gePos_of : ∀ L : List (Q × Q), gePosB L = true → SpecPos L
  | [], _ => trivial
  | p :: L, h => by
    simp only [gePosB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, gePos_of L h.2⟩

end Cx

end TDLean.Constructive
