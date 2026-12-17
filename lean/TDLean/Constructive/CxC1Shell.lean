/-
  TDLean.Constructive.CxC1Shell -- **C1b, part 1: the shell rearrangement of a dominated `ℤ²` series**,
  choice-free.

  For `F : ℤ → ℤ → Cx` with the *tail domination* (`TDom F K`)

      ‖F(a, b)‖ ≤ K/(a² + b² + 1) · (zi a + 1)^{−2} (zi b + 1)^{−2},

  and `F(0, 0) = 0`:

  * **`Cx.shell_sum`**: `Σ_a Σ_b F(a, b) = Σ_{m ≥ 0} S(m)`, where `S(m) = Σ_a Σ_b [a² + b² = m + 1] F(a, b)`
    (`Cx.shS`), for any domination `DBound S K' j'` of the shell series. Proof: the partial sums of `S`
    telescope to the disk sums `Σ Σ [1 ≤ a² + b² ≤ N + 1] F` (`Cx.shS_tel`, by `bzs_add` twice); the
    remainder is the series of `[a² + b² > N + 1] F`, which is product dominated with constant
    `K/(N + 2)` (`Cx.shT_bd`, `bzs_norm_le` twice); `dLim_eqv_of` finishes.
  * **`Cx.bzs_box`, `Cx.bzz_box`**: a (double) two-sided series whose terms vanish off the box `[−M, M]²`
    is the finite box sum `Σ_{i,j < 2M+1} F(i − M, j − M)` (the order of the `CF.tcBox` sums).

  Generic double-series algebra: `Cx.bzz` (the iterated series of a product-dominated summand),
  `bzz_congr`, `bzz_add`, `bzz_cmul`, `bzz_norm`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxC1Cls
import TDLean.Constructive.CxWeilPrimeSum
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Iterated double series of a product-dominated summand -/

/-- Product domination `‖F(a,b)‖ ≤ (A ρ(a))(B ρ(b))`, `ρ(n) = (zi n + 1)^{−2}`. -/
abbrev PDomZ (F : Int → Int → Cx) (A B : Nat) : Prop :=
  ∀ a b, R.Le (norm (F a b)) ((R.ofQ (mq A) * bRp 0 (zi a)) * (R.ofQ (mq B) * bRp 0 (zi b)))

/-- **`Σ_a Σ_b F(a, b)`**, iterated two-sided series. -/
def bzz (F : Int → Int → Cx) {A B : Nat} (h : PDomZ F A B) : Cx :=
  bzs (fun a => bzs (F a) (pd_row h a)) (pd_R h)

theorem pd_le {F G : Int → Int → Cx} {A B : Nat} (h : PDomZ F A B)
    (hG : ∀ a b, R.Le (norm (G a b)) (norm (F a b))) : PDomZ G A B := fun a b => R.le_trans (hG a b) (h a b)

theorem pd_of_eqv {F G : Int → Int → Cx} {A B : Nat} (h : PDomZ F A B) (e : ∀ a b, Eqv (G a b) (F a b)) :
    PDomZ G A B := fun a b => R.le_of_eqv_of_le (norm_respects (e a b)) (h a b)

theorem bzz_congr {F G : Int → Int → Cx} {A B A' B' : Nat} (hF : PDomZ F A B) (hG : PDomZ G A' B')
    (e : ∀ a b, Eqv (F a b) (G a b)) : Eqv (bzz F hF) (bzz G hG) :=
  bzs_congr (pd_R hF) (pd_R hG) fun a => bzs_congr (pd_row hF a) (pd_row hG a) (e a)

theorem bzz_add {F G : Int → Int → Cx} {A B A' B' A'' B'' : Nat} (hF : PDomZ F A B) (hG : PDomZ G A' B')
    (hFG : PDomZ (fun a b => F a b + G a b) A'' B'') : Eqv (bzz _ hFG) (bzz F hF + bzz G hG) := by
  have inner : ∀ a, Eqv (bzs (fun b => F a b + G a b) (pd_row hFG a))
      (bzs (F a) (pd_row hF a) + bzs (G a) (pd_row hG a)) := fun a =>
    bzs_add (pd_row hF a) (pd_row hG a) (pd_row hFG a)
  have hS : BZD (fun a => bzs (F a) (pd_row hF a) + bzs (G a) (pd_row hG a)) (A'' * B'' * 4) 0 :=
    zd_of_eqv (pd_R hFG) fun a => eqv_symm (inner a)
  exact eqv_trans (bzs_congr (pd_R hFG) hS inner) (bzs_add (pd_R hF) (pd_R hG) hS)

theorem bzz_cmul (c : Cx) {F : Int → Int → Cx} {A B A' B' : Nat} (hF : PDomZ F A B)
    (hcF : PDomZ (fun a b => c * F a b) A' B') : Eqv (bzz _ hcF) (c * bzz F hF) := by
  have inner : ∀ a, Eqv (bzs (fun b => c * F a b) (pd_row hcF a)) (c * bzs (F a) (pd_row hF a)) := fun a =>
    bzs_cmul c (pd_row hF a) (pd_row hcF a)
  have hS : BZD (fun a => c * bzs (F a) (pd_row hF a)) (A' * B' * 4) 0 :=
    zd_of_eqv (pd_R hcF) fun a => eqv_symm (inner a)
  exact eqv_trans (bzs_congr (pd_R hcF) hS inner) (bzs_cmul c (pd_R hF) hS)

theorem bzz_nalg (c : Q) (x : R) :
    R.Eqv ((R.ofQ c * x + R.ofQ c * x) * R.ofQ (mq (0 + 2))) (R.ofQ (mq 4 * c) * x) :=
  RE.eqv [x] (e1 := .mul (.add (.mul (.const c) (.var 0)) (.mul (.const c) (.var 0))) (.const (mq (0 + 2))))
    (e2 := .mul (.const (mq 4 * c)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = z; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem bzz_nalg2 (c : Q) :
    R.Eqv ((R.ofQ (mq 4 * c) + R.ofQ (mq 4 * c)) * R.ofQ (mq (0 + 2))) (R.ofQ (mq 16 * c)) :=
  RE.eqv [] (e1 := .mul (.add (.const (mq 4 * c)) (.const (mq 4 * c))) (.const (mq (0 + 2))))
    (e2 := .const (mq 16 * c)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem q_mq_nonneg {c : Q} (hc : Q.Le 0 c) (n : Nat) : Q.Le 0 (mq n * c) := Q.mul_nonneg (ofInt_nonneg _) hc

/-- **Norm of a double series** with `‖F(a, b)‖ ≤ c ρ(a) ρ(b)`: `≤ 16 c`. -/
theorem bzz_norm {F : Int → Int → Cx} {A B : Nat} (hF : PDomZ F A B) {c : Q} (hc : Q.Le 0 c)
    (hb : ∀ a b, R.Le (norm (F a b)) (R.ofQ c * (bRp 0 (zi a) * bRp 0 (zi b)))) :
    R.Le (norm (bzz F hF)) (R.ofQ (mq 16 * c)) := by
  have inner : ∀ a, R.Le (norm (bzs (F a) (pd_row hF a))) (R.ofQ (mq 4 * c) * bRp 0 (zi a)) := fun a =>
    R.le_trans (bzs_norm_le (pd_row hF a) (R.mul_nonneg (R.ofQ_le hc) (R.rpow_nonneg _ _)) fun b =>
      R.le_trans (hb a b) (R.le_of_eqv (RE.eqv [bRp 0 (zi a), bRp 0 (zi b)]
        (e1 := .mul (.const c) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.const c) (.var 0)) (.var 1))
        fun v => by qring))) (R.le_of_eqv (bzz_nalg c _))
  exact R.le_trans (bzs_norm_le (pd_R hF) (R.ofQ_le (q_mq_nonneg hc 4)) inner) (R.le_of_eqv (bzz_nalg2 c))

/-! ## Finite support -/

theorem bzt_box (g : Int → Cx) : ∀ M, Eqv (esum (bzt g) M) (esum (fun k => g ((k : Int) - (M : Int))) (2 * M))
  | 0 => eqv_refl _
  | M + 1 => by
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega]
    show Eqv (esum (bzt g) M + (g ((M : Nat) : Int) + g (Int.negSucc M))) (esum _ (2 * M + 1) + _)
    have e1 := esum_shift1 (fun k => g ((k : Int) - ((M + 1 : Nat) : Int))) (2 * M)
    have e2 : Eqv (esum (fun i => g (((i + 1 : Nat) : Int) - ((M + 1 : Nat) : Int))) (2 * M))
        (esum (fun k => g ((k : Int) - (M : Int))) (2 * M)) :=
      esum_respects' fun i _ => geq g (by omega)
    have e3 : Eqv (g (((0 : Nat) : Int) - ((M + 1 : Nat) : Int))) (g (Int.negSucc M)) :=
      geq g (by rw [Int.negSucc_eq]; omega)
    have e4 : Eqv (g (((2 * M + 1 : Nat) : Int) - ((M + 1 : Nat) : Int))) (g ((M : Nat) : Int)) :=
      geq g (by omega)
    refine eqv_symm (eqv_trans (add_respects (eqv_trans e1 (add_respects e3 (eqv_trans e2
      (eqv_symm (bzt_box g M))))) e4) ?_)
    exact CE.eqv [g (Int.negSucc M), esum (bzt g) M, g ((M : Nat) : Int)]
      (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 1) (.add (.var 2) (.var 0)))
      (fun v => by cering) (fun v => by cering)

theorem negSucc_lt {M m : Nat} (h : M < m) : Int.negSucc m < -(M : Int) := by
  rw [Int.negSucc_eq]; omega

/-- **A two-sided series supported in `[−M, M]` is the finite sum** `Σ_{k < 2M+1} g(k − M)`. -/
theorem bzs_box {g : Int → Cx} {K j : Nat} (h : BZD g K j) (M : Nat)
    (hz1 : ∀ n : Int, (M : Int) < n → Eqv (g n) (ofR (R.ofQ 0)))
    (hz2 : ∀ n : Int, n < -(M : Int) → Eqv (g n) (ofR (R.ofQ 0))) :
    Eqv (bzs g h) (esum (fun k => g ((k : Int) - (M : Int))) (2 * M + 1)) := by
  have e1 : Eqv (bzs g h) (dsum (bzt g) M) := dLim_fin (zd_bzt h) fun m hm =>
    eqv_trans (add_respects (hz1 _ (by omega)) (hz2 _ (negSucc_lt hm))) (eqv_symm (Cx.add_zero' _))
  refine eqv_trans e1 (eqv_trans (dsum_esum _ M) (eqv_trans (bzt_box g (M + 1)) ?_))
  rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega]
  refine eqv_trans (esum_shift1 _ (2 * M + 1)) (eqv_trans (add_respects (hz2 _ (by omega))
    (esum_respects' fun i _ => geq g (by omega))) (zero_add' _))

/-- **A double series supported in the box `[−M, M]²` is the finite box sum.** -/
theorem bzz_box {F : Int → Int → Cx} {A B : Nat} (hF : PDomZ F A B) (M : Nat)
    (hz : ∀ a b, ((M : Int) < a ∨ a < -(M : Int)) ∨ ((M : Int) < b ∨ b < -(M : Int)) →
      Eqv (F a b) (ofR (R.ofQ 0))) :
    Eqv (bzz F hF) (esum (fun i => esum (fun j => F ((i : Int) - (M : Int)) ((j : Int) - (M : Int)))
      (2 * M + 1)) (2 * M + 1)) := by
  have inner : ∀ a, Eqv (bzs (F a) (pd_row hF a)) (esum (fun j => F a ((j : Int) - (M : Int))) (2 * M + 1)) :=
    fun a => bzs_box (pd_row hF a) M (fun n hn => hz a n (Or.inr (Or.inl hn)))
      (fun n hn => hz a n (Or.inr (Or.inr hn)))
  have hG : BZD (fun a => esum (fun j => F a ((j : Int) - (M : Int))) (2 * M + 1)) (A * B * 4) 0 :=
    zd_of_eqv (pd_R hF) fun a => eqv_symm (inner a)
  exact eqv_trans (bzs_congr (pd_R hF) hG inner) (bzs_box hG M
    (fun a ha => esum_zeroN _ fun t _ => hz a _ (Or.inl (Or.inl ha)))
    (fun a ha => esum_zeroN _ fun t _ => hz a _ (Or.inl (Or.inr ha))))

/-! ## Shells -/

/-- **Tail domination** `‖F(a,b)‖ ≤ K/(a² + b² + 1) · ρ(a) ρ(b)`. -/
abbrev TDom (F : Int → Int → Cx) (K : Nat) : Prop :=
  ∀ a b, R.Le (norm (F a b)) (R.ofQ (mq K * invSucc (a * a + b * b).toNat) * (bRp 0 (zi a) * bRp 0 (zi b)))

theorem qK_inv_anti (K : Nat) {m n : Nat} (h : m ≤ n) : Q.Le (mq K * invSucc n) (mq K * invSucc m) := by
  unfold Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den]
  exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.2 (by omega)) (by omega)

theorem tdom_pd {F : Int → Int → Cx} {K : Nat} (hT : TDom F K) : PDomZ F K 1 := fun a b =>
  R.le_trans (hT a b) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (Q.le_of_le_of_eqv
    (qK_inv_anti K (Nat.zero_le _)) (by unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring)))
    (R.mul_nonneg (R.rpow_nonneg _ _) (R.rpow_nonneg _ _)))
    (R.le_of_eqv (RE.eqv [bRp 0 (zi a), bRp 0 (zi b)] (e1 := .mul (.const (mq K)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.const (mq K)) (.var 0)) (.mul (.const (mq 1)) (.var 1))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; generalize v 1 = z; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den]; push_cast; iring)))

/-- The shell `a² + b² = n + 1`. -/
abbrev shE (F : Int → Int → Cx) (n : Nat) (a b : Int) : Cx := ifc (a * a + b * b = (n : Int) + 1) * F a b

/-- The disk `1 ≤ a² + b² ≤ N + 1`. -/
abbrev shD (F : Int → Int → Cx) (N : Nat) (a b : Int) : Cx :=
  ifc (1 ≤ a * a + b * b ∧ a * a + b * b ≤ (N : Int) + 1) * F a b

/-- The outside `a² + b² > N + 1`. -/
abbrev shT (F : Int → Int → Cx) (N : Nat) (a b : Int) : Cx := ifc ((N : Int) + 1 < a * a + b * b) * F a b

/-- **The shell sum** `S(n) = Σ_a Σ_b [a² + b² = n + 1] F(a, b)`. -/
def shS {F : Int → Int → Cx} {K : Nat} (hT : TDom F K) (n : Nat) : Cx :=
  bzz (shE F n) (pd_le (tdom_pd hT) fun _ _ => ifc_mul_le _ _)

theorem ifc_add_mul {P Q : Prop} [Decidable P] [Decidable Q] (X : Cx) :
    Eqv ((ifc P + ifc Q) * X) (ifc P * X + ifc Q * X) :=
  CE.eqv [ifc P, ifc Q, X] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)

theorem shl_zero (s : Int) : s = ((0 : Nat) : Int) + 1 ↔ 1 ≤ s ∧ s ≤ ((0 : Nat) : Int) + 1 :=
  ⟨fun h => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => by omega⟩

theorem shl_step (s : Int) (N : Nat) :
    ((1 ≤ s ∧ s ≤ (N : Int) + 1) ∨ s = ((N + 1 : Nat) : Int) + 1) ↔ (1 ≤ s ∧ s ≤ ((N + 1 : Nat) : Int) + 1) := by
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · exact ⟨h1, by omega⟩
    · exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    by_cases hs : s = ((N + 1 : Nat) : Int) + 1
    · exact Or.inr hs
    · exact Or.inl ⟨h1, by omega⟩

theorem shl_disj (s : Int) (N : Nat) : ¬((1 ≤ s ∧ s ≤ (N : Int) + 1) ∧ s = ((N + 1 : Nat) : Int) + 1) :=
  fun ⟨⟨_, h2⟩, h3⟩ => by omega

/-- **Telescoping**: `Σ_{n ≤ N} S(n) = Σ Σ [1 ≤ a² + b² ≤ N + 1] F`. -/
theorem shS_tel {F : Int → Int → Cx} {K : Nat} (hT : TDom F K) : ∀ N,
    Eqv (dsum (shS hT) N) (bzz (shD F N) (pd_le (tdom_pd hT) fun _ _ => ifc_mul_le _ _))
  | 0 => bzz_congr (pd_le (tdom_pd hT) fun _ _ => ifc_mul_le _ _) (pd_le (tdom_pd hT) fun _ _ => ifc_mul_le _ _)
      fun a b => mul_respects (ifc_congr (shl_zero _)) (eqv_refl _)
  | N + 1 => by
    have hP : PDomZ (fun a b => shD F N a b + shE F (N + 1) a b) K 1 :=
      pd_of_eqv (pd_le (tdom_pd hT) fun a b => ifc_mul_le (1 ≤ a * a + b * b ∧ a * a + b * b ≤ ((N + 1 : Nat) : Int) + 1) (F a b))
        fun a b => eqv_trans (eqv_symm (ifc_add_mul _)) (mul_respects (eqv_trans (ifc_add (shl_disj _ N))
          (ifc_congr (shl_step _ N))) (eqv_refl _))
    refine eqv_trans (add_respects (shS_tel hT N) (eqv_refl _)) (eqv_symm (eqv_trans (bzz_congr _ hP fun a b =>
      eqv_trans (mul_respects (eqv_symm (eqv_trans (ifc_add (shl_disj _ N)) (ifc_congr (shl_step _ N))))
        (eqv_refl _)) (ifc_add_mul _)) (bzz_add _ _ hP)))

theorem sq_add_nonneg (a b : Int) : 0 ≤ a * a + b * b := Int.add_nonneg (bsq_nn a) (bsq_nn b)

theorem sq_add_zero {a b : Int} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have ha := bsq_nn a
  have hb := bsq_nn b
  have h1 : a * a = 0 := by omega
  have h2 : b * b = 0 := by omega
  exact ⟨(Int.mul_eq_zero.1 h1).elim id id, (Int.mul_eq_zero.1 h2).elim id id⟩

theorem zmul_c (X : Cx) : Eqv (ofR (R.ofQ 0) * X) (ofR (R.ofQ 0)) := eqv_trans (mul_comm _ _) (mul_zero_eqv _)

/-- **The split** `F = [1 ≤ N(α) ≤ N + 1] F + [N(α) > N + 1] F` (using `F(0, 0) = 0`). -/
theorem sh_split_pt {F : Int → Int → Cx} (h0 : Eqv (F 0 0) (ofR (R.ofQ 0))) (N : Nat) (a b : Int) :
    Eqv (F a b) (shD F N a b + shT F N a b) := by
  have hs := sq_add_nonneg a b
  by_cases hz : a * a + b * b = 0
  · obtain ⟨rfl, rfl⟩ := sq_add_zero hz
    refine eqv_trans h0 (eqv_symm (eqv_trans (add_respects (eqv_trans (mul_respects (ifc_neg ?_) (eqv_refl _))
      (zmul_c _)) (eqv_trans (mul_respects (ifc_neg ?_) (eqv_refl _)) (zmul_c _))) (eqv_symm (Cx.add_zero' _))))
    · intro ⟨h1, _⟩; omega
    · intro h1; omega
  · by_cases ht : (N : Int) + 1 < a * a + b * b
    · refine eqv_symm (eqv_trans (add_respects (eqv_trans (mul_respects (ifc_neg ?_) (eqv_refl _)) (zmul_c _))
        (eqv_trans (mul_respects (ifc_pos ht) (eqv_refl _)) (one_mul_eqv' _))) (zero_add' _))
      intro ⟨_, h2⟩; omega
    · refine eqv_symm (eqv_trans (add_respects (eqv_trans (mul_respects (ifc_pos ⟨by omega, by omega⟩)
        (eqv_refl _)) (one_mul_eqv' _)) (eqv_trans (mul_respects (ifc_neg ht) (eqv_refl _)) (zmul_c _)))
        (eqv_symm (Cx.add_zero' _)))

theorem toNat_ge {s : Int} {N : Nat} (h : (N : Int) + 1 < s) : N + 1 ≤ s.toNat := by omega

/-- **The outside is small**: `‖Σ Σ [N(α) > N + 1] F‖ ≤ 16 K/(N + 2)`. -/
theorem shT_bd {F : Int → Int → Cx} {K : Nat} (hT : TDom F K) (N : Nat) :
    R.Le (norm (bzz (shT F N) (pd_le (tdom_pd hT) fun _ _ => ifc_mul_le _ _)))
      (R.ofQ (mq 16 * (mq K * invSucc (N + 1)))) := by
  refine bzz_norm _ (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) fun a b => ?_
  by_cases ht : (N : Int) + 1 < a * a + b * b
  · exact R.le_trans (ifc_mul_le _ _) (R.le_trans (hT a b) (R.mul_le_mul_nonneg
      (R.ofQ_le (qK_inv_anti K (toNat_ge ht))) (R.mul_nonneg (R.rpow_nonneg _ _) (R.rpow_nonneg _ _))))
  · exact R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (mul_respects (ifc_neg ht) (eqv_refl _)) (zmul_c _))))
      (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
        (R.mul_nonneg (R.rpow_nonneg _ _) (R.rpow_nonneg _ _)))

theorem shell_alg (D T X : Cx) (h : Eqv X (D + T)) : Eqv (D + -X) (-T) := by
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects h)) ?_
  exact CE.eqv [D, T] (e1 := .add (.var 0) (.neg (.add (.var 0) (.var 1)))) (e2 := .neg (.var 1))
    (fun v => by cering) (fun v => by cering)

theorem shell_q {K k N : Nat} (h : 16 * K * (k + 1) ≤ N) :
    Q.Le (mq 16 * (mq K * invSucc (N + 1))) (ofInt ((1 : Nat) : Int) * invSucc k) := by
  unfold Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den]
  have key : ((16 * K * (k + 1) : Nat) : Int) ≤ ((N + 2 : Nat) : Int) := Int.ofNat_le.2 (by omega)
  push_cast at key ⊢
  iring_nf at key ⊢
  generalize (K : Int) * (k : Int) = P at *
  omega

/-- **Shell rearrangement**: `Σ_a Σ_b F(a, b) = Σ_{m ≥ 0} Σ_a Σ_b [a² + b² = m + 1] F(a, b)` for a tail-dominated
`F` with `F(0, 0) = 0`. -/
theorem shell_sum {F : Int → Int → Cx} {K : Nat} (hT : TDom F K) (h0 : Eqv (F 0 0) (ofR (R.ofQ 0)))
    {K' j' : Nat} (hS : DBound (shS hT) K' j') :
    Eqv (bzz F (tdom_pd hT)) (dLim (shS hT) hS) := by
  refine eqv_symm (dLim_eqv_of hS (C := 1) (fun k => 16 * K * (k + 1)) fun k N hN => ?_)
  have hD := shS_tel hT N
  have hsplit : Eqv (bzz F (tdom_pd hT)) (bzz (shD F N) (pd_le (tdom_pd hT) fun _ _ => ifc_mul_le _ _) +
      bzz (shT F N) (pd_le (tdom_pd hT) fun _ _ => ifc_mul_le _ _)) :=
    eqv_trans (bzz_congr (tdom_pd hT) (pd_of_eqv (tdom_pd hT) fun a b => eqv_symm (sh_split_pt h0 N a b))
      (sh_split_pt h0 N)) (bzz_add _ _ _)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects hD (eqv_refl _)) (shell_alg _ _ _ hsplit)))
    (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (shT_bd hT N) (R.ofQ_le (shell_q hN))))

end Cx

end TDLean.Constructive
