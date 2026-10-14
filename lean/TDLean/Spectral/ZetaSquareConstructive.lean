/-
  TDLean.Spectral.ZetaSquareConstructive

  ORACLE: spectral-theory/ZetaSquareConstructive.v

  WHAT IS PROVED. `∑_{n≤N} τ(n)/n² → ζ(2)²`, where `τ(n)` is the number of divisors and
  `ζ(2)` is `ZetaConstructive.zeta2c = ∑ 1/(k+1)²`. The hyperbola argument is done over `ℚ`
  with lists:
  * weights `qw a = 1/a²`, `qwp (a, b) = qw a · qw b`, multiplicative (`qw_mul`);
  * a finite-sum toolkit over `qsum` (`qsum_prodsep`, `qsum_perm`, `qsum_const`,
    `qsum_remove_w`, `qsum_incl_le_w`: a duplicate-free sublist-by-membership has smaller
    weighted sum), `remove_nodup_p`, `NoDup_flat_map_disjoint`;
  * `SMQ M = ∑_{a=1}^{M} 1/a²`, `SMQ (N+1) = zpartQ N`, `0 ≤ SMQ ≤ 2`, `SMQ → ζ(2)` (`SMQ_cv`);
  * the box `boxQ M = ∑_{a,b ≤ M} qwp(a,b) = SMQ(M)²` (`box_sq`), the hyperbola region
    `pairboxQ N = {(a, b) ∈ [1,N]² : ab ≤ N}` with `SpartQ N` its weighted sum, squeezed:
    `boxQ(⌊√N⌋) ≤ SpartQ N ≤ boxQ N` (`box_lower`, `Spart_le_box`);
  * `pairboxQ N` is a permutation of `⋃_{n ≤ N} {(d, n/d) : d ∣ n}` (`pairbox_perm`), whence
    `SpartQ N = DpartQ N = ∑_{n=1}^{N} τ(n)/n²` (`Spart_eq_Dpart`, via `divpairs_sum`);
  * the convergence assembly (`boxQ_cv`, `boxQ_sqrt_cv`, `SpartQ_cv`,
    `zeta_two_sq_tau_constructive`, `zeta_square_constructive`).
  All 28 Rocq results and the definitions are ported.

  AXIOM ASYMMETRY (LEDGER.md §2, recorded honestly). In Rocq the limit `zeta2c` is a
  constructive real (`CReal`), `cvQ` is convergence in `CReal`, and `Print Assumptions
  zeta_square_constructive` is "Closed under the global context". **The Rocq result is
  strictly stronger on axioms than anything here.** In Lean `CReal ↦ ℝ` (mathlib's Cauchy
  reals), `cvQ` is wave 4's `CRealCv.cvQ` (`= Tendsto` of the casts, `cvQ_iff_tendsto`), and
  every result — including the purely rational/list ones, through mathlib's list and order API
  — reports `[propext, Classical.choice, Quot.sound]`. What the Lean port adds is not axiom
  strength but the identification with mathlib's objects below.

  TRANSCRIPTION. `Q` ↦ `ℚ` (setoid `==` ↦ `=`); `qN k` ↦ `(k : ℚ)`; `seq 1 M` ↦
  `List.range' 1 M`; `list_prod` ↦ `×ˢ` (`List.product`, same order); `filter (… <=? N)` ↦
  `filter (decide (… ≤ N))`; `Permutation` ↦ `List.Perm`; `NoDup` ↦ `List.Nodup`; `incl` ↦ `⊆`;
  `flat_map` ↦ `List.flatMap`; Rocq's `remove eq_dec x l` (delete every `x`) ↦ `remove x l :=
  l.filter (· ≠ x)`; `divisors`, `in_divisors` are wave 1/8's `Totient.divisors`,
  `JacobiRHS.in_divisors`; `pnat_eq_dec` is the derived `DecidableEq (ℕ × ℕ)`; `CReal` ↦ `ℝ`.

  MATHLIB / REPOSITORY IDENTIFICATIONS.
  * `taun n = σ₀(n) = #(Nat.divisors n)` (`taun_eq_sigma`, mathlib's `ArithmeticFunction.sigma 0`).
  * `DpartQ N`, cast to `ℝ`, is `∑_{i<N} σ₀(i+1)/(i+1)²` (`DpartQ_cast`), so the theorem is
    `HasSum (fun i => σ₀(i+1)/(i+1)²) (ζ(2)²)` (`hasSum_sigma_zero_div_sq`), with
    `ζ(2) = zeta2c = Re (TDLean.Zeta.zetaSeries 2)` (`ZetaConstructive.zeta2c_eq_zetaSeries`;
    the value `π²/6` is not used or proved). This is the Dirichlet-series identity
    `ζ(s)² = ∑ σ₀(n) n^{−s}` at `s = 2`.

  FINDINGS. All true as stated; nothing vacuous. `SMQ_le2`'s bound is used in Rocq only to
  feed `cvQ_sq`, whose bound hypothesis is unnecessary over `ℝ` (`CRealCv.cvQ_sq_general`).
  Nothing about zeros of ζ.
-/
import TDLean.Spectral.ZetaConstructive
import TDLean.Spectral.Totient
import TDLean.Spectral.JacobiRHS
import TDLean.Spectral.R2Count
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace TDLean.Spectral.ZetaSquareConstructive

open Filter Topology TDLean.Spectral.PrimonGas TDLean.Spectral.CRealCv
  TDLean.Spectral.ZetaConstructive TDLean.Spectral.Totient

/-! ## ℚ weights -/

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : qw. `1/a²`. -/
def qw (a : ℕ) : ℚ := (qN a * qN a)⁻¹

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : qwp. `qw a · qw b`. -/
def qwp (ab : ℕ × ℕ) : ℚ := qw ab.1 * qw ab.2

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : taun. The number of divisors. -/
def taun (n : ℕ) : ℕ := (divisors n).length

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : qN_nonneg. -/
theorem qN_nonneg (a : ℕ) : 0 ≤ qN a := by unfold qN; positivity

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : qw_nonneg. -/
theorem qw_nonneg (a : ℕ) : 0 ≤ qw a := by unfold qw qN; positivity

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : qwp_nonneg. -/
theorem qwp_nonneg (ab : ℕ × ℕ) : 0 ≤ qwp ab := mul_nonneg (qw_nonneg _) (qw_nonneg _)

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : qw_mul. -/
theorem qw_mul (a b : ℕ) : qw (a * b) = qw a * qw b := by
  simp only [qw, qN, Nat.cast_mul]; rw [← mul_inv]; ring_nf

/-! ## ℚ finite-sum toolkit -/

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : qsum_prodsep. -/
theorem qsum_prodsep {A B : Type*} (f : A → ℚ) (g : B → ℚ) (l1 : List A) (l2 : List B) :
    qsum ((l1 ×ˢ l2).map fun ab => f ab.1 * g ab.2) = qsum (l1.map f) * qsum (l2.map g) := by
  induction l1 with
  | nil => simp [qsum]
  | cons a l1 ih =>
    rw [List.product_cons, List.map_append, qsum_app, ih, List.map_map]
    simp only [Function.comp_def]
    rw [qsum_map_scale_l (f a) g l2]
    simp only [List.map_cons, qsum]; ring

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : qsum_perm. -/
theorem qsum_perm (l l' : List ℚ) (H : l.Perm l') : qsum l = qsum l' := by
  rw [qsum_eq_sum, qsum_eq_sum]; exact H.sum_eq

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : qsum_const. -/
theorem qsum_const {A : Type*} (h : A → ℚ) (l : List A) (c : ℚ) (H : ∀ x ∈ l, h x = c) :
    qsum (l.map h) = qN l.length * c := by
  induction l with
  | nil => simp [qsum, qN]
  | cons a l ih =>
    rw [List.map_cons, qsum, H a (by simp), ih fun x hx => H x (by simp [hx]),
      List.length_cons, qN_succ]; ring

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : pnat_eq_dec. -/
instance pnat_eq_dec : DecidableEq (ℕ × ℕ) := inferInstance

/-- Rocq's `remove eq_dec x l`: delete every occurrence of `x`. -/
def remove (x : ℕ × ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.filter fun y => y != x

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : remove_nodup_p. -/
theorem remove_nodup_p (x : ℕ × ℕ) (l : List (ℕ × ℕ)) (H : l.Nodup) : (remove x l).Nodup :=
  H.filter _

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : qsum_remove_w. -/
theorem qsum_remove_w (r : ℕ × ℕ) (l : List (ℕ × ℕ)) (hin : r ∈ l) (hnd : l.Nodup) :
    qsum (l.map qwp) = qwp r + qsum ((remove r l).map qwp) := by
  have hp : l.Perm (r :: remove r l) := by
    have := List.perm_cons_erase hin
    rwa [hnd.erase_eq_filter] at this
  rw [qsum_perm _ _ (hp.map qwp), List.map_cons, qsum]

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : qsum_incl_le_w.
A duplicate-free list contained in `Rs` has weighted sum at most that of `Rs`. -/
theorem qsum_incl_le_w (Rs L : List (ℕ × ℕ)) (hnd : L.Nodup) (hincl : L ⊆ Rs) :
    qsum (L.map qwp) ≤ qsum (Rs.map qwp) := by
  obtain ⟨l', hperm, hsub⟩ := List.subperm_of_subset hnd hincl
  rw [← qsum_perm _ _ (hperm.map qwp), qsum_eq_sum, qsum_eq_sum]
  exact (hsub.map qwp).sum_le_sum
    (by simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact qwp_nonneg x)

/-! ## The 1-D partial sums `SMQ` -/

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : SMQ. `∑_{a=1}^{M} 1/a²`. -/
def SMQ (M : ℕ) : ℚ := qsum ((List.range' 1 M).map qw)

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : SMQ_S. -/
theorem SMQ_S (M : ℕ) : SMQ (M + 1) = SMQ M + qw (M + 1) := by
  rw [SMQ, SMQ, List.range'_concat, List.map_append, qsum_app]
  simp [qsum, add_comm]

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : SMQ_eq_zpartQ. -/
theorem SMQ_eq_zpartQ (N : ℕ) : SMQ (N + 1) = zpartQ N := by
  induction N with
  | zero => simp [SMQ, zpartQ, qsum, qw, qterm]
  | succ N ih => rw [SMQ_S, ih, zpartQ_S]; rfl

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : SMQ_nonneg. -/
theorem SMQ_nonneg (M : ℕ) : 0 ≤ SMQ M := by
  rw [SMQ, qsum_eq_sum]
  exact List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact qw_nonneg x)

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : zpartQ_le2. -/
theorem zpartQ_le2 (N : ℕ) : zpartQ N ≤ 2 := by
  have H := zpartQ_tail 0 N (Nat.zero_le N)
  have hz0 : zpartQ 0 = 1 := by simp [zpartQ, qsum, qterm, qN]
  have hinv0 : inv_np 0 = 1 := by simp [inv_np, qN]
  linarith

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : SMQ_le2. -/
theorem SMQ_le2 (M : ℕ) : |SMQ M| ≤ 2 := by
  rw [abs_of_nonneg (SMQ_nonneg M)]
  rcases M with _ | M
  · simp [SMQ, qsum]
  · rw [SMQ_eq_zpartQ]; exact zpartQ_le2 M

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : SMQ_cv. `SMQ → ζ(2)`. -/
theorem SMQ_cv : cvQ SMQ zeta2c := by
  refine cvQ_eventually_eq SMQ (fun M => zpartQ (M - 1)) zeta2c 1 ?_ ?_
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; exact SMQ_eq_zpartQ m
  · exact cvQ_reindex zpartQ zeta2c (fun M => M - 1) zeta2c_cv fun m => ⟨m + 1, fun n hn => by
      change m ≤ n - 1; omega⟩

/-! ## Hyperbola pieces over ℚ -/

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : boxQ. `∑_{a,b ≤ M} qwp(a,b)`. -/
def boxQ (M : ℕ) : ℚ := qsum ((List.range' 1 M ×ˢ List.range' 1 M).map qwp)

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : pairboxQ.
`{(a, b) ∈ [1,N]² : ab ≤ N}`. -/
def pairboxQ (N : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 N ×ˢ List.range' 1 N).filter fun ab => decide (ab.1 * ab.2 ≤ N)

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : SpartQ. -/
def SpartQ (N : ℕ) : ℚ := qsum ((pairboxQ N).map qwp)

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : DpartQ. `∑_{n=1}^{N} τ(n)/n²`. -/
def DpartQ (N : ℕ) : ℚ := qsum ((List.range' 1 N).map fun n => qN (taun n) * qw n)

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : divpairs. `[(d, n/d) : d ∣ n]`. -/
def divpairs (n : ℕ) : List (ℕ × ℕ) := (divisors n).map fun d => (d, n / d)

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : box_sq. -/
theorem box_sq (M : ℕ) : boxQ M = SMQ M * SMQ M := qsum_prodsep qw qw _ _

theorem mem_range'_one {a N : ℕ} : a ∈ List.range' 1 N ↔ 1 ≤ a ∧ a ≤ N := by
  rw [List.mem_range'_1]; omega

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : box_lower. -/
theorem box_lower (N : ℕ) : boxQ (Nat.sqrt N) ≤ SpartQ N := by
  refine qsum_incl_le_w _ _ ((List.nodup_range' ..).product (List.nodup_range' ..)) ?_
  rintro ⟨a, b⟩ hab
  rw [List.mem_product, mem_range'_one, mem_range'_one] at hab
  have hs := Nat.sqrt_le_self N
  have hsq := Nat.sqrt_le N
  simp only [pairboxQ, List.mem_filter, List.mem_product, mem_range'_one]
  refine ⟨⟨⟨hab.1.1, by omega⟩, ⟨hab.2.1, by omega⟩⟩, decide_eq_true ?_⟩
  exact (Nat.mul_le_mul hab.1.2 hab.2.2).trans hsq

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : Spart_le_box. -/
theorem Spart_le_box (N : ℕ) : SpartQ N ≤ boxQ N :=
  qsum_incl_le_w _ _ (((List.nodup_range' ..).product (List.nodup_range' ..)).filter _)
    fun _ h => (List.mem_filter.1 h).1

/-! ## The τ bridge over ℚ -/

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : divpairs_sum. -/
theorem divpairs_sum (n : ℕ) : qsum ((divpairs n).map qwp) = qN (taun n) * qw n := by
  rw [divpairs, List.map_map]
  refine qsum_const _ _ _ fun d hd => ?_
  obtain ⟨hdn, hn⟩ := mem_divisors.1 hd
  simp only [Function.comp, qwp]
  rw [← qw_mul, Nat.mul_div_cancel' hdn]

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : NoDup_flat_map_disjoint. -/
theorem NoDup_flat_map_disjoint {A B : Type*} (f : A → List B) (l : List A) (hnd : l.Nodup)
    (hnda : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a1 a2 x, a1 ∈ l → a2 ∈ l → x ∈ f a1 → x ∈ f a2 → a1 = a2) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hnda, hnd.pairwise_of_forall_ne fun a ha b hb hab => ?_⟩
  change List.Disjoint (f a) (f b)
  rw [List.disjoint_left]
  exact fun x hxa hxb => hab (hdisj a b x ha hb hxa hxb)

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : pairbox_perm. -/
theorem pairbox_perm (N : ℕ) : (pairboxQ N).Perm ((List.range' 1 N).flatMap divpairs) := by
  refine (List.perm_ext_iff_of_nodup
    (((List.nodup_range' ..).product (List.nodup_range' ..)).filter _) ?_).2 ?_
  · refine NoDup_flat_map_disjoint _ _ (List.nodup_range' ..) (fun n _ => ?_) ?_
    · exact NoDup_map_inj _ _ (fun x y _ _ h => (Prod.mk.inj h).1) (divisors_nodup n)
    · intro n1 n2 x _ _ h1 h2
      simp only [divpairs, List.mem_map] at h1 h2
      obtain ⟨d1, hd1, rfl⟩ := h1
      obtain ⟨d2, hd2, he⟩ := h2
      obtain ⟨e1, e2⟩ := Prod.mk.inj he
      subst e1
      rw [← Nat.mul_div_cancel' (mem_divisors.1 hd1).1,
        ← Nat.mul_div_cancel' (mem_divisors.1 hd2).1,
        e2]
  · rintro ⟨a, b⟩
    simp only [List.mem_filter, List.mem_product, mem_range'_one, decide_eq_true_iff,
      List.mem_flatMap]
    constructor
    · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hab⟩
      refine ⟨a * b, ⟨Nat.mul_pos ha1 hb1, hab⟩, ?_⟩
      simp only [divpairs, List.mem_map]
      refine ⟨a, mem_divisors.2 ⟨dvd_mul_right a b, (Nat.mul_pos ha1 hb1).ne'⟩, ?_⟩
      rw [Nat.mul_div_cancel_left b (by omega)]
    · rintro ⟨n, hn, hab⟩
      simp only [divpairs, List.mem_map] at hab
      obtain ⟨d, hd, he⟩ := hab
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨⟨c, rfl⟩, hn0⟩ := mem_divisors.1 hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => hn0 (by simp [h])
      have hc0 : 0 < c := Nat.pos_of_ne_zero fun h => hn0 (by simp [h])
      rw [Nat.mul_div_cancel_left c hd0]
      refine ⟨⟨⟨hd0, ?_⟩, ⟨hc0, ?_⟩⟩, hn.2⟩
      · exact (Nat.le_mul_of_pos_right d hc0).trans hn.2
      · exact (Nat.le_mul_of_pos_left c hd0).trans hn.2

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : Spart_eq_Dpart.
The hyperbola sum is the divisor sum: `SpartQ N = ∑_{n=1}^{N} τ(n)/n²`. -/
theorem Spart_eq_Dpart (N : ℕ) : SpartQ N = DpartQ N := by
  rw [SpartQ, DpartQ, qsum_perm _ _ ((pairbox_perm N).map qwp), qsum_map_flat_map]
  exact qsum_map_ext _ _ _ divpairs_sum

/-! ## Convergence assembly: `∑ τ(n)/n² → ζ(2)²` -/

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : boxQ_cv. -/
theorem boxQ_cv : cvQ boxQ (zeta2c * zeta2c) :=
  cvQ_eventually_eq boxQ (fun M => SMQ M * SMQ M) _ 0 (fun n _ => box_sq n)
    (cvQ_sq SMQ zeta2c SMQ_cv SMQ_le2)

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : boxQ_sqrt_cv. -/
theorem boxQ_sqrt_cv : cvQ (fun N => boxQ (Nat.sqrt N)) (zeta2c * zeta2c) :=
  cvQ_reindex boxQ _ Nat.sqrt boxQ_cv fun m => ⟨m * m, fun n hn => by
    rw [← Nat.sqrt_eq m]; exact Nat.sqrt_le_sqrt hn⟩

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : SpartQ_cv. -/
theorem SpartQ_cv : cvQ SpartQ (zeta2c * zeta2c) :=
  cvQ_squeeze _ SpartQ boxQ _ boxQ_sqrt_cv boxQ_cv box_lower Spart_le_box

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : zeta_two_sq_tau_constructive.
`∑_{n≤N} τ(n)/n² → ζ(2)²` (over ℝ here; over the constructive `CReal` in Rocq). -/
theorem zeta_two_sq_tau_constructive : cvQ DpartQ (zeta2c * zeta2c) :=
  cvQ_eventually_eq DpartQ SpartQ _ 0 (fun n _ => (Spart_eq_Dpart n).symm) SpartQ_cv

/-- ORACLE: spectral-theory/ZetaSquareConstructive.v : zeta_square_constructive. -/
theorem zeta_square_constructive :
    cvQ zpartQ zeta2c ∧ (∀ N, SpartQ N = DpartQ N) ∧ cvQ SpartQ (zeta2c * zeta2c) ∧
      cvQ DpartQ (zeta2c * zeta2c) :=
  ⟨zeta2c_cv, Spart_eq_Dpart, SpartQ_cv, zeta_two_sq_tau_constructive⟩

/-! ## Identification with mathlib's `σ₀` -/

/-- `τ(n) = σ₀(n) = #(Nat.divisors n)`. -/
theorem taun_eq_sigma (n : ℕ) : taun n = ArithmeticFunction.sigma 0 n := by
  rw [taun, ArithmeticFunction.sigma_zero_apply, ← divisors_toFinset,
    List.toFinset_card_of_nodup (divisors_nodup n)]

/-- `DpartQ N = ∑_{i<N} σ₀(i+1)/(i+1)²` in `ℝ`. -/
theorem DpartQ_cast (N : ℕ) :
    ((DpartQ N : ℚ) : ℝ) =
      ∑ i ∈ Finset.range N, (ArithmeticFunction.sigma 0 (i + 1) : ℝ) / ((i : ℝ) + 1) ^ 2 := by
  rw [DpartQ, qsum_eq_sum, List.range'_eq_map_range, List.map_map, Rat.cast_list_sum,
    List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp, qN, qw, taun_eq_sigma]
  rw [add_comm 1 i]; push_cast; ring

/-- **`∑ σ₀(n)/n² = ζ(2)²`** as an unconditional sum over `ℝ`, `ζ(2) = zeta2c`
(`= Re (TDLean.Zeta.zetaSeries 2)`). -/
theorem hasSum_sigma_zero_div_sq :
    HasSum (fun i : ℕ => (ArithmeticFunction.sigma 0 (i + 1) : ℝ) / ((i : ℝ) + 1) ^ 2)
      (zeta2c ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
  have h := (cvQ_iff_tendsto _ _).1 zeta_two_sq_tau_constructive
  rw [← sq] at h
  exact h.congr fun N => DpartQ_cast N

/-- The same with `ζ(2)` written as the repository's `TDLean.Zeta.zetaSeries 2`. -/
theorem hasSum_sigma_zero_div_sq_zetaSeries :
    HasSum (fun i : ℕ => (ArithmeticFunction.sigma 0 (i + 1) : ℝ) / ((i : ℝ) + 1) ^ 2)
      ((TDLean.Zeta.zetaSeries 2).re ^ 2) := by
  rw [← zeta2c_eq_zetaSeries]; exact hasSum_sigma_zero_div_sq

end TDLean.Spectral.ZetaSquareConstructive
