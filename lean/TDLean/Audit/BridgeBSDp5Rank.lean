import TDLean.Audit.BridgeBSDp5Height
import TDLean.Audit.BridgeBSDp5Count

/-!
# `E_p : y² = x³ − p²x`, `p ≡ 5 (mod 8)`: Mordell–Weil and `rank E_p(ℚ) = 1` given a point (classical)

* **`fg`**: `E_p(ℚ)` is finitely generated (weak Mordell–Weil `cover` plus height descent:
  `R + c = 2Q`, translate `Q` by 2-torsion so that `p ∤ a(Q)`, then
  `H(Q)⁴ ≤ 4 H(2Q) ≤ 4 K H(R)²` forces `H(Q) < H(R)` once `H(R) > 4K`; finitely many points of
  height `≤ 4K`);
* `T_sub_ne_dbl`: distinct 2-torsion points do not differ by a double;
* **`rank_le_one`**: `rank E_p(ℚ) ≤ 1` (structure theorem, `|E/2E| ≤ 8`, `E[2] ≅ (ℤ/2)²`);
* **`not_torsion`**: a point with `y ≠ 0` has infinite order (heights strictly increase along
  doubling once `p ∤ a`);
* **`rank_eq_one`**: `rank E_p(ℚ) = 1` given one rational point with `y ≠ 0`.

Uniform in the prime `p ≡ 5 (mod 8)`. Classical.
-/

namespace TDLean.Audit.BridgeBSDp5

open WeierstrassCurve WeierstrassCurve.Affine
open TDLean.Millennium.BSD.CF800 (Tr800 Eqv800 XE800 ht800 eG800)
open TDLean.Millennium.BSD.CFp5
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

variable {p : ℕ}

theorem H_zero : H (0 : Pt p) = 1 := rfl

theorem mem_of_x_eq {x y x₂ y₂ : ℚ} (h : (Ep p).toAffine.Nonsingular x y)
    (h₂ : (Ep p).toAffine.Nonsingular x₂ y₂) (hxx : x = x₂) (A : AddSubgroup (Pt p))
    (hA : Point.some x₂ y₂ h₂ ∈ A) : Point.some x y h ∈ A := by
  have ey : y ^ 2 = y₂ ^ 2 := by rw [eqn_of_ns h, eqn_of_ns h₂, hxx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ey with ey | ey
  · rw [some_eq h h₂ hxx ey]; exact hA
  · have : Point.some x y h = -Point.some x₂ y₂ h₂ := by
      rw [Point.neg_some]; exact some_eq _ _ hxx (by rw [ey]; simp [Ep])
    rw [this]; exact neg_mem hA

/-- **Mordell–Weil for `E_p`, `p ≡ 5 (mod 8)`.** -/
theorem fg (hp : IsPrime p) (h8 : p % 8 = 5) : AddGroup.FG (Pt p) := by
  classical
  have hp0 : 0 < p := by have := hp.1; omega
  have hp1 : 1 ≤ p := hp0
  have hodd : p % 2 = 1 := by omega
  obtain ⟨S, hS⟩ := cover hp h8
  let c : ℕ → Bool → Pt p := fun k ε => T hp0 k + (if ε then S else 0)
  let K : ℕ := 1 + ∑ k ∈ Finset.range 4, (Kc p (c k false) + Kc p (c k true))
  have hK : ∀ k < 4, ∀ ε, Kc p (c k ε) ≤ K := by
    intro k hk ε
    have := Finset.single_le_sum (f := fun k => Kc p (c k false) + Kc p (c k true))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
    cases ε <;> simp only [K] at this ⊢ <;> omega
  have hK1 : 1 ≤ K := by simp only [K]; omega
  let G : Set (Pt p) := {R | H R ≤ 4 * K} ∪ Set.range (fun kε : Fin 4 × Bool => c kε.1 kε.2)
  have hG : G.Finite := (finite_H_le _).union (Set.finite_range _)
  have mem_c : ∀ k < 4, ∀ ε, c k ε ∈ AddSubgroup.closure G := fun k hk ε =>
    AddSubgroup.subset_closure (Or.inr ⟨(⟨k, hk⟩, ε), rfl⟩)
  have key : ∀ n, ∀ R : Pt p, H R ≤ n → R ∈ AddSubgroup.closure G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro R hRn
    by_cases hR : H R ≤ 4 * K
    · exact AddSubgroup.subset_closure (Or.inl hR)
    push_neg at hR
    have hH2 : 4 * K < H R ^ 2 := lt_of_lt_of_le hR (Nat.le_self_pow two_ne_zero _)
    obtain ⟨k, hk, ε, Q, hQ⟩ := hS R
    have hQ' : R + c k ε = Q + Q := by rw [← hQ]; simp only [c]; abel
    have hRe : R = Q + Q - c k ε := by rw [← hQ']; abel
    cases R with
    | zero => exact absurd hR (by rw [show H (Point.zero : Pt p) = 1 from rfl]; omega)
    | @some x y h =>
    have hbound : Point.some x y h ∈ AddSubgroup.closure G ∨ ∀ x₃ y₃ h₃,
        Point.some x y h + c k ε = Point.some x₃ y₃ h₃ →
          H (Point.some x₃ y₃ h₃) ≤ K * H (Point.some x y h) ^ 2 := by
      have hKC := hK k hk ε
      have hCm := mem_c k hk ε
      generalize c k ε = C at hKC hCm
      cases C with
      | zero =>
        right; intro x₃ y₃ h₃ e
        have e' : Point.some x y h = Point.some x₃ y₃ h₃ := by rw [← e]; rfl
        rw [← e']
        calc H (Point.some x y h) ≤ H (Point.some x y h) ^ 2 := Nat.le_self_pow two_ne_zero _
          _ ≤ K * H (Point.some x y h) ^ 2 := Nat.le_mul_of_pos_left _ hK1
      | @some x₂ y₂ h₂ =>
        by_cases hxx : x = x₂
        · left; exact mem_of_x_eq h h₂ hxx _ hCm
        · right; intro x₃ y₃ h₃ e
          exact (add_H hp1 h h₂ h₃ hxx e).trans (Nat.mul_le_mul_right _ hKC)
    rcases hbound with hmem | hbound
    · exact hmem
    rw [hRe]
    refine sub_mem ?_ (mem_c k hk ε)
    cases Q with
    | zero => exact zero_mem _
    | @some xq yq hq =>
    by_cases hyq : yq = 0
    · rw [(two_tors_iff hq).mpr hyq]; exact zero_mem _
    obtain ⟨j, hj, x'', y'', h'', e'', hpa⟩ := good_translate hp hodd hq hyq
    have hy'' := y_ne_of_pa hp0 h'' hpa
    obtain ⟨y₃, h₃, e₃⟩ := dbl_x h'' hy''
    have hQQ : Point.some xq yq hq + Point.some xq yq hq =
        Point.some x'' y'' h'' + Point.some x'' y'' h'' := by
      rw [← e'']
      rw [show Point.some xq yq hq + T hp0 j + (Point.some xq yq hq + T hp0 j) =
        Point.some xq yq hq + Point.some xq yq hq + (T hp0 j + T hp0 j) by abel, T_tors, add_zero]
    have hd := dbl_H hp hodd h'' hy'' hpa h₃ e₃
    have hb := hbound _ _ h₃ (hQ'.trans (hQQ.trans e₃))
    have hlt := dropP hH2 hd.1 hb
    have hmem := ih _ (lt_of_lt_of_le hlt hRn) _ le_rfl
    rw [hQQ]; exact add_mem hmem hmem
  refine ⟨⟨hG.toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  intro R _
  exact key _ R le_rfl

theorem T_ne (hp : 0 < p) {i j : ℕ} (hi : i < 4) (hj : j < 4) (hij : i ≠ j) :
    T hp i ≠ T hp j := by
  have hP : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hP2 : (p : ℚ) ≠ -p := by
    intro h; apply hP; linear_combination h / 2
  interval_cases i <;> interval_cases j <;> simp_all [T, eq_comm]

/-- **Distinct 2-torsion points do not differ by a double.** -/
theorem T_sub_ne_dbl (hp : IsPrime p) (hp0 : 0 < p) :
    ∀ i j, i < 4 → j < 4 → i ≠ j → ∀ c : Pt p, T hp0 i - T hp0 j ≠ c + c := by
  intro i j hi hj hij c hc
  have hP : (p : ℚ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hD0 : T hp0 i - T hp0 j ≠ 0 := fun h0 => T_ne hp0 hi hj hij (sub_eq_zero.mp h0)
  have hDD : (T hp0 i - T hp0 j) + (T hp0 i - T hp0 j) = 0 := by
    rw [show (T hp0 i - T hp0 j) + (T hp0 i - T hp0 j) =
      (T hp0 i + T hp0 i) - (T hp0 j + T hp0 j) by abel, T_tors, T_tors, sub_zero]
  generalize T hp0 i - T hp0 j = D at hc hD0 hDD
  cases D with
  | zero => exact hD0 rfl
  | @some x yD hD =>
  have hy0 := (two_tors_iff hD).mp hDD
  subst hy0
  have e := eqn_of_ns hD
  cases c with
  | zero => exact Point.some_ne_zero hD hc
  | @some xc yc hcc =>
  by_cases hyc : yc = 0
  · rw [(two_tors_iff hcc).mpr hyc] at hc; exact Point.some_ne_zero hD hc
  obtain ⟨y₃, h₃, e₃⟩ := dbl_x hcc hyc
  have hx := (some_x_eq (hc.trans e₃)).1
  set r := (xc ^ 2 + (p : ℚ) ^ 2) / (2 * yc)
  have hr : r ^ 2 = x := by
    rw [hx, div_pow, mul_pow]; ring
  have : x * (x - p) * (x + p) = 0 := by linear_combination -e
  rcases mul_eq_zero.mp this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h1 | h1
    · have h0 : (xc ^ 2 + (p : ℚ) ^ 2) = 0 := by
        have : r = 0 := by rw [h1] at hr; exact pow_eq_zero_iff two_ne_zero |>.mp hr
        rcases div_eq_zero_iff.mp this with h2 | h2
        · exact h2
        · exact absurd (by linear_combination h2 / 2) hyc
      have : (0 : ℚ) < (p : ℚ) ^ 2 := by positivity
      nlinarith [sq_nonneg xc]
    · exact p_not_sq hp r (by rw [hr]; linear_combination h1)
  · exact negp_not_sq hp0 r (by rw [hr]; linear_combination h1)

/-- **`rank E_p(ℚ) ≤ 1`** for primes `p ≡ 5 (mod 8)`. -/
theorem rank_le_one (hp : IsPrime p) (h8 : p % 8 = 5) :
    Module.rank ℤ (Pt p) ≤ 1 := by
  have hp0 : 0 < p := by have := hp.1; omega
  haveI := fg hp h8
  obtain ⟨S, hS⟩ := cover hp h8
  exact rank_le_one_of_cover S (T hp0) (T_tors hp0) (T_sub_ne_dbl hp hp0) hS

theorem H_ge_two (hp : 2 ≤ p) {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y)
    (hpa : ¬ (p : ℤ) ∣ (tr (Point.some x y h)).a) : 2 ≤ H (Point.some x y h) := by
  obtain ⟨ht, -⟩ := tr_spec h
  set t := tr (Point.some x y h)
  by_contra hlt
  push_neg at hlt
  have hH : max t.a.natAbs (t.d.natAbs ^ 2) ≤ 1 := by
    have : H (Point.some x y h) = ht800 t := rfl
    unfold ht800 at this; omega
  have ha1 : t.a.natAbs ≤ 1 := le_trans (le_max_left _ _) hH
  have hd1 : t.d.natAbs ^ 2 ≤ 1 := le_trans (le_max_right _ _) hH
  have hdpos := ht.2.1
  have hd : t.d = 1 := by
    have : t.d.natAbs ≤ 1 := by nlinarith
    omega
  have ha0 : t.a ≠ 0 := fun h0 => hpa (by rw [h0]; exact dvd_zero _)
  have hb := ht.1.1
  rw [hd] at hb
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
  have hn1 : t.a.natAbs = 1 := by
    have : t.a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
    omega
  rcases Int.natAbs_eq_iff.mp hn1 with ha | ha <;> rw [ha] at hb <;> push_cast at hb
  · nlinarith [sq_nonneg t.b]
  · -- `b² = p² − 1`
    have hb' : t.b ^ 2 = (p : ℤ) ^ 2 - 1 := by linear_combination hb
    rcases le_or_gt |t.b| ((p : ℤ) - 1) with hl | hl
    · have : t.b ^ 2 ≤ ((p : ℤ) - 1) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hl 2
      nlinarith
    · have : (p : ℤ) ^ 2 ≤ t.b ^ 2 := by
        have hl' : (p : ℤ) ≤ |t.b| := by omega
        rw [← sq_abs t.b]; exact pow_le_pow_left₀ (by omega) hl' 2
      nlinarith

/-- **A point with `y ≠ 0` has infinite order.** -/
theorem not_torsion (hp : IsPrime p) (h8 : p % 8 = 5) {x y : ℚ}
    (h : (Ep p).toAffine.Nonsingular x y) (hy : y ≠ 0) {n : ℕ} (hn : 0 < n) :
    n • Point.some x y h ≠ 0 := by
  classical
  have hp0 : 0 < p := by have := hp.1; omega
  have hodd : p % 2 = 1 := by omega
  obtain ⟨j, -, x'', y'', h'', e'', hpa⟩ := good_translate hp hodd h hy
  set P := Point.some x'' y'' h''
  let f : ℕ → Pt p := fun m => (2 ^ m : ℕ) • P
  have hf : ∀ m, ∃ x' y' h', f m = Point.some x' y' h' ∧
      ¬ (p : ℤ) ∣ (tr (Point.some x' y' h')).a := by
    intro m
    induction m with
    | zero => exact ⟨x'', y'', h'', by simp [f, P], hpa⟩
    | succ m ih =>
      obtain ⟨x', y', h', e', hpa'⟩ := ih
      have hy' := y_ne_of_pa hp0 h' hpa'
      obtain ⟨y₃, h₃, e₃⟩ := dbl_x h' hy'
      refine ⟨_, y₃, h₃, ?_, (dbl_H hp hodd h' hy' hpa' h₃ e₃).2⟩
      rw [← e₃, ← e']
      simp only [f, pow_succ, mul_two, add_smul]
  have hmono : StrictMono (fun m => H (f m)) := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    obtain ⟨x', y', h', e', hpa'⟩ := hf m
    have hy' := y_ne_of_pa hp0 h' hpa'
    obtain ⟨y₃, h₃, e₃⟩ := dbl_x h' hy'
    have hfm : f (m + 1) = Point.some _ y₃ h₃ := by
      rw [← e₃, ← e']; simp only [f, pow_succ, mul_two, add_smul]
    show H (f m) < H (f (m + 1))
    rw [hfm, e']
    have h4 := (dbl_H hp hodd h' hy' hpa' h₃ e₃).1
    have h2 := H_ge_two hp.1 h' hpa'
    generalize H (Point.some x' y' h') = a at h4 h2
    generalize H (Point.some _ y₃ h₃) = b at h4
    nlinarith [pow_le_pow_left₀ (Nat.zero_le _) h2 3]
  intro h0
  have hP0 : (2 * n) • P = 0 := by
    have : P = Point.some x y h + T hp0 j := e''.symm
    rw [this, nsmul_add, mul_nsmul', h0, nsmul_zero, zero_add, mul_nsmul, two_nsmul, T_tors,
      nsmul_zero]
  have hfin : (Set.range f).Finite := by
    refine ((Finset.range (2 * n)).finite_toSet.image (fun r => r • P)).subset ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨2 ^ m % (2 * n), Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    simp only [f]
    conv_rhs => rw [← Nat.mod_add_div (2 ^ m) (2 * n)]
    rw [add_nsmul, mul_nsmul, hP0, nsmul_zero, add_zero]
  exact (Set.infinite_range_of_injective
    (fun a b hab => hmono.injective (by simp only [hab]))).elim hfin

/-- **`rank E_p(ℚ) = 1`** for a prime `p ≡ 5 (mod 8)`, given one rational point with `y ≠ 0`. -/
theorem rank_eq_one (hp : IsPrime p) (h8 : p % 8 = 5) {x y : ℚ}
    (h : (Ep p).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    Module.rank ℤ (Ep p).toAffine.Point = 1 := by
  refine le_antisymm (rank_le_one hp h8) ?_
  have li : LinearIndependent ℤ (fun _ : Unit => Point.some x y h) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    simp only [Finset.univ_unique, Finset.sum_singleton] at hg
    by_contra hne
    have hn : 0 < (g default).natAbs := Int.natAbs_pos.mpr hne
    apply not_torsion hp h8 h hy hn
    rcases Int.natAbs_eq (g default) with he | he
    · rw [← natCast_zsmul, ← he]; exact hg
    · rw [← natCast_zsmul, show ((g default).natAbs : ℤ) = -g default by omega, neg_smul, hg,
        neg_zero]
  have := li.cardinal_le_rank
  simpa using this

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.rank_eq_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.rank_eq_one
