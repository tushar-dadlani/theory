/-
  TDLean.Spectral.DirichletConv

  ORACLE: spectral-theory/DirichletConv.v

  WHAT IS ACTUALLY PROVED. The Coq Dirichlet convolution of `f g : ℕ → ℤ` is the indicator
  double sum `dconv f g n = Σ_{d ∈ [1,n]} Σ_{e ∈ [1,n]} [d·e = n] f d · g e` (transcribed
  verbatim over `List.range' 1 n` with the `sumf` toolkit of `HopfGroupTensor`). The Coq file
  proves: commutativity, the divisor form `Σ_{d ∣ n} f d · g (n/d)`, the unit `ε = [n = 1]`,
  distributivity, associativity (through the symmetric triple sum `tri`), `φ ∗ 1 = id`, the
  Möbius function `mu` defined by the recurrence `Σ_{d ∣ n} mu d = [n = 1]`, `mu ∗ 1 = ε`,
  Möbius inversion and `φ = id ∗ mu`. All 30 results have counterparts below, proved.

  MATHLIB IDENTIFICATIONS (edges of the theory graph).
  * `toAF f : ArithmeticFunction ℤ` is `f` with its value at `0` replaced by `0`; then
    `dconv_eq_mul : dconv f g n = (toAF f * toAF g) n` for EVERY `n` (Dirichlet convolution
    is `*` in mathlib's `ArithmeticFunction ℤ`), and `toAF_dconv : toAF (dconv f g) =
    toAF f * toAF g`. The ring axioms (`dconv_comm`, `dconv_assoc`, `dconv_distrib_*`,
    `dconv_eps_*`) are then `mul_comm`, `mul_assoc`, `mul_add`, `mul_one`.
  * `dconv_eq_sum_divisors`: the divisor form over `Nat.divisors` (mathlib's
    `Nat.sum_divisorsAntidiagonal`).
  * `toAF_deps : toAF deps = 1`, `toAF_done : toAF done = ↑ζ`.
  * `mu_eq_moebius : mu n = ArithmeticFunction.moebius n` for all `n` (so `toAF mu = μ`);
    `mu_one` is mathlib's `moebius_mul_coe_zeta`, `mobius_inversion` is
    `coe_zeta_mul_moebius` + associativity; `phi_done_eq_id` is `Nat.sum_totient`.
  * `properdivs_toFinset : (properdivs n).toFinset = Nat.properDivisors n`.

  FINDINGS. All statements are correct. Several hypotheses are unnecessary, because `dconv`
  vanishes at `0` (`seq 1 0 = []`) and so does every `toAF`: `dconv_as_div`, `dconv_R_tri`,
  `dconv_assoc` and `phi_done_eq_id` hold for all `n` (proved without `1 ≤ n`); so do
  `mu_one` and `phi_mobius` (both sides `0` at `n = 0`; kept with the Coq hypothesis). Only
  `dconv_eps_r/l` and `mobius_inversion` genuinely need `n ≥ 1` (at `n = 0` they would
  assert `f 0 = 0`). The
  file's closing comment says associativity and Möbius inversion are "the next installment";
  they are in fact proved in the file. Coq's "Closed under the global context" does not
  transfer (LEDGER §2).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.HopfGroupTensor
import TDLean.Spectral.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace TDLean.Spectral.DirichletConv

open Finset
open TDLean.Spectral.HopfGroupTensor (sumf sumf_eq sumf_ext sumf_zero sumf_add sumf_scal
  sumf_swap)
open TDLean.Spectral.Totient (phi divisors divisors_nodup mem_divisors phi_eq_totient)

/-! ## Finite-sum toolkit -/

theorem sumf_toFinset (l : List ℕ) (hl : l.Nodup) (F : ℕ → ℤ) :
    sumf l F = ∑ k ∈ l.toFinset, F k := by
  rw [sumf_eq, List.sum_toFinset _ hl]

theorem sumf_range' (n : ℕ) (F : ℕ → ℤ) :
    sumf (List.range' 1 n) F = ∑ k ∈ Ico 1 (n + 1), F k := by
  rw [sumf_toFinset _ (List.nodup_range' ..), Totient.range'_toFinset]

/-- ORACLE: spectral-theory/DirichletConv.v : sumf_sift.
    On a duplicate-free list containing `m`, `Σ_k [m = k] g k = g m`. -/
theorem sumf_sift (l : List ℕ) (m : ℕ) (g : ℕ → ℤ) (hnd : l.Nodup) (hin : m ∈ l) :
    sumf l (fun k => if m = k then g k else 0) = g m := by
  rw [sumf_toFinset _ hnd, Finset.sum_ite_eq, if_pos (List.mem_toFinset.mpr hin)]

/-- ORACLE: spectral-theory/DirichletConv.v : sumf_single.
    If `h` vanishes on `l` off `m ∈ l` (`l` duplicate-free), then `Σ_l h = h m`. -/
theorem sumf_single (l : List ℕ) (m : ℕ) (h : ℕ → ℤ) (hnd : l.Nodup) (hin : m ∈ l)
    (hz : ∀ j, j ∈ l → j ≠ m → h j = 0) : sumf l h = h m := by
  rw [sumf_toFinset _ hnd]
  exact Finset.sum_eq_single_of_mem m (List.mem_toFinset.mpr hin)
    fun j hj hjm => hz j (List.mem_toFinset.mp hj) hjm

/-- ORACLE: spectral-theory/DirichletConv.v : sumf_cons. -/
theorem sumf_cons (a : ℕ) (l : List ℕ) (F : ℕ → ℤ) : sumf (a :: l) F = F a + sumf l F := rfl

/-- ORACLE: spectral-theory/DirichletConv.v : sumf_filter.
    Summing an indicator equals summing over the filtered list. -/
theorem sumf_filter (l : List ℕ) (p : ℕ → Bool) (h : ℕ → ℤ) :
    sumf l (fun k => if p k then h k else 0) = sumf (l.filter p) h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sumf_cons, ih, List.filter_cons]
    cases p a <;> simp [sumf_cons]

/-- ORACLE: spectral-theory/DirichletConv.v : sumf_ofnat.
    `Σ_l (h d : ℤ) = ((Σ_l h d : ℕ) : ℤ)` (Coq `fold_right Nat.add 0 (map h l)` = `List.sum`). -/
theorem sumf_ofnat (l : List ℕ) (h : ℕ → ℕ) :
    sumf l (fun d => (h d : ℤ)) = (((l.map h).sum : ℕ) : ℤ) := by
  rw [sumf_eq, Nat.cast_list_sum, List.map_map]; rfl

/-! ## The convolution and the four arithmetic functions -/

/-- ORACLE: spectral-theory/DirichletConv.v : dconv.
    `Σ_{d ∈ [1,n]} Σ_{e ∈ [1,n]} [d·e = n] f d · g e`. -/
def dconv (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  sumf (List.range' 1 n) fun d => sumf (List.range' 1 n) fun e =>
    if d * e = n then f d * g e else 0

/-- ORACLE: spectral-theory/DirichletConv.v : deps. The unit `ε n = [n = 1]`. -/
def deps (n : ℕ) : ℤ := if n = 1 then 1 else 0

/-- ORACLE: spectral-theory/DirichletConv.v : done. The constant `1`. -/
def done : ℕ → ℤ := fun _ => 1

/-- ORACLE: spectral-theory/DirichletConv.v : did. `id n = n`. -/
def did (n : ℕ) : ℤ := n

/-- ORACLE: spectral-theory/DirichletConv.v : dphi. Euler's `φ` (= `Nat.totient`). -/
def dphi (n : ℕ) : ℤ := (phi n : ℤ)

theorem dconv_zero (f g : ℕ → ℤ) : dconv f g 0 = 0 := rfl

/-- IDENTIFICATION: `dconv` is the divisor sum over `Nat.divisors`, for every `n`. -/
theorem dconv_eq_sum_divisors (f g : ℕ → ℤ) (n : ℕ) :
    dconv f g n = ∑ d ∈ n.divisors, f d * g (n / d) := by
  simp only [dconv, sumf_range']
  rw [Nat.divisors, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Ico] at hd
  split_ifs with hdn
  · obtain ⟨k, rfl⟩ := hdn
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · omega
      · exact h
    rw [Nat.mul_div_cancel_left k (by omega)]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_Ico.mpr ⟨hk, by nlinarith⟩)]
    · simp
    · intro e _ hek
      rw [if_neg]
      intro h
      exact hek (Nat.eq_of_mul_eq_mul_left (by omega) h)
  · refine Finset.sum_eq_zero fun e _ => ?_
    rw [if_neg]
    rintro rfl
    exact hdn (Dvd.intro e rfl)

/-- `f` as a mathlib arithmetic function: its value at `0` is replaced by `0`. -/
def toAF (f : ℕ → ℤ) : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else f n, if_pos rfl⟩

@[simp] theorem toAF_apply (f : ℕ → ℤ) (n : ℕ) :
    toAF f n = if n = 0 then 0 else f n := rfl

theorem toAF_apply_of_pos (f : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) : toAF f n = f n := by
  simp [show n ≠ 0 by omega]

/-- IDENTIFICATION: Coq's `dconv` is multiplication in `ArithmeticFunction ℤ`, for every `n`. -/
theorem dconv_eq_mul (f g : ℕ → ℤ) (n : ℕ) : dconv f g n = (toAF f * toAF g) n := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => toAF f a * toAF g b), dconv_eq_sum_divisors]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  have hq : n / d ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_ne_zero hd0))
  simp [hd0, hq]

/-- IDENTIFICATION: `toAF (dconv f g) = toAF f * toAF g`. -/
theorem toAF_dconv (f g : ℕ → ℤ) : toAF (dconv f g) = toAF f * toAF g := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [toAF_apply_of_pos _ hn, dconv_eq_mul]

theorem toAF_deps : toAF deps = 1 := by
  ext n; simp only [toAF_apply, deps, ArithmeticFunction.one_apply]; split_ifs <;> omega

theorem toAF_done : toAF done = (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by
  ext n; simp [done, ArithmeticFunction.zeta_apply]

theorem toAF_add (f g : ℕ → ℤ) : toAF (fun k => f k + g k) = toAF f + toAF g := by
  ext n; simp only [toAF_apply, ArithmeticFunction.add_apply]; split_ifs <;> simp

/-! ## The ring axioms -/

/-- ORACLE: spectral-theory/DirichletConv.v : dconv_comm. -/
theorem dconv_comm (f g : ℕ → ℤ) (n : ℕ) : dconv f g n = dconv g f n := by
  rw [dconv_eq_mul, dconv_eq_mul, mul_comm]

/-- ORACLE: spectral-theory/DirichletConv.v : dconv_as_div.
    `dconv f g n = Σ_{d ∈ divisors n} f d · g (n/d)`. The Coq hypothesis `1 ≤ n` is not
    needed (both sides are `0` at `n = 0`). -/
theorem dconv_as_div (f g : ℕ → ℤ) (n : ℕ) :
    dconv f g n = sumf (divisors n) (fun d => f d * g (n / d)) := by
  rw [sumf_eq, Totient.dsum_eq_sum_divisors, dconv_eq_sum_divisors]

/-- ORACLE: spectral-theory/DirichletConv.v : dconv_eps_r. `f ∗ ε = f` on `n ≥ 1`. -/
theorem dconv_eps_r (f : ℕ → ℤ) (n : ℕ) (hn : 1 ≤ n) : dconv f deps n = f n := by
  rw [dconv_eq_mul, toAF_deps, mul_one, toAF_apply_of_pos _ hn]

/-- ORACLE: spectral-theory/DirichletConv.v : dconv_eps_l. `ε ∗ f = f` on `n ≥ 1`. -/
theorem dconv_eps_l (f : ℕ → ℤ) (n : ℕ) (hn : 1 ≤ n) : dconv deps f n = f n := by
  rw [dconv_comm]; exact dconv_eps_r f n hn

/-- `f ∗ ε = f` fails at `n = 0` whenever `f 0 ≠ 0`: the hypothesis `1 ≤ n` is needed. -/
theorem dconv_eps_r_zero (f : ℕ → ℤ) : dconv f deps 0 = 0 := rfl

/-- ORACLE: spectral-theory/DirichletConv.v : dconv_distrib_l. -/
theorem dconv_distrib_l (f g h : ℕ → ℤ) (n : ℕ) :
    dconv f (fun k => g k + h k) n = dconv f g n + dconv f h n := by
  rw [dconv_eq_mul, dconv_eq_mul, dconv_eq_mul, toAF_add, mul_add,
    ArithmeticFunction.add_apply]

/-- ORACLE: spectral-theory/DirichletConv.v : dconv_distrib_r. -/
theorem dconv_distrib_r (f g h : ℕ → ℤ) (n : ℕ) :
    dconv (fun k => f k + g k) h n = dconv f h n + dconv g h n := by
  rw [dconv_eq_mul, dconv_eq_mul, dconv_eq_mul, toAF_add, add_mul,
    ArithmeticFunction.add_apply]

/-! ## Associativity through the triple sum -/

/-- ORACLE: spectral-theory/DirichletConv.v : if_sumf. -/
theorem if_sumf (b : Bool) (l : List ℕ) (F : ℕ → ℤ) :
    (if b then sumf l F else 0) = sumf l (fun x => if b then F x else 0) := by
  cases b <;> simp [sumf_zero]

/-- ORACLE: spectral-theory/DirichletConv.v : sumf_seq_extend.
    If `h` vanishes on `(d, n]`, the sum over `[1,n]` equals the sum over `[1,d]`. -/
theorem sumf_seq_extend (h : ℕ → ℤ) (d n : ℕ) (hdn : d ≤ n)
    (hz : ∀ k, d < k ∧ k ≤ n → h k = 0) :
    sumf (List.range' 1 n) h = sumf (List.range' 1 d) h := by
  rw [sumf_range', sumf_range']
  symm
  refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun k hk hk' => ?_
  rw [Finset.mem_Ico] at hk hk'
  exact hz k ⟨by omega, by omega⟩

/-- ORACLE: spectral-theory/DirichletConv.v : dconv_extend.
    For `1 ≤ d ≤ n`, `dconv f g d` may be computed with both ranges extended to `[1,n]`. -/
theorem dconv_extend (f g : ℕ → ℤ) (d n : ℕ) (h : 1 ≤ d ∧ d ≤ n) :
    dconv f g d = sumf (List.range' 1 n) fun a => sumf (List.range' 1 n) fun b =>
      if a * b = d then f a * g b else 0 := by
  obtain ⟨hd, hdn⟩ := h
  symm
  rw [sumf_seq_extend _ d n hdn]
  · refine sumf_ext _ _ _ fun a _ => ?_
    refine sumf_seq_extend _ d n hdn fun k hk => ?_
    rw [if_neg]
    intro hak
    have : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · omega
      · exact h
    nlinarith
  · intro k hk
    rw [sumf_range']
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_Ico] at hb
    rw [if_neg]
    intro hkb
    nlinarith

/-- ORACLE: spectral-theory/DirichletConv.v : sumf_collapse.
    `Σ_{d ∈ [1,n]} [a = d][d·e = n] V = [a·e = n] V` (for `e, n ≥ 1`). -/
theorem sumf_collapse (n a e : ℕ) (V : ℤ) (he : 1 ≤ e) (hn : 1 ≤ n) :
    sumf (List.range' 1 n) (fun d => if a = d then (if d * e = n then V else 0) else 0) =
      (if a * e = n then V else 0) := by
  rw [sumf_range', Finset.sum_ite_eq]
  split_ifs with h1 h2 <;> try rfl
  · exfalso
    rw [Finset.mem_Ico] at h1
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · omega
    · have : a ≤ a * e := Nat.le_mul_of_pos_right a he
      omega

/-- ORACLE: spectral-theory/DirichletConv.v : tri.
    `Σ_{a,b,c ∈ [1,n]} [a·b·c = n] f a · g b · h c`. -/
def tri (f g h : ℕ → ℤ) (n : ℕ) : ℤ :=
  sumf (List.range' 1 n) fun a => sumf (List.range' 1 n) fun b =>
    sumf (List.range' 1 n) fun c => if a * b * c = n then f a * g b * h c else 0

/-- ORACLE: spectral-theory/DirichletConv.v : dconv_R_tri.
    `f ∗ (g ∗ h) = tri f g h`. The Coq hypothesis `1 ≤ n` is not needed. -/
theorem dconv_R_tri (f g h : ℕ → ℤ) (n : ℕ) :
    dconv f (dconv g h) n = tri f g h n := by
  simp only [dconv, tri, sumf_range']
  set S := Ico 1 (n + 1)
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Ico] at hd
  -- expand the inner convolution with ranges extended to `[1,n]`
  have step : ∀ e ∈ S, (if d * e = n then f d * ∑ b ∈ Ico 1 (e + 1), ∑ c ∈ Ico 1 (e + 1),
      (if b * c = e then g b * h c else 0) else 0) =
      ∑ b ∈ S, ∑ c ∈ S, if b * c = e then (if d * e = n then f d * g b * h c else 0)
        else 0 := by
    intro e he
    rw [Finset.mem_Ico] at he
    have hconv : (∑ b ∈ Ico 1 (e + 1), ∑ c ∈ Ico 1 (e + 1),
        (if b * c = e then g b * h c else 0)) = dconv g h e := by
      simp only [dconv, sumf_range']
    rw [hconv, dconv_extend g h e n ⟨he.1, by omega⟩]
    simp only [sumf_range']
    split_ifs with hde
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
    · symm; refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      split_ifs <;> rfl
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mem_Ico] at hb hc
  rw [Finset.sum_ite_eq]
  split_ifs with h1 h2 h3 h3 <;> try rfl
  · exact absurd (by rw [← h2]; ring) h3
  · exact absurd (by rw [← h3]; ring) h2
  · exfalso
    rw [Finset.mem_Ico] at h1
    have : b * c ≤ d * b * c := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    have : 1 ≤ b * c := Nat.mul_pos (by omega) (by omega)
    omega

/-- ORACLE: spectral-theory/DirichletConv.v : tri_rot. `tri h f g = tri f g h`. -/
theorem tri_rot (f g h : ℕ → ℤ) (n : ℕ) : tri h f g n = tri f g h n := by
  unfold tri
  rw [sumf_swap]
  refine sumf_ext _ _ _ fun b _ => ?_
  rw [sumf_swap]
  refine sumf_ext _ _ _ fun c _ => sumf_ext _ _ _ fun a _ => ?_
  rw [show a * b * c = b * c * a by ring]
  split_ifs <;> ring

/-- ORACLE: spectral-theory/DirichletConv.v : dconv_assoc.
    `(f ∗ g) ∗ h = f ∗ (g ∗ h)`. The Coq hypothesis `1 ≤ n` is not needed. -/
theorem dconv_assoc (f g h : ℕ → ℤ) (n : ℕ) :
    dconv (dconv f g) h n = dconv f (dconv g h) n := by
  rw [dconv_eq_mul, dconv_eq_mul, toAF_dconv, toAF_dconv, mul_assoc]

/-- The Coq proof route: both associations equal the symmetric triple sum. -/
theorem dconv_assoc_via_tri (f g h : ℕ → ℤ) (n : ℕ) :
    dconv (dconv f g) h n = dconv f (dconv g h) n := by
  rw [dconv_comm, dconv_R_tri h f g n, tri_rot, dconv_R_tri f g h n]

/-! ## `φ ∗ 1 = id` -/

/-- ORACLE: spectral-theory/DirichletConv.v : phi_done_eq_id.
    `Σ_{d ∣ n} φ(d) = n` (mathlib `Nat.sum_totient`). The Coq hypothesis `1 ≤ n` is not
    needed. -/
theorem phi_done_eq_id (n : ℕ) : dconv dphi done n = did n := by
  rw [dconv_eq_sum_divisors]
  simp only [dphi, done, did, mul_one, phi_eq_totient]
  rw [← Nat.cast_sum, Nat.sum_totient]

/-! ## The Möbius function and Möbius inversion -/

/-- ORACLE: spectral-theory/DirichletConv.v : properdivs. -/
def properdivs (n : ℕ) : List ℕ := (divisors n).filter fun d => decide (d < n)

/-- ORACLE: spectral-theory/DirichletConv.v : properdivs_nodup. -/
theorem properdivs_nodup (n : ℕ) : (properdivs n).Nodup := (divisors_nodup n).filter _

theorem mem_properdivs {n d : ℕ} : d ∈ properdivs n ↔ d ∣ n ∧ d < n := by
  simp only [properdivs, List.mem_filter, mem_divisors, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨h, by omega⟩, h'⟩

/-- IDENTIFICATION: `(properdivs n).toFinset = Nat.properDivisors n`. -/
theorem properdivs_toFinset (n : ℕ) : (properdivs n).toFinset = n.properDivisors := by
  ext d; rw [List.mem_toFinset, mem_properdivs, Nat.mem_properDivisors]

/-- ORACLE: spectral-theory/DirichletConv.v : mu_f. -/
def mu_f : ℕ → ℕ → ℤ
  | 0, _ => 0
  | f + 1, n => (if n = 1 then 1 else 0) - sumf (properdivs n) (mu_f f)

/-- ORACLE: spectral-theory/DirichletConv.v : mu. -/
def mu (n : ℕ) : ℤ := mu_f n n

/-- ORACLE: spectral-theory/DirichletConv.v : mu_f_S. -/
theorem mu_f_S (f n : ℕ) :
    mu_f (f + 1) n = (if n = 1 then 1 else 0) - sumf (properdivs n) (mu_f f) := rfl

/-- ORACLE: spectral-theory/DirichletConv.v : mu_f_indep. Enough fuel gives the same value. -/
theorem mu_f_indep (n f : ℕ) (hf : n ≤ f) : mu_f f n = mu_f n n := by
  induction n using Nat.strong_induction_on generalizing f with
  | _ n IH =>
    rcases f with _ | f'
    · rw [Nat.le_zero.mp hf]
    rcases n with _ | n'
    · rfl
    rw [mu_f_S, mu_f_S]
    congr 1
    refine sumf_ext _ _ _ fun d hd => ?_
    have hlt := (mem_properdivs.mp hd).2
    rw [IH d hlt f' (by omega), IH d hlt n' (by omega)]

/-- ORACLE: spectral-theory/DirichletConv.v : mu_rec. `mu n = ε n − Σ_{d ∣ n, d < n} mu d`. -/
theorem mu_rec (n : ℕ) (hn : 1 ≤ n) : mu n = deps n - sumf (properdivs n) mu := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [mu, mu_f_S, deps]
  congr 1
  refine sumf_ext _ _ _ fun d hd => ?_
  have hlt := (mem_properdivs.mp hd).2
  exact mu_f_indep d n' (by omega)

/-- ORACLE: spectral-theory/DirichletConv.v : sumf_perm. -/
theorem sumf_perm (l l' : List ℕ) (g : ℕ → ℤ) (h : l.Perm l') : sumf l g = sumf l' g := by
  rw [sumf_eq, sumf_eq, (h.map g).sum_eq]

/-- ORACLE: spectral-theory/DirichletConv.v : divisors_perm.
    For `n ≥ 1`, `divisors n` is a permutation of `n :: properdivs n`. -/
theorem divisors_perm (n : ℕ) (hn : 1 ≤ n) : (divisors n).Perm (n :: properdivs n) := by
  have hnd : (n :: properdivs n).Nodup :=
    List.nodup_cons.mpr ⟨fun h => absurd (mem_properdivs.mp h).2 (lt_irrefl n),
      properdivs_nodup n⟩
  refine (List.perm_ext_iff_of_nodup (divisors_nodup n) hnd).mpr fun d => ?_
  rw [List.mem_cons, mem_divisors, mem_properdivs]
  constructor
  · rintro ⟨h, _⟩
    rcases (Nat.le_of_dvd (by omega) h).lt_or_eq with h' | h'
    · exact Or.inr ⟨h, h'⟩
    · exact Or.inl h'
  · rintro (rfl | ⟨h, _⟩)
    · exact ⟨dvd_rfl, by omega⟩
    · exact ⟨h, by omega⟩

/-- ORACLE: spectral-theory/DirichletConv.v : sumf_divisors_split. -/
theorem sumf_divisors_split (n : ℕ) (g : ℕ → ℤ) (hn : 1 ≤ n) :
    sumf (divisors n) g = g n + sumf (properdivs n) g := by
  rw [sumf_perm _ _ g (divisors_perm n hn), sumf_cons]

/-- IDENTIFICATION: Coq's recursively defined `mu` is mathlib's Möbius function, for all `n`. -/
theorem mu_eq_moebius (n : ℕ) : mu n = ArithmeticFunction.moebius n := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    rw [mu_rec n hn, sumf_toFinset _ (properdivs_nodup n), properdivs_toFinset,
      Finset.sum_congr rfl fun d hd => IH d (Nat.mem_properDivisors.mp hd).2]
    have key := congrArg (fun F : ArithmeticFunction ℤ => F n)
      ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at key
    rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons] at key
    rw [deps, ← key]; ring

theorem toAF_mu : toAF mu = ArithmeticFunction.moebius := by
  ext n; rw [toAF_apply, mu_eq_moebius]; split_ifs with h <;> simp [h]

/-- ORACLE: spectral-theory/DirichletConv.v : mu_one. `μ ∗ 1 = ε` on `n ≥ 1`
    (mathlib `moebius_mul_coe_zeta`). -/
theorem mu_one (n : ℕ) (hn : 1 ≤ n) : dconv mu done n = deps n := by
  rw [dconv_eq_mul, toAF_mu, toAF_done, ArithmeticFunction.moebius_mul_coe_zeta,
    ← toAF_deps, toAF_apply_of_pos _ hn]

/-- ORACLE: spectral-theory/DirichletConv.v : dconv_ext_r.
    `dconv f g n` depends on `g` only through `[1,n]`. -/
theorem dconv_ext_r (f g1 g2 : ℕ → ℤ) (n : ℕ) (h : ∀ e, 1 ≤ e ∧ e ≤ n → g1 e = g2 e) :
    dconv f g1 n = dconv f g2 n := by
  unfold dconv
  refine sumf_ext _ _ _ fun d _ => sumf_ext _ _ _ fun e he => ?_
  rw [List.mem_range'_1] at he
  rw [h e ⟨he.1, by omega⟩]

/-- ORACLE: spectral-theory/DirichletConv.v : mobius_inversion.
    If `g = f ∗ 1` on `n ≥ 1`, then `f = g ∗ μ` on `n ≥ 1`. -/
theorem mobius_inversion (f g : ℕ → ℤ) (hg : ∀ n, 1 ≤ n → g n = dconv f done n) :
    ∀ n, 1 ≤ n → f n = dconv g mu n := by
  have hG : toAF g = toAF f * ArithmeticFunction.zeta := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [toAF_apply_of_pos _ hn, hg n hn, dconv_eq_mul, toAF_done]
  intro n hn
  rw [dconv_eq_mul, hG, toAF_mu, mul_assoc, ArithmeticFunction.coe_zeta_mul_moebius,
    mul_one, toAF_apply_of_pos _ hn]

/-- ORACLE: spectral-theory/DirichletConv.v : phi_mobius. `φ(n) = Σ_{d ∣ n} μ(d)·(n/d)`. -/
theorem phi_mobius (n : ℕ) (hn : 1 ≤ n) : dphi n = dconv did mu n :=
  mobius_inversion dphi did (fun m _ => (phi_done_eq_id m).symm) n hn

end TDLean.Spectral.DirichletConv
