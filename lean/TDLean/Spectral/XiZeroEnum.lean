/-
  TDLean.Spectral.XiZeroEnum

  ORACLE: spectral-theory/XiZeroEnum.v

  WHAT THE ROCQ FILE PROVES. It DEFINES `ZeroEnum rho` (`rho : ℕ → ℂ` enumerates the zeros of
  `ξ = XiC` with multiplicity): `rho n ≠ 0`; `|rho n| → ∞`; every prefix `takeN rho N` is a
  peel list (`XiPeel`); for each `R > 0` some prefix leaves an entire cofactor with no zero in
  `|z| < R`. Then
  * `enum_is_zero`: every listed point is a zero of `ξ`;
  * `enum_sum_bound`: if moreover `|rho n| ≥ 1` for all `n`, then
    `∑_{n<N} 1/|rho n|² ≤ 4 agrow` uniformly in `N` (`XiHgrow.xi_sum_inv_sq_mult_uncond`).
  The Rocq file takes the enumeration as a HYPOTHESIS and never shows that one exists.
  Both Rocq results and the definitions `takeN`, `ZeroEnum` are ported.

  BEYOND ROCQ.
  * `zeroEnum_exists`: **an enumeration exists**, and can be taken sorted by modulus:
    `∃ rho, ZeroEnum rho ∧ Monotone (‖rho ·‖)`. Construction (`stage`): peel the cofactor on
    the discs `|z| < k`, `k = 1, 2, …` (`CZeroFree.cofactor_zero_free'`), sort each new block
    by modulus (`List.mergeSort`) and append; the blocks lie in the annuli `k ≤ |z| < k+1`,
    and there are infinitely many zeros (`XiFiniteFactor.xi_zeros_infinite`), so the prefix
    lengths are unbounded and the limit list is a sequence `ℕ → ℂ`. So the Rocq
    hypothesis is consistent and `enum_is_zero` is not vacuous.
  * For EVERY `ZeroEnum rho`: `ZeroEnum.tendsto` (clause 2 is
    `Tendsto (‖rho ·‖) atTop atTop`), `ZeroEnum.range_eq` (`Set.range rho` is exactly the
    zero set of `ξ`), `ZeroEnum.finite_fiber` (each value is taken finitely often),
    `enum_sum_bound_filter` (the honest `enum_sum_bound`: the terms with `|rho n| ≥ 1`,
    no hypothesis on `rho`), `ZeroEnum.summable`: `n ↦ ‖rho n‖⁻²` is `Summable`.

  FINDINGS. The definition is consistent (`zeroEnum_exists`); it is not a finite enumeration
  (`|rho n| → ∞` forces infinitely many distinct values, matching `xi_zeros_infinite`). The
  extra hypothesis `∀ n, 1 ≤ |rho n|` of `enum_sum_bound` is true for `ξ` (every zero has
  `|Im ρ| > 14`) but that is not proved in this repository, so `enum_sum_bound` cannot yet be
  applied to the constructed enumeration; `enum_sum_bound_filter` and `ZeroEnum.summable`
  avoid it. "With multiplicity" is meant in the peel sense (prefix divisibility); the
  identification of the number of repetitions with the analytic order is not stated here.
  Nothing about where the zeros lie (no RH content). The Rocq file is choice-free; the Lean
  construction uses `Classical.choice`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiZeroDensity
import TDLean.Spectral.XiHgrow
import TDLean.Spectral.XiPeelComplete
import TDLean.Spectral.XiFiniteFactor
import TDLean.Spectral.CZeroFree

namespace TDLean.Spectral.XiZeroEnum

open Filter Topology
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CZeroListFactor (ptcont disk_holo ptcont_iff)
open TDLean.Spectral.RiemannXiEntire (XiC differentiable_XiC)
open TDLean.Spectral.XiZeroDensity (XiPeel XiPeel_iff XiPeel_filter XiPeel_zero)
open TDLean.Spectral.XiHgrow (agrow)
open TDLean.Spectral.CDyadicSum (sumlist invsq sumlist_eq)

/-- ORACLE (definition): spectral-theory/XiZeroEnum.v : takeN. The first `N` terms. -/
def takeN (rho : ℕ → ℂ) (N : ℕ) : List ℂ := (List.range N).map rho

/-- ORACLE (definition): spectral-theory/XiZeroEnum.v : ZeroEnum.
`rho` enumerates the zeros of `ξ` with multiplicity. -/
def ZeroEnum (rho : ℕ → ℂ) : Prop :=
  (∀ n, rho n ≠ 0) ∧
  (∀ B : ℝ, ∃ N, ∀ n, N ≤ n → B ≤ ‖rho n‖) ∧
  (∀ N, XiPeel (takeN rho N)) ∧
  (∀ R : ℝ, 0 < R → ∃ N, ∃ G : ℂ → ℂ,
    (∀ z, XiC z = prodfac (takeN rho N) z * G z) ∧ ptcont G ∧ (∀ R2, disk_holo G R2) ∧
    (∀ z, ‖z‖ < R → G z ≠ 0))

/-- ORACLE: spectral-theory/XiZeroEnum.v : enum_is_zero. -/
theorem enum_is_zero (rho : ℕ → ℂ) (h : ZeroEnum rho) (x : ℂ) (N : ℕ)
    (hx : x ∈ takeN rho N) : XiC x = 0 :=
  XiPeel_zero _ (h.2.2.1 N) x hx

/-- ORACLE: spectral-theory/XiZeroEnum.v : enum_sum_bound.
Under the extra hypothesis `∀ n, 1 ≤ |rho n|`: `∑_{n<N} 1/|rho n|² ≤ 4 agrow`. -/
theorem enum_sum_bound (rho : ℕ → ℂ) (h : ZeroEnum rho) (Hlow : ∀ n, 1 ≤ ‖rho n‖) (N : ℕ) :
    sumlist invsq (takeN rho N) ≤ 4 * agrow :=
  XiHgrow.xi_sum_inv_sq_mult_uncond _ (h.2.2.1 N) (fun x hx => enum_is_zero rho h x N hx)
    (fun x hx => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
      exact Hlow n)

/-! ## Beyond Rocq: consequences valid for every enumeration -/

theorem mem_takeN {rho : ℕ → ℂ} {N : ℕ} {x : ℂ} :
    x ∈ takeN rho N ↔ ∃ n < N, rho n = x := by
  simp [takeN]

/-- Clause 2 of `ZeroEnum` is `Tendsto (‖rho ·‖) atTop atTop`. -/
theorem ZeroEnum.tendsto {rho : ℕ → ℂ} (h : ZeroEnum rho) :
    Tendsto (fun n => ‖rho n‖) atTop atTop :=
  tendsto_atTop.2 fun B => eventually_atTop.2 (h.2.1 B)

/-- **The range of an enumeration is exactly the zero set of `ξ`.** -/
theorem ZeroEnum.range_eq {rho : ℕ → ℂ} (h : ZeroEnum rho) :
    Set.range rho = {z : ℂ | XiC z = 0} := by
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    exact enum_is_zero rho h (rho n) (n + 1) (mem_takeN.2 ⟨n, by omega, rfl⟩)
  · intro hz
    obtain ⟨N, G, Hid, -, -, Hne⟩ := h.2.2.2 (‖z‖ + 1) (by positivity)
    have h0 : prodfac (takeN rho N) z = 0 := by
      have := Hid z
      have hz' : XiC z = 0 := hz
      rw [hz'] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (Hne z (by linarith))
    obtain ⟨n, -, hn⟩ := mem_takeN.1 ((CZeroFree.prodfac_eq_zero_iff _ z).1 h0)
    exact ⟨n, hn⟩

/-- Each value is taken only finitely often (finite multiplicity). -/
theorem ZeroEnum.finite_fiber {rho : ℕ → ℂ} (h : ZeroEnum rho) (z : ℂ) :
    {n | rho n = z}.Finite := by
  obtain ⟨N, hN⟩ := h.2.1 (‖z‖ + 1)
  refine (Set.finite_lt_nat N).subset fun n hn => ?_
  by_contra hc
  have := hN n (not_lt.1 hc)
  have hn' : rho n = z := hn
  rw [hn'] at this
  linarith

theorem sumlist_append (f : ℂ → ℝ) (l₁ l₂ : List ℂ) :
    sumlist f (l₁ ++ l₂) = sumlist f l₁ + sumlist f l₂ := by
  simp [sumlist_eq]

theorem sum_range_eq_sumlist (rho : ℕ → ℂ) (g : ℂ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, g (rho i) = sumlist g (takeN rho N) := by
  induction N with
  | zero => simp [takeN, sumlist]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [takeN, List.range_succ, List.map_append, sumlist_append]
    simp [sumlist]

theorem sumlist_filter (f : ℂ → ℝ) (p : ℂ → Bool) (l : List ℂ) :
    sumlist f (l.filter p) = sumlist (fun x => if p x then f x else 0) l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases hp : p a <;> simp [List.filter, hp, sumlist, ih]

/-- **Honest `enum_sum_bound`**: no hypothesis on `rho`; the terms with `|rho n| ≥ 1`. -/
theorem enum_sum_bound_filter (rho : ℕ → ℂ) (h : ZeroEnum rho) (N : ℕ) :
    sumlist invsq ((takeN rho N).filter fun x => decide (1 ≤ ‖x‖)) ≤ 4 * agrow :=
  XiHgrow.xi_sum_inv_sq_mult_uncond _ (XiPeel_filter _ _ (h.2.2.1 N))
    (XiPeel_zero _ (XiPeel_filter _ _ (h.2.2.1 N)))
    (fun x hx => by simpa using (List.mem_filter.1 hx).2)

/-- **`∑ₙ ‖rho n‖⁻²` converges** for every enumeration (with multiplicity). -/
theorem ZeroEnum.summable {rho : ℕ → ℂ} (h : ZeroEnum rho) :
    Summable fun n => (‖rho n‖ ^ 2)⁻¹ := by
  obtain ⟨N0, hN0⟩ := h.2.1 1
  refine summable_of_sum_range_le (c := ∑ i ∈ Finset.range N0, (‖rho i‖ ^ 2)⁻¹ + 4 * agrow)
    (fun _ => by positivity) fun N => ?_
  have hsplit : ∀ i, (‖rho i‖ ^ 2)⁻¹ =
      (if ‖rho i‖ < 1 then (‖rho i‖ ^ 2)⁻¹ else 0) +
        (if decide (1 ≤ ‖rho i‖) then invsq (rho i) else 0) := by
    intro i
    rcases lt_or_ge ‖rho i‖ 1 with hi | hi
    · simp [hi, hi.not_ge]
    · simp [hi, hi.not_gt, invsq]
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib]
  apply add_le_add
  · rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨-, hi1⟩ := Finset.mem_filter.1 hi
      refine Finset.mem_range.2 (lt_of_not_ge fun hge => (not_lt.2 (hN0 i hge)) hi1)
    · intros; positivity
  · have := enum_sum_bound_filter rho h N
    rw [sumlist_filter] at this
    rw [sum_range_eq_sumlist rho (fun x => if decide (1 ≤ ‖x‖) then invsq x else 0)]
    exact this

/-! ## Beyond Rocq: an enumeration exists, sorted by modulus -/

/-- Peeling an entire `F` with `F 0 ≠ 0` on `|z| < R`: entire cofactor, zero-free there. -/
theorem peel_step (F : ℂ → ℂ) (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) (R : ℝ) (hR : 0 < R) :
    ∃ (d : List ℂ) (H : ℂ → ℂ), (∀ z, F z = prodfac d z * H z) ∧ Differentiable ℂ H ∧
      (∀ w ∈ d, ‖w‖ < R) ∧ (∀ z, ‖z‖ < R → H z ≠ 0) := by
  obtain ⟨d, H, Hid, Hhol, -, Hsm, Hne⟩ := CZeroFree.cofactor_zero_free' F (4 * R + 2)
    (4 * R) (by linarith) (by linarith) h0 ((ptcont_iff F).2 hF.continuous)
    (fun z _ => ⟨_, (hF z).hasDerivAt⟩)
  rw [show 4 * R / 4 = R by ring] at Hsm Hne
  refine ⟨d, H, Hid, fun z => ?_, Hsm, Hne⟩
  by_cases hz : ‖z‖ < 4 * R + 2
  · obtain ⟨e, he⟩ := Hhol z hz
    exact he.differentiableAt
  · have hz' : R < ‖z‖ := by push_neg at hz; linarith
    have hp : ∀ y, R < ‖y‖ → prodfac d y ≠ 0 := fun y hy hc =>
      absurd (Hsm y ((CZeroFree.prodfac_eq_zero_iff d y).1 hc)) (not_lt.2 hy.le)
    have hU : ∀ᶠ y in 𝓝 z, R < ‖y‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hz'
    have heq : H =ᶠ[𝓝 z] fun y => F y / prodfac d y := hU.mono fun y hy => by
      change H y = F y / prodfac d y
      rw [Hid y, mul_div_cancel_left₀ _ (hp y hy)]
    exact ((hF z).div (XiPeelComplete.prodfac_differentiable d z)
      (hp z hz')).congr_of_eventuallyEq heq

theorem prodfac_append (l₁ l₂ : List ℂ) (z : ℂ) :
    prodfac (l₁ ++ l₂) z = prodfac l₁ z * prodfac l₂ z := by
  simp [JensenMultiZero.prodfac_eq_prod]

theorem prodfac_perm {l₁ l₂ : List ℂ} (h : l₁.Perm l₂) (z : ℂ) :
    prodfac l₁ z = prodfac l₂ z := by
  rw [JensenMultiZero.prodfac_eq_prod, JensenMultiZero.prodfac_eq_prod]
  exact (h.map _).prod_eq

/-- Order by modulus, as a `Bool` relation. -/
noncomputable def modLe (a b : ℂ) : Bool := decide (‖a‖ ≤ ‖b‖)

/-- Stage `k`: `ξ = prodfac l · G`, `G` entire and zero-free on `|z| < k`, `l` in `|z| < k`,
sorted by modulus. -/
structure Stage (k : ℕ) where
  l : List ℂ
  G : ℂ → ℂ
  hid : ∀ z, XiC z = prodfac l z * G z
  hG : Differentiable ℂ G
  hne : ∀ z, ‖z‖ < k → G z ≠ 0
  hsm : ∀ w ∈ l, ‖w‖ < k
  hsort : l.Pairwise fun a b => ‖a‖ ≤ ‖b‖

theorem Stage.G0 {k : ℕ} (S : Stage k) : S.G 0 ≠ 0 := fun h =>
  XiPeelComplete.XiC_C0_ne0 (by rw [S.hid 0, h, mul_zero])

theorem exists_next {k : ℕ} (S : Stage k) :
    ∃ d : List ℂ, ∃ H : ℂ → ℂ, (∀ z, S.G z = prodfac d z * H z) ∧ Differentiable ℂ H ∧
      (∀ w ∈ d, ‖w‖ < k + 1) ∧ (∀ z, ‖z‖ < k + 1 → H z ≠ 0) :=
  peel_step S.G S.hG S.G0 (k + 1) (by positivity)

/-- The block added at stage `k + 1` (sorted by modulus). -/
noncomputable def Stage.block {k : ℕ} (S : Stage k) : List ℂ :=
  (Classical.choose (exists_next S)).mergeSort modLe

theorem Stage.block_ge {k : ℕ} (S : Stage k) : ∀ w ∈ S.block, (k : ℝ) ≤ ‖w‖ := by
  intro w hw
  obtain ⟨H, Hid, -, -, -⟩ := Classical.choose_spec (exists_next S)
  have hw' := (List.mergeSort_perm _ modLe).subset hw
  by_contra hc
  apply S.hne w (not_le.1 hc)
  rw [Hid w, (CZeroFree.prodfac_eq_zero_iff _ w).2 hw', zero_mul]

/-- The successor stage. -/
noncomputable def Stage.next {k : ℕ} (S : Stage k) : Stage (k + 1) where
  l := S.l ++ S.block
  G := Classical.choose (Classical.choose_spec (exists_next S))
  hid z := by
    obtain ⟨Hid, -⟩ := Classical.choose_spec (Classical.choose_spec (exists_next S))
    rw [S.hid z, Hid z, prodfac_append, Stage.block,
      prodfac_perm (List.mergeSort_perm _ modLe)]
    ring
  hG := (Classical.choose_spec (Classical.choose_spec (exists_next S))).2.1
  hne z hz := (Classical.choose_spec (Classical.choose_spec (exists_next S))).2.2.2 z
    (by exact_mod_cast hz)
  hsm w hw := by
    rcases List.mem_append.1 hw with hw | hw
    · have := S.hsm w hw; push_cast; linarith
    · have := (Classical.choose_spec (Classical.choose_spec (exists_next S))).2.2.1 w
        ((List.mergeSort_perm _ modLe).subset hw)
      exact_mod_cast this
  hsort := by
    refine List.pairwise_append.2 ⟨S.hsort, ?_, fun a ha b hb =>
      ((S.hsm a ha).trans_le (S.block_ge b hb)).le⟩
    have := List.pairwise_mergeSort (le := modLe)
      (fun a b c hab hbc => by simp only [modLe, decide_eq_true_eq] at *; linarith)
      (fun a b => by simp only [modLe, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      (Classical.choose (exists_next S))
    exact this.imp fun h => by simpa [modLe] using h

/-- Stage `0`: nothing peeled. -/
noncomputable def stage0 : Stage 0 where
  l := []
  G := XiC
  hid z := by simp [prodfac]
  hG := differentiable_XiC
  hne z hz := absurd hz (by simp)
  hsm w hw := absurd hw (by simp)
  hsort := List.Pairwise.nil

/-- The stages. -/
noncomputable def stage : (k : ℕ) → Stage k
  | 0 => stage0
  | k + 1 => (stage k).next

/-- The list of stage `k`. -/
noncomputable def L (k : ℕ) : List ℂ := (stage k).l

theorem L_succ (k : ℕ) : L (k + 1) = L k ++ (stage k).block := rfl

theorem L_prefix {j k : ℕ} (h : j ≤ k) : L j <+: L k := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih => exact ih.trans (by rw [L_succ]; exact List.prefix_append _ _)

/-- Entries of `L K` past the length of `L k` have modulus `≥ k`. -/
theorem L_late {k K : ℕ} (hkK : k ≤ K) (i : ℕ) (hi : (L k).length ≤ i)
    (hiK : i < (L K).length) : (k : ℝ) ≤ ‖(L K)[i]‖ := by
  induction K, hkK using Nat.le_induction with
  | base => omega
  | succ K hk ih =>
    by_cases hlt : i < (L K).length
    · have e := (L_prefix (j := K) (k := K + 1) (by omega)).getElem hlt
      have := ih hlt
      rw [e] at this
      exact this
    · have hmem : (L (K + 1))[i] ∈ (stage K).block := by
        have e : (L (K + 1))[i] = (L K ++ (stage K).block)[i]'(by rw [← L_succ]; exact hiK) :=
          rfl
        rw [e, List.getElem_append_right (not_lt.1 hlt)]
        exact List.getElem_mem _
      have := (stage K).block_ge _ hmem
      have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk
      linarith

/-- Every zero of `ξ` with `|z| < k` is in `L k`. -/
theorem mem_L {z : ℂ} (hz : XiC z = 0) {k : ℕ} (hk : ‖z‖ < k) : z ∈ L k := by
  have h := (stage k).hid z
  rw [hz] at h
  exact (CZeroFree.prodfac_eq_zero_iff _ z).1
    ((mul_eq_zero.1 h.symm).resolve_right ((stage k).hne z hk))

/-- The prefix lengths are unbounded (there are infinitely many zeros). -/
theorem L_unbounded (n : ℕ) : ∃ k, n < (L k).length := by
  obtain ⟨t, ht, hcard⟩ := XiFiniteFactor.xi_zeros_infinite.exists_subset_card_eq (n + 1)
  obtain ⟨k, hk⟩ := exists_nat_gt (∑ z ∈ t, ‖z‖)
  refine ⟨k, ?_⟩
  have hsub : t ⊆ (L k).toFinset := fun z hz => by
    refine List.mem_toFinset.2 (mem_L (ht hz) ?_)
    have : ‖z‖ ≤ ∑ y ∈ t, ‖y‖ :=
      Finset.single_le_sum (f := fun y => ‖y‖) (fun _ _ => norm_nonneg _) hz
    linarith
  have := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  omega

/-- **The enumeration**: the `n`-th entry of any stage long enough. -/
noncomputable def xiEnum (n : ℕ) : ℂ := (L (Nat.find (L_unbounded n))).getD n 0

theorem xiEnum_eq (n k : ℕ) (h : n < (L k).length) : xiEnum n = (L k)[n] := by
  have hf : n < (L (Nat.find (L_unbounded n))).length := Nat.find_spec (L_unbounded n)
  unfold xiEnum
  rw [List.getD_eq_getElem _ _ hf]
  rcases le_total (Nat.find (L_unbounded n)) k with hle | hle
  · exact (L_prefix hle).getElem hf
  · exact ((L_prefix hle).getElem h).symm

theorem takeN_xiEnum (N k : ℕ) (h : N ≤ (L k).length) : takeN xiEnum N = (L k).take N := by
  apply List.ext_getElem
  · simp [takeN, h]
  · intro i h1 h2
    simp only [takeN, List.getElem_map, List.getElem_range, List.getElem_take]
    exact xiEnum_eq i k (by simp [takeN] at h1; omega)

theorem xiEnum_zero (n : ℕ) : XiC (xiEnum n) = 0 := by
  obtain ⟨k, hk⟩ := L_unbounded n
  rw [xiEnum_eq n k hk]
  have h := (stage k).hid (L k)[n]
  have h0 : prodfac (L k) (L k)[n] = 0 :=
    (CZeroFree.prodfac_eq_zero_iff _ _).2 (List.getElem_mem hk)
  rw [h]
  change prodfac (L k) (L k)[n] * _ = 0
  rw [h0, zero_mul]

/-- **`xiEnum` is a `ZeroEnum`.** -/
theorem zeroEnum_xiEnum : ZeroEnum xiEnum := by
  refine ⟨fun n h => XiPeelComplete.XiC_C0_ne0 (h ▸ xiEnum_zero n), fun B => ?_,
    fun N => ?_, fun R hR => ?_⟩
  · refine ⟨(L ⌈B⌉₊).length, fun n hn => ?_⟩
    obtain ⟨K, hK⟩ := L_unbounded n
    have hkK : ⌈B⌉₊ ≤ K := by
      by_contra hc
      have := (L_prefix (not_le.1 hc).le).length_le
      omega
    rw [xiEnum_eq n K hK]
    exact (Nat.le_ceil B).trans (L_late hkK n hn hK)
  · obtain ⟨k, hk⟩ := L_unbounded N
    rw [takeN_xiEnum N k hk.le]
    refine (XiPeel_iff _).2 ⟨fun z => prodfac ((L k).drop N) z * (stage k).G z,
      (XiPeelComplete.prodfac_differentiable _).mul (stage k).hG, fun z => ?_⟩
    rw [(stage k).hid z, ← mul_assoc, ← prodfac_append, List.take_append_drop]
    rfl
  · refine ⟨(L ⌈R⌉₊).length, (stage ⌈R⌉₊).G, ?_, (ptcont_iff _).2 (stage _).hG.continuous,
      fun _ z _ => ⟨_, ((stage _).hG z).hasDerivAt⟩,
      fun z hz => (stage _).hne z (hz.trans_le (Nat.le_ceil R))⟩
    rw [takeN_xiEnum _ _ le_rfl, List.take_length]
    exact (stage _).hid

/-- `xiEnum` is sorted by modulus. -/
theorem xiEnum_monotone : Monotone fun n => ‖xiEnum n‖ := by
  intro n m hnm
  rcases hnm.lt_or_eq with hlt | rfl
  · obtain ⟨k, hk⟩ := L_unbounded m
    simp only
    rw [xiEnum_eq n k (lt_trans hlt hk), xiEnum_eq m k hk]
    exact List.pairwise_iff_getElem.1 (stage k).hsort n m (lt_trans hlt hk) hk hlt
  · exact le_rfl

/-- **An enumeration of the zeros of `ξ` exists, sorted by modulus.** The Rocq hypothesis
`ZeroEnum` is satisfiable. -/
theorem zeroEnum_exists : ∃ rho : ℕ → ℂ, ZeroEnum rho ∧ Monotone fun n => ‖rho n‖ :=
  ⟨xiEnum, zeroEnum_xiEnum, xiEnum_monotone⟩

/-- `∑ₙ ‖xiEnum n‖⁻²` converges and `xiEnum` is onto the zero set of `ξ`. -/
theorem xiEnum_range_summable :
    Set.range xiEnum = {z : ℂ | XiC z = 0} ∧ Summable fun n => (‖xiEnum n‖ ^ 2)⁻¹ :=
  ⟨zeroEnum_xiEnum.range_eq, zeroEnum_xiEnum.summable⟩

end TDLean.Spectral.XiZeroEnum
