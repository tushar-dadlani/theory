/-
  TDLean.Omega.AsymSumGeneral -- Schönhage's asymptotic sum inequality, general form.

  NOT a cross-verification file and NOT imported by TDLean.lean.

  **Theorem** (`asymp_sum`). If the direct sum ⟨n₁,m₁,p₁⟩ ⊕ … ⊕ ⟨n_s,m_s,p_s⟩ has an
  approximate algorithm with r products, then

      Σᵢ (nᵢ mᵢ pᵢ)^(ω/3) ≤ r.

  Summands of different shapes share one padded block format (copy c uses only its
  active nᶜ×mᶜ×pᶜ corner: `ApproxValidM`). Proof:
  * N-th powers are indexed by WORDS `w : Fin N → Fin s` (`powM`): the Brent sum of the
    power is the product of the Brent sums, so validity and error degree N·h follow;
  * words with the same letter counts μ give the same format ⟨Πnᵢ^μᵢ, Πmᵢ^μᵢ, Πpᵢ^μᵢ⟩;
    restricting to them (with a copy-dependent embedding of each active block) gives an
    ordinary direct-sum algorithm, and `asymp_sum_rect` bounds |class|·Πxᵢ^μᵢ by r^N,
    where xᵢ = (nᵢmᵢpᵢ)^(ω/3);
  * summing over words, (Σxᵢ)^N = Σ_w Π_k x_{w k} ≤ #types · r^N ≤ (N+1)^s · r^N;
  * take N-th roots and let N → ∞.
-/
import TDLean.Omega.AsymSum
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

namespace TDLean.Omega

open Finset Function Polynomial Filter Topology

variable {K : Type*} [CommRing K]

/-- A product of approximate forms is an approximate form: degrees add up. -/
theorem prod_approxForm {ι : Type*} (s : Finset ι) (h : ℕ)
    (d q : ι → K[X]) : ∃ Q : K[X], ∏ k ∈ s, (X ^ h * d k + X ^ (h + 1) * q k) =
      X ^ (s.card * h) * ∏ k ∈ s, d k + X ^ (s.card * h + 1) * Q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨d a * Q + q a * ∏ k ∈ s, d k + X * q a * Q, ?_⟩
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hQ, approxForm_mul,
      Finset.card_insert_of_notMem ha, show h + s.card * h = (s.card + 1) * h by ring]

namespace Alg

variable {S I J L σ : Type*} [Fintype σ]
variable [DecidableEq S] [DecidableEq I] [DecidableEq J] [DecidableEq L]

/-- A MASKED direct-sum algorithm: copy `c` is correct (to order ε^h) on its active
    indices `aI c`, `aJ c`, `aL c`. -/
def ApproxValidM (D : Alg K[X] (S × I) (S × J) (S × L) σ) (h : ℕ)
    (aI : S → I → Prop) (aJ : S → J → Prop) (aL : S → L → Prop) : Prop :=
  ∀ (i : S × I) (j j' : S × J) (l : S × L) (a : S × I) (b : S × L),
    i.1 = j.1 → j'.1 = l.1 → a.1 = b.1 →
    aI i.1 i.2 → aJ j.1 j.2 → aJ j'.1 j'.2 → aL l.1 l.2 → aI a.1 a.2 → aL b.1 b.2 →
    ∃ q : K[X], D.bsum i j j' l a b =
      X ^ h * (if j = j' ∧ i = a ∧ l = b then 1 else 0) + X ^ (h + 1) * q

omit [DecidableEq S] [DecidableEq I] [DecidableEq J] [DecidableEq L] in
/-- A pair map `(c, x) ↦ (f c, g c x)` is injective when `f` and every `g c` are. -/
theorem injective_dep {S' X Y : Type*} {f : S' → S} {g : S' → X → Y} (hf : Injective f)
    (hg : ∀ c, Injective (g c)) : Injective fun p : S' × X => (f p.1, g p.1 p.2) := by
  rintro ⟨c, x⟩ ⟨c', x'⟩ hxy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := hxy
  have hc := hf h1
  subst hc
  rw [hg c h2]

/-- Restricting a masked direct sum to copies `fS` and, in copy c, to an embedding of the
    active block, gives an ordinary direct-sum algorithm. -/
theorem ApproxValidM.restrictDep {S' I' J' L' : Type*}
    [DecidableEq S'] [DecidableEq I'] [DecidableEq J'] [DecidableEq L']
    {D : Alg K[X] (S × I) (S × J) (S × L) σ} {h : ℕ}
    {aI : S → I → Prop} {aJ : S → J → Prop} {aL : S → L → Prop}
    (hD : D.ApproxValidM h aI aJ aL)
    {fS : S' → S} {fI : S' → I' → I} {fJ : S' → J' → J} {fL : S' → L' → L}
    (hS : Injective fS) (hI : ∀ c, Injective (fI c)) (hJ : ∀ c, Injective (fJ c))
    (hL : ∀ c, Injective (fL c))
    (oI : ∀ c x, aI (fS c) (fI c x)) (oJ : ∀ c x, aJ (fS c) (fJ c x))
    (oL : ∀ c x, aL (fS c) (fL c x)) :
    (D.restrict (fun p => (fS p.1, fI p.1 p.2)) (fun p => (fS p.1, fJ p.1 p.2))
      (fun p => (fS p.1, fL p.1 p.2))).ApproxValidBD h := by
  intro i j j' l a b h1 h2 h3
  obtain ⟨q, hq⟩ := hD (fS i.1, fI i.1 i.2) (fS j.1, fJ j.1 j.2) (fS j'.1, fJ j'.1 j'.2)
    (fS l.1, fL l.1 l.2) (fS a.1, fI a.1 a.2) (fS b.1, fL b.1 b.2)
    (congrArg fS h1) (congrArg fS h2) (congrArg fS h3)
    (oI _ _) (oJ _ _) (oJ _ _) (oL _ _) (oI _ _) (oL _ _)
  refine ⟨q, ?_⟩
  have e1 := (injective_dep hS hI).eq_iff (a := i) (b := a)
  have e2 := (injective_dep hS hJ).eq_iff (a := j) (b := j')
  have e3 := (injective_dep hS hL).eq_iff (a := l) (b := b)
  simpa only [e1, e2, e3] using hq

/-! ## N-th powers, indexed by words -/

/-- The N-th Kronecker power, with copies, inner indices and terms indexed by words. -/
noncomputable def powM (D : Alg K[X] (S × I) (S × J) (S × L) σ) (N : ℕ) :
    Alg K[X] ((Fin N → S) × (Fin N → I)) ((Fin N → S) × (Fin N → J))
      ((Fin N → S) × (Fin N → L)) (Fin N → σ) :=
  ⟨fun t x y => ∏ k, D.U (t k) (x.1 k, x.2 k) (y.1 k, y.2 k),
   fun t x y => ∏ k, D.V (t k) (x.1 k, x.2 k) (y.1 k, y.2 k),
   fun t x y => ∏ k, D.W (t k) (x.1 k, x.2 k) (y.1 k, y.2 k)⟩

omit [DecidableEq S] [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem bsum_powM (D : Alg K[X] (S × I) (S × J) (S × L) σ) (N : ℕ)
    (i : (Fin N → S) × (Fin N → I)) (j j' : (Fin N → S) × (Fin N → J))
    (l : (Fin N → S) × (Fin N → L)) (a : (Fin N → S) × (Fin N → I))
    (b : (Fin N → S) × (Fin N → L)) :
    (D.powM N).bsum i j j' l a b = ∏ k, D.bsum (i.1 k, i.2 k) (j.1 k, j.2 k)
      (j'.1 k, j'.2 k) (l.1 k, l.2 k) (a.1 k, a.2 k) (b.1 k, b.2 k) := by
  simp only [bsum, powM, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem ApproxValidM.powM {D : Alg K[X] (S × I) (S × J) (S × L) σ} {h : ℕ}
    {aI : S → I → Prop} {aJ : S → J → Prop} {aL : S → L → Prop}
    (hD : D.ApproxValidM h aI aJ aL) (N : ℕ) :
    (D.powM N).ApproxValidM (N * h) (fun c x => ∀ k, aI (c k) (x k))
      (fun c x => ∀ k, aJ (c k) (x k)) (fun c x => ∀ k, aL (c k) (x k)) := by
  intro i j j' l a b h1 h2 h3 m1 m2 m3 m4 m5 m6
  have hk : ∀ k : Fin N, ∃ q : K[X], D.bsum (i.1 k, i.2 k) (j.1 k, j.2 k) (j'.1 k, j'.2 k)
      (l.1 k, l.2 k) (a.1 k, a.2 k) (b.1 k, b.2 k) =
      X ^ h * (if (j.1 k, j.2 k) = (j'.1 k, j'.2 k) ∧ (i.1 k, i.2 k) = (a.1 k, a.2 k) ∧
        (l.1 k, l.2 k) = (b.1 k, b.2 k) then 1 else 0) + X ^ (h + 1) * q := fun k =>
    hD _ _ _ _ _ _ (congrFun h1 k) (congrFun h2 k) (congrFun h3 k)
      (m1 k) (m2 k) (m3 k) (m4 k) (m5 k) (m6 k)
  choose q hq using hk
  obtain ⟨Q, hQ⟩ := prod_approxForm (K := K) Finset.univ h _ q
  refine ⟨Q, ?_⟩
  rw [bsum_powM, Finset.prod_congr rfl fun k _ => hq k, hQ, Finset.card_univ,
    Fintype.card_fin, Finset.prod_boole]
  congr 2
  simp only [Finset.mem_univ, true_implies, Prod.mk.injEq]
  apply if_congr _ rfl rfl
  constructor
  · intro H
    refine ⟨Prod.ext (funext fun k => (H k).1.1) (funext fun k => (H k).1.2),
      Prod.ext (funext fun k => (H k).2.1.1) (funext fun k => (H k).2.1.2),
      Prod.ext (funext fun k => (H k).2.2.1) (funext fun k => (H k).2.2.2)⟩
  · rintro ⟨rfl, rfl, rfl⟩ k
    simp

end Alg

/-! ## Words and their letter counts -/

/-- How many times each letter occurs in a word. -/
def cnt {N s : ℕ} (w : Fin N → Fin s) (i : Fin s) : ℕ := (univ.filter fun k => w k = i).card

theorem prod_word {M : Type*} [CommMonoid M] {N s : ℕ} (w : Fin N → Fin s) (f : Fin s → M) :
    ∏ k, f (w k) = ∏ i, f i ^ cnt w i := by
  rw [← Finset.prod_fiberwise' univ w f]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_const _

theorem prod_class {M : Type*} [CommMonoid M] {N s : ℕ} {w v : Fin N → Fin s}
    (hv : cnt v = cnt w) (f : Fin s → M) : ∏ k, f (v k) = ∏ k, f (w k) := by
  rw [prod_word, prod_word, hv]

theorem cnt_le {N s : ℕ} (w : Fin N → Fin s) (i : Fin s) : cnt w i ≤ N := by
  simpa using Finset.card_filter_le (univ : Finset (Fin N)) (fun k => w k = i)

/-! ## The bound for one class of words -/

section General

variable {K : Type*} [Field K]

/-- For every word w, the words with the same letter counts give |class| copies of one
    format, so `|class| · Π_k x_{w k} ≤ r^N` with xᵢ = (nᵢmᵢpᵢ)^(ω/3). -/
theorem class_bound {s : ℕ} (n m p : Fin s → ℕ) {nb mb pb r h : ℕ}
    (hn : ∀ i, n i ≤ nb) (hm : ∀ i, m i ≤ mb) (hp : ∀ i, p i ≤ pb) (hr : 1 ≤ r)
    {D : Alg K[X] (Fin s × Fin nb) (Fin s × Fin mb) (Fin s × Fin pb) (Fin r)}
    (hD : D.ApproxValidM h (fun c x => (x : ℕ) < n c) (fun c x => (x : ℕ) < m c)
      (fun c x => (x : ℕ) < p c)) (N : ℕ) (w : Fin N → Fin s) :
    (Fintype.card {v : Fin N → Fin s // cnt v = cnt w} : ℝ) *
      ∏ k, ((n (w k) * m (w k) * p (w k) : ℕ) : ℝ) ^ (omega K / 3) ≤ (r : ℝ) ^ N := by
  obtain ⟨Pn, hPn⟩ : ∃ x, x = ∏ k, n (w k) := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ x, x = ∏ k, m (w k) := ⟨_, rfl⟩
  obtain ⟨Pp, hPp⟩ : ∃ x, x = ∏ k, p (w k) := ⟨_, rfl⟩
  have hprod : ∏ k, ((n (w k) * m (w k) * p (w k) : ℕ) : ℝ) ^ (omega K / 3) =
      ((Pn * Pm * Pp : ℕ) : ℝ) ^ (omega K / 3) := by
    rw [Real.finset_prod_rpow _ _ (fun _ _ => by positivity), hPn, hPm, hPp,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    push_cast
    rfl
  rw [hprod]
  set T := {v : Fin N → Fin s // cnt v = cnt w}
  have hT1 : 1 ≤ Fintype.card T := Fintype.card_pos_iff.mpr ⟨⟨w, rfl⟩⟩
  have hω3 : 0 < omega K / 3 := by linarith [two_le_omega (K := K)]
  by_cases hk : 2 ≤ Fintype.card T * (Pn * Pm * Pp)
  · -- The class algorithm: copies = words of the class, inner = the active blocks.
    have eT : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
    let fS : Fin (Fintype.card T) → (Fin N → Fin s) := fun a => (eT a).1
    have hS : Injective fS := Subtype.val_injective.comp eT.injective
    have blk : ∀ (f : Fin s → ℕ) (P : ℕ), P = ∏ k, f (w k) → ∀ a : Fin (Fintype.card T),
        Fin P ≃ ∀ k, Fin (f ((eT a).1 k)) := fun f P hP a =>
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_pi]; simp only [Fintype.card_fin]
        rw [hP, prod_class (eT a).2 f])).symm
    let fI : Fin (Fintype.card T) → Fin Pn → (Fin N → Fin nb) :=
      fun a x k => Fin.castLE (hn _) (blk n Pn hPn a x k)
    let fJ : Fin (Fintype.card T) → Fin Pm → (Fin N → Fin mb) :=
      fun a x k => Fin.castLE (hm _) (blk m Pm hPm a x k)
    let fL : Fin (Fintype.card T) → Fin Pp → (Fin N → Fin pb) :=
      fun a x k => Fin.castLE (hp _) (blk p Pp hPp a x k)
    have inj : ∀ (f : Fin s → ℕ) (b : ℕ) (hb : ∀ i, f i ≤ b) (P : ℕ) (hP : P = ∏ k, f (w k))
        (a : Fin (Fintype.card T)),
        Injective fun x : Fin P => fun k => Fin.castLE (hb ((eT a).1 k)) (blk f P hP a x k) :=
      fun f b hb P hP a x y hxy => (blk f P hP a).injective
        (funext fun k => Fin.castLE_injective _ (congrFun hxy k))
    have hB := (hD.powM N).restrictDep hS (inj n nb hn Pn hPn) (inj m mb hm Pm hPm)
      (inj p pb hp Pp hPp) (fun a x k => (blk n Pn hPn a x k).isLt)
      (fun a x k => (blk m Pm hPm a x k).isLt) (fun a x k => (blk p Pp hPp a x k).isLt)
    have eR : (Fin N → Fin r) ≃ Fin (r ^ N) := Fintype.equivFinOfCardEq (by simp)
    have := asymp_sum_rect (K := K) hk (Nat.one_le_pow _ _ hr) (hB.reindex eR)
    simpa using this
  · -- Degenerate: |class| · product ≤ 1.
    push_neg at hk
    have hP : Pn * Pm * Pp ≤ 1 := by nlinarith
    have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast hr)
    interval_cases hPv : (Pn * Pm * Pp)
    · simp only [Nat.cast_zero, Real.zero_rpow hω3.ne', mul_zero]
      positivity
    · have : Fintype.card T = 1 := by omega
      rw [this]
      simp only [Nat.cast_one, Real.one_rpow, one_mul]
      exact hr1

/-- **Schönhage's asymptotic sum inequality.** If the direct sum of ⟨nᵢ, mᵢ, pᵢ⟩
    (i < s) has an approximate algorithm with r products, then Σᵢ (nᵢmᵢpᵢ)^(ω/3) ≤ r.
    Summands share a padded format `Fin nb × Fin mb × Fin pb`; copy c uses its
    `n c × m c × p c` corner. -/
theorem asymp_sum {s : ℕ} (n m p : Fin s → ℕ) {nb mb pb r h : ℕ}
    (hn : ∀ i, n i ≤ nb) (hm : ∀ i, m i ≤ mb) (hp : ∀ i, p i ≤ pb) (hr : 1 ≤ r)
    {D : Alg K[X] (Fin s × Fin nb) (Fin s × Fin mb) (Fin s × Fin pb) (Fin r)}
    (hD : D.ApproxValidM h (fun c x => (x : ℕ) < n c) (fun c x => (x : ℕ) < m c)
      (fun c x => (x : ℕ) < p c)) :
    ∑ i, ((n i * m i * p i : ℕ) : ℝ) ^ (omega K / 3) ≤ r := by
  set x : Fin s → ℝ := fun i => ((n i * m i * p i : ℕ) : ℝ) ^ (omega K / 3)
  have hx0 : ∀ i, 0 ≤ x i := fun i => by positivity
  set X0 := ∑ i, x i
  have hX0 : 0 ≤ X0 := Finset.sum_nonneg fun i _ => hx0 i
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  -- (Σ x)^N ≤ (N+1)^s · r^N for every N.
  have key : ∀ N : ℕ, X0 ^ N ≤ ((N : ℝ) + 1) ^ s * (r : ℝ) ^ N := by
    intro N
    have hpow : X0 ^ N = ∑ w : Fin N → Fin s, ∏ k, x (w k) := by
      rw [show X0 ^ N = ∏ _k : Fin N, ∑ i, x i by simp [X0]]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [hpow]
    -- group the words by their letter counts
    have hfib : ∑ w : Fin N → Fin s, ∏ k, x (w k) =
        ∑ μ ∈ univ.image (cnt (N := N) (s := s)),
          ∑ w ∈ univ.filter (fun w : Fin N → Fin s => cnt w = μ), ∏ k, x (w k) :=
      (Finset.sum_fiberwise_of_maps_to (fun w _ => Finset.mem_image_of_mem _ (mem_univ w))
        _).symm
    rw [hfib]
    have hcls : ∀ μ ∈ univ.image (cnt (N := N) (s := s)),
        ∑ w ∈ univ.filter (fun w : Fin N → Fin s => cnt w = μ), ∏ k, x (w k) ≤ (r : ℝ) ^ N := by
      intro μ hμ
      obtain ⟨w0, -, rfl⟩ := Finset.mem_image.mp hμ
      have hconst : ∀ w ∈ univ.filter (fun w : Fin N → Fin s => cnt w = cnt w0),
          ∏ k, x (w k) = ∏ k, x (w0 k) := fun w hw =>
        prod_class (Finset.mem_filter.mp hw).2 x
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (univ.filter (fun w : Fin N → Fin s => cnt w = cnt w0)).card =
          Fintype.card {v : Fin N → Fin s // cnt v = cnt w0} := by
        rw [Fintype.card_subtype]
      rw [hcard]
      exact class_bound n m p hn hm hp hr hD N w0
    refine (Finset.sum_le_sum hcls).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    -- at most (N+1)^s letter-count vectors
    have hsub : univ.image (cnt (N := N) (s := s)) ⊆
        Fintype.piFinset fun _ : Fin s => Finset.range (N + 1) := by
      intro μ hμ
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hμ
      simp only [Fintype.mem_piFinset, Finset.mem_range]
      exact fun i => Nat.lt_succ_of_le (cnt_le w i)
    have := Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at this
    simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  -- Take N-th roots: log X0 ≤ s·log(N+1)/N + log r → log r.
  rcases hX0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact hr0.le
  have hlog : ∀ N : ℕ, 1 ≤ N →
      Real.log X0 ≤ s * (Real.log (N * 1 + 1) / N) + Real.log r := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have := Real.log_le_log (by positivity) (key N)
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow] at this
    have e : ((N : ℝ) + 1) = N * 1 + 1 := by ring
    rw [e] at this
    rw [show (s : ℝ) * (Real.log (N * 1 + 1) / N) + Real.log r =
        ((s : ℝ) * Real.log (N * 1 + 1) + N * Real.log r) / N by field_simp,
      le_div_iff₀ hNpos]
    linarith
  have hlim : Tendsto (fun N : ℕ => s * (Real.log (N * 1 + 1) / N) + Real.log r) atTop
      (𝓝 (Real.log r)) := by
    have := ((tendsto_log_lin_div 1).const_mul (s : ℝ)).add_const (Real.log r)
    simpa using this
  have hle : Real.log X0 ≤ Real.log r :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, hlog⟩)
  exact (Real.log_le_log_iff hpos hr0).mp hle

end General

end TDLean.Omega
