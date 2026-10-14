/-
  TDLean.Spectral.ZetaSquareAnalytic

  ORACLE: spectral-theory/ZetaSquareAnalytic.v

  WHAT IS PROVED. `∑_{n≤N} τ(n)/n² → ζ(2)²` over the reals, `ζ(2) = Lz` the limit of
  `ZetaConverge.zpart` (Rocq `proj1_sig zeta2_converges`), by the hyperbola squeeze:
  * finite-sum toolkit over `Rlsum` (`Rlsum_scale`, `Rlsum_prodsep`, `Rlsum_const`,
    `Rlsum_perm`, `Rlsum_map_flat_map`), the pair weight `w (a, b) = 1/a² · 1/b²`
    (`w_nonneg`, `rr_mul`), removal and inclusion (`remove_nodup_p`, `sum_remove_w`,
    `incl_sum_le_w`), three convergence helpers (`Un_cv_eventually_eq`, `Un_cv_reindex`,
    `squeeze_const_upper`);
  * `box M = (∑_{a≤M} 1/a²)²` (`box_sq`), `box(⌊√N⌋) ≤ Spart N ≤ box N ≤ Lz²`
    (`box_lower`, `Spart_le_box`, `box_le_Lz2`, `Spart_upper`, `SM_le_Lz`), `∑_{a≤M} 1/a² → Lz`
    (`SM_cv`), `box(⌊√N⌋) → Lz²` (`low_cv`), hence `Spart N → Lz²` (`zeta_two_sq_hyperbola`);
  * the τ bridge: `Spart N = Dpart N = ∑_{n=1}^{N} τ(n)/n²` (`divpairs_sum`,
    `NoDup_flat_map_disjoint`, `pairbox_perm`, `Spart_eq_Dpart`), so `Dpart N → Lz²`
    (`zeta_two_sq_tau`, umbrella `zeta_square_analytic`).
  All 29 Rocq results are ported with their names.

  TRANSCRIPTION. `Un_cv u l` is `Tendsto u atTop (𝓝 l)` (`CoqReals.Un_cv_iff`, exact);
  `proj1_sig zeta2_converges` is `Lz := Classical.choose ZetaConverge.zeta2_converges`;
  `Rlsum`, `rr`, `seqsum_zpart` are wave 2's `RecipSquareBound`; `seq 1 M` is
  `List.range' 1 M`, `list_prod` is `×ˢ`, `Permutation` is `List.Perm`, `NoDup` is
  `List.Nodup`, `incl` is `⊆`, `flat_map` is `List.flatMap`; Rocq's `remove pnat_eq_dec`,
  `pnat_eq_dec`, `divisors`, `taun`, `divpairs` and the ℕ-pair list `pairbox` are the very same
  objects as in wave 11's `ZetaSquareConstructive` (the list lemmas `remove_nodup_p`,
  `NoDup_flat_map_disjoint`, `pairbox_perm` are reused from there).

  MATHLIB / REPOSITORY IDENTIFICATIONS.
  * `Lz = Re (TDLean.Zeta.zetaSeries 2) = Re (TDLean.Zeta.zetaCont 2) = π²/6`
    (`Lz_eq_zetaSeries`, `Lz_eq_zetaCont`, `Lz_eq_pi_sq_div_six`, via the from-scratch Basel
    `BaselZeta.basel_choose`) and `= ZetaConstructive.zeta2c` (`Lz_eq_zeta2c`): this file's
    analytic limit is the constructive one of wave 11/12.
  * `taun = σ₀` (mathlib `ArithmeticFunction.sigma 0`; `ZetaSquareConstructive.taun_eq_sigma`)
    `= DirichletDivisor.dtau = 1 ∗ 1` (`taun_eq_dtau`), and mathlib's `ζ * ζ = σ 0`
    (`zeta_mul_zeta_eq_sigma_zero`).
  * `Dpart N = ∑_{i<N} σ₀(i+1)/(i+1)²` (`Dpart_eq_sum`), so the theorem is the unconditional
    `HasSum (σ₀(n+1)/(n+1)²) (Lz²)` (`hasSum_sigma_zero_div_sq`), `= (π²/6)² = π⁴/36`
    (`hasSum_sigma_zero_div_sq_pi`, matching wave 12's `ZetaMasterConstructive.zeta_arc_pi`).
  * Beyond Rocq, the whole Dirichlet-series identity: for `Re s > 1`,
    `HasSum (n ↦ σ₀(n)/n^s) (ζ(s)²)` with `ζ = TDLean.Zeta.zetaSeries`
    (`hasSum_sigma_zero_cpow`) and `= zetaCont s ^ 2` (`hasSum_sigma_zero_cpow_zetaCont`), by
    the absolutely convergent product `∑_{a,b} a^{−s} b^{−s}` summed along the fibres `ab = n`
    (`HasSum.tsum_fiberwise`); `s = 2` recovers the Rocq theorem (`hasSum_sigma_zero_two`).
    No `LSeries` is used.

  FINDINGS. All true as stated; nothing vacuous. The Rocq header's "ζ(2)'s value π²/6 is out
  of scope" holds for the Rocq file; here the value is attached through `BaselZeta`. The Rocq
  file is the `s = 2` instance only ("analytic" means over `R` as opposed to the constructive
  `CReal` of `ZetaSquareConstructive`). Rocq: classical Reals axioms; Lean `[propext,
  Classical.choice, Quot.sound]`. Nothing about zeros of ζ.
-/
import TDLean.Spectral.RecipSquareBound
import TDLean.Spectral.ZetaSquareConstructive
import TDLean.Spectral.ZetaMasterConstructive
import TDLean.Spectral.DirichletDivisor
import TDLean.Spectral.BaselZeta
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace TDLean.Spectral.ZetaSquareAnalytic

open Filter Topology TDLean.Spectral.ZetaConverge TDLean.Spectral.RecipSquareBound
open TDLean.Spectral.ZetaSquareConstructive (taun divpairs remove mem_range'_one)
open TDLean.Spectral.Totient (divisors mem_divisors)

/-- Rocq `proj1_sig zeta2_converges`: the limit of `∑_{k≤N} 1/(k+1)²`. -/
noncomputable def Lz : ℝ := Classical.choose zeta2_converges

theorem Lz_tendsto : Tendsto zpart atTop (𝓝 Lz) := Classical.choose_spec zeta2_converges

/-! ## Part 0 — real-sum helpers and small convergence lemmas -/

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : rr_mul. -/
theorem rr_mul (a b : ℕ) : rr (a * b) = rr a * rr b := by
  simp only [rr, Nat.cast_mul, mul_pow, mul_inv]

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : Rlsum_scale. -/
theorem Rlsum_scale {A : Type*} (c : ℝ) (f : A → ℝ) (l : List A) :
    Rlsum (l.map fun x => c * f x) = c * Rlsum (l.map f) := by
  rw [Rlsum_eq_sum, Rlsum_eq_sum, List.sum_map_mul_left]

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : Rlsum_prodsep. -/
theorem Rlsum_prodsep {A B : Type*} (f : A → ℝ) (g : B → ℝ) (l1 : List A) (l2 : List B) :
    Rlsum ((l1 ×ˢ l2).map fun ab => f ab.1 * g ab.2) = Rlsum (l1.map f) * Rlsum (l2.map g) := by
  induction l1 with
  | nil => simp [Rlsum]
  | cons a l1 ih =>
    rw [List.product_cons, List.map_append, Rlsum_app, ih, List.map_map]
    simp only [Function.comp_def]
    rw [Rlsum_scale (f a) g l2]
    simp only [List.map_cons, Rlsum_cons]; ring

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : Rlsum_const. -/
theorem Rlsum_const {A : Type*} (h : A → ℝ) (l : List A) (c : ℝ) (H : ∀ x ∈ l, h x = c) :
    Rlsum (l.map h) = (l.length : ℝ) * c := by
  induction l with
  | nil => simp [Rlsum]
  | cons a l ih =>
    rw [List.map_cons, Rlsum_cons, H a (by simp), ih fun x hx => H x (by simp [hx]),
      List.length_cons]; push_cast; ring

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : Rlsum_perm. -/
theorem Rlsum_perm (l l' : List ℝ) (H : l.Perm l') : Rlsum l = Rlsum l' := by
  rw [Rlsum_eq_sum, Rlsum_eq_sum]; exact H.sum_eq

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : Rlsum_map_flat_map. -/
theorem Rlsum_map_flat_map {A B : Type*} (g : B → ℝ) (h : A → List B) (l : List A) :
    Rlsum ((l.flatMap h).map g) = Rlsum (l.map fun a => Rlsum ((h a).map g)) := by
  induction l with
  | nil => simp [Rlsum]
  | cons a l ih => rw [List.flatMap_cons, List.map_append, Rlsum_app, ih]; rfl

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : w. The pair weight `1/a² · 1/b²`. -/
noncomputable def w (ab : ℕ × ℕ) : ℝ := rr ab.1 * rr ab.2

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : w_nonneg. -/
theorem w_nonneg (ab : ℕ × ℕ) : 0 ≤ w ab := mul_nonneg (rr_nonneg _) (rr_nonneg _)

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : remove_nodup_p. -/
theorem remove_nodup_p (x : ℕ × ℕ) (l : List (ℕ × ℕ)) (H : l.Nodup) : (remove x l).Nodup :=
  ZetaSquareConstructive.remove_nodup_p x l H

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : sum_remove_w. -/
theorem sum_remove_w (r : ℕ × ℕ) (l : List (ℕ × ℕ)) (hin : r ∈ l) (hnd : l.Nodup) :
    Rlsum (l.map w) = w r + Rlsum ((remove r l).map w) := by
  have hp : l.Perm (r :: remove r l) := by
    have := List.perm_cons_erase hin
    rwa [hnd.erase_eq_filter] at this
  rw [Rlsum_perm _ _ (hp.map w), List.map_cons, Rlsum_cons]

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : incl_sum_le_w.
A duplicate-free list contained in `Rs` has `w`-sum at most that of `Rs`. -/
theorem incl_sum_le_w (Rs L : List (ℕ × ℕ)) (hnd : L.Nodup) (hincl : L ⊆ Rs) :
    Rlsum (L.map w) ≤ Rlsum (Rs.map w) := by
  obtain ⟨l', hperm, hsub⟩ := List.subperm_of_subset hnd hincl
  rw [← Rlsum_perm _ _ (hperm.map w), Rlsum_eq_sum, Rlsum_eq_sum]
  exact (hsub.map w).sum_le_sum
    (by simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact w_nonneg x)

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : Un_cv_eventually_eq. -/
theorem Un_cv_eventually_eq (u v : ℕ → ℝ) (L : ℝ) (K : ℕ) (heq : ∀ n, K ≤ n → u n = v n)
    (hv : Tendsto v atTop (𝓝 L)) : Tendsto u atTop (𝓝 L) :=
  hv.congr' (eventually_atTop.2 ⟨K, fun n hn => (heq n hn).symm⟩)

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : Un_cv_reindex. -/
theorem Un_cv_reindex (u : ℕ → ℝ) (L : ℝ) (phi : ℕ → ℕ) (hu : Tendsto u atTop (𝓝 L))
    (hdiv : ∀ m, ∃ K, ∀ n, K ≤ n → m ≤ phi n) : Tendsto (fun n => u (phi n)) atTop (𝓝 L) :=
  hu.comp (tendsto_atTop.2 fun m => eventually_atTop.2 (hdiv m))

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : squeeze_const_upper. -/
theorem squeeze_const_upper (a u : ℕ → ℝ) (L : ℝ) (ha : Tendsto a atTop (𝓝 L))
    (hlo : ∀ N, a N ≤ u N) (hhi : ∀ N, u N ≤ L) : Tendsto u atTop (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le ha tendsto_const_nhds hlo hhi

/-! ## Part 1 — the hyperbola squeeze: `∑_{ab≤N} 1/(ab)² → ζ(2)²` -/

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : box. `∑_{a,b ≤ M} w(a,b)`. -/
noncomputable def box (M : ℕ) : ℝ := Rlsum ((List.range' 1 M ×ˢ List.range' 1 M).map w)

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : pairbox. `{(a, b) ∈ [1,N]² : ab ≤ N}`
(the same list as `ZetaSquareConstructive.pairboxQ`). -/
def pairbox (N : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 N ×ˢ List.range' 1 N).filter fun ab => decide (ab.1 * ab.2 ≤ N)

theorem pairbox_eq (N : ℕ) : pairbox N = ZetaSquareConstructive.pairboxQ N := rfl

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : Spart. -/
noncomputable def Spart (N : ℕ) : ℝ := Rlsum ((pairbox N).map w)

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : box_sq. -/
theorem box_sq (M : ℕ) :
    box M = Rlsum ((List.range' 1 M).map rr) * Rlsum ((List.range' 1 M).map rr) :=
  Rlsum_prodsep rr rr _ _

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : box_lower. -/
theorem box_lower (N : ℕ) : box (Nat.sqrt N) ≤ Spart N := by
  refine incl_sum_le_w _ _ ((List.nodup_range' ..).product (List.nodup_range' ..)) ?_
  rintro ⟨a, b⟩ hab
  rw [List.mem_product, mem_range'_one, mem_range'_one] at hab
  have hs := Nat.sqrt_le_self N
  have hsq := Nat.sqrt_le N
  simp only [pairbox, List.mem_filter, List.mem_product, mem_range'_one]
  refine ⟨⟨⟨hab.1.1, by omega⟩, ⟨hab.2.1, by omega⟩⟩, decide_eq_true ?_⟩
  exact (Nat.mul_le_mul hab.1.2 hab.2.2).trans hsq

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : Rlsum_map_rr_nonneg. -/
theorem Rlsum_map_rr_nonneg (l : List ℕ) : 0 ≤ Rlsum (l.map rr) := by
  rw [Rlsum_eq_sum]
  exact List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact rr_nonneg x)

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : SM_le_Lz. -/
theorem SM_le_Lz (M : ℕ) : Rlsum ((List.range' 1 M).map rr) ≤ Lz := by
  rcases M with _ | M
  · simpa [Rlsum] using Lz_nonneg Lz_tendsto
  · rw [seqsum_zpart]; exact zpart_growing.ge_of_tendsto Lz_tendsto M

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : box_le_Lz2. -/
theorem box_le_Lz2 (M : ℕ) : box M ≤ Lz * Lz := by
  rw [box_sq]
  exact mul_le_mul (SM_le_Lz M) (SM_le_Lz M) (Rlsum_map_rr_nonneg _)
    ((Rlsum_map_rr_nonneg _).trans (SM_le_Lz M))

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : Spart_le_box. -/
theorem Spart_le_box (N : ℕ) : Spart N ≤ box N :=
  incl_sum_le_w _ _ (((List.nodup_range' ..).product (List.nodup_range' ..)).filter _)
    fun _ h => (List.mem_filter.1 h).1

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : Spart_upper. -/
theorem Spart_upper (N : ℕ) : Spart N ≤ Lz * Lz := (Spart_le_box N).trans (box_le_Lz2 N)

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : SM_cv. `∑_{a=1}^{M} 1/a² → Lz`. -/
theorem SM_cv : Tendsto (fun M => Rlsum ((List.range' 1 M).map rr)) atTop (𝓝 Lz) := by
  refine Un_cv_eventually_eq _ (fun M => zpart (M - 1)) Lz 1 (fun M hM => ?_) ?_
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; exact seqsum_zpart m
  · exact Un_cv_reindex zpart Lz (fun M => M - 1) Lz_tendsto fun m => ⟨m + 1, fun n hn => by
      change m ≤ n - 1; omega⟩

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : low_cv. `box(⌊√N⌋) → Lz²`. -/
theorem low_cv : Tendsto (fun N => box (Nat.sqrt N)) atTop (𝓝 (Lz * Lz)) := by
  have hsq : ∀ m, ∃ K, ∀ n, K ≤ n → m ≤ Nat.sqrt n := fun m => ⟨m * m, fun n hn => by
    rw [← Nat.sqrt_eq m]; exact Nat.sqrt_le_sqrt hn⟩
  refine Un_cv_eventually_eq _ (fun N => Rlsum ((List.range' 1 (Nat.sqrt N)).map rr) *
    Rlsum ((List.range' 1 (Nat.sqrt N)).map rr)) _ 0 (fun N _ => box_sq _) ?_
  have h := Un_cv_reindex _ _ Nat.sqrt SM_cv hsq
  exact h.mul h

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : zeta_two_sq_hyperbola.
`∑_{ab ≤ N} 1/(ab)² → ζ(2)²`. -/
theorem zeta_two_sq_hyperbola : Tendsto Spart atTop (𝓝 (Lz * Lz)) :=
  squeeze_const_upper _ Spart _ low_cv box_lower Spart_upper

/-! ## Part 2 — the τ bridge: `Spart N = ∑_{n≤N} τ(n)/n²` -/

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : Dpart. `∑_{n=1}^{N} τ(n)/n²`. -/
noncomputable def Dpart (N : ℕ) : ℝ := Rlsum ((List.range' 1 N).map fun n => (taun n : ℝ) * rr n)

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : divpairs_sum. -/
theorem divpairs_sum (n : ℕ) (_hn : 1 ≤ n) :
    Rlsum ((divpairs n).map w) = (taun n : ℝ) * rr n := by
  rw [divpairs, List.map_map]
  refine Rlsum_const _ _ _ fun d hd => ?_
  obtain ⟨hdn, _⟩ := mem_divisors.1 hd
  simp only [Function.comp, w]
  rw [← rr_mul, Nat.mul_div_cancel' hdn]

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : NoDup_flat_map_disjoint. -/
theorem NoDup_flat_map_disjoint {A B : Type*} (f : A → List B) (l : List A) (hnd : l.Nodup)
    (hnda : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a1 a2 x, a1 ∈ l → a2 ∈ l → x ∈ f a1 → x ∈ f a2 → a1 = a2) :
    (l.flatMap f).Nodup :=
  ZetaSquareConstructive.NoDup_flat_map_disjoint f l hnd hnda hdisj

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : pairbox_perm. -/
theorem pairbox_perm (N : ℕ) : (pairbox N).Perm ((List.range' 1 N).flatMap divpairs) :=
  ZetaSquareConstructive.pairbox_perm N

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : Spart_eq_Dpart. -/
theorem Spart_eq_Dpart (N : ℕ) : Spart N = Dpart N := by
  rw [Spart, Dpart, Rlsum_perm _ _ ((pairbox_perm N).map w), Rlsum_map_flat_map]
  congr 1
  refine List.map_congr_left fun n hn => divpairs_sum n ?_
  exact (mem_range'_one.1 hn).1

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : zeta_two_sq_tau.
`∑_{n≤N} τ(n)/n² → ζ(2)²`. -/
theorem zeta_two_sq_tau : Tendsto Dpart atTop (𝓝 (Lz * Lz)) :=
  Un_cv_eventually_eq Dpart Spart _ 0 (fun N _ => (Spart_eq_Dpart N).symm) zeta_two_sq_hyperbola

/-- ORACLE: spectral-theory/ZetaSquareAnalytic.v : zeta_square_analytic. -/
theorem zeta_square_analytic :
    Tendsto Spart atTop (𝓝 (Lz * Lz)) ∧ (∀ N, Spart N = Dpart N) ∧
      Tendsto Dpart atTop (𝓝 (Lz * Lz)) :=
  ⟨zeta_two_sq_hyperbola, Spart_eq_Dpart, zeta_two_sq_tau⟩

/-! ## Identifications -/

/-- `Lz = Re ζ(2)` for the repository's `TDLean.Zeta.zetaSeries`. -/
theorem Lz_eq_zetaSeries : Lz = (TDLean.Zeta.zetaSeries 2).re :=
  tendsto_nhds_unique Lz_tendsto zpart_tendsto_zetaSeries_two

/-- `Lz = Re ζ(2)` for the repository's continuation `TDLean.Zeta.zetaCont`. -/
theorem Lz_eq_zetaCont : Lz = (TDLean.Zeta.zetaCont 2).re := by
  rw [TDLean.Zeta.zetaCont_eq_zetaSeries (by norm_num), Lz_eq_zetaSeries]

/-- `Lz = π²/6` (the repository's from-scratch Basel). -/
theorem Lz_eq_pi_sq_div_six : Lz = Real.pi ^ 2 / 6 := BaselZeta.basel_choose

/-- The analytic limit is the constructive one of `ZetaConstructive`. -/
theorem Lz_eq_zeta2c : Lz = ZetaConstructive.zeta2c := by
  rw [Lz_eq_zetaSeries, ZetaConstructive.zeta2c_eq_zetaSeries]

/-- `τ = DirichletDivisor.dtau` (`= 1 ∗ 1`). -/
theorem taun_eq_dtau (n : ℕ) : (taun n : ℤ) = DirichletDivisor.dtau n := by
  rw [DirichletDivisor.dtau_eq_sigma_zero, ZetaSquareConstructive.taun_eq_sigma]

/-- mathlib's Dirichlet convolution: `ζ * ζ = σ₀`. -/
theorem zeta_mul_zeta_eq_sigma_zero :
    (ArithmeticFunction.zeta : ArithmeticFunction ℕ) * ArithmeticFunction.zeta =
      ArithmeticFunction.sigma 0 := by
  rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]

/-- `Dpart N = ∑_{i<N} σ₀(i+1)/(i+1)²`. -/
theorem Dpart_eq_sum (N : ℕ) :
    Dpart N = ∑ i ∈ Finset.range N,
      (ArithmeticFunction.sigma 0 (i + 1) : ℝ) / ((i : ℝ) + 1) ^ 2 := by
  rw [Dpart, Rlsum_eq_sum, List.range'_eq_map_range, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp, rr, ZetaSquareConstructive.taun_eq_sigma]
  rw [add_comm 1 i]; push_cast; ring

/-- **`∑ σ₀(n)/n² = ζ(2)²`** as an unconditional sum over `ℝ`. -/
theorem hasSum_sigma_zero_div_sq :
    HasSum (fun i : ℕ => (ArithmeticFunction.sigma 0 (i + 1) : ℝ) / ((i : ℝ) + 1) ^ 2)
      (Lz ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity), sq]
  exact zeta_two_sq_tau.congr fun N => Dpart_eq_sum N

/-- `∑ σ₀(n)/n² = (π²/6)² = π⁴/36`. -/
theorem hasSum_sigma_zero_div_sq_pi :
    HasSum (fun i : ℕ => (ArithmeticFunction.sigma 0 (i + 1) : ℝ) / ((i : ℝ) + 1) ^ 2)
      (Real.pi ^ 4 / 36) := by
  have h := hasSum_sigma_zero_div_sq
  rw [Lz_eq_pi_sq_div_six] at h
  convert h using 1; ring

/-! ## Beyond Rocq: `ζ(s)² = ∑ σ₀(n) n^{−s}` for `Re s > 1` -/

/-- The fibre sum of `a^{−s} b^{−s}` over `ab = n` is `σ₀(n) n^{−s}`. -/
theorem fibre_sum (s : ℂ) (hs : s ≠ 0) (n : ℕ) :
    ∑' b : (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {n},
        (1 / ((b.1.1 : ℕ) : ℂ) ^ s) * (1 / ((b.1.2 : ℕ) : ℂ) ^ s)
      = (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ s := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : ∀ b : (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {0},
        (1 / ((b.1.1 : ℕ) : ℂ) ^ s) * (1 / ((b.1.2 : ℕ) : ℂ) ^ s) = 0 := by
      rintro ⟨⟨a, b⟩, hab⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mul_eq_zero] at hab
      rcases hab with rfl | rfl <;> simp [Complex.zero_cpow hs]
    rw [tsum_congr this, tsum_zero]; simp
  · rw [show (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {n} = ↑n.divisorsAntidiagonal by ext; simp [hn],
      Finset.tsum_subtype' n.divisorsAntidiagonal
        fun p : ℕ × ℕ => (1 / ((p.1 : ℕ) : ℂ) ^ s) * (1 / ((p.2 : ℕ) : ℂ) ^ s)]
    have hterm : ∀ p ∈ n.divisorsAntidiagonal,
        (1 / ((p.1 : ℕ) : ℂ) ^ s) * (1 / ((p.2 : ℕ) : ℂ) ^ s) = 1 / (n : ℂ) ^ s := by
      intro p hp
      rw [← (Nat.mem_divisorsAntidiagonal.1 hp).1, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, one_div_mul_one_div]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, ArithmeticFunction.sigma_zero_apply,
      ← Nat.map_div_right_divisors, Finset.card_map, nsmul_eq_mul, mul_one_div]

/-- **`ζ(s)² = ∑_{n≥1} σ₀(n) n^{−s}`** for `Re s > 1` (`ζ = TDLean.Zeta.zetaSeries`). -/
theorem hasSum_sigma_zero_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ s)
      (TDLean.Zeta.zetaSeries s ^ 2) := by
  have hf := TDLean.Zeta.summable_zetaTerm hs
  have hz : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ s) (TDLean.Zeta.zetaSeries s) := hf.hasSum
  have hn : Summable fun n : ℕ => ‖1 / (n : ℂ) ^ s‖ := summable_norm_iff.2 hf
  have hprod : HasSum (fun p : ℕ × ℕ => (1 / ((p.1 : ℕ) : ℂ) ^ s) * (1 / ((p.2 : ℕ) : ℂ) ^ s))
      (TDLean.Zeta.zetaSeries s * TDLean.Zeta.zetaSeries s) :=
    HasSum.mul (f := fun n : ℕ => 1 / (n : ℂ) ^ s) (g := fun n : ℕ => 1 / (n : ℂ) ^ s) hz hz
      (summable_mul_of_summable_norm (R := ℂ) (f := fun n : ℕ => 1 / (n : ℂ) ^ s)
        (g := fun n : ℕ => 1 / (n : ℂ) ^ s) hn hn)
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h := hprod.tsum_fiberwise (fun p : ℕ × ℕ => p.1 * p.2)
  rw [show (fun n : ℕ => ∑' b : (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {n},
      (1 / ((b.1.1 : ℕ) : ℂ) ^ s) * (1 / ((b.1.2 : ℕ) : ℂ) ^ s))
      = fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ s
    from funext (fibre_sum s hs0)] at h
  rwa [sq]

/-- The same with the repository's continuation `TDLean.Zeta.zetaCont`. -/
theorem hasSum_sigma_zero_cpow_zetaCont {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ s)
      (TDLean.Zeta.zetaCont s ^ 2) := by
  rw [TDLean.Zeta.zetaCont_eq_zetaSeries hs]; exact hasSum_sigma_zero_cpow hs

/-- At `s = 2`: `∑ σ₀(n)/n² = ζ(2)²` in `ℂ`, `ζ(2) = Lz = π²/6`. -/
theorem hasSum_sigma_zero_two :
    HasSum (fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ (2 : ℂ))
      (((Lz ^ 2 : ℝ)) : ℂ) := by
  have h := hasSum_sigma_zero_cpow (s := 2) (by norm_num)
  have e : TDLean.Zeta.zetaSeries 2 = ((Lz : ℝ) : ℂ) := by
    rw [zetaSeries_two_eq_ofReal, Lz_eq_zetaSeries, zetaSeries_two_eq_ofReal,
      Complex.ofReal_re]
  rw [e] at h
  push_cast
  exact h

end TDLean.Spectral.ZetaSquareAnalytic
