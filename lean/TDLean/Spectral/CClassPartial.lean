/-
  TDLean.Spectral.CClassPartial

  ORACLE: spectral-theory/CClassPartial.v

  WHAT THE ROCQ FILE PROVES. All 6 Rocq results and the definition `sc` are ported. Finite
  algebra of `Cpsum` (`Cpsum_C0`, `Cpsum_plus`, `Cpsum_scal_l`, `Cpsum_Csum_swap`); the bridge
  `Ares_bridge`: at real `σ`, the complex class term `CharSelectorSeries.Ares p m σ (k+1)` is
  the real `CDirichletClass.Ares p m σ k`; and the finite orthogonality identity
  `class_partial_identity`: for `p` prime, `g` a primitive root, every `N` and real `σ`,
  `Σ_{a<p−1} χ_a(m) Σ_{k ≤ N} Λ(k+1) χ_a(k+1)(k+1)^{−σ} = (p − 1) Σ_{k ≤ N} Ares p m σ k`.

  TRANSCRIPTION. `Cpsum` is `CSeries.Cpsum`, `Csum` is `RootsOfUnity.Csum` (literal Rocq
  recursions; `Cpsum_eq`, `Csum_eq` give `Finset` sums); `sc σ = mkC σ 0` is `(σ : ℂ)`;
  `RtoC` is the coercion; `INR (p − 1)` is `((p − 1 : ℕ) : ℝ)`; `sum_f_R0 f N` is
  `Σ_{k ∈ range (N+1)} f k`. The section hypotheses are explicit arguments.

  BEYOND ROCQ: DIRICHLET'S THEOREM FOR PRIME MODULI, UNCONDITIONALLY. The Rocq file stops at the
  finite identity. Assembling the repository's pieces:
  * `class_hasSum`: `Σ_k Ares p m σ k = Re[(p − 1)⁻¹ Σ_a χ_a(m) Phi(σ, χ_a)]` (`σ > 1`,
    `CharSelectorSeries.Ares_hasSum` + `Ares_bridge`);
  * the `a = 0` term is `Σ_{p ∤ n} Λ(n) n^{−σ} → +∞` (`CLPhi0Lower.tsum_chi0part_tendsto_atTop`,
    `CLPrincipalLogDeriv.pchi0_val`); each `a ≠ 0` term has a finite limit
    (`CLPhiBounded.Phichi_tendsto_real`: `L` holomorphic on `Re s > 0`, `L(1, χ) ≠ 0`);
  * **`class_sum_tendsto_atTop`**: for `p ∤ m`, `Σ_{n m ≡ 1 (p)} Λ(n) n^{−σ} → +∞` as `σ → 1⁺`;
  * `CDirichletClass.class_primes_infinite` turns this into infinitely many primes.
  Results: **`primes_modEq_infinite`**: for `p` prime and `p ∤ a`,
  `{q | q.Prime ∧ q ≡ a [MOD p]}.Infinite`; **`setOf_prime_and_eq_mod_infinite`**: for
  `a : ZMod p` a unit, `{q | q.Prime ∧ (q : ZMod p) = a}.Infinite` (the form of mathlib's
  `Nat.setOf_prime_and_eq_mod_infinite`, which lives in the banned `NumberTheory.LSeries.*`
  and is not used); `exists_prime_gt_modEq`: such primes beyond every bound. Only prime moduli.

  FINDINGS. All true as stated, none vacuous. `Ares_bridge` and the `Cpsum` lemmas use no
  hypothesis (the section's `Hp`, `Hg`, `Hord` enter only `class_partial_identity`, through
  `selector_pointwise`). The identity itself holds for every real `σ` (no convergence).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CharSelectorSeries
import TDLean.Spectral.CDirichletClass
import TDLean.Spectral.CLPhiBounded
import TDLean.Spectral.CLPhi0Lower
import TDLean.Spectral.CLPrincipalLogDeriv
import TDLean.Spectral.PrimitiveRoot

namespace TDLean.Spectral.CClassPartial

open Complex Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.CSeries (Cpsum Cpsum_eq)
open TDLean.Spectral.RootsOfUnity (Csum Csum_eq)
open TDLean.Spectral.DirichletModP (dchar)
open TDLean.Spectral.CVonMangoldtChi (achi pchi Phichi)
open TDLean.Spectral.ZmodOrder (ord)

/-! ## A. finite algebra of `Cpsum` -/

/-- ORACLE: spectral-theory/CClassPartial.v : Cpsum_C0. -/
theorem Cpsum_C0 (N : ℕ) : Cpsum (fun _ => (0 : ℂ)) N = 0 := by simp [Cpsum_eq]

/-- ORACLE: spectral-theory/CClassPartial.v : Cpsum_plus. -/
theorem Cpsum_plus (F G : ℕ → ℂ) (N : ℕ) :
    Cpsum (fun k => F k + G k) N = Cpsum F N + Cpsum G N := by
  simp [Cpsum_eq, sum_add_distrib]

/-- ORACLE: spectral-theory/CClassPartial.v : Cpsum_scal_l. -/
theorem Cpsum_scal_l (c : ℂ) (F : ℕ → ℂ) (N : ℕ) :
    Cpsum (fun k => c * F k) N = c * Cpsum F N := by
  simp [Cpsum_eq, mul_sum]

/-- ORACLE: spectral-theory/CClassPartial.v : Cpsum_Csum_swap. -/
theorem Cpsum_Csum_swap (F : ℕ → ℕ → ℂ) (N M : ℕ) :
    Cpsum (fun k => Csum (fun a => F a k) M) N = Csum (fun a => Cpsum (F a) N) M := by
  simp only [Cpsum_eq, Csum_eq]
  exact sum_comm

/-! ## B. the bridge and the identity -/

/-- ORACLE (definition): spectral-theory/CClassPartial.v : sc. `mkC σ 0`, i.e. `(σ : ℂ)`. -/
noncomputable def sc (sig : ℝ) : ℂ := sig

/-- ORACLE: spectral-theory/CClassPartial.v : Ares_bridge.
At real `σ` the complex class term is the real one. -/
theorem Ares_bridge (p m : ℕ) (sig : ℝ) (k : ℕ) :
    CharSelectorSeries.Ares p m (sc sig) (k + 1) = (CDirichletClass.Ares p m sig k : ℂ) := by
  have h0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold CharSelectorSeries.Ares CDirichletClass.Ares CDirichletClass.inclass
  by_cases h : (k + 1) * m % p = 1
  · rw [if_pos h, if_pos (by simpa using h), Complex.ofReal_mul, Complex.ofReal_cpow h0,
      Complex.ofReal_neg, sc]
    push_cast; ring
  · rw [if_neg h, if_neg (by simpa using h), Complex.ofReal_zero]

/-- ORACLE: spectral-theory/CClassPartial.v : class_partial_identity.
`Σ_{a<p−1} χ_a(m) Σ_{k ≤ N} Λ(k+1) χ_a(k+1)(k+1)^{−σ} = (p − 1) Σ_{k ≤ N} Ares p m σ k`. -/
theorem class_partial_identity {p g : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (m : ℕ) (sig : ℝ) (N : ℕ) :
    Csum (fun a => dchar p g a m * Cpsum (pchi p g a (sc sig)) N) (p - 1)
      = (((p - 1 : ℕ) : ℝ) * ∑ k ∈ range (N + 1), CDirichletClass.Ares p m sig k : ℝ) := by
  have e : ∀ k, ∑ a ∈ range (p - 1), dchar p g a m * pchi p g a (sc sig) k
      = ((p - 1 : ℕ) : ℂ) * (CDirichletClass.Ares p m sig k : ℂ) := fun k => by
    rw [← Ares_bridge]
    exact CharSelectorSeries.selector_pointwise Hp Hg Hord (sc sig) m (k + 1)
  simp only [Csum_eq, Cpsum_eq, mul_sum]
  rw [sum_comm, sum_congr rfl fun k _ => e k]
  push_cast
  rfl

/-! ## C. Beyond Rocq: the class sum diverges, and Dirichlet's theorem for prime moduli -/

section Dirichlet

variable {p g : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1) (m : ℕ)

/-- `(p − 1)⁻¹ Σ_{a<p−1} χ_a(m) Phi(s, χ_a)`, the value of the class sum. -/
noncomputable def classVal (p g m : ℕ) (s : ℂ) : ℂ :=
  ((p - 1 : ℕ) : ℂ)⁻¹ * ∑ a ∈ range (p - 1), dchar p g a m * Phichi p g a s

include Hp Hg Hord in
/-- `Σ_k Ares p m σ k = Re (classVal σ)` for real `σ > 1`. -/
theorem class_hasSum (sig : ℝ) (hs : 1 < sig) :
    HasSum (CDirichletClass.Ares p m sig) (classVal p g m (sc sig)).re := by
  have h := CharSelectorSeries.Ares_hasSum Hp Hg Hord (sc sig) m (by simpa [sc] using hs)
  rw [← hasSum_nat_add_iff' 1] at h
  have h0 : ∑ i ∈ range 1, CharSelectorSeries.Ares p m (sc sig) i = 0 := by
    simp [CharSelectorSeries.Ares]
  rw [h0, sub_zero] at h
  have h2 := Complex.hasSum_re (h.congr_fun fun k => (Ares_bridge p m sig k).symm)
  simpa [classVal] using h2

/-- The principal term: `Phi(σ, χ₀) = Σ_{p ∤ n} Λ(n) n^{−σ}` (a real number), every real `σ`. -/
theorem Phichi_zero_ofReal (sig : ℝ) :
    Phichi p g 0 (sc sig) = ((∑' k, CLPhi0Lower.chi0part p sig k : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum, Phichi]
  refine tsum_congr fun n => ?_
  rw [CLPrincipalLogDeriv.pchi0_val, CLPhi0Lower.chi0part, sc,
    CPhiZetaLower.pterm_ofReal]
  split_ifs <;> simp

include Hp Hg Hord in
/-- **The class sum diverges**: for `p ∤ m`, `Re (classVal σ) → +∞` as `σ → 1⁺`. -/
theorem classVal_re_tendsto_atTop (hm : ¬ p ∣ m) :
    Tendsto (fun sig : ℝ => (classVal p g m (sc sig)).re) (𝓝[>] 1) atTop := by
  have hp2 := Hp.two_le
  obtain ⟨n, hn⟩ : ∃ n, p - 1 = n + 1 := ⟨p - 2, by omega⟩
  have hd0 : dchar p g 0 m = 1 := by
    rw [CLPrincipal.dchar0_val, if_neg fun h => hm (Nat.dvd_of_mod_eq_zero h)]
  -- the non-principal part has a finite limit
  have hR : Tendsto (fun sig : ℝ => ∑ a ∈ range n,
      dchar p g (a + 1) m * Phichi p g (a + 1) (CLPhiBounded.sc sig)) (𝓝[>] 1)
      (𝓝 (∑ a ∈ range n, dchar p g (a + 1) m *
        (-deriv (CLHolo1.LFun p g (a + 1)) 1 / CLHolo1.LFun p g (a + 1) 1))) :=
    tendsto_finset_sum _ fun a ha =>
      (CLPhiBounded.Phichi_tendsto_real Hp Hg Hord
        ⟨Nat.succ_pos a, by rw [hn]; simpa using mem_range.1 ha⟩).const_mul _
  have hRre := (Complex.continuous_re.tendsto _).comp hR
  have hmain := (CLPhi0Lower.tsum_chi0part_tendsto_atTop Hp).atTop_add hRre
  have hpos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ)⁻¹ := by
    rw [hn]; positivity
  refine (hmain.const_mul_atTop hpos).congr fun sig => ?_
  simp only [Function.comp, classVal, hn, sum_range_succ', hd0, one_mul]
  rw [Phichi_zero_ofReal]
  rw [show (((n + 1 : ℕ) : ℂ))⁻¹ = (((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
  unfold CLPhiBounded.sc sc
  ring

include Hp Hg Hord in
/-- The class sum `Σ_k Ares p m σ k` (a genuine `tsum`) tends to `+∞` as `σ → 1⁺`. -/
theorem class_sum_tendsto_atTop' (hm : ¬ p ∣ m) :
    Tendsto (fun sig : ℝ => ∑' k, CDirichletClass.Ares p m sig k) (𝓝[>] 1) atTop := by
  refine (classVal_re_tendsto_atTop Hp Hg Hord m hm).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with sig hs
  exact (class_hasSum Hp Hg Hord m sig hs).tsum_eq.symm

/-- `Ares` is antitone in `σ`. -/
theorem Ares_anti (sig : ℝ) (hs : 1 ≤ sig) (k : ℕ) :
    CDirichletClass.Ares p m sig k ≤ CDirichletClass.Ares p m 1 k := by
  unfold CDirichletClass.Ares
  split_ifs
  · refine mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k) (by linarith)
  · exact le_rfl

theorem Ares_nonneg (sig : ℝ) (k : ℕ) : 0 ≤ CDirichletClass.Ares p m sig k := by
  unfold CDirichletClass.Ares
  split_ifs
  · exact mul_nonneg vonMangoldt_nonneg (by positivity)
  · exact le_rfl

include Hp Hg Hord in
/-- The hypothesis of `CDirichletClass.class_primes_infinite`, proved: for `p ∤ m` the class
partial sums at `σ = 1` are unbounded. -/
theorem class_partial_unbounded (hm : ¬ p ∣ m) (M : ℝ) :
    ∃ N : ℕ, M ≤ ∑ k ∈ range (N + 1), CDirichletClass.Ares p m 1 k := by
  obtain ⟨sig, hge, hs⟩ := ((classVal_re_tendsto_atTop Hp Hg Hord m hm).eventually
    (eventually_ge_atTop (M + 1))).and self_mem_nhdsWithin |>.exists
  have hS := (class_hasSum Hp Hg Hord m sig hs).tendsto_sum_nat
  obtain ⟨n, hn⟩ := (hS.eventually (eventually_gt_nhds (show M < _ by linarith))).exists
  refine ⟨n, ?_⟩
  calc M ≤ ∑ i ∈ range n, CDirichletClass.Ares p m sig i := hn.le
    _ ≤ ∑ i ∈ range (n + 1), CDirichletClass.Ares p m sig i :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun _ _ _ => Ares_nonneg m sig _
    _ ≤ _ := sum_le_sum fun k _ => Ares_anti m sig (le_of_lt hs) k

end Dirichlet

/-- **For `p ∤ m` (`p` prime) the class sum `Σ_{n m ≡ 1 (p)} Λ(n) n^{−σ}` tends to `+∞`
as `σ → 1⁺`** (no primitive root in the statement). -/
theorem class_sum_tendsto_atTop {p : ℕ} (Hp : p.Prime) (m : ℕ) (hm : ¬ p ∣ m) :
    Tendsto (fun sig : ℝ => ∑' k, CDirichletClass.Ares p m sig k) (𝓝[>] 1) atTop := by
  obtain ⟨g, hg, hord⟩ := PrimitiveRoot.units_cyclic p Hp
  exact class_sum_tendsto_atTop' Hp hg hord m hm

/-- **Dirichlet's theorem, prime modulus, `inclass` form**: for `p ∤ m` there are infinitely
many primes `q` with `q m ≡ 1 (mod p)`. -/
theorem class_primes_infinite {p : ℕ} (Hp : p.Prime) (m : ℕ) (hm : ¬ p ∣ m) :
    {q : ℕ | q.Prime ∧ CDirichletClass.inclass p m q = true}.Infinite := by
  obtain ⟨g, hg, hord⟩ := PrimitiveRoot.units_cyclic p Hp
  exact CDirichletClass.class_primes_infinite p m (class_partial_unbounded Hp hg hord m hm)

/-- **Dirichlet's theorem on primes in arithmetic progressions, for a prime modulus `p`**:
if `p ∤ a`, there are infinitely many primes `q ≡ a (mod p)`. -/
theorem primes_modEq_infinite {p : ℕ} (Hp : p.Prime) (a : ℕ) (ha : ¬ p ∣ a) :
    {q : ℕ | q.Prime ∧ q ≡ a [MOD p]}.Infinite := by
  haveI := Fact.mk Hp
  have ha0 : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a p).1 h)
  set m := ((a : ZMod p)⁻¹).val
  have hm : (m : ZMod p) = (a : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
  have hm0 : ¬ p ∣ m := fun h => by
    have := (ZMod.natCast_eq_zero_iff m p).2 h
    rw [hm] at this
    exact inv_ne_zero ha0 this
  refine (class_primes_infinite Hp m hm0).mono fun q hq => ⟨hq.1, ?_⟩
  have h1 := (CDirichletClass.inclass_iff Hp.one_lt.ne' m q).1 hq.2
  rw [hm] at h1
  rw [← ZMod.natCast_eq_natCast_iff]
  calc (q : ZMod p) = (q : ZMod p) * (a : ZMod p)⁻¹ * a := by
        rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
    _ = a := by rw [h1, one_mul]

/-- **Dirichlet's theorem, prime modulus, `ZMod` form** (the shape of mathlib's
`Nat.setOf_prime_and_eq_mod_infinite`): for a unit `a` of `ZMod p`, infinitely many primes
`q` reduce to `a`. -/
theorem setOf_prime_and_eq_mod_infinite {p : ℕ} (Hp : p.Prime) {a : ZMod p} (ha : IsUnit a) :
    {q : ℕ | q.Prime ∧ (q : ZMod p) = a}.Infinite := by
  haveI := Fact.mk Hp
  have hval : ¬ p ∣ a.val := fun h => by
    have := (ZMod.natCast_eq_zero_iff a.val p).2 h
    rw [ZMod.natCast_zmod_val] at this
    exact ha.ne_zero this
  refine (primes_modEq_infinite Hp a.val hval).mono fun q hq => ⟨hq.1, ?_⟩
  rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_natCast_iff]
  exact hq.2

/-- Primes `q ≡ a (mod p)` exist beyond every bound (`p` prime, `p ∤ a`). -/
theorem exists_prime_gt_modEq {p : ℕ} (Hp : p.Prime) (a : ℕ) (ha : ¬ p ∣ a) (n : ℕ) :
    ∃ q, n < q ∧ q.Prime ∧ q ≡ a [MOD p] := by
  obtain ⟨q, hq, hnq⟩ := (primes_modEq_infinite Hp a ha).exists_gt n
  exact ⟨q, hnq, hq⟩

end TDLean.Spectral.CClassPartial
