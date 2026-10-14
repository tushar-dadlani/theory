/-
  TDLean.Omega.AsymSum -- Schönhage's asymptotic sum inequality, equal-summand case.

  NOT a cross-verification file and NOT imported by TDLean.lean.

  **Theorem** (`asymp_sum_square`). If s independent copies of ⟨n, n, n⟩ can be computed
  approximately with r multiplications (a direct-sum algorithm, `ApproxValidBD`), then

      s · n^ω ≤ r.

  So shared multiplications across independent products are worth exactly as much as if
  each product could be done with r/s of them -- the content of Schönhage's τ-theorem
  (1981) for equal summands. With symmetrisation it gives `asymp_sum_rect`:
  s · (nmp)^(ω/3) ≤ r for s copies of ⟨n, m, p⟩.

  Proof. Fix τ > ω, so R(q) ≤ C·q^τ. For each N:
    * Kronecker powers: s^N copies of ⟨n^N⟩ with r^N products (`exists_powBD`);
    * take q = ⌊s^(N/τ)⌋, so R(q) ≤ C·s^N ≤ a·s^N with a = ⌈C⌉ + 1;
    * `a` repetitions (Kronecker product with `unitBD a`) give a·s^N copies; restrict
      them to the R(q) products of an optimal algorithm for ⟨q⟩ and SUBSTITUTE: an
      approximate algorithm for ⟨q·n^N⟩ with a·r^N products (`omega_le_of_ds`);
    * Bini: ω ≤ log(a·r^N) / log(q·n^N) → log r / (log n + (log s)/τ) as N → ∞.
  Then let τ ↓ ω.
-/
import TDLean.Omega.DirectSum

namespace TDLean.Omega

open Finset Function Polynomial Filter Topology

namespace Alg

variable {K : Type*} [CommRing K]
variable {S I J L σ σ' : Type*} [Fintype σ] [Fintype σ']
variable [DecidableEq S] [DecidableEq I] [DecidableEq J] [DecidableEq L]

/-- Rotating a direct-sum algorithm rotates every copy. -/
theorem ApproxValidBD.cyc {D : Alg K[X] (S × I) (S × J) (S × L) σ} {h : ℕ}
    (hD : D.ApproxValidBD h) : D.cyc.ApproxValidBD h := by
  intro x y y' z a b h1 h2 h3
  obtain ⟨q, hq⟩ := hD b a x y z y' h3.symm h1 h2.symm
  refine ⟨q, ?_⟩
  rw [bsum_cyc, hq]
  congr 2
  by_cases e1 : y = y' <;> by_cases e2 : x = a <;> by_cases e3 : z = b <;>
    simp [e1, e2, e3, eq_comm]

theorem ApproxValidBD.reindex {D : Alg K[X] (S × I) (S × J) (S × L) σ} {h : ℕ}
    (hD : D.ApproxValidBD h) (e : σ ≃ σ') : (D.reindex e).ApproxValidBD h := by
  intro i j j' l a b h1 h2 h3
  simpa only [bsum_reindex] using hD i j j' l a b h1 h2 h3

end Alg

open Alg

/-- Kronecker powers of a direct-sum algorithm: s^N copies of ⟨n^N⟩ with r^N products. -/
theorem exists_powBD {K : Type*} [CommRing K] {s n r h : ℕ}
    {D : Alg K[X] (Fin s × Fin n) (Fin s × Fin n) (Fin s × Fin n) (Fin r)}
    (hD : D.ApproxValidBD h) (N : ℕ) :
    ∃ B : Alg K[X] (Fin (s ^ N) × Fin (n ^ N)) (Fin (s ^ N) × Fin (n ^ N))
      (Fin (s ^ N) × Fin (n ^ N)) (Fin (r ^ N)), B.ApproxValidBD (N * h) := by
  induction N with
  | zero =>
    have eS : Fin (s ^ 0) ≃ Fin 1 := finCongr (pow_zero s)
    have eN : Fin (n ^ 0) ≃ Fin 1 := finCongr (pow_zero n)
    have eR : Fin 1 ≃ Fin (r ^ 0) := finCongr (pow_zero r).symm
    refine ⟨((unitBD (K := K) 1).restrictBD eS eN eN eN).reindex eR, ?_⟩
    simpa using ((unitBD_valid (K := K) 1).restrictBD eS.injective eN.injective eN.injective
      eN.injective).reindex eR
  | succ N ih =>
    obtain ⟨B, hB⟩ := ih
    have eS : Fin (s ^ (N + 1)) ≃ Fin (s ^ N) × Fin s :=
      (finCongr (pow_succ s N)).trans finProdFinEquiv.symm
    have eN : Fin (n ^ (N + 1)) ≃ Fin (n ^ N) × Fin n :=
      (finCongr (pow_succ n N)).trans finProdFinEquiv.symm
    have eR : Fin (r ^ N) × Fin r ≃ Fin (r ^ (N + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ r N).symm)
    refine ⟨((B.kronBD D).restrictBD eS eN eN eN).reindex eR, ?_⟩
    have := ((hB.kronBD hD).restrictBD eS.injective eN.injective eN.injective
      eN.injective).reindex eR
    simpa [Nat.succ_mul] using this

/-- **The combinatorial core.** From s copies of ⟨n⟩ with r products: whenever
    `R(q) ≤ a·s^N`, the substitution gives ω ≤ log_{q·n^N}(a·r^N). -/
theorem omega_le_of_ds {K : Type*} [Field K] {s n r h : ℕ}
    {D : Alg K[X] (Fin s × Fin n) (Fin s × Fin n) (Fin s × Fin n) (Fin r)}
    (hD : D.ApproxValidBD h) {N q a : ℕ} (hq : R K q ≤ a * s ^ N) (hk : 2 ≤ q * n ^ N)
    (ha : 1 ≤ a) (hr : 1 ≤ r) :
    omega K ≤ Real.logb (q * n ^ N : ℕ) (a * r ^ N : ℕ) := by
  obtain ⟨B, hB⟩ := exists_powBD hD N
  -- a repetitions: a·s^N copies of ⟨n^N⟩ (inner format Fin 1 × Fin (n^N)).
  have hC := (unitBD_valid (K := K) a).kronBD hB
  -- restrict the copies to the R(q) products of an optimal algorithm for ⟨q⟩.
  obtain ⟨A, hA⟩ := exists_valid_rk (K := K) (I := Fin q) (J := Fin q) (L := Fin q)
  let emb : Fin (rk K (Fin q) (Fin q) (Fin q)) → Fin a × Fin (s ^ N) :=
    fun t => finProdFinEquiv.symm (Fin.castLE hq t)
  have hemb : Injective emb :=
    finProdFinEquiv.symm.injective.comp (Fin.castLE_injective hq)
  let ι1 : Fin (n ^ N) → Fin 1 × Fin (n ^ N) := fun x => (0, x)
  have hι1 : Injective ι1 := fun x y hxy => (Prod.mk.inj hxy).2
  have hE := hC.restrictBD hemb hι1 hι1 hι1
  -- substitute, reshape to ⟨q·n^N⟩, and count terms as Fin (a·r^N).
  have hS := hE.subst hA
  have eQ : Fin (q * n ^ N) ≃ Fin q × Fin (n ^ N) := finProdFinEquiv.symm
  have eT : Fin a × Fin (r ^ N) ≃ Fin (a * r ^ N) := finProdFinEquiv
  have hF := (hS.restrict eQ.injective eQ.injective eQ.injective).reindex eT
  exact omega_le_logb_approx hk (Nat.one_le_iff_ne_zero.mpr (by positivity)) hF

/-! ## The analysis -/

section Analysis

variable {K : Type*} [Field K]

/-- Admissible exponents are upward closed, and their constants are nonnegative. -/
theorem exists_bound_of_lt {τ : ℝ} (hτ : omega K < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → (R K m : ℝ) ≤ C * (m : ℝ) ^ τ := by
  obtain ⟨τ0, ⟨C, hC⟩, hlt⟩ := exists_lt_of_csInf_lt ⟨3, three_mem_omegaSet (K := K)⟩ hτ
  have hC0 : 0 ≤ C := by
    have := hC 1 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at this
    exact le_trans (Nat.cast_nonneg _) this
  refine ⟨C, hC0, fun m hm => (hC m hm).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) hlt.le) hC0

/-- For each τ > ω: `ω · (log n + log s / τ) ≤ log r`. -/
theorem omega_mul_le_of_lt {s n r h : ℕ} (hsn : 2 ≤ s * n) (hr : 1 ≤ r)
    {D : Alg K[X] (Fin s × Fin n) (Fin s × Fin n) (Fin s × Fin n) (Fin r)}
    (hD : D.ApproxValidBD h) {τ : ℝ} (hτ : omega K < τ) :
    omega K * (Real.log n + Real.log s / τ) ≤ Real.log r := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_lt hτ
  have hτ0 : 0 < τ := lt_of_lt_of_le (by norm_num) (two_le_omega.trans hτ.le)
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hsn)
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hsn)
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set c := Real.log n + Real.log s / τ with hc
  have hc0 : 0 < c := by
    have hls := Real.log_nonneg hsR
    have hln := Real.log_nonneg hnR
    rcases Nat.lt_or_ge 1 s with h2 | h2
    · have : 0 < Real.log s := Real.log_pos (by exact_mod_cast h2)
      have := div_pos this hτ0
      linarith
    · have hs' : s = 1 := le_antisymm h2 hs1
      subst hs'
      have : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      simp [hc, this]
  set a : ℕ := ⌈C⌉₊ + 1
  have ha : 1 ≤ a := Nat.le_add_left 1 _
  have hCa : C ≤ a := by
    change C ≤ ((⌈C⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil C]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- The bound for each large N.
  have bound : ∀ N : ℕ, 2 * Real.log 2 < N * c →
      omega K ≤ (Real.log a + N * Real.log r) / (N * c - Real.log 2) := by
    intro N hN
    set x : ℝ := (s : ℝ) ^ ((N : ℝ) / τ) with hx
    have hx1 : 1 ≤ x := Real.one_le_rpow hsR (by positivity)
    set q : ℕ := ⌊x⌋₊
    have hq1 : 1 ≤ q := Nat.le_floor (by simpa using hx1)
    have hqx : (q : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hqhalf : x / 2 ≤ q := by
      have hlt : x < (q : ℝ) + 1 := Nat.lt_floor_add_one x
      have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      by_cases hx2 : 2 ≤ x
      · linarith
      · push_neg at hx2; linarith
    have hxτ : x ^ τ = (s : ℝ) ^ N := by
      rw [hx, ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ hτ0.ne', Real.rpow_natCast]
    have hRq : R K q ≤ a * s ^ N := by
      have h1 := hC q hq1
      have h2 : C * (q : ℝ) ^ τ ≤ C * x ^ τ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hqx hτ0.le) hC0
      have h3 : C * (s : ℝ) ^ N ≤ a * (s : ℝ) ^ N :=
        mul_le_mul_of_nonneg_right hCa (by positivity)
      rw [hxτ] at h2
      exact_mod_cast h1.trans (h2.trans h3)
    -- log(q·n^N) ≥ N c − log 2.
    have hlogx : Real.log x = N / τ * Real.log s := by
      rw [hx, Real.log_rpow (by linarith)]
    have hQpos : (0 : ℝ) < q * (n : ℝ) ^ N := by positivity
    have hlogQ : N * c - Real.log 2 ≤ Real.log (q * (n : ℝ) ^ N) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have : Real.log (x / 2) ≤ Real.log q := Real.log_le_log (by positivity) hqhalf
      rw [Real.log_div (by linarith) (by norm_num), hlogx] at this
      have e : (N : ℝ) / τ * Real.log s = N * (Real.log s / τ) := by ring
      rw [hc]
      linarith
    have hden : 0 < N * c - Real.log 2 := by linarith
    have hk : 2 ≤ q * n ^ N := by
      have : Real.log 2 < Real.log (q * (n : ℝ) ^ N) := by linarith
      have := (Real.log_lt_log_iff (by norm_num) hQpos).mp this
      exact_mod_cast this.le
    have hω := omega_le_of_ds hD hRq hk ha hr
    have hA1 : (1 : ℝ) ≤ (a * r ^ N : ℕ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    refine hω.trans ?_
    rw [Real.logb]
    push_cast at hA1 ⊢
    have hlogA : Real.log (a * (r : ℝ) ^ N) = Real.log a + N * Real.log r := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    rw [hlogA.symm]
    exact div_le_div_of_nonneg_left (Real.log_nonneg hA1) hden hlogQ
  -- Let N → ∞.
  have hlim : Tendsto (fun N : ℕ => (Real.log a + N * Real.log r) / (N * c - Real.log 2))
      atTop (𝓝 (Real.log r / c)) := by
    have h1 : Tendsto (fun N : ℕ => Real.log a / N + Real.log r) atTop (𝓝 (0 + Real.log r)) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).add tendsto_const_nhds
    have h2 : Tendsto (fun N : ℕ => c - Real.log 2 / N) atTop (𝓝 (c - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [zero_add, sub_zero] at *
    refine (h1.div h2 hc0.ne').congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Pi.div_apply]
    field_simp
  have hev : ∀ᶠ N : ℕ in atTop, omega K ≤ (Real.log a + N * Real.log r) / (N * c - Real.log 2) := by
    have : Tendsto (fun N : ℕ => (N : ℝ) * c) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hc0
    filter_upwards [this.eventually_gt_atTop (2 * Real.log 2)] with N hN using bound N hN
  have := ge_of_tendsto hlim hev
  rwa [le_div_iff₀ hc0] at this

/-- **Schönhage's asymptotic sum inequality, equal square summands.** If s independent
    copies of ⟨n, n, n⟩ have an approximate algorithm with r products (s·n ≥ 2), then
    `s · n^ω ≤ r`. -/
theorem asymp_sum_square {s n r h : ℕ} (hsn : 2 ≤ s * n) (hr : 1 ≤ r)
    {D : Alg K[X] (Fin s × Fin n) (Fin s × Fin n) (Fin s × Fin n) (Fin r)}
    (hD : D.ApproxValidBD h) : (s : ℝ) * (n : ℝ) ^ omega K ≤ r := by
  set ω := omega K
  have hω0 : 0 < ω := lt_of_lt_of_le (by norm_num) two_le_omega
  have hs : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hsn)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hsn)
  -- Let τ ↓ ω in ω·(log n + log s / τ) ≤ log r.
  have hlim : Tendsto (fun τ : ℝ => ω * (Real.log n + Real.log s / τ)) (𝓝[>] ω)
      (𝓝 (ω * (Real.log n + Real.log s / ω))) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.div tendsto_id hω0.ne')).const_mul ω).mono_left
      nhdsWithin_le_nhds
  have hle : ω * (Real.log n + Real.log s / ω) ≤ Real.log r :=
    le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun τ hτ =>
      omega_mul_le_of_lt hsn hr hD hτ)
  have : Real.log ((s : ℝ) * (n : ℝ) ^ ω) ≤ Real.log r := by
    rw [Real.log_mul hs.ne' (Real.rpow_pos_of_pos hn ω).ne', Real.log_rpow hn]
    have : ω * (Real.log n + Real.log s / ω) = ω * Real.log n + Real.log s := by
      field_simp
    linarith
  exact (Real.log_le_log_iff (by positivity) (by exact_mod_cast hr)).mp this

/-- **Asymptotic sum inequality, equal rectangular summands.** If s independent copies of
    ⟨n, m, p⟩ have an approximate algorithm with r products (s·nmp ≥ 2), then
    `s · (nmp)^(ω/3) ≤ r`. Symmetrise: the three rotations give s³ copies of ⟨nmp⟩ with
    r³ products. -/
theorem asymp_sum_rect {s n m p r h : ℕ} (hk : 2 ≤ s * (n * m * p)) (hr : 1 ≤ r)
    {D : Alg K[X] (Fin s × Fin n) (Fin s × Fin m) (Fin s × Fin p) (Fin r)}
    (hD : D.ApproxValidBD h) :
    (s : ℝ) * ((n * m * p : ℕ) : ℝ) ^ (omega K / 3) ≤ r := by
  have e1 : Fin (n * m * p) ≃ (Fin n × Fin m) × Fin p :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])).symm
  have e2 : Fin (n * m * p) ≃ (Fin m × Fin p) × Fin n :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; ring)).symm
  have e3 : Fin (n * m * p) ≃ (Fin p × Fin n) × Fin m :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; ring)).symm
  have eS : Fin (s ^ 3) ≃ (Fin s × Fin s) × Fin s :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; ring)).symm
  have eT : (Fin r × Fin r) × Fin r ≃ Fin (r ^ 3) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; ring)
  have hB := ((((hD.kronBD hD.cyc).kronBD hD.cyc.cyc).restrictBD eS.injective e1.injective
    e2.injective e3.injective)).reindex eT
  have hsq := asymp_sum_square (K := K) (s := s ^ 3) (n := n * m * p) (r := r ^ 3)
    (le_trans hk (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) s)))
    (Nat.one_le_pow _ _ hr) hB
  -- (s · N^(ω/3))³ = s³ · N^ω ≤ r³, so s · N^(ω/3) ≤ r.
  set N : ℝ := ((n * m * p : ℕ) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hcube : ((s : ℝ) * N ^ (omega K / 3)) ^ 3 = (s : ℝ) ^ 3 * N ^ omega K := by
    rw [mul_pow, ← Real.rpow_natCast (N ^ (omega K / 3)), ← Real.rpow_mul hN]
    norm_num
  have : ((s : ℝ) * N ^ (omega K / 3)) ^ 3 ≤ (r : ℝ) ^ 3 := by
    rw [hcube]; exact_mod_cast hsq
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this

end Analysis

end TDLean.Omega
