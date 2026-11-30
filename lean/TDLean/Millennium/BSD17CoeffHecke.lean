import TDLean.Millennium.BSD17Coeff
import TDLean.Millennium.BSD800Coeff

/-!
# BSD (rank 2, `y² = x³ − 17x`): `aₙ = c₁₇(n)` from the values `a_p`, choice-free

With `ψ = psiRe17 + i·psiIm17` the Hecke character of `BSD17Coeff.lean` and
`P(m) = Σ_{α primary, N α = m} Re ψ(α)` (`tcP17`, so `thetaCoeff17 = tcP17`), Hecke's relations,
by hand as in `BSDThetaCoeff.lean`, with a general weight on the lattice:

* `tcPw17_pi`, `tcPw17_scale`: `Σ_{N β = pm, π ∣ β} W(β) = Σ_{N α = m} W(πα)` and its scalar
  version; with `psi17_mul`, `Re ψ(πα) = Re ψ(π) Re ψ(α) − Im ψ(π) Im ψ(α)`;
* `tcP17_hecke1`: at `p ≡ 1 (4)`, `π = a + bi` primary, `2 Re ψ(π) P(m) = P(pm) + R(m)`
  (`ψ(π̄) = conj ψ(π)`), `R(m) = 0` for `p ∤ m`, `R(pm) = p P(m)` (`p ≠ 17`, `ψ(p) = p`);
* `p ≡ 3 (4)`: `P(pm) = 0` for `p ∤ m`, `P(p²m) = ψ(−p) P(m) = −p P(m)`; `P(2m) = 0`;
  `P(17m) = 0` (`psi17_dvd`);
* the curve: `a_2 = a_17 = 0`, both bad (`Δ = 2⁶·17³`); `a_p = 0` at `p ≡ 3 (4)`
  (`ap_W17_three`, `x³ − 17x` is odd).

**`aN_W17_eq_of`**: given `ApFormula17` (`a_p = 2 Re ψ(π)` at the split primes `p ≠ 17`),
`aₙ(W17) = thetaCoeff17 n` for all `n ≥ 1`. Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Constructive TDLean.Constructive.Cx TDLean.Factor TDLean.Factor.FactorGraph
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. The curve side -/

theorem cntY_W17 (p : ℕ) (x : ℤ) : cntY W17 p x = sqc p (x ^ 3 - 17 * x) :=
  sumN_congr p fun Y _ => by
    congr 2; simp only [eqnZ, W17]; ring

/-- **`a_p = 0` for `y² = x³ − 17x` at every prime `p ≡ 3 (mod 4)`.** -/
theorem ap_W17_three {p : ℕ} (hp : IsPrime p) (h3 : p % 4 = 3) : apZ W17 p = 0 := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hS : cntW W17 p = sumN (fun x => sqc p ((x : ℤ) ^ 3 - 17 * x)) p :=
    sumN_congr p fun x _ => cntY_W17 p x
  have hper : ∀ z : ℤ, sqc p (z ^ 3 - 17 * z) = sqc p ((z % p) ^ 3 - 17 * (z % p)) := fun z =>
    sqc_congr p (cg_sub (cg_pow (cg_emod p z) 3) (cg_mul (cg_refl p 17) (cg_emod p z)))
  have hrefl : sumN (fun x => sqc p (-((x : ℤ) ^ 3 - 17 * x))) p
      = sumN (fun x => sqc p ((x : ℤ) ^ 3 - 17 * x)) p := by
    rw [← reindex p hp0 (fun z => sqc p (z ^ 3 - 17 * z)) hper (-1) (-1) 0 (neg_inv hp)]
    exact sumN_congr p fun x _ => by congr 1; ring
  have h2 : sumN (fun x => sqc p ((x : ℤ) ^ 3 - 17 * x) + sqc p (-((x : ℤ) ^ 3 - 17 * x))) p
      = p * 2 := by
    rw [sumN_congr p (h := fun _ => 2) fun x _ => sqc_pm hp h3 _]
    exact sumN_const 2 p
  rw [sumN_add, hrefl] at h2
  have hc : cntW W17 p = p := by rw [hS]; omega
  unfold apZ
  rw [hc, Int.sub_self]

theorem ap_W17_two : apZ W17 2 = 0 := by decide
theorem ap_W17_17 : apZ W17 17 = 0 := by decide

theorem not_dvd17 {p : ℕ} (hp : IsPrime p) (h17 : p ≠ 17) : ¬ (17 : ℤ) ∣ (p : ℤ) := fun h => by
  have h' : (17 : ℕ) ∣ p := Int.ofNat_dvd.mp h
  rcases hp.2 17 h' with e | e
  · exact absurd e (by decide)
  · exact h17 e.symm

theorem not_dvd17' {p : ℕ} (hp : IsPrime p) (h17 : p ≠ 17) : ¬ (p : ℤ) ∣ 17 := fun h => by
  have h' : p ∣ (17 : ℕ) := Int.ofNat_dvd.mp h
  rcases isPrime17.2 p h' with e | e
  · have := hp.1; omega
  · exact h17 e

theorem good_W17 {p : ℕ} (hp : IsPrime p) (h2 : p ≠ 2) (h17 : p ≠ 17) : goodZ W17 p = true := by
  rw [goodZ_iff, W17_disc, W17_disc_factor]
  intro h
  rcases zdvd_mul hp _ _ h with h' | h'
  · exact dvd_two_pow hp (not_dvd_two hp h2) 6 h'
  · exact dvd_two_pow hp (not_dvd17' hp h17) 3 h'

theorem bad_W17_two : (2 : ℤ) ∣ W17.Δ := ⟨157216, by rw [W17_disc]; decide⟩
theorem bad_W17_17 : (17 : ℤ) ∣ W17.Δ := ⟨18496, by rw [W17_disc]; decide⟩

/-! ## 2. Weighted lattice sums -/

/-- `P(n) = Σ_{α primary, N α = n} Re ψ(α)`. -/
def tcP17 (n : ℕ) : ℤ := tcBox n (tcQw n psiRe17)

/-- `Σ_{α primary, N α = n} Im ψ(α)` (it cancels). -/
def tcI17 (n : ℕ) : ℤ := tcBox n (tcQw n psiIm17)

theorem thetaCoeff17_eq_tcP17 (n : ℕ) : thetaCoeff17 n = tcP17 n := rfl

/-- `ψ(kα) = k ψ(α)` for `k ∈ ℤ` prime to `17`. -/
theorem psi17_scale {k : ℤ} (hk : ¬ (17 : ℤ) ∣ k) (u v : ℤ) :
    psiRe17 (k * u) (k * v) = k * psiRe17 u v := by
  have h := (psi17_mul k 0 u v).1
  rw [show k * u - 0 * v = k * u by ring, show k * v + 0 * u = k * v by ring,
    (psi17_int k hk).1, (psi17_int k hk).2] at h
  rw [h]; ring

/-- **Scalars, any weight**: `Σ_{N β = k²m, k ∣ β} W β = Σ_{N α = m} W(kα)`. -/
theorem tcPw17_scale (W : ℤ → ℤ → ℤ) {k : ℤ} (hk : k % 4 = 1) (hk0 : k ≠ 0) {q : ℕ}
    (hq : (q : ℤ) = k * k) (m : ℕ) :
    tcBox (q * m) (fun x y => if x % k = 0 ∧ y % k = 0 then tcQw (q * m) W x y else 0)
      = tcBox m (tcQw m fun u v => W (k * u) (k * v)) := by
  symm
  refine tcBox_reindex (fun u _ => k * u) (fun _ v => k * v) (fun x _ => x / k) (fun _ y => y / k)
    (fun u v hF => ?_) (fun x y hG => ?_)
  · obtain ⟨c1, c2, c3⟩ := tcQw_ne hF
    have hN : (k * u) ^ 2 + (k * v) ^ 2 = ((q * m : ℕ) : ℤ) := by
      push_cast; rw [hq, ← c3]; ring
    obtain ⟨b1, b2⟩ := norm_box hN
    obtain ⟨p1, p2⟩ := (prim_scale hk).mp ⟨c1, c2⟩
    refine ⟨b1, b2, Int.mul_ediv_cancel_left u hk0, Int.mul_ediv_cancel_left v hk0, ?_⟩
    show (if (k * u) % k = 0 ∧ (k * v) % k = 0 then tcQw (q * m) W (k * u) (k * v)
      else 0) = tcQw m (fun u v => W (k * u) (k * v)) u v
    rw [if_pos ⟨Int.mul_emod_right k u, Int.mul_emod_right k v⟩, tcQw_pos ⟨p1, p2, hN⟩,
      tcQw_pos ⟨c1, c2, c3⟩]
  · have hc : x % k = 0 ∧ y % k = 0 := by
      by_cases h : x % k = 0 ∧ y % k = 0
      · exact h
      · exact absurd (if_neg h) hG
    have hQ : tcQw (q * m) W x y ≠ 0 := by
      intro h; apply hG; show (if _ then _ else _) = _; rw [if_pos hc, h]
    obtain ⟨c1, c2, c3⟩ := tcQw_ne hQ
    have ex : k * (x / k) = x := Int.mul_ediv_cancel' (zdvd_of_emod hc.1)
    have ey : k * (y / k) = y := Int.mul_ediv_cancel' (zdvd_of_emod hc.2)
    generalize x / k = u at ex
    generalize y / k = v at ey
    subst ex ey
    have hkk : k * k ≠ 0 := Int.mul_ne_zero hk0 hk0
    have hN : u ^ 2 + v ^ 2 = (m : ℤ) := by
      refine Int.eq_of_mul_eq_mul_left hkk ?_
      have : ((q * m : ℕ) : ℤ) = k * k * m := by push_cast; rw [hq]
      rw [← this, ← c3]; ring
    obtain ⟨b1, b2⟩ := norm_box hN
    obtain ⟨p1, p2⟩ := (prim_scale hk).mpr ⟨c1, c2⟩
    have d1 : k * u / k = u := Int.mul_ediv_cancel_left u hk0
    have d2 : k * v / k = v := Int.mul_ediv_cancel_left v hk0
    dsimp only
    rw [d1, d2]
    refine ⟨b1, b2, rfl, rfl, ?_⟩
    show tcQw m (fun u v => W (k * u) (k * v)) u v =
      (if (k * u) % k = 0 ∧ (k * v) % k = 0 then tcQw (q * m) W (k * u) (k * v) else 0)
    rw [if_pos hc, tcQw_pos ⟨c1, c2, c3⟩, tcQw_pos ⟨p1, p2, hN⟩]

/-- **Multiplication by `π = a + bi`, any weight**: `Σ_{N β = pm, π ∣ β} W β = Σ_{N α = m} W(πα)`. -/
theorem tcPw17_pi (W : ℤ → ℤ → ℤ) {p : ℕ} (hp : IsPrime p) (hp1 : p % 4 = 1) {a b : ℤ}
    (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0) (h4 : (a + b) % 4 = 1) (m : ℕ) :
    tcBox (p * m) (fun x y => if (y * a - x * b) % p = 0 then tcQw (p * m) W x y else 0)
      = tcBox m (tcQw m fun u v => W (a * u - b * v) (a * v + b * u)) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have hpk : (p : ℤ) % 4 = 1 := by omega
  have hna := not_dvd_two_sq hp hp3 hab
  symm
  refine tcBox_reindex (fun u v => a * u - b * v) (fun u v => a * v + b * u)
    (fun x y => (x * a + y * b) / p) (fun x y => (y * a - x * b) / p)
    (fun u v hF => ?_) (fun x y hG => ?_)
  · obtain ⟨c1, c2, c3⟩ := tcQw_ne hF
    have hN : (a * u - b * v) ^ 2 + (a * v + b * u) ^ 2 = ((p * m : ℕ) : ℤ) := by
      push_cast; rw [hab, ← c3]; ring
    obtain ⟨b1, b2⟩ := norm_box hN
    obtain ⟨p1, p2⟩ := prim_mul c1 c2 hb h4
    have q1 : (a * v + b * u) % 2 = 0 := by rw [show a * v + b * u = u * b + v * a by ring]; exact p1
    have q2 : (a * u - b * v + (a * v + b * u)) % 4 = 1 := by
      rw [show a * u - b * v + (a * v + b * u) = u * a - v * b + (u * b + v * a) by ring]; exact p2
    have e1 : (a * u - b * v) * a + (a * v + b * u) * b = p * u := by rw [hab]; ring
    have e2 : (a * v + b * u) * a - (a * u - b * v) * b = p * v := by rw [hab]; ring
    refine ⟨b1, b2, ?_, ?_, ?_⟩
    · show ((a * u - b * v) * a + (a * v + b * u) * b) / p = u
      rw [e1]; exact Int.mul_ediv_cancel_left u hp0
    · show ((a * v + b * u) * a - (a * u - b * v) * b) / p = v
      rw [e2]; exact Int.mul_ediv_cancel_left v hp0
    · show (if ((a * v + b * u) * a - (a * u - b * v) * b) % p = 0 then
        tcQw (p * m) W (a * u - b * v) (a * v + b * u) else 0) =
        tcQw m (fun u v => W (a * u - b * v) (a * v + b * u)) u v
      rw [e2, if_pos (Int.mul_emod_right _ _), tcQw_pos ⟨q1, q2, hN⟩, tcQw_pos ⟨c1, c2, c3⟩]
  · have hc : (y * a - x * b) % p = 0 := by
      by_cases h : (y * a - x * b) % p = 0
      · exact h
      · exact absurd (if_neg h) hG
    have hQ : tcQw (p * m) W x y ≠ 0 := by
      intro h; apply hG; show (if _ then _ else _) = _; rw [if_pos hc, h]
    obtain ⟨c1, c2, c3⟩ := tcQw_ne hQ
    have d1 := zdvd_of_emod hc
    have d2 : (p : ℤ) ∣ x * a + y * b := by
      obtain ⟨r, hr⟩ := d1
      have : (p : ℤ) ∣ (x * a + y * b) * a := ⟨x + b * r, by linear_combination b * hr - x * hab⟩
      exact (zdvd_mul hp _ _ this).resolve_right hna
    have eu : (p : ℤ) * ((x * a + y * b) / p) = x * a + y * b := Int.mul_ediv_cancel' d2
    have ev : (p : ℤ) * ((y * a - x * b) / p) = y * a - x * b := Int.mul_ediv_cancel' d1
    dsimp only
    generalize (x * a + y * b) / p = u at eu ⊢
    generalize (y * a - x * b) / p = v at ev ⊢
    have hpp : (p : ℤ) * p ≠ 0 := Int.mul_ne_zero hp0 hp0
    have hN : u ^ 2 + v ^ 2 = (m : ℤ) := by
      refine Int.eq_of_mul_eq_mul_left hpp ?_
      have h' : x ^ 2 + y ^ 2 = (p : ℤ) * m := by rw [c3]; push_cast; rfl
      linear_combination (p * u + x * a + y * b) * eu + (p * v + y * a - x * b) * ev
        - (x ^ 2 + y ^ 2) * hab + p * h'
    obtain ⟨b1, b2⟩ := norm_box hN
    have s1 : a * u - b * v = x := by
      refine Int.eq_of_mul_eq_mul_left hp0 ?_
      linear_combination a * eu - b * ev - x * hab
    have s2 : a * v + b * u = y := by
      refine Int.eq_of_mul_eq_mul_left hp0 ?_
      linear_combination a * ev + b * eu - y * hab
    obtain ⟨p1, p2⟩ := prim_mul (u := a) (v := -b) c1 c2 (by omega) (by omega)
    have pu : (p : ℤ) * v % 2 = 0 := by rw [ev, show y * a - x * b = x * -b + y * a by ring]; exact p1
    have pv : ((p : ℤ) * u + p * v) % 4 = 1 := by
      rw [ev, eu, show x * a + y * b + (y * a - x * b) = x * a - y * -b + (x * -b + y * a) by ring]
      exact p2
    obtain ⟨r1, r2⟩ := (prim_scale hpk).mpr ⟨pu, pv⟩
    refine ⟨b1, b2, s1, s2, ?_⟩
    show tcQw m (fun u v => W (a * u - b * v) (a * v + b * u)) u v =
      (if (y * a - x * b) % p = 0 then tcQw (p * m) W x y else 0)
    rw [if_pos hc, tcQw_pos ⟨r1, r2, hN⟩, tcQw_pos ⟨c1, c2, c3⟩]
    show W (a * u - b * v) (a * v + b * u) = W x y
    rw [s1, s2]

/-- `[π ∣ β] + [π̄ ∣ β] = 1 + [p ∣ β]` on primary `β` of norm `pm`, any weight. -/
theorem tc17_split (W : ℤ → ℤ → ℤ) {p : ℕ} (hp : IsPrime p) (hp1 : p % 4 = 1) {a b : ℤ}
    (hab : (p : ℤ) = a ^ 2 + b ^ 2) (m : ℕ) (x y : ℤ) :
    (if (y * a - x * b) % p = 0 then tcQw (p * m) W x y else 0) +
      (if (y * a - x * -b) % p = 0 then tcQw (p * m) W x y else 0) =
      tcQw (p * m) W x y +
        (if x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0 then tcQw (p * m) W x y else 0) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hna := not_dvd_two_sq hp hp3 hab
  have hnb := not_dvd_two_sq hp hp3 (a := b) (b := a) (by rw [hab]; ring)
  have hn2 : ¬ (p : ℤ) ∣ 2 := not_dvd_small hp3 (by decide) (by decide)
  rw [show y * a - x * -b = y * a + x * b by ring]
  by_cases hQ : tcQw (p * m) W x y = 0
  · rw [hQ, ite_self, ite_self, ite_self]
  obtain ⟨-, -, c3⟩ := tcQw_ne hQ
  have h' : x ^ 2 + y ^ 2 = (p : ℤ) * m := by rw [c3]; push_cast; rfl
  by_cases d1 : (y * a - x * b) % p = 0 <;> by_cases d2 : (y * a + x * b) % p = 0
  · obtain ⟨r1, hr1⟩ := zdvd_of_emod d1
    obtain ⟨r2, hr2⟩ := zdvd_of_emod d2
    have hy : (p : ℤ) ∣ y := by
      have : (p : ℤ) ∣ 2 * (y * a) := ⟨r1 + r2, by linear_combination hr1 + hr2⟩
      rcases zdvd_mul hp _ _ this with h | h
      · exact absurd h hn2
      · exact (zdvd_mul hp _ _ h).resolve_right hna
    have hx : (p : ℤ) ∣ x := by
      have : (p : ℤ) ∣ 2 * (x * b) := ⟨r2 - r1, by linear_combination hr2 - hr1⟩
      rcases zdvd_mul hp _ _ this with h | h
      · exact absurd h hn2
      · exact (zdvd_mul hp _ _ h).resolve_right hnb
    rw [if_pos d1, if_pos d2, if_pos ⟨emod_of_zdvd hx, emod_of_zdvd hy⟩]
  · have hn : ¬ (x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0) := fun ⟨e1, e2⟩ => by
      obtain ⟨u, hu⟩ := zdvd_of_emod e1
      obtain ⟨v, hv⟩ := zdvd_of_emod e2
      exact d2 (emod_of_zdvd ⟨v * a + u * b, by rw [hu, hv]; ring⟩)
    rw [if_pos d1, if_neg d2, if_neg hn]
  · have hn : ¬ (x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0) := fun ⟨e1, e2⟩ => by
      obtain ⟨u, hu⟩ := zdvd_of_emod e1
      obtain ⟨v, hv⟩ := zdvd_of_emod e2
      exact d1 (emod_of_zdvd ⟨v * a - u * b, by rw [hu, hv]; ring⟩)
    rw [if_neg d1, if_pos d2, if_neg hn, Int.zero_add, Int.add_zero]
  · exfalso
    have : (p : ℤ) ∣ (y * a - x * b) * (y * a + x * b) :=
      ⟨a ^ 2 * m - x ^ 2, by linear_combination a ^ 2 * h' + x ^ 2 * hab⟩
    rcases zdvd_mul hp _ _ this with h | h
    · exact d1 (emod_of_zdvd h)
    · exact d2 (emod_of_zdvd h)

/-! ## 3. Hecke relations for `P` -/

/-- `R(m) = Σ_{N β = pm, p ∣ β} Re ψ(β)`. -/
def tcR17 (p m : ℕ) : ℤ :=
  tcBox (p * m) (fun x y => if x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0 then
    tcQw (p * m) psiRe17 x y else 0)

/-- **Hecke relation at `p ≡ 1 (mod 4)`**: `2 Re ψ(π) P(m) = P(pm) + R(m)`. -/
theorem tcP17_hecke1 {p : ℕ} (hp : IsPrime p) (hp1 : p % 4 = 1) {a b : ℤ}
    (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0) (h4 : (a + b) % 4 = 1) (m : ℕ) :
    2 * psiRe17 a b * tcP17 m = tcP17 (p * m) + tcR17 p m := by
  have A := tcPw17_pi psiRe17 hp hp1 hab hb h4 m
  have B := tcPw17_pi psiRe17 hp hp1 (a := a) (b := -b) (by rw [hab]; ring) (by omega)
    (by omega) m
  have L : ∀ c, tcBox m (tcQw m fun u v => psiRe17 (a * u - c * v) (a * v + c * u)) =
      psiRe17 a c * tcP17 m + (-psiIm17 a c) * tcI17 m := by
    intro c; unfold tcP17 tcI17; rw [← tcBox_mul, ← tcBox_mul, ← tcBox_add]
    exact tcBox_congr fun x y _ _ => by
      unfold tcQw
      split
      · exact (psi17_mul a c x y).1.trans (by ring)
      · ring
  have S := tcBox_add (p * m)
    (fun x y => if (y * a - x * b) % p = 0 then tcQw (p * m) psiRe17 x y else 0)
    (fun x y => if (y * a - x * -b) % p = 0 then tcQw (p * m) psiRe17 x y else 0)
  rw [A, B, L, L, tcBox_congr (G := fun x y => tcQw (p * m) psiRe17 x y +
      (if x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0 then tcQw (p * m) psiRe17 x y else 0))
      (fun x y _ _ => tc17_split psiRe17 hp hp1 hab m x y), tcBox_add] at S
  rw [show tcP17 (p * m) + tcR17 p m = _ from S, (psi17_conj a b).1, (psi17_conj a b).2]; ring

theorem tcR17_zero {p m : ℕ} (hp2 : 2 ≤ p) (hm : ¬ p ∣ m) : tcR17 p m = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases c : x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0
    · rw [if_pos c]
      by_cases hQ : tcQw (p * m) psiRe17 x y = 0
      · exact hQ
      · exfalso
        obtain ⟨-, -, c3⟩ := tcQw_ne hQ
        exact hm (dvd_m_of hp2 (zdvd_of_emod c.1) (zdvd_of_emod c.2) c3)
    · rw [if_neg c]

/-- `Σ_{N α = m} Re ψ(kα) = k P(m)` for `k` prime to `17`. -/
theorem tcP17_scaled {k : ℤ} (hk : ¬ (17 : ℤ) ∣ k) (m : ℕ) :
    tcBox m (tcQw m fun u v => psiRe17 (k * u) (k * v)) = k * tcP17 m := by
  unfold tcP17
  rw [← tcBox_mul]
  exact tcBox_congr fun x y _ _ => by
    unfold tcQw
    split
    · exact psi17_scale hk x y
    · ring

theorem tcR17_mul {p : ℕ} (hp : IsPrime p) (hp1 : p % 4 = 1) (h17 : p ≠ 17) (m : ℕ) :
    tcR17 p (p * m) = p * tcP17 m := by
  unfold tcR17
  rw [show p * (p * m) = (p * p) * m by rw [Nat.mul_assoc]]
  rw [tcPw17_scale psiRe17 (k := (p : ℤ)) (by omega) (by have := hp.1; omega) (q := p * p)
    (by push_cast; rfl) m]
  exact tcP17_scaled (not_dvd17 hp h17) m

theorem tcP17_3zero {p m : ℕ} (hp : IsPrime p) (h3 : p % 4 = 3) (hm : ¬ p ∣ m) :
    tcP17 (p * m) = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases hQ : tcQw (p * m) psiRe17 x y = 0
    · exact hQ
    · exfalso
      obtain ⟨-, -, c3⟩ := tcQw_ne hQ
      have : (p : ℤ) ∣ x ^ 2 + y ^ 2 := ⟨m, by rw [c3]; push_cast; rfl⟩
      obtain ⟨hx, hy⟩ := sq_dvd3 hp h3 this
      exact hm (dvd_m_of hp.1 hx hy c3)

theorem tcP17_3mul {p : ℕ} (hp : IsPrime p) (h3 : p % 4 = 3) (m : ℕ) :
    tcP17 (p * p * m) = -(p : ℤ) * tcP17 m := by
  have hk : ¬ (17 : ℤ) ∣ -(p : ℤ) := fun h => not_dvd17 hp (by omega) (Int.dvd_neg.mp h)
  rw [← tcP17_scaled hk m, ← tcPw17_scale psiRe17 (k := -(p : ℤ)) (by omega)
    (by have := hp.1; omega) (q := p * p) (by push_cast; ring) m]
  unfold tcP17
  exact tcBox_congr fun x y _ _ => by
    by_cases hQ : tcQw (p * p * m) psiRe17 x y = 0
    · rw [hQ]; split <;> rfl
    · obtain ⟨-, -, c3⟩ := tcQw_ne hQ
      have : (p : ℤ) ∣ x ^ 2 + y ^ 2 := ⟨p * m, by rw [c3]; push_cast; ring⟩
      obtain ⟨hx, hy⟩ := sq_dvd3 hp h3 this
      rw [if_pos ⟨emod_of_zdvd (Int.neg_dvd.mpr hx), emod_of_zdvd (Int.neg_dvd.mpr hy)⟩]

theorem tcP17_2 (m : ℕ) : tcP17 (2 * m) = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases hQ : tcQw (2 * m) psiRe17 x y = 0
    · exact hQ
    · exfalso
      obtain ⟨c1, c2, c3⟩ := tcQw_ne hQ
      have ex : x = 2 * (x / 2) + 1 := by omega
      have ey : y = 2 * (y / 2) := by omega
      generalize x / 2 = s at ex
      generalize y / 2 = t at ey
      have e : x ^ 2 + y ^ 2 = 4 * (s * s + s + t * t) + 1 := by rw [ex, ey]; ring
      rw [e] at c3
      push_cast at c3
      generalize s * s + s + t * t = K at c3
      omega

theorem tcP17_17 (m : ℕ) : tcP17 (17 * m) = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases hQ : tcQw (17 * m) psiRe17 x y = 0
    · exact hQ
    · obtain ⟨c1, c2, c3⟩ := tcQw_ne hQ
      have h : (17 : ℤ) ∣ x ^ 2 + y ^ 2 := ⟨m, by rw [c3]; push_cast; rfl⟩
      rw [tcQw_pos ⟨c1, c2, c3⟩]
      exact (psi17_dvd h).1

/-! ## 4. Prime powers and `aₙ` -/

/-- **The values `a_p` at the split primes**: `a_p = 2 Re ψ(π)` for `p = N π`, `π` primary. -/
def ApFormula17 : Prop := ∀ p : ℕ, IsPrime p → p % 4 = 1 → p ≠ 17 → ∀ a b : ℤ,
  (p : ℤ) = a ^ 2 + b ^ 2 → b % 2 = 0 → (a + b) % 4 = 1 → apZ W17 p = 2 * psiRe17 a b

/-- At a bad prime with `a_p = 0`, `P(pᵏ m) = a_{pᵏ} P(m)` reduces to `P(p · _) = 0`. -/
theorem tcP17_pow_bad {p : ℕ} (hbad : (p : ℤ) ∣ W17.Δ) (ha : apZ W17 p = 0)
    (hz : ∀ m, tcP17 (p * m) = 0) (m : ℕ) : ∀ k, tcP17 (p ^ k * m) = apkZ W17 p k * tcP17 m
  | 0 => by rw [pow_zero, Nat.one_mul]; exact (Int.one_mul _).symm
  | k + 1 => by
    rw [apkZ_bad W17 p hbad, ha, zero_pow (Nat.succ_ne_zero k), Int.zero_mul,
      show p ^ (k + 1) * m = p * (p ^ k * m) by ring]
    exact hz _

/-- **`P(pᵏm) = a_{pᵏ} P(m)`** for `p ∤ m`, given `ApFormula17`. -/
theorem tcP17_pow (H : ApFormula17) {p : ℕ} (hp : IsPrime p) {m : ℕ} (hm : ¬ p ∣ m) :
    ∀ k, tcP17 (p ^ k * m) = apkZ W17 p k * tcP17 m := by
  by_cases h2 : p = 2
  · subst h2
    exact tcP17_pow_bad bad_W17_two ap_W17_two tcP17_2 m
  by_cases h17 : p = 17
  · subst h17
    exact tcP17_pow_bad bad_W17_17 ap_W17_17 tcP17_17 m
  have hodd : p % 2 = 1 := by
    by_cases h : p % 2 = 0
    · exfalso
      rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h) with e | e
      · exact absurd e (by decide)
      · exact h2 e.symm
    · omega
  have hg := good_W17 hp h2 h17
  have hrec : ∀ k, apkZ W17 p (k + 1 + 1) =
      apZ W17 p * apkZ W17 p (k + 1) - p * apkZ W17 p k := fun k => by
    show apZ W17 p * apkZ W17 p (k + 1) - (if goodZ W17 p then (p : ℤ) else 0) *
      apkZ W17 p k = _
    rw [if_pos hg]
  have h1' : apkZ W17 p 1 = apZ W17 p := rfl
  suffices HH : ∀ k, tcP17 (p ^ k * m) = apkZ W17 p k * tcP17 m ∧
      tcP17 (p ^ (k + 1) * m) = apkZ W17 p (k + 1) * tcP17 m from fun k => (HH k).1
  by_cases h1 : p % 4 = 1
  · obtain ⟨a, b, hab, hb, h4, -⟩ := fermat_two_sq hp h1
    have hap := H p hp h1 h17 a b hab hb h4
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [pow_zero, Nat.one_mul]; exact (Int.one_mul _).symm, ?_⟩
      have HK := tcP17_hecke1 hp h1 hab hb h4 m
      rw [tcR17_zero hp.1 hm, Int.add_zero] at HK
      rw [Nat.zero_add, pow_one, h1', hap]; exact HK.symm
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have HK := tcP17_hecke1 hp h1 hab hb h4 (p ^ (k + 1) * m)
      have e1 : p * (p ^ (k + 1) * m) = p ^ (k + 1 + 1) * m := by ring
      have e2 : p ^ (k + 1) * m = p * (p ^ k * m) := by ring
      have R := tcR17_mul hp h1 h17 (p ^ k * m)
      rw [← e2] at R
      rw [e1, R, ih.1, ih.2] at HK
      rw [hrec, hap]
      linear_combination -1 * HK
  · have h3 : p % 4 = 3 := by omega
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [pow_zero, Nat.one_mul]; exact (Int.one_mul _).symm, ?_⟩
      rw [Nat.zero_add, pow_one, tcP17_3zero hp h3 hm, h1', ap_W17_three hp h3, Int.zero_mul]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show p ^ (k + 1 + 1) * m = p * p * (p ^ k * m) by ring, tcP17_3mul hp h3, ih.1, hrec,
        ap_W17_three hp h3]
      ring

theorem tcP17_one : tcP17 1 = 1 := by decide +kernel

/-- **The L-series coefficients of `y² = x³ − 17x` are the lattice sums `thetaCoeff17`**, given
the values `a_p = 2 Re ψ(π)` at the split primes `p ≠ 17` (`ApFormula17`), choice-free. -/
theorem aN_W17_eq_of (H : ApFormula17) (n : ℕ) (hn : 0 < n) : aN W17 n = thetaCoeff17 n := by
  rw [thetaCoeff17_eq_tcP17]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1
      rw [show aN W17 1 = 1 from mulN_at_one _ (fun _ => rfl), tcP17_one]
    · obtain ⟨i, -, hi⟩ := exists_exp_pos (show 2 ≤ n by omega)
      have hdvd : nthPrime i ∣ n := by
        have := ZGraph.prime_dvd_eval hi; rwa [eval_ofNat n hn] at this
      have hp := isPrime_nth i
      obtain ⟨k, m, e, hm0, hm⟩ := tc_decomp hp.1 n hn
      have hk : k ≠ 0 := by
        rintro rfl; rw [pow_zero, Nat.one_mul] at e; subst e; exact hm hdvd
      have hmn : m < n := by
        have h2 : nthPrime i ≤ nthPrime i ^ k := Nat.le_self_pow hk _
        have h3 : 2 * m ≤ nthPrime i ^ k * m := Nat.mul_le_mul_right m (by have := hp.1; omega)
        omega
      rw [e, aN_split W17 hm0 hm, tcP17_pow H hp hm, ih m hmn hm0]

end TDLean.Millennium.BSD.CF
