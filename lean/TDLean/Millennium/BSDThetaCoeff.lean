import TDLean.Millennium.BSDGaussMain
import TDLean.Millennium.BSDEulerCx

/-!
# BSD-3: `L(y² = x³ − x, s)` is the CM theta series, coefficientwise, choice-free

**`aN_W32_eq`**: for `n ≥ 1`, `aₙ(W32) = c_n`, where
`f(τ) = Σ_{a ≡ 1 (4), c ∈ ℤ} (−1)^c a q^{a² + 4c²} = Σ c_n qⁿ` (`= η(4τ)²η(8τ)²`), with `c_n`
given by `thetaCoeff`, a double finite sum of `tcTerm` over the box `[−n, n]²`.

Route (Hecke's, by hand, with no Gaussian-integer library):

* `tcBox_reindex`: a box sum is invariant under a bijection of the supports (proved by inserting
  a Kronecker delta and swapping finite sums; mathlib's `Finset` lemmas leak `Classical.choice`).
* `thetaCoeff_eq_tcP`: `c_n = P(n) = Σ Re α` over primary `α = x + iy` (`y` even,
  `x + y ≡ 1 (mod 4)`) of norm `n`, via `(a, c) ↦ ±(a + 2ci)`.
* Hecke relations for `P`: `P(2m) = 0` (`tcP2`); at `p ≡ 3 (4)`, `P(pm) = 0` for `p ∤ m` and
  `P(p²m) = −p P(m)` (`tcP3_zero`, `tcP3_mul`, from `−1` not a square mod `p`); at `p ≡ 1 (4)`,
  `p = a² + b²` primary, `2a P(m) = P(pm) + R(m)` with `R(m) = 0` for `p ∤ m`, `R(pm) = p P(m)`
  (`tcP_hecke1`: `α ↦ πα`, `α ↦ π̄α` hit the `β` divisible by `π`, resp. `π̄`, and
  `[π ∣ β] + [π̄ ∣ β] = 1 + [p ∣ β]` by Euclid's lemma in `ℤ`).
* `tcP_pow`: `P(pᵏm) = a_{pᵏ} P(m)` for `p ∤ m`, against `apkZ`'s recursion, Gauss's
  `a_p = 2a` (`fermat_two_sq`) and `a_p = 0` at `p ≡ 3 (4)` (`ap_W32_three`).
* `aN_split`: `a_{pᵏm} = a_{pᵏ} a_m` for `p ∤ m` (`mulN_split`); strong induction on `n`.

Tier `[propext, Quot.sound]`, no `Classical.choice` (`Audit/MillenniumBSD4.lean`).
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Constructive TDLean.Constructive.Cx TDLean.Factor TDLean.Factor.FactorGraph
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. Finite sums over boxes, choice-free -/

/-- `Σ_{i<n} f i` in `ℤ`. -/
def tcS (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => tcS f k + f k

theorem tcS_congr {f g : ℕ → ℤ} : ∀ n, (∀ i, i < n → f i = g i) → tcS f n = tcS g n
  | 0, _ => rfl
  | n + 1, h => by
    show tcS f n + f n = tcS g n + g n
    rw [tcS_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem tcS_add (f g : ℕ → ℤ) : ∀ n, tcS (fun i => f i + g i) n = tcS f n + tcS g n
  | 0 => rfl
  | n + 1 => by
    show tcS _ n + (f n + g n) = (tcS f n + f n) + (tcS g n + g n)
    rw [tcS_add f g n]; ac_rfl

theorem tcS_mul (c : ℤ) (f : ℕ → ℤ) : ∀ n, tcS (fun i => c * f i) n = c * tcS f n
  | 0 => by show (0 : ℤ) = c * 0; rw [Int.mul_zero]
  | n + 1 => by
    show tcS _ n + c * f n = c * (tcS f n + f n)
    rw [tcS_mul c f n, Int.mul_add]

theorem tcS_zero {f : ℕ → ℤ} : ∀ n, (∀ i, i < n → f i = 0) → tcS f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    show tcS f n + f n = 0
    rw [tcS_zero n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]; rfl

theorem tcS_one {f : ℕ → ℤ} {i0 : ℕ} : ∀ n, i0 < n → (∀ i, i < n → i ≠ i0 → f i = 0) →
    tcS f n = f i0
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h0, h => by
    show tcS f n + f n = f i0
    by_cases e : i0 = n
    · subst e
      rw [tcS_zero i0 (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), Int.zero_add]
    · rw [tcS_one n (by omega) (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne),
        h n (Nat.lt_succ_self n) (Ne.symm e), Int.add_zero]

theorem tcS_swap (F : ℕ → ℕ → ℤ) (m : ℕ) : ∀ n,
    tcS (fun i => tcS (fun j => F i j) m) n = tcS (fun j => tcS (fun i => F i j) n) m
  | 0 => by
    show (0 : ℤ) = _
    exact (tcS_zero m (fun _ _ => rfl)).symm
  | n + 1 => by
    show tcS _ n + tcS (fun j => F n j) m = tcS (fun j => tcS (fun i => F i j) n + F n j) m
    rw [tcS_swap F m n, tcS_add]

/-- `−M ≤ x ≤ M`. -/
def tcIn (M : ℕ) (x : ℤ) : Prop := -(M : ℤ) ≤ x ∧ x ≤ M

/-- `Σ_{x, y ∈ [−M, M]} F x y`. -/
def tcBox (M : ℕ) (F : ℤ → ℤ → ℤ) : ℤ :=
  tcS (fun i => tcS (fun j => F ((i : ℤ) - M) ((j : ℤ) - M)) (2 * M + 1)) (2 * M + 1)

theorem tcIn_idx {M i : ℕ} (h : i < 2 * M + 1) : tcIn M ((i : ℤ) - M) := by
  unfold tcIn; constructor <;> omega

theorem tcBox_congr {M : ℕ} {F G : ℤ → ℤ → ℤ}
    (h : ∀ x y, tcIn M x → tcIn M y → F x y = G x y) : tcBox M F = tcBox M G :=
  tcS_congr _ fun _ hi => tcS_congr _ fun _ hj => h _ _ (tcIn_idx hi) (tcIn_idx hj)

theorem tcBox_add (M : ℕ) (F G : ℤ → ℤ → ℤ) :
    tcBox M (fun x y => F x y + G x y) = tcBox M F + tcBox M G := by
  unfold tcBox
  rw [← tcS_add]
  exact tcS_congr _ fun _ _ => tcS_add _ _ _

theorem tcBox_mul (M : ℕ) (c : ℤ) (F : ℤ → ℤ → ℤ) :
    tcBox M (fun x y => c * F x y) = c * tcBox M F := by
  unfold tcBox
  rw [← tcS_mul]
  exact tcS_congr _ fun _ _ => tcS_mul _ _ _

theorem tcBox_zero {M : ℕ} {F : ℤ → ℤ → ℤ}
    (h : ∀ x y, tcIn M x → tcIn M y → F x y = 0) : tcBox M F = 0 :=
  tcS_zero _ fun _ hi => tcS_zero _ fun _ hj => h _ _ (tcIn_idx hi) (tcIn_idx hj)

theorem tcBox_one {M : ℕ} {F : ℤ → ℤ → ℤ} {x0 y0 : ℤ} (hx : tcIn M x0) (hy : tcIn M y0)
    (h : ∀ x y, tcIn M x → tcIn M y → ¬ (x = x0 ∧ y = y0) → F x y = 0) :
    tcBox M F = F x0 y0 := by
  obtain ⟨i0, hi0⟩ : ∃ i0 : ℕ, (i0 : ℤ) = x0 + M := ⟨(x0 + M).toNat, Int.toNat_of_nonneg (by
    unfold tcIn at hx; omega)⟩
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, (j0 : ℤ) = y0 + M := ⟨(y0 + M).toNat, Int.toNat_of_nonneg (by
    unfold tcIn at hy; omega)⟩
  unfold tcIn at hx hy
  unfold tcBox
  rw [tcS_one (i0 := i0) _ (by omega) (fun i hi hne => tcS_zero _ fun j hj =>
    h _ _ (tcIn_idx hi) (tcIn_idx hj) (fun ⟨e1, _⟩ => hne (by omega)))]
  rw [tcS_one (i0 := j0) _ (by omega) (fun j hj hne =>
    h _ _ (tcIn_idx (show i0 < 2 * M + 1 by omega)) (tcIn_idx hj) (fun ⟨_, e2⟩ => hne (by omega)))]
  rw [show (i0 : ℤ) - M = x0 by omega, show (j0 : ℤ) - M = y0 by omega]

theorem tcS_swap4 (G : ℕ → ℕ → ℕ → ℕ → ℤ) (A B : ℕ) :
    tcS (fun i => tcS (fun j => tcS (fun k => tcS (fun l => G i j k l) B) B) A) A =
      tcS (fun k => tcS (fun l => tcS (fun i => tcS (fun j => G i j k l) A) A) B) B :=
  calc _ = tcS (fun i => tcS (fun k => tcS (fun j => tcS (fun l => G i j k l) B) A) B) A :=
        tcS_congr _ fun i _ => tcS_swap (fun j k => tcS (fun l => G i j k l) B) B A
    _ = tcS (fun i => tcS (fun k => tcS (fun l => tcS (fun j => G i j k l) A) B) B) A :=
        tcS_congr _ fun i _ => tcS_congr _ fun k _ => tcS_swap (fun j l => G i j k l) B A
    _ = tcS (fun k => tcS (fun i => tcS (fun l => tcS (fun j => G i j k l) A) B) A) B :=
        tcS_swap (fun i k => tcS (fun l => tcS (fun j => G i j k l) A) B) B A
    _ = _ := tcS_congr _ fun k _ => tcS_swap (fun i l => tcS (fun j => G i j k l) A) B A

theorem tcBox_swap (M M' : ℕ) (H : ℤ → ℤ → ℤ → ℤ → ℤ) :
    tcBox M (fun a c => tcBox M' (fun x y => H a c x y)) =
      tcBox M' (fun x y => tcBox M (fun a c => H a c x y)) :=
  tcS_swap4 (fun i j k l => H ((i : ℤ) - M) ((j : ℤ) - M) ((k : ℤ) - M') ((l : ℤ) - M')) _ _

/-- **Reindexing a box sum along a bijection of the supports.** -/
theorem tcBox_reindex {M M' : ℕ} {F G : ℤ → ℤ → ℤ} (s1 s2 t1 t2 : ℤ → ℤ → ℤ)
    (h1 : ∀ a c, F a c ≠ 0 → tcIn M' (s1 a c) ∧ tcIn M' (s2 a c) ∧
      t1 (s1 a c) (s2 a c) = a ∧ t2 (s1 a c) (s2 a c) = c ∧ G (s1 a c) (s2 a c) = F a c)
    (h2 : ∀ x y, G x y ≠ 0 → tcIn M (t1 x y) ∧ tcIn M (t2 x y) ∧
      s1 (t1 x y) (t2 x y) = x ∧ s2 (t1 x y) (t2 x y) = y ∧ F (t1 x y) (t2 x y) = G x y) :
    tcBox M F = tcBox M' G := by
  have e1 : tcBox M F = tcBox M (fun a c => tcBox M' (fun x y =>
      if x = s1 a c ∧ y = s2 a c then F a c else 0)) := tcBox_congr fun a c _ _ => by
    by_cases hF : F a c = 0
    · rw [hF]; exact (tcBox_zero fun x y _ _ => by split <;> rfl).symm
    · obtain ⟨hx, hy, -, -, -⟩ := h1 a c hF
      rw [tcBox_one hx hy (fun x y _ _ hne => if_neg hne), if_pos ⟨rfl, rfl⟩]
  rw [e1, tcBox_swap]
  exact tcBox_congr fun x y _ _ => by
    by_cases hG : G x y = 0
    · rw [hG]
      exact tcBox_zero fun a c _ _ => by
        split
        · rename_i hxy
          by_cases hF : F a c = 0
          · exact hF
          · obtain ⟨-, -, -, -, e⟩ := h1 a c hF
            rw [← hxy.1, ← hxy.2] at e; rw [← e]; exact hG
        · rfl
    · obtain ⟨ha, hc, e1, e2, e3⟩ := h2 x y hG
      rw [tcBox_one ha hc (fun a c _ _ hne => ?_), if_pos ⟨e1.symm, e2.symm⟩, e3]
      split
      · rename_i hxy
        by_cases hF : F a c = 0
        · exact hF
        · exfalso; obtain ⟨-, -, f1, f2, -⟩ := h1 a c hF
          rw [← hxy.1, ← hxy.2] at f1 f2
          exact hne ⟨f1.symm, f2.symm⟩
      · rfl


/-! ## 2. Primary Gaussian integers -/

/-- The primary-lattice term of norm `n` with weight `w`: `x + iy ≡ 1 (mod 2 + 2i)`, i.e. `y` even
and `x + y ≡ 1 (mod 4)`. -/
def tcQw (n : ℕ) (w : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ :=
  if y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : ℤ) then w x y else 0

/-- `P(n) = Σ_{α primary, N α = n} Re α`. -/
def tcP (n : ℕ) : ℤ := tcBox n (tcQw n fun x _ => x)

/-- `Σ_{α primary, N α = n} Im α` (it vanishes; we only need that it cancels). -/
def tcY (n : ℕ) : ℤ := tcBox n (tcQw n fun _ y => y)

theorem tcQw_ne {n : ℕ} {w : ℤ → ℤ → ℤ} {x y : ℤ} (h : tcQw n w x y ≠ 0) :
    y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : ℤ) := by
  unfold tcQw at h
  by_cases hc : y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : ℤ)
  · exact hc
  · rw [if_neg hc] at h; exact absurd rfl h

theorem tcQw_pos {n : ℕ} {w : ℤ → ℤ → ℤ} {x y : ℤ}
    (h : y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : ℤ)) : tcQw n w x y = w x y := by
  unfold tcQw; rw [if_pos h]

/-- **The product of primaries is primary.** -/
theorem prim_mul {x y u v : ℤ} (h1 : y % 2 = 0) (h2 : (x + y) % 4 = 1) (h3 : v % 2 = 0)
    (h4 : (u + v) % 4 = 1) :
    (x * v + y * u) % 2 = 0 ∧ ((x * u - y * v) + (x * v + y * u)) % 4 = 1 := by
  have hy : y = 2 * (y / 2) := by omega
  have hv : v = 2 * (v / 2) := by omega
  have ht : u + v = 4 * ((u + v) / 4) + 1 := by omega
  generalize y / 2 = y' at hy
  generalize v / 2 = v' at hv
  generalize (u + v) / 4 = t at ht
  have E1 : x * v + y * u = 2 * (x * v' + y' * u) := by rw [hy, hv]; ring
  have E2 : (x * u - y * v) + (x * v + y * u) = (x + y) + 4 * (x * t + y * t - 2 * y' * v') := by
    linear_combination (x + y) * ht - 2 * y * hv - 4 * v' * hy
  rw [E2, E1]
  generalize x * v' + y' * u = A
  generalize x * t + y * t - 2 * y' * v' = B
  exact ⟨by omega, by omega⟩

/-- Scaling by `k ≡ 1 (mod 4)` preserves and reflects primarity. -/
theorem prim_scale {k u v : ℤ} (hk : k % 4 = 1) :
    (v % 2 = 0 ∧ (u + v) % 4 = 1) ↔ ((k * v) % 2 = 0 ∧ (k * u + k * v) % 4 = 1) := by
  have hj : k = 4 * (k / 4) + 1 := by omega
  generalize k / 4 = j at hj
  have E1 : k * v = v + 4 * (j * v) := by rw [hj]; ring
  have E2 : k * u + k * v = u + v + 4 * (j * u + j * v) := by rw [hj]; ring
  rw [E2, E1]
  generalize j * v = A
  generalize j * u + j * v = B
  constructor
  · intro ⟨a1, a2⟩; exact ⟨by omega, by omega⟩
  · intro ⟨a1, a2⟩; exact ⟨by omega, by omega⟩

/-- A lattice point of norm `n` lies in the box `[−n, n]²`. -/
theorem norm_box {x y : ℤ} {n : ℕ} (h : x ^ 2 + y ^ 2 = (n : ℤ)) : tcIn n x ∧ tcIn n y := by
  have hx := le_sq x
  have hy := le_sq y
  have hx0 : 0 ≤ x ^ 2 := by rw [sq]; exact sq_nonneg' x
  have hy0 : 0 ≤ y ^ 2 := by rw [sq]; exact sq_nonneg' y
  unfold tcIn
  generalize x ^ 2 = X at *
  generalize y ^ 2 = Y at *
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem zdvd_of_emod {a b : ℤ} (h : b % a = 0) : a ∣ b := Int.dvd_of_emod_eq_zero h

theorem emod_of_zdvd {a b : ℤ} (h : a ∣ b) : b % a = 0 := Int.emod_eq_zero_of_dvd h


/-! ## 3. Hecke relations for `P` -/

/-- **Multiplication by a scalar `k ≡ 1 (mod 4)`**: `Σ_{N β = k²m, k ∣ β} Re β = k P(m)`. -/
theorem tcP_scale {k : ℤ} (hk : k % 4 = 1) (hk0 : k ≠ 0) {q : ℕ} (hq : (q : ℤ) = k * k) (m : ℕ) :
    tcBox (q * m) (fun x y => if x % k = 0 ∧ y % k = 0 then tcQw (q * m) (fun x _ => x) x y else 0)
      = k * tcP m := by
  unfold tcP
  rw [← tcBox_mul]
  symm
  refine tcBox_reindex (fun u _ => k * u) (fun _ v => k * v) (fun x _ => x / k) (fun _ y => y / k)
    (fun u v hF => ?_) (fun x y hG => ?_)
  · have hQ : tcQw m (fun x _ => x) u v ≠ 0 := fun h => hF (by rw [h, Int.mul_zero])
    obtain ⟨c1, c2, c3⟩ := tcQw_ne hQ
    have hN : (k * u) ^ 2 + (k * v) ^ 2 = ((q * m : ℕ) : ℤ) := by
      push_cast; rw [hq, ← c3]; ring
    obtain ⟨b1, b2⟩ := norm_box hN
    obtain ⟨p1, p2⟩ := (prim_scale hk).mp ⟨c1, c2⟩
    refine ⟨b1, b2, Int.mul_ediv_cancel_left u hk0, Int.mul_ediv_cancel_left v hk0, ?_⟩
    show (if (k * u) % k = 0 ∧ (k * v) % k = 0 then tcQw (q * m) (fun x _ => x) (k * u) (k * v)
      else 0) = k * tcQw m (fun x _ => x) u v
    rw [if_pos ⟨Int.mul_emod_right k u, Int.mul_emod_right k v⟩, tcQw_pos ⟨p1, p2, hN⟩,
      tcQw_pos ⟨c1, c2, c3⟩]
  · have hc : x % k = 0 ∧ y % k = 0 := by
      by_cases h : x % k = 0 ∧ y % k = 0
      · exact h
      · exact absurd (if_neg h) hG
    have hQ : tcQw (q * m) (fun x _ => x) x y ≠ 0 := by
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
    show k * tcQw m (fun x _ => x) u v =
      (if (k * u) % k = 0 ∧ (k * v) % k = 0 then tcQw (q * m) (fun x _ => x) (k * u) (k * v) else 0)
    rw [if_pos hc, tcQw_pos ⟨c1, c2, c3⟩, tcQw_pos ⟨p1, p2, hN⟩]

/-- A prime `p = a² + b²` does not divide `a`. -/
theorem not_dvd_two_sq {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {a b : ℤ}
    (hab : (p : ℤ) = a ^ 2 + b ^ 2) : ¬ (p : ℤ) ∣ a := by
  intro ⟨k, hk⟩
  have hb2 : (p : ℤ) ∣ b * b := ⟨1 - p * k * k, by rw [hk] at hab; linear_combination -hab⟩
  have hb : (p : ℤ) ∣ b := (zdvd_mul hp b b hb2).elim id id
  obtain ⟨l, hl⟩ := hb
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have e : (p : ℤ) * 1 = p * (p * (k * k + l * l)) := by rw [hk, hl] at hab; linear_combination hab
  have e1 := Int.eq_of_mul_eq_mul_left hp0 e
  exact not_dvd_small h3 (n := 1) (by decide) (by decide) ⟨_, e1⟩

theorem dvd_m_of {p m : ℕ} (hp2 : 2 ≤ p) {x y : ℤ} (hx : (p : ℤ) ∣ x) (hy : (p : ℤ) ∣ y)
    (h : x ^ 2 + y ^ 2 = ((p * m : ℕ) : ℤ)) : p ∣ m := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have e : (p : ℤ) * (p * (u ^ 2 + v ^ 2)) = p * m := by push_cast at h; rw [← h]; ring
  have e1 := Int.eq_of_mul_eq_mul_left hp0 e
  exact Int.ofNat_dvd.mp ⟨_, e1.symm⟩

/-- **Multiplication by `π = a + bi`**: `Σ_{N β = pm, π ∣ β} Re β = Σ_{N α = m} Re(πα)`. -/
theorem tcP_pi {p : ℕ} (hp : IsPrime p) (hp1 : p % 4 = 1) {a b : ℤ}
    (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0) (h4 : (a + b) % 4 = 1) (m : ℕ) :
    tcBox (p * m) (fun x y => if (y * a - x * b) % p = 0 then tcQw (p * m) (fun x _ => x) x y
      else 0) = tcBox m (tcQw m fun x y => a * x - b * y) := by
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
        tcQw (p * m) (fun x _ => x) (a * u - b * v) (a * v + b * u) else 0) =
        tcQw m (fun x y => a * x - b * y) u v
      rw [e2, if_pos (Int.mul_emod_right _ _), tcQw_pos ⟨q1, q2, hN⟩, tcQw_pos ⟨c1, c2, c3⟩]
  · have hc : (y * a - x * b) % p = 0 := by
      by_cases h : (y * a - x * b) % p = 0
      · exact h
      · exact absurd (if_neg h) hG
    have hQ : tcQw (p * m) (fun x _ => x) x y ≠ 0 := by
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
    rw [if_pos hc, tcQw_pos ⟨r1, r2, hN⟩, tcQw_pos ⟨c1, c2, c3⟩, s1]


/-- `R(m) = Σ_{N β = pm, p ∣ β} Re β`. -/
def tcR (p m : ℕ) : ℤ :=
  tcBox (p * m) (fun x y => if x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0 then
    tcQw (p * m) (fun x _ => x) x y else 0)

/-- `[π ∣ β] + [π̄ ∣ β] = 1 + [p ∣ β]` on primary `β` of norm `pm`. -/
theorem tc_split {p : ℕ} (hp : IsPrime p) (hp1 : p % 4 = 1) {a b : ℤ}
    (hab : (p : ℤ) = a ^ 2 + b ^ 2) (m : ℕ) (x y : ℤ) :
    (if (y * a - x * b) % p = 0 then tcQw (p * m) (fun x _ => x) x y else 0) +
      (if (y * a - x * -b) % p = 0 then tcQw (p * m) (fun x _ => x) x y else 0) =
      tcQw (p * m) (fun x _ => x) x y +
        (if x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0 then tcQw (p * m) (fun x _ => x) x y else 0) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hna := not_dvd_two_sq hp hp3 hab
  have hnb := not_dvd_two_sq hp hp3 (a := b) (b := a) (by rw [hab]; ring)
  have hn2 : ¬ (p : ℤ) ∣ 2 := not_dvd_small hp3 (by decide) (by decide)
  rw [show y * a - x * -b = y * a + x * b by ring]
  by_cases hQ : tcQw (p * m) (fun x _ => x) x y = 0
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

/-- **Hecke relation at `p ≡ 1 (mod 4)`**: `a_p P(m) = P(pm) + R(m)` with `a_p = 2a`. -/
theorem tcP_hecke1 {p : ℕ} (hp : IsPrime p) (hp1 : p % 4 = 1) {a b : ℤ}
    (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0) (h4 : (a + b) % 4 = 1) (m : ℕ) :
    2 * a * tcP m = tcP (p * m) + tcR p m := by
  have A := tcP_pi hp hp1 hab hb h4 m
  have B := tcP_pi hp hp1 (a := a) (b := -b) (by rw [hab]; ring) (by omega) (by omega) m
  have L : ∀ c, tcBox m (tcQw m fun x y => a * x - c * y) = a * tcP m + (-c) * tcY m := by
    intro c; unfold tcP tcY; rw [← tcBox_mul, ← tcBox_mul, ← tcBox_add]
    exact tcBox_congr fun x y _ _ => by unfold tcQw; split <;> ring
  have S := tcBox_add (p * m)
    (fun x y => if (y * a - x * b) % p = 0 then tcQw (p * m) (fun x _ => x) x y else 0)
    (fun x y => if (y * a - x * -b) % p = 0 then tcQw (p * m) (fun x _ => x) x y else 0)
  rw [A, B, L, L, tcBox_congr (G := fun x y => tcQw (p * m) (fun x _ => x) x y +
      (if x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0 then tcQw (p * m) (fun x _ => x) x y else 0))
      (fun x y _ _ => tc_split hp hp1 hab m x y), tcBox_add] at S
  rw [show tcP (p * m) + tcR p m = _ from S]; ring

theorem tcR_zero {p m : ℕ} (hp2 : 2 ≤ p) (hm : ¬ p ∣ m) : tcR p m = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases c : x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0
    · rw [if_pos c]
      by_cases hQ : tcQw (p * m) (fun x _ => x) x y = 0
      · exact hQ
      · exfalso
        obtain ⟨-, -, c3⟩ := tcQw_ne hQ
        exact hm (dvd_m_of hp2 (zdvd_of_emod c.1) (zdvd_of_emod c.2) c3)
    · rw [if_neg c]

theorem tcR_mul {p : ℕ} (hp1 : p % 4 = 1) (m : ℕ) : tcR p (p * m) = p * tcP m := by
  unfold tcR
  rw [show p * (p * m) = (p * p) * m by rw [Nat.mul_assoc]]
  exact tcP_scale (k := (p : ℤ)) (by omega) (by omega) (q := p * p) (by push_cast; rfl) m

/-- `p ∣ x² + y²` forces `p ∣ x, y` at `p ≡ 3 (mod 4)`. -/
theorem sq_dvd3 {p : ℕ} (hp : IsPrime p) (h3 : p % 4 = 3) {x y : ℤ}
    (h : (p : ℤ) ∣ x ^ 2 + y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have hy : (p : ℤ) ∣ y := by
    by_cases hy : y % p = 0
    · exact zdvd_of_emod hy
    · exfalso
      obtain ⟨w, hw⟩ := exists_inv' hp y (fun h => hy (emod_of_zdvd h))
      have h1 := Int.emod_add_mul_ediv (y * w) p
      rw [hw] at h1
      generalize y * w / p = r at h1
      obtain ⟨c, hc⟩ := h
      exact neg_one_not_sq hp h3 (x * w)
        ⟨w ^ 2 * c - r * (p * r + 2), by linear_combination w ^ 2 * hc + (1 + p * r + y * w) * h1⟩
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := hy
  have hxx : (p : ℤ) ∣ x * x := ⟨c - p * d * d, by rw [hd] at hc; linear_combination hc⟩
  exact ⟨(zdvd_mul hp x x hxx).elim id id, ⟨d, hd⟩⟩

theorem tcP3_zero {p m : ℕ} (hp : IsPrime p) (h3 : p % 4 = 3) (hm : ¬ p ∣ m) :
    tcP (p * m) = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases hQ : tcQw (p * m) (fun x _ => x) x y = 0
    · exact hQ
    · exfalso
      obtain ⟨-, -, c3⟩ := tcQw_ne hQ
      have : (p : ℤ) ∣ x ^ 2 + y ^ 2 := ⟨m, by rw [c3]; push_cast; rfl⟩
      obtain ⟨hx, hy⟩ := sq_dvd3 hp h3 this
      exact hm (dvd_m_of hp.1 hx hy c3)

theorem tcP3_mul {p : ℕ} (hp : IsPrime p) (h3 : p % 4 = 3) (m : ℕ) :
    tcP (p * p * m) = -(p : ℤ) * tcP m := by
  rw [← tcP_scale (k := -(p : ℤ)) (by omega) (by have := hp.1; omega) (q := p * p)
    (by push_cast; ring) m]
  unfold tcP
  exact tcBox_congr fun x y _ _ => by
    by_cases hQ : tcQw (p * p * m) (fun x _ => x) x y = 0
    · rw [hQ]; split <;> rfl
    · obtain ⟨-, -, c3⟩ := tcQw_ne hQ
      have : (p : ℤ) ∣ x ^ 2 + y ^ 2 := ⟨p * m, by rw [c3]; push_cast; ring⟩
      obtain ⟨hx, hy⟩ := sq_dvd3 hp h3 this
      rw [if_pos ⟨emod_of_zdvd (Int.neg_dvd.mpr hx), emod_of_zdvd (Int.neg_dvd.mpr hy)⟩]

theorem tcP2 (m : ℕ) : tcP (2 * m) = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases hQ : tcQw (2 * m) (fun x _ => x) x y = 0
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

/-! ## 4. The theta coefficients -/

/-- One lattice term of the CM theta series. -/
def tcTerm (n : ℕ) (a c : ℤ) : ℤ :=
  if a % 4 = 1 ∧ a ^ 2 + 4 * c ^ 2 = (n : ℤ) then (-1) ^ c.natAbs * a else 0

/-- `c_n = Σ_{a ≡ 1 (4), a² + 4c² = n} (−1)^c a`, a finite sum over the box `[−n, n]²`. -/
def thetaCoeff (n : ℕ) : ℤ :=
  tcS (fun i => tcS (fun j => tcTerm n ((i : ℤ) - n) ((j : ℤ) - n)) (2 * n + 1)) (2 * n + 1)

theorem thetaCoeff_eq_box (n : ℕ) : thetaCoeff n = tcBox n (tcTerm n) := rfl

theorem neg_one_pow_natAbs (c : ℤ) : (-1 : ℤ) ^ c.natAbs = if c % 2 = 0 then 1 else -1 := by
  by_cases h : c % 2 = 0
  · rw [if_pos h]
    have : c.natAbs = 2 * (c.natAbs / 2) := by rcases Int.natAbs_eq c with e | e <;> omega
    rw [this, Int.pow_mul, show ((-1 : ℤ)) ^ 2 = 1 by decide, Int.one_pow]
  · rw [if_neg h]
    have : c.natAbs = 2 * (c.natAbs / 2) + 1 := by rcases Int.natAbs_eq c with e | e <;> omega
    rw [this, neg_one_pow_odd]

/-- **`c_n = Σ_{α primary, N α = n} Re α`**: `(a, c) ↦ ±(a + 2ci)`. -/
theorem thetaCoeff_eq_tcP (n : ℕ) : thetaCoeff n = tcP n := by
  rw [thetaCoeff_eq_box]
  unfold tcP
  refine tcBox_reindex (fun a c => if c % 2 = 0 then a else -a)
    (fun a c => if c % 2 = 0 then 2 * c else -(2 * c))
    (fun x _ => if x % 4 = 1 then x else -x) (fun x y => if x % 4 = 1 then y / 2 else -(y / 2))
    (fun a c hF => ?_) (fun x y hG => ?_)
  · have hc : a % 4 = 1 ∧ a ^ 2 + 4 * c ^ 2 = (n : ℤ) := by
      unfold tcTerm at hF
      by_cases h : a % 4 = 1 ∧ a ^ 2 + 4 * c ^ 2 = (n : ℤ)
      · exact h
      · rw [if_neg h] at hF; exact absurd rfl hF
    have hT : tcTerm n a c = (-1) ^ c.natAbs * a := by unfold tcTerm; rw [if_pos hc]
    rw [hT, neg_one_pow_natAbs]
    dsimp only
    by_cases h2 : c % 2 = 0
    · simp only [if_pos h2]
      have hN : a ^ 2 + (2 * c) ^ 2 = (n : ℤ) := by rw [← hc.2]; ring
      obtain ⟨b1, b2⟩ := norm_box hN
      refine ⟨b1, b2, by rw [if_pos hc.1], by rw [if_pos hc.1]; omega, ?_⟩
      rw [tcQw_pos ⟨by omega, by omega, hN⟩, Int.one_mul]
    · simp only [if_neg h2]
      have hN : (-a) ^ 2 + (-(2 * c)) ^ 2 = (n : ℤ) := by rw [← hc.2]; ring
      obtain ⟨b1, b2⟩ := norm_box hN
      have hna : ¬ (-a) % 4 = 1 := by omega
      refine ⟨b1, b2, by rw [if_neg hna]; omega, by rw [if_neg hna]; omega, ?_⟩
      rw [tcQw_pos ⟨by omega, by omega, hN⟩]; ring
  · obtain ⟨c1, c2, c3⟩ := tcQw_ne hG
    obtain ⟨b1, b2⟩ := norm_box c3
    unfold tcIn at b1 b2
    dsimp only
    have ey : y = 2 * (y / 2) := by omega
    by_cases h4 : x % 4 = 1
    · simp only [if_pos h4]
      have hy2 : (y / 2) % 2 = 0 := by omega
      have hc' : x % 4 = 1 ∧ x ^ 2 + 4 * (y / 2) ^ 2 = (n : ℤ) := ⟨h4, by
        rw [← c3]; generalize y / 2 = t at ey ⊢; rw [ey]; ring⟩
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by rw [if_pos hy2], by
        rw [if_pos hy2]; omega, ?_⟩
      unfold tcTerm
      rw [if_pos hc', neg_one_pow_natAbs, if_pos hy2, Int.one_mul, tcQw_pos ⟨c1, c2, c3⟩]
    · simp only [if_neg h4]
      have hy2 : ¬ (-(y / 2)) % 2 = 0 := by omega
      have hc' : (-x) % 4 = 1 ∧ (-x) ^ 2 + 4 * (-(y / 2)) ^ 2 = (n : ℤ) := ⟨by omega, by
        rw [← c3]; generalize y / 2 = t at ey ⊢; rw [ey]; ring⟩
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by rw [if_neg hy2]; omega, by
        rw [if_neg hy2]; omega, ?_⟩
      unfold tcTerm
      rw [if_pos hc', neg_one_pow_natAbs, if_neg hy2, tcQw_pos ⟨c1, c2, c3⟩]; ring

/-! ## 5. Prime powers -/

theorem apkZ_W32_two : ∀ k, apkZ W32 2 (k + 1) = 0
  | 0 => by decide +kernel
  | k + 1 => by
    have hg : goodZ W32 2 = false := by decide +kernel
    show apZ W32 2 * apkZ W32 2 (k + 1) - (if goodZ W32 2 then ((2 : ℕ) : ℤ) else 0) *
      apkZ W32 2 k = 0
    rw [apkZ_W32_two k, Int.mul_zero, hg, if_neg Bool.false_ne_true, Int.zero_mul, Int.sub_zero]

theorem goodZ_W32 {p : ℕ} (hp : IsPrime p) (h2 : p % 2 = 1) : goodZ W32 p = true :=
  (goodZ_iff W32 p).mpr fun h => by
    rw [show W32.Δ = ((64 : ℕ) : ℤ) by decide] at h
    have h' := Int.ofNat_dvd.mp h
    have hle := Nat.le_of_dvd (by decide) h'
    have key : ∀ q, q < 65 → q ∣ 64 → q % 2 = 1 → q = 1 := by decide
    have := key p (by omega) h' h2
    have := hp.1
    omega

/-- **`c_{pᵏm} = a_{pᵏ} c_m`** for `p ∤ m`. -/
theorem tcP_pow {p : ℕ} (hp : IsPrime p) {m : ℕ} (hm : ¬ p ∣ m) :
    ∀ k, tcP (p ^ k * m) = apkZ W32 p k * tcP m := by
  by_cases h2 : p % 2 = 0
  · have hp2 : p = 2 := by
      rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h2) with h | h
      · exact absurd h (by decide)
      · exact h.symm
    subst hp2
    intro k
    cases k with
    | zero => rw [pow_zero, Nat.one_mul]; exact (Int.one_mul _).symm
    | succ k =>
      rw [apkZ_W32_two, Int.zero_mul, show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by ring]
      exact tcP2 _
  · have hg := goodZ_W32 hp (by omega)
    have hrec : ∀ k, apkZ W32 p (k + 1 + 1) =
        apZ W32 p * apkZ W32 p (k + 1) - p * apkZ W32 p k := fun k => by
      show apZ W32 p * apkZ W32 p (k + 1) - (if goodZ W32 p then (p : ℤ) else 0) *
        apkZ W32 p k = _
      rw [if_pos hg]
    have h1' : apkZ W32 p 1 = apZ W32 p := rfl
    suffices H : ∀ k, tcP (p ^ k * m) = apkZ W32 p k * tcP m ∧
        tcP (p ^ (k + 1) * m) = apkZ W32 p (k + 1) * tcP m from fun k => (H k).1
    by_cases h1 : p % 4 = 1
    · obtain ⟨a, b, hab, hb, h4, hap⟩ := fermat_two_sq hp h1
      intro k
      induction k with
      | zero =>
        refine ⟨by rw [pow_zero, Nat.one_mul]; exact (Int.one_mul _).symm, ?_⟩
        have H := tcP_hecke1 hp h1 hab hb h4 m
        rw [tcR_zero hp.1 hm, Int.add_zero] at H
        rw [Nat.zero_add, pow_one, h1', hap]; exact H.symm
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have H := tcP_hecke1 hp h1 hab hb h4 (p ^ (k + 1) * m)
        have e1 : p * (p ^ (k + 1) * m) = p ^ (k + 1 + 1) * m := by ring
        have e2 : p ^ (k + 1) * m = p * (p ^ k * m) := by ring
        have R := tcR_mul h1 (p ^ k * m)
        rw [← e2] at R
        rw [e1, R, ih.1, ih.2] at H
        rw [hrec, hap]
        linear_combination -1 * H
    · have h3 : p % 4 = 3 := by omega
      intro k
      induction k with
      | zero =>
        refine ⟨by rw [pow_zero, Nat.one_mul]; exact (Int.one_mul _).symm, ?_⟩
        rw [Nat.zero_add, pow_one, tcP3_zero hp h3 hm, h1', ap_W32_three hp h3, Int.zero_mul]
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        rw [show p ^ (k + 1 + 1) * m = p * p * (p ^ k * m) by ring, tcP3_mul hp h3, ih.1, hrec,
          ap_W32_three hp h3]
        ring

/-! ## 6. The coefficients of `L(E, s)` -/

theorem mulN_prime_pow (c : ℕ → ℕ → ℤ) (hc : ∀ j, c j 0 = 1) (i k : ℕ) :
    mulN c (nthPrime i ^ k) = c i k := by
  unfold mulN mulV
  rw [ofNat_prime_pow]
  rw [zprod_congr _ (g := fun j => if j = i then c i k else 1) (fun j _ => by
    show c j (FactorGraph.exp (single i k) j) = _
    rw [exp_single]
    by_cases h : j = i
    · change _ = if j = i then c i k else 1; rw [if_pos h, if_pos h, h]
    · change _ = if j = i then c i k else 1; rw [if_neg h, if_neg h, hc])]
  rw [zprod_single_val]
  by_cases hk : k = 0
  · subst hk; rw [hc]; split <;> rfl
  · have h1 := lt_nthPrime' i
    have h2 : nthPrime i ≤ nthPrime i ^ k := Nat.le_self_pow hk _
    rw [if_pos (by omega)]

/-- `a_{pᵏm} = a_{pᵏ} a_m` for `p ∤ m`. -/
theorem aN_split (W : WeierstrassCurve ℤ) {i k m : ℕ} (hm0 : 0 < m) (hm : ¬ nthPrime i ∣ m) :
    aN W (nthPrime i ^ k * m) = apkZ W (nthPrime i) k * aN W m := by
  have hc0 : ∀ j, cW W j 0 = 1 := fun j => rfl
  have hp2 := (isPrime_nth i).1
  unfold aN
  rw [mulN_split (cW W) hc0 (fun j => decide (j = i)) (Nat.pow_pos (by omega)) hm0 ?_ ?_,
    mulN_prime_pow _ hc0]
  · rfl
  · intro j hj; rw [ofNat_prime_pow, exp_single, if_neg (of_decide_eq_false hj)]
  · intro j hj
    have := of_decide_eq_true hj
    subst this
    rcases Nat.eq_zero_or_pos (FactorGraph.exp (ofNat m) j) with h | h
    · exact h
    · exfalso; apply hm
      have := ZGraph.prime_dvd_eval h; rwa [eval_ofNat m hm0] at this

theorem tc_decomp {p : ℕ} (hp2 : 2 ≤ p) : ∀ n, 0 < n → ∃ k m, n = p ^ k * m ∧ 0 < m ∧ ¬ p ∣ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n % p = 0
    · have hd := Nat.dvd_of_mod_eq_zero h
      obtain ⟨k, m, e, hm0, hm⟩ := ih (n / p) (Nat.div_lt_self hn (by omega))
        (Nat.div_pos (Nat.le_of_dvd hn hd) (by omega))
      refine ⟨k + 1, m, ?_, hm0, hm⟩
      have := Nat.div_mul_cancel hd
      rw [← this, e]; ring
    · exact ⟨0, n, by rw [pow_zero, Nat.one_mul], hn, fun hd => h (Nat.mod_eq_zero_of_dvd hd)⟩

theorem tcP_one : tcP 1 = 1 := by decide +kernel

/-- **The L-series coefficients of `y² = x³ − x` are the coefficients of the CM theta series**
`Σ_{a ≡ 1 (4), c} (−1)^c a q^{a² + 4c²}`, choice-free. -/
theorem aN_W32_eq (n : ℕ) (hn : 0 < n) : aN W32 n = thetaCoeff n := by
  rw [thetaCoeff_eq_tcP]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1
      rw [show aN W32 1 = 1 from mulN_at_one _ (fun _ => rfl), tcP_one]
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
      rw [e, aN_split W32 hm0 hm, tcP_pow hp hm, ih m hmn hm0]

end TDLean.Millennium.BSD.CF
