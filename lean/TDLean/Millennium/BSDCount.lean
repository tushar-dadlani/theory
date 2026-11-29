import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import TDLean.Factor.PureUnique
import TDLean.PureReal.PHasse

/-!
# BSD, choice-free: point counts, Hasse for every integral model, prime powers

The coefficients of `L(E, s)` without `ZMod`, finsets or `Classical.choice`: integer residues and
literal counts over `[0, p)²`, tier `[propext, Quot.sound]` (the Constructive tier), on top of
the axiom-free `PureReal.Hasse.hasse` and `Factor.Pure.euclid_lemma`. `BSDCountBridge.lean`
(classical) identifies everything with `BSD.ap`, `BSD.apk`.

* `cntW W p`: `#{(x, y) ∈ [0, p)² : p ∣ y² + a₁xy + a₃y − x³ − a₂x² − a₄x − a₆}`;
  `apZ W p = p − cntW W p` (`= p + 1 − #Ẽ(𝔽_p)`).
* **`apZ_bound`**: `−p ≤ a_p ≤ p` at every prime (`cntY_le_two`: a quadratic in `y` has at most
  two roots mod `p`, by Euclid's lemma).
* **`hasseZ`**: `a_p² ≤ 4p` at every prime `p ∤ Δ`, for **every integral Weierstrass model**.
  For `p ≥ 5`: `cntW_eq_affN`, the count of `W` is PureReal's count of the short model
  `Y² = X³ − 27c₄X − 54c₆`, through `short_identity` (`Y² − f(X) = 6⁶ · eqn` with
  `X = 36x + 3b₂`, `Y = 216y + 108(a₁x + a₃)`) and `reindex` (an affine change of variable mod
  `p` does not change a sum, by double counting with a Bezout inverse); `short_good` transports
  `p ∤ Δ` (`4A³ + 27B² = −2⁸3¹²Δ`). For `p = 2, 3`: `|a_p| ≤ p` already gives `a_p² ≤ 4p`.
* **`apkZ_good_sq`**: `a_{pᵏ}² ≤ (k+1)² pᵏ` at good `p`. No square roots: the recursion keeps
  `a_{p^{k+1}}² − a_p a_{p^{k+1}} a_{pᵏ} + p a_{pᵏ}² = p^{k+1}` (`apkZ_inv`), and
  `4(k+1)((k+2)² p^{k+1} − a_{p^{k+1}}²)` is written as a sum of products of nonnegative terms.
* **`apkZ_bad_sq`**: `a_{pᵏ}² ≤ p^{2k}` at bad `p`.

Choice leaks avoided (each checked by `#print axioms`): `exact_mod_cast`, `linarith`,
`nlinarith`, `linear_combination` on inequalities, `LT.lt.le`, `rw` closing `≤` goals by `rfl`,
`omega` with `¬(A ∧ B)` hypotheses, and `decide` on anything that mentions `ZMod`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. Finite sums over `[0, m)` -/

/-- `Σ_{y<m} g y`. -/
def sumN (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sumN g m + g m

/-- `1` if `b`, else `0`. -/
def ind (b : Bool) : ℕ := cond b 1 0

theorem sumN_congr {g h : ℕ → ℕ} : ∀ m, (∀ y, y < m → g y = h y) → sumN g m = sumN h m
  | 0, _ => rfl
  | m + 1, H => by
    change sumN g m + g m = sumN h m + h m
    rw [sumN_congr m (fun y hy => H y (by omega)), H m (by omega)]

theorem sumN_le {g h : ℕ → ℕ} : ∀ m, (∀ y, y < m → g y ≤ h y) → sumN g m ≤ sumN h m
  | 0, _ => Nat.le_refl _
  | m + 1, H => Nat.add_le_add (sumN_le m (fun y hy => H y (by omega))) (H m (by omega))

theorem sumN_le_mul {g : ℕ → ℕ} (c : ℕ) : ∀ m, (∀ y, y < m → g y ≤ c) → sumN g m ≤ m * c
  | 0, _ => by change 0 ≤ 0 * c; rw [Nat.zero_mul]
  | m + 1, H => by
    change sumN g m + g m ≤ (m + 1) * c
    rw [Nat.succ_mul]
    exact Nat.add_le_add (sumN_le_mul c m (fun y hy => H y (by omega))) (H m (by omega))

theorem sumN_add (g h : ℕ → ℕ) : ∀ m, sumN (fun y => g y + h y) m = sumN g m + sumN h m
  | 0 => rfl
  | m + 1 => by
    change sumN (fun y => g y + h y) m + (g m + h m) = (sumN g m + g m) + (sumN h m + h m)
    rw [sumN_add g h m]; omega

theorem sumN_zero : ∀ m, sumN (fun _ => 0) m = 0
  | 0 => rfl
  | m + 1 => by change sumN (fun _ => 0) m + 0 = 0; rw [sumN_zero m]

/-- Exchange of a double sum. -/
theorem sumN_swap (F : ℕ → ℕ → ℕ) (n : ℕ) : ∀ m,
    sumN (fun y => sumN (fun z => F y z) n) m = sumN (fun z => sumN (fun y => F y z) m) n
  | 0 => (sumN_zero n).symm
  | m + 1 => by
    change sumN (fun y => sumN (fun z => F y z) n) m + sumN (fun z => F m z) n =
      sumN (fun z => sumN (fun y => F y z) m + F m z) n
    rw [sumN_swap F n m, sumN_add]

/-- A sum with a single nonzero term. -/
theorem sumN_single (h : ℕ → ℕ) (t : ℕ) : ∀ m, t < m →
    sumN (fun z => if z = t then h z else 0) m = h t
  | 0, ht => absurd ht (Nat.not_lt_zero _)
  | m + 1, ht => by
    change sumN (fun z => if z = t then h z else 0) m + (if m = t then h m else 0) = h t
    by_cases hm : m = t
    · subst hm
      rw [if_pos rfl, sumN_congr m (g := fun z => if z = m then h z else 0) (h := fun _ => 0)
        (fun y hy => if_neg (by omega)), sumN_zero, Nat.zero_add]
    · rw [if_neg hm, sumN_single h t m (by omega), Nat.add_zero]

/-- A count is nonzero only if there is a witness. -/
theorem sumN_witness (P : ℕ → Bool) : ∀ m, sumN (fun y => ind (P y)) m ≠ 0 →
    ∃ y, y < m ∧ P y = true
  | 0, h => absurd rfl h
  | m + 1, h => by
    cases hP : P m with
    | true => exact ⟨m, by omega, hP⟩
    | false =>
      have : sumN (fun y => ind (P y)) m ≠ 0 := by
        intro h0; apply h; change sumN _ m + ind (P m) = 0; rw [h0, hP]; rfl
      obtain ⟨y, hy, hPy⟩ := sumN_witness P m this
      exact ⟨y, by omega, hPy⟩

/-- **At most two**: if every `y < m` with `P y` is `u` or `v`, then `#{y < m : P y} ≤ 2`. -/
theorem count_le_two (P : ℕ → Bool) (u v : ℕ) : ∀ m, (∀ y, y < m → P y = true → y = u ∨ y = v) →
    sumN (fun y => ind (P y)) m ≤
      (if u < m then 1 else 0) + (if v < m then (if v = u then 0 else 1) else 0)
  | 0, _ => Nat.zero_le _
  | m + 1, H => by
    have ih := count_le_two P u v m (fun y hy => H y (by omega))
    change sumN _ m + ind (P m) ≤ _
    cases hP : P m with
    | false =>
      refine Nat.le_trans (Nat.add_le_add ih (Nat.le_refl _)) ?_
      change _ + 0 ≤ _
      split_ifs <;> omega
    | true =>
      have huv := H m (by omega) hP
      have : ind true = 1 := rfl
      rw [this]
      refine Nat.le_trans (Nat.add_le_add ih (Nat.le_refl _)) ?_
      split_ifs <;> omega

/-! ## 2. Arithmetic mod a prime, in `ℤ` -/

/-- `u ≡ 0 (mod p)`, as a Boolean. -/
def zmodz (p : ℕ) (u : ℤ) : Bool := u % (p : ℤ) == 0

theorem zmodz_iff (p : ℕ) (u : ℤ) : zmodz p u = true ↔ (p : ℤ) ∣ u := by
  unfold zmodz; rw [beq_iff_eq]; exact Int.dvd_iff_emod_eq_zero.symm

theorem zmodz_congr (p : ℕ) {u v : ℤ} (h : (p : ℤ) ∣ u - v) : zmodz p u = zmodz p v := by
  cases hu : zmodz p u <;> cases hv : zmodz p v <;> try rfl
  · have := (zmodz_iff p v).mp hv
    have h2 : (p : ℤ) ∣ u := by
      have := Int.dvd_add h this; rwa [sub_add_cancel] at this
    rw [(zmodz_iff p u).mpr h2] at hu; exact absurd hu (by decide)
  · have := (zmodz_iff p u).mp hu
    have h2 : (p : ℤ) ∣ v := by
      have := Int.dvd_sub this h; rwa [sub_sub_cancel] at this
    rw [(zmodz_iff p v).mpr h2] at hv; exact absurd hv (by decide)

theorem dvd_sub_emod (p : ℕ) (u : ℤ) : (p : ℤ) ∣ u - u % p :=
  ⟨u / p, by have := Int.emod_add_mul_ediv u p; linear_combination -this⟩

/-- `u % p = v` for `0 ≤ v < p` iff `p ∣ u − v`. -/
theorem emod_eq_iff (p : ℕ) (u v : ℤ) (h0 : 0 ≤ v) (h1 : v < p) : u % p = v ↔ (p : ℤ) ∣ u - v := by
  constructor
  · intro h; rw [← h]; exact dvd_sub_emod p u
  · intro h
    have hv : v % p = v := Int.emod_eq_of_lt h0 h1
    rw [← hv]
    exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.emod_eq_zero_of_dvd h)

/-- Euclid's lemma over `ℤ`, from the axiom-free one over `ℕ`. -/
theorem zdvd_mul {p : ℕ} (hp : IsPrime p) (a b : ℤ) (h : (p : ℤ) ∣ a * b) :
    (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  have h' : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr h
  rcases TDLean.Factor.Pure.euclid_lemma hp _ _ h' with h1 | h1
  · exact Or.inl (Int.natAbs_dvd_natAbs.mp h1)
  · exact Or.inr (Int.natAbs_dvd_natAbs.mp h1)

/-- A prime `p ≥ 5` does not divide `2ⁱ3ʲ`. -/
theorem not_dvd_smooth {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (i j : ℕ) :
    ¬ (p : ℤ) ∣ 2 ^ i * 3 ^ j := by
  intro h
  rcases zdvd_mul hp _ _ h with h | h
  · have h' : p ∣ 2 ^ i := by
      have := Int.natAbs_dvd_natAbs.mpr h; rwa [Int.natAbs_pow] at this
    have := Nat.le_of_dvd (by decide) (TDLean.Factor.Pure.prime_dvd_pow hp i h'); omega
  · have h' : p ∣ 3 ^ j := by
      have := Int.natAbs_dvd_natAbs.mpr h; rwa [Int.natAbs_pow] at this
    have := Nat.le_of_dvd (by decide) (TDLean.Factor.Pure.prime_dvd_pow hp j h'); omega

/-- Cancel a factor `2ⁱ3ʲ` in a divisibility by a prime `p ≥ 5`. -/
theorem dvd_cancel_smooth {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (i j : ℕ) (u : ℤ)
    (h : (p : ℤ) ∣ 2 ^ i * 3 ^ j * u) : (p : ℤ) ∣ u :=
  (zdvd_mul hp _ _ h).resolve_left (not_dvd_smooth hp h5 i j)

/-- `2ⁱ3ʲ` is invertible mod a prime `p ≥ 5` (Bezout). -/
theorem exists_inv {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (i j : ℕ) :
    ∃ c' : ℤ, ((2 ^ i * 3 ^ j : ℤ) * c') % p = 1 := by
  set c : ℕ := 2 ^ i * 3 ^ j
  have hg : Nat.gcd c p = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_right c p) with h | h
    · exact h
    · exfalso
      have hd : p ∣ c := h ▸ Nat.gcd_dvd_left c p
      apply not_dvd_smooth hp h5 i j
      obtain ⟨k, hk⟩ := hd
      exact ⟨k, by have := congrArg (fun n : ℕ => (n : ℤ)) hk; push_cast [c] at this; exact this⟩
  have hb := Nat.gcd_eq_gcd_ab c p
  rw [hg] at hb
  refine ⟨Nat.gcdA c p, ?_⟩
  have hc : ((c : ℕ) : ℤ) = 2 ^ i * 3 ^ j := by push_cast [c]; rfl
  rw [← hc]
  have : (c : ℤ) * Nat.gcdA c p = 1 + p * (-(Nat.gcdB c p)) := by linear_combination -hb
  rw [this, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by decide) (by omega)

/-! ## 3. Affine reindexing of a sum mod `p` -/

/-- **Reindexing**: for a `p`-periodic `g` and `c` invertible mod `p`,
`Σ_{y<p} g(cy + d) = Σ_{y<p} g(y)`. Proof by double counting with the explicit inverse map. -/
theorem reindex (p : ℕ) (hp : 0 < p) (g : ℤ → ℕ) (hg : ∀ z, g z = g (z % p)) (c c' d : ℤ)
    (hcc : (c * c') % p = 1) :
    sumN (fun y => g (c * y + d)) p = sumN (fun y => g y) p := by
  have hp' : (0 : ℤ) < p := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℤ, c * c' = 1 + p * t :=
    ⟨c * c' / p, by have := Int.emod_add_mul_ediv (c * c') p; linear_combination -this + hcc⟩
  let τ : ℕ → ℕ := fun y => ((c * y + d) % p).toNat
  let σ : ℕ → ℕ := fun z => ((c' * (z - d)) % p).toNat
  have cast_mod : ∀ u : ℤ, (((u % p).toNat : ℕ) : ℤ) = u % p :=
    fun u => Int.toNat_of_nonneg (Int.emod_nonneg u (by omega))
  have lt_mod : ∀ u : ℤ, (u % p).toNat < p := by
    intro u
    have h1 := Int.emod_lt_of_pos u hp'
    have h2 := Int.emod_nonneg u (show (p : ℤ) ≠ 0 by omega)
    omega
  -- `τ y = z ↔ y = σ z` on `[0, p)`
  have key : ∀ y z : ℕ, y < p → z < p → (τ y = z ↔ y = σ z) := by
    intro y z hy hz
    have e1 : τ y = z ↔ (c * y + d) % p = (z : ℤ) := by
      constructor
      · intro h; rw [← cast_mod]; exact congrArg (fun n : ℕ => (n : ℤ)) h
      · intro h; apply Int.ofNat.inj
        change (((c * y + d) % p).toNat : ℤ) = (z : ℤ); rw [cast_mod, h]
    have e2 : y = σ z ↔ (c' * (z - d)) % p = (y : ℤ) := by
      constructor
      · intro h; rw [← cast_mod]; exact congrArg _ h.symm
      · intro h; apply Int.ofNat.inj; change (y : ℤ) = ((σ z : ℕ) : ℤ); rw [cast_mod, h]
    rw [e1, e2, emod_eq_iff p _ _ (by omega) (by omega),
      emod_eq_iff p _ _ (by omega) (by omega)]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-(c' * k) + t * y, by linear_combination (-c') * hk + y * ht⟩
    · rintro ⟨k, hk⟩
      exact ⟨-(c * k) + t * (z - d), by linear_combination (-c) * hk + (z - d) * ht⟩
  calc sumN (fun y => g (c * y + d)) p
      = sumN (fun y => sumN (fun z => if z = τ y then g z else 0) p) p := by
        refine sumN_congr p (fun y _ => ?_)
        rw [sumN_single (fun z => g z) (τ y) p (lt_mod _), hg (c * y + d)]
        rw [cast_mod]
    _ = sumN (fun z => sumN (fun y => if z = τ y then g z else 0) p) p := sumN_swap _ p p
    _ = sumN (fun z => g z) p := by
        refine sumN_congr p (fun z hz => ?_)
        rw [sumN_congr p (g := fun y => if z = τ y then g z else 0)
          (h := fun y => if y = σ z then (fun _ => g z) y else 0) (fun y hy => ?_)]
        · exact sumN_single (fun _ => g z) (σ z) p (lt_mod _)
        · change (if z = τ y then g z else 0) = (if y = σ z then g z else 0)
          by_cases h : y = σ z
          · rw [if_pos h, if_pos ((key y z hy hz).mpr h).symm]
          · rw [if_neg h, if_neg (fun h' => h ((key y z hy hz).mp h'.symm))]

/-! ## 4. Point counts of an integral Weierstrass model, without `ZMod` -/

section Curve

variable (W : WeierstrassCurve ℤ)

/-- `y² + a₁xy + a₃y − (x³ + a₂x² + a₄x + a₆)`. -/
def eqnZ (x y : ℤ) : ℤ :=
  y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)

/-- `#{y < p : (x, y) ∈ Ẽ(𝔽_p)}`. -/
def cntY (p : ℕ) (x : ℤ) : ℕ := sumN (fun y => ind (zmodz p (eqnZ W x y))) p

/-- `#{(x, y) ∈ [0, p)² : y² + a₁xy + a₃y ≡ x³ + a₂x² + a₄x + a₆ (mod p)}`. -/
def cntW (p : ℕ) : ℕ := sumN (fun x => cntY W p x) p

/-- **`a_p = p + 1 − #Ẽ(𝔽_p)`**, the point at infinity counted: `p − (affine count)`. -/
def apZ (p : ℕ) : ℤ := p - cntW W p

/-- The short model `Y² = X³ + AX + B`, `A = −27c₄`, `B = −54c₆`. -/
def fS (X : ℤ) : ℤ := X ^ 3 + (-27 * W.c₄) * X + (-54 * W.c₆)

/-- The change of variables to the short model: `6⁶ ·` the Weierstrass equation. -/
theorem short_identity (x y : ℤ) :
    (216 * y + 108 * (W.a₁ * x + W.a₃)) ^ 2 - fS W (36 * x + 3 * W.b₂) =
      2 ^ 6 * 3 ^ 6 * eqnZ W x y := by
  simp only [fS, eqnZ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

/-- `4A³ + 27B² = −2⁸3¹²Δ`. -/
theorem short_disc : 4 * (-27 * W.c₄) ^ 3 + 27 * (-54 * W.c₆) ^ 2 = 2 ^ 8 * 3 ^ 12 * (-W.Δ) := by
  linear_combination (78732 : ℤ) * W.c_relation

/-! ### At most two `y` per `x`: `|a_p| ≤ p` -/

theorem cntY_le_two {p : ℕ} (hp : IsPrime p) (x : ℤ) : cntY W p x ≤ 2 := by
  have hp0 : 0 < p := by have := hp.1; omega
  by_cases h0 : cntY W p x = 0
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨y₀, hy₀, hP₀⟩ := sumN_witness _ p h0
  set v : ℕ := ((-(y₀ : ℤ) - (W.a₁ * x + W.a₃)) % p).toNat
  have hv : ((v : ℕ) : ℤ) = (-(y₀ : ℤ) - (W.a₁ * x + W.a₃)) % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have H : ∀ y, y < p → zmodz p (eqnZ W x y) = true → y = y₀ ∨ y = v := by
    intro y hy hP
    have h1 := (zmodz_iff p _).mp hP
    have h2 := (zmodz_iff p _).mp hP₀
    have h3 : (p : ℤ) ∣ ((y : ℤ) - y₀) * ((y : ℤ) - (-(y₀ : ℤ) - (W.a₁ * x + W.a₃))) := by
      have := Int.dvd_sub h1 h2
      have e : eqnZ W x y - eqnZ W x y₀ =
          ((y : ℤ) - y₀) * ((y : ℤ) - (-(y₀ : ℤ) - (W.a₁ * x + W.a₃))) := by
        simp only [eqnZ]; ring
      rwa [e] at this
    rcases zdvd_mul hp _ _ h3 with h | h
    · left
      have := (emod_eq_iff p (y : ℤ) (y₀ : ℤ) (by omega) (by omega)).mpr h
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
      omega
    · right
      have h' : (p : ℤ) ∣ (-(y₀ : ℤ) - (W.a₁ * x + W.a₃)) - (y : ℤ) :=
        by obtain ⟨k, hk⟩ := h; exact ⟨-k, by linear_combination -hk⟩
      have := (emod_eq_iff p _ (y : ℤ) (by omega) (by omega)).mpr h'
      rw [← hv] at this
      omega
  have := count_le_two _ y₀ v p H
  unfold cntY
  refine Nat.le_trans this ?_
  split_ifs <;> omega

theorem cntW_le {p : ℕ} (hp : IsPrime p) : cntW W p ≤ p * 2 :=
  sumN_le_mul 2 p (fun x _ => cntY_le_two W hp x)

/-- **The trivial bound** `|a_p| ≤ p`, at every prime, good or bad. -/
theorem apZ_bound {p : ℕ} (hp : IsPrime p) : -(p : ℤ) ≤ apZ W p ∧ apZ W p ≤ p := by
  have := cntW_le W hp
  unfold apZ
  constructor <;> omega

end Curve

/-! ## 5. Transfer to the short model, and Hasse -/

section Short

variable (W : WeierstrassCurve ℤ)

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (h.mpr rfl) (by decide)
  · exact absurd (h.mp rfl) (by decide)
  · rfl

theorem zmodz_eq_of_iff (p : ℕ) {u v : ℤ} (h : (p : ℤ) ∣ u ↔ (p : ℤ) ∣ v) :
    zmodz p u = zmodz p v :=
  bool_eq_of_iff ((zmodz_iff p u).trans (h.trans (zmodz_iff p v).symm))

/-- `#{Y < p : Y² ≡ X³ + AX + B (mod p)}`. -/
def cntS (p : ℕ) (X : ℤ) : ℕ := sumN (fun Y => ind (zmodz p ((Y : ℤ) ^ 2 - fS W X))) p

theorem gS_periodic (p : ℕ) (X : ℤ) (Y : ℤ) :
    ind (zmodz p (Y ^ 2 - fS W X)) = ind (zmodz p ((Y % p) ^ 2 - fS W X)) := by
  congr 1
  apply zmodz_congr
  obtain ⟨k, hk⟩ := dvd_sub_emod p Y
  exact ⟨k * (Y + Y % p), by linear_combination (Y + Y % p) * hk⟩

theorem cntS_periodic (p : ℕ) (X : ℤ) : cntS W p X = cntS W p (X % p) := by
  refine sumN_congr p (fun Y _ => ?_)
  congr 1
  apply zmodz_congr
  obtain ⟨k, hk⟩ := dvd_sub_emod p X
  refine ⟨-(k * (X ^ 2 + X * (X % p) + (X % p) ^ 2 + (-27 * W.c₄))), ?_⟩
  simp only [fS]
  linear_combination (-(X ^ 2 + X * (X % p) + (X % p) ^ 2 + (-27 * W.c₄))) * hk

/-- Per `x`, the count of `W` is the count of the short model at `X = 36x + 3b₂`. -/
theorem cntY_eq {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (x : ℤ) :
    cntY W p x = cntS W p (2 ^ 2 * 3 ^ 2 * x + 3 * W.b₂) := by
  obtain ⟨c', hc'⟩ := exists_inv hp h5 3 3
  have hp0 : 0 < p := by omega
  let g : ℤ → ℕ := fun Y => ind (zmodz p (Y ^ 2 - fS W (2 ^ 2 * 3 ^ 2 * x + 3 * W.b₂)))
  calc cntY W p x = sumN (fun y => g (2 ^ 3 * 3 ^ 3 * y + 108 * (W.a₁ * x + W.a₃))) p := by
        refine sumN_congr p (fun y _ => ?_)
        change ind _ = ind _
        congr 1
        apply zmodz_eq_of_iff
        have e' : (2 ^ 3 * 3 ^ 3 * (y : ℤ) + 108 * (W.a₁ * x + W.a₃)) ^ 2 -
            fS W (2 ^ 2 * 3 ^ 2 * x + 3 * W.b₂) = 2 ^ 6 * 3 ^ 6 * eqnZ W x y := by
          have e := short_identity W x y
          norm_num only at e ⊢; exact e
        rw [e']
        exact ⟨fun h => Int.dvd_trans h (Int.dvd_mul_left _ _), dvd_cancel_smooth hp h5 6 6 _⟩
    _ = sumN (fun y => g y) p :=
        reindex p hp0 g (fun z => gS_periodic W p _ z) _ c' _ hc'
    _ = cntS W p (2 ^ 2 * 3 ^ 2 * x + 3 * W.b₂) := rfl

theorem cntW_eq_sumS {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) :
    cntW W p = sumN (fun X => cntS W p X) p := by
  obtain ⟨c', hc'⟩ := exists_inv hp h5 2 2
  calc cntW W p = sumN (fun x => cntS W p (2 ^ 2 * 3 ^ 2 * x + 3 * W.b₂)) p :=
        sumN_congr p (fun x _ => cntY_eq W hp h5 x)
    _ = _ := reindex p (by omega) (cntS W p) (cntS_periodic W p) _ c' _ hc'

/-- The short coefficients as naturals `< p`, the input of `PureReal.Hasse`. -/
def shA (p : ℕ) : ℕ := ((-27 * W.c₄) % p).toNat
def shB (p : ℕ) : ℕ := ((-54 * W.c₆) % p).toNat

theorem cast_toNat_emod {p : ℕ} (hp : 0 < p) (u : ℤ) : (((u % p).toNat : ℕ) : ℤ) = u % p :=
  Int.toNat_of_nonneg (Int.emod_nonneg u (by omega))

theorem countY_eq_sumN (p a b x : ℕ) : ∀ m,
    TDLean.PureReal.Hasse.countY p a b x m =
      sumN (fun Y => ind (TDLean.PureReal.Hasse.onCurve p a b x Y)) m
  | 0 => rfl
  | m + 1 => by
    change _ + _ = sumN _ m + _
    rw [countY_eq_sumN p a b x m]; rfl

theorem countXY_eq_sumN (p a b : ℕ) : ∀ m,
    TDLean.PureReal.Hasse.countXY p a b m =
      sumN (fun X => TDLean.PureReal.Hasse.countY p a b X p) m
  | 0 => rfl
  | m + 1 => by
    change _ + _ = sumN _ m + _
    rw [countXY_eq_sumN p a b m]

theorem onCurve_eq {p : ℕ} (hp : 0 < p) (X Y : ℕ) :
    TDLean.PureReal.Hasse.onCurve p (shA W p) (shB W p) X Y =
      zmodz p ((Y : ℤ) ^ 2 - fS W X) := by
  apply bool_eq_of_iff
  rw [zmodz_iff]
  have hA := cast_toNat_emod hp (-27 * W.c₄)
  have hB := cast_toNat_emod hp (-54 * W.c₆)
  obtain ⟨kA, hkA⟩ := dvd_sub_emod p (-27 * W.c₄)
  obtain ⟨kB, hkB⟩ := dvd_sub_emod p (-54 * W.c₆)
  -- `onCurve` is equality of residues in `ℕ`
  have e1 : TDLean.PureReal.Hasse.onCurve p (shA W p) (shB W p) X Y = true ↔
      ((Y * Y : ℕ) : ℤ) % p = ((X * X * X + shA W p * X + shB W p : ℕ) : ℤ) % p := by
    unfold TDLean.PureReal.Hasse.onCurve
    rw [← Int.natCast_mod, ← Int.natCast_mod]
    constructor
    · intro h; rw [Nat.eq_of_beq_eq_true h]
    · intro h; rw [Int.ofNat_inj.mp h]; exact Nat.beq_refl _
  rw [e1, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  simp only [Int.natCast_add, Int.natCast_mul]
  rw [show shA W p = ((-27 * W.c₄) % p).toNat from rfl, show shB W p = ((-54 * W.c₆) % p).toNat
    from rfl, hA, hB]
  have e2 : (Y : ℤ) * Y - ((X : ℤ) * X * X + (-27 * W.c₄) % p * X + (-54 * W.c₆) % p) -
      ((Y : ℤ) ^ 2 - fS W X) = p * (kA * X + kB) := by
    simp only [fS]; linear_combination (X : ℤ) * hkA + hkB
  constructor
  · intro h
    have := Int.dvd_sub h ⟨_, e2⟩
    rwa [sub_sub_cancel] at this
  · intro h
    have := Int.dvd_add h ⟨_, e2⟩
    rwa [add_sub_cancel] at this

/-- **The affine count of `W` is PureReal's literal count of the short model.** -/
theorem cntW_eq_affN {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) :
    cntW W p = TDLean.PureReal.Hasse.affN p (shA W p) (shB W p) := by
  have hp0 : 0 < p := by omega
  rw [cntW_eq_sumS W hp h5]
  change _ = TDLean.PureReal.Hasse.countXY p _ _ p
  rw [countXY_eq_sumN]
  refine sumN_congr p (fun X _ => ?_)
  rw [countY_eq_sumN]
  exact sumN_congr p (fun Y _ => by rw [onCurve_eq W hp0])

/-- Good reduction passes to the short model. -/
theorem short_good {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (hgood : ¬ (p : ℤ) ∣ W.Δ) :
    ¬ p ∣ 4 * shA W p * shA W p * shA W p + 27 * shB W p * shB W p := by
  have hp0 : 0 < p := by omega
  rintro ⟨k, hk⟩
  have hA := cast_toNat_emod hp0 (-27 * W.c₄)
  have hB := cast_toNat_emod hp0 (-54 * W.c₆)
  obtain ⟨kA, hkA⟩ := dvd_sub_emod p (-27 * W.c₄)
  obtain ⟨kB, hkB⟩ := dvd_sub_emod p (-54 * W.c₆)
  have hk' := congrArg (fun n : ℕ => (n : ℤ)) hk
  simp only [Int.natCast_add, Int.natCast_mul] at hk'
  rw [show shA W p = ((-27 * W.c₄) % p).toNat from rfl, show shB W p = ((-54 * W.c₆) % p).toNat
    from rfl, hA, hB] at hk'
  apply hgood
  have hd : (p : ℤ) ∣ 2 ^ 8 * 3 ^ 12 * (-W.Δ) := by
    rw [← short_disc]
    set a := -27 * W.c₄
    set b := -54 * W.c₆
    have ea : a % p = a - p * kA := by linear_combination -hkA
    have eb : b % p = b - p * kB := by linear_combination -hkB
    rw [ea, eb] at hk'
    refine ⟨k + (12 * a * a * kA - 12 * a * p * kA * kA + 4 * p * p * kA * kA * kA
      + 54 * b * kB - 27 * p * kB * kB), ?_⟩
    have h4 : ((4 : ℕ) : ℤ) = 4 := rfl
    have h27 : ((27 : ℕ) : ℤ) = 27 := rfl
    rw [h4, h27] at hk'
    linear_combination hk'
  obtain ⟨m, hm⟩ := dvd_cancel_smooth hp h5 8 12 _ hd
  exact ⟨-m, by linear_combination -hm⟩

/-- `dist m n ² ≤ 4p` in `ℕ` is `(n − m)² ≤ 4p` in `ℤ`. -/
theorem dist_sq (m n p : ℕ)
    (h : TDLean.PureReal.Hasse.dist m n * TDLean.PureReal.Hasse.dist m n ≤ 4 * p) :
    ((n : ℤ) - m) ^ 2 ≤ 4 * p := by
  have hd : ((TDLean.PureReal.Hasse.dist m n : ℕ) : ℤ) = (n : ℤ) - m ∨
      ((TDLean.PureReal.Hasse.dist m n : ℕ) : ℤ) = (m : ℤ) - n := by
    unfold TDLean.PureReal.Hasse.dist; omega
  have hc : ((TDLean.PureReal.Hasse.dist m n : ℕ) : ℤ) * (TDLean.PureReal.Hasse.dist m n : ℕ) ≤
      4 * (p : ℤ) := by
    rw [← Int.natCast_mul]; exact (Int.ofNat_le.mpr h : _)
  rcases hd with e | e <;> rw [e] at hc
  · rw [show ((n : ℤ) - m) ^ 2 = ((n : ℤ) - m) * ((n : ℤ) - m) by ring]; exact hc
  · rw [show ((n : ℤ) - m) ^ 2 = ((m : ℤ) - n) * ((m : ℤ) - n) by ring]; exact hc

/-- **Hasse's bound** `a_p² ≤ 4p` at every prime of good reduction, choice-free. -/
theorem hasseZ {p : ℕ} (hp : IsPrime p) (hgood : ¬ (p : ℤ) ∣ W.Δ) : apZ W p ^ 2 ≤ 4 * p := by
  have hb := apZ_bound W hp
  by_cases h5 : 5 ≤ p
  · have hH := TDLean.PureReal.Hasse.hasse p (shA W p) (shB W p) hp (by omega)
      (short_good W hp h5 hgood)
    unfold TDLean.PureReal.Hasse.HasseAt TDLean.PureReal.Hasse.ptN at hH
    rw [TDLean.PureReal.Hasse.dist_succ, ← cntW_eq_affN W hp h5] at hH
    exact dist_sq _ _ _ hH
  · have h2 := hp.1
    have h4 : p ≠ 4 := by
      intro h; subst h
      rcases hp.2 2 ⟨2, rfl⟩ with h | h <;> exact absurd h (by decide)
    generalize apZ W p = a at hb ⊢
    obtain ⟨hl, hr⟩ := hb
    have : p = 2 ∨ p = 3 := by omega
    rcases this with rfl | rfl
    · rcases (by omega : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2) with h | h | h | h | h <;>
        subst h <;> decide
    · rcases (by omega : a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with
        h | h | h | h | h | h | h <;> subst h <;> decide

end Short

/-! ## 6. Prime powers: `a_{pᵏ}² ≤ (k+1)² pᵏ` at good `p`, `≤ p^{2k}` at bad `p` -/

section Powers

variable (W : WeierstrassCurve ℤ)

/-- Good reduction at `p`, as a Boolean: `p ∤ Δ`. -/
def goodZ (p : ℕ) : Bool := !(zmodz p W.Δ)

/-- The coefficients of the local factor `(1 − a_p T + 1_{good} p T²)^{−1}`, choice-free. -/
def apkZ (p : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => apZ W p
  | k + 2 => apZ W p * apkZ p (k + 1) - (if goodZ W p then (p : ℤ) else 0) * apkZ p k

theorem goodZ_iff (p : ℕ) : goodZ W p = true ↔ ¬ (p : ℤ) ∣ W.Δ := by
  unfold goodZ
  cases h : zmodz p W.Δ
  · exact ⟨fun _ hd => absurd ((zmodz_iff p _).mpr hd) (by rw [h]; decide), fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' (by decide), fun hn => absurd ((zmodz_iff p _).mp h) hn⟩

theorem sq_nonneg' (x : ℤ) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    rwa [show -x * -x = x * x by ring] at this

/-- The invariant of the good recursion. -/
theorem apkZ_inv (p : ℕ) (hgood : goodZ W p = true) (k : ℕ) :
    apkZ W p (k + 1) ^ 2 - apZ W p * apkZ W p (k + 1) * apkZ W p k + p * apkZ W p k ^ 2 =
      (p : ℤ) ^ (k + 1) := by
  induction k with
  | zero => change apZ W p ^ 2 - apZ W p * apZ W p * 1 + p * 1 ^ 2 = (p : ℤ) ^ 1; ring
  | succ k ih =>
    have hrec : apkZ W p (k + 2) = apZ W p * apkZ W p (k + 1) - p * apkZ W p k := by
      change apZ W p * apkZ W p (k + 1) - (if goodZ W p then (p : ℤ) else 0) * apkZ W p k = _
      rw [hgood]; rfl
    rw [hrec, pow_succ]; linear_combination (p : ℤ) * ih

/-- **`a_{pᵏ}² ≤ (k+1)² pᵏ`** at a good prime (`|a_{pᵏ}| ≤ (k+1) p^{k/2}`), with no square roots:
`4(k+1)·((k+2)² p^{k+1} − a_{p^{k+1}}²)` is a sum of products of nonnegative terms, by Hasse,
the invariant and induction. -/
theorem apkZ_good_sq {p : ℕ} (hp : IsPrime p) (hgood : ¬ (p : ℤ) ∣ W.Δ) :
    ∀ k : ℕ, apkZ W p k ^ 2 ≤ ((k : ℤ) + 1) ^ 2 * (p : ℤ) ^ k := by
  have hg : goodZ W p = true := (goodZ_iff W p).mpr hgood
  have hH : 0 ≤ 4 * (p : ℤ) - apZ W p ^ 2 := by have := hasseZ W hp hgood; omega
  have hp0 : (0 : ℤ) ≤ p := by omega
  intro k
  induction k with
  | zero => exact Int.le_of_eq (by change (1 : ℤ) ^ 2 = _; push_cast; ring)
  | succ k ih =>
    set a := apZ W p
    set c := apkZ W p k
    set d := apkZ W p (k + 1)
    set P : ℤ := (p : ℤ) ^ k
    set K : ℤ := (k : ℤ) + 1
    have hK : 0 < K := by omega
    have hP : 0 ≤ P := Int.pow_nonneg hp0
    have hinv := apkZ_inv W p hg k
    have hIH : 0 ≤ K ^ 2 * P - c ^ 2 := by
      have : c ^ 2 ≤ K ^ 2 * P := ih
      omega
    have hc2 : 0 ≤ c ^ 2 := by rw [sq]; exact sq_nonneg' c
    have hK1 : 0 ≤ K + 1 := Int.add_nonneg (Int.le_of_lt hK) (by decide)
    have h4p : 0 ≤ 4 * (p : ℤ) := Int.mul_nonneg (by decide) hp0
    -- the certificate
    have T1 : 0 ≤ K * (K + 1) * ((4 * p - a ^ 2) * c ^ 2) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hK) hK1) (Int.mul_nonneg hH hc2)
    have T2 : 0 ≤ (K + 1) * (4 * p * (K ^ 2 * P - c ^ 2) + (4 * p - a ^ 2) * c ^ 2) :=
      Int.mul_nonneg hK1 (Int.add_nonneg (Int.mul_nonneg h4p hIH)
        (Int.mul_nonneg hH hc2))
    have T3 : 0 ≤ (K * (2 * d - a * c) - a * c) * (K * (2 * d - a * c) - a * c) := sq_nonneg' _
    have hsum : 4 * K * ((K + 1) ^ 2 * (p * P) - d ^ 2) =
        K * (K + 1) * ((4 * p - a ^ 2) * c ^ 2) +
        (K + 1) * (4 * p * (K ^ 2 * P - c ^ 2) + (4 * p - a ^ 2) * c ^ 2) +
        (K * (2 * d - a * c) - a * c) * (K * (2 * d - a * c) - a * c) := by
      rw [show (p : ℤ) ^ (k + 1) = p * P by rw [pow_succ]; ring] at hinv
      linear_combination (-4 * K * (K + 1)) * hinv
    have h0 : 4 * K * 0 ≤ 4 * K * ((K + 1) ^ 2 * (p * P) - d ^ 2) := by
      rw [hsum, Int.mul_zero]; exact Int.add_nonneg (Int.add_nonneg T1 T2) T3
    have := Int.le_of_mul_le_mul_left h0 (by omega)
    change d ^ 2 ≤ (((k + 1 : ℕ) : ℤ) + 1) ^ 2 * (p : ℤ) ^ (k + 1)
    rw [show (((k + 1 : ℕ) : ℤ) + 1) = K + 1 by push_cast; ring,
      show (p : ℤ) ^ (k + 1) = p * P by rw [pow_succ]; ring]
    omega

theorem apkZ_bad (p : ℕ) (hbad : (p : ℤ) ∣ W.Δ) : ∀ k, apkZ W p k = apZ W p ^ k
  | 0 => (pow_zero _).symm
  | 1 => (pow_one _).symm
  | k + 2 => by
    have hb : goodZ W p = false := by
      cases h : goodZ W p
      · rfl
      · exact absurd hbad ((goodZ_iff W p).mp h)
    change apZ W p * apkZ W p (k + 1) - (if goodZ W p then (p : ℤ) else 0) * apkZ W p k = _
    rw [hb, apkZ_bad p hbad (k + 1)]
    change apZ W p * apZ W p ^ (k + 1) - 0 * apkZ W p k = _
    ring

/-- **`a_{pᵏ}² ≤ p^{2k}`** at a bad prime, from `|a_p| ≤ p`. -/
theorem apkZ_bad_sq {p : ℕ} (hp : IsPrime p) (hbad : (p : ℤ) ∣ W.Δ) (k : ℕ) :
    apkZ W p k ^ 2 ≤ (p : ℤ) ^ (2 * k) := by
  rw [apkZ_bad W p hbad, show (apZ W p ^ k) ^ 2 = (apZ W p ^ 2) ^ k by ring, pow_mul]
  obtain ⟨hl, hr⟩ := apZ_bound W hp
  have h2 : apZ W p ^ 2 ≤ (p : ℤ) ^ 2 := by
    have := Int.mul_nonneg (show 0 ≤ (p : ℤ) - apZ W p by omega)
      (show 0 ≤ (p : ℤ) + apZ W p by omega)
    rw [sq, sq]
    have e : ((p : ℤ) - apZ W p) * ((p : ℤ) + apZ W p) = p * p - apZ W p * apZ W p := by ring
    omega
  have h0 : 0 ≤ apZ W p ^ 2 := by rw [sq]; exact sq_nonneg' _
  induction k with
  | zero => exact Int.le_of_eq (by rw [pow_zero, pow_zero])
  | succ k ih =>
    rw [pow_succ, pow_succ (_ ^ 2)]
    exact Int.mul_le_mul ih h2 h0 (Int.pow_nonneg (Int.pow_nonneg (by omega)))

end Powers

end TDLean.Millennium.BSD.CF
