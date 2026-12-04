import TDLean.Millennium.BSDGaussLeg

/-!
# Quadratic reciprocity for `CF.leg`, choice-free

For distinct odd primes `p, q` (`IsPrime`, `3 ≤ p, q`), with `CF.leg p u = #{Y < p : Y² ≡ u} − 1`:

* **`qr`**: `leg p q · leg q p = (−1)^{((p−1)/2)((q−1)/2)}`;
* `qr_one_mod4`: `leg p q = leg q p` when `p ≡ 1 (mod 4)`;
* **`leg_sum_two_sq`**: for a prime `p ≡ 1 (mod 4)` with `p = a₀² + b₀²` and `a₀` odd,
  `leg p a₀ = 1` (`a₀ : ℤ` of either sign). This is the `(a₀/p) = 1` of `docs/c5_scoping.md`
  §1.3; it is proved prime factor by prime factor of `|a₀|` (strong induction, factors from
  `Factor.EuclidLoop.lf`), using `qr_one_mod4` and `ℓ ∣ a₀ ⇒ p ≡ b₀² (mod ℓ)`, so no Jacobi
  symbol is needed. `(2a₀/p) = 1` for `p ≡ 1 (mod 8)` is `leg_two_a0` in `QRChoiceFreeC5.lean`.

The proof is the classical one (Gauss's lemma, Eisenstein's lemma, lattice-point count), written
over `ℕ`/`ℤ` with explicit recursive sums (`CF.sumN`, `CF.sumZ`) and products (`prodQ`):

* `gm p a i = fold((i+1)a mod p) − 1`, the folded residue of `(i+1)a` (`fold r = r` or `p − r`,
  whichever is `≤ (p−1)/2`), is a bijection of `[0, (p−1)/2)`; its inverse is `gm p b` with
  `ab ≡ 1` (`gm_inv`), so `prodQ_perm` / `CF.sumZ_perm` apply without any pigeonhole argument;
* Gauss (`leg_gauss`): `leg p a = (−1)^μ`, `μ = #{i : (i+1)a mod p > (p−1)/2}`, from Euler's
  criterion `CF.euler_leg`;
* Eisenstein (`leg_eis`): for odd `a`, `leg p a = (−1)^{Σ_{i<(p−1)/2} ⌊(i+1)a/p⌋}`;
* the count (`count_recip`): `Σ⌊(i+1)q/p⌋ + Σ⌊(j+1)p/q⌋ = ((p−1)/2)((q−1)/2)`, by writing each
  floor as a row count (`row_count`) and swapping the double sum (`CF.sumN_swap`).

**Where the old proof leaked `Classical.choice`** (bisected with `#print axioms` along
`ZmodPStar → ZmodOrder → LegendreSymbol → GaussLemma → EisensteinLemma → ReciprocityCount →
QuadraticReciprocity`). The first leaking lemmas are at the bottom of the chain:
`ZmodPStar.cancel_mod` (cancellation through the field `ZMod p`: `ZMod.natCast_eq_natCast_iff'`,
`mul_left_cancel₀`), hence `units_perm`, `fermat`, `ZmodOrder.pw_cancel`,
`LegendreSymbol.euler_pm1`/`legendre_euler`, `GaussLemma.fres_inj`/`legendre_gauss`, and
independently `ReciprocityCount.count_row` (on mathlib `Nat.Prime`; not bisected further;
`count_transpose` itself is clean). Since Euler's criterion and Gauss's lemma both sit on the
`ZMod` layer, this file re-proves the whole chain on `CF.leg` (whose Euler criterion
`CF.euler_leg` is already choice-free) instead of patching the old files.
-/

namespace TDLean.Millennium.BSD.QRCF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF

/-! ## 1. Finite integer products -/

/-- `∏_{i < m} g i`. -/
def prodQ (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | m + 1 => prodQ g m * g m

theorem prodQ_congr {g h : ℕ → ℤ} : ∀ m, (∀ y, y < m → g y = h y) → prodQ g m = prodQ h m
  | 0, _ => rfl
  | m + 1, H => by
    change prodQ g m * g m = prodQ h m * h m
    rw [prodQ_congr m (fun y hy => H y (by omega)), H m (by omega)]

theorem prodQ_mul (g h : ℕ → ℤ) : ∀ m, prodQ (fun y => g y * h y) m = prodQ g m * prodQ h m
  | 0 => rfl
  | m + 1 => by
    change prodQ (fun y => g y * h y) m * (g m * h m) = prodQ g m * g m * (prodQ h m * h m)
    rw [prodQ_mul g h m]; ring

theorem prodQ_one : ∀ m, prodQ (fun _ => 1) m = 1
  | 0 => rfl
  | m + 1 => by change prodQ (fun _ => 1) m * 1 = 1; rw [prodQ_one m]; rfl

theorem prodQ_const (c : ℤ) : ∀ m, prodQ (fun _ => c) m = c ^ m
  | 0 => (Int.pow_zero c).symm
  | m + 1 => by change prodQ (fun _ => c) m * c = c ^ (m + 1); rw [prodQ_const c m, Int.pow_succ]

theorem prodQ_swap (F : ℕ → ℕ → ℤ) (n : ℕ) : ∀ m,
    prodQ (fun y => prodQ (fun z => F y z) n) m = prodQ (fun z => prodQ (fun y => F y z) m) n
  | 0 => (prodQ_one n).symm
  | m + 1 => by
    change prodQ (fun y => prodQ (fun z => F y z) n) m * prodQ (fun z => F m z) n =
      prodQ (fun z => prodQ (fun y => F y z) m * F m z) n
    rw [prodQ_swap F n m, prodQ_mul]

theorem prodQ_single (g : ℕ → ℤ) (t : ℕ) : ∀ m, t < m →
    prodQ (fun y => if y = t then g y else 1) m = g t
  | 0, ht => absurd ht (Nat.not_lt_zero _)
  | m + 1, ht => by
    change prodQ (fun y => if y = t then g y else 1) m * (if m = t then g m else 1) = g t
    by_cases e : m = t
    · subst e
      rw [if_pos rfl, prodQ_congr m (h := fun _ => 1) (fun y hy => if_neg (by omega)), prodQ_one,
        Int.one_mul]
    · rw [if_neg e, Int.mul_one]
      exact prodQ_single g t m (by omega)

/-- **A product is invariant under a bijection of `[0, n)`** (given with its inverse). -/
theorem prodQ_perm (n : ℕ) (g : ℕ → ℤ) (τ σ : ℕ → ℕ) (hτ : ∀ y, y < n → τ y < n)
    (hσ : ∀ z, z < n → σ z < n) (key : ∀ y z, y < n → z < n → (τ y = z ↔ y = σ z)) :
    prodQ (fun y => g (τ y)) n = prodQ g n := by
  calc prodQ (fun y => g (τ y)) n
      = prodQ (fun y => prodQ (fun z => if z = τ y then g z else 1) n) n :=
        prodQ_congr n fun y hy => (prodQ_single g (τ y) n (hτ y hy)).symm
    _ = prodQ (fun z => prodQ (fun y => if z = τ y then g z else 1) n) n := prodQ_swap _ n n
    _ = prodQ g n := by
        refine prodQ_congr n fun z hz => ?_
        rw [prodQ_congr n (h := fun y => if y = σ z then (fun _ => g z) y else 1) fun y hy => ?_]
        · exact prodQ_single (fun _ => g z) (σ z) n (hσ z hz)
        · change (if z = τ y then g z else 1) = (if y = σ z then g z else 1)
          by_cases h : y = σ z
          · rw [if_pos h, if_pos ((key y z hy hz).mpr h).symm]
          · rw [if_neg h, if_neg (fun h' => h ((key y z hy hz).mp h'.symm))]

theorem prodQ_mod (p : ℕ) (g h : ℕ → ℤ) : ∀ m, (∀ y, y < m → (p : ℤ) ∣ g y - h y) →
    (p : ℤ) ∣ prodQ g m - prodQ h m
  | 0, _ => ⟨0, by change (1 : ℤ) - 1 = _; rw [Int.mul_zero]; rfl⟩
  | m + 1, H => by
    obtain ⟨c, hc⟩ := prodQ_mod p g h m (fun y hy => H y (by omega))
    obtain ⟨d, hd⟩ := H m (by omega)
    refine ⟨c * g m + prodQ h m * d, ?_⟩
    change prodQ g m * g m - prodQ h m * h m = _
    linear_combination g m * hc + prodQ h m * hd

theorem prodQ_not_dvd {p : ℕ} (hp : IsPrime p) (g : ℕ → ℤ) :
    ∀ m, (∀ i, i < m → ¬ (p : ℤ) ∣ g i) → ¬ (p : ℤ) ∣ prodQ g m
  | 0, _ => fun h => by
    have := hp.1
    exact not_dvd_of_lt (p := p) (x := 1) (by decide) (by omega) h
  | m + 1, H => fun h => by
    rcases zdvd_mul hp _ _ h with h' | h'
    · exact prodQ_not_dvd hp g m (fun i hi => H i (by omega)) h'
    · exact H m (by omega) h'

/-- The sign `cond b (−1) 1`. -/
def sg (b : Bool) : ℤ := cond b (-1) 1

theorem prodQ_sg (P : ℕ → Bool) : ∀ m,
    prodQ (fun y => sg (P y)) m = (-1) ^ sumN (fun y => ind (P y)) m
  | 0 => rfl
  | m + 1 => by
    change prodQ (fun y => sg (P y)) m * sg (P m) = (-1) ^ (sumN (fun y => ind (P y)) m + ind (P m))
    rw [prodQ_sg P m]
    cases P m
    · change _ * 1 = (-1) ^ (_ + 0); rw [Int.mul_one, Nat.add_zero]
    · change _ * (-1) = (-1) ^ (_ + 1); rw [Int.pow_succ]

theorem sg_cases (b : Bool) : sg b = 1 ∨ sg b = -1 := by
  cases b
  · left; rfl
  · right; rfl

theorem neg_one_pow_cases (m : ℕ) : (-1 : ℤ) ^ m = 1 ∨ (-1 : ℤ) ^ m = -1 := by
  induction m with
  | zero => left; rfl
  | succ m ih =>
    rw [Int.pow_succ]
    rcases ih with h | h <;> rw [h]
    · right; rfl
    · left; rfl

theorem neg_one_pow_par {m n : ℕ} (h : m % 2 = n % 2) : (-1 : ℤ) ^ m = (-1 : ℤ) ^ n := by
  rw [← Nat.div_add_mod m 2, ← Nat.div_add_mod n 2, Int.pow_add, Int.pow_add, Int.pow_mul,
    Int.pow_mul, show ((-1 : ℤ)) ^ 2 = 1 by decide, Int.one_pow, Int.one_pow, h]

/-! ## 2. Folded residues -/

/-- `fold r = r` if `r ≤ (p−1)/2`, else `p − r`. -/
def fold (p r : ℕ) : ℕ := if r ≤ (p - 1) / 2 then r else p - r

/-- Is the residue of `(i+1)a` in the upper half? -/
def hiB (p a i : ℕ) : Bool := decide ((p - 1) / 2 < (i + 1) * a % p)

/-- The folded residue of `(i+1)a`, shifted to `[0, (p−1)/2)`. -/
def gm (p a i : ℕ) : ℕ := fold p ((i + 1) * a % p) - 1

theorem nat_dvd_int {p n : ℕ} (h : p ∣ n) : (p : ℤ) ∣ (n : ℤ) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨(c : ℤ), by rw [hc]; push_cast; rfl⟩

theorem res_pos {p a i : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (ha : ¬ (p : ℤ) ∣ (a : ℤ))
    (hi : i < (p - 1) / 2) : 0 < (i + 1) * a % p := by
  rcases Nat.eq_zero_or_pos ((i + 1) * a % p) with h | h
  · exfalso
    have hd := nat_dvd_int (Nat.dvd_of_mod_eq_zero h)
    rw [Nat.cast_mul] at hd
    rcases zdvd_mul hp _ _ hd with h' | h'
    · exact not_dvd_of_lt (p := p) (x := i + 1) (by omega) (by omega) h'
    · exact ha h'
  · exact h

theorem fold_spec {p r : ℕ} (hodd : p % 2 = 1) (h0 : 0 < r) (hr : r < p) :
    1 ≤ fold p r ∧ fold p r ≤ (p - 1) / 2 ∧
      (p : ℤ) ∣ (r : ℤ) - sg (decide ((p - 1) / 2 < r)) * (fold p r : ℤ) := by
  unfold fold
  by_cases hc : r ≤ (p - 1) / 2
  · rw [if_pos hc, decide_eq_false (by omega)]
    refine ⟨h0, hc, ⟨0, ?_⟩⟩
    change (r : ℤ) - 1 * r = _; rw [Int.one_mul, Int.sub_self, Int.mul_zero]
  · rw [if_neg hc, decide_eq_true (by omega)]
    refine ⟨by omega, by omega, ⟨1, ?_⟩⟩
    change (r : ℤ) - (-1) * ((p - r : ℕ) : ℤ) = _
    rw [Nat.cast_sub (by omega)]; ring

/-- Two elements of `[1, (p−1)/2]` congruent up to sign are equal. -/
theorem pm_unique {p x y : ℕ} (hodd : p % 2 = 1) (hx1 : 1 ≤ x) (hx : x ≤ (p - 1) / 2)
    (hy1 : 1 ≤ y) (hy : y ≤ (p - 1) / 2) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h : (p : ℤ) ∣ (x : ℤ) - s * y) : x = y := by
  rcases hs with e | e <;> rw [e] at h
  · rw [Int.one_mul] at h; exact eq_of_dvd_lt (by omega) (by omega) h
  · exfalso
    apply not_dvd_of_lt (p := p) (x := x + y) (by omega) (by omega)
    push_cast; rw [show (x : ℤ) + y = x - (-1) * y by ring]; exact h

theorem gm_lt {p a i : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (ha : ¬ (p : ℤ) ∣ (a : ℤ))
    (hi : i < (p - 1) / 2) : gm p a i < (p - 1) / 2 := by
  have hodd := prime_odd hp h3
  have h0 := res_pos hp h3 ha hi
  have hr : (i + 1) * a % p < p := Nat.mod_lt _ (by omega)
  obtain ⟨f1, f2, _⟩ := fold_spec hodd h0 hr
  unfold gm; omega

/-- `(i+1)a ≡ ±(gm i + 1)`. -/
theorem gm_cong {p a i : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (ha : ¬ (p : ℤ) ∣ (a : ℤ))
    (hi : i < (p - 1) / 2) :
    (p : ℤ) ∣ ((i : ℤ) + 1) * a - sg (hiB p a i) * ((gm p a i : ℤ) + 1) := by
  have hodd := prime_odd hp h3
  have h0 := res_pos hp h3 ha hi
  have hr : (i + 1) * a % p < p := Nat.mod_lt _ (by omega)
  obtain ⟨f1, _, ⟨c, hc⟩⟩ := fold_spec hodd h0 hr
  have e1 : ((gm p a i : ℕ) : ℤ) + 1 = (fold p ((i + 1) * a % p) : ℤ) := by
    unfold gm; omega
  have e2 := Nat.div_add_mod ((i + 1) * a) p
  have e3 : ((i : ℤ) + 1) * a = p * (((i + 1) * a / p : ℕ) : ℤ) + (((i + 1) * a % p : ℕ) : ℤ) := by
    have := congrArg (Nat.cast : ℕ → ℤ) e2
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at this
    exact this.symm
  rw [e1, e3]
  exact ⟨((i + 1) * a / p : ℕ) + c, by unfold hiB; linear_combination hc⟩

theorem not_dvd_inv {p a b : ℕ} (h3 : 3 ≤ p) (hab : (p : ℤ) ∣ (a : ℤ) * b - 1) :
    ¬ (p : ℤ) ∣ (b : ℤ) := by
  intro ⟨c, hc⟩
  obtain ⟨d, hd⟩ := hab
  exact not_dvd_small (p := p) (n := 1) h3 (by decide) (by decide)
    ⟨a * c - d, by rw [hc] at hd; linear_combination -hd⟩

/-- **`gm p b` inverts `gm p a`** when `ab ≡ 1 (mod p)`. -/
theorem gm_inv {p a b i : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (ha : ¬ (p : ℤ) ∣ (a : ℤ))
    (hab : (p : ℤ) ∣ (a : ℤ) * b - 1) (hi : i < (p - 1) / 2) : gm p b (gm p a i) = i := by
  have hodd := prime_odd hp h3
  have hb := not_dvd_inv h3 hab
  have hy := gm_lt hp h3 ha hi
  have hz := gm_lt hp h3 hb hy
  obtain ⟨c1, h1⟩ := gm_cong hp h3 ha hi
  obtain ⟨c2, h2⟩ := gm_cong hp h3 hb hy
  obtain ⟨c3, h3'⟩ := hab
  have hs : sg (hiB p a i) * sg (hiB p b (gm p a i)) = 1 ∨
      sg (hiB p a i) * sg (hiB p b (gm p a i)) = -1 := by
    rcases sg_cases (hiB p a i) with e | e <;> rcases sg_cases (hiB p b (gm p a i)) with f | f <;>
      rw [e, f]
    · left; rfl
    · right; rfl
    · right; rfl
    · left; rfl
  have := pm_unique (p := p) (x := i + 1) (y := gm p b (gm p a i) + 1) hodd (by omega) (by omega)
    (by omega) (by omega) hs
    ⟨-((i : ℤ) + 1) * c3 + b * c1 + sg (hiB p a i) * c2, by
      push_cast; linear_combination -((i : ℤ) + 1) * h3' + (b : ℤ) * h1 + sg (hiB p a i) * h2⟩
  omega

/-- The inverse of `a` mod `p` used to invert `gm p a`. -/
theorem gm_perm {p a : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (ha : ¬ (p : ℤ) ∣ (a : ℤ)) :
    ∃ σ : ℕ → ℕ, (∀ z, z < (p - 1) / 2 → σ z < (p - 1) / 2) ∧
      ∀ y z, y < (p - 1) / 2 → z < (p - 1) / 2 → (gm p a y = z ↔ y = σ z) := by
  have hab := invp_mul hp a ha
  have hba : (p : ℤ) ∣ (invp p a : ℤ) * a - 1 := by
    obtain ⟨c, hc⟩ := hab; exact ⟨c, by rw [← hc]; ring⟩
  have hb := not_dvd_inv h3 hab
  refine ⟨gm p (invp p a), fun z hz => gm_lt hp h3 hb hz, fun y z hy hz => ?_⟩
  constructor
  · intro h; rw [← h, gm_inv hp h3 ha hab hy]
  · intro h; rw [h, gm_inv hp h3 hb hba hz]

/-! ## 3. Gauss's lemma -/

/-- `μ = #{i < (p−1)/2 : (i+1)a mod p > (p−1)/2}`. -/
def muG (p a : ℕ) : ℕ := sumN (fun i => ind (hiB p a i)) ((p - 1) / 2)

/-- `((p−1)/2)!`. -/
def facH (p : ℕ) : ℤ := prodQ (fun i => (i : ℤ) + 1) ((p - 1) / 2)

theorem facH_not_dvd {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) : ¬ (p : ℤ) ∣ facH p :=
  prodQ_not_dvd hp _ _ fun i hi h =>
    not_dvd_of_lt (p := p) (x := i + 1) (by omega) (by omega) (by push_cast; exact h)

theorem gauss_cong {p a : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (ha : ¬ (p : ℤ) ∣ (a : ℤ)) :
    (p : ℤ) ∣ (a : ℤ) ^ ((p - 1) / 2) * facH p - (-1) ^ muG p a * facH p := by
  obtain ⟨σ, hσ, key⟩ := gm_perm hp h3 ha
  have hP := prodQ_perm ((p - 1) / 2) (fun i => (i : ℤ) + 1) (gm p a) σ
    (fun y hy => gm_lt hp h3 ha hy) hσ key
  have e1 : (a : ℤ) ^ ((p - 1) / 2) * facH p
      = prodQ (fun i => ((i : ℤ) + 1) * a) ((p - 1) / 2) := by
    unfold facH
    rw [prodQ_mul, prodQ_const, Int.mul_comm]
  have e2 : (-1) ^ muG p a * facH p
      = prodQ (fun i => sg (hiB p a i) * ((gm p a i : ℤ) + 1)) ((p - 1) / 2) := by
    unfold facH muG
    rw [prodQ_mul, prodQ_sg, ← hP]
  rw [e1, e2]
  exact prodQ_mod p _ _ _ fun i hi => gm_cong hp h3 ha hi

/-- **Gauss's lemma**: `leg p a = (−1)^μ`. -/
theorem leg_gauss {p a : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (ha : ¬ (p : ℤ) ∣ (a : ℤ)) :
    leg p (a : ℤ) = (-1) ^ muG p a := by
  obtain ⟨c, hc⟩ := gauss_cong hp h3 ha
  obtain ⟨d, hd⟩ := euler_leg hp h3 (a : ℤ)
  have hd' : (p : ℤ) ∣ (leg p (a : ℤ) - (-1) ^ muG p a) * facH p :=
    ⟨c - d * facH p, by linear_combination hc - facH p * hd⟩
  rcases zdvd_mul hp _ _ hd' with h | h
  · have hl := leg_le hp h3 (a : ℤ)
    have hm := neg_one_pow_cases (muG p a)
    have := small_zero h3 (d := leg p (a : ℤ) - (-1) ^ muG p a)
      (by rcases hm with e | e <;> rw [e] <;> omega)
      (by rcases hm with e | e <;> rw [e] <;> omega) h
    omega
  · exact absurd h (facH_not_dvd hp h3)

/-! ## 4. Eisenstein's lemma -/

/-- `T(a, p) = Σ_{i < (p−1)/2} ⌊(i+1)a/p⌋`. -/
def tsum (a p : ℕ) : ℕ := sumN (fun i => (i + 1) * a / p) ((p - 1) / 2)

/-- Pointwise: `(i+1)a = p⌊(i+1)a/p⌋ + f + e(p − 2f)`, `f = gm i + 1`, `e = [upper half]`. -/
theorem eis_point {p a i : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (ha : ¬ (p : ℤ) ∣ (a : ℤ))
    (hi : i < (p - 1) / 2) :
    ((i : ℤ) + 1) * a = p * (((i + 1) * a / p : ℕ) : ℤ) + ((gm p a i : ℤ) + 1)
      + (p : ℤ) * ((ind (hiB p a i) : ℕ) : ℤ)
      - 2 * (((ind (hiB p a i) : ℕ) : ℤ) * ((gm p a i : ℤ) + 1)) := by
  have hodd := prime_odd hp h3
  have h0 := res_pos hp h3 ha hi
  have hr : (i + 1) * a % p < p := Nat.mod_lt _ (by omega)
  have e1 : ((gm p a i : ℕ) : ℤ) + 1 = (fold p ((i + 1) * a % p) : ℤ) := by
    obtain ⟨f1, _, _⟩ := fold_spec hodd h0 hr
    unfold gm; omega
  have e2 := Nat.div_add_mod ((i + 1) * a) p
  have e3 : ((i : ℤ) + 1) * a = p * (((i + 1) * a / p : ℕ) : ℤ) + (((i + 1) * a % p : ℕ) : ℤ) := by
    have := congrArg (Nat.cast : ℕ → ℤ) e2
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at this
    exact this.symm
  rw [e1, e3]
  unfold hiB fold
  generalize (i + 1) * a % p = r at *
  generalize (i + 1) * a / p = t
  by_cases hc : r ≤ (p - 1) / 2
  · rw [if_pos hc, decide_eq_false (by omega)]
    change _ = _ + _ + (p : ℤ) * 0 - 2 * (0 * _); ring
  · rw [if_neg hc, decide_eq_true (by omega)]
    change _ = _ + _ + (p : ℤ) * 1 - 2 * (1 * _)
    rw [Nat.cast_sub (by omega)]; ring

/-- **Eisenstein's lemma** (parity form): `μ ≡ T(a, p) (mod 2)` for odd `a`. -/
theorem mu_tsum_par {p a : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (ha : ¬ (p : ℤ) ∣ (a : ℤ))
    (haodd : a % 2 = 1) : muG p a % 2 = tsum a p % 2 := by
  have hodd := prime_odd hp h3
  obtain ⟨σ, hσ, key⟩ := gm_perm hp h3 ha
  set H := (p - 1) / 2 with hH
  have hS := sumZ_perm H (fun i => (i : ℤ) + 1) (gm p a) σ (fun y hy => gm_lt hp h3 ha hy) hσ key
  have hsum := sumZ_congr (g := fun i => ((i : ℤ) + 1) * a) (h := fun i =>
      p * (((i + 1) * a / p : ℕ) : ℤ) + ((gm p a i : ℤ) + 1)
      + (p : ℤ) * ((ind (hiB p a i) : ℕ) : ℤ)
      - 2 * (((ind (hiB p a i) : ℕ) : ℤ) * ((gm p a i : ℤ) + 1)))
    H fun i hi => eis_point hp h3 ha hi
  rw [sumZ_sub, sumZ_add, sumZ_add, sumZ_mul_left, sumZ_mul_left, sumZ_mul_left,
    sumZ_mul_right, sumZ_cast (fun i => (i + 1) * a / p),
    sumZ_cast (fun i => ind (hiB p a i))] at hsum
  change sumZ (fun i => (i : ℤ) + 1) H * a = p * (tsum a p : ℤ)
    + sumZ (fun i => (gm p a i : ℤ) + 1) H + p * (muG p a : ℤ) - 2 * _ at hsum
  rw [hS] at hsum
  generalize sumZ (fun i => (i : ℤ) + 1) H = S at hsum
  generalize sumZ (fun y => ((ind (hiB p a y) : ℕ) : ℤ) * ((gm p a y : ℤ) + 1)) H = X at hsum
  generalize hT : (tsum a p : ℤ) = T at hsum
  generalize hM : (muG p a : ℤ) = M at hsum
  obtain ⟨α, hα⟩ : ∃ α : ℕ, a = 2 * α + 1 := ⟨a / 2, by omega⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, p = 2 * β + 1 := ⟨p / 2, by omega⟩
  have key2 : T + M = 2 * (α * S + X - β * (T + M)) := by
    rw [hα, hβ] at hsum; push_cast at hsum; linear_combination -hsum
  omega

/-- **Eisenstein's lemma**: `leg p a = (−1)^{T(a, p)}` for odd `a` prime to `p`. -/
theorem leg_eis {p a : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (ha : ¬ (p : ℤ) ∣ (a : ℤ))
    (haodd : a % 2 = 1) : leg p (a : ℤ) = (-1) ^ tsum a p := by
  rw [leg_gauss hp h3 ha]
  exact neg_one_pow_par (mu_tsum_par hp h3 ha haodd)

/-! ## 5. The lattice-point count -/

theorem ind_dec_true {P : Prop} [Decidable P] (h : P) : ind (decide P) = 1 := by
  rw [decide_eq_true h]; rfl

theorem ind_dec_false {P : Prop} [Decidable P] (h : ¬ P) : ind (decide P) = 0 := by
  rw [decide_eq_false h]; rfl

theorem sumN_lt_min (c : ℕ) : ∀ N, sumN (fun j => ind (decide (j < c))) N = min c N
  | 0 => by change 0 = min c 0; omega
  | N + 1 => by
    change sumN (fun j => ind (decide (j < c))) N + ind (decide (N < c)) = min c (N + 1)
    rw [sumN_lt_min c N]
    by_cases h : N < c
    · rw [ind_dec_true h]; omega
    · rw [ind_dec_false h]; omega

theorem sumN_one : ∀ m, sumN (fun _ => 1) m = m
  | 0 => rfl
  | m + 1 => by change sumN (fun _ => 1) m + 1 = m + 1; rw [sumN_one m]

theorem prime_not_dvd {p q : ℕ} (hq : IsPrime q) (h3 : 3 ≤ p) (hpq : p ≠ q) :
    ¬ (p : ℤ) ∣ (q : ℤ) := by
  intro h
  rcases hq.2 p (Int.ofNat_dvd.mp h) with e | e <;> omega

/-- `(j+1)p < X ↔ j < ⌊X/p⌋` for `p ∤ X`. -/
theorem floor_iff {p X : ℕ} (j : ℕ) (hp0 : 0 < p) (hX : X % p ≠ 0) :
    (j + 1) * p < X ↔ j < X / p := by
  have hne : (j + 1) * p ≠ X := fun e => hX (by rw [← e, Nat.mul_mod_left])
  constructor
  · intro h; exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hp0).mpr (Nat.le_of_lt h))
  · intro h; exact Nat.lt_of_le_of_ne ((Nat.le_div_iff_mul_le hp0).mp (Nat.succ_le_of_lt h)) hne

/-- The floor as a row count: `#{j < (q−1)/2 : (j+1)p < (i+1)q} = ⌊(i+1)q/p⌋`. -/
theorem row_count {p q i : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hpq : p ≠ q) (hi : i < (p - 1) / 2) :
    sumN (fun j => ind (decide ((j + 1) * p < (i + 1) * q))) ((q - 1) / 2) = (i + 1) * q / p := by
  have hpo := prime_odd hp hp3
  have hqo := prime_odd hq hq3
  have hp0 : 0 < p := by omega
  have hr := res_pos hp hp3 (prime_not_dvd hq hp3 hpq) hi
  -- the bound `⌊(i+1)q/p⌋ ≤ (q−1)/2`
  have hb : (i + 1) * q / p ≤ (q - 1) / 2 := by
    have hlt : (i + 1) * q < (q - 1) / 2 * p + p := by
      obtain ⟨hp', hph⟩ : ∃ h, p = 2 * h + 1 := ⟨p / 2, by omega⟩
      obtain ⟨hq', hqh⟩ : ∃ h, q = 2 * h + 1 := ⟨q / 2, by omega⟩
      have e1 : (q - 1) / 2 = hq' := by omega
      have e2 : (p - 1) / 2 = hp' := by omega
      rw [e2] at hi
      have m1 : (i + 1) * q ≤ hp' * q := Nat.mul_le_mul_right q (by omega)
      have m2 : hp' * q = 2 * (hp' * hq') + hp' := by rw [hqh]; ring
      have m3 : (q - 1) / 2 * p + p = 2 * (hp' * hq') + 2 * hp' + hq' + 1 := by
        rw [e1, hph]; ring
      rw [m3]; rw [m2] at m1
      generalize hp' * hq' = M at *
      omega
    have e : ((q - 1) / 2 + 1) * p = (q - 1) / 2 * p + p := by ring
    have := (Nat.div_lt_iff_lt_mul hp0).mpr (show (i + 1) * q < ((q - 1) / 2 + 1) * p by
      rw [e]; exact hlt)
    omega
  rw [sumN_congr (h := fun j => ind (decide (j < (i + 1) * q / p))) _ fun j _ => ?_]
  · rw [sumN_lt_min]; omega
  · have hiff := floor_iff j hp0 (Nat.ne_of_gt hr)
    beta_reduce
    by_cases h : (j + 1) * p < (i + 1) * q
    · rw [ind_dec_true h, ind_dec_true (hiff.mp h)]
    · rw [ind_dec_false h, ind_dec_false (fun h' => h (hiff.mpr h'))]

/-- **The lattice-point count**: `T(q, p) + T(p, q) = ((p−1)/2)((q−1)/2)`. -/
theorem count_recip {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hpq : p ≠ q) : tsum q p + tsum p q = (p - 1) / 2 * ((q - 1) / 2) := by
  unfold tsum
  rw [sumN_congr (h := fun i => sumN (fun j => ind (decide ((j + 1) * p < (i + 1) * q)))
      ((q - 1) / 2)) _ fun i hi => (row_count hp hq hp3 hq3 hpq hi).symm,
    sumN_congr (g := fun j => (j + 1) * p / q)
      (h := fun j => sumN (fun i => ind (decide ((i + 1) * q < (j + 1) * p))) ((p - 1) / 2)) _
      fun j hj => (row_count hq hp hq3 hp3 (Ne.symm hpq) hj).symm,
    sumN_swap (fun j i => ind (decide ((i + 1) * q < (j + 1) * p))), ← sumN_add]
  rw [sumN_congr (h := fun _ => (q - 1) / 2) _ fun i hi => ?_]
  · induction (p - 1) / 2 with
    | zero => change 0 = 0 * _; omega
    | succ m ih => change _ + _ = (m + 1) * _; rw [ih, Nat.add_mul, Nat.one_mul]
  · beta_reduce
    rw [← sumN_add]
    refine (sumN_congr (h := fun _ => 1) _ fun j hj => ?_).trans (sumN_one _)
    beta_reduce
    have hne : (j + 1) * p ≠ (i + 1) * q := by
      intro e
      have hr := res_pos hp hp3 (prime_not_dvd hq hp3 hpq) hi
      have : (i + 1) * q % p = 0 := by rw [← e, Nat.mul_mod_left]
      omega
    by_cases h : (j + 1) * p < (i + 1) * q
    · rw [ind_dec_true h, ind_dec_false (by omega)]
    · rw [ind_dec_false h, ind_dec_true (by omega)]

/-! ## 6. Quadratic reciprocity -/

/-- **Quadratic reciprocity** for distinct odd primes `p, q`:
`leg p q · leg q p = (−1)^{((p−1)/2)((q−1)/2)}`. -/
theorem qr {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hpq : p ≠ q) :
    leg p (q : ℤ) * leg q (p : ℤ) = (-1) ^ ((p - 1) / 2 * ((q - 1) / 2)) := by
  rw [leg_eis hp hp3 (prime_not_dvd hq hp3 hpq) (prime_odd hq hq3),
    leg_eis hq hq3 (prime_not_dvd hp hq3 (Ne.symm hpq)) (prime_odd hp hp3), ← Int.pow_add,
    count_recip hp hq hp3 hq3 hpq]

/-- For `p ≡ 1 (mod 4)`: `leg p q = leg q p`. -/
theorem qr_one_mod4 {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (h1 : p % 4 = 1) (hq3 : 3 ≤ q)
    (hpq : p ≠ q) : leg p (q : ℤ) = leg q (p : ℤ) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have h := qr hp hq hp3 hq3 hpq
  rw [show (p - 1) / 2 * ((q - 1) / 2) = 2 * ((p - 1) / 4 * ((q - 1) / 2)) by
      rw [show (p - 1) / 2 = 2 * ((p - 1) / 4) by omega]; ring,
    Int.pow_mul, show ((-1 : ℤ)) ^ 2 = 1 by decide, Int.one_pow] at h
  have hl := leg_le hp hp3 (q : ℤ)
  rcases leg_unit hp hp3 (q : ℤ) (prime_not_dvd hq hp3 hpq) with e | e <;> rw [e] at h ⊢ <;> omega

/-! ## 7. `(a₀/p) = 1` for `p = a₀² + b₀²`, `a₀` odd -/

section TwoSq

variable {p : ℕ} {a₀ b₀ : ℤ}

/-- `p ∤ a₀` when `a₀ ≠ 0` and `a₀² ≤ p`, `p ≥ 2`. -/
theorem not_dvd_a0 (h2 : 2 ≤ p) (ha0 : a₀ ≠ 0) (hle : a₀ ^ 2 ≤ p) : ¬ (p : ℤ) ∣ a₀ := by
  intro ⟨c, hc⟩
  have hc0 : c ≠ 0 := by intro e; rw [e, Int.mul_zero] at hc; exact ha0 hc
  have hc2 : 1 ≤ c * c := by
    rcases Int.lt_or_lt_of_ne hc0 with h | h
    · have := Int.mul_le_mul_of_nonpos_left (show c ≤ 0 by omega) (show c ≤ -1 by omega)
      omega
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (show 0 ≤ c by omega)
      omega
  have e : a₀ ^ 2 = (p : ℤ) * p * (c * c) := by rw [hc]; ring
  have hp0 : (0 : ℤ) ≤ (p : ℤ) * p := Int.mul_nonneg (by omega) (by omega)
  have h1 := Int.mul_le_mul_of_nonneg_left hc2 hp0
  have h2' : (p : ℤ) * 2 ≤ (p : ℤ) * p := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

/-- Core induction: every odd `m ∣ a₀` has `leg p m = 1`. -/
theorem leg_odd_dvd (hp : IsPrime p) (h1 : p % 4 = 1) (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2)
    (hpa : ¬ (p : ℤ) ∣ a₀) :
    ∀ m : ℕ, m % 2 = 1 → (m : ℤ) ∣ a₀ → leg p (m : ℤ) = 1 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hmo hma
    by_cases hm1 : m = 1
    · subst hm1; exact leg_one hp hp3
    have hm2 : 2 ≤ m := by omega
    have hl := TDLean.Factor.EuclidLoop.lf_spec hm2
    have hlp := TDLean.Factor.EuclidLoop.lf_prime hm2
    generalize TDLean.Factor.EuclidLoop.lf m = l at hl hlp
    obtain ⟨hl2, ⟨m', hm'⟩, _⟩ := hl
    have hm'0 : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with e | e
      · rw [e, Nat.mul_zero] at hm'; omega
      · exact e
    have hlo : l % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one l with e | e
      · exfalso
        have := Nat.mul_mod l m' 2
        rw [← hm', e, Nat.zero_mul, Nat.zero_mod] at this
        omega
      · exact e
    have hm'o : m' % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one m' with e | e
      · exfalso
        have := Nat.mul_mod l m' 2
        rw [← hm', e, Nat.mul_zero, Nat.zero_mod] at this
        omega
      · exact e
    have hl3 : 3 ≤ l := by omega
    have hmlt : m' < m := by
      rw [hm']
      have := Nat.mul_le_mul_right m' (show 2 ≤ l from hl2)
      omega
    have hla : (l : ℤ) ∣ a₀ := by
      obtain ⟨c, hc⟩ := hma; exact ⟨m' * c, by rw [hc, hm']; push_cast; ring⟩
    have hm'a : (m' : ℤ) ∣ a₀ := by
      obtain ⟨c, hc⟩ := hma; exact ⟨l * c, by rw [hc, hm']; push_cast; ring⟩
    have hlpne : p ≠ l := by
      intro e; subst e; exact hpa hla
    -- `leg l p = leg l (b₀²) = 1`
    have hlb : ¬ (l : ℤ) ∣ b₀ := by
      intro hb
      obtain ⟨c, hc⟩ := hla
      obtain ⟨d, hd⟩ := hb
      have : (l : ℤ) ∣ (p : ℤ) := ⟨l * c * c + l * d * d, by rw [hsum, hc, hd]; ring⟩
      rcases hp.2 l (Int.ofNat_dvd.mp this) with e | e
      · omega
      · exact hlpne e.symm
    have hlpb : leg l (p : ℤ) = 1 := by
      obtain ⟨c, hc⟩ := hla
      rw [leg_congr l (v := b₀ ^ 2) ⟨l * c * c, by rw [hsum, hc]; ring⟩]
      exact leg_sq hlp hl3 b₀ hlb
    have hpl : leg p (l : ℤ) = 1 := by rw [qr_one_mod4 hp hlp h1 hl3 hlpne]; exact hlpb
    rw [hm', Nat.cast_mul, leg_mul hp hp3, hpl, ih m' hmlt hm'o hm'a]
    rfl

/-- **`(a₀/p) = 1`** for a prime `p ≡ 1 (mod 4)` with `p = a₀² + b₀²` and `a₀` odd. -/
theorem leg_sum_two_sq (hp : IsPrime p) (h1 : p % 4 = 1) (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2)
    (ha : a₀ % 2 = 1) : leg p a₀ = 1 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hb2 : 0 ≤ b₀ ^ 2 := by
    rw [show b₀ ^ 2 = b₀ * b₀ by ring]
    rcases Int.le_total 0 b₀ with h | h
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
      rwa [Int.neg_mul_neg] at this
  have hpa := not_dvd_a0 hp.1 (by omega) (show a₀ ^ 2 ≤ (p : ℤ) by omega)
  have hn : (a₀.natAbs : ℕ) % 2 = 1 := by omega
  have hm := leg_odd_dvd hp h1 hsum hpa a₀.natAbs hn (Int.natAbs_dvd.mpr (Int.dvd_refl a₀))
  rcases Int.natAbs_eq a₀ with e | e
  · rw [e]; exact hm
  · rw [e, show -((a₀.natAbs : ℕ) : ℤ) = (-1) * (a₀.natAbs : ℤ) by ring, leg_mul hp hp3,
      leg_neg_one hp h1, hm]; rfl

end TwoSq

/-! ## 8. Axiom audit -/

/-- info: 'TDLean.Millennium.BSD.QRCF.qr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.QRCF.qr

/-- info: 'TDLean.Millennium.BSD.QRCF.qr_one_mod4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.QRCF.qr_one_mod4

/-- info: 'TDLean.Millennium.BSD.QRCF.leg_sum_two_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.QRCF.leg_sum_two_sq

/-- info: 'TDLean.Millennium.BSD.QRCF.leg_eis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.QRCF.leg_eis

/-- info: 'TDLean.Millennium.BSD.QRCF.count_recip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.QRCF.count_recip

end TDLean.Millennium.BSD.QRCF
