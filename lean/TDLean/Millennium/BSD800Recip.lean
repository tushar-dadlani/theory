import TDLean.Millennium.BSDGaussJac
import TDLean.PureReal.PFrob

/-!
# BSD (rank 1, `y² = x³ − 25x`): quadratic reciprocity for `5`, choice-free

`χ₅ = (·/5)` as an integer-valued function of `n mod 5` (`chi5`), completely multiplicative
(`chi5_mul`), and **`leg_five`**: `(5/p) = χ₅(p)` for every prime `p ∉ {2, 5}`.

Proof by the quadratic Gauss sum in the group ring `ℤ[C₅]` (`V5`, five integer coordinates, cyclic
convolution): `G = X − X² − X³ + X⁴` has `G³ = 5G` (`G² = 5 − N`, `NG = 0`), so
`G^p = 5^{(p−1)/2} G`. Reducing mod `p` (`R5 p`, a `PureReal.CR` with coordinatewise congruence)
the axiom-free Frobenius `CR.frob` gives `G^p ≡ G(X^p) = χ₅(p) G`. Comparing the coefficient of `X`,
`5^{(p−1)/2} ≡ χ₅(p)`, and Euler's criterion (`euler_leg`) gives `(5/p) ≡ χ₅(p) (mod p)`; both lie in
`{−1, 0, 1}`, so they are equal.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.PureReal (CR)

/-! ## 1. The character `χ₅` -/

/-- `χ₅` on residues `0, …, 4`. -/
def chi5r : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | _ => 1

/-- **`χ₅(n) = (n/5)`**, the Legendre symbol mod `5`. -/
def chi5 (n : ℕ) : ℤ := chi5r (n % 5)

theorem chi5r_mul : ∀ x, x < 5 → ∀ y, y < 5 → chi5r (x * y % 5) = chi5r x * chi5r y := by
  decide

theorem chi5_mul (a b : ℕ) : chi5 (a * b) = chi5 a * chi5 b := by
  unfold chi5
  rw [Nat.mul_mod]
  exact chi5r_mul _ (Nat.mod_lt a (by decide)) _ (Nat.mod_lt b (by decide))

theorem chi5_one : chi5 1 = 1 := rfl

theorem chi5_pow (a : ℕ) : ∀ k, chi5 (a ^ k) = chi5 a ^ k
  | 0 => by rw [pow_zero, pow_zero]; rfl
  | k + 1 => by rw [Nat.pow_succ, chi5_mul, chi5_pow a k, pow_succ]

theorem chi5r_bound : ∀ x, x < 5 → -1 ≤ chi5r x ∧ chi5r x ≤ 1 := by decide

theorem chi5_bound (n : ℕ) : -1 ≤ chi5 n ∧ chi5 n ≤ 1 :=
  chi5r_bound _ (Nat.mod_lt n (by decide))

theorem chi5r_sq : ∀ x, x < 5 → x ≠ 0 → chi5r x * chi5r x = 1 := by decide

theorem chi5_sq {n : ℕ} (h : n % 5 ≠ 0) : chi5 n * chi5 n = 1 :=
  chi5r_sq _ (Nat.mod_lt n (by decide)) h

/-! ## 2. The group ring `ℤ[C₅]`, and its reduction mod `p` -/

/-- An element `c₀ + c₁X + ⋯ + c₄X⁴` of `ℤ[C₅] = ℤ[X]/(X⁵ − 1)`. -/
structure V5 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  deriving DecidableEq

namespace V5

def add (u v : V5) : V5 := ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2, u.c3 + v.c3, u.c4 + v.c4⟩
def neg (u : V5) : V5 := ⟨-u.c0, -u.c1, -u.c2, -u.c3, -u.c4⟩
/-- Cyclic convolution. -/
def mul (u v : V5) : V5 :=
  ⟨u.c0 * v.c0 + u.c1 * v.c4 + u.c2 * v.c3 + u.c3 * v.c2 + u.c4 * v.c1,
   u.c0 * v.c1 + u.c1 * v.c0 + u.c2 * v.c4 + u.c3 * v.c3 + u.c4 * v.c2,
   u.c0 * v.c2 + u.c1 * v.c1 + u.c2 * v.c0 + u.c3 * v.c4 + u.c4 * v.c3,
   u.c0 * v.c3 + u.c1 * v.c2 + u.c2 * v.c1 + u.c3 * v.c0 + u.c4 * v.c4,
   u.c0 * v.c4 + u.c1 * v.c3 + u.c2 * v.c2 + u.c3 * v.c1 + u.c4 * v.c0⟩
/-- The scalar `c`. -/
def sc (c : ℤ) : V5 := ⟨c, 0, 0, 0, 0⟩

/-- Coordinatewise congruence mod `p`. -/
def Cg5 (p : ℕ) (u v : V5) : Prop :=
  Cg p u.c0 v.c0 ∧ Cg p u.c1 v.c1 ∧ Cg p u.c2 v.c2 ∧ Cg p u.c3 v.c3 ∧ Cg p u.c4 v.c4

theorem cg_symm' {p : ℕ} {x y : ℤ} (h : Cg p x y) : Cg p y x := by
  obtain ⟨a, ha⟩ := h; exact ⟨-a, by linear_combination -ha⟩

theorem cg_trans' {p : ℕ} {x y z : ℤ} (h : Cg p x y) (h' : Cg p y z) : Cg p x z := by
  obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h'; exact ⟨a + b, by linear_combination ha + hb⟩

theorem cg5_of_eq (p : ℕ) {u v : V5} (h : u = v) : Cg5 p u v := by
  subst h
  exact ⟨cg_refl p _, cg_refl p _, cg_refl p _, cg_refl p _, cg_refl p _⟩

theorem mk_eq {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℤ} (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2)
    (h3 : a3 = b3) (h4 : a4 = b4) : (⟨a0, a1, a2, a3, a4⟩ : V5) = ⟨b0, b1, b2, b3, b4⟩ := by
  rw [h0, h1, h2, h3, h4]

/-- **`ℤ[C₅] / p`** as a commutative ring with setoid equality. -/
def R5 (p : ℕ) : CR V5 where
  eqv := Cg5 p
  zero := sc 0
  one := sc 1
  add := add
  mul := mul
  neg := neg
  refl := fun _ => cg5_of_eq p rfl
  symm := fun h => ⟨cg_symm' h.1, cg_symm' h.2.1, cg_symm' h.2.2.1, cg_symm' h.2.2.2.1,
    cg_symm' h.2.2.2.2⟩
  trans := fun h h' => ⟨cg_trans' h.1 h'.1, cg_trans' h.2.1 h'.2.1, cg_trans' h.2.2.1 h'.2.2.1,
    cg_trans' h.2.2.2.1 h'.2.2.2.1, cg_trans' h.2.2.2.2 h'.2.2.2.2⟩
  add_resp := fun h h' => ⟨cg_add h.1 h'.1, cg_add h.2.1 h'.2.1, cg_add h.2.2.1 h'.2.2.1,
    cg_add h.2.2.2.1 h'.2.2.2.1, cg_add h.2.2.2.2 h'.2.2.2.2⟩
  mul_resp := fun h h' => by
    obtain ⟨a0, a1, a2, a3, a4⟩ := h
    obtain ⟨b0, b1, b2, b3, b4⟩ := h'
    exact ⟨cg_add (cg_add (cg_add (cg_add (cg_mul a0 b0) (cg_mul a1 b4)) (cg_mul a2 b3))
        (cg_mul a3 b2)) (cg_mul a4 b1),
      cg_add (cg_add (cg_add (cg_add (cg_mul a0 b1) (cg_mul a1 b0)) (cg_mul a2 b4))
        (cg_mul a3 b3)) (cg_mul a4 b2),
      cg_add (cg_add (cg_add (cg_add (cg_mul a0 b2) (cg_mul a1 b1)) (cg_mul a2 b0))
        (cg_mul a3 b4)) (cg_mul a4 b3),
      cg_add (cg_add (cg_add (cg_add (cg_mul a0 b3) (cg_mul a1 b2)) (cg_mul a2 b1))
        (cg_mul a3 b0)) (cg_mul a4 b4),
      cg_add (cg_add (cg_add (cg_add (cg_mul a0 b4) (cg_mul a1 b3)) (cg_mul a2 b2))
        (cg_mul a3 b1)) (cg_mul a4 b0)⟩
  neg_resp := fun h => ⟨cg_neg h.1, cg_neg h.2.1, cg_neg h.2.2.1, cg_neg h.2.2.2.1,
    cg_neg h.2.2.2.2⟩
  add_assoc := fun a b c => cg5_of_eq p (mk_eq (by (try simp only [add, neg, mul, sc]); ring)
    (by (try simp only [add, neg, mul, sc]); ring) (by (try simp only [add, neg, mul, sc]); ring)
    (by (try simp only [add, neg, mul, sc]); ring) (by (try simp only [add, neg, mul, sc]); ring))
  add_comm := fun a b => cg5_of_eq p (mk_eq (by (try simp only [add, neg, mul, sc]); ring)
    (by (try simp only [add, neg, mul, sc]); ring) (by (try simp only [add, neg, mul, sc]); ring)
    (by (try simp only [add, neg, mul, sc]); ring) (by (try simp only [add, neg, mul, sc]); ring))
  zero_add := fun a => cg5_of_eq p (by
    show (⟨0 + a.c0, 0 + a.c1, 0 + a.c2, 0 + a.c3, 0 + a.c4⟩ : V5) = a
    rw [Int.zero_add, Int.zero_add, Int.zero_add, Int.zero_add, Int.zero_add])
  add_neg := fun a => cg5_of_eq p (mk_eq (by (try simp only [add, neg, mul, sc]); ring)
    (by (try simp only [add, neg, mul, sc]); ring) (by (try simp only [add, neg, mul, sc]); ring)
    (by (try simp only [add, neg, mul, sc]); ring) (by (try simp only [add, neg, mul, sc]); ring))
  mul_assoc := fun a b c => cg5_of_eq p (mk_eq (by simp only [mul, add]; ring) (by simp only [mul, add]; ring)
    (by simp only [mul, add]; ring) (by simp only [mul, add]; ring) (by simp only [mul, add]; ring))
  mul_comm := fun a b => cg5_of_eq p (mk_eq (by (try simp only [add, neg, mul, sc]); ring)
    (by (try simp only [add, neg, mul, sc]); ring) (by (try simp only [add, neg, mul, sc]); ring)
    (by (try simp only [add, neg, mul, sc]); ring) (by (try simp only [add, neg, mul, sc]); ring))
  one_mul := fun a => cg5_of_eq p (by
    show (mul (sc 1) a) = a
    simp only [mul, sc]
    exact mk_eq (by ring) (by ring) (by ring) (by ring) (by ring))
  mul_add := fun a b c => cg5_of_eq p (mk_eq (by simp only [mul, add]; ring)
    (by simp only [mul, add]; ring) (by simp only [mul, add]; ring) (by simp only [mul, add]; ring)
    (by simp only [mul, add]; ring))

theorem nc_eq (p : ℕ) : ∀ k : ℕ, (R5 p).nc k = sc k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    show add ((R5 p).nc (k + 1)) (sc 1) = sc ((k + 2 : ℕ) : ℤ)
    rw [nc_eq p (k + 1)]
    simp only [add, sc]
    exact mk_eq (by push_cast; ring) (by ring) (by ring) (by ring) (by ring)

theorem char_p (p : ℕ) : (R5 p).eqv ((R5 p).nc p) (R5 p).zero := by
  rw [nc_eq]
  exact ⟨⟨1, by show (p : ℤ) - 0 = p * 1; ring⟩, cg_refl p _, cg_refl p _, cg_refl p _,
    cg_refl p _⟩

/-! ## 3. Monomials and scalars -/

/-- `Xʳ`, depending on `r mod 5`. -/
def ebr : ℕ → V5
  | 0 => ⟨1, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 0, 1⟩

def eb (n : ℕ) : V5 := ebr (n % 5)

theorem ebr_mul : ∀ x, x < 5 → ∀ y, y < 5 → mul (ebr x) (ebr y) = ebr ((x + y) % 5) := by
  decide

theorem eb_mul (a b : ℕ) : mul (eb a) (eb b) = eb (a + b) := by
  unfold eb
  rw [Nat.add_mod]
  exact ebr_mul _ (Nat.mod_lt a (by decide)) _ (Nat.mod_lt b (by decide))

/-- `(Xⁱ)ⁿ = X^{in}`, exactly. -/
theorem pw_eb (p i : ℕ) : ∀ n, (R5 p).pw (eb i) n = eb (i * n)
  | 0 => rfl
  | n + 1 => by
    show mul ((R5 p).pw (eb i) n) (eb i) = eb (i * (n + 1))
    rw [pw_eb p i n, eb_mul, Nat.mul_succ]

theorem pw_sc (p : ℕ) (c : ℤ) : ∀ n, (R5 p).pw (sc c) n = sc (c ^ n)
  | 0 => by rw [pow_zero]; rfl
  | n + 1 => by
    show mul ((R5 p).pw (sc c) n) (sc c) = sc (c ^ (n + 1))
    rw [pw_sc p c n]
    simp only [mul, sc]
    exact mk_eq (by ring) (by ring) (by ring) (by ring) (by ring)

/-! ## 4. The Gauss sum `G = X − X² − X³ + X⁴` -/

/-- `G(Xᵐ) = Xᵐ − X^{2m} − X^{3m} + X^{4m}` (`m = 1`: the Gauss sum `G`). -/
def Gm (m : ℕ) : V5 :=
  add (add (add (eb m) (mul (sc (-1)) (eb (2 * m)))) (mul (sc (-1)) (eb (3 * m)))) (eb (4 * m))

/-- The Gauss sum. -/
def G5 : V5 := ⟨0, 1, -1, -1, 1⟩

theorem Gm_one : Gm 1 = G5 := by decide

theorem Gm_mod (m : ℕ) : Gm m = Gm (m % 5) := by
  have e : ∀ k, eb (k * m) = eb (k * (m % 5)) := fun k => by
    unfold eb; rw [Nat.mul_mod k m, Nat.mul_mod k (m % 5), Nat.mod_mod]
  have e1 : eb m = eb (m % 5) := by unfold eb; rw [Nat.mod_mod]
  unfold Gm
  rw [e1, e 2, e 3, e 4]

/-- **`G(Xʳ) = χ₅(r) G`** for `r ≢ 0`. -/
theorem Gm_chi_r : ∀ r, r < 5 → r ≠ 0 → Gm r = mul (sc (chi5r r)) G5 := by decide

theorem Gm_chi (m : ℕ) (h : m % 5 ≠ 0) : Gm m = mul (sc (chi5 m)) G5 := by
  rw [Gm_mod]; exact Gm_chi_r _ (Nat.mod_lt m (by decide)) h

/-- **`G^{2m+1} = 5^m G`** in `ℤ[C₅]`, exactly. -/
theorem pw_G5 (p : ℕ) : ∀ m, (R5 p).pw G5 (2 * m + 1) = mul (sc (5 ^ m)) G5
  | 0 => by show mul (sc 1) G5 = mul (sc (5 ^ 0)) G5; rw [pow_zero]
  | m + 1 => by
    show mul (mul ((R5 p).pw G5 (2 * m + 1)) G5) G5 = mul (sc (5 ^ (m + 1))) G5
    rw [pw_G5 p m]
    simp only [mul, sc, G5]
    exact mk_eq (by ring) (by ring) (by ring) (by ring) (by ring)

/-! ## 5. Frobenius: `G^p ≡ G(X^p) (mod p)` -/

theorem pw_neg_eb {p : ℕ} (hodd : p % 2 = 1) (i : ℕ) :
    (R5 p).eqv ((R5 p).pw (mul (sc (-1)) (eb i)) p) (mul (sc (-1)) (eb (i * p))) := by
  refine (R5 p).trans (CR.pw_mul (R5 p) (sc (-1)) (eb i) p) (cg5_of_eq p ?_)
  show mul ((R5 p).pw (sc (-1)) p) ((R5 p).pw (eb i) p) = _
  rw [pw_sc, pw_eb]
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  rw [hk, neg_one_pow_odd]

/-- **Frobenius on the Gauss sum**: `G^p ≡ G(X^p) (mod p)`. -/
theorem frob_G5 {p : ℕ} (hp : IsPrime p) (hodd : p % 2 = 1) :
    (R5 p).eqv ((R5 p).pw G5 p) (Gm p) := by
  have hc := char_p p
  let S := R5 p
  have f := fun a b => CR.frob S hp hc a b
  rw [← Gm_one]
  unfold Gm
  refine S.trans (f _ _) (S.add_resp (S.trans (f _ _) (S.add_resp (S.trans (f _ _)
    (S.add_resp ?_ ?_)) ?_)) ?_)
  · exact cg5_of_eq p (by rw [pw_eb, Nat.one_mul])
  · have := pw_neg_eb hodd 2 (p := p); rwa [show 2 * 1 * p = 2 * p by rw [Nat.mul_one]]
  · have := pw_neg_eb hodd 3 (p := p); rwa [show 3 * 1 * p = 3 * p by rw [Nat.mul_one]]
  · exact cg5_of_eq p (by rw [pw_eb, Nat.mul_one])

end V5

open V5 in
/-- **`5^{(p−1)/2} ≡ χ₅(p) (mod p)`** for a prime `p ∉ {2, 5}`. -/
theorem five_pow_chi {p : ℕ} (hp : IsPrime p) (hodd : p % 2 = 1) (h5 : p % 5 ≠ 0) :
    Cg p (5 ^ ((p - 1) / 2)) (chi5 p) := by
  have h := (R5 p).trans ((R5 p).symm (cg5_of_eq p (pw_G5 p ((p - 1) / 2))))
    ((R5 p).trans (by rw [show 2 * ((p - 1) / 2) + 1 = p by omega]; exact frob_G5 hp hodd)
      (cg5_of_eq p (Gm_chi p h5)))
  have h1 := h.2.1
  simp only [mul, sc, G5] at h1
  have e1 : ∀ c : ℤ, c * 1 + 0 * 0 + 0 * 1 + 0 * (-1) + 0 * (-1) = c := fun c => by ring
  rw [e1, e1] at h1
  exact h1

/-- **Quadratic reciprocity for `5`**: `(5/p) = (p/5)` for every prime `p ∉ {2, 5}`. -/
theorem leg_five {p : ℕ} (hp : IsPrime p) (h2 : p ≠ 2) (h5 : p ≠ 5) : leg p 5 = chi5 p := by
  have h3 : 3 ≤ p := by have := hp.1; omega
  have hodd := prime_odd hp h3
  have hm : p % 5 ≠ 0 := by
    intro h
    rcases hp.2 5 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · exact absurd h' (by decide)
    · exact h5 h'.symm
  have a := five_pow_chi hp hodd hm
  have b := euler_leg hp h3 5
  have hd : (p : ℤ) ∣ leg p 5 - chi5 p := by
    obtain ⟨x, hx⟩ := a; obtain ⟨y, hy⟩ := b
    exact ⟨x - y, by linear_combination hx - hy⟩
  have l1 := leg_le hp h3 5
  have l2 := chi5_bound p
  have := small_zero h3 (by omega) (by omega) hd
  omega

end TDLean.Millennium.BSD.CF

