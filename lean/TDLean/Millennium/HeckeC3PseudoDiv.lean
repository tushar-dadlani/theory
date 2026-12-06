import TDLean.Millennium.HeckeC3PolyQuot

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# PairCong consolidation L0.3 (partial): pseudo-division, exact division from roots, the product formula

`docs/paircong_consolidation.md` §5, §8 (L0.3), over arbitrary commutative rings, choice-free (no
`Mathlib.Polynomial`):

* **`pdiv`**: pseudo-division by `G = Σ_{k≤d} g_k X^k + lc·X^{d+1}`: `lc^{|P|}·P = G·H + Rem` with
  `Rem = red P` of length `d + 1`, as an identity at every point of every `R`-algebra.
* **`dvd_of_roots`** (exact division from roots): `G` monic with `d + 1` pairwise apart roots in `C`
  (`ι : R → C` with trivial kernel); a polynomial `P` over `R` vanishing at those roots is `G·H` with `H`
  over `R` (identity at every point of every `R`-algebra).
* **`prod_of_roots`** (the product formula): a monic `F` of degree `m + 1` over `R` with `m + 1` pairwise
  apart roots `ρ j` in `C` is `∏_j (X − ρ j)` at every point of every `C`-algebra (in particular the dual
  numbers, as `HeckeC3Frob.hsep_of_frob` needs).

Not done here (see the report): `pinv_of_values` (it needs a norm / Cayley–Hamilton for `R[T]/F`) and the
Gauss lemma at `(1+i)`.
-/

namespace TDLean.Millennium.HeckeC3PseudoDiv

open TDLean.TorsorAlg
open TDLean.Millennium.HeckeC3Unram (lprod lprod_cons lprod_nil)
open TDLean.Millennium.HeckeC3PolyQuot (red_univ vsum_sub)

variable {R C : Type} [CommRing R] [CommRing C]

/-! ## 1. Pseudo-division -/

/-- **pseudo-division** by `G = Σ_{k≤d} g_k X^k + lc X^{d+1}` -/
theorem pdiv (g : ℕ → R) (lc : R) (d : ℕ) (P : List R) : ∃ H : List R,
    ∀ (S : Type) [CommRing S] (κ : R →+* S) (t : S),
      κ lc ^ P.length * ev κ t P = Fev κ g lc (d + 1) t * ev κ t H + vev κ t (red g lc d P) (d + 1) := by
  obtain ⟨H, hH⟩ := red_univ g lc d P
  exact ⟨H, fun S _ κ t => by rw [hH S κ t]; ring⟩

/-! ## 2. Exact division from roots -/

/-- **exact division**: `P` vanishing at the `d + 1` apart roots of the monic `G` is `G·H`. -/
theorem dvd_of_roots (ι : R →+* C) (hι : ∀ a, ι a = 0 → a = 0) (g : ℕ → R) (d : ℕ) (ρ : ℕ → C)
    (hap : ∀ j k, j < d + 1 → k < d + 1 → j ≠ k → ∃ u, (ρ j - ρ k) * u = 1)
    (hroot : ∀ j, j < d + 1 → Fev ι g 1 (d + 1) (ρ j) = 0)
    (P : List R) (hP : ∀ j, j < d + 1 → ev ι (ρ j) P = 0) : ∃ H : List R,
    ∀ (S : Type) [CommRing S] (κ : R →+* S) (t : S), ev κ t P = Fev κ g 1 (d + 1) t * ev κ t H := by
  obtain ⟨H, hH⟩ := red_univ g 1 d P
  have hz : AllZ (tl (fun k => ι (red g 1 d P k)) (d + 1)) := by
    refine lagrange ρ (d + 1) hap _ (by rw [tl_length]) fun j hj => ?_
    rw [lev_tl]
    have e := hH C ι (ρ j)
    rw [hroot j hj, hP j hj, zero_mul, mul_zero, sub_zero] at e
    exact e
  have h0 := allZ_tl _ _ hz
  refine ⟨H, fun S _ κ t => ?_⟩
  have e := hH S κ t
  have hv : vev κ t (red g 1 d P) (d + 1) = 0 := by
    unfold vev
    exact vsum_eq_zero _ fun k hk => by rw [hι _ (h0 k hk), κ.map_zero, zero_mul]
  rw [hv, κ.map_one, one_pow, one_mul] at e
  linear_combination -e

/-! ## 3. The product formula -/

section prod

/-- the indices `n − 1, …, 1, 0` -/
def idx : ℕ → List ℕ
  | 0 => []
  | n + 1 => n :: idx n

/-- the coefficient vector of `X·Π + r·…`: `ext a n` is `a` below `n` and `1` at `n` -/
def ext (a : ℕ → C) (n : ℕ) : ℕ → C := fun k => if k = n then 1 else a k

/-- coefficients of `∏_{j<n} (X − ρ j)` (monic of degree `n`, leading `1` implicit) -/
def pv (ρ : ℕ → C) : ℕ → ℕ → C
  | 0 => fun _ => 0
  | n + 1 => fun k => shift (pv ρ n) k - ρ n * ext (pv ρ n) n k

variable {B : Type} [CommRing B]

theorem vev_ext (κ : C →+* B) (X : B) (a : ℕ → C) (n : ℕ) :
    vev κ X (ext a n) (n + 1) = vev κ X a n + X ^ n := by
  unfold vev
  rw [vsum_succ]
  have h1 : vsum (fun k => κ (ext a n k) * X ^ k) n = vsum (fun k => κ (a k) * X ^ k) n :=
    vsum_congr n fun k hk => by
      have hne : k ≠ n := Nat.ne_of_lt hk
      simp only [ext, if_neg hne]
  rw [h1]
  simp only [ext, if_true, κ.map_one, one_mul]

theorem pv_spec (ρ : ℕ → C) (κ : C →+* B) (X : B) :
    ∀ n, Fev κ (pv ρ n) 1 n X = lprod (fun j => X - κ (ρ j)) (idx n)
  | 0 => by unfold Fev; simp only [vsum_zero, κ.map_one, pow_zero, zero_add, mul_one, idx, lprod_nil]
  | n + 1 => by
    have ih := pv_spec ρ κ X n
    rw [idx, lprod_cons, ← ih]
    unfold Fev
    have h1 : vsum (fun k => κ (pv ρ (n + 1) k) * X ^ k) (n + 1)
        = vsum (fun k => κ (shift (pv ρ n) k) * X ^ k) (n + 1)
          - κ (ρ n) * vsum (fun k => κ (ext (pv ρ n) n k) * X ^ k) (n + 1) := by
      rw [← vsum_mul_left, ← vsum_sub]
      exact vsum_congr _ fun k _ => by
        change κ (shift (pv ρ n) k - ρ n * ext (pv ρ n) n k) * X ^ k = _
        rw [rh_sub, κ.map_mul]; ring
    have h2 := vev_shift κ X (pv ρ n) n
    have h3 := vev_ext κ X (pv ρ n) n
    unfold vev at h2 h3
    rw [h1, h2, h3, κ.map_one]
    ring

theorem lprod_root (ρ : ℕ → C) (κ : C →+* B) :
    ∀ n j, j < n → lprod (fun i => κ (ρ j) - κ (ρ i)) (idx n) = 0
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, hj => by
    rw [idx, lprod_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · rw [lprod_root ρ κ n j h, mul_zero]
    · rw [h, sub_self, zero_mul]

/-- **the product formula**: monic `F` of degree `m + 1` with `m + 1` apart roots is `∏ (X − ρ j)` -/
theorem prod_of_roots (ι : R →+* C) (f : ℕ → R) (m : ℕ) (ρ : ℕ → C)
    (hap : ∀ j k, j < m + 1 → k < m + 1 → j ≠ k → ∃ u, (ρ j - ρ k) * u = 1)
    (hroot : ∀ j, j < m + 1 → Fev ι f 1 (m + 1) (ρ j) = 0) (κ : C →+* B) (X : B) :
    Fev (κ.comp ι) f 1 (m + 1) X = lprod (fun j => X - κ (ρ j)) (idx (m + 1)) := by
  have hz : AllZ (tl (fun k => ι (f k) - pv ρ (m + 1) k) (m + 1)) := by
    refine lagrange ρ (m + 1) hap _ (by rw [tl_length]) fun j hj => ?_
    rw [lev_tl]
    have e1 := hroot j hj
    have e2 := pv_spec ρ (RingHom.id C) (ρ j) (m + 1)
    have e3 : lprod (fun i => ρ j - (RingHom.id C) (ρ i)) (idx (m + 1)) = 0 :=
      lprod_root ρ (RingHom.id C) (m + 1) j hj
    rw [e3] at e2
    unfold Fev at e1 e2
    simp only [RingHom.id_apply] at e2
    rw [map_one] at e1
    rw [vsum_congr (m + 1) (h := fun k => ι (f k) * ρ j ^ k - pv ρ (m + 1) k * ρ j ^ k)
      (fun k _ => by ring), vsum_sub]
    linear_combination e1 - e2
  have h0 := allZ_tl _ _ hz
  rw [← pv_spec ρ κ X (m + 1)]
  unfold Fev
  congr 1
  · exact vsum_congr _ fun k hk => by
      have := h0 k hk
      change κ (ι (f k)) * X ^ k = _
      rw [show ι (f k) = pv ρ (m + 1) k by linear_combination this]
  · rw [map_one, map_one]

end prod

end TDLean.Millennium.HeckeC3PseudoDiv

/-! ## Axiom guards -/
open TDLean.Millennium.HeckeC3PseudoDiv

/-- info: 'TDLean.Millennium.HeckeC3PseudoDiv.pdiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pdiv

/-- info: 'TDLean.Millennium.HeckeC3PseudoDiv.dvd_of_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dvd_of_roots

/-- info: 'TDLean.Millennium.HeckeC3PseudoDiv.pv_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pv_spec

/-- info: 'TDLean.Millennium.HeckeC3PseudoDiv.prod_of_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prod_of_roots
