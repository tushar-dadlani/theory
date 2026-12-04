import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TDLean.Millennium.LocalNakayama

/-!
# Lemma A in integrality form: the doubling-period polynomial (piece V2, §2.1)

Piece **V2** of `docs/v_scoping.md` §2.1 (the companion file `LemniscateIntegralMu4.lean` does
§2.2).

## Statement

Homogeneous doubling on `y² = x³ − x`:

    N_0 = X,  D_0 = 1,   N_{j+1} = (N_j² + D_j²)²,   D_{j+1} = 4·N_j·D_j·(N_j² − D_j²),

and `Φ_k := N_k − X·D_k`.

* **Orbit identity** (`orbit_ND`, any commutative ring): if
  `x_{j+1}·4x_j(x_j² − 1) = (x_j² + 1)²` for all `j` (the `LemnOrbit.step` form), then
  `N_j(x_0) = x_j·D_j(x_0)`; with `x_k = x_0`, `Φ_k(x_0) = 0` (`Phi_periodic`).
* **Coefficients** (`Phi_split`, `lc_odd`, `cf_zero`): for `k ≥ 1`,
  `Φ_k(x) = lc_k·x^{4ᵏ} + Σ_{m<4ᵏ} c_{k,m} x^m` with explicit integers (`lc k`, `cf k m`, read off
  computable coefficient lists), `lc_k` **odd** and `c_{k,0} = Φ_k(0) = 1`.
  (In fact `lc_k = 1 − 4ᵏ`; only oddness is proved, via `D_k ≡ 0 mod 4`, `deg D_k < 4ᵏ`.)
* **Integrality** (the shapes V3/V4 consume):
  - `int_x`: `x^{4ᵏ} = Σ_{m<4ᵏ} ev(cG m)·x^m` with `cG m = −c_{k,m}/lc_k ∈ Z₂ = ℤ_(2)[i]`
    (`LocalNakayama.G2`, evaluated by a `GaussInvData`);
  - `int_xinv`: for `x·y = 1`, `y^{4ᵏ} = Σ_{m<4ᵏ} e_m·y^m` with explicit `e_m ∈ ℤ` (`ec k m`, the
    reversed `Φ_k`; monic because `Φ_k(0) = 1`);
  - `span_mul_gen`, `span_mul_gen_Z2`: given a monic relation `g^d = Σ_{m<d} a_m g^m`, the span of
    `1, g, …, g^{d−1}` is closed under multiplication by `g`, with explicit new coefficients
    (in `Z₂` if the old ones are).

## Representation (choice-free)

Mathlib's `Polynomial` is avoided. Polynomials are coefficient lists `List ℤ` (low degree first)
with hand-rolled `padd`, `pscale`, `pmul`, `pshift`, Horner evaluation `ev` and coefficients `coef`.
`N_k`, `D_k` themselves are functions `R → R × R` (`ND`); the bookkeeping is the
**relation form**: explicit lists `LD k = (L_k, D_k)` with
`N_k(x) = x^{4ᵏ} + ev L_k x`, `D_k(x) = ev D_k x`, `len L_k, len D_k ≤ 4ᵏ` (so no leading
coefficient of a product is ever computed), and `D_{k+1} = 4·(…)` definitionally.
Sums are `LocalNakayama.fsum`.

## Role

Integrality counterpart of `LemniscateOddTorsion.lemnA_v_x`: input to V3 (finite monomial span)
and V4 (`LocalNakayama.local_nakayama_of_action`) towards `16 ∣ S_p`.
**Not done here:** V1 (`CxQ` ring, reflection of `0`), V3 (multi-generator span), V5 (assembly),
C1–C3, C5.

Choice-free (`[propext, Quot.sound]`; guards at the end).
-/

namespace TDLean.Millennium.LemniscateIntegral

open TDLean.Millennium.LocalNakayama

/-! ## 1. Sums -/

section sums

variable {A : Type*} [CommRing A]

theorem fsum_shift (g : ℕ → A) : ∀ d, fsum g (d + 1) = g 0 + fsum (fun m => g (m + 1)) d
  | 0 => by simp only [fsum]; ring
  | d + 1 => by rw [fsum_succ, fsum_shift g d, fsum_succ]; ring

theorem fsum_reflect (g : ℕ → A) : ∀ n, fsum g n = fsum (fun m => g (n - 1 - m)) n
  | 0 => rfl
  | n + 1 => by
    rw [fsum_shift (fun m => g (n + 1 - 1 - m)) n, fsum_succ, fsum_reflect g n,
      fsum_congr n (g := fun m => g (n + 1 - 1 - (m + 1))) (h := fun m => g (n - 1 - m))
        (fun m _ => by beta_reduce; congr 1; omega)]
    have e : n + 1 - 1 - 0 = n := by omega
    rw [e]; ring

end sums

/-! ## 2. Integer coefficient lists -/

/-- Sum of coefficient lists. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Scalar multiple. -/
def pscale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: pscale c p

/-- Product. -/
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

/-- Multiplication by `X^n`. -/
def pshift : ℕ → List ℤ → List ℤ
  | 0, p => p
  | n + 1, p => 0 :: pshift n p

/-- The coefficient of `X^m`. -/
def coef : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, m + 1 => coef p m

section lists

variable {R : Type*} [CommRing R]

/-- Horner evaluation. -/
def ev (x : R) : List ℤ → R
  | [] => 0
  | a :: p => (a : R) + x * ev x p

theorem ev_padd (x : R) : ∀ p q, ev x (padd p q) = ev x p + ev x q
  | [], q => by simp only [padd, ev, zero_add]
  | a :: p, [] => by simp only [padd, ev, add_zero]
  | a :: p, b :: q => by simp only [padd, ev, ev_padd x p q, Int.cast_add]; ring

theorem ev_pscale (x : R) (c : ℤ) : ∀ p, ev x (pscale c p) = c * ev x p
  | [] => by simp only [pscale, ev, mul_zero]
  | a :: p => by simp only [pscale, ev, ev_pscale x c p, Int.cast_mul]; ring

theorem ev_pmul (x : R) : ∀ p q, ev x (pmul p q) = ev x p * ev x q
  | [], q => by simp only [pmul, ev, zero_mul]
  | a :: p, q => by
    simp only [pmul, ev_padd, ev_pscale, ev, ev_pmul x p q, Int.cast_zero]; ring

theorem ev_pshift (x : R) : ∀ n p, ev x (pshift n p) = x ^ n * ev x p
  | 0, p => by simp only [pshift, pow_zero, one_mul]
  | n + 1, p => by simp only [pshift, ev, ev_pshift x n p, Int.cast_zero]; ring

theorem ev_zero_pt : ∀ p : List ℤ, ev (0 : R) p = (coef p 0 : R)
  | [] => by simp only [ev, coef, Int.cast_zero]
  | a :: p => by simp only [ev, coef, zero_mul, add_zero]

theorem len_padd : ∀ (p q : List ℤ) (d : ℕ), p.length ≤ d → q.length ≤ d →
    (padd p q).length ≤ d
  | [], q, d, _, hq => by simp only [padd]; exact hq
  | a :: p, [], d, hp, _ => by simp only [padd]; exact hp
  | a :: p, b :: q, d, hp, hq => by
    simp only [padd, List.length_cons] at *
    have := len_padd p q (d - 1) (by omega) (by omega)
    omega

theorem len_pscale (c : ℤ) : ∀ p : List ℤ, (pscale c p).length = p.length
  | [] => rfl
  | a :: p => by simp only [pscale, List.length_cons, len_pscale c p]

theorem len_pshift : ∀ (n : ℕ) (p : List ℤ), (pshift n p).length = n + p.length
  | 0, p => by simp only [pshift, Nat.zero_add]
  | n + 1, p => by simp only [pshift, List.length_cons, len_pshift n p]; omega

theorem len_pmul : ∀ (p q : List ℤ) (a b : ℕ), p.length ≤ a → q.length ≤ b → 1 ≤ b →
    (pmul p q).length ≤ a + b - 1
  | [], _, a, b, _, _, _ => by simp only [pmul, List.length_nil]; omega
  | c :: p, q, a, b, hp, hq, hb => by
    simp only [List.length_cons] at hp
    have ih := len_pmul p q (a - 1) b (by omega) hq hb
    simp only [pmul]
    apply len_padd
    · rw [len_pscale]; omega
    · simp only [List.length_cons]; omega

theorem coef_padd : ∀ (p q : List ℤ) (m : ℕ), coef (padd p q) m = coef p m + coef q m
  | [], q, m => by simp only [padd, coef, zero_add]
  | a :: p, [], m => by simp only [padd, coef, add_zero]
  | a :: p, b :: q, 0 => by simp only [padd, coef]
  | a :: p, b :: q, m + 1 => by simp only [padd, coef, coef_padd p q m]

theorem coef_pscale (c : ℤ) : ∀ (p : List ℤ) (m : ℕ), coef (pscale c p) m = c * coef p m
  | [], m => by simp only [pscale, coef, mul_zero]
  | a :: p, 0 => by simp only [pscale, coef]
  | a :: p, m + 1 => by simp only [pscale, coef, coef_pscale c p m]

theorem coef_of_len : ∀ (p : List ℤ) (m : ℕ), p.length ≤ m → coef p m = 0
  | [], m, _ => by simp only [coef]
  | a :: p, 0, h => by simp only [List.length_cons] at h; omega
  | a :: p, m + 1, h => by
    simp only [coef]
    simp only [List.length_cons] at h
    exact coef_of_len p m (by omega)

/-- Horner evaluation as a coefficient sum over any bound `d ≥ len p`. -/
theorem ev_eq_fsum (x : R) : ∀ (p : List ℤ) (d : ℕ), p.length ≤ d →
    ev x p = fsum (fun m => (coef p m : R) * x ^ m) d
  | [], d, _ => by
    rw [fsum_congr d (h := fun _ => (0 : R)) (fun m _ => by simp only [coef, Int.cast_zero,
      zero_mul]), fsum_zero]
    rfl
  | a :: p, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a :: p, d + 1, h => by
    simp only [List.length_cons] at h
    rw [fsum_shift, ev, ev_eq_fsum x p d (by omega),
      fsum_congr d (g := fun m => (coef (a :: p) (m + 1) : R) * x ^ (m + 1))
        (h := fun m => x * ((coef p m : R) * x ^ m)) (fun m _ => by simp only [coef]; ring),
      fsum_mul_left]
    simp only [coef]; ring

end lists

/-! ## 3. The doubling polynomials and the orbit identity -/

section orbit

variable {R : Type*} [CommRing R]

/-- `(N_k(x), D_k(x))`. -/
def ND (x : R) : ℕ → R × R
  | 0 => (x, 1)
  | k + 1 => (((ND x k).1 ^ 2 + (ND x k).2 ^ 2) ^ 2,
      4 * (ND x k).1 * (ND x k).2 * ((ND x k).1 ^ 2 - (ND x k).2 ^ 2))

theorem ND_succ_fst (x : R) (k : ℕ) :
    (ND x (k + 1)).1 = ((ND x k).1 ^ 2 + (ND x k).2 ^ 2) ^ 2 := rfl

theorem ND_succ_snd (x : R) (k : ℕ) :
    (ND x (k + 1)).2 = 4 * (ND x k).1 * (ND x k).2 * ((ND x k).1 ^ 2 - (ND x k).2 ^ 2) := rfl

/-- `Φ_k(x) = N_k(x) − x·D_k(x)`. -/
def Phi (x : R) (k : ℕ) : R := (ND x k).1 - x * (ND x k).2

/-- **Orbit identity** (division-free): along a doubling orbit,
`N_j(x_0) = x_j · D_j(x_0)`. -/
theorem orbit_ND (xs : ℕ → R)
    (step : ∀ j, xs (j + 1) * (4 * xs j * (xs j ^ 2 - 1)) = (xs j ^ 2 + 1) ^ 2) :
    ∀ j, (ND (xs 0) j).1 = xs j * (ND (xs 0) j).2
  | 0 => by simp only [ND, mul_one]
  | j + 1 => by
    rw [ND_succ_fst, ND_succ_snd, orbit_ND xs step j]
    linear_combination (-((ND (xs 0) j).2 ^ 4)) * step j

/-- **`Φ_k(x_0) = 0`** for a doubling orbit of period `k`. -/
theorem Phi_periodic (xs : ℕ → R)
    (step : ∀ j, xs (j + 1) * (4 * xs j * (xs j ^ 2 - 1)) = (xs j ^ 2 + 1) ^ 2)
    {k : ℕ} (per : xs k = xs 0) : Phi (xs 0) k = 0 := by
  unfold Phi
  rw [orbit_ND xs step k, per]; ring

/-- `N_k(0) = 1`, `D_k(0) = 0` for `k ≥ 1`. -/
theorem ND_zero_pt : ∀ k : ℕ, (ND (0 : R) (k + 1)).1 = 1 ∧ (ND (0 : R) (k + 1)).2 = 0
  | 0 => by
    refine ⟨?_, ?_⟩
    · rw [ND_succ_fst]; simp only [ND]; ring
    · rw [ND_succ_snd]; simp only [ND]; ring
  | k + 1 => by
    obtain ⟨h1, h2⟩ := ND_zero_pt k
    refine ⟨?_, ?_⟩
    · rw [ND_succ_fst, h1, h2]; ring
    · rw [ND_succ_snd, h1, h2]; ring

end orbit

/-! ## 4. Coefficient lists for `N_k`, `D_k` (relation form) -/

/-- `X^n + L` (the list of `N_k`, given its lower part `L`). -/
def Nof (n : ℕ) (L : List ℤ) : List ℤ := padd (pshift n [1]) L

/-- `N² + D² = X^{2n} + M`. -/
def Mof (n : ℕ) (L D : List ℤ) : List ℤ :=
  padd (pscale 2 (pshift n L)) (padd (pmul L L) (pmul D D))

/-- `(X^{2n} + M)² = X^{4n} + LNnext`. -/
def LNnext (n : ℕ) (L D : List ℤ) : List ℤ :=
  padd (pscale 2 (pshift (2 * n) (Mof n L D))) (pmul (Mof n L D) (Mof n L D))

/-- `D_{k+1} / 4 = N·D·(N² − D²)`. -/
def DDnext (n : ℕ) (L D : List ℤ) : List ℤ :=
  pmul (Nof n L) (pmul D (padd (pmul (Nof n L) (Nof n L)) (pscale (-1) (pmul D D))))

/-- `(L_k, D_k)`: `N_k = X^{4ᵏ} + L_k`, `D_k` as coefficient lists. -/
def LD : ℕ → List ℤ × List ℤ
  | 0 => ([], [1])
  | k + 1 => (LNnext (4 ^ k) (LD k).1 (LD k).2, pscale 4 (DDnext (4 ^ k) (LD k).1 (LD k).2))

theorem LD_succ_fst (k : ℕ) : (LD (k + 1)).1 = LNnext (4 ^ k) (LD k).1 (LD k).2 := rfl
theorem LD_succ_snd (k : ℕ) :
    (LD (k + 1)).2 = pscale 4 (DDnext (4 ^ k) (LD k).1 (LD k).2) := rfl

section eval

variable {R : Type*} [CommRing R]

theorem ev_Nof (x : R) (n : ℕ) (L : List ℤ) : ev x (Nof n L) = x ^ n + ev x L := by
  simp only [Nof, ev_padd, ev_pshift, ev, Int.cast_one]; ring

theorem ev_Mof (x : R) (n : ℕ) (L D : List ℤ) :
    ev x (Mof n L D) = 2 * x ^ n * ev x L + ev x L ^ 2 + ev x D ^ 2 := by
  simp only [Mof, ev_padd, ev_pscale, ev_pshift, ev_pmul, Int.cast_ofNat]; ring

theorem ev_LD (x : R) : ∀ k, (ND x k).1 = x ^ (4 ^ k) + ev x (LD k).1 ∧
    (ND x k).2 = ev x (LD k).2
  | 0 => by
    refine ⟨?_, ?_⟩
    · simp only [ND, LD, ev, pow_zero, pow_one, add_zero]
    · simp only [ND, LD, ev, Int.cast_one, mul_zero, add_zero]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := ev_LD x k
    have e2 : x ^ (2 * 4 ^ k) = (x ^ (4 ^ k)) ^ 2 := pow_mul' x 2 (4 ^ k)
    have e4 : x ^ (4 ^ (k + 1)) = (x ^ (4 ^ k)) ^ 4 := by rw [Nat.pow_succ, pow_mul]
    refine ⟨?_, ?_⟩
    · rw [ND_succ_fst, h1, h2, LD_succ_fst, LNnext, ev_padd, ev_pscale, ev_pshift, ev_pmul,
        ev_Mof, e2, e4]
      simp only [Int.cast_ofNat]; ring
    · rw [ND_succ_snd, h1, h2, LD_succ_snd, ev_pscale, DDnext, ev_pmul, ev_pmul, ev_padd,
        ev_pmul, ev_pscale, ev_pmul, ev_Nof]
      simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; ring

end eval

theorem four_pow_pos : ∀ k : ℕ, 1 ≤ 4 ^ k
  | 0 => by simp only [pow_zero, Nat.le_refl]
  | k + 1 => by have := four_pow_pos k; rw [Nat.pow_succ]; omega

theorem len_LD : ∀ k, (LD k).1.length ≤ 4 ^ k ∧ (LD k).2.length ≤ 4 ^ k
  | 0 => by
    refine ⟨?_, ?_⟩
    · simp only [LD, List.length_nil, pow_zero]; exact Nat.zero_le 1
    · simp only [LD, List.length_cons, List.length_nil, pow_zero, Nat.zero_add, Nat.le_refl]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := len_LD k
    have hn := four_pow_pos k
    rw [LD_succ_fst, LD_succ_snd, Nat.pow_succ]
    generalize (LD k).1 = L at *
    generalize (LD k).2 = D at *
    generalize 4 ^ k = n at *
    have hM : (Mof n L D).length ≤ 2 * n := by
      apply len_padd
      · rw [len_pscale, len_pshift]; omega
      · apply len_padd
        · have := len_pmul L L n n h1 h1 hn; omega
        · have := len_pmul D D n n h2 h2 hn; omega
    have hN : (Nof n L).length ≤ n + 1 := by
      apply len_padd
      · rw [len_pshift]; simp only [List.length_cons, List.length_nil]; omega
      · omega
    refine ⟨?_, ?_⟩
    · apply len_padd
      · rw [len_pscale, len_pshift]; omega
      · have := len_pmul _ _ _ _ hM hM (by omega); omega
    · rw [len_pscale]
      have hNN := len_pmul _ _ _ _ hN hN (by omega)
      have hDD := len_pmul D D n n h2 h2 hn
      have hS : (padd (pmul (Nof n L) (Nof n L)) (pscale (-1) (pmul D D))).length
          ≤ 2 * n + 1 := by
        apply len_padd
        · omega
        · rw [len_pscale]; omega
      have h3 := len_pmul _ _ _ _ h2 hS (by omega)
      have h4 := len_pmul _ _ _ _ hN h3 (by omega)
      unfold DDnext
      omega

/-! ## 5. `Φ_k` as an explicit integer polynomial -/

/-- The list of `Φ_k − X^{4ᵏ}`: `L_k − X·D_k`. -/
def PL (k : ℕ) : List ℤ := padd (LD k).1 (pscale (-1) (0 :: (LD k).2))

/-- The coefficient `c_{k,m}` of `X^m` in `Φ_k` (`m < 4ᵏ`). -/
def cf (k m : ℕ) : ℤ := coef (PL k) m

/-- The leading coefficient of `Φ_k` (equal to `1 − 4ᵏ`; only oddness is proved). -/
def lc (k : ℕ) : ℤ := 1 + coef (PL k) (4 ^ k)

theorem len_PL (k : ℕ) : (PL k).length ≤ 4 ^ k + 1 := by
  obtain ⟨h1, h2⟩ := len_LD k
  apply len_padd
  · omega
  · rw [len_pscale]; simp only [List.length_cons]; omega

section phi

variable {R : Type*} [CommRing R]

theorem Phi_eq_ev (x : R) (k : ℕ) : Phi x k = x ^ (4 ^ k) + ev x (PL k) := by
  obtain ⟨h1, h2⟩ := ev_LD x k
  unfold Phi PL
  rw [h1, h2, ev_padd, ev_pscale]
  simp only [ev, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring

/-- **`Φ_k = lc_k·X^{4ᵏ} + Σ_{m<4ᵏ} c_{k,m} X^m`.** -/
theorem Phi_split (x : R) (k : ℕ) :
    Phi x k = (lc k : R) * x ^ (4 ^ k) + fsum (fun m => (cf k m : R) * x ^ m) (4 ^ k) := by
  rw [Phi_eq_ev, ev_eq_fsum x (PL k) (4 ^ k + 1) (len_PL k), fsum_succ]
  unfold lc cf
  simp only [Int.cast_add, Int.cast_one]; ring

end phi

/-- **Constant term `Φ_k(0) = 1`** (`k ≥ 1`). -/
theorem cf_zero {k : ℕ} (hk : 1 ≤ k) : cf k 0 = 1 := by
  cases k with
  | zero => omega
  | succ k =>
    have h := Phi_eq_ev (0 : ℤ) (k + 1)
    obtain ⟨h1, _⟩ := ND_zero_pt (R := ℤ) k
    unfold Phi at h
    rw [h1, ev_zero_pt, zero_pow (Nat.ne_of_gt (four_pow_pos (k + 1)))] at h
    unfold cf
    simp only [Int.cast_id] at h
    omega

/-- The top coefficient of `Φ_{k+1} − X^{4^{k+1}}` is `−4·(…)`. -/
theorem coef_PL_top (k : ℕ) :
    coef (PL (k + 1)) (4 ^ (k + 1)) =
      -1 * (4 * coef (DDnext (4 ^ k) (LD k).1 (LD k).2) (4 ^ (k + 1) - 1)) := by
  obtain ⟨h1, _⟩ := len_LD (k + 1)
  have hn := four_pow_pos (k + 1)
  unfold PL
  rw [coef_padd, coef_of_len _ _ h1, coef_pscale]
  have e : 4 ^ (k + 1) = (4 ^ (k + 1) - 1) + 1 := by omega
  rw [e]
  simp only [coef]
  rw [← e, LD_succ_snd, coef_pscale, zero_add]

/-- **The leading coefficient of `Φ_k` is odd** (`k ≥ 1`). -/
theorem lc_odd {k : ℕ} (hk : 1 ≤ k) : lc k % 2 = 1 := by
  cases k with
  | zero => omega
  | succ k =>
    unfold lc
    rw [coef_PL_top]
    omega

/-! ## 6. Integrality -/

section integral

variable {R : Type*} [CommRing R]

/-- The relation `lc_k·x^{4ᵏ} = −Σ_{m<4ᵏ} c_{k,m} x^m` for a doubling orbit of period `k`. -/
theorem rel_x (xs : ℕ → R)
    (step : ∀ j, xs (j + 1) * (4 * xs j * (xs j ^ 2 - 1)) = (xs j ^ 2 + 1) ^ 2)
    {k : ℕ} (per : xs k = xs 0) :
    (lc k : R) * xs 0 ^ (4 ^ k) = -fsum (fun m => (cf k m : R) * xs 0 ^ m) (4 ^ k) := by
  have h := Phi_periodic xs step per
  rw [Phi_split] at h
  linear_combination h

/-- The coefficients `−c_{k,m}/lc_k ∈ Z₂ = ℤ_(2)[i]` of the monic form of `Φ_k`. -/
def cG {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : G2 := ⟨-cf k m, 0, lc k, lc_odd hk⟩

/-- **`x(P)` is integral over `Z₂`**: for a doubling orbit of period `k ≥ 1`,
`x^{4ᵏ} = Σ_{m<4ᵏ} (−c_{k,m}/lc_k)·x^m` with coefficients in `Z₂`. -/
theorem int_x (D : GaussInvData R) (xs : ℕ → R)
    (step : ∀ j, xs (j + 1) * (4 * xs j * (xs j ^ 2 - 1)) = (xs j ^ 2 + 1) ^ 2)
    {k : ℕ} (hk : 1 ≤ k) (per : xs k = xs 0) :
    xs 0 ^ (4 ^ k) = fsum (fun m => D.ev (cG hk m) * xs 0 ^ m) (4 ^ k) := by
  have hr := rel_x xs step per
  have hinv := D.inv_spec (lc k) (lc_odd hk)
  rw [fsum_congr (4 ^ k) (h := fun m => (D.inv (lc k) * -1) * ((cf k m : R) * xs 0 ^ m))
    (fun m _ => by simp only [GaussInvData.ev, cG, Int.cast_neg, Int.cast_zero]; ring),
    fsum_mul_left]
  linear_combination D.inv (lc k) * hr - xs 0 ^ (4 ^ k) * hinv

/-- Coefficients of the reversed polynomial: `e_0 = −lc`, `e_{j+1} = −c_{n'−j}`. -/
def revZ (l : ℤ) (c : ℕ → ℤ) (n' : ℕ) : ℕ → ℤ
  | 0 => -l
  | j + 1 => -c (n' - j)

/-- **Reversal.** If `l·x^N + Σ_{m<N} c_m x^m = 0` with `c_0 = 1` and `x·y = 1`, then `y` satisfies
the monic relation `y^N = Σ_{j<N} e_j y^j`. -/
theorem reverse_monic {x y : R} (hy : x * y = 1) (n' : ℕ) (l : ℤ) (c : ℕ → ℤ) (hc0 : c 0 = 1)
    (rel : (l : R) * x ^ (n' + 1) + fsum (fun m => (c m : R) * x ^ m) (n' + 1) = 0) :
    y ^ (n' + 1) = fsum (fun j => (revZ l c n' j : R) * y ^ j) (n' + 1) := by
  have hS : fsum (fun m => (c m : R) * x ^ m) (n' + 1) * y ^ (n' + 1)
      = fsum (fun m => (c m : R) * y ^ (n' + 1 - m)) (n' + 1) := by
    rw [mul_comm, ← fsum_mul_left]
    apply fsum_congr
    intro m hm
    have e1 : y ^ (n' + 1) = y ^ m * y ^ (n' + 1 - m) := by rw [← pow_add]; congr 1; omega
    have e2 : (x * y) ^ m = 1 := by rw [hy, one_pow]
    rw [e1]
    linear_combination ((c m : R) * y ^ (n' + 1 - m)) * e2
  rw [fsum_reflect (fun m => (c m : R) * y ^ (n' + 1 - m)), fsum_congr (n' + 1)
    (g := fun m => (c (n' + 1 - 1 - m) : R) * y ^ (n' + 1 - (n' + 1 - 1 - m)))
    (h := fun j => (c (n' - j) : R) * y ^ (j + 1))
    (fun j hj => by
      have e1 : n' + 1 - 1 - j = n' - j := by omega
      have e2 : n' + 1 - (n' - j) = j + 1 := by omega
      beta_reduce; rw [e1, e2]),
    fsum_succ (fun j => (c (n' - j) : R) * y ^ (j + 1)), Nat.sub_self, hc0,
    Int.cast_one, one_mul] at hS
  rw [fsum_shift, fsum_congr n' (h := fun j => (-1 : R) * ((c (n' - j) : R) * y ^ (j + 1)))
    (fun j _ => by simp only [revZ, Int.cast_neg]; ring), fsum_mul_left]
  simp only [revZ, Int.cast_neg, pow_zero]
  have e3 : (x * y) ^ (n' + 1) = 1 := by rw [hy, one_pow]
  linear_combination y ^ (n' + 1) * rel - hS - (l : R) * e3

/-- The monic reversed coefficients for `1/x`. -/
def ec (k : ℕ) : ℕ → ℤ := revZ (lc k) (cf k) (4 ^ k - 1)

/-- **`1/x(P)` is integral over `ℤ`**: for a doubling orbit of period `k ≥ 1` and `x_0·y = 1`,
`y^{4ᵏ} = Σ_{m<4ᵏ} e_m·y^m` with explicit integers `e_m = ec k m`. -/
theorem int_xinv (xs : ℕ → R)
    (step : ∀ j, xs (j + 1) * (4 * xs j * (xs j ^ 2 - 1)) = (xs j ^ 2 + 1) ^ 2)
    {k : ℕ} (hk : 1 ≤ k) (per : xs k = xs 0) {y : R} (hy : xs 0 * y = 1) :
    y ^ (4 ^ k) = fsum (fun m => (ec k m : R) * y ^ m) (4 ^ k) := by
  have hr := rel_x xs step per
  have e : 4 ^ k = (4 ^ k - 1) + 1 := by have := four_pow_pos k; omega
  unfold ec
  rw [e] at hr ⊢
  exact reverse_monic hy (4 ^ k - 1) (lc k) (cf k) (cf_zero hk) (by linear_combination hr)

/-- `b_{m−1}` (with `b_{−1} = 0`). -/
def bprev {A : Type*} [Zero A] (b : ℕ → A) : ℕ → A
  | 0 => 0
  | m + 1 => b m

/-- **Single-generator closure.** If `g^d = Σ_{m<d} a_m g^m`, then multiplication by `g` maps
the span of `1, g, …, g^{d−1}` to itself:
`g·Σ b_m g^m = Σ (b_{m−1} + b_{d−1} a_m) g^m`. -/
theorem span_mul_gen {g : R} {d : ℕ} (a b : ℕ → R)
    (hrel : g ^ d = fsum (fun m => a m * g ^ m) d) :
    g * fsum (fun m => b m * g ^ m) d =
      fsum (fun m => (bprev b m + b (d - 1) * a m) * g ^ m) d := by
  cases d with
  | zero => simp only [fsum, mul_zero]
  | succ d =>
    rw [Nat.add_sub_cancel]
    rw [fsum_congr (d + 1) (g := fun m => (bprev b m + b d * a m) * g ^ m)
      (h := fun m => bprev b m * g ^ m + b d * (a m * g ^ m))
      (fun m _ => by ring), fsum_add, fsum_mul_left, ← hrel,
      fsum_shift (fun m => bprev b m * g ^ m) d, fsum_succ (fun m => b m * g ^ m) d]
    simp only [bprev, zero_mul, zero_add]
    rw [fsum_congr d (g := fun m => b m * g ^ (m + 1)) (h := fun m => g * (b m * g ^ m))
      (fun m _ => by ring), fsum_mul_left]
    ring

/-- `Z₂`-version of `bprev`. -/
def bprevG (β : ℕ → G2) : ℕ → G2
  | 0 => G2.ofInt 0
  | m + 1 => β m

/-- **Single-generator closure over `Z₂`**: the new coefficients
`b_{m−1} + b_{d−1}·a_m` are again in `Z₂`. -/
theorem span_mul_gen_Z2 (D : GaussInvData R) {g : R} {d : ℕ} (α β : ℕ → G2)
    (hrel : g ^ d = fsum (fun m => D.ev (α m) * g ^ m) d) :
    g * fsum (fun m => D.ev (β m) * g ^ m) d =
      fsum (fun m => D.ev (G2.add (bprevG β m) (G2.mul (β (d - 1)) (α m))) * g ^ m) d := by
  rw [span_mul_gen (fun m => D.ev (α m)) (fun m => D.ev (β m)) hrel]
  apply fsum_congr
  intro m _
  rw [D.ev_add, D.ev_mul]
  cases m with
  | zero => simp only [bprev, bprevG, D.ev_ofInt, Int.cast_zero]
  | succ m => simp only [bprev, bprevG]

end integral

end TDLean.Millennium.LemniscateIntegral

/-- info: 'TDLean.Millennium.LemniscateIntegral.orbit_ND' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.orbit_ND
/-- info: 'TDLean.Millennium.LemniscateIntegral.Phi_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.Phi_periodic
/-- info: 'TDLean.Millennium.LemniscateIntegral.Phi_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.Phi_split
/-- info: 'TDLean.Millennium.LemniscateIntegral.cf_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.cf_zero
/-- info: 'TDLean.Millennium.LemniscateIntegral.lc_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.lc_odd
/-- info: 'TDLean.Millennium.LemniscateIntegral.rel_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.rel_x
/-- info: 'TDLean.Millennium.LemniscateIntegral.int_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.int_x
/-- info: 'TDLean.Millennium.LemniscateIntegral.reverse_monic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.reverse_monic
/-- info: 'TDLean.Millennium.LemniscateIntegral.int_xinv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.int_xinv
/-- info: 'TDLean.Millennium.LemniscateIntegral.span_mul_gen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.span_mul_gen
/-- info: 'TDLean.Millennium.LemniscateIntegral.span_mul_gen_Z2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.span_mul_gen_Z2
/-- info: 'TDLean.Millennium.LemniscateIntegral.len_LD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.len_LD
/-- info: 'TDLean.Millennium.LemniscateIntegral.ev_LD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.ev_LD
