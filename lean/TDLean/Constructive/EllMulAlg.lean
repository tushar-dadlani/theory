import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# CM multiplication on `y² = x³ − x`: the x-only algebraic layer (M1 of the `R_β` plan)

`docs/placeat2_scoping.md` §5.4 (R). Over **any** commutative ring `R` with a chosen `i` (no `i² = −1`
is needed for the definitions), x-coordinates are handled **homogeneously** as pairs `(N, D)`
(`x = N/D`), so nothing is divided and no apartness is needed:

* `emDbl (N, D) = ((N² + D²)², 4ND(N² − D²))`   (`[2]`, `x(2P) = (x² + 1)²/(4x(x² − 1))`);
* `emI (N, D) = (−N, D)`                          (`[i]`, `(x, y) ↦ (−x, iy)`);
* `em1i i (N, D) = (N² − D², 2i·ND)`              (`[1+i]`, `x((1+i)P) = (x² − 1)/(2ix)`);
* `emDA P Q M = ((N_PN_Q + D_PD_Q)²·D_M, (D_PN_Q − N_PD_Q)²·N_M)` (**differential addition**: for
  `M = P − Q`, `x(P+Q)·x(P−Q) = (x_Px_Q + 1)²/(x_P − x_Q)²`, the x-only addition law of `y² = x³ − x`).

**Multiplication by `β = a + bi`** (`a, b : ℕ`) is the ladder `emMul i P a b`:
* `b = 0`: `emN P n` (`[n]`, `[1]`, `[2]`, then `[n+3] = [n+2] ⊕ [1]` with difference `[n+1]`);
* `b ≥ 1`: the column `emC i P b a`, started at `a = 0` by `[i]∘[b]` and at `a = 1` by `emH i P b`
  (`[1 + bi]`: `[1]`, `[1+i]`, then `[1+(k+2)i] = [1+(k+1)i] ⊕ [i]` with difference `[1+ki]`), and
  continued by `[(a+2) + bi] = [(a+1) + bi] ⊕ [1]` with difference `[a + bi]`.

The analytic compatibility (route C's `X(βz)` is a multiple of `emMul i (X z) a b`) is
`Millennium/HeckeC3CxMul.lean`; it gives `x([β]P) = Φ_β(x)/Ψ_β(x)` with `(Φ_β, Ψ_β) = emMul i (x, 1) a b`.

## Results

* **Homogeneity** (`emN_sc`, `emH_sc`, `emC_sc`, **`emMul_sc`**): `emMul i (c·P) a b = c^{dMul a b}·emMul i P a b`
  with an explicit degree `dMul a b` (`emDeg`). Hence `emMul i (x·d, d) a b = d^{dMul a b}·emMul i (x, 1) a b`
  (`emMul_dehom`), which is how the value form `x([β]P) = Φ_β(x, 1)/Ψ_β(x, 1)` is read off.
* **Polynomiality over `ℤ[i]`** (`emMul_map`): every ring homomorphism `f : R →+* S` commutes with the
  ladder, `f(emMul i P a b) = emMul (f i) (f P) a b`. So `Φ_β, Ψ_β` are polynomials with coefficients in
  `ℤ[i]` (instantiate at `ℤ[i][X]`); the definition is uniform in the ring.
* **Addition law** is built in (`emC_succ_succ`, `emN_succ_succ_succ`, `emH_succ_succ`): `[β + 1]`, `[β + i]` are
  given by `emDA` from `[β]`, `[β − 1]`, resp. `[β − i]`.

Multiplicativity `[βγ] = [β]∘[γ]` is **not** stated as a polynomial identity (it only holds projectively, i.e.
up to a scalar, and proving it algebraically needs the group law); it holds **at every value** where it is
needed, by the analytic compatibility (`HeckeC3CxMul.xmul_comp`), which is what the torsor transport uses.

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false
set_option linter.unnecessarySeqFocus false

namespace TDLean.EllMul

variable {R : Type*} [CommRing R]

/-! ## 1. The four x-only operations -/

/-- **`[2]`** homogeneously: `((N² + D²)², 4ND(N² − D²))`. -/
def emDbl (P : R × R) : R × R :=
  ((P.1 ^ 2 + P.2 ^ 2) ^ 2, 4 * P.1 * P.2 * (P.1 ^ 2 - P.2 ^ 2))

/-- **`[i]`**: `x ↦ −x`. -/
def emI (P : R × R) : R × R := (-P.1, P.2)

/-- **`[1+i]`**: `x ↦ (x² − 1)/(2ix)`. -/
def em1i (i : R) (P : R × R) : R × R := (P.1 ^ 2 - P.2 ^ 2, 2 * i * P.1 * P.2)

/-- **Differential addition**: `x(P + Q)` from `x(P)`, `x(Q)` and `x(M)`, `M = P − Q`. -/
def emDA (P Q M : R × R) : R × R :=
  ((P.1 * Q.1 + P.2 * Q.2) ^ 2 * M.2, (P.2 * Q.1 - P.1 * Q.2) ^ 2 * M.1)

/-- Scalar multiple of a pair. -/
def emSc (c : R) (P : R × R) : R × R := (c * P.1, c * P.2)

/-! ## 2. The ladder -/

/-- **`[n]`**: `[0] = (1, 0)` (unused), `[1]`, `[2] = emDbl`, `[n+3] = emDA [n+2] [1] [n+1]`. -/
def emN (P : R × R) : ℕ → R × R
  | 0 => (1, 0)
  | 1 => P
  | 2 => emDbl P
  | n + 3 => emDA (emN P (n + 2)) P (emN P (n + 1))

/-- **`[1 + bi]`**: `[1]`, `[1+i] = em1i`, `[1+(k+2)i] = emDA [1+(k+1)i] [i] [1+ki]`. -/
def emH (i : R) (P : R × R) : ℕ → R × R
  | 0 => P
  | 1 => em1i i P
  | k + 2 => emDA (emH i P (k + 1)) (emI P) (emH i P k)

/-- **`[a + bi]` along the column `b`** (`b ≥ 1`): `[bi] = [i]∘[b]`, `[1+bi] = emH`,
`[(a+2)+bi] = emDA [(a+1)+bi] [1] [a+bi]`. -/
def emC (i : R) (P : R × R) (b : ℕ) : ℕ → R × R
  | 0 => emI (emN P b)
  | 1 => emH i P b
  | a + 2 => emDA (emC i P b (a + 1)) P (emC i P b a)

/-- **`[a + bi]`** for `a, b : ℕ`. -/
def emMul (i : R) (P : R × R) (a : ℕ) : ℕ → R × R
  | 0 => emN P a
  | b + 1 => emC i P (b + 1) a

theorem emN_succ_succ_succ (P : R × R) (n : ℕ) :
    emN P (n + 3) = emDA (emN P (n + 2)) P (emN P (n + 1)) := rfl

theorem emH_succ_succ (i : R) (P : R × R) (k : ℕ) :
    emH i P (k + 2) = emDA (emH i P (k + 1)) (emI P) (emH i P k) := rfl

theorem emC_succ_succ (i : R) (P : R × R) (b a : ℕ) :
    emC i P b (a + 2) = emDA (emC i P b (a + 1)) P (emC i P b a) := rfl

/-! ## 3. Degrees and homogeneity -/

/-- Degree of `[n]`. -/
def dN : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | n + 3 => 2 * dN (n + 2) + 2 + dN (n + 1)

/-- Degree of `[1 + bi]`. -/
def dH : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k + 2 => 2 * dH (k + 1) + 2 + dH k

/-- Degree along the column `b`. -/
def dC (b : ℕ) : ℕ → ℕ
  | 0 => dN b
  | 1 => dH b
  | a + 2 => 2 * dC b (a + 1) + 2 + dC b a

/-- **Degree of `[a + bi]`**. -/
def dMul (a : ℕ) : ℕ → ℕ
  | 0 => dN a
  | b + 1 => dC (b + 1) a

theorem emDbl_sc (c : R) (P : R × R) : emDbl (emSc c P) = emSc (c ^ 4) (emDbl P) := by
  unfold emDbl emSc; ext <;> simp only <;> ring

theorem emI_sc (c : R) (P : R × R) : emI (emSc c P) = emSc c (emI P) := by
  unfold emI emSc; ext <;> simp only <;> ring

theorem em1i_sc (i c : R) (P : R × R) : em1i i (emSc c P) = emSc (c ^ 2) (em1i i P) := by
  unfold em1i emSc; ext <;> simp only <;> ring

theorem emDA_sc (c₁ c₂ c₃ : R) (P Q M : R × R) :
    emDA (emSc c₁ P) (emSc c₂ Q) (emSc c₃ M) = emSc (c₁ ^ 2 * c₂ ^ 2 * c₃) (emDA P Q M) := by
  unfold emDA emSc; ext <;> simp only <;> ring

theorem emSc_eq {c d : R} (h : c = d) (P : R × R) : emSc c P = emSc d P := by rw [h]

theorem emSc_one (P : R × R) : emSc 1 P = P := by
  unfold emSc; ext <;> simp only <;> ring

theorem pw_step (c : R) (m n : ℕ) : (c ^ m) ^ 2 * c ^ 2 * c ^ n = c ^ (2 * m + 2 + n) := by ring

/-- **Homogeneity of `[n]`.** -/
theorem emN_sc (c : R) (P : R × R) : ∀ n, n ≠ 0 → emN (emSc c P) n = emSc (c ^ dN n) (emN P n)
  | 0, h => absurd rfl h
  | 1, _ => by simp only [emN, dN, pow_one]
  | 2, _ => by simp only [emN, dN]; exact emDbl_sc c P
  | n + 3, _ => by
    rw [emN_succ_succ_succ, emN_succ_succ_succ, emN_sc c P (n + 2) (by omega),
      emN_sc c P (n + 1) (by omega)]
    conv_lhs => rw [show emSc c P = emSc c P from rfl]
    rw [emDA_sc, show dN (n + 3) = 2 * dN (n + 2) + 2 + dN (n + 1) from rfl, pw_step]

/-- **Homogeneity of `[1 + bi]`.** -/
theorem emH_sc (i c : R) (P : R × R) : ∀ k, emH i (emSc c P) k = emSc (c ^ dH k) (emH i P k)
  | 0 => by simp only [emH, dH, pow_one]
  | 1 => by simp only [emH, dH]; exact em1i_sc i c P
  | k + 2 => by
    rw [emH_succ_succ, emH_succ_succ, emH_sc i c P (k + 1), emH_sc i c P k, emI_sc, emDA_sc,
      show dH (k + 2) = 2 * dH (k + 1) + 2 + dH k from rfl, pw_step]

/-- **Homogeneity along a column** (`b ≥ 1`). -/
theorem emC_sc (i c : R) (P : R × R) (b : ℕ) (hb : b ≠ 0) :
    ∀ a, emC i (emSc c P) b a = emSc (c ^ dC b a) (emC i P b a)
  | 0 => by simp only [emC, dC]; rw [emN_sc c P b hb, emI_sc]
  | 1 => by simp only [emC, dC]; exact emH_sc i c P b
  | a + 2 => by
    rw [emC_succ_succ, emC_succ_succ, emC_sc i c P b hb (a + 1), emC_sc i c P b hb a, emDA_sc,
      show dC b (a + 2) = 2 * dC b (a + 1) + 2 + dC b a from rfl, pw_step]

/-- **Homogeneity of `[a + bi]`** (`(a, b) ≠ (0, 0)`). -/
theorem emMul_sc (i c : R) (P : R × R) (a b : ℕ) (hab : a ≠ 0 ∨ b ≠ 0) :
    emMul i (emSc c P) a b = emSc (c ^ dMul a b) (emMul i P a b) := by
  cases b with
  | zero =>
    have ha : a ≠ 0 := by
      rcases hab with h | h
      · exact h
      · exact absurd rfl h
    exact emN_sc c P a ha
  | succ b => exact emC_sc i c P (b + 1) (Nat.succ_ne_zero b) a

/-- **Dehomogenisation**: `emMul i (x·d, d) = d^{deg}·emMul i (x, 1)`. -/
theorem emMul_dehom (i x d : R) (a b : ℕ) (hab : a ≠ 0 ∨ b ≠ 0) :
    emMul i (x * d, d) a b = emSc (d ^ dMul a b) (emMul i (x, 1) a b) := by
  have e : ((x * d, d) : R × R) = emSc d (x, 1) := by
    unfold emSc; ext <;> simp only <;> ring
  rw [e, emMul_sc i d (x, 1) a b hab]

/-! ## 4. Polynomiality: functoriality in the ring -/

section map

variable {S : Type*} [CommRing S] (f : R →+* S)

/-- `f` applied to both coordinates. -/
def emMap (P : R × R) : S × S := (f P.1, f P.2)

theorem f_sub (a b : R) : f (a - b) = f a - f b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, f.map_add, f.map_neg]

theorem f_four : f 4 = 4 := by
  rw [show (4 : R) = 1 + 1 + 1 + 1 by ring, show (4 : S) = 1 + 1 + 1 + 1 by ring]
  simp only [f.map_add, f.map_one]

theorem f_two : f 2 = 2 := by
  rw [show (2 : R) = 1 + 1 by ring, show (2 : S) = 1 + 1 by ring]
  simp only [f.map_add, f.map_one]

theorem emDbl_map (P : R × R) : emMap f (emDbl P) = emDbl (emMap f P) := by
  unfold emMap emDbl
  ext <;> simp only [f.map_mul, f.map_add, f.map_pow, f_sub, f_four]

theorem emI_map (P : R × R) : emMap f (emI P) = emI (emMap f P) := by
  unfold emMap emI
  ext <;> simp only [f.map_neg]

theorem em1i_map (i : R) (P : R × R) : emMap f (em1i i P) = em1i (f i) (emMap f P) := by
  unfold emMap em1i
  ext <;> simp only [f.map_mul, f.map_pow, f_sub, f_two]

theorem emDA_map (P Q M : R × R) : emMap f (emDA P Q M) = emDA (emMap f P) (emMap f Q) (emMap f M) := by
  unfold emMap emDA
  ext <;> simp only [f.map_mul, f.map_add, f.map_pow, f_sub]

theorem emN_map (P : R × R) : ∀ n, emMap f (emN P n) = emN (emMap f P) n
  | 0 => by unfold emMap; simp only [emN, f.map_one, f.map_zero]
  | 1 => rfl
  | 2 => emDbl_map f P
  | n + 3 => by
    rw [emN_succ_succ_succ, emN_succ_succ_succ, emDA_map, emN_map P (n + 2), emN_map P (n + 1)]

theorem emH_map (i : R) (P : R × R) : ∀ k, emMap f (emH i P k) = emH (f i) (emMap f P) k
  | 0 => rfl
  | 1 => em1i_map f i P
  | k + 2 => by
    rw [emH_succ_succ, emH_succ_succ, emDA_map, emH_map i P (k + 1), emH_map i P k, emI_map]

theorem emC_map (i : R) (P : R × R) (b : ℕ) : ∀ a, emMap f (emC i P b a) = emC (f i) (emMap f P) b a
  | 0 => by simp only [emC]; rw [emI_map, emN_map]
  | 1 => emH_map f i P b
  | a + 2 => by
    rw [emC_succ_succ, emC_succ_succ, emDA_map, emC_map i P b (a + 1), emC_map i P b a]

/-- **`Φ_β, Ψ_β` are polynomials over `ℤ[i]`**: ring homomorphisms commute with the ladder. -/
theorem emMul_map (i : R) (P : R × R) (a b : ℕ) :
    emMap f (emMul i P a b) = emMul (f i) (emMap f P) a b := by
  cases b with
  | zero => exact emN_map f P a
  | succ b => exact emC_map f i P (b + 1) a

end map

/-! ## Axiom guards -/

/-- info: 'TDLean.EllMul.emMul_sc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms emMul_sc

/-- info: 'TDLean.EllMul.emMul_dehom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms emMul_dehom

/-- info: 'TDLean.EllMul.emMul_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms emMul_map

end TDLean.EllMul
