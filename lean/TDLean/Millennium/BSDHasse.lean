import TDLean.Millennium.BSD
import TDLean.PureReal.PHasse
import TDLean.Factor.EuclidBridge
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod

/-!
# Hasse's bound for the coefficients `a_p` of `BSD.L`

**`ap_sq_le`**: for every integral Weierstrass model `W` and every prime `p ∤ Δ(W)`,
`a_p(W)² ≤ 4p`, i.e. `|a_p| ≤ 2√p`. This is the first theorem about the L-function of
`Millennium/BSD.lean`. It is what makes `L(E, s)` converge absolutely on `Re s > 3/2`.

The proof does not redo Hasse. It bridges to the axiom-free `PureReal.Hasse.hasse` (Manin's proof,
H498), which covers short curves `y² = x³ + ax + b` over odd primes:

1. `ptN_eq`: PureReal's literal count of pairs `(x, y) < p` with `y² ≡ x³ + ax + b (mod p)` is
   the count over `ZMod p × ZMod p` (`shortCount`), plus the point at infinity.
2. `pointCount_eq_short`: for `p ≥ 5` the substitution
   `X = 36x + 3b₂`, `Y = 108(2y + a₁x + a₃)` is a bijection of `ZMod p × ZMod p` taking the
   points of `W` mod `p` to those of `Y² = X³ + AX + B`, `A = −27c₄`, `B = −54c₆`. It rests on the
   identity `Y² − (X³ + AX + B) = 6⁶·(y² + a₁xy + a₃y − x³ − a₂x² − a₄x − a₆)` (`short_identity`).
3. `short_disc`: `4A³ + 27B² = −2⁸3¹²·Δ`, from `1728Δ = c₄³ − c₆²`, so `p ∤ Δ` gives
   `p ∤ 4A³ + 27B²` for `p ≥ 5`.
4. `p = 2, 3`: every Weierstrass equation over `𝔽₂`, `𝔽₃`, singular or not, satisfies the bound;
   checked over all `2⁵` resp. `3⁵` coefficient tuples by `decide` (`small_two`, `small_three`).

Classical tier (mathlib's `ZMod`, finsets). The PureReal theorem it uses is axiom-free.
-/

namespace TDLean.Millennium.BSD

open WeierstrassCurve Finset

/-! ## 1. PureReal's count is the `ZMod p` count -/

section Count

variable (p : ℕ) [NeZero p]

set_option linter.unusedSectionVars false

/-- `y² = x³ + Ax + B` over `ZMod p`. -/
def ShortEq (A B : ZMod p) (xy : ZMod p × ZMod p) : Prop := xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B

instance (A B : ZMod p) : DecidablePred (ShortEq p A B) := fun _ => by
  unfold ShortEq; infer_instance

/-- Affine points of the short curve over `ZMod p`. -/
def shortCount (A B : ZMod p) : ℕ := (univ.filter (ShortEq p A B)).card

theorem sum_zmod_eq_range {M : Type*} [AddCommMonoid M] (f : ZMod p → M) :
    ∑ x : ZMod p, f x = ∑ i ∈ range p, f (i : ZMod p) := by
  refine Finset.sum_nbij' (fun x => x.val) (fun i => (i : ZMod p)) ?_ ?_ ?_ ?_ ?_
  · intro x _; simpa using ZMod.val_lt x
  · intro i _; simp
  · intro x _; simp
  · intro i hi; simpa using ZMod.val_cast_of_lt (Finset.mem_range.mp hi)
  · intro x _; simp

theorem countY_eq (a b x m : ℕ) :
    PureReal.Hasse.countY p a b x m =
      ∑ y ∈ range m, if PureReal.Hasse.onCurve p a b x y = true then 1 else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    show PureReal.Hasse.countY p a b x m + cond (PureReal.Hasse.onCurve p a b x m) 1 0 = _
    cases PureReal.Hasse.onCurve p a b x m <;> rfl

theorem countXY_eq (a b m : ℕ) :
    PureReal.Hasse.countXY p a b m = ∑ x ∈ range m, PureReal.Hasse.countY p a b x p := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem onCurve_iff (a b x y : ℕ) :
    PureReal.Hasse.onCurve p a b x y = true ↔
      ShortEq p (a : ZMod p) (b : ZMod p) ((x : ZMod p), (y : ZMod p)) := by
  unfold PureReal.Hasse.onCurve ShortEq
  rw [show ∀ m n : ℕ, Nat.beq m n = true ↔ m = n from
    fun m n => ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl m⟩, ← ZMod.natCast_eq_natCast_iff']
  push_cast
  ring_nf

/-- **PureReal's point count is the `ZMod p` count**: `ptN p a b = #{y² = x³ + ax + b} + 1`. -/
theorem ptN_eq (a b : ℕ) :
    PureReal.Hasse.ptN p a b = shortCount p (a : ZMod p) (b : ZMod p) + 1 := by
  unfold PureReal.Hasse.ptN PureReal.Hasse.affN shortCount
  congr 1
  rw [Finset.card_filter, Fintype.sum_prod_type, sum_zmod_eq_range, countXY_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [countY_eq, sum_zmod_eq_range]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [onCurve_iff]

end Count

/-! ## 2. A general model is a short curve, for `p ≥ 5` -/

/-- The change of variables to short form, as an identity in any commutative ring. -/
theorem short_identity {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : R) :
    (108 * (2 * y + W.a₁ * x + W.a₃)) ^ 2 -
        ((36 * x + 3 * W.b₂) ^ 3 + (-27 * W.c₄) * (36 * x + 3 * W.b₂) + (-54 * W.c₆)) =
      46656 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by
  simp only [b₂, b₄, b₆, c₄, c₆]; ring

/-- The discriminant of the short form: `4A³ + 27B² = −2⁸3¹² Δ`. -/
theorem short_disc {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    4 * (-27 * W.c₄) ^ 3 + 27 * (-54 * W.c₆) ^ 2 = -(78732 * 1728) * W.Δ := by
  linear_combination (78732 : R) * W.c_relation

section Five

variable {p : ℕ} [hp : Fact p.Prime]
include hp

/-- A natural number whose prime factors are 2 and 3 is a unit mod a prime `p ≥ 5`. -/
theorem smooth_ne_zero (h5 : 5 ≤ p) (i j : ℕ) : ((2 ^ i * 3 ^ j : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  rcases (Nat.Prime.dvd_mul hp.out).mp hd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow h)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp (hp.out.dvd_of_dvd_pow h)
    omega

theorem c36 (h5 : 5 ≤ p) : (36 : ZMod p) ≠ 0 := by
  have := smooth_ne_zero h5 2 2; push_cast at this; norm_num at this; exact this
theorem c216 (h5 : 5 ≤ p) : (216 : ZMod p) ≠ 0 := by
  have := smooth_ne_zero h5 3 3; push_cast at this; norm_num at this; exact this
theorem c46656 (h5 : 5 ≤ p) : (46656 : ZMod p) ≠ 0 := by
  have := smooth_ne_zero h5 6 6; push_cast at this; norm_num at this; exact this
theorem cDisc (h5 : 5 ≤ p) : (-(78732 * 1728) : ZMod p) ≠ 0 := by
  have := smooth_ne_zero h5 8 12; push_cast at this; norm_num at this
  exact neg_ne_zero.mpr (by norm_num; exact this)

/-- The substitution `(x, y) ↦ (36x + 3b₂, 108(2y + a₁x + a₃))` mod `p`. -/
def toShort (W : WeierstrassCurve ℤ) (p : ℕ) (xy : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (36 * xy.1 + 3 * (W.b₂ : ZMod p), 108 * (2 * xy.2 + (W.a₁ : ZMod p) * xy.1 + (W.a₃ : ZMod p)))

theorem toShort_injective (W : WeierstrassCurve ℤ) (h5 : 5 ≤ p) :
    Function.Injective (toShort W p) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [toShort, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hx : x = x' := mul_left_cancel₀ (c36 h5) (add_right_cancel h1)
  subst hx
  have : (216 : ZMod p) * y = 216 * y' := by linear_combination h2
  rw [mul_left_cancel₀ (c216 h5) this]

/-- The short coefficients `A = −27c₄`, `B = −54c₆` mod `p`. -/
def shortA (W : WeierstrassCurve ℤ) (p : ℕ) : ZMod p := ((-27 * W.c₄ : ℤ) : ZMod p)
def shortB (W : WeierstrassCurve ℤ) (p : ℕ) : ZMod p := ((-54 * W.c₆ : ℤ) : ZMod p)

theorem eqn_iff_short (W : WeierstrassCurve ℤ) (h5 : 5 ≤ p) (xy : ZMod p × ZMod p) :
    EqnModP W p xy ↔ ShortEq p (shortA W p) (shortB W p) (toShort W p xy) := by
  obtain ⟨x, y⟩ := xy
  have hid := short_identity (W.map (Int.castRingHom (ZMod p))) x y
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_b₂, map_c₄, map_c₆,
    eq_intCast] at hid
  unfold EqnModP ShortEq toShort shortA shortB
  push_cast
  constructor
  · intro h; rw [← sub_eq_zero, hid, sub_eq_zero.mpr h, mul_zero]
  · intro h
    rw [← sub_eq_zero, hid] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (c46656 h5))

/-- **For `p ≥ 5` the model and its short form have the same number of points mod `p`.** -/
theorem pointCount_eq_short (W : WeierstrassCurve ℤ) (h5 : 5 ≤ p) :
    pointCount W p = shortCount p (shortA W p) (shortB W p) + 1 := by
  unfold pointCount shortCount
  congr 1
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr
    ((Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (toShort_injective W h5))).subtypeEquiv
      (eqn_iff_short W h5))

/-- `p ∤ Δ` gives `p ∤ 4a³ + 27b²` for the short form, read in `ℕ` through `ZMod.val`. -/
theorem short_good (W : WeierstrassCurve ℤ) (h5 : 5 ≤ p) (hgood : ¬ (p : ℤ) ∣ W.Δ) :
    ¬ p ∣ 4 * (shortA W p).val * (shortA W p).val * (shortA W p).val +
      27 * (shortB W p).val * (shortB W p).val := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id]
  have hd := short_disc (W.map (Int.castRingHom (ZMod p)))
  simp only [map_c₄, map_c₆, map_Δ, eq_intCast] at hd
  unfold shortA shortB
  push_cast
  intro h0
  have : (-(78732 * 1728) : ZMod p) * (W.Δ : ZMod p) = 0 := by rw [← hd]; linear_combination h0
  exact hgood ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    ((mul_eq_zero.mp this).resolve_left (cDisc h5)))

end Five

/-! ## 3. Small primes -/

/-- The count from reduced coefficients. -/
def cntZ (p : ℕ) [NeZero p] (a₁ a₂ a₃ a₄ a₆ : ZMod p) : ℕ :=
  (univ.filter fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 + a₁ * xy.1 * xy.2 + a₃ * xy.2 = xy.1 ^ 3 + a₂ * xy.1 ^ 2 + a₄ * xy.1 + a₆).card + 1

theorem pointCount_eq_cntZ (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] :
    pointCount W p = cntZ p W.a₁ W.a₂ W.a₃ W.a₄ W.a₆ := rfl

/-- Every Weierstrass equation over `𝔽₂` satisfies Hasse's bound. -/
theorem small_two : ∀ a₁ a₂ a₃ a₄ a₆ : ZMod 2,
    ((2 : ℤ) + 1 - cntZ 2 a₁ a₂ a₃ a₄ a₆) ^ 2 ≤ 4 * 2 := by decide

/-- Every Weierstrass equation over `𝔽₃` satisfies Hasse's bound. -/
theorem small_three : ∀ a₁ a₂ a₃ a₄ a₆ : ZMod 3,
    ((3 : ℤ) + 1 - cntZ 3 a₁ a₂ a₃ a₄ a₆) ^ 2 ≤ 4 * 3 := by decide

/-! ## 4. The bound -/

theorem dist_sq_cast (m n : ℕ) :
    ((PureReal.Hasse.dist m n * PureReal.Hasse.dist m n : ℕ) : ℤ) = ((n : ℤ) - m) ^ 2 := by
  unfold PureReal.Hasse.dist
  rcases le_total m n with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add]; push_cast [Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero]; push_cast [Nat.cast_sub h]; ring

/-- **Hasse's bound for `BSD.ap`**: at every prime `p` of good reduction, `a_p² ≤ 4p`. -/
theorem ap_sq_le (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] (hp : p.Prime)
    (hgood : ¬ (p : ℤ) ∣ W.Δ) : ap W p ^ 2 ≤ 4 * p := by
  haveI : Fact p.Prime := ⟨hp⟩
  rcases lt_or_ge p 5 with h5 | h5
  · have h2 := hp.two_le
    interval_cases p
    · exact small_two _ _ _ _ _
    · exact small_three _ _ _ _ _
    · exact absurd hp (by decide)
  · have hodd : p ≠ 2 := by omega
    have H := PureReal.Hasse.hasse p (shortA W p).val (shortB W p).val
      ((TDLean.Factor.EuclidLoop.isPrime_iff p).mpr hp) hodd (short_good W h5 hgood)
    unfold PureReal.Hasse.HasseAt at H
    have hcnt : PureReal.Hasse.ptN p (shortA W p).val (shortB W p).val = pointCount W p := by
      rw [ptN_eq, pointCount_eq_short W h5]
      simp only [ZMod.natCast_val, ZMod.cast_id', id]
    rw [hcnt] at H
    have := dist_sq_cast (pointCount W p) (p + 1)
    unfold ap
    have H' : ((PureReal.Hasse.dist (pointCount W p) (p + 1) *
        PureReal.Hasse.dist (pointCount W p) (p + 1) : ℕ) : ℤ) ≤ ((4 * p : ℕ) : ℤ) :=
      Nat.cast_le.mpr H
    rw [this] at H'
    push_cast at H'
    linarith

/-- 11a1 at its bad prime 11 also satisfies the bound (`a₁₁ = 1`); instances, not a theorem
about bad primes. -/
example : ap W11 11 ^ 2 ≤ 4 * 11 := by rw [ap11_11]; norm_num

end TDLean.Millennium.BSD
