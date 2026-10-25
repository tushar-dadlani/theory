/-
  TDLean.Constructive.CxOpen -- **W380: open problems, stated** (with what is proved about each).

  Constructive statements in the form of `Cx.RiemannHypothesis` (apartness with a rate, so a proof would
  carry information), next to the results of the ladder that bear on them.

  *Analytic, ζ side*
  * **`Cx.ZeroFreeHalfPlane σ₀`**: `(s−1)ζ(s)` is apart from `0` on `Re s ≥ σ₀ + 1/(m+1)`. Open for every
    `σ₀ < 1`. Proved here: monotone in `σ₀` (`Cx.zfhp_mono`); **RH gives `σ₀ = 1/2`** (`Cx.rh_zfhp`);
    **false for every `σ₀ < 1/2`** (`Cx.no_zfhp_below_half`, from the certified zero at `1/2 + 14.13i`).
    What is proved instead is a region shrinking towards `Re s = 1` (`Cx.zero_free_unc`, `Cx.uReg`).
  * **`Cx.PNTPowerSaving θ`**: `ψ(X) = X + O(X^θ)`. Open for every `θ < 1` (classically equivalent to a
    zero-free half-plane `Re s > θ`; RH ⇔ every `θ > 1/2`). Proved instead: `X·exp(−c√log X)` (`Cx.psi_sqrt`).
  * **`Cx.MertensHalf`**: `M(x) = O(x^{1/2+ε})` for every `ε`, classically equivalent to RH. Proved: no
    Mertens bound with exponent below `1/2` (`Cx.no_mertens_below_half`), the bound `x·exp(−c√log x)`
    (`Cx.mertens_sqrt`), and "Mertens bound ⇒ zero-free" (`Cx.mertens_zeta_low`).
  * **`Cx.Lindelof`**: `|ζ(1/2 + it)| ≤ C_ε (|t| + 2)^ε` for every `ε`. Open (RH implies it).

  *Primes*
  * **`Cx.TwinPrimes`**, **`Cx.Goldbach`**, **`Cx.Legendre`**, **`Cx.LandauSquares`** (`n² + 1` prime
    infinitely often): all open; finite instances checked by the kernel (`Cx.goldbach_upto`,
    `Cx.legendre_upto`, `Cx.twin_upto`, `Cx.squares_upto`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPiLi
import TDLean.Constructive.CxMertensHalf
import TDLean.Constructive.CxRH

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Zero-free half-planes -/

/-- **A zero-free half-plane `Re s > σ₀`** (constructive form): on `Re s > 0`, if `Re s ≥ σ₀ + 1/(m+1)`
  then `(s−1)ζ(s)` is apart from `0`. **Open for every `σ₀ < 1`.** -/
def ZeroFreeHalfPlane (σ0 : R) : Prop :=
  ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
    R.Le (σ0 + R.ofQ (invSucc m)) s.re → ∃ k, R.Le (R.ofQ (invSucc k)) (norm (zeta1 j S s hs hS))

/-- **The uniform form**: for each margin `1/(m+1)` and radius `S` one rate `k` serves the whole box
  `Re s ≥ σ₀ + 1/(m+1)`, `‖s‖ ≤ S`. Classically the same statement; constructively stronger than the pointwise
  `Cx.ZeroFreeHalfPlane` (passing from pointwise to uniform apartness on a compact set needs the fan theorem), and
  it is the form any quantitative consequence needs. -/
def ZeroFreeHalfPlaneU (σ0 : R) : Prop :=
  ∀ m S : Nat, ∃ k : Nat, ∀ (j S' : Nat) (s : Cx) (hs : ZStrip j s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
    R.Le (norm s) (R.ofQ (mq S)) → R.Le (σ0 + R.ofQ (invSucc m)) s.re →
      R.Le (R.ofQ (invSucc k)) (norm (zeta1 j S' s hs hS'))

theorem zfhpU_zfhp {σ0 : R} (h : ZeroFreeHalfPlaneU σ0) : ZeroFreeHalfPlane σ0 := fun j S s hs hS m hm => by
  obtain ⟨k, hk⟩ := h m S
  exact ⟨k, hk j S s hs hS hS hm⟩

/-- **The Riemann hypothesis, uniform form**: for each margin `1/(m+1)` from the critical line, radius `S` and
  distance `1/(j₀+1)` from `Re s = 0`, one rate serves the whole compact piece of the strip. -/
def RiemannHypothesisU : Prop :=
  ∀ m S j0 : Nat, ∃ k : Nat, ∀ (j S' : Nat) (s : Cx) (hs : ZStrip j s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
    R.Le (norm s) (R.ofQ (mq S)) → R.Le (R.ofQ (invSucc j0)) s.re →
      R.Le (R.ofQ (invSucc m)) (R.abs (s.re + -R.ofQ (invSucc 1))) →
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j S' s hs hS'))

theorem rhU_rh (h : RiemannHypothesisU) : RiemannHypothesis := fun j S s hs hS m hm => by
  obtain ⟨k, hk⟩ := h m S j
  exact ⟨k, hk j S s hs hS hS hs hm⟩

theorem zfhp_mono {σ0 σ1 : R} (h : R.Le σ0 σ1) (hz : ZeroFreeHalfPlane σ0) : ZeroFreeHalfPlane σ1 :=
  fun j S s hs hS m hm => hz j S s hs hS m (R.le_trans (R.add_le_add h (R.le_refl _)) hm)

/-- **RH gives the half-plane `Re s > 1/2`.** -/
theorem rh_zfhp (hRH : RiemannHypothesis) : ZeroFreeHalfPlane (R.ofQ (invSucc 1)) := by
  intro j S s hs hS m hm
  refine hRH j S s hs hS m (R.le_trans ?_ (R.le_abs_self' _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc m))
    (e2 := .add (.add (.const (invSucc 1)) (.const (invSucc m))) (.neg (.const (invSucc 1)))) fun v => by qr2))
    (R.add_le_add hm (R.le_refl _))

theorem mul_zero_cx (w : Cx) : Eqv (w * ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [w.re, w.im] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))) (e2 := .const 0)
      fun v => by qr2,
   RE.eqv [w.re, w.im] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (e2 := .const 0)
      fun v => by qr2⟩

/-- **No zero-free half-plane reaches left of `Re s = 1/2`**: the certified zero `1/2 + i t₁`, `t₁ ≈ 14.13`,
  is in every half-plane `Re s ≥ σ₀ + 1/(m+1)` with `σ₀ + 1/(m+1) ≤ 1/2`. -/
theorem no_zfhp_below_half {σ0 : R} {m : Nat} (hz : ZeroFreeHalfPlane σ0)
    (hσ : R.Le (σ0 + R.ofQ (invSucc m)) (R.ofQ (invSucc 1))) : False := by
  obtain ⟨hzero, -, -, -⟩ := zeta_zero_15
  have ere : R.Eqv (wLine zeta15 + wLine zeta15).re (R.ofQ (invSucc 1)) :=
    RE.eqv [] (e1 := .add (.const (invSucc 3)) (.const (invSucc 3))) (e2 := .const (invSucc 1)) fun v => by qrh2
  obtain ⟨k, hk⟩ := hz 3 _ (wLine zeta15 + wLine zeta15) (FD_cdom (wFD zeta15)).1.1 (FD_cdom (wFD zeta15)).1.2 m
    (R.le_trans hσ (R.le_of_eqv (R.eqv_symm ere)))
  have e := zeta1_eq (FD_cdom (wFD zeta15)).1.1 (FD_cdom (wFD zeta15)).1.2 ⟨3, (FD_cdom (wFD zeta15)).2⟩
  have hz0 : Eqv (zeta1 3 _ (wLine zeta15 + wLine zeta15) (FD_cdom (wFD zeta15)).1.1 (FD_cdom (wFD zeta15)).1.2)
      (ofR (R.ofQ 0)) :=
    eqv_trans (eqv_symm e) (eqv_trans (mul_respects (eqv_refl _) hzero) (mul_zero_cx _))
  have h0 : R.Le (R.ofQ (invSucc k)) (R.ofQ 0) := R.le_trans hk (R.le_of_eqv (norm_zero_eqv hz0))
  have q := R.ofQ_le_reflect h0
  unfold Q.Le invSucc at q; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at q
  omega

/-! ## Power savings -/

/-- **A power saving in the prime number theorem**: `|ψ(X) − X| ≤ C X^θ`. **Open for every `θ < 1`.** -/
def PNTPowerSaving (θ : R) : Prop :=
  ∃ C : Nat, ∀ n, R.Le (R.abs (psiN n + -R.ofQ (mq (n + 1)))) (R.ofQ (mq C) * R.rpowNeg (-θ) n)

/-- **`M(x) = O(x^{1/2+ε})` for every `ε > 0`**, classically equivalent to RH. **Open.** -/
def MertensHalf : Prop := ∀ m : Nat, ∃ C : Nat, MertensBound (R.ofQ (invSucc 1 + invSucc m)) C

/-- **The exponent `1/2` cannot be lowered**: no Mertens bound `O(x^{σ₀})` with `σ₀ + 1/(L+1) ≤ 1/2`. -/
theorem mertens_exponent_ge_half {σ0 : R} {C L : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0)
    (hσ : R.Le (σ0 + R.ofQ (invSucc L)) (R.ofQ (invSucc 1))) : False :=
  no_mertens_below_half hM h0 hσ

/-! ## Lindelöf -/

/-- **The Lindelöf hypothesis**: `|ζ(1/2 + it)| ≤ C_ε (S+1)^ε` whenever `|s| ≤ S`, for every `ε = 1/(m+1)`.
  **Open** (RH implies it; the convexity bound gives exponent `1/4 + ε`). -/
def Lindelof : Prop :=
  ∀ m : Nat, ∃ C : Nat, ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))), R.Eqv s.re (R.ofQ (invSucc 1)) →
      R.Le (norm (zetaC j S s hs hS a)) (R.ofQ (mq C) * R.rpowNeg (-R.ofQ (invSucc m)) S)

/-! ## Primes -/

/-- **Twin primes**: infinitely many `p` with `p + 2` prime. **Open.** -/
def TwinPrimes : Prop := ∀ N, ∃ p, N ≤ p ∧ isPrimeB p = true ∧ isPrimeB (p + 2) = true

/-- **Goldbach**: every even number `2n ≥ 4` is a sum of two primes. **Open.** -/
def Goldbach : Prop := ∀ n, 2 ≤ n → ∃ p, p ≤ 2 * n ∧ isPrimeB p = true ∧ isPrimeB (2 * n - p) = true

/-- **Legendre**: a prime between consecutive squares. **Open.** -/
def Legendre : Prop := ∀ n, 1 ≤ n → ∃ p, n * n < p ∧ p < (n + 1) * (n + 1) ∧ isPrimeB p = true

/-- **Landau's fourth problem**: infinitely many primes `n² + 1`. **Open.** -/
def LandauSquares : Prop := ∀ N, ∃ n, N ≤ n ∧ isPrimeB (n * n + 1) = true

/-- **Goldbach up to 2n = 120**, checked by the kernel. -/
theorem goldbach_upto : ∀ n, n < 61 → 2 ≤ n → ∃ p, p < 2 * n + 1 ∧ isPrimeB p = true ∧ isPrimeB (2 * n - p) = true := by
  decide +kernel

/-- **Legendre up to n = 30**, checked by the kernel. -/
theorem legendre_upto : ∀ n, n < 31 → 1 ≤ n → ∃ p, p < (n + 1) * (n + 1) ∧ n * n < p ∧ isPrimeB p = true := by
  decide +kernel

/-- **Twin primes past every `N ≤ 100`** (`101, 103`). -/
theorem twin_upto (N : Nat) (h : N ≤ 101) : ∃ p, N ≤ p ∧ isPrimeB p = true ∧ isPrimeB (p + 2) = true :=
  ⟨101, h, by decide +kernel, by decide +kernel⟩

/-- **`n² + 1` prime past every `N ≤ 24`** (`24² + 1 = 577`). -/
theorem squares_upto (N : Nat) (h : N ≤ 24) : ∃ n, N ≤ n ∧ isPrimeB (n * n + 1) = true :=
  ⟨24, h, by decide +kernel⟩

end Cx

end TDLean.Constructive
