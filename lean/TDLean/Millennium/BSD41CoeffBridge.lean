import TDLean.Millennium.BSD41Coeff
import TDLean.Millennium.BSDSeriesBridge
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Bridge: the coefficients of `L(y² = x³ − 1681x, s)` are the `χ₄₁`-twist of those of `y² = x³ − x`

Classical tier, through `BSDCountBridge.apZ_eq` and `BSDSeriesBridge.aN_eq`:

* **`an_W41`**: `BSD.an W41 n = χ₄₁(n) · BSD.an W32 n` for `n ≥ 1`;
* `ap_W41'`: `BSD.ap W41 p = χ₄₁(p) · BSD.ap W32 p` at every prime `p`;
* `chi41_eq_legendreSym`: `χ₄₁(n) = (n/41)`, mathlib's Legendre symbol.
-/

namespace TDLean.Millennium.BSD

/-- **`aₙ(W41) = χ₄₁(n) aₙ(W32)`** for the coefficients of `BSD.L`. -/
theorem an_W41 {n : ℕ} (hn : 0 < n) : an CF.W41 n = CF.chi41 n * an CF.W32 n := by
  rw [← aN_eq _ hn, ← aN_eq _ hn]
  exact CF.aN_W41 hn

/-- `a_p(W41) = χ₄₁(p) a_p(W32)` at every prime, for `BSD.ap` (the `ZMod p` point count). -/
theorem ap_W41' {p : ℕ} [NeZero p] (hp : p.Prime) : ap CF.W41 p = CF.chi41 p * ap CF.W32 p := by
  rw [← apZ_eq, ← apZ_eq]
  exact CF.ap_W41 ((TDLean.Factor.EuclidLoop.isPrime_iff p).mpr hp)

/-- `χ₄₁` is mathlib's Legendre symbol `(·/41)`. -/
theorem chi41_eq_legendreSym (n : ℕ) :
    haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
    CF.chi41 n = legendreSym 41 (n : ℤ) := by
  haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  rw [legendreSym.mod 41 (n : ℤ),
    show ((n : ℤ) % ((41 : ℕ) : ℤ)) = ((n % 41 : ℕ) : ℤ) by push_cast; rfl]
  unfold CF.chi41
  have h : n % 41 < 41 := Nat.mod_lt n (by decide)
  generalize n % 41 = r at h ⊢
  interval_cases r <;> rfl

end TDLean.Millennium.BSD
