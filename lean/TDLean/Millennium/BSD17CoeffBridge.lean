import TDLean.Millennium.BSD17CoeffMain
import TDLean.Millennium.BSDSeriesBridge

/-!
# Bridge: the coefficients of `L(y² = x³ − 17x, s)` are the Hecke lattice sum

Classical tier, through `BSDCountBridge.apZ_eq` and `BSDSeriesBridge.aN_eq`:

* **`an_W17`**: `BSD.an W17 n = thetaCoeff17 n` for `n ≥ 1`, i.e.
  `aₙ = Σ_{α = x + iy primary, N α = n} Re(χ̄(α) α)` with `χ(α) = (17/α)₄`;
* `ap_W17'`: `BSD.ap W17 p = 2 Re(χ̄(π) π)` at primes `p ≡ 1 (mod 4)`, `p ≠ 17`.
-/

namespace TDLean.Millennium.BSD

/-- **`aₙ(y² = x³ − 17x) = Σ_{α primary, N α = n} Re(χ̄(α) α)`** for the coefficients of `BSD.L`. -/
theorem an_W17 {n : ℕ} (hn : 0 < n) : an CF.W17 n = CF.thetaCoeff17 n := by
  rw [← aN_eq _ hn]
  exact CF.aN_W17_eq n hn

/-- `a_p(W17) = 2 Re(χ̄(π)π)` for `BSD.ap` (the `ZMod p` point count). -/
theorem ap_W17' {p : ℕ} [NeZero p] (hp : p.Prime) (h1 : p % 4 = 1) (h17 : p ≠ 17) (a b : ℤ)
    (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0) (h4 : (a + b) % 4 = 1) :
    ap CF.W17 p = 2 * CF.psiRe17 a b := by
  rw [← apZ_eq]
  exact CF.ap_W17 p ((TDLean.Factor.EuclidLoop.isPrime_iff p).mpr hp) h1 h17 a b hab hb h4

end TDLean.Millennium.BSD
