import TDLean.Millennium.BSD800Coeff
import TDLean.Millennium.BSDSeriesBridge
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Bridge: the coefficients of `L(y² = x³ − 25x, s)` are the `χ₅`-twist of those of `y² = x³ − x`

Classical tier, through `BSDCountBridge.apZ_eq` and `BSDSeriesBridge.aN_eq`:

* **`an_W800`**: `BSD.an W800 n = χ₅(n) · BSD.an W32 n` for `n ≥ 1`;
* `ap_W800'`: `BSD.ap W800 p = χ₅(p) · BSD.ap W32 p` at every prime `p`;
* `chi5_eq_legendreSym`: `χ₅(n) = (n/5)`, mathlib's Legendre symbol.
-/

namespace TDLean.Millennium.BSD

/-- **`aₙ(W800) = χ₅(n) aₙ(W32)`** for the coefficients of `BSD.L`. -/
theorem an_W800 {n : ℕ} (hn : 0 < n) : an CF.W800 n = CF.chi5 n * an CF.W32 n := by
  rw [← aN_eq _ hn, ← aN_eq _ hn]
  exact CF.aN_W800 hn

/-- `a_p(W800) = χ₅(p) a_p(W32)` at every prime, for `BSD.ap` (the `ZMod p` point count). -/
theorem ap_W800' {p : ℕ} [NeZero p] (hp : p.Prime) : ap CF.W800 p = CF.chi5 p * ap CF.W32 p := by
  rw [← apZ_eq, ← apZ_eq]
  exact CF.ap_W800 ((TDLean.Factor.EuclidLoop.isPrime_iff p).mpr hp)

/-- `χ₅` is mathlib's Legendre symbol `(·/5)`. -/
theorem chi5_eq_legendreSym (n : ℕ) :
    haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    CF.chi5 n = legendreSym 5 (n : ℤ) := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [legendreSym.mod 5 (n : ℤ),
    show ((n : ℤ) % ((5 : ℕ) : ℤ)) = ((n % 5 : ℕ) : ℤ) by push_cast; rfl]
  unfold CF.chi5
  have h : n % 5 < 5 := Nat.mod_lt n (by decide)
  generalize n % 5 = r at h ⊢
  match r, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

end TDLean.Millennium.BSD

