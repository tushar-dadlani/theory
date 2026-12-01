/-
  TDLean.Millennium.BSDnBirchSum -- **Birch's sum for the composite twist `E_{pq} : y² = x³ − (pq)²x`**
  (`p ≠ q` primes `≡ 3 mod 8`), and a kernel check that it is `≡ 16 (mod 32)` for every such `pq < 1000`.
  Choice-free.

  For squarefree `n` the Jacobi symbol `χ_n = (·/n)` is a primitive real character mod `n`, and Birch's twist
  formula gives `L(E_n, 1) ∝ S_n / √n · L(32a2, 1)` with
    `S_n = Σ_{0<a<n} (a/n) κ(4a/n) ∈ ℤ[i]`
  (`κ` the cusp values of the Eichler integral of `32a2`, `K41.kappa`). For `n = pq` the Jacobi symbol is
  the product of the two Euler-criterion Legendre symbols (`jacPQ`); `SN p q` is that sum.

  This file only records the numerics (the analytic link `L(E_{pq}, 1) ↔ S_{pq}` for composite modulus is
  not formalised): `SN_ok32_lt1000`: for the 23 pairs `p < q`, `p ≡ q ≡ 3 (mod 8)` with `pq < 1000`, the
  fuel of `κ` suffices (`allSome`), `Im S_{pq} = 0` and `Re S_{pq} ≡ 16 (mod 32)`; in particular
  `S_{pq} ≠ 0`. Sample values: `S₃₃ = S₅₇ = S₁₂₉ = S₂₀₉ = 16`.

  Why no uniform proof here (unlike `S_p ≡ 4i mod 8`, `BSDpMod8`): `S_{pq}` is `≡ 0 (mod 16)` always and
  its nonvanishing is the statement `S_{pq} ≢ 0 (mod 32)`. The mod-4 table of `κ` (`KM8.kap_mod4`) only
  determines `S_{pq}` mod 16, and `κ mod 8` is not a function of `(P mod 2^j, Q mod 2^j)` for any `j`
  (checked numerically for `j ≤ 7`, also on square numerators), so a termwise congruence argument cannot
  reach mod 32.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41Kappa

namespace TDLean.Millennium.BSD.KN

open TDLean.Millennium.BSD.K41

/-- **The Jacobi symbol `(a/pq) = (a/p)(a/q)`** (Euler-criterion Legendre symbols). -/
def jacPQ (p q a : Nat) : Int := leg a p * leg a q

/-- `Σ_{a=1}^{m} (a/pq) κ(4a/pq)`. -/
def SNsum (p q : Nat) : Nat → GI
  | 0 => (0, 0)
  | m + 1 => let s := SNsum p q m; let c := kappa (m + 1) (p * q); let j := jacPQ p q (m + 1)
    (s.1 + j * c.1, s.2 + j * c.2)

/-- **Birch's sum `S_{pq} = Σ_{a=1}^{pq−1} (a/pq) κ(4a/pq)`.** -/
def SN (p q : Nat) : GI := SNsum p q (p * q - 1)

/-- The fuel suffices, `Im S_{pq} = 0` and `Re S_{pq} ≡ 16 (mod 32)`. -/
def ok32 (p q : Nat) : Bool := allSome (p * q) && (SN p q).2 == 0 && (SN p q).1 % 32 == 16

/-- The 23 pairs `p < q`, both primes `≡ 3 (mod 8)`, with `pq < 1000`. -/
def pairsLt1000 : List (Nat × Nat) :=
  [(3, 11), (3, 19), (3, 43), (3, 59), (3, 67), (3, 83), (3, 107), (3, 131), (3, 139), (3, 163),
   (3, 179), (3, 211), (3, 227), (3, 251), (3, 283), (3, 307), (3, 331), (11, 19), (11, 43), (11, 59),
   (11, 67), (11, 83), (19, 43)]

/-- Sample values: `S₃₃ = S₅₇ = S₁₂₉ = S₂₀₉ = 16`. -/
theorem SN_samples : SN 3 11 = (16, 0) ∧ SN 3 19 = (16, 0) ∧ SN 3 43 = (16, 0) ∧ SN 11 19 = (16, 0) := by
  decide +kernel

/-! One kernel check per pair (each in its own declaration, to bound memory). -/

theorem ok32_3_11 : ok32 3 11 = true := by decide +kernel

theorem ok32_3_19 : ok32 3 19 = true := by decide +kernel

theorem ok32_3_43 : ok32 3 43 = true := by decide +kernel

theorem ok32_3_59 : ok32 3 59 = true := by decide +kernel

theorem ok32_3_67 : ok32 3 67 = true := by decide +kernel

theorem ok32_3_83 : ok32 3 83 = true := by decide +kernel

theorem ok32_3_107 : ok32 3 107 = true := by decide +kernel

theorem ok32_3_131 : ok32 3 131 = true := by decide +kernel

theorem ok32_3_139 : ok32 3 139 = true := by decide +kernel

theorem ok32_3_163 : ok32 3 163 = true := by decide +kernel

theorem ok32_3_179 : ok32 3 179 = true := by decide +kernel

theorem ok32_3_211 : ok32 3 211 = true := by decide +kernel

theorem ok32_3_227 : ok32 3 227 = true := by decide +kernel

theorem ok32_3_251 : ok32 3 251 = true := by decide +kernel

theorem ok32_3_283 : ok32 3 283 = true := by decide +kernel

theorem ok32_3_307 : ok32 3 307 = true := by decide +kernel

theorem ok32_3_331 : ok32 3 331 = true := by decide +kernel

theorem ok32_11_19 : ok32 11 19 = true := by decide +kernel

theorem ok32_11_43 : ok32 11 43 = true := by decide +kernel

theorem ok32_11_59 : ok32 11 59 = true := by decide +kernel

theorem ok32_11_67 : ok32 11 67 = true := by decide +kernel

theorem ok32_11_83 : ok32 11 83 = true := by decide +kernel

theorem ok32_19_43 : ok32 19 43 = true := by decide +kernel

theorem ok32_ne {p q : Nat} (h : ok32 p q = true) : SN p q ≠ (0, 0) := by
  intro h0
  unfold ok32 at h
  rw [h0] at h
  have h2 := ((Bool.and_eq_true _ _).mp h).2
  exact absurd h2 (by decide)

/-- **`S_{pq} ≡ 16 (mod 32)` (and the fuel of `κ` suffices) for every listed pair (`p < q`,
`p ≡ q ≡ 3 mod 8`, `pq < 1000`).** -/
theorem SN_ok32_lt1000 : ∀ x ∈ pairsLt1000, ok32 x.1 x.2 = true :=
  List.forall_mem_cons.mpr ⟨ok32_3_11, List.forall_mem_cons.mpr ⟨ok32_3_19, List.forall_mem_cons.mpr ⟨ok32_3_43, List.forall_mem_cons.mpr ⟨ok32_3_59, List.forall_mem_cons.mpr ⟨ok32_3_67, List.forall_mem_cons.mpr ⟨ok32_3_83, List.forall_mem_cons.mpr ⟨ok32_3_107, List.forall_mem_cons.mpr ⟨ok32_3_131, List.forall_mem_cons.mpr ⟨ok32_3_139, List.forall_mem_cons.mpr ⟨ok32_3_163, List.forall_mem_cons.mpr ⟨ok32_3_179, List.forall_mem_cons.mpr ⟨ok32_3_211, List.forall_mem_cons.mpr ⟨ok32_3_227, List.forall_mem_cons.mpr ⟨ok32_3_251, List.forall_mem_cons.mpr ⟨ok32_3_283, List.forall_mem_cons.mpr ⟨ok32_3_307, List.forall_mem_cons.mpr ⟨ok32_3_331, List.forall_mem_cons.mpr ⟨ok32_11_19, List.forall_mem_cons.mpr ⟨ok32_11_43, List.forall_mem_cons.mpr ⟨ok32_11_59, List.forall_mem_cons.mpr ⟨ok32_11_67, List.forall_mem_cons.mpr ⟨ok32_11_83, List.forall_mem_cons.mpr ⟨ok32_19_43, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **`S_{pq} ≠ 0` for every listed pair.** -/
theorem SN_ne_lt1000 {p q : Nat} (h : (p, q) ∈ pairsLt1000) : SN p q ≠ (0, 0) :=
  ok32_ne (SN_ok32_lt1000 (p, q) h)

end TDLean.Millennium.BSD.KN
