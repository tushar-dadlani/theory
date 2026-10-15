/-
  TDLean.Spectral.CLPrincipalLogDeriv

  ORACLE: spectral-theory/CLPrincipalLogDeriv.v

  WHAT THE ROCQ FILE PROVES. For the principal character `χ₀ = dchar p g 0` mod a prime `p`
  (`g` a primitive root) and `Re s > 1`:
  * `Hp2`: `2 ≤ p`;
  * `L0_series`: `Σ χ₀(n) n^{−s}` converges (partial sums, `Cseries_cv`) to `(1 − p^{−s}) ζ(s)`;
  * `phi_L0_eq`: `Σ_{n ≤ N} log n · χ₀(n) n^{−s} → Phi(s, χ₀) · (1 − p^{−s}) ζ(s)`
    (`CVonMangoldtLChi.phi_L_eq` at `A = 0`);
  * `pchi0_val`: the `n`-th term of `Phi(s, χ₀)` is `Λ(n+1)(n+1)^{−s}` if `p ∤ n+1`, else `0`.
  All four results are ported with their names. `zetaC`, `Cpw`, `Phichi`, `pchi`, `pterm`,
  `Cls (seq 1 N)` are `CZeta.zetaC`, `CexpFull.Cpw`, `CVonMangoldtChi.Phichi`/`pchi`,
  `CVonMangoldtSeries.pterm`, `CListSum.Cls (List.range' 1 N)`; `CUn_cv` is `Tendsto`.

  BEYOND ROCQ (mathlib identifications).
  * `Phichi_zero_eq_neg_logDeriv`: `Phi(s, χ₀) = −L'(s, χ₀)/L(s, χ₀)` with
    `L(s, χ₀) = CLSeries.LC p g 0 s = (1 − p^{−s}) ζ(s)` (`CLPrincipal.LC_zero_eq`).
  * **`Phichi_zero_eq`**: `Phi(s, χ₀) = Phi(s) − log p · p^{−s}/(1 − p^{−s})`, i.e. the
    von Mangoldt series with its `p`-part (`Σ_k log p · p^{−ks}`) deleted, as the header says;
    and `Phichi_zero_eq_logDeriv_zeta`: `Phi(s, χ₀) = −ζ'/ζ(s) − log p · p^{−s}/(1 − p^{−s})`
    (`ζ = TDLean.Zeta.zetaCont`, mathlib `logDeriv`).

  FINDINGS. All true as stated, none vacuous. The hypotheses `Hg`, `Hord` (primitive root) are
  used only to invoke `phi_L_eq`; `L0_series` needs only `2 ≤ p`. The header's remark that
  `Phi(s, χ₀)` diverges as `s → 1⁺` is NOT proved in the Rocq file (nor here).
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLLogDeriv
import TDLean.Spectral.CLPrincipal
import TDLean.Spectral.CVonMangoldtLChi
import TDLean.Spectral.CVonMangoldtZeta
import TDLean.Spectral.CEulerProductZeta
import TDLean.Zeta.Identity
import Mathlib.Analysis.Calculus.LogDeriv

namespace TDLean.Spectral.CLPrincipalLogDeriv

open Complex Filter Topology
open TDLean.Spectral.CSeries (Cseries_cv)
open TDLean.Spectral.CListSum (Cls)
open TDLean.Spectral.CexpFull (Cpw Cpw_eq_cpow)
open TDLean.Spectral.CZeta (zetaC)
open TDLean.Spectral.CTwistedCoeff (Gchi)
open TDLean.Spectral.CLSeries (Lterm LC)
open TDLean.Spectral.CVonMangoldtChi (pchi Phichi)
open TDLean.Spectral.CVonMangoldtSeries (pterm Phi)
open TDLean.Spectral.ZmodOrder (ord)

section P0

variable {p g : ℕ} (Hp : p.Prime) (s : ℂ)

include Hp in
/-- ORACLE: spectral-theory/CLPrincipalLogDeriv.v : Hp2. -/
theorem Hp2 : 2 ≤ p := Hp.two_le

include Hp in
/-- ORACLE: spectral-theory/CLPrincipalLogDeriv.v : L0_series.
The principal `L`-series converges to `(1 − p^{−s}) ζ(s)`. -/
theorem L0_series (Hs : 1 < s.re) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    Cseries_cv (Lterm p g 0 s) ((1 - Cpw (p : ℝ) (-s)) * zetaC s H0 H1) := by
  have h := CLSeries.L_is_series_coq p g 0 s Hs
  rwa [CLPrincipal.LC_zero_eq p g (Hp2 Hp) s Hs, ← CZeta.zetaC_eq_zetaSeries s H0 H1 Hs,
    show ((p : ℂ)) ^ (-s) = Cpw (p : ℝ) (-s) by
      rw [Cpw_eq_cpow (by exact_mod_cast Hp.pos)]; push_cast; rfl] at h

include Hp in
/-- ORACLE: spectral-theory/CLPrincipalLogDeriv.v : phi_L0_eq.
`Σ_{n ≤ N} log n · χ₀(n) n^{−s} → Phi(s, χ₀) · (1 − p^{−s}) ζ(s)`. -/
theorem phi_L0_eq (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1) (Hs : 1 < s.re)
    (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    Tendsto (fun N => Cls (List.range' 1 N) (fun n => (Real.log n : ℂ) * Gchi p g 0 s n))
      atTop (𝓝 (Phichi p g 0 s * ((1 - Cpw (p : ℝ) (-s)) * zetaC s H0 H1))) :=
  CVonMangoldtLChi.phi_L_eq 0 s Hp Hg Hord Hs _ (L0_series Hp s Hs H0 H1)

end P0

/-- ORACLE: spectral-theory/CLPrincipalLogDeriv.v : pchi0_val.
`Phi(s, χ₀)` is the von Mangoldt series with the terms at multiples of `p` deleted. -/
theorem pchi0_val (p g : ℕ) (s : ℂ) (n : ℕ) :
    pchi p g 0 s n = if (n + 1) % p = 0 then 0 else pterm s n := by
  rw [pchi, Lterm, ← CTwistedCoeff.Gchi_eq_coq, CLPrincipal.dchar0_val, pterm,
    CDirichlet.cterm, CZetaTerm.gC]
  split_ifs <;> push_cast <;> ring

/-! ## Beyond Rocq: `Phi(s, χ₀)` as a logarithmic derivative -/

section Beyond

variable {p g : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
  {s : ℂ} (Hs : 1 < s.re)

include Hp Hg Hord Hs in
/-- `Phi(s, χ₀) = −L'(s, χ₀)/L(s, χ₀)` (`CVonMangoldtLChi.Phichi_eq_neg_logDeriv` at `A = 0`). -/
theorem Phichi_zero_eq_neg_logDeriv :
    Phichi p g 0 s = -deriv (fun w => LC p g 0 w) s / LC p g 0 s :=
  CVonMangoldtLChi.Phichi_eq_neg_logDeriv 0 s Hp Hg Hord Hs

include Hp Hs in
/-- The Euler factor `1 − p^{−s}` does not vanish on `Re s > 1` (in fact on `Re s > 0`). -/
theorem one_sub_cpow_ne_zero : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [Complex.norm_natCast_cpow_of_pos Hp.pos] at h1
  have : (p : ℝ) ^ (-s).re < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast Hp.one_lt) (by simp; linarith)
  linarith

include Hp Hg Hord Hs in
/-- **`Phi(s, χ₀) = −ζ'(s)/ζ(s) − log p · p^{−s}/(1 − p^{−s})`** (`ζ = zetaCont`, `Re s > 1`). -/
theorem Phichi_zero_eq_logDeriv_zeta :
    Phichi p g 0 s = -logDeriv TDLean.Zeta.zetaCont s
      - Real.log p * (p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s)) := by
  have hev : (fun w => LC p g 0 w) =ᶠ[𝓝 s]
      fun w => (1 - (p : ℂ) ^ (-w)) * TDLean.Zeta.zetaCont w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds Hs] with w hw
    rw [CLPrincipal.LC_zero_eq p g Hp.two_le w hw, TDLean.Zeta.zetaCont_eq_zetaSeries hw]
  have hcp := TDLean.Zeta.hasDerivAt_cpow_neg_exponent (x := (p : ℝ))
    (by exact_mod_cast Hp.pos) s
  simp only [Complex.ofReal_natCast] at hcp
  have hZ := (TDLean.Zeta.differentiableAt_zetaCont (s := s) (by linarith)
    (fun h => by rw [h] at Hs; simp at Hs)).hasDerivAt
  have hprod : HasDerivAt (fun w => (1 - (p : ℂ) ^ (-w)) * TDLean.Zeta.zetaCont w)
      ((0 - -(Real.log p : ℂ) * (p : ℂ) ^ (-s)) * TDLean.Zeta.zetaCont s
        + (1 - (p : ℂ) ^ (-s)) * deriv TDLean.Zeta.zetaCont s) s :=
    ((hasDerivAt_const s (1 : ℂ)).sub hcp).mul hZ
  have ha := one_sub_cpow_ne_zero Hp Hs
  have hz : TDLean.Zeta.zetaCont s ≠ 0 := by
    rw [TDLean.Zeta.zetaCont_eq_zetaSeries Hs]; exact TDLean.Zeta.zetaSeries_ne_zero Hs
  rw [Phichi_zero_eq_neg_logDeriv Hp Hg Hord Hs, hev.deriv_eq, hprod.deriv, hev.eq_of_nhds,
    logDeriv_apply]
  field_simp
  ring

include Hp Hg Hord Hs in
/-- **`Phi(s, χ₀) = Phi(s) − log p · p^{−s}/(1 − p^{−s})`**: the von Mangoldt series with its
`p`-part `Σ_{k ≥ 1} log p · p^{−ks}` removed (`Re s > 1`). -/
theorem Phichi_zero_eq :
    Phichi p g 0 s = Phi s - Real.log p * (p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s)) := by
  rw [Phichi_zero_eq_logDeriv_zeta Hp Hg Hord Hs, CVonMangoldtZeta.phi_eq_neg_logDeriv s Hs,
    logDeriv_apply, TDLean.Zeta.deriv_zetaCont_eq Hs, TDLean.Zeta.zetaCont_eq_zetaSeries Hs,
    neg_div]

end Beyond

end TDLean.Spectral.CLPrincipalLogDeriv
