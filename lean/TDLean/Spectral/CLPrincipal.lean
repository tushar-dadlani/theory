/-
  TDLean.Spectral.CLPrincipal

  ORACLE: spectral-theory/CLPrincipal.v

  WHAT IS PROVED. All twelve Rocq results and the definition `efac`. For the principal
  character `χ₀ = dchar p g 0` mod `p ≥ 2` and `Re s > 1`:
  `Σ_{n ≤ N} χ₀(n) n^{−s} → (1 − p^{−s}) ζ(s)` (`L0_eq_zeta_factor`). Route as in Rocq: the
  Euler factor `efac` (`1` at `1`, `−p^{−s}` at `p`, `0` elsewhere) is a Dirichlet series
  with sum `1 − p^{−s}` (`efac_sum`, `efac_cv`, `efac_abs_cv`), its convolution with `n^{−s}`
  is `χ₀(n) n^{−s}` (`efac_conv`), and `CDirichletProduct.cdirichlet_product` concludes. The
  list helpers `Cls_support1`, `Cls_support2`, `Rls_support2` (sums of functions supported on
  one or two points of a duplicate-free list) and `dchar0_val` (`χ₀(n) = [p ∤ n]`) are ported.

  TRANSCRIPTION. `Cls`/`Rls` are `CListSum.Cls`/`RealMobius.Rls`; `NoDup`, `In` are
  `List.Nodup`, `∈`; `seq 1 N` is `List.range' 1 N`; `CUn_cv`/`Un_cv` are
  `Tendsto … atTop (𝓝 ·)`; `bterm`, `zetaC` are `CVonMangoldtZeta.bterm`, `CZeta.zetaC`;
  `Cpw (INR p) (−s)` is `CexpFull.Cpw` (`= (p : ℂ)^(−s)`, `Cpw_eq_cpow`); Rocq's
  `{T | …}` is `∃ T`. The section hypotheses `2 ≤ p`, `1 < Re s` are explicit arguments.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `dcharMC_zero_eq_one`: for `p` prime and `g` a primitive root, `dcharMC … 0` is the trivial
    Dirichlet character `1 : DirichletCharacter ℂ p` (so `dchar p g 0` is the principal one).
  * `LC_zero_eq`: `CLSeries.LC p g 0 s = (1 − p^{−s}) · ζ(s)` (`TDLean.Zeta.zetaSeries`,
    mathlib `cpow`), with no hypothesis on `g` and `p ≥ 2` (not necessarily prime).

  FINDINGS. All true as stated, none vacuous. The variable `g` plays no role (`dchar0_val`); `p`
  need not be prime. The hypotheses `0 < Re s` and `1 − s ≠ 0` of `L0_eq_zeta_factor` follow from
  `1 < Re s` and only name `zetaC s`. `efac_sum`, `efac_cv`, `efac_abs_cv`, `efac_conv` hold for
  every `s` (the section hypothesis `1 < Re s` is unused there). The header's statements on
  `s → 1⁺` (divergence of `L(s, χ₀)`) and on `L(1, χ) ≠ 0` are not in this Rocq file.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLSeries
import TDLean.Spectral.CVonMangoldtZeta

namespace TDLean.Spectral.CLPrincipal

open Complex Finset Filter Topology
open TDLean.Spectral.CListSum (Cls Cls_ext)
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.VonMangoldtGlobal (divisors in_divisors divisors_nodup in_1_divisors)
open TDLean.Spectral.CexpFull (Cpw Cpw_eq_cpow)
open TDLean.Spectral.DirichletModP (dchar dcharMC)
open TDLean.Spectral.CVonMangoldtZeta (bterm)
open TDLean.Spectral.CZeta (zetaC)

/-! ## Part A: sums of functions supported on one or two points -/

/-- ORACLE: spectral-theory/CLPrincipal.v : Cls_support1. -/
theorem Cls_support1 (l : List ℕ) (f : ℕ → ℂ) (a : ℕ) (hnd : l.Nodup) (hin : a ∈ l)
    (hz : ∀ x ∈ l, x ≠ a → f x = 0) : Cls l f = f a := by
  rw [CListSum.Cls_eq_finset_sum _ hnd]
  exact sum_eq_single_of_mem a (List.mem_toFinset.2 hin) fun x hx hxa =>
    hz x (List.mem_toFinset.1 hx) hxa

/-- ORACLE: spectral-theory/CLPrincipal.v : Cls_support2. -/
theorem Cls_support2 (l : List ℕ) (f : ℕ → ℂ) (a b : ℕ) (hnd : l.Nodup) (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) (hz : ∀ x ∈ l, x ≠ a → x ≠ b → f x = 0) :
    Cls l f = f a + f b := by
  rw [CListSum.Cls_eq_finset_sum _ hnd]
  exact sum_eq_add_of_mem a b (List.mem_toFinset.2 ha) (List.mem_toFinset.2 hb) hab
    fun x hx hne => hz x (List.mem_toFinset.1 hx) hne.1 hne.2

/-- ORACLE: spectral-theory/CLPrincipal.v : Rls_support2. -/
theorem Rls_support2 (l : List ℕ) (f : ℕ → ℝ) (a b : ℕ) (hnd : l.Nodup) (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) (hz : ∀ x ∈ l, x ≠ a → x ≠ b → f x = 0) :
    Rls l f = f a + f b := by
  rw [RealMobius.Rls_eq_finset_sum _ _ hnd]
  exact sum_eq_add_of_mem a b (List.mem_toFinset.2 ha) (List.mem_toFinset.2 hb) hab
    fun x hx hne => hz x (List.mem_toFinset.1 hx) hne.1 hne.2

/-! ## Part B: the principal character -/

/-- ORACLE: spectral-theory/CLPrincipal.v : dchar0_val. `χ₀(n) = 0` if `p ∣ n`, else `1`. -/
theorem dchar0_val (p g n : ℕ) : dchar p g 0 n = if n % p = 0 then 0 else 1 := by
  rw [dchar, zero_mul, pow_zero]

/-- **`dcharMC … 0` is the trivial Dirichlet character** mod `p`. -/
theorem dcharMC_zero_eq_one (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) : dcharMC p g hp hg hord 0 = 1 := by
  haveI := Fact.mk hp
  refine MulChar.ext' fun x => ?_
  rw [← ZMod.natCast_zmod_val x, ← DirichletModP.dchar_eq_dcharMC, dchar0_val,
    ZMod.natCast_zmod_val, Nat.mod_eq_of_lt (ZMod.val_lt x)]
  by_cases hx : x = 0
  · rw [hx, ZMod.val_zero, if_pos rfl, MulChar.map_zero]
  · rw [if_neg ((ZMod.val_ne_zero x).2 hx), MulChar.one_apply (Ne.isUnit hx)]

section Principal

variable (p g : ℕ) (Hp2 : 2 ≤ p) (s : ℂ)

/-- ORACLE: spectral-theory/CLPrincipal.v : efac.
The Euler factor as a Dirichlet series: `1` at `1`, `−p^{−s}` at `p`, `0` elsewhere. -/
noncomputable def efac (d : ℕ) : ℂ :=
  if d = 1 then 1 else if d = p then -Cpw (p : ℝ) (-s) else 0

/-- ORACLE: spectral-theory/CLPrincipal.v : efac_off. -/
theorem efac_off (x : ℕ) (h1 : x ≠ 1) (hp : x ≠ p) : efac p s x = 0 := by
  rw [efac, if_neg h1, if_neg hp]

/-- ORACLE: spectral-theory/CLPrincipal.v : efac_1. -/
theorem efac_1 : efac p s 1 = 1 := by rw [efac, if_pos rfl]

include Hp2 in
/-- ORACLE: spectral-theory/CLPrincipal.v : efac_p. -/
theorem efac_p : efac p s p = -Cpw (p : ℝ) (-s) := by
  rw [efac, if_neg (by omega), if_pos rfl]

include Hp2 in
/-- ORACLE: spectral-theory/CLPrincipal.v : efac_sum. -/
theorem efac_sum (N : ℕ) (hN : p ≤ N) :
    Cls (List.range' 1 N) (efac p s) = 1 - Cpw (p : ℝ) (-s) := by
  rw [Cls_support2 _ _ 1 p List.nodup_range' (by rw [List.mem_range'_1]; omega)
    (by rw [List.mem_range'_1]; omega) (by omega) fun x _ h1 hp => efac_off p s x h1 hp,
    efac_1, efac_p p Hp2, sub_eq_add_neg]

include Hp2 in
/-- ORACLE: spectral-theory/CLPrincipal.v : efac_cv. -/
theorem efac_cv :
    Tendsto (fun N => Cls (List.range' 1 N) (efac p s)) atTop (𝓝 (1 - Cpw (p : ℝ) (-s))) :=
  tendsto_atTop_of_eventually_const (i₀ := p) fun N hN => efac_sum p Hp2 s N hN

include Hp2 in
/-- ORACLE: spectral-theory/CLPrincipal.v : efac_abs_cv.
(Rocq's witness: `T = ‖1‖ + ‖−p^{−s}‖`.) -/
theorem efac_abs_cv :
    ∃ T, Tendsto (fun N => Rls (List.range' 1 N) (fun d => ‖efac p s d‖)) atTop (𝓝 T) := by
  refine ⟨‖(1 : ℂ)‖ + ‖-Cpw (p : ℝ) (-s)‖, tendsto_atTop_of_eventually_const (i₀ := p)
    fun N hN => ?_⟩
  rw [Rls_support2 _ _ 1 p List.nodup_range' (by rw [List.mem_range'_1]; omega)
    (by rw [List.mem_range'_1]; omega) (by omega)
    fun x _ h1 hp => by rw [efac_off p s x h1 hp, norm_zero], efac_1, efac_p p Hp2]

include Hp2 in
/-- ORACLE: spectral-theory/CLPrincipal.v : efac_conv.
`Σ_{d ∣ n} efac(d) (n/d)^{−s} = χ₀(n) n^{−s}` for `n ≥ 1`. -/
theorem efac_conv (n : ℕ) (hn : 1 ≤ n) :
    Cls (divisors n) (fun d => efac p s d * bterm s (n / d)) = dchar p g 0 n * bterm s n := by
  rw [dchar0_val]
  by_cases hpn : n % p = 0
  · have hd : p ∣ n := Nat.dvd_of_mod_eq_zero hpn
    have hpin : p ∈ divisors n := (in_divisors n p).2 ⟨⟨by omega, Nat.le_of_dvd hn hd⟩, hd⟩
    rw [Cls_support2 _ _ 1 p (divisors_nodup n) (in_1_divisors n hn) hpin (by omega)
      fun x _ h1 hp => by rw [efac_off p s x h1 hp, zero_mul], efac_1, efac_p p Hp2,
      Nat.div_one, if_pos hpn]
    obtain ⟨q, rfl⟩ := hd
    have hq : 0 < q := by rcases Nat.eq_zero_or_pos q with rfl | h <;> [omega; exact h]
    rw [Nat.mul_div_cancel_left _ (by omega), bterm, bterm, CZetaTerm.gC, CZetaTerm.gC,
      Nat.cast_mul, CPowMul.Cpw_base_mul _ _ _ (by positivity) (by positivity)]
    ring
  · rw [Cls_support1 _ _ 1 (divisors_nodup n) (in_1_divisors n hn) fun x hx h1 => ?_,
      efac_1, Nat.div_one, if_neg hpn]
    · have hxp : x ≠ p := by
        rintro rfl
        exact hpn (Nat.mod_eq_zero_of_dvd ((in_divisors n x).1 hx).2)
      rw [efac_off p s x h1 hxp, zero_mul]

include Hp2 in
/-- ORACLE: spectral-theory/CLPrincipal.v : L0_eq_zeta_factor.
**`L(s, χ₀) = (1 − p^{−s}) ζ(s)`** for `Re s > 1`, as the limit of the partial sums. -/
theorem L0_eq_zeta_factor (Hs : 1 < s.re) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    Tendsto (fun N => Cls (List.range' 1 N) (fun n => dchar p g 0 n * bterm s n)) atTop
      (𝓝 ((1 - Cpw (p : ℝ) (-s)) * zetaC s H0 H1)) := by
  obtain ⟨TA, HTA⟩ := efac_abs_cv p Hp2 s
  obtain ⟨TB, HTB⟩ := CVonMangoldtZeta.bterm_abs_cv s Hs
  have Hcp := CDirichletProduct.cdirichlet_product (efac p s) (bterm s) _ _ TA TB
    (efac_cv p Hp2 s) (CVonMangoldtZeta.bterm_cv s H0 H1 Hs) HTA HTB
  exact Hcp.congr fun N => Cls_ext _ _ _ fun n hn =>
    efac_conv p g Hp2 s n (by rw [List.mem_range'_1] at hn; omega)

include Hp2 in
/-- **`L(s, χ₀) = (1 − p^{−s}) ζ(s)`** with `CLSeries.LC` and `TDLean.Zeta.zetaSeries`,
for `Re s > 1` (mathlib `cpow`). -/
theorem LC_zero_eq (Hs : 1 < s.re) :
    CLSeries.LC p g 0 s = (1 - (p : ℂ) ^ (-s)) * TDLean.Zeta.zetaSeries s := by
  have H0 : 0 < s.re := by linarith
  have H1 : 1 - s ≠ 0 := CZetaDerivDirichlet.one_sub_ne_zero s Hs
  have hL := CVonMangoldtZeta.Cls_tendsto_of_Cseries _ _ (CLSeries.L_is_series_coq p g 0 s Hs)
  have h := L0_eq_zeta_factor p g Hp2 s Hs H0 H1
  have e : ∀ N, Cls (List.range' 1 N) (fun n => dchar p g 0 n * bterm s n)
      = Cls (List.range' 1 N) (CTwistedCoeff.Gchi p g 0 s) := fun N =>
    Cls_ext _ _ _ fun n _ => CTwistedCoeff.Gchi_eq_coq p g 0 s n
  simp_rw [e] at h
  rw [tendsto_nhds_unique hL h, CZeta.zetaC_eq_zetaSeries s H0 H1 Hs,
    Cpw_eq_cpow (by positivity)]
  push_cast; rfl

end Principal

end TDLean.Spectral.CLPrincipal
