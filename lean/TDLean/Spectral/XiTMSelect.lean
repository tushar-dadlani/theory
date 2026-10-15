/-
  TDLean.Spectral.XiTMSelect

  ORACLE: spectral-theory/XiTMSelect.v

  WHAT THE ROCQ FILE PROVES.
  * `natsel f e`, `natsel_spec`: a selector `ℕ`-index with `f (natsel f e) < e` whenever some
    `n` has `f n < e` (Rocq: `sig_forall_dec` + `Rle_dec`; here `Nat.find`, which also makes
    the selected index the LEAST one, `natsel_le`);
  * `u0 = min 1 (1/(2e))`, `u0_pos`, `KR_pos`, `exp_half` (`0 ≤ u < u0 → eᵘ − 1 ≤ ½`);
  * in a section with `ZeroEnum ρ`, `Hlow`: `TM_ne0_disk` (if `KR r · Ttl M < u0` then the
    tail product `TM M` has no zero on `‖z‖ < r`, indeed `‖TM M z‖ ≥ ½` there);
  * `Msel r` (a function of the radius), `Msel_spec`, `TM_Msel_ne0` (`TM (Msel r)` is
    zero-free on `‖z‖ < r`).
  All 7 results and the definitions `natsel`, `u0`, `Msel` are ported with their names.

  BEYOND ROCQ. `TM_ge_half_disk` (the quantitative form `‖TM M z‖ ≥ ½`, on the closed disc),
  `natsel_le` (minimality), `TM_Msel_eq_hadProd` / `hadProd_Msel_ne0` (the selected tail is
  the canonical product `hadProd (rsh (Msel r))`, zero-free on the disc) and
  `Msel_tail_norm_ge` (consequently every zero `ρ_{Msel r + n + 1}` of the tail has modulus
  `≥ r`, via `XiTMHolo.TM_eq_zero_iff`).

  FINDINGS. All true as stated, none vacuous (`ZeroEnum` exists; `Hlow` is a theorem). The
  Rocq header's "Axiom-clean" is inaccurate as worded: `natsel` uses
  `ClassicalDedekindReals.sig_forall_dec`, which is an axiom of the Rocq standard library
  (as the header itself says further down). In Lean `natsel` is `Nat.find` on a classically
  decided proposition. Nothing about where the zeros of `ξ` lie.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiTMHolo

namespace TDLean.Spectral.XiTMSelect

open Filter Topology
open TDLean.Spectral.CInfProd (Pprod)
open TDLean.Spectral.XiZeroEnum (ZeroEnum)
open TDLean.Spectral.XiHadamardProd (Efac KR hadProd)
open TDLean.Spectral.XiTailProd (rsh Ttl)
open TDLean.Spectral.XiTMHolo (TM TM_spec)

/-! ## A. A selector for `ℕ`, from a real test -/

open Classical in
/-- ORACLE (definition): spectral-theory/XiTMSelect.v : natsel.
The least `n` with `f n < e` if there is one, else `0`. -/
noncomputable def natsel (f : ℕ → ℝ) (e : ℝ) : ℕ :=
  if h : ∃ n, f n < e then Nat.find h else 0

/-- ORACLE: spectral-theory/XiTMSelect.v : natsel_spec. -/
theorem natsel_spec (f : ℕ → ℝ) (e : ℝ) (hex : ∃ n, f n < e) : f (natsel f e) < e := by
  classical
  unfold natsel
  rw [dif_pos hex]
  exact Nat.find_spec hex

/-- **Beyond Rocq.** `natsel` picks the least admissible index. -/
theorem natsel_le (f : ℕ → ℝ) (e : ℝ) (n : ℕ) (hn : f n < e) : natsel f e ≤ n := by
  classical
  unfold natsel
  rw [dif_pos ⟨n, hn⟩]
  exact Nat.find_min' _ hn

/-! ## B. The smallness threshold -/

/-- ORACLE (definition): spectral-theory/XiTMSelect.v : u0. `min 1 (1/(2e))`. -/
noncomputable def u0 : ℝ := min 1 (2 * Real.exp 1)⁻¹

/-- ORACLE: spectral-theory/XiTMSelect.v : u0_pos. -/
theorem u0_pos : 0 < u0 := lt_min one_pos (by positivity)

/-- ORACLE: spectral-theory/XiTMSelect.v : KR_pos. -/
theorem KR_pos (r : ℝ) (hr : 0 < r) : 0 < KR r := by
  unfold KR; have := Real.exp_pos r; positivity

/-- ORACLE: spectral-theory/XiTMSelect.v : exp_half. `0 ≤ u < u0 → eᵘ − 1 ≤ ½`. -/
theorem exp_half (u : ℝ) (hu : 0 ≤ u) (hlt : u < u0) : Real.exp u - 1 ≤ 2⁻¹ := by
  have h1 : u ≤ 1 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have h2 : u < (2 * Real.exp 1)⁻¹ := lt_of_lt_of_le hlt (min_le_right _ _)
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  -- `eᵘ − 1 ≤ u eᵘ`, from `1 − u ≤ e^{−u}`
  have hm1 : Real.exp u - 1 ≤ u * Real.exp u := by
    have h := Real.add_one_le_exp (-u)
    have hpos := Real.exp_pos u
    have : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have hexp : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.2 h1
  have hs1 : u * Real.exp u ≤ u * Real.exp 1 := mul_le_mul_of_nonneg_left hexp hu
  have hs2 : u * Real.exp 1 ≤ (2 * Real.exp 1)⁻¹ * Real.exp 1 :=
    mul_le_mul_of_nonneg_right h2.le he1.le
  have hkey : (2 * Real.exp 1)⁻¹ * Real.exp 1 = 2⁻¹ := by field_simp
  linarith

/-! ## C. The tail product is zero-free once the tail sum is small -/

section Select

variable (rho : ℕ → ℂ) (Henum : ZeroEnum rho) (Hlow : ∀ n, 1 ≤ ‖rho n‖)

/-- **Beyond Rocq (quantitative form).** If `KR r · Ttl M < u0` then `‖TM M z‖ ≥ ½` on the
closed disc `‖z‖ ≤ r`. -/
theorem TM_ge_half_disk (r : ℝ) (hr : 0 < r) (M : ℕ) (hsm : KR r * Ttl rho M < u0) (z : ℂ)
    (hz : ‖z‖ ≤ r) : 2⁻¹ ≤ ‖TM rho Henum Hlow M z‖ := by
  have h0 : 0 ≤ KR r * Ttl rho M :=
    mul_nonneg (KR_pos r hr).le (XiTailProd.Ttl_nonneg rho Henum Hlow M)
  have hhalf := exp_half _ h0 hsm
  exact ge_of_tendsto (TM_spec rho Henum Hlow M z).norm (Eventually.of_forall fun k =>
    XiTailProd.tail_prod_ge rho Henum Hlow r hr M hhalf z hz k)

/-- ORACLE: spectral-theory/XiTMSelect.v : TM_ne0_disk.
If `KR r · Ttl M < u0`, then `TM M` has no zero on `‖z‖ < r`. -/
theorem TM_ne0_disk (r : ℝ) (hr : 0 < r) (M : ℕ) (hsm : KR r * Ttl rho M < u0) (z : ℂ)
    (hz : ‖z‖ < r) : TM rho Henum Hlow M z ≠ 0 := by
  intro h
  have := TM_ge_half_disk rho Henum Hlow r hr M hsm z hz.le
  rw [h, norm_zero] at this
  norm_num at this

/-! ## D. The selector -/

/-- ORACLE (definition): spectral-theory/XiTMSelect.v : Msel.
The least `M` with `KR r · Ttl M < u0`. -/
noncomputable def Msel (r : ℝ) : ℕ := natsel (fun n => KR r * Ttl rho n) u0

include Henum Hlow in
/-- ORACLE: spectral-theory/XiTMSelect.v : Msel_spec. -/
theorem Msel_spec (r : ℝ) (hr : 0 < r) : KR r * Ttl rho (Msel rho r) < u0 := by
  have hK := KR_pos r hr
  have hex : ∃ n, KR r * Ttl rho n < u0 := by
    obtain ⟨n, hn⟩ := XiTailProd.Ttl_small rho Henum Hlow (u0 / KR r) (div_pos u0_pos hK)
    refine ⟨n, ?_⟩
    rw [lt_div_iff₀ hK] at hn
    linarith
  exact natsel_spec (fun n => KR r * Ttl rho n) u0 hex

/-- ORACLE: spectral-theory/XiTMSelect.v : TM_Msel_ne0.
`TM (Msel r)` has no zero on `‖z‖ < r`. -/
theorem TM_Msel_ne0 (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ < r) :
    TM rho Henum Hlow (Msel rho r) z ≠ 0 :=
  TM_ne0_disk rho Henum Hlow r hr _ (Msel_spec rho Henum Hlow r hr) z hz

/-! ## Beyond Rocq: the selected tail is the canonical product -/

/-- `TM (Msel r) = hadProd (rsh (Msel r))`. -/
theorem TM_Msel_eq_hadProd (r : ℝ) :
    TM rho Henum Hlow (Msel rho r) = hadProd (rsh rho (Msel rho r)) :=
  XiTMHolo.TM_eq_hadProd rho Henum Hlow _

include Henum Hlow in
/-- The canonical tail product `∏'ₙ Efac z ρ_{Msel r + n + 1}` is zero-free on `‖z‖ < r`. -/
theorem hadProd_Msel_ne0 (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ < r) :
    hadProd (rsh rho (Msel rho r)) z ≠ 0 := by
  rw [← TM_Msel_eq_hadProd rho Henum Hlow r]
  exact TM_Msel_ne0 rho Henum Hlow r hr z hz

include Henum Hlow in
/-- Every term `ρ_{Msel r + n + 1}` of the selected tail has modulus `≥ r`. -/
theorem Msel_tail_norm_ge (r : ℝ) (hr : 0 < r) (n : ℕ) : r ≤ ‖rho (Msel rho r + n + 1)‖ := by
  by_contra h
  push_neg at h
  exact TM_Msel_ne0 rho Henum Hlow r hr _ h
    ((XiTMHolo.TM_eq_zero_iff rho Henum Hlow _ _).2 ⟨n, rfl⟩)

end Select

end TDLean.Spectral.XiTMSelect
