/-
  TDLean.Spectral.XiTailProd

  ORACLE: spectral-theory/XiTailProd.v

  WHAT THE ROCQ FILE PROVES. In a section with `ρ` an enumeration of the zeros of `ξ`
  (`ZeroEnum ρ`) and `Hlow : ∀ n, 1 ≤ ‖ρₙ‖`, for the shifted tail `rsh M n = ρ (M + n + 1)`:
  * `rsh_low`, `invsq_nonneg`; `Tsum_cv`/`Tsum`/`Tsum_spec` (the limit `∑ₙ 1/‖ρₙ‖²`);
    `Ttl M = Tsum − ∑_{n ≤ M} 1/‖ρₙ‖²`, `Ttl_nonneg`, `rsh_sum` (the shifted partial sums are
    capped by `Ttl M`), `sum_invsq_mono`, `Ttl_decr`, `Ttl_small` (`Ttl M < ε` for some `M`);
  * `tail_prod_cv`: the tail partial products `∏_{j ≤ k} Efac z (rsh M j)` converge;
  * `tail_prod_near1`: `‖∏_{j ≤ k} Efac z (rsh M j) − 1‖ ≤ exp (KR Rr · Ttl M) − 1` on `‖z‖ ≤ Rr`;
  * `tail_prod_ge`: hence `≥ ½` in modulus once `exp (KR Rr · Ttl M) − 1 ≤ ½`;
  * `tail_prod_unif`: and they converge uniformly on `‖z‖ ≤ Rr` to any pointwise limit.
  All 11 results and the definitions `rsh`, `Tsum_cv`, `Tsum`, `Ttl`, `tail_prod_cv` are
  ported (the Rocq `sig`s become `∃`, `Tsum` is `∑'`), each by instantiating the `_gen`
  results of `XiHadamardProd`/`XiHadamardUnif` at `rsh M` with cap `Ttl M`, as in Rocq.

  BEYOND ROCQ. `Hlow_of_enum` (the section hypothesis `Hlow` is a theorem for every
  `ZeroEnum`: `XiHadamardProd.zeroEnum_hadSeq`); `Ttl_eq_tsum` (`Ttl M = ∑'ₙ 1/‖rsh M n‖²`),
  `Ttl_tendsto` (`Ttl M → 0`); `rsh_eq_shift`, `tail_prod_tendsto` (the tail limit is
  `hadProd (rsh M) z`), `hadProd_head_tail` (`hadProd ρ z = Pprod_M z · hadProd (rsh M) z`),
  `tail_tendstoUniformlyOn` (mathlib's `TendstoUniformlyOn` on `closedBall 0 Rr`),
  `tail_small_eventually` (the hypothesis of `tail_prod_ge` holds for all large `M`, so it is
  not vacuous) and `tail_hadProd_ge` (`‖hadProd (rsh M) z‖ ≥ ½` there).

  FINDINGS. All true as stated, none vacuous (`ZeroEnum` exists:
  `XiZeroEnum.zeroEnum_exists`). The header's plan `H := Hcof M · T_M⁻¹` (an entire zero-free
  `H` with `ξ = H · hadProd`) is NOT carried out in this file; it is proved in Lean as
  `XiHadamardProd.xi_eq_hadProd_mul`, and Hadamard's `H = e^{A+Bz}` as
  `XiProdFactor.xi_hadamard`. Nothing about where the zeros lie.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiHadamardUnif
import TDLean.Spectral.XiProdFactor

namespace TDLean.Spectral.XiTailProd

open Finset Filter Topology Metric
open TDLean.Spectral.CInfProd (Pprod)
open TDLean.Spectral.CDyadicSum (invsq)
open TDLean.Spectral.XiZeroEnum (ZeroEnum)
open TDLean.Spectral.XiHgrow (agrow)
open TDLean.Spectral.XiHadamardProd (Efac KR KR_nonneg hadProd HadSeq zeroEnum_hadSeq)

section TailProd

variable (rho : ℕ → ℂ) (Henum : ZeroEnum rho) (Hlow : ∀ n, 1 ≤ ‖rho n‖)

/-- ORACLE (definition): spectral-theory/XiTailProd.v : rsh. The shifted tail `ρ (M + n + 1)`. -/
def rsh (M : ℕ) : ℕ → ℂ := fun n => rho (M + n + 1)

include Hlow in
/-- ORACLE: spectral-theory/XiTailProd.v : rsh_low. -/
theorem rsh_low (M n : ℕ) : 1 ≤ ‖rsh rho M n‖ := Hlow _

include Hlow in
/-- ORACLE: spectral-theory/XiTailProd.v : invsq_nonneg. -/
theorem invsq_nonneg (n : ℕ) : 0 ≤ invsq (rho n) := (XiHadamardUnif.invsq_pos rho Hlow n).le

/-- ORACLE (definition): spectral-theory/XiTailProd.v : Tsum. `∑ₙ 1/‖ρₙ‖²`. -/
noncomputable def Tsum : ℝ := ∑' n, invsq (rho n)

include Henum Hlow in
/-- ORACLE: spectral-theory/XiTailProd.v : Tsum_spec. -/
theorem Tsum_spec :
    Tendsto (fun N => ∑ n ∈ range (N + 1), invsq (rho n)) atTop (𝓝 (Tsum rho)) :=
  XiHadamardUnif.Ssum_spec rho Hlow (4 * agrow)
    (XiHadamardUnif.enum_invsq_bound rho Henum Hlow)

include Henum Hlow in
/-- ORACLE: spectral-theory/XiTailProd.v : Tsum_cv. (A Rocq `sig`, here `∃`.) -/
theorem Tsum_cv : ∃ T, Tendsto (fun N => ∑ n ∈ range (N + 1), invsq (rho n)) atTop (𝓝 T) :=
  ⟨_, Tsum_spec rho Henum Hlow⟩

/-- ORACLE (definition): spectral-theory/XiTailProd.v : Ttl. `Tsum − ∑_{n ≤ M} 1/‖ρₙ‖²`. -/
noncomputable def Ttl (M : ℕ) : ℝ := Tsum rho - ∑ n ∈ range (M + 1), invsq (rho n)

include Hlow in
/-- ORACLE: spectral-theory/XiTailProd.v : sum_invsq_mono. -/
theorem sum_invsq_mono (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ range (a + 1), invsq (rho n) ≤ ∑ n ∈ range (b + 1), invsq (rho n) :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
    fun n _ _ => invsq_nonneg rho Hlow n

include Henum Hlow in
/-- ORACLE: spectral-theory/XiTailProd.v : Ttl_nonneg. -/
theorem Ttl_nonneg (M : ℕ) : 0 ≤ Ttl rho M := by
  have hmono : Monotone fun N => ∑ n ∈ range (N + 1), invsq (rho n) :=
    fun a b h => sum_invsq_mono rho Hlow a b h
  unfold Ttl; linarith [hmono.ge_of_tendsto (Tsum_spec rho Henum Hlow) M]

include Henum Hlow in
/-- ORACLE: spectral-theory/XiTailProd.v : rsh_sum.
The shifted enumeration's partial sums are capped by the tail `Ttl M`. -/
theorem rsh_sum (M N : ℕ) : ∑ n ∈ range (N + 1), invsq (rsh rho M n) ≤ Ttl rho M :=
  XiHadamardUnif.shift_invsq_tail rho (Tsum rho) M (invsq_nonneg rho Hlow)
    (Tsum_spec rho Henum Hlow) N

include Hlow in
/-- ORACLE: spectral-theory/XiTailProd.v : Ttl_decr. -/
theorem Ttl_decr (M N : ℕ) (h : M ≤ N) : Ttl rho N ≤ Ttl rho M := by
  unfold Ttl; linarith [sum_invsq_mono rho Hlow M N h]

include Henum Hlow in
/-- **Beyond Rocq.** `Ttl M → 0`. -/
theorem Ttl_tendsto : Tendsto (Ttl rho) atTop (𝓝 0) := by
  have := (tendsto_const_nhds (x := Tsum rho)).sub (Tsum_spec rho Henum Hlow)
  simpa [Ttl] using this

include Henum Hlow in
/-- ORACLE: spectral-theory/XiTailProd.v : Ttl_small. -/
theorem Ttl_small (eps : ℝ) (heps : 0 < eps) : ∃ M, Ttl rho M < eps :=
  ((Ttl_tendsto rho Henum Hlow).eventually (gt_mem_nhds heps)).exists

include Henum Hlow in
/-- ORACLE: spectral-theory/XiTailProd.v : tail_prod_cv.
The tail partial products converge pointwise. (A Rocq `sig`, here `∃`.) -/
theorem tail_prod_cv (M : ℕ) (z : ℂ) :
    ∃ P : ℂ, Tendsto (Pprod fun j => Efac z (rsh rho M j)) atTop (𝓝 P) :=
  XiHadamardProd.hadamard_prod_cv_gen (rsh rho M) (Ttl rho M) (rsh_low rho Hlow M)
    (rsh_sum rho Henum Hlow M) z

/-! ## A. The tail products stay near `1`, uniformly on the disc -/

include Henum Hlow in
/-- ORACLE: spectral-theory/XiTailProd.v : tail_prod_near1.
`‖∏_{j ≤ k} Efac z (rsh M j) − 1‖ ≤ exp (KR Rr · Ttl M) − 1` for `‖z‖ ≤ Rr`. -/
theorem tail_prod_near1 (Rr : ℝ) (HR : 0 < Rr) (M : ℕ) (z : ℂ) (hz : ‖z‖ ≤ Rr) (k : ℕ) :
    ‖Pprod (fun j => Efac z (rsh rho M j)) k - 1‖ ≤ Real.exp (KR Rr * Ttl rho M) - 1 :=
  XiHadamardUnif.Pprod_near1 (rsh rho M) (rsh_low rho Hlow M) (Ttl rho M)
    (rsh_sum rho Henum Hlow M) Rr HR z hz k

/-! ## B. Hence bounded away from `0` once the tail is small -/

include Henum Hlow in
/-- ORACLE: spectral-theory/XiTailProd.v : tail_prod_ge. -/
theorem tail_prod_ge (Rr : ℝ) (HR : 0 < Rr) (M : ℕ)
    (hsmall : Real.exp (KR Rr * Ttl rho M) - 1 ≤ 2⁻¹) (z : ℂ) (hz : ‖z‖ ≤ Rr) (k : ℕ) :
    2⁻¹ ≤ ‖Pprod (fun j => Efac z (rsh rho M j)) k‖ := by
  have hb := tail_prod_near1 rho Henum Hlow Rr HR M z hz k
  have hd := norm_sub_norm_le (1 : ℂ) (Pprod (fun j => Efac z (rsh rho M j)) k)
  rw [norm_one, norm_sub_rev] at hd
  linarith

/-! ## C. And converge uniformly on the disc -/

include Henum Hlow in
/-- ORACLE: spectral-theory/XiTailProd.v : tail_prod_unif.
If the tail products converge pointwise to `P`, they converge uniformly on `‖z‖ ≤ Rr`. -/
theorem tail_prod_unif (Rr : ℝ) (HR : 0 < Rr) (M : ℕ) (P : ℂ → ℂ)
    (HP : ∀ z, Tendsto (Pprod fun j => Efac z (rsh rho M j)) atTop (𝓝 (P z)))
    (eps : ℝ) (heps : 0 < eps) :
    ∃ N, ∀ n, N ≤ n → ∀ z, ‖z‖ ≤ Rr →
      ‖Pprod (fun j => Efac z (rsh rho M j)) n - P z‖ < eps :=
  XiHadamardUnif.hadamard_prod_unif (rsh rho M) (rsh_low rho Hlow M) (Ttl rho M)
    (rsh_sum rho Henum Hlow M) Rr HR P HP eps heps

end TailProd

/-! ## Beyond Rocq: identifications with `hadProd` and mathlib -/

section Beyond

variable {rho : ℕ → ℂ} (Henum : ZeroEnum rho)

include Henum in
/-- The section hypothesis `Hlow` holds for every enumeration of the zeros of `ξ`. -/
theorem Hlow_of_enum : ∀ n, 1 ≤ ‖rho n‖ := (zeroEnum_hadSeq Henum).1

/-- `rsh M` is mathlib's shift `n ↦ ρ (n + (M + 1))`. -/
theorem rsh_eq_shift (M : ℕ) : rsh rho M = fun n => rho (n + (M + 1)) :=
  funext fun n => by unfold rsh; congr 1; omega

include Henum in
theorem hadSeq_rsh (M : ℕ) : HadSeq (rsh rho M) := by
  rw [rsh_eq_shift]; exact (zeroEnum_hadSeq Henum).shift (M + 1)

include Henum in
/-- `Ttl M = ∑'ₙ 1/‖ρ (M + n + 1)‖²`. -/
theorem Ttl_eq_tsum (M : ℕ) : Ttl rho M = ∑' n, invsq (rsh rho M n) := by
  have hs : Summable fun n => invsq (rho n) := by
    simpa [invsq] using (zeroEnum_hadSeq Henum).2
  have := hs.sum_add_tsum_nat_add (M + 1)
  rw [Ttl, Tsum, ← this, rsh_eq_shift]; ring

include Henum in
/-- The tail partial products converge to `hadProd (rsh M) z`. -/
theorem tail_prod_tendsto (M : ℕ) (z : ℂ) :
    Tendsto (Pprod fun j => Efac z (rsh rho M j)) atTop (𝓝 (hadProd (rsh rho M) z)) :=
  XiHadamardProd.hadProd_tendsto (hadSeq_rsh Henum M) z

include Henum in
/-- **Head times tail**: `hadProd ρ z = (∏_{k ≤ M} Efac z ρₖ) · hadProd (rsh M) z`. -/
theorem hadProd_head_tail (M : ℕ) (z : ℂ) :
    hadProd rho z = Pprod (fun k => Efac z (rho k)) M * hadProd (rsh rho M) z := by
  rw [XiHadamardProd.hadProd_split (zeroEnum_hadSeq Henum) (M + 1) z, rsh_eq_shift]; rfl

include Henum in
/-- The tail products converge to `hadProd (rsh M)` in mathlib's `TendstoUniformlyOn`
on every closed disc. -/
theorem tail_tendstoUniformlyOn (Rr : ℝ) (HR : 0 < Rr) (M : ℕ) :
    TendstoUniformlyOn (fun n z => Pprod (fun j => Efac z (rsh rho M j)) n)
      (hadProd (rsh rho M)) atTop (closedBall 0 Rr) :=
  (XiHadamardUnif.hadamard_prod_unif_iff _ _ Rr).1 fun eps heps =>
    tail_prod_unif rho Henum (Hlow_of_enum Henum) Rr HR M _ (tail_prod_tendsto Henum M) eps heps

include Henum in
/-- The hypothesis of `tail_prod_ge` holds for all large `M` (it is not vacuous). -/
theorem tail_small_eventually (Rr : ℝ) :
    ∀ᶠ M in atTop, Real.exp (KR Rr * Ttl rho M) - 1 ≤ 2⁻¹ := by
  have h : Tendsto (fun M => Real.exp (KR Rr * Ttl rho M) - 1) atTop (𝓝 0) := by
    have := ((Ttl_tendsto rho Henum (Hlow_of_enum Henum)).const_mul (KR Rr)).rexp.sub_const 1
    simpa using this
  exact h.eventually (ge_mem_nhds (by norm_num))

include Henum in
/-- Once the tail is small, the infinite tail product has modulus `≥ ½` on the disc. -/
theorem tail_hadProd_ge (Rr : ℝ) (HR : 0 < Rr) (M : ℕ)
    (hsmall : Real.exp (KR Rr * Ttl rho M) - 1 ≤ 2⁻¹) (z : ℂ) (hz : ‖z‖ ≤ Rr) :
    2⁻¹ ≤ ‖hadProd (rsh rho M) z‖ :=
  ge_of_tendsto (tail_prod_tendsto Henum M z).norm (Eventually.of_forall fun k =>
    tail_prod_ge rho Henum (Hlow_of_enum Henum) Rr HR M hsmall z hz k)

end Beyond

end TDLean.Spectral.XiTailProd
