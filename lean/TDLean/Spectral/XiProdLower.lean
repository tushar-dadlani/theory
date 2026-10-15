/-
  TDLean.Spectral.XiProdLower

  ORACLE: spectral-theory/XiProdLower.v

  WHAT THE ROCQ FILE PROVES. A minimum-modulus estimate for the Hadamard product of `ξ` on a
  circle that misses the zeros. For an enumeration `ρ` of the zeros (`ZeroEnum ρ`) with
  `‖ρₙ‖ ≥ 1`, radii `1 ≤ r`, `2r ≤ rr ≤ 4r`, a gap `0 < del ≤ r`, a dyadic cut
  `10 rr ≤ 2^K < 20 rr`, and `‖w‖ = rr` at distance `≥ del` from every zero in `‖x‖ < 80r`:
  * `near_bound` (zeros with `‖x‖ < 2^K`): the near factors' product has modulus
    `≥ exp (Bxi(2^K) log(del/2^K) − rr · agrow · Aser K)` (count bound × sum bound);
  * `far_bound` (zeros with `‖x‖ ≥ 2^K`): modulus `≥ exp (−2rr² · agrow · 2(K+2)/2^K)`;
  * `prod_lower_N`: every partial product `∏_{k ≤ N} Efac w ρₖ` has modulus
    `≥ exp (LBexp rr del K)`; `xi_prod_lower`: so does every limit `Pw`;
  * `xi_prod_lower_circle`: given only `1 ≤ r`, such `rr, del, K` exist
    (`XiGoodRadius.xi_good_radius`, `CDyadicBracket.dyadic_bracket`), with
    `del ≥ r/(Bxi(80r) + 1)`.
  Plus the bookkeeping lemmas (`nearp_true/false`, `take_*`, `filt_*`, `Hrrpos`, `H2K`,
  `Hq0`, `Hq1`, `Hlnq`, `near_factor`, `far_factor`). All 20 results and the definitions
  `nearp`, `LBexp` are ported with their names (section variables become arguments).

  BEYOND ROCQ.
  * `xi_prod_lower_hadProd`: the limit is `hadProd ρ w = ∏'ₙ Efac w ρₙ`, so the bound reads
    `exp (LBexp rr del K) ≤ ‖hadProd ρ w‖`; `‖ρₙ‖ ≥ 1` is not needed (it holds for every
    `ZeroEnum`, `XiHadamardProd.zeroEnum_hadSeq`): `xi_prod_lower_circle_uncond`.
  * `cofactor_upper_circle`: the purpose stated in the Rocq header, carried out: with Hadamard's
    `ξ = e^{A+Bz} hadProd ρ` (`XiProdFactor.xi_hadamard`), on the good circle
    `‖e^{A+Bw}‖ · exp (LBexp rr del K) ≤ ‖ξ w‖`.

  FINDINGS. All true as stated; none vacuous: the seven circle hypotheses are jointly
  satisfiable for every `r ≥ 1` (`xi_prod_lower_circle` constructs them) and the limit `Pw`
  exists (`XiHadamardProd.hadProd_tendsto`). The section hypothesis `‖ρₙ‖ ≥ 1` is redundant
  (see above). The bound is explicit but crude (it is not claimed sharp). Nothing about where
  the zeros lie. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiProdLimit
import TDLean.Spectral.CEfacLower
import TDLean.Spectral.CListProdBound
import TDLean.Spectral.CDyadicBracket
import TDLean.Spectral.XiGoodRadius
import TDLean.Spectral.XiSumBounds
import TDLean.Spectral.XiZeroEnum

namespace TDLean.Spectral.XiProdLower

open Finset Filter Topology
open TDLean.Spectral.CInfProd (Pprod)
open TDLean.Spectral.XiZeroEnum (ZeroEnum takeN enum_is_zero)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiZeroDensity (Bxi XiPeel XiPeel_filter xi_count_peel)
open TDLean.Spectral.XiHgrow (agrow)
open TDLean.Spectral.CDyadicSum (sumlist invsq maxmod maxmod_ub)
open TDLean.Spectral.CDyadicSum2 (invmod Aser)
open TDLean.Spectral.XiSumBounds (xi_sum_inv1 xi_sum_tail)
open TDLean.Spectral.CListProdBound (prodR prodR_le_Wlist prodR_mult prodR_exp sumlist_scal
  prodR_const_ge pow_exp Wlist_filter_split)
open TDLean.Spectral.XiHadamardProd (Efac hadProd zeroEnum_hadSeq)
open TDLean.Spectral.XiProdFactor (Wlist Wlist_takeN)

/-- ORACLE (definition): spectral-theory/XiProdLower.v : nearp. `‖x‖ < 2^K`, as a `Bool`. -/
noncomputable def nearp (K : ℕ) (x : ℂ) : Bool := decide (‖x‖ < 2 ^ K)

/-- ORACLE: spectral-theory/XiProdLower.v : nearp_true. -/
theorem nearp_true (K : ℕ) (x : ℂ) (h : nearp K x = true) : ‖x‖ < 2 ^ K := by
  simpa [nearp] using h

/-- ORACLE: spectral-theory/XiProdLower.v : nearp_false. -/
theorem nearp_false (K : ℕ) (x : ℂ) (h : nearp K x = false) : 2 ^ K ≤ ‖x‖ := by
  simpa [nearp] using h

/-- ORACLE (definition): spectral-theory/XiProdLower.v : LBexp. The exponent of the bound:
`Bxi(2^K) log(del/2^K) − rr · agrow · Aser K − 2rr² · agrow · 2(K+2)/2^K`. -/
noncomputable def LBexp (rr del : ℝ) (K : ℕ) : ℝ :=
  Bxi (2 ^ K) * Real.log (del / 2 ^ K) - rr * (agrow * Aser K)
    - 2 * rr ^ 2 * (agrow * (2 * ((K : ℝ) + 2) / 2 ^ K))

/-! ## A. What every prefix list satisfies -/

section ProdLower

variable (rho : ℕ → ℂ) (Henum : ZeroEnum rho) (Hlow : ∀ n, 1 ≤ ‖rho n‖)

include Henum in
/-- ORACLE: spectral-theory/XiProdLower.v : take_peel. -/
theorem take_peel (N : ℕ) : XiPeel (takeN rho N) := Henum.2.2.1 N

include Henum in
/-- ORACLE: spectral-theory/XiProdLower.v : take_zero. -/
theorem take_zero (N : ℕ) (x : ℂ) (hx : x ∈ takeN rho N) : XiC x = 0 :=
  enum_is_zero rho Henum x N hx

include Hlow in
/-- ORACLE: spectral-theory/XiProdLower.v : take_low. -/
theorem take_low (N : ℕ) (x : ℂ) (hx : x ∈ takeN rho N) : 1 ≤ ‖x‖ := by
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx; exact Hlow n

include Hlow in
/-- ORACLE: spectral-theory/XiProdLower.v : take_ne0. -/
theorem take_ne0 (N : ℕ) (x : ℂ) (hx : x ∈ takeN rho N) : x ≠ 0 := fun h => by
  have := take_low rho Hlow N x hx; rw [h, norm_zero] at this; linarith

include Henum in
/-- ORACLE: spectral-theory/XiProdLower.v : filt_peel. -/
theorem filt_peel (p : ℂ → Bool) (N : ℕ) : XiPeel ((takeN rho N).filter p) :=
  XiPeel_filter p _ (take_peel rho Henum N)

/-- ORACLE: spectral-theory/XiProdLower.v : filt_in. -/
theorem filt_in (p : ℂ → Bool) (N : ℕ) (x : ℂ) (hx : x ∈ (takeN rho N).filter p) :
    x ∈ takeN rho N ∧ p x = true :=
  List.mem_filter.1 hx

/-! ## B. The near block -/

section Circle

variable (r rr del : ℝ) (K : ℕ) (w : ℂ) (Hr : 1 ≤ r) (Hrr1 : 2 * r ≤ rr) (Hrr2 : rr ≤ 4 * r)
  (Hdel0 : 0 < del) (Hdelr : del ≤ r) (HK1 : 10 * rr ≤ 2 ^ K) (HK2 : (2 : ℝ) ^ K < 20 * rr)
  (Hw : ‖w‖ = rr) (Hgap : ∀ x, XiC x = 0 → ‖x‖ < 80 * r → del ≤ ‖w - x‖)

include Hr Hrr1 in
/-- ORACLE: spectral-theory/XiProdLower.v : Hrrpos. -/
theorem Hrrpos : 0 < rr := by linarith

/-- ORACLE: spectral-theory/XiProdLower.v : H2K. -/
theorem H2K : (0 : ℝ) < 2 ^ K := by positivity

include Hdel0 in
/-- ORACLE: spectral-theory/XiProdLower.v : Hq0. -/
theorem Hq0 : 0 < del / 2 ^ K := by positivity

include Hr Hrr1 Hdelr HK1 in
/-- ORACLE: spectral-theory/XiProdLower.v : Hq1. -/
theorem Hq1 : del / 2 ^ K ≤ 1 := by
  rw [div_le_one (H2K K)]; linarith

include Hr Hrr1 Hdel0 Hdelr HK1 in
/-- ORACLE: spectral-theory/XiProdLower.v : Hlnq. -/
theorem Hlnq : Real.log (del / 2 ^ K) ≤ 0 :=
  Real.log_nonpos (Hq0 del K Hdel0).le (Hq1 r rr del K Hr Hrr1 Hdelr HK1)

include Henum Hlow Hdel0 HK2 Hrr2 Hw Hgap in
/-- ORACLE: spectral-theory/XiProdLower.v : near_factor.
Every near zero contributes at least `(del/2^K) · e^{−rr/‖x‖}`. -/
theorem near_factor (N : ℕ) (x : ℂ) (hx : x ∈ (takeN rho N).filter (nearp K)) :
    0 ≤ del / 2 ^ K * Real.exp (-rr * invmod x) ∧
      del / 2 ^ K * Real.exp (-rr * invmod x) ≤ ‖Efac w x‖ := by
  obtain ⟨hin, hp⟩ := filt_in rho (nearp K) N x hx
  have hsmall := nearp_true K x hp
  have hlow1 := take_low rho Hlow N x hin
  have hne := take_ne0 rho Hlow N x hin
  have hq0 := Hq0 del K Hdel0
  refine ⟨by positivity, ?_⟩
  refine le_trans ?_ (CEfacLower.Efac_lower_near w x hne)
  have hd : del ≤ ‖x - w‖ := by
    rw [norm_sub_rev]; exact Hgap x (take_zero rho Henum N x hin) (by linarith)
  have hq2 : del / 2 ^ K ≤ ‖x - w‖ / ‖x‖ :=
    div_le_div₀ (norm_nonneg _) hd (by linarith) hsmall.le
  have hex : Real.exp (-rr * invmod x) = Real.exp (-(‖w‖ / ‖x‖)) := by
    rw [Hw, invmod]; ring_nf
  rw [hex]
  exact mul_le_mul_of_nonneg_right hq2 (Real.exp_pos _).le

include Henum Hlow Hr Hrr1 Hrr2 Hdel0 Hdelr HK1 HK2 Hw Hgap in
/-- ORACLE: spectral-theory/XiProdLower.v : near_bound. -/
theorem near_bound (N : ℕ) :
    Real.exp (Bxi (2 ^ K) * Real.log (del / 2 ^ K) - rr * (agrow * Aser K))
      ≤ ‖Wlist ((takeN rho N).filter (nearp K)) w‖ := by
  set l := (takeN rho N).filter (nearp K)
  have hq0 := Hq0 del K Hdel0
  have hlnq := Hlnq r rr del K Hr Hrr1 Hdel0 Hdelr HK1
  have hrr := Hrrpos r rr Hr Hrr1
  have hprod : prodR (fun x => del / 2 ^ K * Real.exp (-rr * invmod x)) l ≤ ‖Wlist l w‖ :=
    prodR_le_Wlist _ l w fun x hx =>
      near_factor rho Henum Hlow r rr del K w Hrr2 Hdel0 HK2 Hw Hgap N x hx
  rw [prodR_mult (fun _ => del / 2 ^ K) (fun x => Real.exp (-rr * invmod x)) l,
    prodR_exp (fun x => -rr * invmod x) l, sumlist_scal (-rr) invmod l] at hprod
  have hcnt : (l.length : ℝ) ≤ Bxi (2 ^ K) :=
    xi_count_peel _ l (H2K K) (filt_peel rho Henum _ N) fun x hx =>
      nearp_true K x (filt_in rho _ N x hx).2
  have hcst : Real.exp (Bxi (2 ^ K) * Real.log (del / 2 ^ K))
      ≤ prodR (fun _ : ℂ => del / 2 ^ K) l := by
    refine le_trans ?_ (prodR_const_ge _ l _ hq0 fun _ _ => le_rfl)
    rw [pow_exp _ _ hq0]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hcnt hlnq)
  have hsum : sumlist invmod l ≤ agrow * Aser K :=
    xi_sum_inv1 K l (filt_peel rho Henum _ N)
      (fun x hx => take_zero rho Henum N x (filt_in rho _ N x hx).1)
      fun x hx => ⟨take_low rho Hlow N x (filt_in rho _ N x hx).1,
        nearp_true K x (filt_in rho _ N x hx).2⟩
  have hexp : Real.exp (-rr * (agrow * Aser K)) ≤ Real.exp (-rr * sumlist invmod l) :=
    Real.exp_le_exp.2 (by nlinarith)
  refine le_trans ?_ hprod
  rw [sub_eq_add_neg, Real.exp_add, neg_mul_eq_neg_mul]
  exact mul_le_mul hcst hexp (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hcst)

/-! ## C. The far block -/

include Hlow HK1 Hw in
/-- ORACLE: spectral-theory/XiProdLower.v : far_factor. -/
theorem far_factor (N : ℕ) (x : ℂ) (hx : x ∈ (takeN rho N).filter fun y => !nearp K y) :
    0 ≤ Real.exp (-(2 * rr ^ 2) * invsq x) ∧
      Real.exp (-(2 * rr ^ 2) * invsq x) ≤ ‖Efac w x‖ := by
  obtain ⟨hin, hp⟩ := filt_in rho _ N x hx
  have hbig := nearp_false K x (by simpa using hp)
  have hne := take_ne0 rho Hlow N x hin
  refine ⟨(Real.exp_pos _).le, ?_⟩
  have hfar : 10 * ‖w‖ ≤ ‖x‖ := by rw [Hw]; linarith
  have heq : -(2 * rr ^ 2) * invsq x = -(2 * ‖w‖ ^ 2 / ‖x‖ ^ 2) := by
    rw [Hw, invsq]; ring
  rw [heq]
  exact CEfacLower.Efac_lower_far w x hne hfar

include Henum Hlow Hr Hrr1 HK1 Hw in
/-- ORACLE: spectral-theory/XiProdLower.v : far_bound. -/
theorem far_bound (N : ℕ) :
    Real.exp (-(2 * rr ^ 2) * (agrow * (2 * ((K : ℝ) + 2) / 2 ^ K)))
      ≤ ‖Wlist ((takeN rho N).filter fun y => !nearp K y) w‖ := by
  set l := (takeN rho N).filter fun y => !nearp K y
  have hprod : prodR (fun x => Real.exp (-(2 * rr ^ 2) * invsq x)) l ≤ ‖Wlist l w‖ :=
    prodR_le_Wlist _ l w fun x hx => far_factor rho Hlow rr K w HK1 Hw N x hx
  rw [prodR_exp (fun x => -(2 * rr ^ 2) * invsq x) l,
    sumlist_scal (-(2 * rr ^ 2)) invsq l] at hprod
  have hsum : sumlist invsq l ≤ agrow * (2 * ((K : ℝ) + 2) / 2 ^ K) := by
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (maxmod l) (by norm_num : (1 : ℝ) < 2)
    refine xi_sum_tail K (max K M) (le_max_left _ _) l (filt_peel rho Henum _ N)
      (fun x hx => take_zero rho Henum N x (filt_in rho _ N x hx).1) fun x hx => ⟨?_, ?_⟩
    · exact nearp_false K x (by simpa using (filt_in rho _ N x hx).2)
    · exact lt_of_le_of_lt (maxmod_ub l x hx)
        (lt_of_lt_of_le hM (CDyadicBracket.pow2_mono M _ (le_max_right _ _)))
  refine le_trans (Real.exp_le_exp.2 ?_) hprod
  have hrr := Hrrpos r rr Hr Hrr1
  nlinarith

/-! ## D. Every truncation, then the limit -/

include Henum Hlow Hr Hrr1 Hrr2 Hdel0 Hdelr HK1 HK2 Hw Hgap in
/-- ORACLE: spectral-theory/XiProdLower.v : prod_lower_N.
`exp (LBexp rr del K) ≤ ‖∏_{k ≤ N} Efac w ρₖ‖` for every `N`. -/
theorem prod_lower_N (N : ℕ) :
    Real.exp (LBexp rr del K) ≤ ‖Pprod (fun k => Efac w (rho k)) N‖ := by
  rw [← Wlist_takeN rho w N, Wlist_filter_split (nearp K) _ w, norm_mul]
  have e : LBexp rr del K = (Bxi (2 ^ K) * Real.log (del / 2 ^ K) - rr * (agrow * Aser K))
      + -(2 * rr ^ 2) * (agrow * (2 * ((K : ℝ) + 2) / 2 ^ K)) := by
    unfold LBexp; ring
  rw [e, Real.exp_add]
  exact mul_le_mul
    (near_bound rho Henum Hlow r rr del K w Hr Hrr1 Hrr2 Hdel0 Hdelr HK1 HK2 Hw Hgap _)
    (far_bound rho Henum Hlow r rr K w Hr Hrr1 HK1 Hw _) (Real.exp_pos _).le (norm_nonneg _)

include Henum Hlow Hr Hrr1 Hrr2 Hdel0 Hdelr HK1 HK2 Hw Hgap in
/-- ORACLE: spectral-theory/XiProdLower.v : xi_prod_lower.
Every limit `Pw` of the partial products has `exp (LBexp rr del K) ≤ ‖Pw‖`. -/
theorem xi_prod_lower (Pw : ℂ)
    (HP : Tendsto (Pprod fun k => Efac w (rho k)) atTop (𝓝 Pw)) :
    Real.exp (LBexp rr del K) ≤ ‖Pw‖ :=
  XiProdLimit.CUn_cv_mod_ge _ _ _ 0 HP fun n _ =>
    prod_lower_N rho Henum Hlow r rr del K w Hr Hrr1 Hrr2 Hdel0 Hdelr HK1 HK2 Hw Hgap n

end Circle

end ProdLower

/-! ## The packaged form: the caller supplies only the radius -/

/-- ORACLE: spectral-theory/XiProdLower.v : xi_prod_lower_circle.
For `r ≥ 1` there are `rr ∈ [2r, 4r]`, `del ∈ (0, r]` with `del ≥ r/(Bxi(80r)+1)`, and `K`
with `10 rr ≤ 2^K < 20 rr`, such that on `‖w‖ = rr` every limit `Pw` of the partial
products satisfies `exp (LBexp rr del K) ≤ ‖Pw‖`. -/
theorem xi_prod_lower_circle (rho : ℕ → ℂ) (Henum : ZeroEnum rho) (Hlow : ∀ n, 1 ≤ ‖rho n‖)
    (r : ℝ) (Hr : 1 ≤ r) :
    ∃ (rr del : ℝ) (K : ℕ), 2 * r ≤ rr ∧ rr ≤ 4 * r ∧ 0 < del ∧ del ≤ r ∧
      r / (Bxi (80 * r) + 1) ≤ del ∧ 10 * rr ≤ 2 ^ K ∧ (2 : ℝ) ^ K < 20 * rr ∧
      ∀ w : ℂ, ‖w‖ = rr → ∀ Pw : ℂ,
        Tendsto (Pprod fun k => Efac w (rho k)) atTop (𝓝 Pw) →
          Real.exp (LBexp rr del K) ≤ ‖Pw‖ := by
  obtain ⟨rr, del, Hlo, Hhi, Hd0, Hdr, Hdb, Hgap⟩ :=
    XiGoodRadius.xi_good_radius r (80 * r) (by linarith) (by linarith)
  obtain ⟨K, HK1, HK2⟩ := CDyadicBracket.dyadic_bracket (10 * rr) (by linarith)
  refine ⟨rr, del, K, Hlo, Hhi, Hd0, Hdr, Hdb, HK1, by linarith, fun w Hw Pw HP => ?_⟩
  exact xi_prod_lower rho Henum Hlow r rr del K w Hr Hlo Hhi Hd0 Hdr HK1 (by linarith) Hw
    (fun x hx hm => Hgap x hx hm w Hw) Pw HP

/-! ## Beyond Rocq: the bound for `hadProd`, and for Hadamard's cofactor -/

/-- **Minimum modulus of the canonical product** on a good circle: for every `ZeroEnum ρ`
(no `‖ρₙ‖ ≥ 1` hypothesis), `exp (LBexp rr del K) ≤ ‖hadProd ρ w‖`. -/
theorem xi_prod_lower_hadProd (rho : ℕ → ℂ) (Henum : ZeroEnum rho) (r rr del : ℝ) (K : ℕ)
    (w : ℂ) (Hr : 1 ≤ r) (Hrr1 : 2 * r ≤ rr) (Hrr2 : rr ≤ 4 * r) (Hdel0 : 0 < del)
    (Hdelr : del ≤ r) (HK1 : 10 * rr ≤ 2 ^ K) (HK2 : (2 : ℝ) ^ K < 20 * rr) (Hw : ‖w‖ = rr)
    (Hgap : ∀ x, XiC x = 0 → ‖x‖ < 80 * r → del ≤ ‖w - x‖) :
    Real.exp (LBexp rr del K) ≤ ‖hadProd rho w‖ :=
  xi_prod_lower rho Henum (zeroEnum_hadSeq Henum).1 r rr del K w Hr Hrr1 Hrr2 Hdel0 Hdelr HK1
    HK2 Hw Hgap _ (XiHadamardProd.hadProd_tendsto (zeroEnum_hadSeq Henum) w)

/-- `xi_prod_lower_circle` for `hadProd`, without `‖ρₙ‖ ≥ 1`. -/
theorem xi_prod_lower_circle_uncond (rho : ℕ → ℂ) (Henum : ZeroEnum rho) (r : ℝ)
    (Hr : 1 ≤ r) :
    ∃ (rr del : ℝ) (K : ℕ), 2 * r ≤ rr ∧ rr ≤ 4 * r ∧ 0 < del ∧ del ≤ r ∧
      r / (Bxi (80 * r) + 1) ≤ del ∧ 10 * rr ≤ 2 ^ K ∧ (2 : ℝ) ^ K < 20 * rr ∧
      ∀ w : ℂ, ‖w‖ = rr → Real.exp (LBexp rr del K) ≤ ‖hadProd rho w‖ := by
  obtain ⟨rr, del, K, h1, h2, h3, h4, h5, h6, h7, h⟩ :=
    xi_prod_lower_circle rho Henum (zeroEnum_hadSeq Henum).1 r Hr
  exact ⟨rr, del, K, h1, h2, h3, h4, h5, h6, h7, fun w Hw =>
    h w Hw _ (XiHadamardProd.hadProd_tendsto (zeroEnum_hadSeq Henum) w)⟩

/-- **The denominator bound for Hadamard's cofactor**: if `ξ = e^{A+Bz} hadProd ρ`
(`XiProdFactor.xi_hadamard`), then on the good circle
`‖e^{A+Bw}‖ · exp (LBexp rr del K) ≤ ‖ξ w‖`. -/
theorem cofactor_upper_circle (rho : ℕ → ℂ) (Henum : ZeroEnum rho) (A B : ℂ)
    (hAB : ∀ z, XiC z = Complex.exp (A + B * z) * hadProd rho z) (r : ℝ) (Hr : 1 ≤ r) :
    ∃ (rr del : ℝ) (K : ℕ), 2 * r ≤ rr ∧ rr ≤ 4 * r ∧ 0 < del ∧ 10 * rr ≤ 2 ^ K ∧
      ∀ w : ℂ, ‖w‖ = rr →
        ‖Complex.exp (A + B * w)‖ * Real.exp (LBexp rr del K) ≤ ‖XiC w‖ := by
  obtain ⟨rr, del, K, h1, h2, h3, -, -, h6, -, h⟩ := xi_prod_lower_circle_uncond rho Henum r Hr
  refine ⟨rr, del, K, h1, h2, h3, h6, fun w Hw => ?_⟩
  rw [hAB, norm_mul]
  exact mul_le_mul_of_nonneg_left (h w Hw) (norm_nonneg _)

end TDLean.Spectral.XiProdLower
