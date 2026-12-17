/-
  TDLean.Constructive.CxBSDTh6 -- **BSD-5: the lattice identity `H·G = A·S + S·A`** (theta
  transformation of the CM form of `y² = x³ − x`, step 6).

  UNCONDITIONAL. With the two-sided series of `Cx.latG`, `Cx.latH`, `Cx.latA`, `Cx.latS` at `y ≥ 1/(L+1)`:
  * **`Cx.lattice_bi`**: `H·G = A·S + S·A`, i.e. (with `q = e^{−πy}`)
    `(Σ_b (−1)^b(2b+1) q^{(2b+1)²})(Σ_a q^{(2a+1)²}) = 2 (Σ_c (−1)^c q^{8c²})(Σ_c (−1)^c(2c+1) q^{2(2c+1)²})`.
  The proof is the double-series computation described in `CxBSDTh5`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDTh5
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section Lat

variable {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y)

theorem latT_split (y : R) (a b : Int) : Eqv (latT y a b) (latH y b * latG y a) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_trans (gq_congr y (Int.add_comm _ _)) (eqv_symm (gq_mul y _ _))))
    (eqv_symm (mul_assoc _ _ _))

include hy in
theorem lat_inner (b : Int) :
    Eqv (bzs (fun a => latT y a b) (zd_latT hy b)) (latH y b * bzs (latG y) (zd_latG hy)) :=
  eqv_trans (bzs_congr _ (zd_cmul (latH y b) (zd_latG hy)) fun a => latT_split y a b) (bzs_cmul _ _ _)

include hy in
theorem zd_latRL : BZD (fun b => bzs (fun a => latT y a b) (zd_latT hy b))
    (cxM (bzs (latG y) (zd_latG hy)) * (2 * latKO L)) 0 :=
  zd_of_eqv (zd_mulc _ (zd_latH hy)) (lat_inner hy)

/-- The sheared rows and columns. -/
abbrev latSh (y : R) (b d : Int) : Cx := latT y (d + b) b

theorem bneg_zero_alg (a X : Cx) (h : Eqv X (ofR (R.ofQ 0))) : Eqv (a + -(X)) a :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects h)) (CE.eqv [a] (e1 := .add (.var 0) (.neg (.const 0)))
    (e2 := .var 0) (fun v => by cering) (fun v => by cering))

theorem bmul_zero_alg (a X : Cx) (h : Eqv X (ofR (R.ofQ 0))) : Eqv (a * X) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects (eqv_refl _) h) (CE.eqv [a] (e1 := .mul (.var 0) (.const 0))
    (e2 := .const 0) (fun v => by cering) (fun v => by cering))

include hy in
theorem latZ_sum : Eqv (bzs (latZ y) (zd_latZ hy)) (ofR (R.ofQ 0)) := by
  refine bzs_zero _ fun m => ?_
  have e : Eqv (latZ y (Int.negSucc m)) (-latZ y (m : Int)) := by
    refine eqv_trans (mul_respects (eqv_refl _) (gq_congr y (show 2 * ((2 * Int.negSucc m + 1) * (2 * Int.negSucc m + 1))
      = 2 * ((2 * (m : Int) + 1) * (2 * (m : Int) + 1)) by
        rw [show 2 * Int.negSucc m + 1 = -(2 * (m : Int) + 1) by omega]; iring))) ?_
    refine eqv_trans (mul_respects (show Eqv (ofZ (bsgn (Int.negSucc m))) (ofZ (-bsgn (m : Int))) by
      rw [show bsgn (Int.negSucc m) = -bsgn (m : Int) by simp only [bsgn]; omega]; exact eqv_refl _) (eqv_refl _)) ?_
    exact eqv_trans (mul_respects (ofZ_negE _) (eqv_refl _)) (CE.eqv [ofZ (bsgn (m : Int)), gq y _]
      (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering))
  exact eqv_trans (add_respects (eqv_refl _) e) (sub_self_zero _)

include hy in
theorem latW_sum : Eqv (bzs (latW y) (zd_latW hy)) (ofR (R.ofQ 0)) := by
  refine bzs_odd _ fun n => ?_
  refine eqv_trans (mul_respects (show Eqv (ofZ (2 * -n * bsgn (-n))) (ofZ (-(2 * n * bsgn n))) by
    rw [show 2 * -n * bsgn (-n) = -(2 * n * bsgn n) by rw [bsg_neg]; iring]; exact eqv_refl _)
    (gq_congr y (show 8 * (-n * -n) = 8 * (n * n) by iring))) ?_
  exact eqv_trans (mul_respects (ofZ_negE _) (eqv_refl _)) (CE.eqv [ofZ (2 * n * bsgn n), gq y (8 * (n * n))]
    (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering))

include hy in
/-- The even columns: `Σ_b T(2n + b, b) = A_n · S`. -/
theorem lat_even (n : Int) :
    Eqv (bzs (fun b => latSh y b (2 * n)) (pd_col (lat_shear hy) (2 * n)))
      (latA y n * bzs (latS y) (zd_latS hy)) := by
  have zR := zd_add (zd_cmul (latA y n) (zd_latS hy)) (zd_neg (zd_cmul (latW y n) (zd_latZ hy)))
  have e : ∀ c, Eqv (latSh y (c + -n) (2 * n)) (latA y n * latS y c + -(latW y n * latZ y c)) := fun c =>
    bl2 y (by rw [bsg_add, bsg_neg]; iring) (by iring)
  have h' := zd_of_eqv zR e
  have sh := bzs_shift (pd_col (lat_shear hy) (2 * n)) (-n) h'
  refine eqv_trans (eqv_symm sh) (eqv_trans (bzs_congr h' zR e) ?_)
  refine eqv_trans (bzs_add (zd_cmul (latA y n) (zd_latS hy)) (zd_neg (zd_cmul (latW y n) (zd_latZ hy))) zR)
    (eqv_trans (add_respects (bzs_cmul _ (zd_latS hy) (zd_cmul _ (zd_latS hy)))
    (eqv_trans (bzs_neg (zd_cmul _ (zd_latZ hy)) (zd_neg (zd_cmul _ (zd_latZ hy))))
      (neg_respects (bzs_cmul _ (zd_latZ hy) (zd_cmul _ (zd_latZ hy)))))) ?_)
  exact bneg_zero_alg _ _ (bmul_zero_alg _ _ (latZ_sum hy))

theorem bsgn_one : bsgn 1 = -1 := by decide

include hy in
/-- The odd columns: `Σ_b T(2n + 1 + b, b) = S_n · A`. -/
theorem lat_odd (n : Int) :
    Eqv (bzs (fun b => latSh y b (2 * n + 1)) (pd_col (lat_shear hy) (2 * n + 1)))
      (latS y n * bzs (latA y) (zd_latA hy)) := by
  have zR := zd_add (zd_cmul (latS y n) (zd_latA hy)) (zd_neg (zd_cmul (latZ y n) (zd_latW hy)))
  have e : ∀ c, Eqv (latSh y (c + -(n + 1)) (2 * n + 1)) (latS y n * latA y c + -(latZ y n * latW y c)) := fun c =>
    bl2 y (by rw [bsg_add, bsg_neg, bsg_add n 1, bsgn_one]; iring) (by iring)
  have h' := zd_of_eqv zR e
  have sh := bzs_shift (pd_col (lat_shear hy) (2 * n + 1)) (-(n + 1)) h'
  refine eqv_trans (eqv_symm sh) (eqv_trans (bzs_congr h' zR e) ?_)
  refine eqv_trans (bzs_add (zd_cmul (latS y n) (zd_latA hy)) (zd_neg (zd_cmul (latZ y n) (zd_latW hy))) zR)
    (eqv_trans (add_respects (bzs_cmul _ (zd_latA hy) (zd_cmul _ (zd_latA hy)))
    (eqv_trans (bzs_neg (zd_cmul _ (zd_latW hy)) (zd_neg (zd_cmul _ (zd_latW hy))))
      (neg_respects (bzs_cmul _ (zd_latW hy) (zd_cmul _ (zd_latW hy)))))) ?_)
  exact bneg_zero_alg _ _ (bmul_zero_alg _ _ (latW_sum hy))

include hy in
/-- **The lattice identity** `H·G = A·S + S·A`. -/
theorem lattice_bi :
    Eqv (bzs (latH y) (zd_latH hy) * bzs (latG y) (zd_latG hy))
      (bzs (latA y) (zd_latA hy) * bzs (latS y) (zd_latS hy) + bzs (latS y) (zd_latS hy) * bzs (latA y) (zd_latA hy)) := by
  have ht := lat_shear hy
  -- product as an iterated sum, then shear the inner sums
  have E1 : Eqv (bzs _ (zd_latRL hy)) (bzs (latH y) (zd_latH hy) * bzs (latG y) (zd_latG hy)) :=
    eqv_trans (bzs_congr (zd_latRL hy) (zd_mulc _ (zd_latH hy)) (lat_inner hy)) (bzs_mulc _ _ _)
  have E2 : Eqv (bzs _ (zd_latRL hy)) (bzs _ (pd_R ht)) :=
    bzs_congr _ _ fun b => eqv_symm (bzs_shift (zd_latT hy b) b (pd_row ht b))
  have E3 := bzs_fubini ht (pd_row ht) (pd_col ht) (pd_R ht) (pd_C ht)
  have hE := zd_comp (pd_C ht) (fun n => 2 * n) zi_two
  have hO := zd_comp (pd_C ht) (fun n => 2 * n + 1) zi_two1
  have E4 := bzs_parity (pd_C ht) hE hO
  have E5 : Eqv (bzs _ hE) (bzs (latA y) (zd_latA hy) * bzs (latS y) (zd_latS hy)) :=
    eqv_trans (bzs_congr hE (zd_mulc _ (zd_latA hy)) (lat_even hy)) (bzs_mulc _ _ _)
  have E6 : Eqv (bzs _ hO) (bzs (latS y) (zd_latS hy) * bzs (latA y) (zd_latA hy)) :=
    eqv_trans (bzs_congr hO (zd_mulc _ (zd_latS hy)) (lat_odd hy)) (bzs_mulc _ _ _)
  exact eqv_trans (eqv_symm E1) (eqv_trans E2 (eqv_trans E3 (eqv_trans E4 (add_respects E5 E6))))

end Lat

end Cx

end TDLean.Constructive
