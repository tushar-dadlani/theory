/-
  TDLean.Constructive.CxBSD800Lat -- **BSD: the twisted lattice identity** (the lattice identity of
  `CxBSDTh6` with every term weighted by a bounded function of its exponent).

  UNCONDITIONAL. For `φ : ℤ → ℤ` with `|φ N| ≤ 1` and `y ≥ 1/(L+1)`, weight each lattice term by
  `φ(N)`, `N` the exponent of `q = e^{−πy}`:
  * `Cx.latTw φ y a b = φ((2a+1)² + (2b+1)²)·(−1)^b(2b+1) q^{(2a+1)²+(2b+1)²}`,
  * `Cx.latASw φ y n c = φ(8n² + 2(2c+1)²)·A_n S_c`, `Cx.latSAw φ y n c = φ(2(2n+1)² + 8c²)·S_n A_c`
    (`A_n = (−1)^n q^{8n²}`, `S_c = (−1)^c(2c+1) q^{2(2c+1)²}`).
  **`Cx.lattice_tw`**: `Σ_b Σ_a latTw = Σ_n Σ_c latASw + Σ_n Σ_c latSAw` (iterated two-sided sums).
  For `φ ≡ 1` this is `Cx.lattice_bi` before the double sums are split into products. The proof is
  that of `Cx.lattice_bi` (shear, swap, parity, shear): the exponent is invariant under the shears, and
  the weighted cross terms still vanish column by column (`c ↦ −c−1`, resp. `c ↦ −c`). The dominations
  are product dominations (`Cx.pd_row`, `Cx.pd_R`, …) from `‖ofZ z · x‖ ≤ ‖x‖` for `|z| ≤ 1`
  (`Cx.twz_le`, `Cx.zd_ofZ_mul`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDTh7
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Bounded integer weights -/

theorem twz_le {z : Int} (hz : -1 ≤ z ∧ z ≤ 1) (x : Cx) {B : R} (h : R.Le (norm x) B) :
    R.Le (norm (ofZ z * x)) B :=
  R.le_trans (norm_mul_le_of (ofZ_nat_le (M := 1) (by have := hz.1; have := hz.2; omega)))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h) (R.le_of_eqv (RE.eqv [B]
      (e1 := .mul (.const (mq 1)) (.var 0)) (e2 := .var 0) fun v => by qringc)))

theorem zd_ofZ_mul {z : Int → Int} (hz : ∀ n, -1 ≤ z n ∧ z n ≤ 1) {g : Int → Cx} {K j : Nat}
    (h : BZD g K j) : BZD (fun n => ofZ (z n) * g n) K j := fun n => twz_le (hz n) _ (h n)

theorem twofZ {a b : Int} (h : a = b) : Eqv (ofZ a) (ofZ b) := by rw [h]; exact eqv_refl _

theorem twL_alg (k P Q : Cx) : Eqv (k * (P + -Q)) (k * P + -(k * Q)) :=
  CE.eqv [k, P, Q] (e1 := .mul (.var 0) (.add (.var 1) (.neg (.var 2))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (fun v => by cering) (fun v => by cering)

theorem twN_alg (k w z : Cx) : Eqv (k * (w * -z)) (-(k * (w * z))) :=
  CE.eqv [k, w, z] (e1 := .mul (.var 0) (.mul (.var 1) (.neg (.var 2))))
    (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

/-- A product of two dominated sequences has a product domination. -/
theorem tw_pd2 {f g : Int → Cx} {A B : Nat} (hf : BZD f A 0) (hg : BZD g B 0) (n c : Int) :
    R.Le (norm (f n * g c)) ((R.ofQ (mq A) * bRp 0 (zi n)) * (R.ofQ (mq B) * bRp 0 (zi c))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (hf n) (norm_nonneg _))
    (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (hg c)))

theorem twsq_le (a b : Int) :
    (((zi b : Nat) : Int) + 1) * (((zi b : Nat) : Int) + 1) + (((zi a : Nat) : Int) + 1) * (((zi a : Nat) : Int) + 1)
      ≤ 16 * ((2 * a + 1) * (2 * a + 1) + (2 * b + 1) * (2 * b + 1)) := by
  have h1 := zi_sq_le a; have h2 := zi_sq_le b; have h3 := bsq_nn (2 * a + 1); have h4 := bsq_nn (2 * b + 1)
  generalize (((zi b : Nat) : Int) + 1) * (((zi b : Nat) : Int) + 1) = X at *
  generalize (((zi a : Nat) : Int) + 1) * (((zi a : Nat) : Int) + 1) = Y at *
  generalize (2 * a + 1) * (2 * a + 1) = U at *
  generalize (2 * b + 1) * (2 * b + 1) = V at *
  omega

/-! ## The weighted lattice terms -/

/-- `φ(N)·(−1)^b(2b+1) q^N`, `N = (2a+1)² + (2b+1)²`. -/
abbrev latTw (φ : Int → Int) (y : R) (a b : Int) : Cx :=
  ofZ (φ ((2 * a + 1) * (2 * a + 1) + (2 * b + 1) * (2 * b + 1))) * latT y a b
/-- `φ(8n² + 2(2c+1)²)·A_n S_c`. -/
abbrev latASw (φ : Int → Int) (y : R) (n c : Int) : Cx :=
  ofZ (φ (8 * (n * n) + 2 * ((2 * c + 1) * (2 * c + 1)))) * (latA y n * latS y c)
/-- `φ(2(2n+1)² + 8c²)·S_n A_c`. -/
abbrev latSAw (φ : Int → Int) (y : R) (n c : Int) : Cx :=
  ofZ (φ (2 * ((2 * n + 1) * (2 * n + 1)) + 8 * (c * c))) * (latS y n * latA y c)
/-- The sheared weighted term. -/
abbrev latShw (φ : Int → Int) (y : R) (b d : Int) : Cx := latTw φ y (d + b) b

theorem latZ_negS (y : R) (m : Nat) : Eqv (latZ y (Int.negSucc m)) (-latZ y (m : Int)) := by
  refine eqv_trans (mul_respects (eqv_refl _) (gq_congr y (show 2 * ((2 * Int.negSucc m + 1) * (2 * Int.negSucc m + 1))
    = 2 * ((2 * (m : Int) + 1) * (2 * (m : Int) + 1)) by
      rw [show 2 * Int.negSucc m + 1 = -(2 * (m : Int) + 1) by omega]; iring))) ?_
  refine eqv_trans (mul_respects (show Eqv (ofZ (bsgn (Int.negSucc m))) (ofZ (-bsgn (m : Int))) by
    rw [show bsgn (Int.negSucc m) = -bsgn (m : Int) by simp only [bsgn]; omega]; exact eqv_refl _) (eqv_refl _)) ?_
  exact eqv_trans (mul_respects (ofZ_negE _) (eqv_refl _)) (CE.eqv [ofZ (bsgn (m : Int)), gq y _]
    (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering))

theorem latW_negE (y : R) (n : Int) : Eqv (latW y (-n)) (-latW y n) := by
  refine eqv_trans (mul_respects (show Eqv (ofZ (2 * -n * bsgn (-n))) (ofZ (-(2 * n * bsgn n))) by
    rw [show 2 * -n * bsgn (-n) = -(2 * n * bsgn n) by rw [bsg_neg]; iring]; exact eqv_refl _)
    (gq_congr y (show 8 * (-n * -n) = 8 * (n * n) by iring))) ?_
  exact eqv_trans (mul_respects (ofZ_negE _) (eqv_refl _)) (CE.eqv [ofZ (2 * n * bsgn n), gq y (8 * (n * n))]
    (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering))

section Tw

variable (φ : Int → Int) (hφ : ∀ N, -1 ≤ φ N ∧ φ N ≤ 1) {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y)

include hφ hy in
/-- Product domination of the weighted terms (row index `b` first). -/
theorem latTw_pd (b a : Int) : R.Le (norm (latTw φ y a b))
    ((R.ofQ (mq (2 * latKO L)) * bRp 0 (zi b)) * (R.ofQ (mq (latKP L)) * bRp 0 (zi a))) := by
  refine twz_le (hφ _) _ (R.le_trans (cg_le_pto2 (lat_y0 hy) (bcoef_abs b) (twsq_le a b)) ?_)
  have h1 := pt_K (lat_dO hy) 2 (zi b)
  have h2 : R.Le (norm (pt (R.ofQ (invSucc 15) * y) (zi a))) (R.ofQ (mq (latKP L)) * bRp 0 (zi a)) := lat_dP hy _
  exact R.le_trans (R.mul_le_mul_nonneg h1 (norm_nonneg _)) (R.mul_le_mul_left' (R.mul_nonneg
    (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) h2)

include hφ hy in
theorem latShw_pd (b d : Int) : R.Le (norm (latShw φ y b d))
    ((R.ofQ (mq (2 * latKO L)) * bRp 0 (zi b)) * (R.ofQ (mq (latKP L)) * bRp 0 (zi d))) :=
  twz_le (hφ _) _ (lat_shear hy b d)

include hφ hy in
theorem zd_latTw (b : Int) : BZD (fun a => latTw φ y a b) (2 * latKO L * latKP L) 0 :=
  pd_row (t := fun b a => latTw φ y a b) (latTw_pd φ hφ hy) b

include hφ hy in
theorem zd_latTwR : BZD (fun b => bzs (fun a => latTw φ y a b) (zd_latTw φ hφ hy b)) (2 * latKO L * latKP L * 4) 0 :=
  pd_R (t := fun b a => latTw φ y a b) (latTw_pd φ hφ hy)

include hφ hy in
theorem latASw_pd (n c : Int) : R.Le (norm (latASw φ y n c))
    ((R.ofQ (mq (1 * latKP L + 1)) * bRp 0 (zi n)) * (R.ofQ (mq (2 * latKO L)) * bRp 0 (zi c))) :=
  twz_le (hφ _) _ (tw_pd2 (zd_latA hy) (zd_latS hy) n c)

include hφ hy in
theorem latSAw_pd (n c : Int) : R.Le (norm (latSAw φ y n c))
    ((R.ofQ (mq (2 * latKO L)) * bRp 0 (zi n)) * (R.ofQ (mq (1 * latKP L + 1)) * bRp 0 (zi c))) :=
  twz_le (hφ _) _ (tw_pd2 (zd_latS hy) (zd_latA hy) n c)

include hφ hy in
theorem zd_latASw (n : Int) : BZD (fun c => latASw φ y n c) ((1 * latKP L + 1) * (2 * latKO L)) 0 :=
  pd_row (t := latASw φ y) (latASw_pd φ hφ hy) n

include hφ hy in
theorem zd_latASwR : BZD (fun n => bzs (fun c => latASw φ y n c) (zd_latASw φ hφ hy n))
    ((1 * latKP L + 1) * (2 * latKO L) * 4) 0 :=
  pd_R (t := latASw φ y) (latASw_pd φ hφ hy)

include hφ hy in
theorem zd_latSAw (n : Int) : BZD (fun c => latSAw φ y n c) ((2 * latKO L) * (1 * latKP L + 1)) 0 :=
  pd_row (t := latSAw φ y) (latSAw_pd φ hφ hy) n

include hφ hy in
theorem zd_latSAwR : BZD (fun n => bzs (fun c => latSAw φ y n c) (zd_latSAw φ hφ hy n))
    ((2 * latKO L) * (1 * latKP L + 1) * 4) 0 :=
  pd_R (t := latSAw φ y) (latSAw_pd φ hφ hy)

/-! ## The weighted cross terms vanish -/

include hφ hy in
theorem twXE_sum (n : Int) :
    Eqv (bzs (fun c => ofZ (φ (8 * (n * n) + 2 * ((2 * c + 1) * (2 * c + 1)))) * (latW y n * latZ y c))
      (zd_ofZ_mul (fun _ => hφ _) (zd_cmul (latW y n) (zd_latZ hy)))) (ofR (R.ofQ 0)) := by
  refine bzs_zero _ fun m => ?_
  have hs : 8 * (n * n) + 2 * ((2 * Int.negSucc m + 1) * (2 * Int.negSucc m + 1))
      = 8 * (n * n) + 2 * ((2 * (m : Int) + 1) * (2 * (m : Int) + 1)) := by
    rw [show 2 * Int.negSucc m + 1 = -(2 * (m : Int) + 1) by omega]; iring
  have e : Eqv (ofZ (φ (8 * (n * n) + 2 * ((2 * Int.negSucc m + 1) * (2 * Int.negSucc m + 1)))) *
      (latW y n * latZ y (Int.negSucc m)))
      (-(ofZ (φ (8 * (n * n) + 2 * ((2 * (m : Int) + 1) * (2 * (m : Int) + 1)))) * (latW y n * latZ y (m : Int)))) :=
    eqv_trans (mul_respects (twofZ (congrArg φ hs)) (mul_respects (eqv_refl _) (latZ_negS y m))) (twN_alg _ _ _)
  exact eqv_trans (add_respects (eqv_refl _) e) (sub_self_zero _)

include hφ hy in
theorem twXO_sum (n : Int) :
    Eqv (bzs (fun c => ofZ (φ (2 * ((2 * n + 1) * (2 * n + 1)) + 8 * (c * c))) * (latZ y n * latW y c))
      (zd_ofZ_mul (fun _ => hφ _) (zd_cmul (latZ y n) (zd_latW hy)))) (ofR (R.ofQ 0)) := by
  refine bzs_odd _ fun c => ?_
  have hs : 2 * ((2 * n + 1) * (2 * n + 1)) + 8 * (-c * -c) = 2 * ((2 * n + 1) * (2 * n + 1)) + 8 * (c * c) := by
    iring
  exact eqv_trans (mul_respects (twofZ (congrArg φ hs)) (mul_respects (eqv_refl _) (latW_negE y c)))
    (twN_alg _ _ _)

/-! ## The columns -/

include hφ hy in
/-- The even columns: `Σ_b T_φ(2n + b, b) = Σ_c φ(8n² + 2(2c+1)²) A_n S_c`. -/
theorem tw_even (n : Int) :
    Eqv (bzs (fun b => latShw φ y b (2 * n)) (pd_col (t := latShw φ y) (latShw_pd φ hφ hy) (2 * n)))
      (bzs (fun c => latASw φ y n c) (zd_latASw φ hφ hy n)) := by
  have hX := zd_ofZ_mul (fun c => hφ (8 * (n * n) + 2 * ((2 * c + 1) * (2 * c + 1))))
    (zd_cmul (latW y n) (zd_latZ hy))
  have zR := zd_add (zd_latASw φ hφ hy n) (zd_neg hX)
  have e : ∀ c, Eqv (latShw φ y (c + -n) (2 * n)) (latASw φ y n c +
      -(ofZ (φ (8 * (n * n) + 2 * ((2 * c + 1) * (2 * c + 1)))) * (latW y n * latZ y c))) := fun c => by
    have hN : (2 * (2 * n + (c + -n)) + 1) * (2 * (2 * n + (c + -n)) + 1) + (2 * (c + -n) + 1) * (2 * (c + -n) + 1)
        = 8 * (n * n) + 2 * ((2 * c + 1) * (2 * c + 1)) := by iring
    have hb := bl2 y (z := bsgn (c + -n) * (2 * (c + -n) + 1)) (z1 := bsgn n) (z2 := bsgn c * (2 * c + 1))
      (z3 := 2 * n * bsgn n) (z4 := bsgn c)
      (N := (2 * (2 * n + (c + -n)) + 1) * (2 * (2 * n + (c + -n)) + 1) + (2 * (c + -n) + 1) * (2 * (c + -n) + 1))
      (N1 := 8 * (n * n)) (N2 := 2 * ((2 * c + 1) * (2 * c + 1)))
      (by rw [bsg_add, bsg_neg]; iring) (by iring)
    exact eqv_trans (mul_respects (twofZ (congrArg φ hN)) hb) (twL_alg _ _ _)
  have h' := zd_of_eqv zR e
  have sh := bzs_shift (pd_col (t := latShw φ y) (latShw_pd φ hφ hy) (2 * n)) (-n) h'
  refine eqv_trans (eqv_symm sh) (eqv_trans (bzs_congr h' zR e) ?_)
  refine eqv_trans (bzs_add (zd_latASw φ hφ hy n) (zd_neg hX) zR)
    (eqv_trans (add_respects (eqv_refl _) (bzs_neg hX (zd_neg hX))) ?_)
  exact bneg_zero_alg _ _ (twXE_sum φ hφ hy n)

include hφ hy in
/-- The odd columns: `Σ_b T_φ(2n + 1 + b, b) = Σ_c φ(2(2n+1)² + 8c²) S_n A_c`. -/
theorem tw_odd (n : Int) :
    Eqv (bzs (fun b => latShw φ y b (2 * n + 1)) (pd_col (t := latShw φ y) (latShw_pd φ hφ hy) (2 * n + 1)))
      (bzs (fun c => latSAw φ y n c) (zd_latSAw φ hφ hy n)) := by
  have hX := zd_ofZ_mul (fun c => hφ (2 * ((2 * n + 1) * (2 * n + 1)) + 8 * (c * c)))
    (zd_cmul (latZ y n) (zd_latW hy))
  have zR := zd_add (zd_latSAw φ hφ hy n) (zd_neg hX)
  have e : ∀ c, Eqv (latShw φ y (c + -(n + 1)) (2 * n + 1)) (latSAw φ y n c +
      -(ofZ (φ (2 * ((2 * n + 1) * (2 * n + 1)) + 8 * (c * c))) * (latZ y n * latW y c))) := fun c => by
    have hN : (2 * (2 * n + 1 + (c + -(n + 1))) + 1) * (2 * (2 * n + 1 + (c + -(n + 1))) + 1)
        + (2 * (c + -(n + 1)) + 1) * (2 * (c + -(n + 1)) + 1)
        = 2 * ((2 * n + 1) * (2 * n + 1)) + 8 * (c * c) := by iring
    have hb := bl2 y (z := bsgn (c + -(n + 1)) * (2 * (c + -(n + 1)) + 1)) (z1 := bsgn n * (2 * n + 1))
      (z2 := bsgn c) (z3 := bsgn n) (z4 := 2 * c * bsgn c)
      (N := (2 * (2 * n + 1 + (c + -(n + 1))) + 1) * (2 * (2 * n + 1 + (c + -(n + 1))) + 1)
        + (2 * (c + -(n + 1)) + 1) * (2 * (c + -(n + 1)) + 1))
      (N1 := 2 * ((2 * n + 1) * (2 * n + 1))) (N2 := 8 * (c * c))
      (by rw [bsg_add, bsg_neg, bsg_add n 1, bsgn_one]; iring) (by iring)
    exact eqv_trans (mul_respects (twofZ (congrArg φ hN)) hb) (twL_alg _ _ _)
  have h' := zd_of_eqv zR e
  have sh := bzs_shift (pd_col (t := latShw φ y) (latShw_pd φ hφ hy) (2 * n + 1)) (-(n + 1)) h'
  refine eqv_trans (eqv_symm sh) (eqv_trans (bzs_congr h' zR e) ?_)
  refine eqv_trans (bzs_add (zd_latSAw φ hφ hy n) (zd_neg hX) zR)
    (eqv_trans (add_respects (eqv_refl _) (bzs_neg hX (zd_neg hX))) ?_)
  exact bneg_zero_alg _ _ (twXO_sum φ hφ hy n)

include hφ hy in
/-- **The twisted lattice identity**:
`Σ_b Σ_a φ(N) T(a,b) = Σ_n Σ_c φ(N) A_n S_c + Σ_n Σ_c φ(N) S_n A_c`. -/
theorem lattice_tw :
    Eqv (bzs _ (zd_latTwR φ hφ hy))
      (bzs _ (zd_latASwR φ hφ hy) + bzs _ (zd_latSAwR φ hφ hy)) := by
  have ht := latShw_pd φ hφ hy
  have E2 : Eqv (bzs _ (zd_latTwR φ hφ hy)) (bzs _ (pd_R (t := latShw φ y) ht)) :=
    bzs_congr _ _ fun b => eqv_symm (bzs_shift (zd_latTw φ hφ hy b) b (pd_row (t := latShw φ y) ht b))
  have E3 := bzs_fubini ht (pd_row (t := latShw φ y) ht) (pd_col (t := latShw φ y) ht)
    (pd_R (t := latShw φ y) ht) (pd_C (t := latShw φ y) ht)
  have hE := zd_comp (pd_C (t := latShw φ y) ht) (fun n => 2 * n) zi_two
  have hO := zd_comp (pd_C (t := latShw φ y) ht) (fun n => 2 * n + 1) zi_two1
  have E4 := bzs_parity (pd_C (t := latShw φ y) ht) hE hO
  have E5 : Eqv (bzs _ hE) (bzs _ (zd_latASwR φ hφ hy)) := bzs_congr hE _ (tw_even φ hφ hy)
  have E6 : Eqv (bzs _ hO) (bzs _ (zd_latSAwR φ hφ hy)) := bzs_congr hO _ (tw_odd φ hφ hy)
  exact eqv_trans E2 (eqv_trans E3 (eqv_trans E4 (add_respects E5 E6)))

end Tw

end Cx

end TDLean.Constructive
