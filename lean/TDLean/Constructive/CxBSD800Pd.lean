/-
  TDLean.Constructive.CxBSD800Pd -- **BSD-800: the twisted lattice sums as sums of products, and the untwisted and
  `δ₀`-weighted one-dimensional series in the Mellin variable** (theta transformation of `y² = x³ − 25x`, step 2).

  UNCONDITIONAL. With the twist `φ = phi5` (`φ(N) = −χ₅(N)`, i.e. `χ₅(N/2)` on the even exponents that occur):
  * **`Cx.decG800`**, **`Cx.decAS`**, **`Cx.decSA`**: twice the three iterated sums of `Cx.lattice_tw` are
    combinations of five products of weighted one-dimensional sums (`Cx.bzs2_five` with the residue identities
    `Cx.w5_idG`, `Cx.w5_idF`, `Cx.w5_idF'`);
  * the weighted sums at `y = e^t` for the weights `1` and `δ₀` in the Mellin variable:
    `Cx.serG1`, `Cx.serGd` (`2 oddT(t)`, `2 oddT(t + log 25)`), `Cx.serH1`, `Cx.serHd` (`2Ψ₁(t)`, `2·5Ψ₁(t + log 25)`),
    `Cx.serS1`, `Cx.serSd` (`2Ψ₁(t + log 2)`, `2·5Ψ₁(t + log 50)`), `Cx.serA1`, `Cx.serAd`
    (`θ_A(t + log 8)`, `θ_A(t + log 200)`); the `δ₀`-weights are extracted by regrouping mod 5 (`Cx.dLim_res5`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD800Pc
import TDLean.Constructive.CxBSD800Lat
import TDLean.Constructive.CxBSD800Chi20
import TDLean.Constructive.CxDirMul
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The weight `1`. -/
abbrev wOne (_ : Int) : Int := 1

theorem wOne_neg (x : Int) : wOne (-x) = wOne x := rfl

theorem wOne_bd (x : Int) : -1 ≤ wOne x ∧ wOne x ≤ 1 := by
  show -1 ≤ (1 : Int) ∧ (1 : Int) ≤ 1; decide

theorem oz1 (X : Cx) : Eqv (ofZ 1 * X) X := eqv_trans (mul_respects ofZ_one (eqv_refl _)) (one_mul_eqv X)

/-! ## Integer coefficients -/

theorem kqp_alg (k q p : Int) (U V : Cx) :
    Eqv (ofZ k * ((ofZ q * U) * (ofZ p * V))) (ofZ (k * q * p) * (U * V)) := by
  refine eqv_trans (CE.eqv [ofZ k, ofZ q, ofZ p, U, V]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 4))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 3) (.var 4)))
    (fun v => by cering) (fun v => by cering)) (mul_respects ?_ (eqv_refl _))
  exact eqv_trans (mul_respects (eqv_symm (ofZ_mul k q)) (eqv_refl _)) (eqv_symm (ofZ_mul _ _))

theorem lin5_ofZ (k1 k2 k3 k4 k5 q1 q2 q3 q4 q5 p1 p2 p3 p4 p5 : Int) (U V : Cx) :
    Eqv (ofZ k1 * ((ofZ q1 * U) * (ofZ p1 * V)) + ofZ k2 * ((ofZ q2 * U) * (ofZ p2 * V)) +
        ofZ k3 * ((ofZ q3 * U) * (ofZ p3 * V)) + ofZ k4 * ((ofZ q4 * U) * (ofZ p4 * V)) +
        ofZ k5 * ((ofZ q5 * U) * (ofZ p5 * V)))
      (ofZ (k1 * q1 * p1 + k2 * q2 * p2 + k3 * q3 * p3 + k4 * q4 * p4 + k5 * q5 * p5) * (U * V)) := by
  refine eqv_trans (add5_respects (kqp_alg _ _ _ _ _) (kqp_alg _ _ _ _ _) (kqp_alg _ _ _ _ _) (kqp_alg _ _ _ _ _)
    (kqp_alg _ _ _ _ _)) ?_
  refine eqv_trans (CE.eqv [ofZ (k1 * q1 * p1), ofZ (k2 * q2 * p2), ofZ (k3 * q3 * p3), ofZ (k4 * q4 * p4),
      ofZ (k5 * q5 * p5), U * V]
    (e1 := .add (.add (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 5)))
      (.mul (.var 3) (.var 5))) (.mul (.var 4) (.var 5)))
    (e2 := .mul (.add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5))
    (fun v => by cering) (fun v => by cering)) (mul_respects ?_ (eqv_refl _))
  exact eqv_trans (add_respects (eqv_trans (add_respects (eqv_trans (add_respects (ofZ_add _ _) (eqv_refl _))
    (ofZ_add _ _)) (eqv_refl _)) (ofZ_add _ _)) (eqv_refl _)) (ofZ_add _ _)

/-- `bzs2_five` for `c · t`. -/
theorem bzs2_five_c (c : Cx) {t : Int → Int → Cx} {u1 u2 u3 u4 u5 v1 v2 v3 v4 v5 : Int → Cx} {Kr jr : Int → Nat}
    {Ko jo U1 U2 U3 U4 U5 V1 V2 V3 V4 V5 : Nat}
    (hr : ∀ b, BZD (fun a => t a b) (Kr b) (jr b)) (ho : BZD (fun b => bzs (fun a => t a b) (hr b)) Ko jo)
    (hu1 : BZD u1 U1 0) (hu2 : BZD u2 U2 0) (hu3 : BZD u3 U3 0) (hu4 : BZD u4 U4 0) (hu5 : BZD u5 U5 0)
    (hv1 : BZD v1 V1 0) (hv2 : BZD v2 V2 0) (hv3 : BZD v3 V3 0) (hv4 : BZD v4 V4 0) (hv5 : BZD v5 V5 0)
    (k1 k2 k3 k4 k5 : Cx)
    (e : ∀ a b, Eqv (c * t a b) (k1 * (u1 b * v1 a) + k2 * (u2 b * v2 a) + k3 * (u3 b * v3 a) +
      k4 * (u4 b * v4 a) + k5 * (u5 b * v5 a))) :
    Eqv (c * bzs _ ho) (k1 * (bzs u1 hu1 * bzs v1 hv1) + k2 * (bzs u2 hu2 * bzs v2 hv2) +
      k3 * (bzs u3 hu3 * bzs v3 hv3) + k4 * (bzs u4 hu4 * bzs v4 hv4) + k5 * (bzs u5 hu5 * bzs v5 hv5)) := by
  have hr' : ∀ b, BZD (fun a => c * t a b) (cxM c * Kr b) (jr b) := fun b => zd_cmul c (hr b)
  have ho' : BZD (fun b => bzs (fun a => c * t a b) (hr' b)) (cxM c * Ko) jo :=
    zd_of_eqv (zd_cmul c ho) fun b => bzs_cmul c (hr b) (hr' b)
  refine eqv_trans (eqv_symm (bzs_cmul c ho (zd_cmul c ho))) (eqv_trans (bzs_congr (zd_cmul c ho) ho'
    fun b => eqv_symm (bzs_cmul c (hr b) (hr' b))) ?_)
  exact bzs2_five hr' ho' hu1 hu2 hu3 hu4 hu5 hv1 hv2 hv3 hv4 hv5 k1 k2 k3 k4 k5 e

/-! ## The pointwise decompositions -/

theorem twG_pt (y : R) (a b : Int) :
    Eqv (ofZ 2 * latTw phi5 y a b)
      (ofZ 1 * (latHw wOne y b * latGw wOne y a) + ofZ (-3) * (latHw wOne y b * latGw w5d y a) +
        ofZ (-3) * (latHw w5d y b * latGw wOne y a) + ofZ 5 * (latHw w5d y b * latGw w5d y a) +
        ofZ 1 * (latHw w5c y b * latGw w5c y a)) := by
  have hS : 1 * wOne (2 * b + 1) * wOne (2 * a + 1) + (-3) * wOne (2 * b + 1) * w5d (2 * a + 1) +
      (-3) * w5d (2 * b + 1) * wOne (2 * a + 1) + 5 * w5d (2 * b + 1) * w5d (2 * a + 1) +
      1 * w5c (2 * b + 1) * w5c (2 * a + 1) = 2 * phi5 ((2 * a + 1) * (2 * a + 1) + (2 * b + 1) * (2 * b + 1)) := by
    unfold phi5; rw [w5_idG]; simp only [wOne]; iring
  refine eqv_symm (eqv_trans (lin5_ofZ 1 (-3) (-3) 5 1 (wOne (2 * b + 1)) (wOne (2 * b + 1)) (w5d (2 * b + 1))
    (w5d (2 * b + 1)) (w5c (2 * b + 1)) (wOne (2 * a + 1)) (w5d (2 * a + 1)) (wOne (2 * a + 1)) (w5d (2 * a + 1))
    (w5c (2 * a + 1)) (latH y b) (latG y a)) ?_)
  rw [hS]
  exact eqv_trans (mul_respects (ofZ_mul _ _) (eqv_symm (latT_split y a b))) (mul_assoc _ _ _)

theorem twAS_pt (y : R) (n c : Int) :
    Eqv (ofZ 2 * latASw phi5 y n c)
      (ofZ (-1) * (latAw wOne y n * latSw wOne y c) + ofZ 3 * (latAw wOne y n * latSw w5d y c) +
        ofZ 3 * (latAw w5d y n * latSw wOne y c) + ofZ (-5) * (latAw w5d y n * latSw w5d y c) +
        ofZ 1 * (latAw w5c y n * latSw w5c y c)) := by
  have hS : (-1) * wOne n * wOne (2 * c + 1) + 3 * wOne n * w5d (2 * c + 1) + 3 * w5d n * wOne (2 * c + 1) +
      (-5) * w5d n * w5d (2 * c + 1) + 1 * w5c n * w5c (2 * c + 1) =
        2 * phi5 (8 * (n * n) + 2 * ((2 * c + 1) * (2 * c + 1))) := by
    unfold phi5; rw [w5_idF]; simp only [wOne]; iring
  refine eqv_symm (eqv_trans (lin5_ofZ (-1) 3 3 (-5) 1 (wOne n) (wOne n) (w5d n) (w5d n) (w5c n)
    (wOne (2 * c + 1)) (w5d (2 * c + 1)) (wOne (2 * c + 1)) (w5d (2 * c + 1)) (w5c (2 * c + 1))
    (latA y n) (latS y c)) ?_)
  rw [hS]
  exact eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (mul_assoc _ _ _)

theorem twSA_pt (y : R) (n c : Int) :
    Eqv (ofZ 2 * latSAw phi5 y n c)
      (ofZ (-1) * (latSw wOne y n * latAw wOne y c) + ofZ 3 * (latSw w5d y n * latAw wOne y c) +
        ofZ 3 * (latSw wOne y n * latAw w5d y c) + ofZ (-5) * (latSw w5d y n * latAw w5d y c) +
        ofZ 1 * (latSw w5c y n * latAw w5c y c)) := by
  have hS : (-1) * wOne (2 * n + 1) * wOne c + 3 * w5d (2 * n + 1) * wOne c + 3 * wOne (2 * n + 1) * w5d c +
      (-5) * w5d (2 * n + 1) * w5d c + 1 * w5c (2 * n + 1) * w5c c =
        2 * phi5 (2 * ((2 * n + 1) * (2 * n + 1)) + 8 * (c * c)) := by
    unfold phi5; rw [w5_idF']; simp only [wOne]; iring
  refine eqv_symm (eqv_trans (lin5_ofZ (-1) 3 3 (-5) 1 (wOne (2 * n + 1)) (w5d (2 * n + 1)) (wOne (2 * n + 1))
    (w5d (2 * n + 1)) (w5c (2 * n + 1)) (wOne c) (wOne c) (w5d c) (w5d c) (w5c c) (latS y n) (latA y c)) ?_)
  rw [hS]
  exact eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (mul_assoc _ _ _)

/-! ## Weighted dominations and the three decompositions -/

section Dec

variable {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y)
  (w : Int → Int) (hw : ∀ x, -1 ≤ w x ∧ w x ≤ 1)

include hy hw in
theorem zd_Gw : BZD (latGw w y) (1 * latKP L) 0 := zdw (fun a => w (2 * a + 1)) (fun a => hw _) (zd_latG hy)
include hy hw in
theorem zd_Hw : BZD (latHw w y) (2 * latKO L) 0 := zdw (fun a => w (2 * a + 1)) (fun a => hw _) (zd_latH hy)
include hy hw in
theorem zd_Sw : BZD (latSw w y) (2 * latKO L) 0 := zdw (fun a => w (2 * a + 1)) (fun a => hw _) (zd_latS hy)
include hy hw in
theorem zd_Aw : BZD (latAw w y) (1 * latKP L + 1) 0 := zdw w hw (zd_latA hy)

include hy in
/-- **The `G`-side** `2 Σ_b Σ_a φ(N) latT = HG − 3HG_δ − 3H_δG + 5H_δG_δ + H_χG_χ`. -/
theorem decG800 :
    Eqv (ofZ 2 * bzs _ (zd_latTwR phi5 phi5_bd hy))
      (ofZ 1 * (bzs _ (zd_Hw hy wOne wOne_bd) * bzs _ (zd_Gw hy wOne wOne_bd)) +
        ofZ (-3) * (bzs _ (zd_Hw hy wOne wOne_bd) * bzs _ (zd_Gw hy w5d w5d_bd)) +
        ofZ (-3) * (bzs _ (zd_Hw hy w5d w5d_bd) * bzs _ (zd_Gw hy wOne wOne_bd)) +
        ofZ 5 * (bzs _ (zd_Hw hy w5d w5d_bd) * bzs _ (zd_Gw hy w5d w5d_bd)) +
        ofZ 1 * (bzs _ (zd_Hw hy w5c w5c_bd) * bzs _ (zd_Gw hy w5c w5c_bd))) :=
  bzs2_five_c (ofZ 2) (zd_latTw phi5 phi5_bd hy) (zd_latTwR phi5 phi5_bd hy) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun a b => twG_pt y a b)

include hy in
/-- **The first `F`-side sum** `2 Σ_n Σ_c φ(N) latA·latS = −AS + 3AS_δ + 3A_δS − 5A_δS_δ + A_χS_χ`. -/
theorem decAS :
    Eqv (ofZ 2 * bzs _ (zd_latASwR phi5 phi5_bd hy))
      (ofZ (-1) * (bzs _ (zd_Aw hy wOne wOne_bd) * bzs _ (zd_Sw hy wOne wOne_bd)) +
        ofZ 3 * (bzs _ (zd_Aw hy wOne wOne_bd) * bzs _ (zd_Sw hy w5d w5d_bd)) +
        ofZ 3 * (bzs _ (zd_Aw hy w5d w5d_bd) * bzs _ (zd_Sw hy wOne wOne_bd)) +
        ofZ (-5) * (bzs _ (zd_Aw hy w5d w5d_bd) * bzs _ (zd_Sw hy w5d w5d_bd)) +
        ofZ 1 * (bzs _ (zd_Aw hy w5c w5c_bd) * bzs _ (zd_Sw hy w5c w5c_bd))) :=
  bzs2_five_c (ofZ 2) (zd_latASw phi5 phi5_bd hy) (zd_latASwR phi5 phi5_bd hy) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun c n => twAS_pt y n c)

include hy in
/-- **The second `F`-side sum** (the roles of `A` and `S` exchanged). -/
theorem decSA :
    Eqv (ofZ 2 * bzs _ (zd_latSAwR phi5 phi5_bd hy))
      (ofZ (-1) * (bzs _ (zd_Sw hy wOne wOne_bd) * bzs _ (zd_Aw hy wOne wOne_bd)) +
        ofZ 3 * (bzs _ (zd_Sw hy w5d w5d_bd) * bzs _ (zd_Aw hy wOne wOne_bd)) +
        ofZ 3 * (bzs _ (zd_Sw hy wOne wOne_bd) * bzs _ (zd_Aw hy w5d w5d_bd)) +
        ofZ (-5) * (bzs _ (zd_Sw hy w5d w5d_bd) * bzs _ (zd_Aw hy w5d w5d_bd)) +
        ofZ 1 * (bzs _ (zd_Sw hy w5c w5c_bd) * bzs _ (zd_Aw hy w5c w5c_bd))) :=
  bzs2_five_c (ofZ 2) (zd_latSAw phi5 phi5_bd hy) (zd_latSAwR phi5 phi5_bd hy) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun c n => twSA_pt y n c)

end Dec

/-! ## Extracting a residue class mod 5 -/

theorem dLim_res5 {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (r : Nat) (hr : r < 4 + 1)
    (hz : ∀ ρ, ρ < 4 + 1 → ρ ≠ r → ∀ k, Eqv (f ((4 + 1) * k + ρ)) (ofR (R.ofQ 0))) :
    Eqv (dLim f hf) (dLim (fun k => f ((4 + 1) * k + r)) (dbound_res hf 4 r)) :=
  eqv_trans (dLim_regroup hf 4) (esum_single (4 + 1) hr fun ρ hρ hne => dLim_zero' _ (hz ρ hρ hne))

theorem w5d_zero {x : Int} (h : res5 x ≠ 0) : w5d x = 0 := by unfold w5d; rw [if_neg h]

theorem w5d_one {x : Int} (h : res5 x = 0) : w5d x = 1 := by unfold w5d; rw [if_pos h]

/-! ## The one-dimensional series in the Mellin variable: weights `1` and `δ₀` -/

section Ser

variable (t : R)

theorem serG1 {K j : Nat} (h : BZD (latGw wOne (R.exp t)) K j) : Eqv (bzs _ h) (ofR (R.ofQ 2) * oddT t) := by
  refine eqv_trans (fold_Gw wOne wOne_neg h) (mul_respects (eqv_refl _) ?_)
  unfold oddT
  exact dLim_congr _ _ fun m => eqv_trans (oz1 _) (latG_qt t m)

theorem serH1 {K j : Nat} (h : BZD (latHw wOne (R.exp t)) K j) : Eqv (bzs _ h) (ofR (R.ofQ 2) * psiC4 t) :=
  eqv_trans (fold_Hw wOne wOne_neg h) (mul_respects (eqv_refl _) (eqv_trans
    (dLim_congr _ (fun m => zd_latH (mel_hy t) (m : Int)) fun m => oz1 _) (eqv_symm (latH_eq t))))

theorem serS1 {K j : Nat} (h : BZD (latSw wOne (R.exp t)) K j) :
    Eqv (bzs _ h) (ofR (R.ofQ 2) * psiC4 (t + R.lnat 1)) :=
  eqv_trans (fold_Sw wOne wOne_neg h) (mul_respects (eqv_refl _) (eqv_trans
    (dLim_congr _ (fun m => zd_latS (mel_hy t) (m : Int)) fun m => oz1 _) (eqv_symm (latS_eq t))))

theorem serA1 {K j : Nat} (h : BZD (latAw wOne (R.exp t)) K j) : Eqv (bzs _ h) (thAt (t + R.lnat 7)) := by
  have h1 : DBound (fun m : Nat => latAw wOne (R.exp t) ((m + 1 : Nat) : Int)) _ 0 :=
    dbound_of_eqv (zd_latA1 (mel_hy t)) fun m => oz1 _
  exact eqv_trans (fold_Aw wOne wOne_neg h h1) (eqv_trans (add_respects (eqv_trans (oz1 _) (latA0 _))
    (mul_respects (eqv_refl _) (dLim_congr _ (zd_latA1 (mel_hy t)) fun m => oz1 _))) (eqv_symm (latA_eq t)))

theorem serGd {K j : Nat} (h : BZD (latGw w5d (R.exp t)) K j) :
    Eqv (bzs _ h) (ofR (R.ofQ 2) * oddT (t + R.lnat 24)) := by
  refine eqv_trans (fold_Gw w5d w5d_neg h) (mul_respects (eqv_refl _) ?_)
  refine eqv_trans (dLim_res5 _ 2 (by decide) fun ρ hρ hne k => ?_) ?_
  · show Eqv (ofZ (w5d (2 * (((4 + 1) * k + ρ : Nat) : Int) + 1)) * latG _ _) _
    rw [w5d_zero (x := 2 * (((4 + 1) * k + ρ : Nat) : Int) + 1) (by unfold res5; omega)]
    exact ofZ_zero_mul _
  · unfold oddT
    refine dLim_congr _ _ fun k => ?_
    show Eqv (ofZ (w5d (2 * (((4 + 1) * k + 2 : Nat) : Int) + 1)) * gq (R.exp t)
      ((2 * (((4 + 1) * k + 2 : Nat) : Int) + 1) * (2 * (((4 + 1) * k + 2 : Nat) : Int) + 1))) _
    rw [w5d_one (x := 2 * (((4 + 1) * k + 2 : Nat) : Int) + 1) (by unfold res5; omega)]
    exact eqv_trans (oz1 _) (eqv_trans (gq_pts _ 25 ((1 + 1) * k + 0) (by push_cast; iring))
      (eqv_symm (qt_scale t 24 _)))

theorem bsgn_52 (k : Nat) : bsgn (((4 + 1) * k + 2 : Nat) : Int) = bsgn (k : Int) := by
  simp only [bsgn]; push_cast; omega

theorem serHd {K j : Nat} (h : BZD (latHw w5d (R.exp t)) K j) :
    Eqv (bzs _ h) (ofR (R.ofQ 2) * (ofZ 5 * psiC4 (t + R.lnat 24))) := by
  refine eqv_trans (fold_Hw w5d w5d_neg h) (mul_respects (eqv_refl _) ?_)
  refine eqv_trans (dLim_res5 _ 2 (by decide) fun ρ hρ hne k => ?_) ?_
  · show Eqv (ofZ (w5d (2 * (((4 + 1) * k + ρ : Nat) : Int) + 1)) * latH _ _) _
    rw [w5d_zero (x := 2 * (((4 + 1) * k + ρ : Nat) : Int) + 1) (by unfold res5; omega)]
    exact ofZ_zero_mul _
  · have hP : DBound (fun k : Nat => ofZ (bsgn (k : Int) * (2 * (k : Int) + 1)) *
        gq (R.exp t) (((24 + 1 : Nat) : Int) * ((2 * (k : Int) + 1) * (2 * (k : Int) + 1)))) _ 0 :=
      dbound_of_eqv (dbound_res (dbound_ofZ_mul (z := fun i => vN 3 chi4v (i + 1))
        (fun i => vN_bd' 3 chi4v chi4_bd (i + 1)) (qto_dbound (R.abs_le_bound1 (t + R.lnat 24)))) 1 0)
        fun k => eqv_symm (psi_odd_term t 24 k)
    refine eqv_trans (dLim_congr _ (DBound_cmul (ofZ 5) hP) fun k => ?_)
      (eqv_trans (dLim_cmul _ hP _) (mul_respects (eqv_refl _) (eqv_symm (psi_lat t 24 hP))))
    show Eqv (ofZ (w5d (2 * (((4 + 1) * k + 2 : Nat) : Int) + 1)) *
      (ofZ (bsgn (((4 + 1) * k + 2 : Nat) : Int) * (2 * (((4 + 1) * k + 2 : Nat) : Int) + 1)) * gq (R.exp t)
      ((2 * (((4 + 1) * k + 2 : Nat) : Int) + 1) * (2 * (((4 + 1) * k + 2 : Nat) : Int) + 1)))) _
    rw [w5d_one (x := 2 * (((4 + 1) * k + 2 : Nat) : Int) + 1) (by unfold res5; omega), bsgn_52,
      show bsgn (k : Int) * (2 * (((4 + 1) * k + 2 : Nat) : Int) + 1) = 5 * (bsgn (k : Int) * (2 * (k : Int) + 1)) by
        push_cast; iring]
    exact eqv_trans (oz1 _) (eqv_trans (mul_respects (ofZ_mul _ _) (gq_congr _ (by push_cast; iring)))
      (mul_assoc _ _ _))

theorem serSd {K j : Nat} (h : BZD (latSw w5d (R.exp t)) K j) :
    Eqv (bzs _ h) (ofR (R.ofQ 2) * (ofZ 5 * psiC4 (t + R.lnat 49))) := by
  refine eqv_trans (fold_Sw w5d w5d_neg h) (mul_respects (eqv_refl _) ?_)
  refine eqv_trans (dLim_res5 _ 2 (by decide) fun ρ hρ hne k => ?_) ?_
  · show Eqv (ofZ (w5d (2 * (((4 + 1) * k + ρ : Nat) : Int) + 1)) * latS _ _) _
    rw [w5d_zero (x := 2 * (((4 + 1) * k + ρ : Nat) : Int) + 1) (by unfold res5; omega)]
    exact ofZ_zero_mul _
  · have hP : DBound (fun k : Nat => ofZ (bsgn (k : Int) * (2 * (k : Int) + 1)) *
        gq (R.exp t) (((49 + 1 : Nat) : Int) * ((2 * (k : Int) + 1) * (2 * (k : Int) + 1)))) _ 0 :=
      dbound_of_eqv (dbound_res (dbound_ofZ_mul (z := fun i => vN 3 chi4v (i + 1))
        (fun i => vN_bd' 3 chi4v chi4_bd (i + 1)) (qto_dbound (R.abs_le_bound1 (t + R.lnat 49)))) 1 0)
        fun k => eqv_symm (psi_odd_term t 49 k)
    refine eqv_trans (dLim_congr _ (DBound_cmul (ofZ 5) hP) fun k => ?_)
      (eqv_trans (dLim_cmul _ hP _) (mul_respects (eqv_refl _) (eqv_symm (psi_lat t 49 hP))))
    show Eqv (ofZ (w5d (2 * (((4 + 1) * k + 2 : Nat) : Int) + 1)) *
      (ofZ (bsgn (((4 + 1) * k + 2 : Nat) : Int) * (2 * (((4 + 1) * k + 2 : Nat) : Int) + 1)) * gq (R.exp t)
      (2 * ((2 * (((4 + 1) * k + 2 : Nat) : Int) + 1) * (2 * (((4 + 1) * k + 2 : Nat) : Int) + 1))))) _
    rw [w5d_one (x := 2 * (((4 + 1) * k + 2 : Nat) : Int) + 1) (by unfold res5; omega), bsgn_52,
      show bsgn (k : Int) * (2 * (((4 + 1) * k + 2 : Nat) : Int) + 1) = 5 * (bsgn (k : Int) * (2 * (k : Int) + 1)) by
        push_cast; iring]
    exact eqv_trans (oz1 _) (eqv_trans (mul_respects (ofZ_mul _ _) (gq_congr _ (by push_cast; iring)))
      (mul_assoc _ _ _))

theorem serAd {K j : Nat} (h : BZD (latAw w5d (R.exp t)) K j) : Eqv (bzs _ h) (thAt (t + R.lnat 199)) := by
  have h1 : DBound (fun m : Nat => latAw w5d (R.exp t) ((m + 1 : Nat) : Int)) _ 0 :=
    dbound_ofZ_mul (z := fun m : Nat => w5d ((m + 1 : Nat) : Int)) (fun m => w5d_bd _) (zd_latA1 (mel_hy t))
  refine eqv_trans (fold_Aw w5d w5d_neg h h1) ?_
  unfold thAt
  refine add_respects ?_ (mul_respects (eqv_refl _) ?_)
  · show Eqv (ofZ (w5d ((0 : Nat) : Int)) * latA _ _) _
    rw [w5d_one (x := ((0 : Nat) : Int)) (by decide)]
    exact eqv_trans (oz1 _) (latA0 _)
  · refine eqv_trans (dLim_res5 _ 4 (by decide) fun ρ hρ hne k => ?_) (dLim_congr _ _ fun k => ?_)
    · show Eqv (ofZ (w5d (((4 + 1) * k + ρ + 1 : Nat) : Int)) * latA _ _) _
      rw [w5d_zero (x := (((4 + 1) * k + ρ + 1 : Nat) : Int)) (by unfold res5; omega)]
      exact ofZ_zero_mul _
    · show Eqv (ofZ (w5d (((4 + 1) * k + 4 + 1 : Nat) : Int)) * (ofZ (bsgn (((4 + 1) * k + 4 + 1 : Nat) : Int)) *
        gq (R.exp t) (8 * ((((4 + 1) * k + 4 + 1 : Nat) : Int) * (((4 + 1) * k + 4 + 1 : Nat) : Int)))))
        (ofZ (bsgn ((k : Int) + 1)) * qt (t + R.lnat 199) k)
      rw [w5d_one (x := (((4 + 1) * k + 4 + 1 : Nat) : Int)) (by unfold res5; omega),
        show bsgn (((4 + 1) * k + 4 + 1 : Nat) : Int) = bsgn ((k : Int) + 1) by simp only [bsgn]; push_cast; omega]
      exact eqv_trans (oz1 _) (mul_respects (eqv_refl _) (eqv_trans (gq_pts _ 200 k (by push_cast; iring))
        (eqv_symm (qt_scale t 199 k))))

end Ser

end Cx

end TDLean.Constructive
