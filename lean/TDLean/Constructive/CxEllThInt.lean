/-
  TDLean.Constructive.CxEllThInt -- **`θ₃(πz)` as an entire function and its constant Fourier
  coefficient `∫₀¹ θ₃(πu) du = 1`** (route C, C3-5 input for CM), choice-free.

  * Small closure rules for entire functions (`Cx.Ent.cmulE`, `Cx.Ent.addU`, `Cx.Ent.compU`, `Cx.linU`).
  * `θ₃` is entire (`Cx.th3Ent`), hence `Cx.cmTh z = θ₃(πz)` (`Cx.cmThE`); it is `1`-periodic
    (`Cx.cmTh_1`) and `θ₃(π(z + i)) = e^{π}·e^{−2πiz}·θ₃(πz)` (`Cx.cmTh_i`, with `Cx.cmQW = q^{−1} = e^{π}`,
    inverse `Cx.cmQW'`).
  * **`Cx.cmTh_c0`**: `∫₀¹ θ₃(πu) du = 1`, by termwise integration (`Cx.int01_sum01`) of the paired terms
    `q^{4n²}e^{2πinu} + q^{4(n+1)²}e^{−2πi(n+1)u}` and orthogonality (`Cx.ortho`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllUniq
import TDLean.Constructive.CxEllLinkB
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## Closure rules for entire functions -/

/-- **A constant multiple of an entire function is entire.** -/
def Ent.cmulE {F F' : Cx → Cx} (E : Ent F F') (c : Cx) : Ent (fun z => c * F z) (fun z => c * F' z) where
  ω S := fun k => E.ω S (cxM c * (k + 1))
  B S := cxM c * E.B S
  B' S := cxM c * E.B' S
  der S := cmulD (E.der S) c (norm_le_cxM c)
  bF S w hw := bd_mul (norm_le_cxM c) (E.bF S w hw)
  bF' S w hw := bd_mul (norm_le_cxM c) (E.bF' S w hw)
  eF e := mul_respects (eqv_refl _) (E.eF e)
  eF' e := mul_respects (eqv_refl _) (E.eF' e)

/-- **A sum of entire functions is entire.** -/
def Ent.addU {F F' G G' : Cx → Cx} (E1 : Ent F F') (E2 : Ent G G') :
    Ent (fun z => F z + G z) (fun z => F' z + G' z) where
  ω S := fun k => E1.ω S (2 * k + 1) + E2.ω S (2 * k + 1)
  B S := E1.B S + E2.B S
  B' S := E1.B' S + E2.B' S
  der S := addD (E1.der S) (E2.der S)
  bF S w hw := bd_add (E1.bF S w hw) (E2.bF S w hw)
  bF' S w hw := bd_add (E1.bF' S w hw) (E2.bF' S w hw)
  eF e := add_respects (E1.eF e) (E2.eF e)
  eF' e := add_respects (E1.eF' e) (E2.eF' e)

/-- **The composition of two entire functions is entire.** -/
def Ent.compU {F F' K K' : Cx → Cx} (E : Ent F F') (G : Ent K K') :
    Ent (fun z => F (K z)) (fun z => F' (K z) * K' z) where
  ω S := fun k => G.ω S ((E.B' (G.B S) + G.B' S) * (2 * k + 1 + 1)) +
    (E.B' (G.B S) + G.B' S + 1) * (E.ω (G.B S) ((E.B' (G.B S) + G.B' S + 1) * (2 * k + 1 + 1)) + 1)
  B S := E.B (G.B S)
  B' S := E.B' (G.B S) * G.B' S
  der S := compD (E := Ball (G.B S)) tf_ball_respects (E.der (G.B S)) E.eF (G.der S)
    (fun z hz => G.bF S z hz)
    (fun z hz => R.le_trans (E.bF' _ _ (G.bF S z hz)) (R.ofQ_le (mqw_mono (Nat.le_add_right _ _))))
    (fun z hz => R.le_trans (G.bF' S z hz) (R.ofQ_le (mqw_mono (Nat.le_add_left _ _))))
  bF S w hw := E.bF _ _ (G.bF S w hw)
  bF' S w hw := bd_mul (E.bF' _ _ (G.bF S w hw)) (G.bF' S w hw)
  eF e := E.eF (G.eF e)
  eF' e := mul_respects (E.eF' (G.eF e)) (G.eF' e)

/-- **`z ↦ cz + d` is entire.** -/
def linU (c d : Cx) {Bc Bd : Nat} (hc : R.Le (norm c) (R.ofQ (mq Bc))) (hd : R.Le (norm d) (R.ofQ (mq Bd))) :
    Ent (fun z => c * z + d) (fun _ => c) where
  ω _ := fun _ => 0
  B S := Bc * S + Bd
  B' _ := Bc
  der _ := fun k z h _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (aff_der_alg c d z h)))
    (R.ofQ_mul_nonneg (invSucc_nonneg k) (norm_nonneg _))
  bF _ _ hw := bd_add (bd_mul hc hw) hd
  bF' _ _ _ := hc
  eF e := add_respects (mul_respects (eqv_refl _) e) (eqv_refl _)
  eF' _ := eqv_refl _

/-! ## `θ₃(πz)` -/

/-- **`θ₃` is entire.** -/
def th3Ent : Ent ellTh3 ellTh3d where
  ω S := ellDω 0 S
  B S := ellDB 0 S
  B' S := ellDB 1 S
  der S := hd_mono (fun _ h => lnk_ball_imB h) (ellTh3_hasDeriv S)
  bF _ _ hw := ellTh3_bd (lnk_ball_imB hw)
  bF' _ _ hw := ellTh3d_bd (lnk_ball_imB hw)
  eF e := ellTh3_congr e
  eF' e := ellTh3d_congr e

/-- `θ₃(πz)`. -/
abbrev cmTh (z : Cx) : Cx := ellTh3 (ofR R.pi * z)

/-- **`θ₃(πz)` is entire.** -/
def cmThE := (th3Ent.affine (ofR R.pi) (ofR (R.ofQ 0)) sh3_pi_le zero_le_mq0).congrEl (G := cmTh)
  fun z => ellTh3_congr (lnk_sc0 z)

/-- `2πi = 2·(iπ)`. -/
theorem cm_c2pi : Eqv c2pi (ofR (R.ofQ 2) * (cI * ofR R.pi)) :=
  ⟨RE.eqv [R.pi] (e1 := .const 0)
    (e2 := .add (.mul (.const 2) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))))
      (.neg (.mul (.const 0) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0)))))) fun v => by qrell,
   RE.eqv [R.pi] (e1 := .mul (.const 2) (.var 0))
    (e2 := .add (.mul (.const 2) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))))
      (.mul (.const 0) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))))) fun v => by qrell⟩

theorem cm_ofZm1 : Eqv (ofZ (-1)) (-ofR (R.ofQ 1)) :=
  ⟨RE.eqv [] (e1 := .const (ofInt (-1))) (e2 := .neg (.const 1)) fun v => by qrell,
   RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrell⟩

theorem cm_ofZm2 : Eqv (ofZ (-2)) (-ofR (R.ofQ 2)) :=
  ⟨RE.eqv [] (e1 := .const (ofInt (-2))) (e2 := .neg (.const 2)) fun v => by qrell,
   RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrell⟩

/-- `q^{−1} = e^{π}`, the constant of the `i`-multiplier. -/
abbrev cmQW : Cx := gq (R.ofQ (invSucc 3)) (-4)
/-- Its inverse `q`. -/
abbrev cmQW' : Cx := gq (R.ofQ (invSucc 3)) 4

theorem cmQW_inv : Eqv (cmQW * cmQW') (ofR (R.ofQ 1)) :=
  eqv_trans (gq_mul _ _ _) (eqv_trans (gq_congr _ (by decide)) (gq_zero _))

theorem cmQW_exp : Eqv cmQW (exp (ofR R.pi)) :=
  eqv_symm (eqv_trans (exp_ofR _) (ofR_respects (R.exp_respects (RE.eqv [R.pi] (e1 := .var 0)
    (e2 := .neg (.mul (.mul (.var 0) (.const (ofInt (-4)))) (.const (invSucc 3)))) fun v => by qrell))))

/-- `e^{−2i·πz} = e^{2πi(−1)z}`. -/
theorem cm_ph2 (z : Cx) : Eqv (ellPh (-2) (ofR R.pi * z)) (exp (euK (-1) * z)) := by
  refine exp_respects (eqv_trans (mul_respects cm_ofZm2 (eqv_refl _)) (eqv_symm ?_))
  refine eqv_trans (mul_respects (mul_respects cm_c2pi cm_ofZm1) (eqv_refl _)) ?_
  exact CE.eqv [ofR R.pi, z]
    (e1 := .mul (.mul (.mul (.const 2) (.mul .ci (.var 0))) (.neg (.const 1))) (.var 1))
    (e2 := .mul (.neg (.const 2)) (.mul .ci (.mul (.var 0) (.var 1)))) (fun v => by cering) (fun v => by cering)

theorem cmTh_1 (z : Cx) : Eqv (cmTh (z + ofR (R.ofQ 1))) (cmTh z) :=
  eqv_trans (ellTh3_congr (CE.eqv [ofR R.pi, z] (e1 := .mul (.var 0) (.add (.var 1) (.const 1)))
    (e2 := .add (.mul (.var 0) (.var 1)) (.var 0)) (fun v => by cering) (fun v => by cering))) (ellTh3_pR _)

theorem cmTh_i (z : Cx) : Eqv (cmTh (z + cI)) (cmQW * (exp (euK (-1) * z) * cmTh z)) := by
  refine eqv_trans (ellTh3_congr (CE.eqv [ofR R.pi, z] (e1 := .mul (.var 0) (.add (.var 1) .ci))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul .ci (.var 0))) (fun v => by cering) (fun v => by cering)))
    (eqv_trans (ellTh3_pI _) ?_)
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (cm_ph2 z)) (eqv_refl _)) ?_
  exact CE.eqv [cmQW, exp (euK (-1) * z), cmTh z] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)

/-! ## `∫₀¹ θ₃(πu) du = 1` -/

/-- The `n`-th paired term of `θ₃(πz)`. -/
abbrev cmTt (n : Nat) (z : Cx) : Cx := bzt (ell3t 1 (ofR R.pi * z)) n

/-- The paired terms are entire. -/
def cmTtE (n : Nat) :=
  (((lnkPEnt (2 * (n : Int))).cmulE (gq (R.ofQ (invSucc 3)) (1 * ((2 * (n : Int)) * (2 * (n : Int)))))).addU
    ((lnkPEnt (2 * Int.negSucc n)).cmulE
      (gq (R.ofQ (invSucc 3)) (1 * ((2 * Int.negSucc n) * (2 * Int.negSucc n)))))).congrEl
    (G := cmTt n) fun _ => eqv_refl _

theorem cm_hpq {q : Q} (h0 : Q.Le 0 q) (h1 : Q.Le q 1) : Eqv (hp 0 0 1 (R.ofQ q)) (ofR (R.ofQ q)) :=
  eqv_trans (eu_hpq h0 h1) (CE.eqv [ofR (R.ofQ q)] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
    (fun v => by cering) (fun v => by cering))

theorem cm_ofZ2 (n : Int) : Eqv (ofZ (2 * n)) (ofR (R.ofQ 2) * ofZ n) :=
  ⟨RE.eqv [] (e1 := .const (ofInt (2 * n))) (e2 := .add (.mul (.const 2) (.const (ofInt n)))
      (.neg (.mul (.const 0) (.const 0)))) fun v => by qrell,
   RE.eqv [] (e1 := .const 0) (e2 := .add (.mul (.const 2) (.const 0)) (.mul (.const 0) (.const (ofInt n))))
      fun v => by qrell⟩

/-- `e^{i(2k)·πt} = e^{2πikt}`. -/
theorem cm_phk (k : Int) (t : R) : Eqv (ellPh (2 * k) (ofR R.pi * ofR t)) (exp (euK k * ofR t)) := by
  refine exp_respects (eqv_trans (mul_respects (cm_ofZ2 k) (eqv_refl _)) ?_)
  refine eqv_symm (eqv_trans (mul_respects (mul_respects cm_c2pi (eqv_refl _)) (eqv_refl _)) ?_)
  exact CE.eqv [ofR R.pi, ofZ k, ofR t]
    (e1 := .mul (.mul (.mul (.const 2) (.mul .ci (.var 0))) (.var 1)) (.var 2))
    (e2 := .mul (.mul (.const 2) (.var 1)) (.mul .ci (.mul (.var 0) (.var 2)))) (fun v => by cering) (fun v => by cering)

theorem cm_pt (n : Nat) {q : Q} (h0 : Q.Le 0 q) (h1 : Q.Le q 1) :
    Eqv (cmTt n (hp 0 0 1 (R.ofQ q)))
      (gq (R.ofQ (invSucc 3)) (1 * ((2 * (n : Int)) * (2 * (n : Int)))) * phiJL n 0 (R.ofQ q) +
        gq (R.ofQ (invSucc 3)) (1 * ((2 * Int.negSucc n) * (2 * Int.negSucc n))) * phiJL 0 (n + 1) (R.ofQ q)) := by
  have e := cm_hpq h0 h1
  have ka : R.Eqv (R.ofQ (ofInt (n : Int))) (R.ofQ (mq n) + -R.ofQ (mq 0)) :=
    RE.eqv [] (e1 := .const (ofInt (n : Int))) (e2 := .add (.const (mq n)) (.neg (.const (mq 0)))) fun v => by qrell
  have kb : R.Eqv (R.ofQ (ofInt (Int.negSucc n))) (R.ofQ (mq 0) + -R.ofQ (mq (n + 1))) :=
    RE.eqv [] (e1 := .const (ofInt (Int.negSucc n))) (e2 := .add (.const (mq 0)) (.neg (.const (mq (n + 1)))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
        Int.negSucc_eq]; push_cast; iring
  refine add_respects (mul_respects (eqv_refl _) ?_) (mul_respects (eqv_refl _) ?_)
  · exact eqv_trans (exp_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) e))))
      (eqv_trans (cm_phk _ _) (eu_phi ka _))
  · exact eqv_trans (exp_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) e))))
      (eqv_trans (cm_phk _ _) (eu_phi kb _))

theorem cm_q01 : Q.Le (0 : Q) 1 := by unfold Q.Le; decide

/-- **The integral of a paired term**: `∫₀¹ = q^{4n²}[n = 0]`. -/
theorem cm_It (n : Nat) {ω : Nat → Nat} (h : UC01 (fun u => cmTt n (hp 0 0 1 u)) ω) :
    Eqv (int01 _ h) (gq (R.ofQ (invSucc 3)) (1 * ((2 * (n : Int)) * (2 * (n : Int)))) *
      (if n = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)) +
      gq (R.ofQ (invSucc 3)) (1 * ((2 * Int.negSucc n) * (2 * Int.negSucc n))) *
      (if 0 = n + 1 then ofR (R.ofQ 1) else ofR (R.ofQ 0))) := by
  have ha := uci_cmul (gq (R.ofQ (invSucc 3)) (1 * ((2 * (n : Int)) * (2 * (n : Int))))) (fefc_uc n 0)
  have hb := uci_cmul (gq (R.ofQ (invSucc 3)) (1 * ((2 * Int.negSucc n) * (2 * Int.negSucc n)))) (fefc_uc 0 (n + 1))
  have hs := uc_add ha hb
  have c1 := intI_congr_on h hs q_abs0 q_abs1 q_abs0 q_abs1 cm_q01 fun q h0 h1 => cm_pt n h0 h1
  refine eqv_trans c1 (eqv_trans (int01_add ha hb hs) (add_respects ?_ ?_))
  · exact eqv_trans (int01_cmul _ (fefc_uc n 0) ha) (mul_respects (eqv_refl _) (ortho n 0 (fefc_uc n 0)))
  · exact eqv_trans (int01_cmul _ (fefc_uc 0 (n + 1)) hb) (mul_respects (eqv_refl _) (ortho 0 (n + 1) (fefc_uc 0 (n + 1))))

theorem cm_It0 {ω : Nat → Nat} (h : UC01 (fun u => cmTt 0 (hp 0 0 1 u)) ω) :
    Eqv (int01 _ h) (ofR (R.ofQ 1)) := by
  refine eqv_trans (cm_It 0 h) ?_
  rw [if_pos rfl, if_neg (by decide)]
  refine eqv_trans (add_respects (eqv_trans (mul_one_eqv _) (eqv_trans (gq_congr _ (by decide)) (gq_zero _)))
    (mul_zero_eqv _)) ?_
  exact eqv_symm (add_zero' _)

theorem cm_It1 (n : Nat) {ω : Nat → Nat} (h : UC01 (fun u => cmTt (n + 1) (hp 0 0 1 u)) ω) :
    Eqv (int01 _ h) (ofR (R.ofQ 0)) := by
  refine eqv_trans (cm_It (n + 1) h) ?_
  rw [if_neg (Nat.succ_ne_zero n), if_neg (fun e => Nat.succ_ne_zero (n + 1) e.symm)]
  refine eqv_trans (add_respects (mul_zero_eqv _) (mul_zero_eqv _)) ?_
  exact eqv_symm (add_zero' _)

theorem cm_hx (t : R) : R.Le (norm (ofR R.pi * hp 0 0 1 t)) (R.ofQ (mq (4 * elS 0))) :=
  bd_mul sh3_pi_le (el_hp_ball 0 t)

/-- **`∫₀¹ θ₃(πu) du = 1`.** -/
theorem cmTh_c0 : Eqv (elCoef cmThE 0) (ofR (R.ofQ 1)) := by
  have hf : ∀ n, UC01 (fun u => cmTt n (hp 0 0 1 u)) ((cmTtE n).ωu (elS 0)) := fun n => el_hpU (cmTtE n) 0
  have hD : ∀ t, DBound (fun n => cmTt n (hp 0 0 1 t)) _ 0 := fun t => zd_bzt (zd_ell3 ell_w1 (cm_hx t))
  have c1 : Eqv (elCoef cmThE 0) (int01 (sum01 hD) (uc_sum01 hf hD)) :=
    int01_congr _ _ fun u => eqv_symm (ellTh3_any (cm_hx u))
  refine eqv_trans c1 (eqv_trans (int01_sum01 hf hD) ?_)
  have hs : ∀ N, Eqv (dsum (fun n => int01 _ (hf n)) N) (ofR (R.ofQ 1)) := by
    intro N
    induction N with
    | zero => exact cm_It0 (hf 0)
    | succ N ih =>
      exact eqv_trans (add_respects ih (cm_It1 N (hf (N + 1))))
        (eqv_symm (add_zero' _))
  refine dLim_eqv_of _ (C := 1) (fun _ => 0) fun k N _ => ?_
  refine R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (hs N) (eqv_refl _)) (sub_self_zero _))))
    (R.ofQ_le ?_)
  unfold Q.Le ofInt invSucc
  simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.zero_mul]
  omega

end Cx

end TDLean.Constructive
