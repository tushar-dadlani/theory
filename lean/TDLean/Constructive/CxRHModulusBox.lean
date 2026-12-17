/-
  TDLean.Constructive.CxRHModulusBox -- **The explicit modulus of the target: the box at any height.**

  The pieces of the modulus `K(n) = 3·(KA + KB(n) + 1) + 2` for box `n` of `Cx.rhTest`:

  * `KA = pfxKA` (`Re s ≥ 6/5`, `Cx.pfx_caseA`, W750) and `1/2` near `s = 1` for any height bound
    (`Cx.mod_caseC`);
  * the band `½ + 1/(2m+2) ≤ Re s ≤ 5/4`, away from `1`: `Cx.mod_caseB` turns a lower bound `1/(Mx+1)` on `|ξ(s/2)|`
    at height `|Im s| ≤ 2T` into `‖(s−1)ζ(s)‖ ≥ 1/(KB+1)`, `KB = modKB Mx T`, dividing by `|w π^{−w} Γ(w)|`;
  * `Cx.mod_band`: from a rectangle with the data of `Cx.mod_xi_low` (edge bound, exact count, the zeros on the line)
    that contains the band of box `(m, S)` with margin, the band bound with
    `Mx = (modC A N D c · 1/(4m+4)).den`, an explicit closed number;
  * **`Cx.loc_modulus_gen`**: a band bound `1/(KB+1)` on box `(m, S)` gives `rhTestMS m S (3(KA + KB + 1) + 2) = true`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHModulus
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Near `s = 1`, at any height -/

/-- **Near `s = 1`**, for a height bound `B`: `‖(s−1)ζ(s)‖ ≥ 1/2` for `‖s − 1‖ ≤ 1/(2·etaB 1 B + 1)`. -/
theorem mod_caseC {j S B : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (h1 : ZStrip 1 s) (hB : R.Le (norm s) (R.ofQ (mq B)))
    (hn : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc (2 * etaB 1 B)))) :
    R.Le (R.ofQ (invSucc 1)) (norm (zeta1 j S s hs hS)) :=
  R.le_trans (pfx_caseC_gen (eta_norm_le h1 hB) hn) (R.le_of_eqv (norm_respects (zeta1_resp h1 hB hs hS (eqv_refl _))))

/-! ## The box from a band bound -/

/-- The level from a band bound `KB`. -/
def modKbox (KB : Nat) : Nat := pfxKA + KB + 1

/-- The shape of a band bound on box `(m, S)`. -/
def BandBound (m S KB : Nat) : Prop :=
  ∀ (s : Cx) (hs : ZStrip 2 s) (hS : R.Le (norm s) (R.ofQ (mq (S + 4)))),
    R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc (2 * m + 1))) s.re → R.Le s.re (R.ofQ ⟨5, 4, by decide⟩) →
    R.Le (R.ofQ (invSucc (4 * (2 * etaB 1 (S + 4)) + 3))) (norm (s + -ofR (R.ofQ 1))) →
    R.Le (R.ofQ (invSucc KB)) (norm (zeta1 2 (S + 4) s hs hS))

/-- **The box `(m, S)` from a band bound**: `‖(s−1)ζ(s)‖ ≥ 1/(modKbox KB + 1)` on `Re s ≥ 1/2 + 1/(2m+2)`,
  `‖s‖ ≤ S + 4`. -/
theorem mod_region {m S KB : Nat} (hBand : BandBound m S KB) {s : Cx} (hs : ZStrip 2 s)
    (hS : R.Le (norm s) (R.ofQ (mq (S + 4)))) (hre : R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc (2 * m + 1))) s.re) :
    R.Le (R.ofQ (invSucc (modKbox KB))) (norm (zeta1 2 (S + 4) s hs hS)) := by
  have h1 : ZStrip 1 s :=
    R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right (invSucc_nonneg (2 * m + 1))))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 + invSucc (2 * m + 1)))
        (e2 := .add (.const (invSucc 1)) (.const (invSucc (2 * m + 1)))) fun _ => Q.eqv_refl _)) hre)
  by_cases hq : Q.Le (s.re.seq 99) ⟨122, 100, by decide⟩
  · have hre2 : R.Le s.re (R.ofQ ⟨5, 4, by decide⟩) :=
      R.le_trans (seq_hi' _ 99) (R.ofQ_le (Q.le_trans (Q.add_le_add hq (Q.le_refl _))
        (by unfold Q.Le invSucc; decide)))
    by_cases hq2 : Q.Le ((norm (s + -ofR (R.ofQ 1))).seq (4 * (2 * etaB 1 (S + 4)) + 3))
        (invSucc (2 * (2 * etaB 1 (S + 4)) + 1))
    · -- near `1`
      have hn : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc (2 * etaB 1 (S + 4)))) :=
        R.le_trans (seq_hi' _ _) (R.ofQ_le (Q.le_trans (Q.add_le_add hq2 (Q.le_refl _)) (pfx_qN1 _)))
      exact R.le_trans (R.ofQ_le (invSucc_anti (by unfold modKbox; omega))) (mod_caseC hs hS h1 hS hn)
    · -- away from `1`
      have hlt := Q.le_of_lt (Q.lt_of_not_le hq2)
      have hk : R.Le (R.ofQ (invSucc (4 * (2 * etaB 1 (S + 4)) + 3))) (norm (s + -ofR (R.ofQ 1))) :=
        R.le_trans (R.ofQ_le (Q.le_trans (pfx_qN2 _) (Q.add_le_add hlt (Q.le_refl _)))) (seq_lo' _ _)
      exact R.le_trans (R.ofQ_le (invSucc_anti (by unfold modKbox; omega))) (hBand s hs hS hre hre2 hk)
  · -- right of `6/5`
    have hlt := Q.le_of_lt (Q.lt_of_not_le hq)
    have h65 : R.Le (R.ofQ 1 + R.ofQ (invSucc 4)) s.re := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 4)))
        (e2 := .const (1 + invSucc 4)) fun _ => Q.eqv_refl _)) (R.le_trans ?_ (seq_lo' _ 99))
      exact R.ofQ_le (Q.le_trans (by unfold Q.Le invSucc; decide) (Q.add_le_add hlt (Q.le_refl _)))
    exact R.le_trans (R.ofQ_le (invSucc_anti (by unfold modKbox; omega))) (pfx_caseA hs hS h65)

/-- **The explicit modulus, generic form**: a band bound `1/(KB+1)` on box `(m, S)` makes the search pass at the
  explicit level `3·(KA + KB + 1) + 2`. -/
theorem loc_modulus_gen {m S KB : Nat} (hBand : BandBound m S KB) : rhTestMS m S (3 * modKbox KB + 2) = true :=
  pfx_complete (fun _ hs hS hre => mod_region hBand hs hS hre)

/-! ## The band from a lower bound on `ξ`, at height `2T` -/

theorem mod_qhalf (T : Nat) : Q.Le (invSucc 1 * mq (2 * T)) (mq T) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem mod_qnhalf (T : Nat) : Q.Eqv (-mq T) (-(invSucc 1 * mq (2 * T))) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, neg_num, neg_den]; push_cast; iring

/-- The constant of the band. -/
def modKB (Mx T : Nat) : Nat := (2 * (Mx + 1) * (Mx + 1) + 1) * ((1 + T) * (1 + T) * (GamB 3 (1 + T) * GamB 3 (1 + T)))

theorem mod_GamB1 (T : Nat) : 1 ≤ GamB 3 (1 + T) :=
  show 1 ≤ (4 * fact ((1 + T) + 2) + 4 * fact ((1 + T) + 2) * (0 + 1) + 2) +
      ((24 * (3 + 1) * (3 + 1) + 24 * (3 + 1) * (3 + 1) * (0 + 1)) + 2) from
    Nat.le_trans (show 1 ≤ 2 by decide) (Nat.le_trans (Nat.le_add_left 2 _) (Nat.le_add_left _ _))

theorem mod_KB1 (Mx T : Nat) : 1 ≤ modKB Mx T :=
  Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_right 1 T) (Nat.le_add_right 1 T))
    (Nat.mul_le_mul (mod_GamB1 T) (mod_GamB1 T)))

theorem mod_combB {A G : Nat} {X P Z : R} (hX : R.Le (R.ofQ 1) (R.ofQ (mq A) * X)) (hXP : R.Eqv X (P * Z))
    (hP : R.Le P (R.ofQ (mq G))) (hZ : R.Le (R.ofQ 0) Z) :
    R.Le (R.ofQ 1) (R.ofQ (mq (A * G)) * Z) := by
  refine R.le_trans hX (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.le_of_eqv hXP) (R.mul_le_mul_nonneg hP hZ))) (R.le_of_eqv ?_))
  exact RE.eqv [Z] (e1 := .mul (.const (mq A)) (.mul (.const (mq G)) (.var 0)))
    (e2 := .mul (.const (mq (A * G))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- **The band at height `2T`**: `Re s ≥ 1/2`, `Re s ≤ 5/4`, `‖s‖ ≤ 2T`, `‖s − 1‖ ≥ 1/(P+1)` and
  `|ξ(s/2)| ≥ 1/(Mx+1)` give `‖(s−1)ζ(s)‖ ≥ 1/(modKB Mx T + 1)`. -/
theorem mod_caseB {j S P T Mx : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hreq : R.Le (R.ofQ (invSucc 1)) s.re) (hre2 : R.Le s.re (R.ofQ ⟨5, 4, by decide⟩))
    (hT : R.Le (norm s) (R.ofQ (mq (2 * T)))) (hk : R.Le (R.ofQ (invSucc P)) (norm (s + -ofR (R.ofQ 1))))
    (hxi : R.Le (R.ofQ (invSucc Mx)) (norm (Xi (hf * s)))) :
    R.Le (R.ofQ (invSucc (modKB Mx T))) (norm (zeta1 j S s hs hS)) := by
  have ewr : R.Eqv (hf * s).re (R.ofQ (invSucc 1) * s.re) :=
    RE.eqv [s.re, s.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qrpr
  have ewi : R.Eqv (hf * s).im (R.ofQ (invSucc 1) * s.im) :=
    RE.eqv [s.re, s.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))
      (e2 := .mul (.const (invSucc 1)) (.var 1)) fun v => by qrpr
  have hh0 : Q.Le 0 (invSucc 1) := invSucc_nonneg 1
  have hq : R.Le (R.ofQ (invSucc 3)) (hf * s).re := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm ewr))
    refine R.le_trans ?_ (R.mul_le_mul_left' (R.ofQ_le hh0) hreq)
    exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .mul (.const (invSucc 1))
      (.const (invSucc 1))) fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)
  have hwr2 : R.Le (hf * s).re (R.ofQ (mq 3 * invSucc 3)) := by
    refine R.le_trans (R.le_of_eqv ewr) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hh0) hre2) ?_)
    exact pfx_mulq (by unfold Q.Le mq ofInt invSucc; decide)
  have hwr0 : R.Le (R.ofQ 0) (hf * s).re :=
    R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) hq
  have hsi : R.Le (R.abs s.im) (R.ofQ (mq (2 * T))) := R.le_trans (abs_im_le s) hT
  have hwi1 : R.Le (hf * s).im (R.ofQ (mq T)) := by
    refine R.le_trans (R.le_of_eqv ewi) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hh0)
      (R.le_trans (R.le_abs_self' _) hsi)) ?_)
    exact pfx_mulq (mod_qhalf T)
  have hwi2 : R.Le (R.ofQ (-mq T)) (hf * s).im := by
    have hn : R.Le (-s.im) (R.ofQ (mq (2 * T))) := R.le_trans (R.le_trans (R.neg_le_neg (negabs_le _))
      (R.le_of_eqv (RE.eqv [R.abs s.im] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qr2))) hsi
    have h2 : R.Le (R.ofQ (invSucc 1) * -s.im) (R.ofQ (invSucc 1) * R.ofQ (mq (2 * T))) :=
      R.mul_le_mul_left' (R.ofQ_le hh0) hn
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm ewi))
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg h2) (R.le_of_eqv ?_))
    · exact RE.eqv [] (e1 := .const (-mq T)) (e2 := .neg (.mul (.const (invSucc 1)) (.const (mq (2 * T))))) fun v => by
        simp only [RE.ev]; exact mod_qnhalf T
    · exact RE.eqv [s.im] (e1 := .neg (.mul (.const (invSucc 1)) (.neg (.var 0))))
        (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qr2
  have hwi : R.Le (R.abs (hf * s).im) (R.ofQ (mq T)) := by
    refine R.abs_le_of_both hwi1 ?_
    refine R.le_trans (R.neg_le_neg hwi2) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .neg (.const (-mq T))) (e2 := .const (mq T)) fun v => by qr2
  have hw : R.Le (norm (hf * s)) (R.ofQ (mq (1 + T))) :=
    R.le_trans (R.add_le_add (xe_abs_of hwr0 (R.le_trans hwr2 (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))) hwi)
      (R.le_of_eqv (xe_add_mq 1 T))
  -- `w` apart from `1/2`
  have ewh : Eqv (hf * s + -hf) (hf * (s + -ofR (R.ofQ 1))) :=
    ⟨RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
        (.neg (.const (invSucc 1))))
      (e2 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.neg (.const 1))))
        (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const 0)))))) fun v => by qrpr,
     RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))
        (.neg (.const 0)))
      (e2 := .add (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.const 0))))
        (.mul (.const 0) (.add (.var 0) (.neg (.const 1))))) fun v => by qrpr⟩
  have hkw : R.Le (R.ofQ (invSucc (2 * P + 1))) (norm (hf * s + -hf)) := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_respects ewh) (norm_ofR_mul _ _))))
    refine R.le_trans ?_ (R.mul_le_mul_left' (R.le_trans (R.ofQ_le (invSucc_nonneg _)) (R.le_abs_self' _)) hk)
    refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_symm (R.abs_of_nonneg (R.ofQ_le hh0))) (R.eqv_refl _)))
    refine pfx_lemulq ?_
    unfold Q.Le invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega
  -- the factorisation
  have hfd : FD 3 (1 + T) (2 * P + 1) (hf * s) := ⟨hq, hw, hkw⟩
  have hc := FD_cdom hfd
  have hX := Xi_strip hfd
  have e1 := zeta1_eq hc.1.1 hc.1.2 ⟨2 * P + 1, hc.2⟩
  have hX2 : Eqv (Xi (hf * s)) (((hf * s) * (exp (-((hf * s) * ofR R.lpi)) * Gam 3 (1 + T) (hf * s) hq hw)) *
      zeta1 3 ((1 + T) + (1 + T)) (hf * s + hf * s) hc.1.1 hc.1.2) :=
    eqv_trans hX (eqv_trans (mul_respects (pw_fact _) (eqv_refl _)) (eqv_trans (swap4 _ _ _ _)
      (mul_respects (eqv_refl _) e1)))
  have hN : R.Eqv (normSq (Xi (hf * s))) ((normSq (hf * s) * (normSq (exp (-((hf * s) * ofR R.lpi))) *
      normSq (Gam 3 (1 + T) (hf * s) hq hw))) * normSq (zeta1 3 ((1 + T) + (1 + T)) (hf * s + hf * s) hc.1.1 hc.1.2)) :=
    R.eqv_trans (normSq_respects hX2) (R.eqv_trans (normSq_mul _ _)
      (R.mul_respects (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_mul _ _))) (R.eqv_refl _)))
  have hA := one_le_nsq hxi
  -- the upper bounds on the factors
  have hb1 : R.Le (normSq (hf * s)) (R.ofQ (mq ((1 + T) * (1 + T)))) :=
    R.le_trans (normSq_le_norm_sq _) (R.le_trans (rmul_le2 hw hw (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
      (R.le_of_eqv (pfx_mqmul _ _)))
  have hb2 : R.Le (normSq (exp (-((hf * s) * ofR R.lpi)))) (R.ofQ 1) := by
    have e : R.Eqv ((-((hf * s) * ofR R.lpi)).re + (-((hf * s) * ofR R.lpi)).re)
        (-((hf * s).re * R.lpi) + -((hf * s).re * R.lpi)) :=
      RE.eqv [(hf * s).re, (hf * s).im, R.lpi] (e1 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
          (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))))
        (e2 := .add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 0) (.var 2)))) fun v => by qringc
    have hp : R.Le (R.ofQ 0) ((hf * s).re * R.lpi) := R.mul_nonneg hwr0 R.lpi_nonneg
    have hle : R.Le (-((hf * s).re * R.lpi) + -((hf * s).re * R.lpi)) (R.ofQ 0) := by
      have := R.add_le_add (R.neg_le_neg hp) (R.neg_le_neg hp)
      exact R.le_trans this (R.le_of_eqv (RE.eqv [] (e1 := .add (.neg (.const 0)) (.neg (.const 0))) (e2 := .const 0)
        fun v => by qr2))
    exact R.le_trans (R.le_of_eqv (normSq_exp _)) (R.le_trans (R.exp_mono (R.le_trans (R.le_of_eqv e) hle))
      (R.le_of_eqv R.exp_zero))
  have hb3 : R.Le (normSq (Gam 3 (1 + T) (hf * s) hq hw)) (R.ofQ (mq (GamB 3 (1 + T) * GamB 3 (1 + T)))) :=
    R.le_trans (normSq_le_norm_sq _) (R.le_trans (rmul_le2 (Gam_le hq hw) (Gam_le hq hw) (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg _)) (R.le_of_eqv (pfx_mqmul _ _)))
  have hP : R.Le (normSq (hf * s) * (normSq (exp (-((hf * s) * ofR R.lpi))) * normSq (Gam 3 (1 + T) (hf * s) hq hw)))
      (R.ofQ (mq ((1 + T) * (1 + T) * (GamB 3 (1 + T) * GamB 3 (1 + T))))) := by
    have h23 : R.Le (normSq (exp (-((hf * s) * ofR R.lpi))) * normSq (Gam 3 (1 + T) (hf * s) hq hw))
        (R.ofQ (mq (GamB 3 (1 + T) * GamB 3 (1 + T)))) :=
      R.le_trans (rmul_le2 hb2 hb3 (R.ofQ_le (by decide)) (normSq_nonneg' _)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const 1) (.const (mq (GamB 3 (1 + T) * GamB 3 (1 + T))))) (e2 := .const (mq (GamB 3 (1 + T) * GamB 3 (1 + T))))
        fun v => by qr2))
    exact R.le_trans (rmul_le2 hb1 h23 (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg (normSq_nonneg' _) (normSq_nonneg' _))) (R.le_of_eqv (pfx_mqmul _ _))
  have hfin := mod_combB hA hN hP (normSq_nonneg' _)
  have hz := pfx_inv_norm (C := modKB Mx T) (mod_KB1 Mx T) hfin
  have ews : Eqv (hf * s + hf * s) s :=
    ⟨RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
        (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) (e2 := .var 0) fun v => by qrpr,
     RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))
        (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))) (e2 := .var 1) fun v => by qrpr⟩
  exact R.le_trans hz (R.le_of_eqv (norm_respects (zeta1_resp hc.1.1 hc.1.2 hs hS ews)))


/-! ## Interior points as `ZPt`, on any rectangle -/

section Pt
variable {r : Rct} {M : Nat} (hM : r.Bd M) {w : Cx} (hw : r.In w) {μ' : Nat}
  (g : R.Le (R.ofQ r.x1 + R.ofQ (invSucc μ')) w.re ∧ R.Le (w.re + R.ofQ (invSucc μ')) (R.ofQ r.x2) ∧
    R.Le (R.ofQ r.y1 + R.ofQ (invSucc μ')) w.im ∧ R.Le (w.im + R.ofQ (invSucc μ')) (R.ofQ r.y2))

include hM hw g in
/-- The `ZPt` data of `w` from its four side gaps (`Cx.a2f_zpt` on any rectangle). -/
def mod_zpt : ZPt r M :=
  have cx := readQ_close (in_re_abs hM hw) (8 * μ' + 7)
  have cy := readQ_close (in_im_abs hM hw) (8 * μ' + 7)
  have e4 : Q.Eqv (mq 4 * invSucc (8 * μ' + 7)) (invSucc (2 * μ' + 1)) := Q.eqv_symm (half_eq_4u μ')
  { z := w, hz := hw, px := readQ w.re (8 * μ' + 7) M, py := readQ w.im (8 * μ' + 7) M, E0 := 2 * μ' + 1,
    δ := invSucc (2 * (2 * μ' + 1) + 1), c' := 2 * (2 * μ' + 1) + 1,
    hpx := readQ_abs _ _ _, hpy := readQ_abs _ _ _,
    hx1 := Q.lt_of_lt_of_le (Q.margin_lt (u_pos μ') (read_lo_q g.1 cx))
      (Q.le_of_eqv (Q.add_respects (Q.eqv_refl _) (Q.neg_respects e4))),
    hx2 := Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_respects (Q.eqv_refl _) (Q.eqv_symm e4))) (Q.margin_lt' (u_pos μ') (read_hi_q g.2.1 cx)),
    hy1 := Q.lt_of_lt_of_le (Q.margin_lt (u_pos μ') (read_lo_q g.2.2.1 cy))
      (Q.le_of_eqv (Q.add_respects (Q.eqv_refl _) (Q.neg_respects e4))),
    hy2 := Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_respects (Q.eqv_refl _) (Q.eqv_symm e4))) (Q.margin_lt' (u_pos μ') (read_hi_q g.2.2.2 cy)),
    hδ := R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) cx) (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) cy))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (u_double μ')))),
    hdc := Q.le_of_eqv (invSucc_double (2 * μ' + 1)) }

end Pt

/-! ## The band from a rectangle -/

/-- A positive rational is at least `1/(den + 1)`. -/
theorem mod_den_le {q : Q} (h : Q.Lt 0 q) : Q.Le (invSucc q.den) q := by
  unfold Q.Lt at h; unfold Q.Le invSucc
  simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h
  have h1 : (1 : Int) ≤ q.num := by omega
  have hd : (0 : Int) ≤ (q.den : Int) + 1 := by omega
  show (1 : Int) * (q.den : Int) ≤ q.num * ((q.den + 1 : Nat) : Int)
  have := Int.mul_le_mul_of_nonneg_right h1 hd
  push_cast; omega

theorem mod_pos (A N D c m : Nat) : Q.Lt 0 (modC A N D c * invSucc (4 * m + 3)) :=
  Q.lt_zero_mul (Q.lt_zero_mul (invSucc_posQ 1) (Q.lt_zero_mul (qpw_posW (Q.lt_zero_mul (invSucc_posQ 1)
    (invSucc_posQ _)) N) (invSucc_posQ _))) (invSucc_posQ _)

/-- The `ξ` index of the band: `Mx = (modC · 1/(4m+4)).den`. -/
def modMx (A N D c m : Nat) : Nat := (modC A N D c * invSucc (4 * m + 3)).den

theorem mod_qband (m : Nat) :
    Q.Eqv (invSucc 3 + invSucc (4 * m + 3)) (invSucc 1 * (invSucc 1 + invSucc (2 * m + 1))) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- **The band from a rectangle**: a rectangle with the data of `Cx.mod_xi_low` (edge bound `c`, exact count `N`,
  the zeros on the line and `1/(A+1)` apart) that contains `[0, 1] × [−T, T]` (in `w = s/2`) with margin `1/4`
  gives the band bound of box `(m, S)` for `S + 4 ≤ 2T`, with the explicit index `modKB (modMx A N D c m) T`. -/
theorem mod_band {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3)))
    {B0 : Nat} (hx0 : Q.Le (Q.abs x0) (mq B0)) (hy0 : Q.Le (Q.abs y0) (mq B0))
    {A : Nat} (N : Nat) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < N → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hre0 : ∀ i, i < N → R.Eqv (zs i).z.re (R.ofQ (invSucc 3)))
    (hap : ∀ i j, i < N → j < N → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r Xi c) (hcount : Eqv (xiCount hM c) (c2pi * ofR (R.ofQ (mq N))))
    {D : Nat} (hD1 : 1 ≤ D) (hW : Q.Le ((r.x2 + -r.x1) + (r.y2 + -r.y1)) (mq D))
    {T : Nat} (hx1 : Q.Le (r.x1 + invSucc 3) 0) (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2)
    (hy1 : Q.Le (r.y1 + invSucc 3) (-mq T)) (hy2 : Q.Le (mq T + invSucc 3) r.y2)
    {m S : Nat} (hST : S + 4 ≤ 2 * T) :
    BandBound m S (modKB (modMx A N D c m) T) := by
  intro s hs hS hre hre2 hk
  have hT : R.Le (norm s) (R.ofQ (mq (2 * T))) :=
    R.le_trans hS (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega))
  have hreq : R.Le (R.ofQ (invSucc 1)) s.re :=
    R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right (invSucc_nonneg (2 * m + 1))))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 + invSucc (2 * m + 1)))
        (e2 := .add (.const (invSucc 1)) (.const (invSucc (2 * m + 1)))) fun _ => Q.eqv_refl _)) hre)
  have ewr : R.Eqv (hf * s).re (R.ofQ (invSucc 1) * s.re) :=
    RE.eqv [s.re, s.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qrpr
  have ewi : R.Eqv (hf * s).im (R.ofQ (invSucc 1) * s.im) :=
    RE.eqv [s.re, s.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))
      (e2 := .mul (.const (invSucc 1)) (.var 1)) fun v => by qrpr
  have hh0 : Q.Le 0 (invSucc 1) := invSucc_nonneg 1
  -- `Re w ≥ 1/4 + 1/(4m+4)`
  have hw1 : R.Le (R.ofQ (invSucc 3 + invSucc (4 * m + 3))) (hf * s).re := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm ewr))
    refine R.le_trans ?_ (R.mul_le_mul_left' (R.ofQ_le hh0) hre)
    exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3 + invSucc (4 * m + 3)))
      (e2 := .mul (.const (invSucc 1)) (.add (.const (invSucc 1)) (.const (invSucc (2 * m + 1)))))
      fun v => by simp only [RE.ev]; exact mod_qband m)
  have hδre : R.Le (R.ofQ (invSucc (4 * m + 3))) (R.abs ((hf * s).re + -R.ofQ (invSucc 3))) := by
    refine R.le_trans ?_ (R.le_abs_self' _)
    refine R.le_trans ?_ (R.add_le_add hw1 (R.le_refl _))
    exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (4 * m + 3)))
      (e2 := .add (.const (invSucc 3 + invSucc (4 * m + 3))) (.neg (.const (invSucc 3)))) fun v => by qr2)
  have hwr0 : R.Le (R.ofQ 0) (hf * s).re :=
    R.le_trans (R.ofQ_le (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))) hw1
  have hwr2 : R.Le (hf * s).re (R.ofQ (mq 3 * invSucc 3)) := by
    refine R.le_trans (R.le_of_eqv ewr) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hh0) hre2) ?_)
    exact pfx_mulq (by unfold Q.Le mq ofInt invSucc; decide)
  have hsi : R.Le (R.abs s.im) (R.ofQ (mq (2 * T))) := R.le_trans (abs_im_le s) hT
  have hwi1 : R.Le (hf * s).im (R.ofQ (mq T)) := by
    refine R.le_trans (R.le_of_eqv ewi) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hh0)
      (R.le_trans (R.le_abs_self' _) hsi)) ?_)
    exact pfx_mulq (mod_qhalf T)
  have hwi2 : R.Le (R.ofQ (-mq T)) (hf * s).im := by
    have hn : R.Le (-s.im) (R.ofQ (mq (2 * T))) := R.le_trans (R.le_trans (R.neg_le_neg (negabs_le _))
      (R.le_of_eqv (RE.eqv [R.abs s.im] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qr2))) hsi
    have h2 : R.Le (R.ofQ (invSucc 1) * -s.im) (R.ofQ (invSucc 1) * R.ofQ (mq (2 * T))) :=
      R.mul_le_mul_left' (R.ofQ_le hh0) hn
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm ewi))
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg h2) (R.le_of_eqv ?_))
    · exact RE.eqv [] (e1 := .const (-mq T)) (e2 := .neg (.mul (.const (invSucc 1)) (.const (mq (2 * T))))) fun v => by
        simp only [RE.ev]; exact mod_qnhalf T
    · exact RE.eqv [s.im] (e1 := .neg (.mul (.const (invSucc 1)) (.neg (.var 0))))
        (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qr2
  -- the margins
  have g : R.Le (R.ofQ r.x1 + R.ofQ (invSucc 3)) (hf * s).re ∧ R.Le ((hf * s).re + R.ofQ (invSucc 3)) (R.ofQ r.x2) ∧
      R.Le (R.ofQ r.y1 + R.ofQ (invSucc 3)) (hf * s).im ∧ R.Le ((hf * s).im + R.ofQ (invSucc 3)) (R.ofQ r.y2) :=
    ⟨R.le_of_eqv_of_le R.ofQ_add (R.le_trans (R.ofQ_le hx1) hwr0),
     R.le_trans (R.add_le_add hwr2 (R.le_refl _)) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le hx2)),
     R.le_of_eqv_of_le R.ofQ_add (R.le_trans (R.ofQ_le hy1) hwi2),
     R.le_trans (R.add_le_add hwi1 (R.le_refl _)) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le hy2))⟩
  have q4 : Q.Le 0 (invSucc 3) := invSucc_nonneg 3
  have hwin : r.In (hf * s) :=
    ⟨⟨R.le_trans (R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right q4)) (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add)
        (R.le_refl _))) g.1,
      R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [(hf * s).re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
        fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.ofQ_le q4))) g.2.1⟩,
     ⟨R.le_trans (R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right q4)) (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add)
        (R.le_refl _))) g.2.2.1,
      R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [(hf * s).im] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
        fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.ofQ_le q4))) g.2.2.2⟩⟩
  have hxi0 := mod_xi_low hM hM1 hin hx0 hy0 N zs h0s hre0 hap hlow hcount hD1 hW (invSucc_nonneg (4 * m + 3))
    (invSucc_le_one _) (mod_zpt hM hwin g) hδre
  have hxi : R.Le (R.ofQ (invSucc (modMx A N D c m))) (norm (Xi (hf * s))) :=
    R.le_trans (R.ofQ_le (mod_den_le (mod_pos A N D c m))) hxi0
  exact mod_caseB hs hS hreq hre2 hT hk hxi

end Cx

end TDLean.Constructive
