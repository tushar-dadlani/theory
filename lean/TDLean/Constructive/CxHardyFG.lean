/-
  TDLean.Constructive.CxHardyFG -- **G6a (Hardy): Fubini against the Gaussian**.

  `F(t, s) = e^{−εt²}·H(s + iy)·e^{its/2}` is jointly uniformly continuous on squares (`Cx.uc2_FG`), so by
  `Cx.fubini_rect` the `t`-integral of `e^{−εt²}∫ H(s + iy)e^{its/2} ds` is the `s`-integral of
  `H(s + iy)∫ e^{−εt²}e^{its/2} dt`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxUC2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The Gaussian `e^{−at²}`. -/
abbrev gEa (a : R) (t : R) : Cx := gHr a (R.ofQ 0) t

theorem gEa_norm {a : R} (ha : R.Le (R.ofQ 0) a) (t : R) : R.Le (norm (gEa a t)) (R.ofQ (mq 2)) := by
  refine R.le_trans (gF_norm_le a t _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans
    (R.exp_mono (R.le_trans (R.add_le_add (R.le_of_eqv (RE.eqv [a] (e1 := .mul (.var 0) (.mul (.const 0) (.const 0)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; qeq)) (R.neg_le_neg (R.mul_nonneg ha (R.mul_self_nonneg t))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by
        simp only [RE.ev]; decide)))) (R.le_of_eqv R.exp_zero))) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; decide)))

/-- Clamp onto `[−(U+1), U+1]`. -/
abbrev clU (U : Nat) (s : R) : R := R.clampQ (-(mq (U + 1))) (mq (U + 1)) s

theorem clU_abs (U : Nat) (s : R) : R.Le (R.abs (clU U s)) (R.ofQ (mq (U + 1))) := clM_abs (U + 1) s

theorem uc2_phU (U M : Nat) (hUM : U + 1 ≤ M) : UC2 (fun t s => phH t (clU U s)) M (ωph M) :=
  fun k t t' v v' ht ht' _ _ htt hvv =>
    uc2_phase M k t t' (clU U v) (clU U v') ht ht'
      (R.le_trans (clU_abs U v) (R.ofQ_le (rHk_q2 (by omega)))) (R.le_trans (clU_abs U v') (R.ofQ_le (rHk_q2 (by omega))))
      htt (R.le_trans (R.abs_clampQ_sub _ _ v v') hvv)

section FG
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2)

include hy in
theorem HT_ucs : ∃ ω : Nat → Nat, ∀ k z w, sBox A y0 z → sBox A y0 w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ω k))) →
    R.Le (norm (HT A hy0 hcos z + -HT A hy0 hcos w)) (R.ofQ (invSucc k)) := by
  obtain ⟨ω, hD⟩ := HT_hasDeriv A hy0 hcos hy
  exact ⟨_, uc_of_deriv (fun e h => sBox_resp e h) hD (fun z hz => HT'_bd A hy0 hcos hy hz) (fun e => HT_resp A hy0 hcos e)⟩

include hy0 in
theorem hp_box {U : Nat} (hU : U + 1 ≤ A) {y : Q} (hy1 : Q.Le 0 y) (hyy : Q.Le y y0) (s : R) :
    sBox A y0 (hp y (-(mq (U + 1))) (mq (U + 1)) s) :=
  ⟨⟨R.le_trans (R.ofQ_le (rHk_q1 hU)) (R.clampQ_lo _ _ s), R.le_trans (R.clampQ_hi (Q.le_of_lt (rHk_lt U)) s) (R.ofQ_le (rHk_q2 hU))⟩,
   ⟨R.ofQ_le (Q.le_trans (qneg_nonpos hy0) hy1), R.ofQ_le hyy⟩⟩

/-- **The Fubini integrand** `F(t, s) = e^{−εt²}·H(s + iy)·e^{its/2}`. -/
abbrev FG (a : R) (U : Nat) (y : Q) (t s : R) : Cx :=
  gEa a t * (HT A hy0 hcos (hp y (-(mq (U + 1))) (mq (U + 1)) s) * phH t (clU U s))

include hy in
theorem uc2_FG {a : R} {Aa J : Nat} (ha0 : R.Le (R.ofQ (invSucc J)) a) (haA : R.Le (norm (ofR a)) (R.ofQ (mq Aa)))
    {U M : Nat} (hU : U + 1 ≤ A) (hUM : U + 1 ≤ M) {y : Q} (hy1 : Q.Le 0 y) (hyy : Q.Le y y0) :
    ∃ ω, UC2 (FG A hy0 hcos a U y) M ω := by
  obtain ⟨ωH, hH⟩ := HT_ucs A hy0 hcos hy
  have hHs : UCI (fun s => HT A hy0 hcos (hp y (-(mq (U + 1))) (mq (U + 1)) s)) M ωH := fun k s s' _ _ h =>
    hH k _ _ (hp_box A hy0 hU hy1 hyy s) (hp_box A hy0 hU hy1 hyy s') (R.le_trans (norm_hp_sub _ _ _ s s') h)
  have hz0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 0)) :=
    R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))) (R.ofQ_le (ofInt_nonneg 0))
  have hg := gHr_locuc haA hz0 M
  have ha0' : R.Le (R.ofQ 0) a := R.le_trans (R.ofQ_le (invSucc_nonneg _)) ha0
  exact ⟨_, uc2_mul (uc2_of_t hg) (uc2_mul (uc2_of_s hHs) (uc2_phU U M hUM)
    (fun _ s _ _ => HT_bd A hy0 hcos hy (hp_box A hy0 hU hy1 hyy s)) (fun t s _ _ => phH_norm t (clU U s)))
    (fun t _ _ _ => gEa_norm ha0' t) (fun t s _ _ => bd_mul (HT_bd A hy0 hcos hy (hp_box A hy0 hU hy1 hyy s)) (phH_norm t (clU U s)))⟩

end FG

end Cx

end TDLean.Constructive
