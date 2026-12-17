/-
  TDLean.Constructive.CxRHGood -- **RH puts every zero of `ξ` on the critical line.**

  The hypothesis of `Cx.good_pi01` discharged: under `RiemannHypothesis`, every zero `w` of `ξ` (in `w = s/2`) with
  `‖w‖ ≤ S` has `Re w = ¼` (`Cx.gd_re_of_zero`). To the right of the line, a rational gap `Re w ≥ ¼ + 1/(M+1)`
  (`Cx.gd_gap`) puts `w` either near `½`, where `|ξ| ≥ ¼` (`Cx.xi_near_half`), or in the strip domain, where
  `ξ(w) = w·π^{−w}Γ(w)·(2w − 1)ζ(2w)` and every factor is bounded below, the last one by RH (`Cx.gd_xi_far`); either
  way `ξ(w) ≠ 0`. The left side follows from `ξ(½ − w) = ξ(w)`. Hence `Cx.gd_online` (the listed zeros of any height
  data are on the line) and **`Cx.good_pi01' : GoodHeights → (RiemannHypothesis ↔ ∀ n, rhTest n (Kexp G n) = true)`**.

  **Why `GoodHeights` cannot be supplied today.** Height data lists the zeros `1/(A+1)` apart with an exact count, so
  every listed zero is simple (`Cx.gd_simple`, from `Cx.simple_of_count`): data at every height would prove that all
  zeros of `ξ` are simple, an open conjecture. The reduction that avoids zeros altogether is `Cx.pi01_of_bands`: an
  explicit `KB` with `RH → ∀ n, BandBound n n (KB n)` makes RH a Π⁰₁ sentence. That remaining lemma is the classical
  bound `|1/ζ| ≪ t^ε` under RH (Borel–Carathéodory on `log ζ`), but with a constant free of L1's rate; the library's
  `Cx.LogHyp.log_bc` still carries the apartness rate inside a logarithm.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHModulusGood
import TDLean.Constructive.CxXiA1
import TDLean.Constructive.CxZPtGen
import TDLean.Constructive.PiFacts
import TDLean.Constructive.CxKnDesc
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- A rational gap from `a < x`: `a + 1/(4N+4) ≤ x`, with `N` the witness index. -/
theorem gd_gap {a : Q} {x : R} (h : R.Lt (R.ofQ a) x) : R.Le (R.ofQ (a + invSucc (4 * h.n + 3))) x := by
  intro n
  have L1 : Q.Le (x.seq h.n) (x.seq n + (invSucc h.n + invSucc n)) := le_add_of_abs_sub_le (x.reg h.n n)
  have W : Q.Le (a + (invSucc h.n + invSucc h.n)) (x.seq h.n) := Q.le_of_lt h.witness
  have c1 : Q.Le (a + (invSucc h.n + invSucc h.n)) (x.seq n + (invSucc h.n + invSucc n)) := Q.le_trans W L1
  have c2 : Q.Le ((a + invSucc h.n) + invSucc h.n) ((x.seq n + invSucc n) + invSucc h.n) :=
    Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring))
      (Q.le_trans c1 (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring)))
  have c3 : Q.Le (a + invSucc h.n) (x.seq n + invSucc n) := le_of_add_le_add_right c2
  have q4 : Q.Le (invSucc (4 * h.n + 3)) (invSucc h.n) := invSucc_anti (by omega)
  have c4 : Q.Le (a + invSucc (4 * h.n + 3)) (x.seq n + invSucc n) :=
    Q.le_trans (Q.add_le_add (Q.le_refl a) q4) c3
  exact Q.le_trans c4 (Q.add_le_add (Q.le_refl _)
    (Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg n)) (Q.le_refl _)))

/-- `R.Le (R.ofQ 1) (R.ofQ (mq C) * normSq z)` is impossible at a zero of `z`. -/
theorem gd_false_of_zero {z : Cx} {C : Nat} (h0 : Eqv z (ofR (R.ofQ 0)))
    (h : R.Le (R.ofQ 1) (R.ofQ (mq C) * normSq z)) : False := by
  have e : R.Eqv (R.ofQ (mq C) * normSq z) (R.ofQ 0) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (normSq_respects h0) (normSq_ofR _)))
      (RE.eqv [] (e1 := .mul (.const (mq C)) (.mul (.const 0) (.const 0))) (e2 := .const 0) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, Int.zero_mul, Int.mul_zero])
  have hq := R.ofQ_le_reflect (R.le_trans h (R.le_of_eqv e))
  exact absurd hq (by decide)

/-- **Away from `w = ½`, under RH**: every factor of `ξ(w) = w·π^{−w}Γ(w)·(2w − 1)ζ(2w)` is bounded below, so
`1 ≤ C·|ξ(w)|²` for some `C`. -/
theorem gd_xi_far (hRH : RiemannHypothesis) {S k m : Nat} {w : Cx}
    (hq : R.Le (R.ofQ (invSucc 3)) w.re) (hw : R.Le (norm w) (R.ofQ (mq S)))
    (hk : R.Le (R.ofQ (invSucc k)) (norm (w + -hf)))
    (hm : R.Le (R.ofQ (invSucc 1 + invSucc m)) (w + w).re) :
    ∃ C : Nat, R.Le (R.ofQ 1) (R.ofQ (mq C) * normSq (Xi w)) := by
  have hfd : FD 3 S k w := ⟨hq, hw, hk⟩
  have hc := FD_cdom hfd
  have hX := Xi_strip hfd
  have e1 := zeta1_eq hc.1.1 hc.1.2 ⟨k, hc.2⟩
  have hX2 : Eqv (Xi w) ((w * (exp (-(w * ofR R.lpi)) * Gam 3 S w hq hw)) *
      zeta1 3 (S + S) (w + w) hc.1.1 hc.1.2) :=
    eqv_trans hX (eqv_trans (mul_respects (pw_fact w) (eqv_refl _)) (eqv_trans (swap4 _ _ _ _)
      (mul_respects (eqv_refl _) e1)))
  have hN : R.Eqv (normSq (Xi w)) ((normSq w * (normSq (exp (-(w * ofR R.lpi))) * normSq (Gam 3 S w hq hw))) *
      normSq (zeta1 3 (S + S) (w + w) hc.1.1 hc.1.2)) :=
    R.eqv_trans (normSq_respects hX2) (R.eqv_trans (normSq_mul _ _)
      (R.mul_respects (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_mul _ _))) (R.eqv_refl _)))
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hq
  have hreS : R.Le w.re (R.ofQ (mq S)) := R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le w) hw)
  have b1 := one_le_nsq (k := 3) (R.le_trans hq (R.le_trans (R.le_abs_self' _) (abs_re_le w)))
  have b2 := one_le_of_inv (exp_lpi_low h0 hreS)
  have b3 := one_le_of_inv (gam_low_all hq hw)
  have hm' : R.Le (R.ofQ (invSucc m)) (R.abs ((w + w).re + -R.ofQ (invSucc 1))) := by
    refine R.le_trans ?_ (R.le_abs_self' _)
    have t := R.add_le_add hm (R.le_refl (-R.ofQ (invSucc 1)))
    refine R.le_trans (R.le_of_eqv ?_) t
    exact RE.eqv [] (e1 := .const (invSucc m))
      (e2 := .add (.const (invSucc 1 + invSucc m)) (.neg (.const (invSucc 1)))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
  obtain ⟨kz, hz⟩ := hRH 3 (S + S) (w + w) hc.1.1 hc.1.2 m hm'
  have b4 := one_le_nsq hz
  have b := one_le_mul2 (one_le_mul2 b1 (one_le_mul2 b2 b3)) b4
  exact ⟨_, R.le_trans b (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hN)))⟩

/-- The rational gap below: from `x < a`, `x ≤ a − 1/(N+1)` with `N` the witness index. -/
theorem gd_gap2 {a : Q} {x : R} (h : R.Lt x (R.ofQ a)) : R.Le x (R.ofQ (a + -invSucc h.n)) := by
  intro n
  have L1 : Q.Le (x.seq n) (x.seq h.n + (invSucc n + invSucc h.n)) := le_add_of_abs_sub_le (x.reg n h.n)
  have W : Q.Le (x.seq h.n + (invSucc h.n + invSucc h.n)) a := Q.le_of_lt h.witness
  have c1 : Q.Le (x.seq n + invSucc h.n) (a + invSucc n) :=
    Q.le_trans (Q.add_le_add L1 (Q.le_refl _)) (Q.le_trans (Q.le_of_eqv (by
      unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring)) (Q.add_le_add W (Q.le_refl _)))
  have c2 : Q.Le (x.seq n) ((a + -invSucc h.n) + invSucc n) := by
    have t := Q.add_le_add c1 (Q.le_refl (-invSucc h.n))
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans t (Q.le_of_eqv ?_))
    · unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
    · unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
  exact Q.le_trans c2 (Q.add_le_add (Q.le_refl _) (le_add_of_nonneg_right (invSucc_nonneg n)))

theorem gd_w_alg (w : Cx) : Eqv w ((w + -hf) + hf) :=
  ⟨RE.eqv [(w).re, (w).im, (hf).re, (hf).im]
      (e1 := (.var 0)) (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.var 2))) fun v => by qringc,
    RE.eqv [(w).re, (w).im, (hf).re, (hf).im]
      (e1 := (.var 1)) (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.var 3))) fun v => by qringc⟩

theorem gd_qhalf (M : Nat) :
    Q.Le (invSucc 1 + invSucc M) ((invSucc 3 + invSucc M) + (invSucc 3 + invSucc M)) := by
  refine Q.le_trans (Q.add_le_add (Q.le_refl _) (le_add_of_nonneg_right (invSucc_nonneg M))) (Q.le_of_eqv ?_)
  unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring

/-- **No zero of `ξ` to the right of the line, under RH**: a zero `w` with `‖w‖ ≤ S` cannot have
`Re w ≥ ¼ + 1/(M+1)`. -/
theorem gd_no_right (hRH : RiemannHypothesis) {S M : Nat} {w : Cx} (h0 : Eqv (Xi w) (ofR (R.ofQ 0)))
    (hw : R.Le (norm w) (R.ofQ (mq S))) (hg : R.Le (R.ofQ (invSucc 3 + invSucc M)) w.re) : False := by
  have hq : R.Le (R.ofQ (invSucc 3)) w.re :=
    R.le_trans (R.ofQ_le (le_add_of_nonneg_right (invSucc_nonneg M))) hg
  have hm : R.Le (R.ofQ (invSucc 1 + invSucc M)) (w + w).re :=
    R.le_trans (R.ofQ_le (gd_qhalf M)) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hg hg))
  match (ltQ_margin nHalf).cotrans (norm (w + -hf)) with
  | .inl hl =>
    obtain ⟨C, hC⟩ := gd_xi_far hRH hq hw (R.le_of_lt hl) hm
    exact gd_false_of_zero h0 hC
  | .inr hr =>
    have hn := R.le_of_lt hr
    have h1 : R.Le (norm (w + -hf)) (R.ofQ (mq 1)) := R.le_trans hn (R.ofQ_le (invSucc_le_one nHalf))
    have hw4 : R.Le (norm w) (R.ofQ (mq 4)) :=
      R.le_trans (R.le_of_eqv (norm_respects (gd_w_alg w)))
        (R.le_trans (bd_add h1 norm_hf_le) (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))
    have hx := xi_near_half hw4 hn
    have e : R.Eqv (norm (Xi w)) (R.ofQ 0) :=
      R.eqv_trans (norm_respects h0) (R.eqv_trans (norm_ofR _) R.abs_zero_eqv)
    exact absurd (R.ofQ_le_reflect (R.le_trans hx (R.le_of_eqv e))) (by decide)

/-- **Under RH every zero of `ξ` is on the critical line**: `ξ(w) = 0`, `‖w‖ ≤ S` give `Re w = ¼`. -/
theorem gd_re_of_zero (hRH : RiemannHypothesis) {S : Nat} {w : Cx} (h0 : Eqv (Xi w) (ofR (R.ofQ 0)))
    (hw : R.Le (norm w) (R.ofQ (mq S))) : R.Eqv w.re (R.ofQ (invSucc 3)) := by
  refine R.le_antisymm (R.le_of_not_lt fun hl => ?_) (R.le_of_not_lt fun hl => ?_)
  · exact gd_no_right hRH h0 hw (gd_gap hl)
  · -- mirror: `v = ½ − w` is a zero with `Re v ≥ ¼ + 1/(N+1)`
    have hv0 : Eqv (Xi (hf + -w)) (ofR (R.ofQ 0)) := eqv_trans (Xi_symm w) h0
    have hvS := norm_hfw hw
    have hg := gd_gap2 hl
    have hge : R.Le (R.ofQ (invSucc 3 + invSucc hl.n)) (hf + -w).re := by
      have t := R.add_le_add (R.le_refl (R.ofQ (invSucc 1))) (R.neg_le_neg hg)
      refine R.le_trans (R.le_of_eqv ?_) t
      exact RE.eqv [] (e1 := .const (invSucc 3 + invSucc hl.n))
        (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3 + -invSucc hl.n)))) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv invSucc
          simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
    exact gd_no_right hRH hv0 hvS hge

/-- **RH puts the listed zeros of any height data on the line.** -/
theorem gd_online (hRH : RiemannHypothesis) {n : Nat} (H : HData n) : OnLine H :=
  fun i hi => gd_re_of_zero hRH (H.h0s i hi) (in_norm_le H.hM (H.zs i).hz)

/-- **RH as one Π⁰₁ sentence with an explicit modulus, given good heights** (the on-line hypothesis of
`Cx.good_pi01` discharged). -/
theorem good_pi01' (G : GoodHeights) : RiemannHypothesis ↔ ∀ n, rhTest n (Kexp G n) = true :=
  good_pi01 G fun h n => gd_online h (G n)

/-! ## What the height data already forces, and the reduction to a band bound -/

/-- **Height data forces simple zeros.** The listed zeros are `1/(A+1)` apart and the count is exact, so each is a
simple zero: `|ξ′(zⱼ)| ≥ q > 0` (`Cx.simple_of_count`). Hence `GoodHeights` (data at every height) implies that every
zero of `ξ` is simple, which is an open conjecture: `GoodHeights` cannot be supplied unconditionally today. -/
theorem gd_simple {n : Nat} (H : HData n) :
    ∀ j, j < H.N → ∃ q : Q, Q.Lt 0 q ∧ R.Le (R.ofQ q) (norm (Xid (H.zs j).z)) :=
  simple_of_count H.hM H.hM1 H.hin H.N (xiHolo H.hM) (xiHolo (bigSq_bd H.hx0 H.hy0 _)) H.zs H.h0s H.hap
    H.hlow H.hcount

/-- **The reduction without height data.** For any explicit `KB : Nat → Nat`, if RH gives the band bound with index
`KB n` on every box, then RH is the single Π⁰₁ sentence `∀ n, rhTest n (3·modKbox (KB n) + 2) = true`. No zeros are
listed, counted or separated: the remaining lemma is an explicit `KB` with `RH → ∀ n, BandBound n n (KB n)` — the
lower bound `|(s−1)ζ(s)| ≥ 1/(KB n + 1)` on the band of box `n` under RH, with a constant that does not depend on the
(non-explicit) rate of L1. -/
theorem pi01_of_bands (KB : Nat → Nat) (hB : RiemannHypothesis → ∀ n, BandBound n n (KB n)) :
    RiemannHypothesis ↔ ∀ n, rhTest n (3 * modKbox (KB n) + 2) = true :=
  ⟨fun h n => loc_modulus_gen (hB h n), rh_of_bound _⟩

end Cx

end TDLean.Constructive

