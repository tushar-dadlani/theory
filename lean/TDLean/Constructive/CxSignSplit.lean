/-
  TDLean.Constructive.CxSignSplit -- **C1 (Selberg): a gap between `∫|Re g|` and `|∫Re g|` forces both signs**.

  If `∫ᵤᵛ|Re g| ≥ |∫ᵤᵛ Re g| + 2θ′(v−u) + 2(v−u)/(k+1) + δ₀` (`θ′ = θ + 2/(k+1)`, `δ₀ > 0`), then on the Riemann grid of
  mesh `≤ 1/(ω(2k+1)+1)` some point has `Re g ≥ θ` (`Cx.wsign_pos`) and some point has `Re g ≤ −θ` (`Cx.wsign_neg`).
  The point is found by a finite search on rational approximations (`Cx.anyLE`); if the search fails, every grid value is
  `≤ θ′`, so `|Re g| ≤ 2θ′ − Re g` on the grid and the Riemann sums give `∫|Re g| ≤ |∫Re g| + 2θ′(v−u) + 2(v−u)/(k+1)`,
  a contradiction.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLowInt
import TDLean.Constructive.CxHardyGrid
import TDLean.Constructive.CxSubst
import TDLean.Constructive.CxExpLog
import TDLean.Constructive.CxHardyFin
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `(N+1)·step = v − u`. -/
theorem step_sumR (u v : Q) (N : Nat) (c : Q) :
    R.Eqv (R.sumR (fun _ => R.ofQ (c * R.step u v N)) N) (R.ofQ (c * (v + -u))) := by
  refine R.eqv_trans (R.sumR_const _ N) (R.ofQ_eqv ?_)
  unfold R.step Q.Eqv ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, sub_def]; push_cast; iring

/-- **A gap forces a large positive grid value.** -/
theorem wsign_pos {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) {u v : Q} (hu : Q.Le (Q.abs u) (mq M))
    (hv : Q.Le (Q.abs v) (mq M)) (huv : Q.Le u v) {k N : Nat} (hmesh : Q.Le (Q.abs (R.step u v N)) (invSucc (ω (2 * k + 1))))
    {θ δ0 : Q} (hθ : Q.Le 0 θ) (hδ : Q.Lt 0 δ0)
    (hgap : R.Le (R.abs (intI g hg hu hv).re +
        R.ofQ (mq 2 * (θ + invSucc k + invSucc k) * (v + -u) + mq 2 * (v + -u) * invSucc k + δ0)) (intI _ (uci_absre hg) hu hv).re) :
    ∃ i, i ≤ N ∧ R.Le (R.ofQ θ) (g (R.ofQ (R.pt u v N i))).re := by
  let r : Nat → Q := fun i => -((g (R.ofQ (R.pt u v N i))).re.seq k)
  cases h : anyLE r (-(θ + invSucc k)) N with
  | true =>
    obtain ⟨i, hi, hl⟩ := anyLE_true r _ N h
    refine ⟨i, hi, R.le_trans ?_ (hi_of_abs (R.abs_sub_seq (g (R.ofQ (R.pt u v N i))).re k))⟩
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const θ) (e2 := .add (.const (θ + invSucc k)) (.neg (.const (invSucc k))))
      fun _ => by qfm)) (R.add_le_add (R.ofQ_le ?_) (R.le_refl _))
    have := hl; simp only [r] at this
    unfold Q.Le at this ⊢; simp only [neg_num, neg_den, Int.neg_mul] at this; push_cast at this ⊢; omega
  | false =>
    exfalso
    have hall : ∀ i, i ≤ N → R.Le (g (R.ofQ (R.pt u v N i))).re (R.ofQ (θ + invSucc k + invSucc k)) := fun i hi => by
      have nl := anyLE_false r _ N h i hi
      have hlt : Q.Le ((g (R.ofQ (R.pt u v N i))).re.seq k) (θ + invSucc k) := by
        simp only [r] at nl
        unfold Q.Le at nl ⊢; simp only [neg_num, neg_den, Int.neg_mul] at nl; push_cast at nl ⊢; omega
      refine R.le_trans (R.le_of_eqv (RE.eqv [(g (R.ofQ (R.pt u v N i))).re] (e1 := .var 0)
        (e2 := .add (.add (.var 0) (.neg (.const (invSucc k)))) (.const (invSucc k))) fun _ => by qfm))
        (R.le_trans (R.add_le_add (lo_of_abs (R.abs_sub_seq (g (R.ofQ (R.pt u v N i))).re k)) (R.le_refl _)) ?_)
      exact R.le_trans (R.add_le_add (R.ofQ_le hlt) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (θ + invSucc k)) (.const (invSucc k))) (e2 := .const (θ + invSucc k + invSucc k)) fun _ => by qfm))
    iset θ' : Q := θ + invSucc k + invSucc k with hθ'
    have hθ'0 : Q.Le 0 θ' := Q.add_nonneg (Q.add_nonneg hθ (invSucc_nonneg k)) (invSucc_nonneg k)
    have hst := step_nonneg huv N
    -- Riemann sums
    have I1 := R.integral_spec (reUCI hg) hu hv k N hmesh
    have I2 := R.integral_spec (reUCI (uci_absre hg)) hu hv k N hmesh
    have hab : Q.Eqv (Q.abs (v - u)) (v + -u) := by
      have h0 : Q.Le 0 (v - u) := Q.sub_nonneg' huv
      exact Q.eqv_trans (Q.abs_of_nonneg h0) (by unfold Q.Eqv; simp only [sub_def])
    -- `RS|·| ≤ 2θ′(v−u) − RS`
    have hRS : R.Le (R.RS (fun x => (ofR (R.abs (g x).re)).re) u v N)
        (R.ofQ (mq 2 * θ' * (v + -u)) + -R.RS (fun x => (g x).re) u v N) := by
      unfold R.RS
      refine R.le_trans (R.sumR_le (c := fun i => R.ofQ (mq 2 * θ' * R.step u v N) + -((g (R.ofQ (R.pt u v N i))).re * R.ofQ (R.step u v N)))
        fun i hi => ?_) ?_
      · show R.Le (R.abs (g (R.ofQ (R.pt u v N i))).re * R.ofQ (R.step u v N)) _
        have hb : R.Le (R.abs (g (R.ofQ (R.pt u v N i))).re) (R.ofQ (mq 2 * θ') + -(g (R.ofQ (R.pt u v N i))).re) := by
          refine R.abs_le_of_both ?_ ?_
          · refine R.le_trans (R.le_of_eqv (RE.eqv [(g (R.ofQ (R.pt u v N i))).re] (e1 := .var 0)
              (e2 := .add (.add (.var 0) (.var 0)) (.neg (.var 0))) fun _ => by qfm)) (R.le_trans (R.add_le_add (R.add_le_add (hall i hi)
                (hall i hi)) (R.le_refl _)) (R.le_of_eqv (RE.eqv [(g (R.ofQ (R.pt u v N i))).re]
                (e1 := .add (.add (.const θ') (.const θ')) (.neg (.var 0))) (e2 := .add (.const (mq 2 * θ')) (.neg (.var 0))) fun _ => by qfm)))
          · refine R.le_trans (R.le_of_eqv (RE.eqv [(g (R.ofQ (R.pt u v N i))).re] (e1 := .neg (.var 0))
              (e2 := .add (.const 0) (.neg (.var 0))) fun _ => by qfm)) (R.add_le_add (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) hθ'0)) (R.le_refl _))
        refine R.le_trans (R.mul_le_mul_nonneg hb (R.ofQ_le hst)) (R.le_of_eqv ?_)
        exact RE.eqv [(g (R.ofQ (R.pt u v N i))).re] (e1 := .mul (.add (.const (mq 2 * θ')) (.neg (.var 0))) (.const (R.step u v N)))
          (e2 := .add (.const (mq 2 * θ' * R.step u v N)) (.neg (.mul (.var 0) (.const (R.step u v N))))) fun _ => by qfm
      · refine R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.sumR_sub _ _ N)) (R.add_respects (step_sumR u v N (mq 2 * θ')) (R.eqv_refl _)))
    -- the contradiction
    have hc : R.Le (intI _ (uci_absre hg) hu hv).re
        (R.abs (intI g hg hu hv).re + R.ofQ (mq 2 * θ' * (v + -u) + mq 2 * (v + -u) * invSucc k)) := by
      have e1 : R.Le (intI _ (uci_absre hg) hu hv).re (R.RS (fun x => (ofR (R.abs (g x).re)).re) u v N + R.ofQ (invSucc k * (v + -u))) := by
        refine R.le_trans (R.le_of_eqv (RE.eqv [(intI _ (uci_absre hg) hu hv).re, R.RS (fun x => (ofR (R.abs (g x).re)).re) u v N]
          (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun _ => by qfm))
          (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) (R.le_trans I2 (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mulE _ _)) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv hab)) (ofQ_mulE _ _)))))))
      have e2 : R.Le (-R.RS (fun x => (g x).re) u v N) (R.abs (intI g hg hu hv).re + R.ofQ (invSucc k * (v + -u))) := by
        refine R.le_trans (R.le_of_eqv (RE.eqv [(intI g hg hu hv).re, R.RS (fun x => (g x).re) u v N]
          (e1 := .neg (.var 1)) (e2 := .add (.neg (.var 0)) (.add (.var 0) (.neg (.var 1)))) fun _ => by qfm))
          (R.add_le_add (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))
            (R.le_trans (R.le_abs_self' _) (R.le_trans I1 (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mulE _ _)) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv hab)) (ofQ_mulE _ _)))))))
      refine R.le_trans e1 (R.le_trans (R.add_le_add hRS (R.le_refl _)) ?_)
      refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) e2) (R.le_refl _)) (R.le_of_eqv ?_)
      exact RE.eqv [R.abs (intI g hg hu hv).re] (e1 := .add (.add (.const (mq 2 * θ' * (v + -u))) (.add (.var 0) (.const (invSucc k * (v + -u)))))
          (.const (invSucc k * (v + -u))))
        (e2 := .add (.var 0) (.const (mq 2 * θ' * (v + -u) + mq 2 * (v + -u) * invSucc k))) fun _ => by qfm
    have hδ0 := R.le_trans hgap hc
    have : Q.Le δ0 0 := by
      refine R.ofQ_le_reflect (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add hδ0 (R.le_refl
        (-(R.abs (intI g hg hu hv).re + R.ofQ (mq 2 * θ' * (v + -u) + mq 2 * (v + -u) * invSucc k))))) (R.le_of_eqv ?_)))
      · exact RE.eqv [R.abs (intI g hg hu hv).re] (e1 := .const δ0)
          (e2 := .add (.add (.var 0) (.const (mq 2 * θ' * (v + -u) + mq 2 * (v + -u) * invSucc k + δ0)))
            (.neg (.add (.var 0) (.const (mq 2 * θ' * (v + -u) + mq 2 * (v + -u) * invSucc k))))) fun _ => by qfm
      · exact RE.eqv [R.abs (intI g hg hu hv).re] (e1 := .add (.add (.var 0) (.const (mq 2 * θ' * (v + -u) + mq 2 * (v + -u) * invSucc k)))
          (.neg (.add (.var 0) (.const (mq 2 * θ' * (v + -u) + mq 2 * (v + -u) * invSucc k))))) (e2 := .const 0) fun _ => by qfm
    unfold Q.Lt at hδ; unfold Q.Le at this; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
      Int.zero_mul, Int.mul_one] at hδ this
    omega

/-- **A gap forces a large negative grid value.** -/
theorem wsign_neg {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) {u v : Q} (hu : Q.Le (Q.abs u) (mq M))
    (hv : Q.Le (Q.abs v) (mq M)) (huv : Q.Le u v) {k N : Nat} (hmesh : Q.Le (Q.abs (R.step u v N)) (invSucc (ω (2 * k + 1))))
    {θ δ0 : Q} (hθ : Q.Le 0 θ) (hδ : Q.Lt 0 δ0)
    (hgap : R.Le (R.abs (intI g hg hu hv).re +
        R.ofQ (mq 2 * (θ + invSucc k + invSucc k) * (v + -u) + mq 2 * (v + -u) * invSucc k + δ0)) (intI _ (uci_absre hg) hu hv).re) :
    ∃ i, i ≤ N ∧ R.Le (g (R.ofQ (R.pt u v N i))).re (R.ofQ (-θ)) := by
  have hn := uci_neg hg
  have e1 : R.Eqv (R.abs (intI (fun t => -g t) hn hu hv).re) (R.abs (intI g hg hu hv).re) :=
    R.eqv_trans (R.abs_respects (intI_neg hg hn hu hv).1) (R.abs_neg_eqv _)
  have e2 : Eqv (intI _ (uci_absre hn) hu hv) (intI _ (uci_absre hg) hu hv) :=
    intI_congr _ _ hu hv hu hv fun t => ⟨R.abs_neg_eqv _, R.eqv_refl _⟩
  obtain ⟨i, hi, h⟩ := wsign_pos hn hu hv huv hmesh hθ hδ
    (R.le_trans (R.add_le_add (R.le_of_eqv e1) (R.le_refl _)) (R.le_trans hgap (R.le_of_eqv (R.eqv_symm e2.1))))
  refine ⟨i, hi, R.le_trans (R.le_of_eqv (RE.eqv [(g (R.ofQ (R.pt u v N i))).re] (e1 := .var 0) (e2 := .neg (.neg (.var 0)))
    fun _ => by qfm)) (R.le_trans (R.neg_le_neg h) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const θ)) (e2 := .const (-θ)) fun _ => by qfm)))⟩

theorem pt_ge' {u v : Q} (huv : Q.Le u v) (N i : Nat) : Q.Le u (R.pt u v N i) :=
  Q.le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg i) (step_nonneg huv N))

theorem pt_le' {u v : Q} (huv : Q.Le u v) {N i : Nat} (hi : i ≤ N + 1) : Q.Le (R.pt u v N i) v :=
  Q.le_trans (Q.add_le_add (Q.le_refl u) (Q.mul_le_mul (ofInt_nonneg i) (ofInt_le (Int.ofNat_le.mpr hi)) (step_nonneg huv N)
    (Q.le_refl _))) (Q.le_of_eqv (pt_top u v N))

theorem pt_slt {u v : Q} (huv : Q.Lt u v) (N : Nat) {i j : Nat} (hij : i < j) : Q.Lt (R.pt u v N i) (R.pt u v N j) := by
  have hs : Q.Lt 0 (R.step u v N) := pΔ_pos huv N
  refine Q.lt_of_lt_of_le (Q.lt_add_of_pos hs) (Q.le_trans (Q.le_of_eqv (TDLean.Constructive.pt_succ u v N i)) ?_)
  exact Q.add_le_add (Q.le_refl u) (Q.mul_le_mul (ofInt_nonneg _) (ofInt_le (Int.ofNat_le.mpr hij)) (Q.le_of_lt hs) (Q.le_refl _))

/-- **A good window contains a zero**: a gap between `∫|Re g|` and `|∫Re g|` on `[u, v]`, with `Re g ≥ θ ⇒ Ξ ≥ 0` and
  `Re g ≤ −θ ⇒ Ξ ≤ 0`, gives `γ ∈ [u, v]` with `ζ(½+iγ) = 0`. -/
theorem window_zero {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) {u v : Q} (hu : Q.Le (Q.abs u) (mq M))
    (hv : Q.Le (Q.abs v) (mq M)) (huv : Q.Lt u v) {k N : Nat} (hmesh : Q.Le (Q.abs (R.step u v N)) (invSucc (ω (2 * k + 1))))
    {θ δ0 : Q} (hθ : Q.Lt 0 θ) (hδ : Q.Lt 0 δ0)
    (hgap : R.Le (R.abs (intI g hg hu hv).re +
        R.ofQ (mq 2 * (θ + invSucc k + invSucc k) * (v + -u) + mq 2 * (v + -u) * invSucc k + δ0)) (intI _ (uci_absre hg) hu hv).re)
    {Tb : Nat} (hTu : Q.Le (-(mq Tb)) u) (hTv : Q.Le v (mq Tb))
    (hpos : ∀ t : R, R.Le (R.ofQ θ) (g t).re → R.Le (R.ofQ 0) (RXi t))
    (hneg : ∀ t : R, R.Le (g t).re (R.ofQ (-θ)) → R.Le (RXi t) (R.ofQ 0)) :
    ∃ γ : R, R.Le (R.ofQ u) γ ∧ R.Le γ (R.ofQ v) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) := by
  have huv' := Q.le_of_lt huv
  obtain ⟨i, hi, hip⟩ := wsign_pos hg hu hv huv' hmesh (Q.le_of_lt hθ) hδ hgap
  obtain ⟨j, hj, hjn⟩ := wsign_neg hg hu hv huv' hmesh (Q.le_of_lt hθ) hδ hgap
  have lo : ∀ m, Q.Le (-(mq Tb)) (R.pt u v N m) := fun m => Q.le_trans hTu (pt_ge' huv' N m)
  have hiN : i ≤ N + 1 := by omega
  have hjN : j ≤ N + 1 := by omega
  rcases Nat.lt_trichotomy i j with h | h | h
  · obtain ⟨γ, g1, g2, z⟩ := zero_between (pt_slt huv N h) (lo i) (Q.le_trans (pt_le' huv' hjN) hTv)
      (Or.inr ⟨hpos _ hip, hneg _ hjn⟩)
    exact ⟨γ, R.le_trans (R.ofQ_le (pt_ge' huv' N i)) g1, R.le_trans g2 (R.ofQ_le (pt_le' huv' hjN)), z⟩
  · subst h
    exfalso
    have := R.ofQ_le_reflect (R.le_trans hip hjn)
    unfold Q.Lt at hθ; unfold Q.Le at this; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl, Int.zero_mul, Int.mul_one, Int.neg_mul] at hθ this
    have hd : (0 : Int) < (θ.den : Int) := Int.ofNat_lt.mpr θ.den_pos
    have hθ' : 0 < θ.num := by push_cast at hθ; omega
    have hp : 0 < θ.num * (θ.den : Int) := Int.mul_pos hθ' hd
    exact Int.lt_irrefl 0 (by omega)
  · obtain ⟨γ, g1, g2, z⟩ := zero_between (pt_slt huv N h) (lo j) (Q.le_trans (pt_le' huv' hiN) hTv)
      (Or.inl ⟨hneg _ hjn, hpos _ hip⟩)
    exact ⟨γ, R.le_trans (R.ofQ_le (pt_ge' huv' N j)) g1, R.le_trans g2 (R.ofQ_le (pt_le' huv' hiN)), z⟩

end Cx

end TDLean.Constructive
