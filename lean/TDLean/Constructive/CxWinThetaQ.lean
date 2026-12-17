/-
  TDLean.Constructive.CxWinThetaQ -- **W1168: `𝒢_δ = 0` on the whole strip piece by the identity principle**
  (move 18 / Θ link, step 6; exponent-shifted CxQShiftQ).

  * `Cx.twch_box_in`: a shifted box point lies in `Dw = twnD δ j S` (lower edge `1/4 + δ/2 + 1/(2j+2)`);
  * **`Cx.twch_zero`**: `𝒢_δ(w) = 0` on `1/4 + δ/2 + 1/(2K+2) + 2/(64K+64) ≤ Re w ≤ 9/16`, `|Im w| ≤ T`
    (`7 ≤ K`, `T + 2 ≤ S`, `δ + 1/(j_d+1) ≤ 1/4`), by `chain_spread` from the disk of W1167 along the segment
    from `1/2` (the chain geometry of move 16, reused through the generic `qch*` lemmas).

  Nothing here is progress on RH (RH is open). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinThetaP
import TDLean.Constructive.CxQShiftQ
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem twch_lo0 {δ : Q} (hδ0 : Q.Le 0 δ) (j : Nat) : Q.Le 0 (twnL δ j) :=
  Q.add_nonneg (Q.add_nonneg (invSucc_nonneg 3) (Q.mul_nonneg hδ0 (invSucc_nonneg 1))) (invSucc_nonneg _)

theorem twch_half_ok {δ : Q} (hδ0 : Q.Le 0 δ) (hδ : Q.Le δ (invSucc 3)) {K : Nat} (hK : 7 ≤ K) :
    Q.Le (twnL δ K + qchE K) (invSucc 1) := by
  have h1 : Q.Le (δ * invSucc 1) (invSucc 3 * invSucc 1) := Q.mul_le_mul hδ0 hδ (invSucc_nonneg 1) (Q.le_refl _)
  exact Q.le_trans (Q.add_le_add (Q.add_le_add (Q.add_le_add (Q.le_refl _) h1) (invSucc_anti (by omega : 15 ≤ 2 * K + 1)))
    (invSucc_anti (by omega : 511 ≤ 64 * K + 63))) (by decide)

theorem twch_lo_nonneg {δ : Q} (hδ0 : Q.Le 0 δ) (K : Nat) : Q.Le 0 (twnL δ K + qchE K) :=
  Q.add_nonneg (twch_lo0 hδ0 K) (invSucc_nonneg _)

/-- **A shifted box point lies in `Dw`** (box half-width `W ≤ 1/64`). -/
theorem twch_box_in {δ : Q} (hδ0 : Q.Le 0 δ) {j S T : Nat} (hS : T + 2 ≤ S) {qchW : Q} (hW : Q.Le qchW (invSucc 63)) {X Y : Q}
    (hX1 : Q.Le (twnL δ j + qchW) X) (hX2 : Q.Le X (mq 19 * invSucc 31))
    (hY : R.Le (R.abs (R.ofQ Y)) (R.ofQ (mq (T + 1)))) {s : Cx} (hs : Box X Y qchW s) {ε : Q} (hε0 : Q.Le 0 ε)
    (hε1 : Q.Le ε (invSucc 64)) : twnD δ j S (s + ofR (R.ofQ ε)) := by
  have hre : R.Eqv (s + ofR (R.ofQ ε)).re (s.re + R.ofQ ε) := R.eqv_refl _
  have lo : R.Le (R.ofQ X + -R.ofQ qchW) s.re := by
    have h := R.le_trans (R.neg_le_abs _) hs.1
    refine R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .add (.const X) (.neg (.const qchW)))
      (e2 := .add (.var 0) (.neg (.add (.const qchW) (.neg (.neg (.add (.var 0) (.neg (.const X)))))))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; qk_ring)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg
          (R.add_le_add (R.le_refl _) (R.neg_le_neg h)))) (R.le_of_eqv (RE.eqv [s.re]
            (e1 := .add (.var 0) (.neg (.add (.const qchW) (.neg (.const qchW))))) (e2 := .var 0) fun v => by
              simp only [RE.ev]; generalize v 0 = a; qk_ring)))
  have hi : R.Le s.re (R.ofQ X + R.ofQ qchW) := by
    have h := R.le_trans (R.le_abs_self' _) hs.1
    exact R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .var 0) (e2 := .add (.const X) (.add (.var 0) (.neg (.const X))))
      fun v => by simp only [RE.ev]; generalize v 0 = a; qk_ring)) (R.add_le_add (R.le_refl _) h)
  have imb : R.Le (R.abs s.im) (R.ofQ (mq (T + 1)) + R.ofQ qchW) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [s.im] (e1 := .var 0)
      (e2 := .add (.const Y) (.add (.var 0) (.neg (.const Y)))) fun v => by simp only [RE.ev]; generalize v 0 = a; qk_ring)))
      (R.le_trans (R.abs_add_le _ _) (R.add_le_add hY hs.2))
  have hlo : R.Le (R.ofQ (twnL δ j)) (s + ofR (R.ofQ ε)).re :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (twnL δ j))
      (e2 := .add (.add (.const (twnL δ j + qchW)) (.neg (.const qchW))) (.const 0)) fun v => by
        simp only [RE.ev]; generalize twnL δ j = a; generalize qchW = w; qk_ring))
      (R.add_le_add (R.add_le_add (R.ofQ_le hX1) (R.le_refl _)) (R.ofQ_le hε0))) (R.add_le_add lo (R.le_refl _))
  have hhi : R.Le (s + ofR (R.ofQ ε)).re (R.ofQ (mq 5 * invSucc 7)) :=
    R.le_trans (R.add_le_add hi (R.ofQ_le hε1)) (R.le_trans (R.add_le_add (R.add_le_add (R.ofQ_le hX2) (R.le_refl _))
      (R.le_refl _)) (R.le_of_eqv_of_le (RE.eqv []
        (e1 := .add (.add (.const (mq 19 * invSucc 31)) (.const qchW)) (.const (invSucc 64)))
        (e2 := .const (mq 19 * invSucc 31 + qchW + invSucc 64)) fun v => by
          simp only [RE.ev]; exact Q.eqv_refl _) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.add_le_add (Q.le_refl _) hW)
            (Q.le_refl _)) (by decide)))))
  refine ⟨hlo, hhi, ?_⟩
  have a1 : R.Le (R.abs (s + ofR (R.ofQ ε)).re) (R.ofQ (mq 5 * invSucc 7)) :=
    R.abs_le_of_both hhi (R.le_trans (R.neg_le_neg (R.le_trans (R.ofQ_le
      (Q.le_trans (by decide : Q.Le (-(mq 5 * invSucc 7)) 0) (twch_lo0 hδ0 j))) hlo))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(mq 5 * invSucc 7)))) (e2 := .const (mq 5 * invSucc 7)) fun v => by
        simp only [RE.ev]; decide)))
  have a2 : R.Le (R.abs (s + ofR (R.ofQ ε)).im) (R.ofQ (mq (T + 1)) + R.ofQ qchW) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [s.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by
      qrc))) imb
  refine R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq 5 * invSucc 7)) (.add (.const (mq (T + 1))) (.const qchW)))
    (e2 := .const (mq 5 * invSucc 7 + (mq (T + 1) + qchW)))
    fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _)
      (Q.add_le_add (Q.le_refl _) hW)) ?_)))
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; omega

/-- **`𝒢 = 0` on `1/4 + 1/(2K+2) + 2/(64K+64) ≤ Re w ≤ 9/16`, `|Im w| ≤ T`** (`3 ≤ K`, `T + 2 ≤ S`). -/
theorem twch_zero (H : QsHd) {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {K jd S T : Nat}
    (hq : Q.Le (H.δ + invSucc jd) (invSucc 3)) (hK : 7 ≤ K) (hS : T + 2 ≤ S) {w : Cx}
    (hα : R.Le (R.ofQ (twnL H.δ K + (qchE K + qchE K))) w.re)
    (h916 : R.Le w.re (R.ofQ (mq 9 * invSucc 15))) (hT : R.Le (R.abs w.im) (R.ofQ (mq T))) (hwE : twnD H.δ K S w) :
    Eqv (twnG H K S w hwE) (ofR (R.ofQ 0)) := by
  have hδq : Q.Le H.δ (invSucc 3) := Q.le_trans (Q.le_of_lt (qlt_add_pos _ _ (invSucc_pos' _))) hq
  have hR0 : Q.Le (invSucc (2 * (4 * (256 * K + 255) + 3) + 1) + invSucc (2 * (4 * (256 * K + 255) + 3) + 1))
      (invSucc (4 * (256 * K + 255) + 3)) := Q.le_of_eqv (invSucc_double _)
  have hn := hq_near w (2 * (4 * (256 * K + 255) + 3) + 1)
  have hdr : R.Le (R.abs (w.re + -R.ofQ (w.re.seq (2 * (4 * (256 * K + 255) + 3) + 1)))) (R.ofQ (invSucc (2 * (4 * (256 * K + 255) + 3) + 1) + invSucc (2 * (4 * (256 * K + 255) + 3) + 1))) :=
    R.le_trans (Cx.abs_re_le (w + -ctr (w.re.seq (2 * (4 * (256 * K + 255) + 3) + 1)) (w.im.seq (2 * (4 * (256 * K + 255) + 3) + 1)))) hn
  have hdi : R.Le (R.abs (w.im + -R.ofQ (w.im.seq (2 * (4 * (256 * K + 255) + 3) + 1)))) (R.ofQ (invSucc (2 * (4 * (256 * K + 255) + 3) + 1) + invSucc (2 * (4 * (256 * K + 255) + 3) + 1))) :=
    R.le_trans (Cx.abs_im_le (w + -ctr (w.re.seq (2 * (4 * (256 * K + 255) + 3) + 1)) (w.im.seq (2 * (4 * (256 * K + 255) + 3) + 1)))) hn
  generalize ha : w.re.seq (2 * (4 * (256 * K + 255) + 3) + 1) = a at hdr hdi hn
  generalize hb : w.im.seq (2 * (4 * (256 * K + 255) + 3) + 1) = b at hdr hdi hn
  have hA1 : Q.Le (twnL H.δ K + qchE K) a :=
    Q.le_trans (qch_q_shift (Q.le_trans hR0 (invSucc_anti (by omega)))) (qch_reflect_lo hα hdr)
  have hA2 : Q.Le a (mq 19 * invSucc 31) := Q.le_trans (qch_reflect_hi h916 hdr)
    (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_trans hR0 (invSucc_anti (by omega : 31 ≤ 4 * (256 * K + 255) + 3))))
      (by decide))
  have ha0 : Q.Le 0 a := Q.le_trans (twch_lo_nonneg H.hδ0 K) hA1
  have hA3 : R.Le (R.abs (R.ofQ (a + -invSucc 1))) (R.ofQ (mq 1)) :=
    qch_absq_le (Q.le_trans (by decide : Q.Le (-mq 1) (0 + -invSucc 1)) (Q.add_le_add ha0 (Q.le_refl _)))
      (Q.le_trans (Q.add_le_add hA2 (Q.le_refl _)) (by decide))
  have hB1 : R.Le (R.abs (R.ofQ b)) (R.ofQ (mq (T + 1))) := by
    have e : R.Eqv (R.ofQ b) (w.im + -(w.im + -R.ofQ b)) := RE.eqv [w.im] (e1 := .const b)
      (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const b))))) fun v => by
        simp only [RE.ev]; generalize v 0 = p; generalize b = q; qk_ring
    refine R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hT
      (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) hdi)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq T)) (.const (invSucc (2 * (4 * (256 * K + 255) + 3) + 1) + invSucc (2 * (4 * (256 * K + 255) + 3) + 1)))) (e2 := .const (mq T + (invSucc (2 * (4 * (256 * K + 255) + 3) + 1) + invSucc (2 * (4 * (256 * K + 255) + 3) + 1))))
        fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _)
          (Q.le_trans hR0 (invSucc_le_one _))) ?_)))))
    unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  have hS1 : 1 ≤ S := by omega
  have hX : ∀ i, Q.Le (twnL H.δ K + qchE K) (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) i).1 ∧
      Q.Le (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) i).1 (mq 19 * invSucc 31) := fun i =>
    ⟨qch_cvx_lo (twch_lo_nonneg H.hδ0 K) (twch_half_ok H.hδ0 hδq hK) hA1 (qch_q_nonneg _ _) (qch_q_le1 _ _),
     qch_cvx_hi (invSucc_nonneg 1) ha0 (by decide) hA2 (qch_q_nonneg _ _) (qch_q_le1 _ _)⟩
  have hY : ∀ i, R.Le (R.abs (R.ofQ (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) i).2)) (R.ofQ (mq (T + 1))) := fun i =>
    qch_imb hB1 (qch_q_nonneg _ _) (qch_q_le1 _ _)
  have e0 : Eqv (ctr (invSucc 1) 0 + -ctr (invSucc 1) 0) (ofR (R.ofQ 0)) :=
    CE.eqv [ctr (invSucc 1) 0] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) (fun v => by cering) (fun v => by cering)
  have hq0 : Q.Eqv (qchq ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0) 0 := by
    unfold qchq; rw [if_pos (Nat.zero_le _)]; unfold Q.Eqv mq ofInt invSucc
    simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
  have eP0 : Eqv (ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2) (ctr (invSucc 1) 0) := by
    refine ⟨R.ofQ_eqv ?_, R.ofQ_eqv ?_⟩
    · show Q.Eqv (invSucc 1 + (a + -invSucc 1) * qchq ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0) (invSucc 1)
      have := Q.add_respects (Q.eqv_refl (invSucc 1)) (Q.mul_respects (Q.eqv_refl (a + -invSucc 1)) hq0)
      refine Q.eqv_trans this ?_
      generalize a = x; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
    · show Q.Eqv (b * qchq ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0) 0
      refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl b) hq0) ?_
      generalize b = x; unfold Q.Eqv; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring
  have hlast : Eqv (ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1) + 1)).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1) + 1)).2)
      (ctr a b) := by
    refine ⟨R.ofQ_eqv ?_, R.ofQ_eqv ?_⟩
    · show Q.Eqv (invSucc 1 + (a + -invSucc 1) * qchq ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1) + 1)) a
      refine Q.eqv_trans (Q.add_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _) (qch_q_last _))) ?_
      generalize a = x; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
    · show Q.Eqv (b * qchq ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1) + 1)) b
      refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (qch_q_last _)) ?_
      generalize b = x; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring
  have chain := chain_spread (E := twnD H.δ K S) (fun e h => twnD_resp e h) (twnG_resp H K S) (twnG_holo H K S)
    (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1))) (wb := qchE K) (d := invSucc (2 * (4 * (256 * K + 255) + 3) + 1)) (invSucc_nonneg _)
    (fun i s hs => twnD_resp (CE.eqv [s] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (fun v => by cering)
      (fun v => by cering)) (twch_box_in H.hδ0 hS (qch_E_le K) (hX i).1 (hX i).2 (hY i) hs (Q.le_refl _) (by decide)))
    (M0 := 64) (fun i s hs M hM => twch_box_in H.hδ0 hS (qch_E_le K) (hX i).1 (hX i).2 (hY i) hs (invSucc_nonneg M) (invSucc_anti hM))
    (m := 256 * K + 255) (M := 4 * (4 * (256 * K + 255) + 3) + 3)
    (Q.le_of_eqv (by unfold Q.Eqv qchE rho mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring))
    (Q.le_of_eqv (by unfold Q.Eqv rho mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring))
    (invSucc_nonneg _) (qch_step hA3 hB1)
    (fun t ht => twnG_disk H hl hq (by omega) hS1 ht (by
      have hc := norm_cpath_sub (ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2) (rho (4 * (4 * (256 * K + 255) + 3) + 3))
        (invSucc_nonneg _) t
      have e : Eqv (cpath (ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2) (R.ofQ (rho (4 * (4 * (256 * K + 255) + 3) + 3))) t +
          -ctr (invSucc 1) 0)
          ((cpath (ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2) (R.ofQ (rho (4 * (4 * (256 * K + 255) + 3) + 3))) t +
            -ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2) +
            (ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2 + -ctr (invSucc 1) 0)) :=
        CE.eqv [cpath (ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2) (R.ofQ (rho (4 * (4 * (256 * K + 255) + 3) + 3))) t,
            ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2, ctr (invSucc 1) 0]
          (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
          (fun v => by cering) (fun v => by cering)
      refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hc
        (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects eP0 (eqv_refl _)) e0)))) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (rho (4 * (4 * (256 * K + 255) + 3) + 3) * mq 2)) (.const 0))
          (e2 := .const (rho (4 * (4 * (256 * K + 255) + 3) + 3) * mq 2 + 0)) fun v => by
            simp only [RE.ev]; exact Q.eqv_refl _)) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.mul_le_mul (invSucc_nonneg _)
              (invSucc_anti (by omega : 4095 ≤ 4 * (4 * (256 * K + 255) + 3) + 3)) (by decide) (Q.le_refl _)) (Q.le_refl _))
              (by decide))))))))
  refine chain ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1) + 1) w ?_ hwE
  refine R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_refl _) (neg_respects hlast)))) (R.le_trans hn
    (R.ofQ_le hR0))

end Cx

end TDLean.Constructive
