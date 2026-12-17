/-
  TDLean.Constructive.CxZetaEHoloR -- **W675a: `(s − 1)ζ_E` holomorphic on a region** (`HoloOn`, the form that
  `Cx.chain_spread` takes; practical Turing constants, part 24: the functional-equation route for `K₁`, step 3).

  On the region `ERm` (the Euler–Maclaurin region with a margin: `1` in size and away from `s = 1`, `1/2` in `Re s`), the derivative at `s` is that of the Cauchy
  formula on the box of half-width `1/8` around a rational point within `1/512` of `s` (`Cx.zE_D`, `Cx.zE_hasD`);
  **`Cx.EzE_holo`**: `HoloOn (ERm S k j) (s ↦ (s−1)ζ_E(s))`, any `Re s > −3 + 1/(j+1) + 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaEHolo
import TDLean.Constructive.CxNearInt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The explicit modulus, bound and derivative on a box -/

section Box
variable {x0 y0 bw : Q} (hbw : Q.Le 0 bw) {N0 S k j : Nat} (hN : S + 2 ≤ N0 + 2)
  (hReg : ∀ s, Box x0 y0 bw s → ER S k j s)

/-- The modulus of continuity of `(s−1)ζ_E` (`Cx.uc_of_approx`). -/
abbrev zE_Wm (S N0 k j : Nat) (k' : Nat) : Nat := zE_Om S N0 (zEk S k j (3 * k' + 2)) (3 * k' + 2)

include hReg in
theorem zE_uc {m : Nat} (hm : Q.Le (mq 4 * rho m) bw) : ∀ k' z w, DS (ctr x0 y0) m z → DS (ctr x0 y0) m w →
    R.Le (norm (z + -w)) (R.ofQ (invSucc (zE_Wm S N0 k j k'))) →
    R.Le (norm (zEtot hbw hN hReg z + -zEtot hbw hN hReg w)) (R.ofQ (invSucc k')) :=
  have hBox : ∀ w, DS (ctr x0 y0) m w → Box x0 y0 bw w := fun w hw => DB_box hm (DS_sub _ m hw)
  uc_of_approx (D := DS (ctr x0 y0) m) (F := zEtot hbw hN hReg) (Fn := fun n => EMf N0 n) (zEk S k j)
    (fun k' w hw => zE_happ hbw hN hReg k' (hBox w hw)) (zE_Om S N0)
    (fun n k z w hz hw hzw => EMf_uc S N0 n k z w (hReg _ (hBox z hz)).1 (hReg _ (hBox w hw)).1 hzw)

/-- The bound of `(s−1)ζ_E` on the region. -/
abbrev zE_B (S N0 k j : Nat) : Nat := 1 + (EMf_totH S N0 (zEk S k j 0)).B

include hReg in
theorem zE_FB {m : Nat} (hm : Q.Le (mq 4 * rho m) bw) : ∀ w, DS (ctr x0 y0) m w →
    R.Le (norm (zEtot hbw hN hReg w)) (R.ofQ (mq (zE_B S N0 k j))) := fun w hw => by
  have hB : Box x0 y0 bw w := DB_box hm (DS_sub _ m hw)
  have a := zE_happ hbw hN hReg 0 hB
  have b := (EMf_totH S N0 (zEk S k j 0)).b w (hReg _ hB).1
  show R.Le _ (R.ofQ (mq (1 + (EMf_totH S N0 (zEk S k j 0)).B)))
  generalize (EMf_totH S N0 (zEk S k j 0)).B = BB at b ⊢
  have c := R.le_trans (norm_add_le _ _) (R.add_le_add a b)
  have e : R.Eqv (norm (zEtot hbw hN hReg w + -EMf N0 (zEk S k j 0) w + EMf N0 (zEk S k j 0) w))
      (norm (zEtot hbw hN hReg w)) := norm_respects (eqv_symm (wr_back _ _))
  refine R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans c (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (invSucc 0)) (.const (mq BB)))
    (e2 := .const (mq (1 + BB))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc mq ofInt; simp only [add_num, add_den]; push_cast; iring

/-- **The derivative of `(s−1)ζ_E`** on the quarter disc of the box: the termwise derivative of its Taylor series. -/
def zE_D {m : Nat} (hm : Q.Le (mq 4 * rho m) bw) (z : Cx) (hz : D4 (ctr x0 y0) m z) : Cx :=
  psumRhoD (invSucc_nonneg m) (Q.le_refl (invSucc m)) (tcoef_rho (zE_uc hbw hN hReg hm) (zE_FB hbw hN hReg hm)) 1
    (z + -ctr x0 y0) (hu4 hz)

include hReg in
theorem zE_hasD {m : Nat} (hm : Q.Le (mq 4 * rho m) bw) :
    HasDerivOnD (D4 (ctr x0 y0) m) (fun z _ => zEtot hbw hN hReg z) (zE_D hbw hN hReg hm)
      (fun k' => dC (2 * (zE_B S N0 k j * 2)) m 1 * (k' + 1)) :=
  cif_holo (zE_uc hbw hN hReg hm) (zE_FB hbw hN hReg hm) (fun z hz4 ω hG => zE_cif hbw hN hReg hm hz4 hG)

include hReg in
theorem zE_Dbd {m : Nat} (hm : Q.Le (mq 4 * rho m) bw) (z : Cx) (hz : D4 (ctr x0 y0) m z) :
    R.Le (norm (zE_D hbw hN hReg hm z hz))
      (R.ofQ (mq (2 * (zE_B S N0 k j * 2) * (m + 1) * (2 * 1 + 2) * (2 * 1 + 1) + 2))) := by
  unfold zE_D psumRhoD
  exact psumRho_norm_le _ _ _

end Box

theorem erh_tri (p c s : Cx) : Eqv (p + -s) (p + -c + (c + -s)) :=
  ⟨RE.eqv [(p).re, (p).im, (c).re, (c).im, (s).re, (s).im]
      (e1 := (.add (.var 0) (.neg (.var 4))))
      (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.var 4)))))
      fun v => by qr2,
   RE.eqv [(p).re, (p).im, (c).re, (c).im, (s).re, (s).im]
      (e1 := (.add (.var 1) (.neg (.var 5))))
      (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.add (.var 3) (.neg (.var 5)))))
      fun v => by qr2⟩

theorem erh_sub (p s o : Cx) : Eqv (s + -o) (p + -o + -(p + -s)) :=
  ⟨RE.eqv [(p).re, (p).im, (s).re, (s).im, (o).re, (o).im]
      (e1 := (.add (.var 2) (.neg (.var 4))))
      (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.var 0) (.neg (.var 2))))))
      fun v => by qr2,
   RE.eqv [(p).re, (p).im, (s).re, (s).im, (o).re, (o).im]
      (e1 := (.add (.var 3) (.neg (.var 5))))
      (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.var 1) (.neg (.var 3))))))
      fun v => by qr2⟩


/-! ## The region with a margin -/

/-- **The Euler–Maclaurin region with a margin** (`1` in size and away from `s = 1`, `1/2` in `Re s`). -/
abbrev ERm (S k j : Nat) (s : Cx) : Prop :=
  R.Le (norm s + R.ofQ 1) (R.ofQ (mq S)) ∧ R.Le (R.ofQ (invSucc k) + R.ofQ 1) (norm (s + -ofR (R.ofQ 1))) ∧
    R.Le (R.ofQ 1 + R.ofQ (invSucc j) + R.ofQ (invSucc 1)) (s.re + R.ofQ (mq 4))

theorem box_norm_le {x0 y0 w : Q} {p : Cx} (h : Box x0 y0 w p) : R.Le (norm (p + -ctr x0 y0)) (R.ofQ (w + w)) :=
  R.le_trans (R.add_le_add h.1 h.2) (R.le_of_eqv R.ofQ_add)

/-- The rational centre of `s`. -/
abbrev qcS (s : Cx) : Q × Q := (s.re.seq 1023, s.im.seq 1023)

theorem abs_neg_sub (x y : R) : R.Eqv (R.abs (y + -x)) (R.abs (x + -y)) :=
  R.eqv_trans (R.abs_respects (RE.eqv [x, y] (e1 := .add (.var 1) (.neg (.var 0)))
    (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qringc)) (R.abs_neg_eqv _)

theorem qc_close (s : Cx) : R.Le (norm (ctr (qcS s).1 (qcS s).2 + -s)) (R.ofQ (invSucc 1023 + invSucc 1023)) :=
  R.le_trans (R.add_le_add (R.le_of_eqv_of_le (abs_neg_sub _ _) (abs_seq_le' s.re 1023))
    (R.le_of_eqv_of_le (abs_neg_sub _ _) (abs_seq_le' s.im 1023))) (R.le_of_eqv R.ofQ_add)

theorem rle_cancel {X Y Z : R} (h : R.Le (X + Y) (Z + Y)) : R.Le X Z :=
  R.le_trans (R.le_of_eqv (RE.eqv [X, Y] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
    fun v => by qringc)) (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [Z, Y]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qringc)))

/-- **Within `1/2` of the margin region, the region**. -/
theorem ER_close {S k j : Nat} {s p : Cx} (hs : ERm S k j s) (hp' : R.Le (norm (p + -s)) (R.ofQ (invSucc 1))) :
    ER S k j p := by
  have hp : R.Le (norm (p + -s)) (R.ofQ 1) := R.le_trans hp' (R.ofQ_le (invSucc_le_one 1))
  refine ⟨?_, ?_, ?_⟩
  · refine R.le_trans (R.le_of_eqv_of_le (norm_respects (wr_back p s)) (R.le_trans (norm_add_le _ _)
      (R.add_le_add hp (R.le_refl _)))) (R.le_trans (R.le_of_eqv (RE.eqv [norm s] (e1 := .add (.const 1) (.var 0))
        (e2 := .add (.var 0) (.const 1)) fun v => by qringc)) hs.1)
  · have h2 := R.le_of_eqv_of_le (norm_respects (erh_sub p s (ofR (R.ofQ 1)))) (norm_add_le (p + -ofR (R.ofQ 1))
      (-(p + -s)))
    exact rle_cancel (R.le_trans hs.2.1 (R.le_trans h2 (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (norm_neg _) hp))))
  · have hre : R.Le (-(p + -s).re) (R.ofQ (invSucc 1)) := R.le_trans (R.le_trans (R.le_trans (R.le_abs_self' _)
      (R.le_of_eqv (R.abs_neg_eqv _))) (abs_re_le _)) hp'
    have h3 := R.add_le_add hs.2.2 (R.neg_le_neg hre)
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_of_eqv ?_))
    · exact RE.eqv [] (e1 := .add (.const 1) (.const (invSucc j)))
        (e2 := .add (.add (.add (.const 1) (.const (invSucc j))) (.const (invSucc 1))) (.neg (.const (invSucc 1))))
        fun v => by qringc
    · exact RE.eqv [p.re, s.re] (e1 := .add (.add (.var 1) (.const (mq 4))) (.neg (.neg (.add (.var 0) (.neg (.var 1))))))
        (e2 := .add (.var 0) (.const (mq 4))) fun v => by qringc

theorem norm_self_sub (s : Cx) : R.Le (norm (s + -s)) (R.ofQ (invSucc 1)) :=
  R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero s))) (R.ofQ_le (invSucc_nonneg 1))

theorem box_of_normR {x0 y0 w : Q} {p : Cx} (h : R.Le (norm (p + -ctr x0 y0)) (R.ofQ w)) : Box x0 y0 w p :=
  ⟨R.le_trans (abs_re_le (p + -ctr x0 y0)) h, R.le_trans (abs_im_le (p + -ctr x0 y0)) h⟩

section Region
variable {N0 S kk jj : Nat} (hN : S + 2 ≤ N0 + 2)

theorem qc_close' (s : Cx) : R.Le (norm (s + -ctr (qcS s).1 (qcS s).2)) (R.ofQ (invSucc 1023 + invSucc 1023)) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_respects (wr_neg _ _)) (norm_neg _)) (qc_close s)

theorem hRegS {s : Cx} (hs : ERm S kk jj s) :
    ∀ p, Box (qcS s).1 (qcS s).2 (invSucc 7) p → ER S kk jj p := fun p hp =>
  ER_close hs (R.le_of_eqv_of_le (norm_respects (erh_tri p (ctr (qcS s).1 (qcS s).2) s)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (box_norm_le hp) (qc_close s)) (R.le_trans (R.le_of_eqv R.ofQ_add)
      (R.ofQ_le (by unfold Q.Le invSucc; simp only [add_num, add_den]; decide))))))

theorem hm31 : Q.Le (mq 4 * rho 31) (invSucc 7) := by unfold Q.Le mq ofInt rho invSucc; decide

theorem hbw8 : Q.Le 0 (invSucc 7) := invSucc_nonneg 7

theorem hD4S (s : Cx) : D4 (ctr (qcS s).1 (qcS s).2) 31 s :=
  R.le_trans (qc_close' s) (R.ofQ_le (by unfold Q.Le invSucc; simp only [add_num, add_den]; decide))

theorem hD4Sh (s : Cx) {h : Cx} (hh : R.Le (norm h) (R.ofQ (invSucc 255))) : D4 (ctr (qcS s).1 (qcS s).2) 31 (s + h) :=
  R.le_of_eqv_of_le (norm_respects (acomm3_alg s h _)) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add (qc_close' s) hh) (R.le_trans (R.le_of_eqv R.ofQ_add)
      (R.ofQ_le (by unfold Q.Le invSucc; simp only [add_num, add_den]; decide)))))

theorem D4_box31 {c : Q × Q} {z : Cx} (h : D4 (ctr c.1 c.2) 31 z) : Box c.1 c.2 (invSucc 7) z :=
  box_of_normR (R.le_trans h (R.ofQ_le (by unfold Q.Le invSucc; decide)))

/-- The derivative bound of `(s−1)ζ_E` on the region. -/
abbrev zE_B' (S N0 kk jj : Nat) : Nat := 2 * (zE_B S N0 kk jj * 2) * (31 + 1) * (2 * 1 + 2) * (2 * 1 + 1) + 2

/-- **`(s − 1)ζ_E(s)` is holomorphic on the margin region**, any `Re s ≥ −5/2 + 1/(j+1)`. -/
theorem EzE_holo : HoloOn (ERm S kk jj) (fun s hs => EzE N0 S kk jj hN s (ER_close hs (norm_self_sub s))) := by
  refine ⟨fun s hs => zE_D hbw8 hN (hRegS hs) hm31 s (hD4S s),
    fun k => dC (2 * (zE_B S N0 kk jj * 2)) 31 1 * (k + 1) + 255, zE_B S N0 kk jj, zE_B' S N0 kk jj, ?_, ?_, ?_⟩
  · intro k s h hs hsh hh
    have hh' : R.Le (norm h) (R.ofQ (invSucc 255)) := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
    have hh2 : R.Le (norm h) (R.ofQ (invSucc (dC (2 * (zE_B S N0 kk jj * 2)) 31 1 * (k + 1)))) :=
      R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
    have H := zE_hasD hbw8 hN (hRegS hs) hm31 k s h (hD4S s) (hD4Sh s hh') hh2
    have e1 := zEtot_eqv hbw8 hN (hRegS hs) (D4_box31 (hD4Sh s hh'))
    have e0 := zEtot_eqv hbw8 hN (hRegS hs) (D4_box31 (hD4S s))
    exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (eqv_symm e1) (neg_respects (eqv_symm e0)))
      (eqv_refl _))) H
  · intro s hs
    have a := EzE_approx1 hN (ER_close hs (norm_self_sub s)) 0
    have b := (EMf_totH S N0 (zEk S kk jj 0)).b s (ER_close hs (norm_self_sub s)).1
    show R.Le _ (R.ofQ (mq (1 + (EMf_totH S N0 (zEk S kk jj 0)).B)))
    generalize (EMf_totH S N0 (zEk S kk jj 0)).B = BB at b ⊢
    have c := R.le_trans (norm_add_le _ _) (R.add_le_add a b)
    refine R.le_trans (R.le_of_eqv (norm_respects (wr_back _ _))) (R.le_trans c (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (invSucc 0)) (.const (mq BB)))
      (e2 := .const (mq (1 + BB))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc mq ofInt; simp only [add_num, add_den]; push_cast; iring
  · intro s hs
    exact zE_Dbd hbw8 hN (hRegS hs) hm31 s (hD4S s)

/-- **`(s − 1)ζ_E` respects equality** (both sides are limits of the same `E_M`). -/
theorem EzE_resp {s s' : Cx} (hs : ER S kk jj s) (hs' : ER S kk jj s') (e : Eqv s s') :
    Eqv (EzE N0 S kk jj hN s hs) (EzE N0 S kk jj hN s' hs') := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 2) fun k' => ?_)
  have a := EzE_approx1 hN hs k'
  have b := EzE_approx1 hN hs' k'
  have em := EMf_resp N0 (zEk S kk jj k') e
  refine R.le_of_eqv_of_le (norm_respects (zetot_alg _ _ (EMf N0 (zEk S kk jj k') s))) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add a (R.le_of_eqv_of_le (norm_neg _) (R.le_of_eqv_of_le (norm_respects (add_respects
      (eqv_refl _) (neg_respects em))) b))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k')) (.const (invSucc k')))
    (e2 := .add (.const 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k'))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc ofInt; simp only [add_num, add_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

end Region

end Cx

end TDLean.Constructive
