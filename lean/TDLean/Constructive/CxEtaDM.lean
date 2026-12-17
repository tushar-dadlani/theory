/-
  TDLean.Constructive.CxEtaDM -- **W429: `η′` is holomorphic on the half-plane piece `MDom`**.

  Every point of `MDom σ₀ j j S` (`σ₀ ≥ 0`) has a rational centre, read to precision `1/(32m+32)`, `m = 16j+15`,
  whose box of half-width `4/(m+1)` lies in `EDom j (S+1)` (`Cx.mcover`); on its disk `η′` is differentiable with a
  modulus independent of the centre (`Cx.etaD_holo`), so **`Cx.etaD_holoM`**: `η′` is holomorphic on `MDom`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEtaHolo
import TDLean.Constructive.CxMertensG
import TDLean.Constructive.CxZFReg
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem q_mcov (j : Nat) :
    Q.Le (invSucc (32 * (16 * j + 15) + 31) + mq 4 * rho (16 * j + 15)) (invSucc (2 * j + 1)) := by
  unfold Q.Le mq ofInt rho invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast
  have a1 : (0 : Int) ≤ (j : Int) := Int.natCast_nonneg j
  have a2 := Int.mul_nonneg a1 a1
  have a3 := Int.mul_nonneg a2 a1
  have a4 := Int.mul_nonneg a3 a1
  iring_nf at a2 a3 a4 ⊢; omega

theorem q_mcov2 (j : Nat) :
    Q.Le ((mq 4 * rho (16 * j + 15) + invSucc (32 * (16 * j + 15) + 31)) +
      (mq 4 * rho (16 * j + 15) + invSucc (32 * (16 * j + 15) + 31))) 1 := by
  unfold Q.Le mq ofInt rho invSucc; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast
  have a1 : (0 : Int) ≤ (j : Int) := Int.natCast_nonneg j
  have a2 := Int.mul_nonneg a1 a1
  have a3 := Int.mul_nonneg a2 a1
  have a4 := Int.mul_nonneg a3 a1
  iring_nf at a2 a3 a4 ⊢; omega

/-- **The cover of `MDom`.** -/
theorem mcover {σ0 : R} (h0 : R.Le (R.ofQ 0) σ0) {j S : Nat} {s : Cx} (hs : MDom σ0 j j S s) :
    (∀ z, Box (s.re.seq (32 * (16 * j + 15) + 31)) (s.im.seq (32 * (16 * j + 15) + 31)) (mq 4 * rho (16 * j + 15)) z →
      EDom j (S + 1) z) ∧
    R.Le (norm (s + -ctr (s.re.seq (32 * (16 * j + 15) + 31)) (s.im.seq (32 * (16 * j + 15) + 31))))
      (R.ofQ (invSucc (16 * (16 * j + 15) + 15))) := by
  have ea := R.abs_sub_seq s.re (32 * (16 * j + 15) + 31)
  have eb := R.abs_sub_seq s.im (32 * (16 * j + 15) + 31)
  generalize s.re.seq (32 * (16 * j + 15) + 31) = cx at ea ⊢
  generalize s.im.seq (32 * (16 * j + 15) + 31) = cy at eb ⊢
  have hw0 := w4_nonneg (16 * j + 15)
  refine ⟨fun z hb => ⟨?_, ?_⟩, ?_⟩
  · -- `Re z ≥ 1/(j+1)`
    have hs0 : R.Le (R.ofQ (invSucc j + invSucc (2 * j + 1))) s.re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc j + invSucc (2 * j + 1)))
        (e2 := .add (.add (.const 0) (.const (invSucc j))) (.const (invSucc (2 * j + 1)))) fun _ => by qrzf))
        (R.le_trans (R.add_le_add (R.add_le_add h0 (R.le_refl _)) (R.le_refl _)) hs.1)
    have hx : Q.Le (invSucc j + invSucc (2 * j + 1)) (cx + invSucc (32 * (16 * j + 15) + 31)) :=
      R.ofQ_le_reflect (R.le_trans hs0 (hi_of_absQ ea))
    refine R.le_trans (R.ofQ_le ?_) (lo_of_absQ hb.1)
    refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (invSucc j) ((invSucc j + invSucc (2 * j + 1)) + -invSucc (2 * j + 1))
      by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring)) ?_
    refine Q.le_trans (Q.add_le_add hx (Q.neg_le_neg' (q_mcov j))) (Q.le_of_eqv ?_)
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  · -- `‖z‖ ≤ S + 1`
    show R.Le (R.abs z.re + R.abs z.im) _
    refine R.le_trans (R.add_le_add (tri3' z.re s.re cx) (tri3' z.im s.im cy)) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add hb.1 ea) (R.le_refl _))
      (R.add_le_add (R.add_le_add hb.2 eb) (R.le_refl _))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs s.re, R.abs s.im]
      (e1 := .add (.add (.add (.const (mq 4 * rho (16 * j + 15))) (.const (invSucc (32 * (16 * j + 15) + 31)))) (.var 0))
        (.add (.add (.const (mq 4 * rho (16 * j + 15))) (.const (invSucc (32 * (16 * j + 15) + 31)))) (.var 1)))
      (e2 := .add (.add (.var 0) (.var 1)) (.const ((mq 4 * rho (16 * j + 15) + invSucc (32 * (16 * j + 15) + 31)) +
        (mq 4 * rho (16 * j + 15) + invSucc (32 * (16 * j + 15) + 31))))) fun v => by qrzf))
      (R.le_trans (R.add_le_add hs.2 (R.ofQ_le (q_mcov2 j))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq S)) (.const 1))
        (e2 := .const (mq (S + 1))) fun _ => by qrzf)))
  · change R.Le (R.abs (s.re + -R.ofQ cx) + R.abs (s.im + -R.ofQ cy)) _
    exact R.le_trans (R.add_le_add ea eb) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (32 * (16 * j + 15) + 31))) (.const (invSucc (32 * (16 * j + 15) + 31))))
      (e2 := .const (invSucc (16 * (16 * j + 15) + 15))) fun v => by qrzf))

theorem q_d8 (m : Nat) : Q.Le (invSucc (16 * m + 15)) (invSucc (8 * m + 7)) := invSucc_anti (by omega)

theorem mem_d8sh {c z h : Cx} {m : Nat} (hz : R.Le (norm (z + -c)) (R.ofQ (invSucc (16 * m + 15))))
    (hh : R.Le (norm h) (R.ofQ (invSucc (16 * m + 15)))) : D8 c m (z + h) :=
  R.le_of_eqv_of_le (norm_respects (sh_alg _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add hz hh) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (16 * m + 15))) (.const (invSucc (16 * m + 15))))
      (e2 := .const (invSucc (8 * m + 7))) fun v => by qrzf))))

/-- **`η′` is holomorphic on `MDom`.** -/
theorem etaD_holoM {σ0 : R} (h0 : R.Le (R.ofQ 0) σ0) (j S : Nat) :
    HoloOn (MDom σ0 j j S) (fun s hs => etaD j S s (md_edom h0 hs).1 (md_edom h0 hs).2) := by
  have hw := w4_nonneg (16 * j + 15)
  have hDB : Q.Le (mq 4 * rho (16 * j + 15)) (mq 4 * rho (16 * j + 15)) := Q.le_refl _
  refine ⟨fun z hz => Sdd (eT_uc hw (mcover h0 hz).1 hDB) (fun s _ => eT_bd hw (mcover h0 hz).1 s) z
      (R.le_trans (mcover h0 hz).2 (R.ofQ_le (q_d8 _))),
    fun k => dC (2 * (etaB j (S + 1) * 2) * (16 * j + 15 + 1) * (2 * 1 + 2)) (2 * (16 * j + 15) + 1) (2 * 1) * (k + 1) +
      (16 * (16 * j + 15) + 15), etaDB j S, eBSdd j (S + 1) (16 * j + 15), ?_,
    fun z hz => etaD_norm_le _ _,
    fun z hz => eSdd_bd hw (mcover h0 hz).1 hDB z _⟩
  intro k z h hz hzh hh
  have hh1 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_right
    (dC (2 * (etaB j (S + 1) * 2) * (16 * j + 15 + 1) * (2 * 1 + 2)) (2 * (16 * j + 15) + 1) (2 * 1) * (k + 1)) _)))
  have hh2 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_left (16 * (16 * j + 15) + 15)
    (dC (2 * (etaB j (S + 1) * 2) * (16 * j + 15 + 1) * (2 * 1 + 2)) (2 * (16 * j + 15) + 1) (2 * 1) * (k + 1)))))
  have hc := mcover h0 hz
  have mz : D8 _ (16 * j + 15) z := R.le_trans hc.2 (R.ofQ_le (q_d8 _))
  have mzh := mem_d8sh hc.2 hh2
  have r := etaD_holo hw hc.1 hDB k z h mz mzh hh1
  have e1 : Eqv (eTD hw hc.1 (z + h)) (etaD j S (z + h) (md_edom h0 hzh).1 (md_edom h0 hzh).2) :=
    etaD_eqv _ _ _ _ (clampSq_eqv (DB_box hDB (D8_DB mzh)))
  have e0 : Eqv (eTD hw hc.1 z) (etaD j S z (md_edom h0 hz).1 (md_edom h0 hz).2) :=
    etaD_eqv _ _ _ _ (clampSq_eqv (DB_box hDB (D8_DB mz)))
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (eqv_symm e1) (neg_respects (eqv_symm e0)))
    (eqv_refl _))) r

end Cx

end TDLean.Constructive
