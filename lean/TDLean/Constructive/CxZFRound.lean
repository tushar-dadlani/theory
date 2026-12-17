/-
  TDLean.Constructive.CxZFRound -- **W297a: rounding a reading, and the zone of a zero**.

  * `Cx.rnd`: the nearest integer to a rational `x ≥ 0`, with `|x − rnd x| ≤ 1/2` (`Cx.rnd_spec`), from
    `Nat.div_add_mod` (no `omega` on division, which would bring in `Classical.choice`).
  * `Cx.zone_of_zero`: a point with `1/2 ≤ Re ≤ 2` and `|Im − T| ≤ 11/20` is in the zone of the model at height `T`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFLog
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The nearest integer to `x ≥ 0`. -/
def rnd (x : Q) : Nat := (2 * x.num.toNat + x.den) / (2 * x.den)

theorem rnd_spec {x : Q} (hx : Q.Le 0 x) :
    Q.Le (mq (rnd x) + -invSucc 1) x ∧ Q.Le x (mq (rnd x) + invSucc 1) := by
  have hn : 0 ≤ x.num := by
    unfold Q.Le at hx; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hx; push_cast at hx; omega
  have hd := x.den_pos
  have e := Nat.div_add_mod (2 * x.num.toNat + x.den) (2 * x.den)
  have hr := Nat.mod_lt (2 * x.num.toNat + x.den) (show 2 * x.den > 0 by omega)
  have hN : ((x.num.toNat : Nat) : Int) = x.num := Int.toNat_of_nonneg hn
  unfold rnd
  generalize (2 * x.num.toNat + x.den) / (2 * x.den) = T at *
  generalize (2 * x.num.toNat + x.den) % (2 * x.den) = r at *
  generalize x.num.toNat = N at *
  -- `2dT + r = 2N + d`, `0 ≤ r < 2d`
  have e' : 2 * ((x.den : Int) * (T : Int)) + (r : Int) = 2 * (N : Int) + (x.den : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) e; push_cast at this; rw [← this]; iring
  have hr' : (r : Int) < 2 * (x.den : Int) := by have := Int.ofNat_lt.mpr hr; push_cast at this; exact this
  constructor
  · unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast
    rw [← hN]
    have k : ((T : Int) * 2 + -1) * (x.den : Int) = 2 * ((x.den : Int) * (T : Int)) - (x.den : Int) := by iring
    rw [k]; generalize (x.den : Int) * (T : Int) = P at *; omega
  · unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast
    rw [← hN]
    have k : ((T : Int) * 2 + 1) * (x.den : Int) = 2 * ((x.den : Int) * (T : Int)) + (x.den : Int) := by iring
    rw [k]; generalize (x.den : Int) * (T : Int) = P at *; omega

/-- **The zone of a zero**: `1/2 ≤ Re w ≤ 2`, `|Im w − T| ≤ 11/20`, `T ≥ 6`. -/
theorem zone_of_zero {T : Nat} (hT : 6 ≤ T) {w : Cx} (rx1 : R.Le (R.ofQ (invSucc 1)) w.re) (rx2 : R.Le w.re (R.ofQ 2))
    (him : R.Le (R.abs (w.im + -R.ofQ (mq T))) (R.ofQ qH)) : Zone T w := by
  have ry1 : R.Le (R.ofQ (mq T + -qZ1110)) w.im := R.le_trans (R.ofQ_le (by
    unfold Q.Le mq ofInt; simp only [qH, qZ1110, add_num, add_den, neg_num, neg_den]; push_cast; omega)) (coord_lo him)
  have ry2 : R.Le w.im (R.ofQ (mq T + qZ1110)) := R.le_trans (coord_hi him) (R.ofQ_le (by
    unfold Q.Le mq ofInt; simp only [qH, qZ1110, add_num, add_den]; push_cast; omega))
  refine ⟨?_, ?_, ?_, ?_, rx1⟩
  · have a1 : R.Le (R.abs (w.re + -R.ofQ σc)) (R.ofQ qZ78) :=
      abs_sub_le_Q (R.le_trans (R.ofQ_le (by unfold σc; decide)) rx1) (R.le_trans rx2 (R.ofQ_le (by unfold σc; decide)))
    have a2 : R.Le (R.abs (w.im + -R.ofQ (mq T))) (R.ofQ qZ1110) := abs_sub_le_Q ry1 ry2
    exact R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const qZ78) (.const qZ1110)) (e2 := .const (qZ78 + qZ1110)) fun _ => Q.eqv_refl _))
      (R.ofQ_le (by decide)))
  · have a1 : R.Le (R.abs w.re) (R.ofQ 2) :=
      R.abs_le_of_both rx2 (R.le_trans (R.neg_le_neg (R.le_trans (R.ofQ_le (by decide : Q.Le 0 (invSucc 1))) rx1))
        (R.le_of_eqv_of_le (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide)
          (R.ofQ_le (by decide))))
    have a2 : R.Le (R.abs w.im) (R.ofQ (mq T + qZ1110)) :=
      R.abs_le_of_both ry2 (R.le_trans (R.neg_le_neg (R.le_trans (R.ofQ_le (by
        unfold Q.Le mq ofInt; simp only [qZ1110, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
          add_num, add_den, neg_num, neg_den]; push_cast; omega)) ry1))
        (R.le_of_eqv_of_le (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide)
          (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [qZ1110, show (0 : Q).num = 0 from rfl,
            show (0 : Q).den = 1 from rfl, add_num, add_den]; push_cast; omega))))
    exact R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 2) (.const (mq T + qZ1110))) (e2 := .const (2 + (mq T + qZ1110)))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [qZ1110, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, add_num, add_den]; push_cast; omega)))
  · have hk1 : Q.Le (invSucc 0) (mq T + -qZ1110) := by
      unfold Q.Le mq ofInt invSucc; simp only [qZ1110, add_num, add_den, neg_num, neg_den]; push_cast; omega
    refine R.le_trans (R.le_trans (R.ofQ_le hk1) ry1) (R.le_trans (R.le_of_eqv (RE.eqv [w.im] (e1 := .var 0)
        (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qrc)) (R.le_trans (R.le_abs_self' _) (abs_im_le _)))
  · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc 15))) (.const (invSucc 15)))
      (e2 := .const (1 + invSucc 15 + invSucc 15)) fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le
        (by decide : Q.Le (1 + invSucc 15 + invSucc 15) (invSucc 1 + mq 4))) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .const (invSucc 1 + mq 4)) (e2 := .add (.const (invSucc 1)) (.const (mq 4))) fun _ => Q.eqv_refl _))
          (R.add_le_add rx1 (R.le_refl _))))

theorem rlo (y : R) : R.Le (R.ofQ (y.seq 999 + -invSucc 999)) y := by
  have a := abs_seq_le y 999
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (y.seq 999 + -invSucc 999))
    (e2 := .add (.const (y.seq 999)) (.neg (.const (invSucc 999)))) fun _ => Q.eqv_refl _))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans (R.le_abs_self' _) a))) (R.le_of_eqv ?_))
  exact RE.eqv [y] (e1 := .add (.const (y.seq 999)) (.neg (.add (.const (y.seq 999)) (.neg (.var 0))))) (e2 := .var 0)
    fun v => by qrc

theorem rhi (y : R) : R.Le y (R.ofQ (y.seq 999 + invSucc 999)) := by
  have a := abs_seq_le y 999
  refine R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .var 0) (e2 := .add (.const (y.seq 999))
    (.neg (.add (.const (y.seq 999)) (.neg (.var 0))))) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _)
      (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) a))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (y.seq 999)) (.const (invSucc 999))) (e2 := .const (y.seq 999 + invSucc 999))
        fun _ => Q.eqv_refl _)))

/-- **Rounding a positive real**: `|y − rnd(reading)| ≤ 11/20`. -/
theorem round_near {y : R} {T0 : Nat} (hT0 : 1 ≤ T0) (hy : R.Le (R.ofQ (mq T0)) y) :
    R.Le (R.ofQ (mq (rnd (y.seq 999)) + -qH)) y ∧ R.Le y (R.ofQ (mq (rnd (y.seq 999)) + qH)) := by
  have hx0 : Q.Le 0 (y.seq 999) := by
    have h1 := R.ofQ_le_reflect (R.le_trans hy (rhi y))
    have h2 : Q.Le (0 + invSucc 999) (mq T0) := by
      unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; omega
    exact Q.le_of_add_le_add_right (Q.le_trans h2 h1)
  obtain ⟨r1, r2⟩ := rnd_spec hx0
  generalize rnd (y.seq 999) = T at r1 r2 ⊢
  constructor
  · refine R.le_trans (R.ofQ_le (Q.le_trans ?_ (Q.add_le_add r1 (Q.le_refl (-invSucc 999))))) (rlo y)
    unfold Q.Le mq ofInt invSucc; simp only [qH, add_num, add_den, neg_num, neg_den]; push_cast; omega
  · refine R.le_trans (rhi y) (R.ofQ_le (Q.le_trans (Q.add_le_add r2 (Q.le_refl (invSucc 999))) ?_))
    unfold Q.Le mq ofInt invSucc; simp only [qH, add_num, add_den]; push_cast; omega

theorem blen_ge_of_pow {k n : Nat} (h : 2 ^ k ≤ n) : k + 1 ≤ blen n := by
  cases Nat.lt_or_ge (blen n) (k + 1) with
  | inl hl =>
    have h1 := lt_blen n
    have h2 : 2 ^ blen n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hl)
    exact absurd (Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le h1 h2)) (Nat.lt_irrefl _)
  | inr hr => exact hr

theorem MmL_mono (a b c : Nat) {L L' : Nat} (h : L ≤ L') : MmL a b c L ≤ MmL a b c L' := by
  unfold MmL DmL
  have := Nat.mul_le_mul_left a h
  omega

/-- **High zeros**: `γ ≥ T₀` (past the threshold) and `γ ≤ T` give `β ≤ 1 − 1/(7(M(blen(2T+10)) + 1))`. -/
theorem zf_high (a b : Nat) (hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b) {T0 : Nat} (hT07 : 7 ≤ T0)
    (hT0 : 2 * blen (4 * CcZ a b C0n) + 32 ≤ blen (T0 + 8)) {ρ : Cx} {S : Nat} (hs : ZStrip 1 ρ)
    (hS : R.Le (norm ρ) (R.ofQ (mq S))) (hre2 : R.Le ρ.re (R.ofQ 2)) (hγ0 : R.Le (R.ofQ (mq T0)) ρ.im)
    (hzero : Eqv (ofR (R.ofQ 1) + (ρ + -ofR (R.ofQ 1)) * eta 1 S ρ hs hS) (ofR (R.ofQ 0)))
    {T : Nat} (hT : R.Le ρ.im (R.ofQ (mq T))) :
    R.Le ρ.re (R.ofQ 1 + -R.ofQ (invSucc (7 * MmL a b C0n (blen (2 * T + 10)) + 6))) := by
  have hγγ : R.Le (R.ofQ (mq T0)) (ρ.im + ρ.im) :=
    R.le_trans (R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega : Q.Le (mq T0) (mq T0 + mq T0)))
      (R.le_of_eqv (RE.eqv [] (e1 := .const (mq T0 + mq T0)) (e2 := .add (.const (mq T0)) (.const (mq T0)))
        fun _ => Q.eqv_refl _))) (R.add_le_add hγ0 hγ0)
  obtain ⟨g1, g2⟩ := round_near (by omega) hγ0
  obtain ⟨g3, g4⟩ := round_near (by omega) hγγ
  generalize rnd (ρ.im.seq 999) = T1 at g1 g2
  generalize rnd ((ρ.im + ρ.im).seq 999) = T2 at g3 g4
  have hγ1 := abs_sub_le_Q g1 g2
  have hγ2 := abs_sub_le_Q g3 g4
  -- the integer facts
  have hT1 : T0 ≤ T1 := by
    have h := R.ofQ_le_reflect (R.le_trans hγ0 g2)
    unfold Q.Le mq ofInt at h; simp only [qH, add_num, add_den] at h; push_cast at h; omega
  have h12 : T1 ≤ T2 := by
    have h := R.ofQ_le_reflect (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const ((mq T1 + -qH) + mq T0)) (e2 := .add (.const (mq T1 + -qH)) (.const (mq T0))) fun _ => Q.eqv_refl _))
      (R.add_le_add g1 hγ0)) g4)
    unfold Q.Le mq ofInt at h; simp only [qH, add_num, add_den, neg_num, neg_den] at h; push_cast at h; omega
  have h21 : T2 ≤ 2 * T1 + 2 := by
    have h := R.ofQ_le_reflect (R.le_trans g3 (R.le_trans (R.add_le_add g2 g2) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq T1 + qH)) (.const (mq T1 + qH))) (e2 := .const ((mq T1 + qH) + (mq T1 + qH)))
      fun _ => Q.eqv_refl _))))
    unfold Q.Le mq ofInt at h; simp only [qH, add_num, add_den, neg_num, neg_den] at h; push_cast at h; omega
  have hT2T : T2 ≤ 2 * T + 2 := by
    have h := R.ofQ_le_reflect (R.le_trans g3 (R.le_trans (R.add_le_add hT hT) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq T)) (.const (mq T))) (e2 := .const (mq T + mq T)) fun _ => Q.eqv_refl _))))
    unfold Q.Le mq ofInt at h; simp only [qH, add_num, add_den, neg_num, neg_den] at h; push_cast at h; omega
  have hbig1 : 2 * blen (4 * CcZ a b C0n) + 32 ≤ blen (T1 + 8) := Nat.le_trans hT0 (blen_mono (by omega))
  have hz := zone_of_zero (T := T1) (by omega) hs hre2 hγ1
  have hzero' : Eqv (ofR (R.ofQ 1) + (ρ + -ofR (R.ofQ 1)) * eta 1 (T1 + 6) ρ hz.hs hz.hS) (ofR (R.ofQ 0)) :=
    eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eta_eqv _ _ _ _ (eqv_refl ρ)))) hzero
  have res := zf_log_gen a b hdeg (by omega) h12 h21 hbig1 hz hγ1 hγ2 hzero'
  have hM := MmL_mono a b C0n (blen_mono (show T2 + 8 ≤ 2 * T + 10 by omega))
  exact R.le_trans res (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (invSucc_anti (by omega)))))

end Cx

end TDLean.Constructive
