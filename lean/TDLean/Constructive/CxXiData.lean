/-
  TDLean.Constructive.CxXiData -- **`ξ` with explicit derivative data**, toward `N(T)`.

  `Cx.Xi_holo` packs the derivative of `ξ(2w) = 2w(w − 1/2)Λ₀(w) + 1/2` in an existential; here it is data:
  `ξ'(w) = 2(2w − 1/2)Λ₀(w) + 2w(w − 1/2)(I'(w) − I'(1/2 − w))` (`Cx.Xid`) with **`Cx.Xi_hasDeriv`** on every disk
  and explicit bounds (`Cx.Xi_bd`, `Cx.Xid_bd`);
  * `ξ` and `ξ'` uniformly continuous on every disk (`Cx.Xi_ucs`, `Cx.Xid_ucs` -- the second from `Cx.holo_deriv`
    on the radius-`1` disk around each point), so **`ξ` on any rectangle is `HoloR`** (`Cx.xiHolo`);
  * **the zero count** `(1/2πi) ∮_{∂r} ξ'/ξ`, an integer when `|ξ| ≥ 1/(c+1)` on `∂r` (`Cx.xiCount`, `Cx.xi_count_int`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaArg
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem xd0 (w h : Cx) : Eqv (ofR (R.ofQ 1) * (w + -h) + w * (ofR (R.ofQ 1) + ofR (R.ofQ 0))) ((w + -h) + w) :=
  ⟨RE.eqv [w.re, w.im, h.re, h.im]
    (e1 := (.add (.add (.mul (.const 1) (.add (.var 0) (.neg (.var 2)))) (.neg (.mul (.const 0) (.add (.var 1) (.neg (.var 3)))))) (.add (.mul (.var 0) (.add (.const 1) (.const 0))) (.neg (.mul (.var 1) (.add (.const 0) (.const 0)))))))
    (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.var 0))) fun v => by qringc,
  RE.eqv [w.re, w.im, h.re, h.im]
    (e1 := (.add (.add (.mul (.const 1) (.add (.var 1) (.neg (.var 3)))) (.mul (.const 0) (.add (.var 0) (.neg (.var 2))))) (.add (.mul (.var 0) (.add (.const 0) (.const 0))) (.mul (.var 1) (.add (.const 1) (.const 0))))))
    (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.var 1))) fun v => by qringc⟩

theorem xd1 (a b : Cx) : Eqv (a + b * -(ofR (R.ofQ 1) * ofR (R.ofQ 1))) (a + -b) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im]
    (e1 := (.add (.var 0) (.add (.mul (.var 2) (.neg (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))))) (.neg (.mul (.var 3) (.neg (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1)))))))))
    (e2 := (.add (.var 0) (.neg (.var 2)))) fun v => by qringc,
  RE.eqv [a.re, a.im, b.re, b.im]
    (e1 := (.add (.var 1) (.add (.mul (.var 2) (.neg (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))))) (.mul (.var 3) (.neg (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))))))))
    (e2 := (.add (.var 1) (.neg (.var 3)))) fun v => by qringc⟩

/-- `2w(w − 1/2)`. -/
abbrev Pw (w : Cx) : Cx := ofR (R.ofQ 2) * (w * (w + -hf))
/-- Its derivative `2((w − 1/2) + w)`. -/
abbrev Pwd (w : Cx) : Cx := ofR (R.ofQ 2) * ((w + -hf) + w)
/-- `Λ₀'(w) = I'(w) − I'(1/2 − w)`. -/
abbrev Lzd (w : Cx) : Cx := Iw' w + -Iw' (hf + -w)
/-- **`ξ'`**. -/
abbrev Xid (w : Cx) : Cx := Pwd w * Lz w + Pw w * Lzd w

abbrev BP (S : Nat) : Nat := 2 * (S * (S + 1))
abbrev BP' (S : Nat) : Nat := 2 * ((S + 1) + S)
abbrev BL (S : Nat) : Nat := IB S + IB (1 + S)
abbrev BL' (S : Nat) : Nat := IB' S + (IB' (1 + S) + 1) * (IB' (1 + S) + 1)
/-- The bound of `ξ` on `‖w‖ ≤ S`. -/
abbrev XB (S : Nat) : Nat := BP S * BL S + 1
/-- The bound of `ξ'` on `‖w‖ ≤ S`. -/
abbrev XB' (S : Nat) : Nat := BP' S * BL S + BP S * BL' S

theorem Pw_hasDeriv (S : Nat) : HasDerivOnD (Ball S) (fun w _ => Pw w) (fun w _ => Pwd w)
    (fun k => ((fun k => 0 + 0 + (1 + 0) * (1 + 1) * (3 * k + 2 + 1)) (2 * (k + 1)))) := by
  have h := cmulD (mulD (D := Ball S) (BF := S) (BF' := 1) (BG := S + 1) (BG' := 1 + 0) (id_hasDerivOnD _)
    (addD (id_hasDerivOnD _) (const_hasDerivOnD _ (-hf))) (fun z hz => hz) (fun _ _ => one_le_mq1)
    (fun z hz => bd_add hz (bd_neg norm_hf_le)) (fun _ _ => bd_add one_le_mq1 zero_le_mq0)) (ofR (R.ofQ 2)) norm_two_le
  exact hasDerivOnD_congrG h fun z _ => mul_respects (eqv_refl _) (xd0 z hf)

/-- `Λ₀ = I(w) + I(1/2 − w)` with derivative `Λ₀'`, the modulus as data. -/
def Lz_hasDeriv (S : Nat) : {ω : Nat → Nat // HasDerivOnD (Ball S) (fun w _ => Lz w) (fun w _ => Lzd w) ω} :=
  ⟨_, hasDerivOnD_congrG (addD (Iw_hasDeriv S) (compD (D := Ball S) (E := Ball (1 + S))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (Iw_hasDeriv (1 + S))
    (fun e => Iw_respects e) (reflD S) (fun z hz => norm_hfw hz) (B := IB' (1 + S) + 1)
    (fun z hz => R.le_mq_up (Iw'_bd (norm_hfw hz)) (Nat.le_succ _))
    (fun _ _ => R.le_mq_up norm_m11 (by omega)))) fun z _ => xd1 _ _⟩

theorem Pw_bd {S : Nat} {w : Cx} (hw : Ball S w) : R.Le (norm (Pw w)) (R.ofQ (mq (BP S))) :=
  bd_mul norm_two_le (bd_mul hw (bd_add hw (bd_neg norm_hf_le)))

theorem Pwd_bd {S : Nat} {w : Cx} (hw : Ball S w) : R.Le (norm (Pwd w)) (R.ofQ (mq (BP' S))) :=
  bd_mul norm_two_le (bd_add (bd_add hw (bd_neg norm_hf_le)) hw)

theorem Lz_bd {S : Nat} {w : Cx} (hw : Ball S w) : R.Le (norm (Lz w)) (R.ofQ (mq (BL S))) :=
  bd_add (Iw_bd hw) (Iw_bd (norm_hfw hw))

theorem Lzd_bd {S : Nat} {w : Cx} (hw : Ball S w) : R.Le (norm (Lzd w)) (R.ofQ (mq (BL' S))) :=
  bd_add (Iw'_bd hw) (bd_neg (R.le_trans (Iw'_bd (norm_hfw hw)) (R.ofQ_le (ofInt_le (Int.ofNat_le.2
    (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))))))

/-- **`ξ` with its derivative `ξ'`** on `‖w‖ ≤ S`, the modulus as data. -/
def Xi_hasDeriv (S : Nat) : {ω : Nat → Nat // HasDerivOnD (Ball S) (fun w _ => Xi w) (fun w _ => Xid w) ω} :=
  ⟨_, hasDerivOnD_congrG (addD (mulD (Pw_hasDeriv S) (Lz_hasDeriv S).2 (fun _ hw => Pw_bd hw) (fun _ hw => Pwd_bd hw)
    (fun _ hw => Lz_bd hw) (fun _ hw => Lzd_bd hw)) (const_hasDerivOnD _ hf)) fun z _ => pi6 _⟩

theorem Xi_bd {S : Nat} {w : Cx} (hw : Ball S w) : R.Le (norm (Xi w)) (R.ofQ (mq (XB S))) :=
  bd_add (bd_mul (Pw_bd hw) (Lz_bd hw)) norm_hf_le

theorem Xid_bd {S : Nat} {w : Cx} (hw : Ball S w) : R.Le (norm (Xid w)) (R.ofQ (mq (XB' S))) :=
  bd_add (bd_mul (Pwd_bd hw) (Lz_bd hw)) (bd_mul (Pw_bd hw) (Lzd_bd hw))

theorem gPd_respects {v v' : Cx} (e : Eqv v v') (n : Nat) : Eqv (gPd v n) (gPd v' n) :=
  intI_congr _ _ _ _ _ _ fun τ => mul_respects (eqv_refl _) (Gv_congr e _ _ _)

theorem Iw'_respects {v v' : Cx} (e : Eqv v v') : Eqv (Iw' v) (Iw' v') :=
  dLim_congr _ _ fun n => gPd_respects e n

theorem Xid_respects {a b : Cx} (h : Eqv a b) : Eqv (Xid a) (Xid b) :=
  add_respects (mul_respects (mul_respects (eqv_refl _) (add_respects (add_respects h (eqv_refl _)) h)) (Lz_respects h))
    (mul_respects (mul_respects (eqv_refl _) (mul_respects h (add_respects h (eqv_refl _))))
      (add_respects (Iw'_respects h) (neg_respects (Iw'_respects (add_respects (eqv_refl _) (neg_respects h))))))

/-! ## Uniform continuity -/

theorem Ball_respects (S : Nat) {a b : Cx} (h : Eqv a b) (ha : Ball S a) : Ball S b :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm h)) ha

/-- `ξ` is uniformly continuous on `‖w‖ ≤ S`. -/
theorem Xi_ucs (S : Nat) : UCS (Ball S) Xi (fun k => (Xi_hasDeriv S).1 0 + (XB' S + 1) * (k + 1)) :=
  deriv_ucF (fun e ha => Ball_respects S e ha) (Xi_hasDeriv S).2 (fun _ hz => Xid_bd hz) (fun e => Xi_respects e)

/-- The radius-`1` disk around a point of `‖w‖ ≤ S` lies in `‖w‖ ≤ S + 1`. -/
theorem db_ball {S : Nat} {z0 w : Cx} (h0 : Ball S z0) (hw : DB z0 3 w) : Ball (S + 1) w :=
  R.le_trans (R.le_of_eqv (norm_respects (bk3 w z0))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hw h0)
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 4 * rho 3)) (.const (mq S))) (e2 := .const (mq (S + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv rho mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)))))

/-- The generic bound of the second derivative from the Taylor series. -/
abbrev BSddG (BS m : Nat) : Nat :=
  2 * (BS * 2) * (m + 1) * (2 * 1 + 2) * (2 * m + 1 + 1) * (2 * (2 * 1) + 2) * (2 * (2 * 1) + 1) + 2

theorem SddG_bd {F : Cx → Cx} {z0 : Cx} {m : Nat} {ωu : Nat → Nat} {BS : Nat}
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS))) (z : Cx) (hz : D8 z0 m z) :
    R.Le (norm (Sdd hFuc hFB z hz)) (R.ofQ (mq (BSddG BS m))) := by
  unfold Sdd psumRhoD
  exact psumRho_norm_le _ _ _

/-- The modulus of `ξ'` on `‖w‖ ≤ S`. -/
def XdW (S : Nat) (k : Nat) : Nat :=
  dC (2 * (XB (S + 1) * 2) * (3 + 1) * (2 * 1 + 2)) (2 * 3 + 1) (2 * 1) * (0 + 1) + 31 + (BSddG (XB (S + 1)) 3 + 1) * (k + 1)

theorem XdW_31 (S k : Nat) : 31 ≤ XdW S k := by unfold XdW; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
theorem XdW_0 (S k : Nat) : dC (2 * (XB (S + 1) * 2) * (3 + 1) * (2 * 1 + 2)) (2 * 3 + 1) (2 * 1) * (0 + 1) ≤ XdW S k := by
  unfold XdW; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
theorem XdW_k (S k : Nat) : (BSddG (XB (S + 1)) 3 + 1) * (k + 1) ≤ XdW S k := by unfold XdW; exact Nat.le_add_left _ _

/-- **`ξ'` is uniformly continuous** on `‖w‖ ≤ S`: on the radius-`1` disk around each point, `ξ'` has a
  derivative bounded independently of the point (`Cx.holo_deriv`). -/
theorem Xid_ucs (S : Nat) : UCS (Ball S) Xid (XdW S) := by
  intro k z w hz hw h
  have hFuc : ∀ n a b, DS z 3 a → DS z 3 b →
      R.Le (norm (a + -b)) (R.ofQ (invSucc ((Xi_hasDeriv (S + 1)).1 0 + (XB' (S + 1) + 1) * (n + 1)))) →
      R.Le (norm (Xi a + -Xi b)) (R.ofQ (invSucc n)) := fun n a b ha hb hab =>
    Xi_ucs (S + 1) n a b (db_ball hz (DS_sub z 3 ha)) (db_ball hz (DS_sub z 3 hb)) hab
  have hFB : ∀ a, DS z 3 a → R.Le (norm (Xi a)) (R.ofQ (mq (XB (S + 1)))) := fun _ ha => Xi_bd (db_ball hz (DS_sub z 3 ha))
  have hD := holo_deriv (F := Xi) (F' := Xid) (z0 := z) (m := 3)
    (fun n a h ha hah hh => (Xi_hasDeriv (S + 1)).2 n a h (db_ball hz ha) (db_ball hz hah) hh) (fun e => Xi_respects e)
    (fun e => Xid_respects e) (fun _ ha => Xi_bd (db_ball hz ha)) (fun _ ha => Xid_bd (db_ball hz ha)) hFuc hFB
  have hB : ∀ s hs, R.Le (norm (Sdd hFuc hFB s hs)) (R.ofQ (mq (BSddG (XB (S + 1)) 3))) := fun s hs => SddG_bd hFuc hFB s hs
  have h31 : R.Le (norm (z + -w)) (R.ofQ (invSucc 31)) := R.le_trans h (R.ofQ_le (invSucc_anti (XdW_31 S k)))
  have hwz : D8 z 3 w := R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) h31
  have hzz : D8 z 3 z := R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (invSucc_nonneg _))
  have hl := deriv_lip_dep (D8_respects z 3) hD hB (fun e => Xid_respects e) hzz hwz
    (R.le_trans h (R.ofQ_le (invSucc_anti (XdW_0 S k))))
  exact R.le_trans hl (small_mul (R.le_trans h (R.ofQ_le (invSucc_anti (XdW_k S k)))))

/-! ## `ξ` on a rectangle and the zero count -/

/-- **`ξ` on a rectangle** in `[−M, M]²` as `HoloR`. -/
def xiHolo {r : Rct} {M : Nat} (hM : r.Bd M) : HoloR r Xi Xid where
  ωd := (Xi_hasDeriv (2 * M)).1
  ωF := fun k => (Xi_hasDeriv (2 * M)).1 0 + (XB' (2 * M) + 1) * (k + 1)
  ωF' := XdW (2 * M)
  B := XB (2 * M)
  B' := XB' (2 * M)
  der := fun n z h hz hzh hh => (Xi_hasDeriv (2 * M)).2 n z h (in_ballR hM hz) (in_ballR hM hzh) hh
  uF := fun n z w hz hw h => Xi_ucs (2 * M) n z w (in_ballR hM hz) (in_ballR hM hw) h
  uF' := fun n z w hz hw h => Xid_ucs (2 * M) n z w (in_ballR hM hz) (in_ballR hM hw) h
  bF := fun z hz => Xi_bd (in_ballR hM hz)
  bF' := fun z hz => Xid_bd (in_ballR hM hz)
  eF := fun e => Xi_respects e
  eF' := fun e => Xid_respects e

/-- **The zero count of `ξ`** in a rectangle: `∮_{∂r} ξ'/ξ / 2πi`, an integer once `|ξ| ≥ 1/(c+1)` on `∂r`
  (`Cx.xi_count_int`). -/
abbrev xiCount {r : Rct} {M : Nat} (hM : r.Bd M) (c : Nat) : Cx := windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM

theorem xi_count_int {r : Rct} {M c : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hlow : BdLowF r Xi c) :
    ∃ n : Int, Eqv (xiCount hM c) (c2pi * ofR (R.ofQ (ofInt n))) :=
  windI_int (xiHolo hM) (Nat.le_refl _) hM hM1 hlow

end Cx

end TDLean.Constructive
