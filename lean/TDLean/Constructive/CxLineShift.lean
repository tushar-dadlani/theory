/-
  TDLean.Constructive.CxLineShift -- **rational shifts of half-line integrals**:
  `∫_0^∞ f(u + q) du = ∫_0^∞ f − ∫_0^q f` for `0 < q < 1`.

  Piece by piece: `∫_n^{n+1} f(u + q) du = ∫_{n+q}^{n+1} f + ∫_{n+1}^{n+1+q} f`, through a wide
  window `f(n + clamp_{[0,2]} x)`; the pieces `∫_n^{n+q} f` telescope, and the last one decays.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLine
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem argW_abs (n : Nat) (τ : R) :
    R.Le (R.abs (R.ofQ (mq n) + R.clampQ 0 2 τ)) (R.ofQ (mq (n + 2))) :=
  R.abs_le_of_both (R.le_trans (R.add_le_add (R.le_refl _)
    (R.clampQ_hi (show Q.Le 0 2 by unfold Q.Le; decide) τ)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq n)) (.const 2)) (e2 := .const (mq (n + 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))))
    (R.le_trans (R.neg_le_neg (R.add_le_add (R.ofQ_le (ofInt_nonneg n)) (R.clampQ_lo 0 2 τ)))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.add (.const 0) (.const 0)))
        (e2 := .const 0) fun v => by qr2)) (R.ofQ_le (ofInt_nonneg _))))

/-- The wide window `x ↦ f(n + clamp_{[0,2]} x)`. -/
theorem pcW_uc {f : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC f ω) (n : Nat) :
    UCI (fun τ => f (R.ofQ (mq n) + R.clampQ 0 2 τ)) 2 (ω (n + 2)) := fun k x y _ _ h =>
  hU (n + 2) k _ _ (argW_abs n x) (argW_abs n y) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv
    [R.ofQ (mq n), R.clampQ 0 2 x, R.clampQ 0 2 y]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
    (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qring)))
    (R.le_trans (R.abs_clampQ_sub _ _ x y) h))

theorem uci_shiftR {g : R → Cx} {M M' : Nat} {ω : Nat → Nat} (hg : UCI g M ω) (c : R)
    (hc : ∀ x, R.Le (R.abs x) (R.ofQ (mq M')) → R.Le (R.abs (x + c)) (R.ofQ (mq M))) :
    UCI (fun x => g (x + c)) M' ω := fun k x y hx hy h =>
  hg k _ _ (hc x hx) (hc y hy) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [x, y, c]
    (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 2))))
    (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qring))) h)

theorem abs_add_le1 {x c : R} (hx : R.Le (R.abs x) (R.ofQ (mq 1)))
    (hc : R.Le (R.abs c) (R.ofQ (mq 1))) : R.Le (R.abs (x + c)) (R.ofQ (mq 2)) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hc) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq 1)) (.const (mq 1))) (e2 := .const (mq 2)) fun v => by qr2)))

theorem qabs_le {x c : Q} (h0 : Q.Le 0 x) (h1 : Q.Le x c) : Q.Le (Q.abs x) c :=
  Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg h0)) h1

theorem clamp_self {a b x : Q} (h0 : Q.Le a x) (h1 : Q.Le x b) : R.Eqv (R.clampQ a b (R.ofQ x)) (R.ofQ x) :=
  R.clampQ_eqv (R.ofQ_le h0) (R.ofQ_le h1)

section
variable {f : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC f ω) {q : Q} (h0 : Q.Lt 0 q) (h1 : Q.Lt q 1)

include h0 h1 in
theorem q_abs_q : Q.Le (Q.abs q) (mq 1) :=
  qabs_le (Q.le_of_lt h0) (Q.le_trans (Q.le_of_lt h1) (by unfold Q.Le mq ofInt; decide))

include hU in
theorem P_respects (n : Nat) : ∀ x y, R.Eqv x y →
    Eqv (f (R.ofQ (mq n) + R.clampQ 0 1 x)) (f (R.ofQ (mq n) + R.clampQ 0 1 y)) := fun _ _ h =>
  locuc_respects hU (R.add_respects (R.eqv_refl _) (R.clampQ_respects 0 1 h))

include hU in
theorem W_respects (n : Nat) : ∀ x y, R.Eqv x y →
    Eqv (f (R.ofQ (mq n) + R.clampQ 0 2 x)) (f (R.ofQ (mq n) + R.clampQ 0 2 y)) := fun _ _ h =>
  locuc_respects hU (R.add_respects (R.eqv_refl _) (R.clampQ_respects 0 2 h))

/-- `∫_n^{n+q} f`. -/
def Bq (n : Nat) : Cx :=
  intI (fun τ => f (R.ofQ (mq n) + R.clampQ 0 1 τ)) (pc_uc hU (argR_abs n)) q_abs0 (q_abs_q h0 h1)

/-- `∫_{n+q}^{n+1} f`. -/
def Tq (n : Nat) : Cx :=
  intI (fun τ => f (R.ofQ (mq n) + R.clampQ 0 1 τ)) (pc_uc hU (argR_abs n)) (q_abs_q h0 h1) q_abs1

theorem piece_BT (n : Nat) : Eqv (hpiece f hU n) (Bq hU h0 h1 n + Tq hU h0 h1 n) :=
  intI_split (pc_uc hU (argR_abs n)) (P_respects hU n) q_abs0 (q_abs_q h0 h1) q_abs1 h0 h1

theorem abs_sum_le2 {x y : Q} (hx0 : Q.Le 0 x) (hx1 : Q.Le x 1) (hy0 : Q.Le 0 y) (hy1 : Q.Le y 1) :
    Q.Le (Q.abs (x + y)) (mq 2) :=
  qabs_le (Q.le_trans (by unfold Q.Le; decide : Q.Le 0 (0 + 0)) (Q.add_le_add hx0 hy0))
    (Q.le_trans (Q.add_le_add hx1 hy1) (by unfold Q.Le mq ofInt; decide))

theorem R_sum_lo {x y : Q} (hx : Q.Le 0 x) (hy : Q.Le 0 y) : R.Le (R.ofQ 0) (R.ofQ x + R.ofQ y) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
    fun v => by qr2)) (R.add_le_add (R.ofQ_le hx) (R.ofQ_le hy))

theorem R_sum_hi {x y : Q} (hx : Q.Le x 1) (hy : Q.Le y 1) : R.Le (R.ofQ x + R.ofQ y) (R.ofQ 2) :=
  R.le_trans (R.add_le_add (R.ofQ_le hx) (R.ofQ_le hy)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const 1) (.const 1)) (e2 := .const 2) fun v => by qr2))

/-- **A shifted piece**: `∫_n^{n+1} f(u + q) du = ∫_{n+q}^{n+1} f + ∫_{n+1}^{n+1+q} f`. -/
theorem shift_piece {ω' : Nat → Nat → Nat} (hU' : LocUC (fun u => f (u + R.ofQ q)) ω') (n : Nat) :
    Eqv (hpiece (fun u => f (u + R.ofQ q)) hU' n) (Tq hU h0 h1 n + Bq hU h0 h1 (n + 1)) := by
  have hq := q_abs_q h0 h1
  have hq0 : Q.Le 0 q := Q.le_of_lt h0
  have hq1 : Q.Le q 1 := Q.le_of_lt h1
  have z1 : Q.Le 0 (1 : Q) := by unfold Q.Le; decide
  have o1 : Q.Le (1 : Q) 1 := Q.le_refl _
  have z0 : Q.Le (0 : Q) 0 := Q.le_refl _
  have hqR : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq 1)) := R.abs_ofQ_le hq
  have h1R : R.Le (R.abs (R.ofQ 1)) (R.ofQ (mq 1)) := R.abs_ofQ_le q_abs1
  have UW := pcW_uc hU n
  have U1 := uci_shiftR UW (R.ofQ q) (fun x hx => abs_add_le1 hx hqR)
  have U2 := uci_shiftR UW (R.ofQ 1) (fun x hx => abs_add_le1 hx h1R)
  have b02 : Q.Le (Q.abs (0 + q)) (mq 2) := abs_sum_le2 z0 z1 hq0 hq1
  have b12 : Q.Le (Q.abs (1 + q)) (mq 2) := abs_sum_le2 z1 o1 hq0 hq1
  have b011 : Q.Le (Q.abs (0 + 1)) (mq 2) := abs_sum_le2 z0 z1 z1 o1
  have bq1 : Q.Le (Q.abs (q + 1)) (mq 2) := abs_sum_le2 hq0 hq1 z1 o1
  have bq2 : Q.Le (Q.abs q) (mq 2) := qabs_le hq0 (Q.le_trans hq1 (by unfold Q.Le mq ofInt; decide))
  have b1_2 : Q.Le (Q.abs 1) (mq 2) := by unfold Q.Le mq ofInt; decide
  have e1 : Eqv (hpiece (fun u => f (u + R.ofQ q)) hU' n)
      (intI (fun x => f (R.ofQ (mq n) + R.clampQ 0 2 (x + R.ofQ q))) U1 q_abs0 q_abs1) :=
    intI_congr_on (pc_uc hU' (argR_abs n)) U1 q_abs0 q_abs1 q_abs0 q_abs1 z1 fun x hx0 hx1 =>
      locuc_respects hU (R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _)
        (clamp_self hx0 hx1)) (R.eqv_refl _)) (R.eqv_trans (RE.eqv [R.ofQ (mq n), R.ofQ x, R.ofQ q]
          (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
          (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qring)
          (R.add_respects (R.eqv_refl _) (R.eqv_symm (R.clampQ_eqv (R_sum_lo hx0 hq0)
            (R_sum_hi hx1 hq1))))))
  have e2 := intI_shift q UW U1 (W_respects hU n) q_abs0 q_abs1 b02 b12
  have e3 := intI_endpoints UW UW (W_respects hU n) (Q.zero_add_eqv q) (Q.eqv_refl _) b02 b12 bq2 b12
  have e4 := intI_split UW (W_respects hU n) bq2 b1_2 b12 h1 (Q.lt_add_of_pos h0)
  have e5 : Eqv (intI _ UW bq2 b1_2) (Tq hU h0 h1 n) :=
    intI_congr_on UW (pc_uc hU (argR_abs n)) bq2 b1_2 hq q_abs1 hq1 fun x hx0 hx1 =>
      locuc_respects hU (R.add_respects (R.eqv_refl _) (R.eqv_trans
        (clamp_self (Q.le_trans hq0 hx0) (Q.le_trans hx1 (by unfold Q.Le; decide)))
        (R.eqv_symm (clamp_self (Q.le_trans hq0 hx0) hx1))))
  have e6 := intI_endpoints UW UW (W_respects hU n) (by unfold Q.Eqv; decide : Q.Eqv 1 (0 + 1))
    (by unfold Q.Eqv; simp only [add_num, add_den]; iring : Q.Eqv (1 + q) (q + 1)) b1_2 b12 b011 bq1
  have e7 := intI_shift 1 UW U2 (W_respects hU n) q_abs0 hq b011 bq1
  have e8 : Eqv (intI _ U2 q_abs0 hq) (Bq hU h0 h1 (n + 1)) :=
    intI_congr_on U2 (pc_uc hU (argR_abs (n + 1))) q_abs0 hq q_abs0 hq hq0 fun x hx0 hx1 =>
      locuc_respects hU (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.clampQ_eqv
        (R_sum_lo hx0 z1) (R_sum_hi (Q.le_trans hx1 hq1) o1))) (R.eqv_trans
          (RE.eqv [R.ofQ (mq n), R.ofQ x, R.ofQ 1]
            (e1 := .add (.var 0) (.add (.var 1) (.var 2)))
            (e2 := .add (.add (.var 0) (.var 2)) (.var 1)) fun v => by qring)
          (R.add_respects (R.eqv_symm (mq_succ_eqv n))
            (R.eqv_symm (clamp_self hx0 (Q.le_trans hx1 hq1))))))
  exact eqv_trans e1 (eqv_trans e2 (eqv_trans e3 (eqv_trans e4 (add_respects e5
    (eqv_trans e6 (eqv_trans (eqv_symm e7) e8))))))

end

theorem tel3_alg (D T B0 B1 B2 P : Cx) (hp : Eqv P (B1 + T)) :
    Eqv ((D + -B0 + B1) + (T + B2)) ((D + P) + -B0 + B2) := by
  refine eqv_trans ?_ (add_respects (add_respects (add_respects (eqv_refl _) (eqv_symm hp))
    (eqv_refl _)) (eqv_refl _))
  exact ⟨RE.eqv [D.re, T.re, B0.re, B1.re, B2.re]
      (e1 := .add (.add (.add (.var 0) (.neg (.var 2))) (.var 3)) (.add (.var 1) (.var 4)))
      (e2 := .add (.add (.add (.var 0) (.add (.var 3) (.var 1))) (.neg (.var 2))) (.var 4))
      fun v => by qring,
    RE.eqv [D.im, T.im, B0.im, B1.im, B2.im]
      (e1 := .add (.add (.add (.var 0) (.neg (.var 2))) (.var 3)) (.add (.var 1) (.var 4)))
      (e2 := .add (.add (.add (.var 0) (.add (.var 3) (.var 1))) (.neg (.var 2))) (.var 4))
      fun v => by qring⟩

theorem tel0_alg (T B0 B1 P : Cx) (hp : Eqv P (B0 + T)) : Eqv (T + B1) ((P + -B0) + B1) := by
  refine eqv_trans ?_ (add_respects (add_respects (eqv_symm hp) (eqv_refl _)) (eqv_refl _))
  exact ⟨RE.eqv [T.re, B0.re, B1.re] (e1 := .add (.var 0) (.var 2))
      (e2 := .add (.add (.add (.var 1) (.var 0)) (.neg (.var 1))) (.var 2)) fun v => by qring,
    RE.eqv [T.im, B0.im, B1.im] (e1 := .add (.var 0) (.var 2))
      (e2 := .add (.add (.add (.var 1) (.var 0)) (.neg (.var 1))) (.var 2)) fun v => by qring⟩

/-- **Telescoping**: `Σ_{n ≤ N} (Tₙ + Bₙ₊₁) = Σ_{n ≤ N} pₙ − B₀ + B_{N+1}` when `pₙ = Bₙ + Tₙ`. -/
theorem dsum_tel_BT (p T B : Nat → Cx) (hp : ∀ n, Eqv (p n) (B n + T n)) : ∀ N,
    Eqv (dsum (fun n => T n + B (n + 1)) N) (dsum p N + -B 0 + B (N + 1))
  | 0 => tel0_alg _ _ _ _ (hp 0)
  | N + 1 => eqv_trans (add_respects (dsum_tel_BT p T B hp N) (eqv_refl _))
      (tel3_alg _ _ _ _ _ _ (hp (N + 1)))

theorem shiftfin_alg (D L B0 B : Cx) : Eqv ((D + -B0 + B) + -(L + -B0)) ((D + -L) + B) :=
  ⟨RE.eqv [D.re, L.re, B0.re, B.re]
      (e1 := .add (.add (.add (.var 0) (.neg (.var 2))) (.var 3)) (.neg (.add (.var 1) (.neg (.var 2)))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 3)) fun v => by qring,
   RE.eqv [D.im, L.im, B0.im, B.im]
      (e1 := .add (.add (.add (.var 0) (.neg (.var 2))) (.var 3)) (.neg (.add (.var 1) (.neg (.var 2)))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 3)) fun v => by qring⟩

section
variable {f : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC f ω) {q : Q} (h0 : Q.Lt 0 q) (h1 : Q.Lt q 1)

/-- `‖∫_m^{m+q} f‖ ≤ 2K/(k+1)` for `m ≥ k`. -/
theorem Bq_small {K : Nat} (hD : RDecay f K) {k m : Nat} (hkm : k ≤ m) :
    R.Le (norm (Bq hU h0 h1 m)) (R.ofQ (mq (2 * K)) * R.ofQ (invSucc k)) := by
  have hq := q_abs_q h0 h1
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ m)
  have eq0 : Q.Eqv q (q - 0) := by
    simp only [Q.sub_def']; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  have hq' : Q.Le (Q.abs (q - 0)) (mq 1) := Q.le_of_eqv_of_le (Q.abs_respects eq0) hq
  refine R.le_trans (intI_bound_R _ q_abs0 hq hC fun τ _ => hD m _ (argR_ge m τ)) ?_
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left' hC (R.ofQ_le hq'))
    (R.mul_le_mul_left' hC (R.ofQ_le hq'))) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv
    [R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m]
    (e1 := .add (.mul (.var 0) (.const (mq 1))) (.mul (.var 0) (.const (mq 1))))
    (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)) (two_C_eqv _ _)))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (sq_inv_le hkm))

/-- **Rational shifts**: `∫_0^∞ f(u + q) du = ∫_0^∞ f − ∫_0^q f` for `0 < q < 1`. -/
theorem HInt_shiftQ {ω' : Nat → Nat → Nat} {K K' : Nat} (hD : RDecay f K)
    (hU' : LocUC (fun u => f (u + R.ofQ q)) ω') (hD' : RDecay (fun u => f (u + R.ofQ q)) K') :
    Eqv (HInt (fun u => f (u + R.ofQ q)) hU' hD') (HInt f hU hD + -Bq hU h0 h1 0) :=
  dLim_eqv_of (hpiece_bound hU' hD') (C := 2 + 2 * K) (fun k => dμ (2 * K) 0 k + k)
    fun k N hN' => by
      have hN : dμ (2 * K) 0 k + k ≤ N := hN'
      have e := dsum_respects (shift_piece hU h0 h1 hU') N
      have t := dsum_tel_BT (hpiece f hU) (Tq hU h0 h1) (Bq hU h0 h1) (piece_BT hU h0 h1) N
      have sp := dLim_spec (hpiece_bound hU hD) k N (by omega)
      have hB := Bq_small hU h0 h1 hD (k := k) (m := N + 1) (by omega)
      refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_trans e t)
        (eqv_refl _)) (shiftfin_alg _ _ _ _))) (R.le_trans (norm_add_le _ _) (R.le_trans
          (R.add_le_add sp hB) (R.le_of_eqv ?_)))
      exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k))
          (.mul (.const (mq (2 * K))) (.const (invSucc k))))
        (e2 := .const (ofInt ((2 + 2 * K : Nat) : Int) * invSucc k)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
          simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add, Int.natCast_mul]
          first | iring | (push_cast; iring)

end

end Cx

end TDLean.Constructive
