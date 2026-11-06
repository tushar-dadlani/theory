/-
  TDLean.PureReal.CLineShift -- **H35: rational shifts of half-line integrals, with no axioms at all** (the parts of
  `TDLean.Constructive.CxLineShift` the RH chain uses): `∫_0^∞ f(u + q) du = ∫_0^∞ f − ∫_0^q f` for `0 < q < 1`.

  Piece by piece: `∫_n^{n+1} f(u + q) du = ∫_{n+q}^{n+1} f + ∫_{n+1}^{n+1+q} f` (`C.shift_piece`), through a wide window
  `f(n + clamp_{[0,2]} x)`; the pieces `∫_n^{n+q} f` telescope (`C.dsum_tel_BT`), and the last one decays (`C.Bq_small`):
  **`C.HInt_shiftQ`**.

  Guards: `TDLean/Audit/PureRealWave73.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLine

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def tel3b_algL : CE := (.add (.add (.add (.var 0) (.neg (.var 2))) (.var 3)) (.add (.var 1) (.var 4)))
def tel3b_algR : CE := (.add (.add (.add (.var 0) (.add (.var 3) (.var 1))) (.neg (.var 2))) (.var 4))

theorem tel3b_alg (D T B0 B1 B2 : C) : Eqv (((D + (-B0)) + B1) + (T + B2)) (((D + (B1 + T)) + (-B0)) + B2) := by
  have e : Eqv (tel3b_algL.toC [D, T, B0, B1, B2]) (tel3b_algR.toC [D, T, B0, B1, B2]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def tel0b_algL : CE := (.add (.var 0) (.var 2))
def tel0b_algR : CE := (.add (.add (.add (.var 1) (.var 0)) (.neg (.var 1))) (.var 2))

theorem tel0b_alg (T B0 B1 : C) : Eqv (T + B1) (((B0 + T) + (-B0)) + B1) := by
  have e : Eqv (tel0b_algL.toC [T, B0, B1]) (tel0b_algR.toC [T, B0, B1]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def shiftfin_algL : CE := (.add (.add (.add (.var 0) (.neg (.var 2))) (.var 3)) (.neg (.add (.var 1) (.neg (.var 2)))))
def shiftfin_algR : CE := (.add (.add (.var 0) (.neg (.var 1))) (.var 3))

theorem shiftfin_alg (D L B0 B : C) : Eqv (((D + (-B0)) + B) + (-((L + (-B0))))) ((D + (-L)) + B) := by
  have e : Eqv (shiftfin_algL.toC [D, L, B0, B]) (shiftfin_algR.toC [D, L, B0, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem argW_abs (n : Nat) (τ : R) : R.Le (R.abs (R.ofQ (qn n) + R.clampQ 0 2 τ)) (R.ofQ (qn (n + 2))) :=
  R.abs_le_of_two (R.le_trans (R.ofQ_le (Q.le_trans (Q.neg_le_neg' (Q.ofNat_nonneg (n + 2))) (by decide : Q.Le (-0) 0)))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => show Q.Eqv 0 (0 + 0) by decide))
        (R.add_le_add (R.ofQ_le (Q.ofNat_nonneg n)) (R.clampQ_lo 0 2 τ))))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.clampQ_hi (show Q.Le 0 2 by decide) τ))
      (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (Q.le_of_eqv' (show Q.Eqv (qn n + 2) (qn (n + 2)) by pring)))))

/-- The wide window `x ↦ f(n + clamp_{[0,2]} x)`. -/
theorem pcW_uc {f : R → C} {ω : Nat → Nat → Nat} (hU : LocUC f ω) (n : Nat) :
    UCI (fun τ => f (R.ofQ (qn n) + R.clampQ 0 2 τ)) 2 (ω (n + 2)) := fun k x y _ _ h =>
  hU (n + 2) k _ _ (argW_abs n x) (argW_abs n y) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [R.ofQ (qn n), R.clampQ 0 2 x, R.clampQ 0 2 y]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2)))) (e2 := .add (.var 1) (.neg (.var 2))) fun v => by
      show Q.Eqv (v 0 + v 1 + -(v 0 + v 2)) (v 1 + -v 2)
      generalize v 0 = p; generalize v 1 = q; generalize v 2 = r; pring))) (R.le_trans (R.clampQ_lip _ _ x y) h))

theorem uci_shiftR {g : R → C} {M M' : Nat} {ω : Nat → Nat} (hg : UCI g M ω) (c : R)
    (hc : ∀ x, R.Le (R.abs x) (R.ofQ (qn M')) → R.Le (R.abs (x + c)) (R.ofQ (qn M))) : UCI (fun x => g (x + c)) M' ω :=
  fun k x y hx hy h => hg k _ _ (hc x hx) (hc y hy) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [x, y, c]
    (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 2)))) (e2 := .add (.var 0) (.neg (.var 1))) fun v => by
      show Q.Eqv (v 0 + v 2 + -(v 1 + v 2)) (v 0 + -v 1)
      generalize v 0 = p; generalize v 1 = q; generalize v 2 = r; pring))) h)

theorem abs_add_le1 {x c : R} (hx : R.Le (R.abs x) (R.ofQ (qn 1))) (hc : R.Le (R.abs c) (R.ofQ (qn 1))) :
    R.Le (R.abs (x + c)) (R.ofQ (qn 2)) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hc) (R.le_of_eqv (qnR_add 1 1)))

theorem qabs_le {x c : Q} (h0 : Q.Le 0 x) (h1 : Q.Le x c) : Q.Le (Q.abs x) c :=
  Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_of_nonneg h0)) h1

theorem clamp_self {a b x : Q} (h0 : Q.Le a x) (h1 : Q.Le x b) : R.Eqv (R.clampQ a b (R.ofQ x)) (R.ofQ x) :=
  R.clampQ_eqv (R.ofQ_le h0) (R.ofQ_le h1)

theorem q_lt_one_add {q : Q} (h0 : Q.Lt 0 q) : Q.Lt 1 (1 + q) :=
  Q.lt_of_le_of_lt (Q.le_of_eqv' (show Q.Eqv 1 (0 + 1) by decide))
    (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le h0 (Q.le_refl 1)) (Q.le_of_eqv' (by generalize q = x; pring)))

section
variable {f : R → C} {ω : Nat → Nat → Nat} (hU : LocUC f ω) {q : Q} (h0 : Q.Lt 0 q) (h1 : Q.Lt q 1)

include h0 h1 in
theorem q_abs_q : Q.Le (Q.abs q) (qn 1) := qabs_le (Q.le_of_lt h0) (Q.le_trans (Q.le_of_lt h1) (by decide))

include hU in
theorem P_respects (n : Nat) : ∀ x y, R.Eqv x y → Eqv (f (R.ofQ (qn n) + R.clampQ 0 1 x)) (f (R.ofQ (qn n) + R.clampQ 0 1 y)) :=
  fun _ _ h => locuc_respects hU (R.add_respects (R.eqv_refl _) (R.clampQ_respects 0 1 h))

include hU in
theorem W_respects (n : Nat) : ∀ x y, R.Eqv x y → Eqv (f (R.ofQ (qn n) + R.clampQ 0 2 x)) (f (R.ofQ (qn n) + R.clampQ 0 2 y)) :=
  fun _ _ h => locuc_respects hU (R.add_respects (R.eqv_refl _) (R.clampQ_respects 0 2 h))

/-- `∫_n^{n+q} f`. -/
def Bq (n : Nat) : C := intI (fun τ => f (R.ofQ (qn n) + R.clampQ 0 1 τ)) (pc_uc hU (argR_abs n)) q_abs0 (q_abs_q h0 h1)

/-- `∫_{n+q}^{n+1} f`. -/
def Tq (n : Nat) : C := intI (fun τ => f (R.ofQ (qn n) + R.clampQ 0 1 τ)) (pc_uc hU (argR_abs n)) (q_abs_q h0 h1) q_abs1

theorem piece_BT (n : Nat) : Eqv (hpiece f hU n) (Bq hU h0 h1 n + Tq hU h0 h1 n) :=
  intI_split (pc_uc hU (argR_abs n)) (fun h => P_respects hU n _ _ h) q_abs0 (q_abs_q h0 h1) q_abs1 h0 h1

theorem abs_sum_le2 {x y : Q} (hx0 : Q.Le 0 x) (hx1 : Q.Le x 1) (hy0 : Q.Le 0 y) (hy1 : Q.Le y 1) : Q.Le (Q.abs (x + y)) (qn 2) :=
  qabs_le (Q.le_trans (by decide : Q.Le 0 (0 + 0)) (Q.add_le_add hx0 hy0)) (Q.le_trans (Q.add_le_add hx1 hy1) (by decide))

theorem R_sum_lo {x y : Q} (hx : Q.Le 0 x) (hy : Q.Le 0 y) : R.Le (R.ofQ 0) (R.ofQ x + R.ofQ y) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => show Q.Eqv 0 (0 + 0) by decide))
    (R.add_le_add (R.ofQ_le hx) (R.ofQ_le hy))

theorem R_sum_hi {x y : Q} (hx : Q.Le x 1) (hy : Q.Le y 1) : R.Le (R.ofQ x + R.ofQ y) (R.ofQ 2) :=
  R.le_trans (R.add_le_add (R.ofQ_le hx) (R.ofQ_le hy)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 1)) (e2 := .const 2)
    fun _ => show Q.Eqv (1 + 1) 2 by decide))

/-- **A shifted piece**: `∫_n^{n+1} f(u + q) du = ∫_{n+q}^{n+1} f + ∫_{n+1}^{n+1+q} f`. -/
theorem shift_piece {ω' : Nat → Nat → Nat} (hU' : LocUC (fun u => f (u + R.ofQ q)) ω') (n : Nat) :
    Eqv (hpiece (fun u => f (u + R.ofQ q)) hU' n) (Tq hU h0 h1 n + Bq hU h0 h1 (n + 1)) := by
  have hq := q_abs_q h0 h1
  have hq0 : Q.Le 0 q := Q.le_of_lt h0
  have hq1 : Q.Le q 1 := Q.le_of_lt h1
  have z1 : Q.Le 0 (1 : Q) := by decide
  have o1 : Q.Le (1 : Q) 1 := Q.le_refl _
  have z0 : Q.Le (0 : Q) 0 := Q.le_refl _
  have hqR : R.Le (R.abs (R.ofQ q)) (R.ofQ (qn 1)) := R.abs_ofQ_le hq
  have h1R : R.Le (R.abs (R.ofQ 1)) (R.ofQ (qn 1)) := R.abs_ofQ_le q_abs1
  have UW := pcW_uc hU n
  have U1 := uci_shiftR UW (R.ofQ q) (fun x hx => abs_add_le1 hx hqR)
  have U2 := uci_shiftR UW (R.ofQ 1) (fun x hx => abs_add_le1 hx h1R)
  have b02 : Q.Le (Q.abs (0 + q)) (qn 2) := abs_sum_le2 z0 z1 hq0 hq1
  have b12 : Q.Le (Q.abs (1 + q)) (qn 2) := abs_sum_le2 z1 o1 hq0 hq1
  have b011 : Q.Le (Q.abs (0 + 1)) (qn 2) := abs_sum_le2 z0 z1 z1 o1
  have bq1 : Q.Le (Q.abs (q + 1)) (qn 2) := abs_sum_le2 hq0 hq1 z1 o1
  have bq2 : Q.Le (Q.abs q) (qn 2) := qabs_le hq0 (Q.le_trans hq1 (by decide))
  have b1_2 : Q.Le (Q.abs 1) (qn 2) := by decide
  have Wr := W_respects hU n
  have e1 : Eqv (hpiece (fun u => f (u + R.ofQ q)) hU' n) (intI (fun x => f (R.ofQ (qn n) + R.clampQ 0 2 (x + R.ofQ q))) U1 q_abs0 q_abs1) :=
    intI_congr_on (pc_uc hU' (argR_abs n)) U1 q_abs0 q_abs1 q_abs0 q_abs1 z1 fun x hx0 hx1 =>
      locuc_respects hU (R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (clamp_self hx0 hx1)) (R.eqv_refl _))
        (R.eqv_trans (RE.eqv [R.ofQ (qn n), R.ofQ x, R.ofQ q] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
          (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by
            show Q.Eqv (v 0 + v 1 + v 2) (v 0 + (v 1 + v 2))
            generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)
          (R.add_respects (R.eqv_refl _) (R.eqv_symm (R.clampQ_eqv (R_sum_lo hx0 hq0) (R_sum_hi hx1 hq1))))))
  have e2 := intI_shift q UW U1 Wr q_abs0 q_abs1 b02 b12
  have e3 := intI_endpoints UW UW Wr (show Q.Eqv (0 + q) q by generalize q = x; pring) (Q.eqv_refl' _) b02 b12 bq2 b12
  have e4 := intI_split UW (fun h => Wr _ _ h) bq2 b1_2 b12 h1 (q_lt_one_add h0)
  have e5 : Eqv (intI _ UW bq2 b1_2) (Tq hU h0 h1 n) :=
    intI_congr_on UW (pc_uc hU (argR_abs n)) bq2 b1_2 hq q_abs1 hq1 fun x hx0 hx1 =>
      locuc_respects hU (R.add_respects (R.eqv_refl _) (R.eqv_trans (clamp_self (Q.le_trans hq0 hx0) (Q.le_trans hx1 (by decide)))
        (R.eqv_symm (clamp_self (Q.le_trans hq0 hx0) hx1))))
  have e6 := intI_endpoints UW UW Wr (show Q.Eqv 1 (0 + 1) by decide) (show Q.Eqv (1 + q) (q + 1) by generalize q = x; pring)
    b1_2 b12 b011 bq1
  have e7 := intI_shift 1 UW U2 Wr q_abs0 hq b011 bq1
  have e8 : Eqv (intI _ U2 q_abs0 hq) (Bq hU h0 h1 (n + 1)) :=
    intI_congr_on U2 (pc_uc hU (argR_abs (n + 1))) q_abs0 hq q_abs0 hq hq0 fun x hx0 hx1 =>
      locuc_respects hU (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.clampQ_eqv (R_sum_lo hx0 z1) (R_sum_hi (Q.le_trans hx1 hq1) o1)))
        (R.eqv_trans (RE.eqv [R.ofQ (qn n), R.ofQ x, R.ofQ 1] (e1 := .add (.var 0) (.add (.var 1) (.var 2)))
            (e2 := .add (.add (.var 0) (.var 2)) (.var 1)) fun v => by
              show Q.Eqv (v 0 + (v 1 + v 2)) (v 0 + v 2 + v 1)
              generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)
          (R.add_respects (R.eqv_symm (qn_succ_eqvR n)) (R.eqv_symm (clamp_self hx0 (Q.le_trans hx1 hq1))))))
  exact eqv_trans e1 (eqv_trans e2 (eqv_trans e3 (eqv_trans e4 (add_respects e5 (eqv_trans e6 (eqv_trans (eqv_symm e7) e8))))))

end

theorem tel3_alg (D T B0 B1 B2 P : C) (hp : Eqv P (B1 + T)) : Eqv ((D + -B0 + B1) + (T + B2)) ((D + P) + -B0 + B2) :=
  eqv_trans (tel3b_alg _ _ _ _ _) (add_respects (add_respects (add_respects (eqv_refl _) (eqv_symm hp)) (eqv_refl _)) (eqv_refl _))

theorem tel0_alg (T B0 B1 P : C) (hp : Eqv P (B0 + T)) : Eqv (T + B1) ((P + -B0) + B1) :=
  eqv_trans (tel0b_alg _ _ _) (add_respects (add_respects (eqv_symm hp) (eqv_refl _)) (eqv_refl _))

/-- **Telescoping**: `Σ_{n ≤ N} (Tₙ + Bₙ₊₁) = Σ_{n ≤ N} pₙ − B₀ + B_{N+1}` when `pₙ = Bₙ + Tₙ`. -/
theorem dsum_tel_BT (p T B : Nat → C) (hp : ∀ n, Eqv (p n) (B n + T n)) : ∀ N,
    Eqv (dsum (fun n => T n + B (n + 1)) N) (dsum p N + -B 0 + B (N + 1))
  | 0 => tel0_alg _ _ _ _ (hp 0)
  | N + 1 => eqv_trans (add_respects (dsum_tel_BT p T B hp N) (eqv_refl _)) (tel3_alg _ _ _ _ _ _ (hp (N + 1)))

section
variable {f : R → C} {ω : Nat → Nat → Nat} (hU : LocUC f ω) {q : Q} (h0 : Q.Lt 0 q) (h1 : Q.Lt q 1)

/-- `n1 (∫_m^{m+q} f) ≤ 2K/(k+1)` for `m ≥ k`. -/
theorem Bq_small {K : Nat} (hD : RDecay f K) {k m : Nat} (hkm : k ≤ m) :
    R.Le (n1 (Bq hU h0 h1 m)) (R.ofQ (qn (2 * K)) * R.ofQ (invSucc k)) := by
  have hq := q_abs_q h0 h1
  have hC : R.Le (R.ofQ 0) (R.ofQ (qn K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_nonneg _ m)
  have hq' : Q.Le (Q.abs (q - 0)) (qn 1) := Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv q (q - 0) by generalize q = x; pring)) hq
  refine R.le_trans (intI_bound_R _ q_abs0 hq hC fun τ _ => hD m _ (argR_ge m τ)) ?_
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left hC (R.ofQ_le hq')) (R.mul_le_mul_left hC (R.ofQ_le hq'))) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.ofQ (qn K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m]
    (e1 := .add (.mul (.var 0) (.const (qn 1))) (.mul (.var 0) (.const (qn 1)))) (e2 := .mul (.const (qn 2)) (.var 0)) fun v => by
      show Q.Eqv (v 0 * qn 1 + v 0 * qn 1) (qn 2 * v 0)
      generalize v 0 = x; pring) (two_C_eqv _ _)))
    (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (sq_inv_le hkm))

/-- **Rational shifts**: `∫_0^∞ f(u + q) du = ∫_0^∞ f − ∫_0^q f` for `0 < q < 1`. -/
theorem HInt_shiftQ {ω' : Nat → Nat → Nat} {K K' : Nat} (hD : RDecay f K) (hU' : LocUC (fun u => f (u + R.ofQ q)) ω')
    (hD' : RDecay (fun u => f (u + R.ofQ q)) K') : Eqv (HInt (fun u => f (u + R.ofQ q)) hU' hD') (HInt f hU hD + -Bq hU h0 h1 0) :=
  dLim_eqv_of (hpiece_bound hU' hD') (Cn := 2 + 2 * K) (fun k => dμ (2 * K) 0 k + k) fun k N hN => by
    have e := dsum_respects (shift_piece hU h0 h1 hU') N
    have t := dsum_tel_BT (hpiece f hU) (Tq hU h0 h1) (Bq hU h0 h1) (piece_BT hU h0 h1) N
    have sp := dLim_spec (hpiece_bound hU hD) k N (Nat.le_trans (Nat.le_add_right _ _) hN)
    have hB := Bq_small hU h0 h1 hD (k := k) (m := N + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) hN))
    refine R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (eqv_trans e t) (eqv_refl _)) (shiftfin_alg _ _ _ _)))
      (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add sp hB) (R.le_of_eqv ?_)))
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.ofQ_mulE _ _)) (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_))
    generalize invSucc k = i; pring

end

end C

end TDLean.PureReal
