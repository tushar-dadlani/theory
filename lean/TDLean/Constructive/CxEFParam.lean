/-
  TDLean.Constructive.CxEFParam -- **EF6d: the residue formula for `ζ` at height `T` with explicit parameters**.

  The rational conditions of `Cx.box_zeta_T` are met by explicit choices, given the target `1/(E+1)`:
  the separation `m₀ = ω_G + 16X + 15 + (B_D+1)(4k+4)`, the mean `m_G = 2k + 2`, the model precision
  `z = (2N+2)(8(m+1) + (B_D+1)(4k+4))` with `N = 2(k+1)(E+1)` (the model error is `≤ 1/(4z+4)`, `Cx.bpA_ge`), and the
  reading precision `n = 8m₀ + 7 + 2·deg·kL·(E+1)`. Then (**`Cx.box_zeta_E`**)

    `‖∮_{∂r} F·G′/G − 2πi Σ_{model roots inside r} F(reading)‖ ≤ 4B·(2/(E+1))·(|Δx| + |Δy|)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFZetaT
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Rational lemmas -/

theorem qmi_le {a b c : Nat} (h : a * (c + 1) ≤ b + 1) : Q.Le (mq a * invSucc b) (invSucc c) := by
  have h' : ((a * (c + 1) : Nat) : Int) ≤ ((b + 1 : Nat) : Int) := Int.ofNat_le.2 h
  simp only [Q.Le, mq, ofInt, invSucc, mul_num, mul_den]; push_cast at h' ⊢; iring_nf at h' ⊢; omega

theorem halves_le {a c : Nat} (h : 2 * c + 1 ≤ a) {x y : Q} (hx : Q.Le x (invSucc a)) (hy : Q.Le y (invSucc a)) :
    Q.Le (x + y) (invSucc c) :=
  Q.le_trans (Q.add_le_add (Q.le_trans hx (invSucc_anti h)) (Q.le_trans hy (invSucc_anti h)))
    (le_of_eqv'' (invSucc_double c))

theorem inv_lt_succ (k : Nat) : Q.Lt (invSucc (2 * k + 1)) (invSucc k) := by
  simp only [Q.Lt, invSucc]; push_cast; omega

/-! ## The parameters -/

/-- The bound of `G′`. -/
abbrev BDT (X T : Nat) : Nat := BDZ (2 * X + 1) (T + 8) (T + 1)
/-- The margin index. -/
abbrev mT (X : Nat) : Nat := 16 * X + 15
/-- The separation. -/
abbrev m0E (X T c : Nat) : Nat :=
  ωGT (2 * X + 1) (T + 8) (T + 1 + 6 + 1) 0 + mT X + (BDT X T + 1) * (4 * kgT X T c + 4)
/-- `N = 2(k+1)(E+1)`. -/
abbrev NE (X T c E : Nat) : Nat := 2 * (kgT X T c + 1) * (E + 1)
/-- The model precision. -/
abbrev zE (X T c E : Nat) : Nat := (2 * NE X T c E + 2) * (8 * (mT X + 1) + (BDT X T + 1) * (4 * kgT X T c + 4))
/-- The reading precision. -/
abbrev nEf (X T c E M : Nat) : Nat :=
  8 * m0E X T c + 7 + 2 * ((DM (zE X T c E) (T + 1) + 3) *
    kL (4 * m0E X T c + 3 + 1) (M + (CZ (zE X T c E) (T + 1) + 1))) * (E + 1)

/-- The roots of the model at height `T + 1`, centred. -/
abbrev rootsT (z T : Nat) : List Cx :=
  (pfactor (DM z (T + 1) + 3) (zpT z (T + 1)) (zpT_len3 z (T + 1)) (zpT_lead3 z (T + 1))).1.map (fun a => zcT (T + 1) + a)

theorem rootsT_length (z T : Nat) : (rootsT z T).length = DM z (T + 1) + 3 := by
  unfold rootsT; rw [List.length_map]; exact (pfactor _ _ _ _).2.1

/-! ## The conditions -/

section
variable {A k N m BD : Nat}

theorem epsZ_le (hA : 4 * (2 * (m + 1)) * (2 * N + 1 + 1) ≤ A - 1 + 1) :
    Q.Le (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc (A - 1)) (invSucc (2 * N + 1)) := by
  have h' : ((4 * (2 * (m + 1)) * (2 * N + 1 + 1) : Nat) : Int) ≤ ((A - 1 + 1 : Nat) : Int) := Int.ofNat_le.2 hA
  simp only [Q.Le, mq, ofInt, invSucc, mul_num, mul_den]; push_cast at h' ⊢; iring_nf at h' ⊢; omega

theorem eM_le {a : Nat} (hA : a ≤ A - 1) : Q.Le (invSucc (A - 1)) (invSucc a) := invSucc_anti hA

theorem qZeM_le (hA : 4 * (2 * (m + 1)) * (2 * N + 1 + 1) ≤ A - 1 + 1)
    (hB : (BD + 1) * (2 * (2 * k + 1 + 1)) * (2 * N + 1 + 1) ≤ A - 1 + 1) :
    Q.Le ((mq BD + mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc (A - 1)) * mq (2 * (2 * k + 1 + 1)) * invSucc (A - 1))
      (invSucc (2 * N + 1)) := by
  have hε := epsZ_le hA
  have hε0 : Q.Le 0 (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc (A - 1)) :=
    Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) (invSucc_nonneg _)
  have hx0 : Q.Le 0 (mq BD + mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc (A - 1)) :=
    Q.le_of_eqv_of_le (by unfold Q.Eqv; decide) (Q.add_le_add (ofInt_nonneg BD) hε0)
  have h1 : Q.Le (mq BD + mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc (A - 1)) (mq (BD + 1)) :=
    Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_trans hε (invSucc_le_one _))) (by
      simp only [Q.Le, mq, ofInt, add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      push_cast; omega)
  have h2 := Q.mul_le_mul hx0 h1 (ofInt_nonneg _) (Q.le_refl (mq (2 * (2 * k + 1 + 1))))
  have h3 := Q.mul_le_mul (Q.mul_nonneg hx0 (ofInt_nonneg _)) h2 (invSucc_nonneg _) (Q.le_refl (invSucc (A - 1)))
  exact Q.le_trans h3 (Q.le_of_eqv_of_le (Q.mul_respects (Q.eqv_symm (TDLean.Constructive.mq_mul _ _)) (Q.eqv_refl _)) (qmi_le hB))

end


theorem hmG_q (k : Nat) :
    Q.Le (invSucc 0) (mq ((2 * k + 2) * (2 * k + 2)) * (invSucc k * invSucc k * invSucc 1)) := by
  simp only [Q.Le, mq, ofInt, invSucc, mul_num, mul_den]; push_cast
  have h0 : (0 : Int) ≤ (k : Int) * k := Int.mul_nonneg (by omega) (by omega)
  revert h0; iring_nf; intro h0; omega

theorem he_q (k E : Nat) : 0 < (invSucc k * invSucc E).num := by
  simp only [invSucc, mul_num]; decide

theorem cond_fin (k E : Nat) :
    Q.Le (mq 4 * (invSucc (2 * (k + 1) * (E + 1)) * invSucc (2 * (k + 1) * (E + 1))))
      ((invSucc k * invSucc E) * (invSucc k * invSucc E)) := by
  simp only [Q.Le, mq, ofInt, invSucc, mul_num, mul_den]; push_cast
  have h1 : (0 : Int) ≤ (k : Int) * E := Int.mul_nonneg (by omega) (by omega)
  have h2 : (0 : Int) ≤ (k : Int) * k := Int.mul_nonneg (by omega) (by omega)
  have h3 : (0 : Int) ≤ (E : Int) * E := Int.mul_nonneg (by omega) (by omega)
  have h4 : (0 : Int) ≤ (k : Int) * k * E := Int.mul_nonneg h2 (by omega)
  have h5 : (0 : Int) ≤ (k : Int) * E * E := Int.mul_nonneg h1 (by omega)
  have h6 : (0 : Int) ≤ (k : Int) * k * E * E := Int.mul_nonneg h4 (by omega)
  revert h1 h2 h3 h4 h5 h6; iring_nf; intro h1 h2 h3 h4 h5 h6; omega

theorem read_q {L K n E : Nat} (h : L * (K * 2) * (E + 1) ≤ n + 1) :
    Q.Le (mq L * (mq K * (invSucc n + invSucc n))) (invSucc E) := by
  refine Q.le_of_eqv_of_le ?_ (qmi_le h)
  simp only [Q.Eqv, mq, ofInt, invSucc, mul_num, mul_den, add_num, add_den]; push_cast; iring

theorem lmul_le {a b c : Nat} (h : b ≤ c) : a * b ≤ a * c := Nat.mul_le_mul_left a h

/-- The sizes of the model precision, in variables. -/
theorem zE_gen (k N m BD : Nat) :
    4 * (2 * (m + 1)) * (2 * N + 1 + 1) ≤ (2 * N + 2) * (8 * (m + 1) + (BD + 1) * (4 * k + 4)) ∧
    (BD + 1) * (2 * (2 * k + 1 + 1)) * (2 * N + 1 + 1) ≤ (2 * N + 2) * (8 * (m + 1) + (BD + 1) * (4 * k + 4)) ∧
    4 * k + 4 ≤ (2 * N + 2) * (8 * (m + 1) + (BD + 1) * (4 * k + 4)) := by
  have e1 : 4 * (2 * (m + 1)) * (2 * N + 1 + 1) = (2 * N + 2) * (8 * (m + 1)) := by iring
  have e2 : (BD + 1) * (2 * (2 * k + 1 + 1)) * (2 * N + 1 + 1) = (2 * N + 2) * ((BD + 1) * (4 * k + 4)) := by iring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact lmul_le (Nat.le_add_right _ _)
  · rw [e2]; exact lmul_le (Nat.le_add_left _ _)
  · exact Nat.le_trans (Nat.le_trans (le_mul_one (Nat.succ_pos BD)) (Nat.le_add_left _ _)) (le_mul_one (Nat.succ_pos _))

theorem read_gen (L K E m0 : Nat) : L * (K * 2) * (E + 1) ≤ 8 * m0 + 7 + 2 * (L * K) * (E + 1) + 1 := by
  have e : L * (K * 2) * (E + 1) = 2 * (L * K) * (E + 1) := by iring
  rw [e]; omega

theorem inv_le_8 (m : Nat) : Q.Le (invSucc m) (mq 8 * rho m) := by
  simp only [rho, Q.Le, mq, ofInt, invSucc, mul_num, mul_den]; push_cast; omega

theorem wsum_nonneg {a b c d e : Q} (ha : Q.Le 0 a) (hb : Q.Le 0 b) (hc : Q.Le 0 c) (hd : Q.Le 0 d) (he : Q.Le 0 e) :
    Q.Le 0 (a + (b + a) * c * e) :=
  Q.le_of_eqv_of_le (by unfold Q.Eqv; decide) (Q.add_le_add ha (Q.mul_nonneg (Q.mul_nonneg
    (Q.le_of_eqv_of_le (by unfold Q.Eqv; decide) (Q.add_le_add hb ha)) hc) he))

/-- Index arithmetic for `box_zeta_E`, stated in a variable so that `omega` never meets `kgT` (W656). -/
theorem two_4 (k : Nat) : 2 * (2 * k + 1) + 1 ≤ 4 * k + 3 := by omega

theorem le_of_4 {k A : Nat} (h : 4 * k + 3 ≤ A) : 2 * k + 1 ≤ A := by omega

set_option maxHeartbeats 4000000 in
/-- **The residue formula for `ζ` on the box at height `T`, explicit parameters**: the error is
  `4B·(2/(E+1))·(|Δx| + |Δy|)`. -/
theorem box_zeta_E {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F') {M : Nat} (hM1 : 1 ≤ M)
    {X T c : Nat} {y1 y2 : Q} (hy : Q.Lt y1 y2) (sub : ∀ z, (boxT X y1 y2 hy).In z → r0.In z)
    (hM : (boxT X y1 y2 hy).Bd M) (hX1 : 1 ≤ X) (hXL : 4 * zXT (T + 3) + 3 ≤ X) (hT : 2 ≤ T)
    (hL1 : HLine y1 c) (hL2 : HLine y2 c) (hZy : Q.Le (mq (2 * 2)) y1)
    (hy1 : Q.Le (mq T + -invSucc 3) y1) (hy2 : Q.Le y2 (mq (T + 2) + invSucc 3)) (E : Nat) {ω : Nat → Nat}
    (hH : UCS (boxT X y1 y2 hy).In
      (fun s => F s * wF (GT mq2_nonneg (boxT_edom X T)) (GTD mq2_nonneg (boxT_edom X T)) (2 * kgT X T c + 2) s) ω) :
    R.Le (norm (rint (fun s => F s * wF (GT mq2_nonneg (boxT_edom X T)) (GTD mq2_nonneg (boxT_edom X T))
        (2 * kgT X T c + 2) s) (boxT X y1 y2 hy) hH hM +
        -(c2pi * fSum F (((rootsT (zE X T c E) T).map (rqa (nEf X T c E M))).filter
          (inB (boxT X y1 y2 hy) (4 * m0E X T c + 3))))))
      (R.ofQ 4 * ((R.ofQ (mq H.B) * R.ofQ (invSucc E + invSucc E)) *
        (R.ofQ (Q.abs ((boxT X y1 y2 hy).x2 - (boxT X y1 y2 hy).x1)) +
          R.ofQ (Q.abs ((boxT X y1 y2 hy).y2 - (boxT X y1 y2 hy).y1))))) := by
  -- the sizes
  have hA0 := bpA_ge (zE X T c E) (T + 1 + 6)
  have hA1 := bpA_succ (zE X T c E) (T + 1 + 6)
  obtain ⟨hz1, hz2, hz3⟩ := zE_gen (kgT X T c) (NE X T c E) (mT X) (BDT X T)
  have hzA : zE X T c E ≤ bpA (zE X T c E) (T + 1 + 6) - 1 + 1 := by
    rw [hA1]; exact Nat.le_trans (Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ (by decide))) hA0
  have hA := Nat.le_trans hz1 hzA
  have hB := Nat.le_trans hz2 hzA
  have hk4 : 4 * kgT X T c + 3 ≤ bpA (zE X T c E) (T + 1 + 6) - 1 := by
    exact Nat.le_of_succ_le_succ (Nat.le_trans hz3 hzA)
  have hm0 : (BDT X T + 1) * (4 * kgT X T c + 3 + 1) ≤ m0E X T c + 1 :=
    Nat.le_succ_of_le (Nat.le_add_left _ _)
  -- the conditions
  have hρω : Q.Le (invSucc (m0E X T c)) (invSucc (ωGT (2 * X + 1) (T + 8) (T + 1 + 6 + 1) 0)) :=
    invSucc_anti (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hρD : Q.Le (invSucc (m0E X T c)) (mq 8 * rho (16 * X + 15)) :=
    Q.le_trans (invSucc_anti (Nat.le_trans (Nat.le_add_left (mT X) _) (Nat.le_add_right _ _))) (inv_le_8 _)
  have hsepc : Q.Lt (mq (BDZ (2 * X + 1) (T + 8) (T + 1) + 1) * invSucc (m0E X T c) + eM (zE X T c E) (T + 1))
      (invSucc (kgT X T c)) :=
    Q.lt_of_le_of_lt (halves_le (a := 4 * kgT X T c + 3) (c := 2 * kgT X T c + 1) (two_4 _) (qmi_le hm0)
      (eM_le hk4)) (inv_lt_succ _)
  have hε : Q.Le (eM (zE X T c E) (T + 1) + invSucc (2 * kgT X T c + 1)) (invSucc (kgT X T c)) :=
    halves_le (a := 2 * kgT X T c + 1) (Nat.le_refl _) (eM_le (le_of_4 hk4)) (Q.le_refl _)
  have hw := halves_le (a := 2 * NE X T c E + 1) (c := NE X T c E) (Nat.le_refl _) (epsZ_le hA) (qZeM_le hA hB)
  have hε0 : Q.Le 0 (εZ (zE X T c E) (T + 1) (16 * X + 15)) :=
    Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) (invSucc_nonneg _)
  have hw0 := wsum_nonneg hε0 (ofInt_nonneg (BDT X T)) (ofInt_nonneg (2 * (2 * kgT X T c + 1 + 1)))
    (Q.le_refl 0) (invSucc_nonneg (bpA (zE X T c E) (T + 1 + 6) - 1))
  have hcond := Q.le_trans (Q.mul_le_mul (ofInt_nonneg 4) (Q.le_refl _) (Q.mul_nonneg hw0 hw0)
    (Q.mul_le_mul hw0 hw hw0 hw)) (cond_fin (kgT X T c) E)
  have h := box_zeta_T H hM1 hy sub hM hX1 hXL hT hL1 hL2 hZy hy1 hy2 (zE X T c E) (m0 := m0E X T c)
    (n := nEf X T c E M) (mG := 2 * kgT X T c + 2) (e := invSucc E) hρω hρD hsepc hε (hmG_q _) (invSucc_nonneg E)
    (he_q _ _) hcond (Nat.le_add_right _ _) hH
  refine R.le_trans h ?_
  have hY : Q.Le (mq (rootsT (zE X T c E) T).length * (mq (kL (4 * m0E X T c + 3 + 1) (M + (CZ (zE X T c E) (T + 1) + 1))) *
      (invSucc (nEf X T c E M) + invSucc (nEf X T c E M)))) (invSucc E) := by
    rw [rootsT_length]; exact read_q (read_gen _ _ _ _)
  have hΔ : R.Le (R.ofQ 0) (R.ofQ (Q.abs ((boxT X y1 y2 hy).x2 - (boxT X y1 y2 hy).x1)) +
      R.ofQ (Q.abs ((boxT X y1 y2 hy).y2 - (boxT X y1 y2 hy).y1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by
      show Q.Eqv 0 (0 + 0); decide)) (R.add_le_add (R.ofQ_le (Q.abs_nonneg _)) (R.ofQ_le (Q.abs_nonneg _)))
  refine R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) (R.mul_le_mul_nonneg
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) ?_) hΔ)
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le hY)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (invSucc E)) (.const (invSucc E))) (e2 := .const (invSucc E + invSucc E)) fun _ => Q.eqv_refl _))

end Cx

end TDLean.Constructive
