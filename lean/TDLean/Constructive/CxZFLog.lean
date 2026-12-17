/-
  TDLean.Constructive.CxZFLog -- **W296: the zero-free region `σ ≥ 1 − c/log t`**.

  The parameters as functions of `L = blen(T₂ + 8)` (`T₁ ≈ γ`, `T₂ ≈ 2γ`): precisions `z_i = T_i + 8`, degree
  bound `D(L) = a L + b` (`Cx.degZ_le`), line `M + 1 = 8D(L) + 6C₀ + 48`. Every precision condition of
  `Cx.zf_core` follows from one cubic inequality `C L³ ≤ 2^{L−2} ≤ T₁ + 8` (`Cx.cube_le_pow`), true once
  `blen(T₁ + 8) ≥ 2 blen(4C) + 32`; and `K ≤ (7/2)(M + 1)`. So **every zero `β + iγ` has
  `β ≤ 1 − 1/(7(M + 1))` with `M + 1 = O(log γ)`** (`Cx.zero_free_log`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFNat
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The degree bound `aL + b`, the line parameter, and the cubic constant (generic in `a, b`). -/
abbrev DmL (a b L : Nat) : Nat := a * L + b
abbrev C0n : Nat := 2 * (etaB 0 2 + etaDB 0 2)
abbrev MmL (a b c L : Nat) : Nat := 8 * DmL a b L + 6 * c + 47
abbrev mCz (a b c : Nat) : Nat := 8 * (a + b) + 6 * c + 48
abbrev CcZ (a b c : Nat) : Nat := 2 * (116 + 8 * mCz a b c * ((a + b) + 3)) * (4 * mCz a b c + 8)

theorem DmL_le (a b : Nat) {L : Nat} (hL : 1 ≤ L) : DmL a b L ≤ (a + b) * L := by
  unfold DmL
  have : b ≤ b * L := Nat.le_mul_of_pos_right _ (by omega)
  have e : (a + b) * L = a * L + b * L := by iring
  omega

theorem MmL_le (a b c : Nat) {L : Nat} (hL : 1 ≤ L) : MmL a b c L + 1 ≤ mCz a b c * L := by
  have h := DmL_le a b hL
  unfold MmL mCz
  generalize DmL a b L = D at *
  have : 6 * c + 48 ≤ (6 * c + 48) * L := Nat.le_mul_of_pos_right _ (by omega)
  have e : (8 * (a + b) + 6 * c + 48) * L = 8 * ((a + b) * L) + (6 * c + 48) * L := by iring
  omega

theorem blen_two_mul (n : Nat) : blen (2 * n) ≤ blen n + 1 :=
  blen_le_of_lt (by omega) (by rw [Nat.pow_succ]; have := lt_blen n; omega)

/-- **The size condition holds**: `2(116 + 8(M+1)(D+3))(4M+12) ≤ T₁ + 8`. -/
theorem big_ok (a b c : Nat) {T1 T2 : Nat} (h12 : T1 ≤ T2) (h21 : T2 ≤ 2 * T1 + 2)
    (hbig : 2 * blen (4 * CcZ a b c) + 32 ≤ blen (T1 + 8)) :
    2 * (116 + 8 * (MmL a b c (blen (T2 + 8)) + 1) * (DmL a b (blen (T2 + 8)) + 3)) * (4 * MmL a b c (blen (T2 + 8)) + 12)
      ≤ T1 + 8 := by
  have hL1 : blen (T1 + 8) ≤ blen (T2 + 8) := blen_mono (by omega)
  have hL2 : blen (T2 + 8) ≤ blen (T1 + 8) + 1 :=
    Nat.le_trans (blen_mono (show T2 + 8 ≤ 2 * (T1 + 8) by omega)) (blen_two_mul _)
  generalize blen (T2 + 8) = L at *
  have hL : 1 ≤ L := by omega
  have b1 := big_le (D := DmL a b L) (M := MmL a b c L) hL (DmL_le a b hL) (MmL_le a b c hL)
  have b2 := cube_le_pow (4 * CcZ a b c) L (by omega)
  have b3 : 2 ^ L = 4 * 2 ^ (L - 2) := by
    rw [show L = L - 2 + 2 by omega, Nat.pow_add]; simp only [Nat.add_sub_cancel]; iring
  have b4 : 2 ^ (L - 2) ≤ 2 ^ (blen (T1 + 8) - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have b5 := pow_blen_pred (show 1 ≤ T1 + 8 by omega)
  have b6 : CcZ a b c * (L * L * L) ≤ 2 ^ (L - 2) := by
    have e : 4 * CcZ a b c * (L * L * L) = 4 * (CcZ a b c * (L * L * L)) := by iring
    rw [e, b3] at b2
    generalize CcZ a b c * (L * L * L) = P at b2 ⊢
    generalize 2 ^ (L - 2) = Q at b2 ⊢
    omega
  exact Nat.le_trans b1 (Nat.le_trans b6 (Nat.le_trans b4 b5))

/-- The exclusion condition for the plain model (no factor 2). -/
theorem condX2 {A X : Nat} (hA : 1 ≤ A) (h : 4 * ((X + 1) * (X + 1) + 1) ≤ A * A) :
    Q.Lt (mq 4 * (invSucc (A - 1) * invSucc (A - 1))) (invSucc X * invSucc X) := by
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  rw [show a + 1 - 1 = a by omega]
  have e1 : Q.Eqv (mq 4 * (invSucc a * invSucc a)) (mq 4 * invSucc (kprod a a)) :=
    Q.mul_respects (Q.eqv_refl _) (inv_mul_eqv a a)
  have h1 : Q.Le (mq 4 * invSucc (kprod a a)) (invSucc (kprod X X + 1)) := by
    refine ofInt_mul_invSucc_le ?_
    have e2 := kprod_succ a a; have e3 := kprod_succ X X
    generalize (a + 1) * (a + 1) = P at *; generalize (X + 1) * (X + 1) = P' at *
    omega
  exact Q.lt_of_le_of_lt (Q.le_trans (Q.le_of_eqv e1) h1) (Q.lt_of_lt_of_le (invSucc_lt_succ _)
    (Q.le_of_eqv (Q.eqv_symm (inv_mul_eqv X X))))

theorem xs_cond {A X : Nat} (hX : 5 * (X + 1) ≤ A) (hX2 : 2 ≤ X + 1) : 16 * ((X + 1) * (X + 1) + 1) ≤ A * A := by
  have h1 := Nat.mul_le_mul hX hX
  have h2 : 4 ≤ (X + 1) * (X + 1) := Nat.mul_le_mul hX2 hX2
  have e : 5 * (X + 1) * (5 * (X + 1)) = 25 * ((X + 1) * (X + 1)) := by iring
  rw [e] at h1
  generalize (X + 1) * (X + 1) = y at *
  omega

theorem sq_cond {x y K : Nat} (h : 2 * x * y ≤ K) : 2 * (x * x) * (y * y) ≤ K * K := by
  have h1 := Nat.mul_le_mul h h
  have e : 2 * x * y * (2 * x * y) = 2 * (2 * (x * x) * (y * y)) := by iring
  rw [e] at h1
  omega

theorem kprod_G (Mm : Nat) : kprod (2 * (Mm + 2) + 2 - 1) 1 + 1 = 4 * Mm + 12 := by
  rw [kprod_succ]; omega

/-- **`K ≤ (7/2)(M + 1)`** when `D₁, D₂ ≤ D` and `M + 1 = 8D + 6C₀ + 48`. -/
theorem kz_bound {z1 T1 z2 T2 Mm Dm : Nat} (hD1 : DM z1 T1 ≤ Dm) (hD2 : DM z2 T2 ≤ Dm)
    (hMm : Mm + 1 = 8 * Dm + 6 * C0n + 48) :
    Q.Le (KZ z1 T1 z2 T2 Mm) (mq (7 * (Mm + 1)) * invSucc 1) := by
  unfold KZ c1M c2M
  generalize DM z1 T1 = D1 at *; generalize DM z2 T2 = D2 at *
  have hC : C0n = 2 * (etaB 0 2 + etaDB 0 2) := rfl
  generalize C0n = c at *
  generalize etaB 0 2 + etaDB 0 2 = E at *
  unfold Q.Le mq ofInt invSucc Q.inv qR52
  simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (3 : Q).num = 3 from rfl,
    show (3 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]
  push_cast
  omega

theorem num_pos_of_lt {x : Q} (h : Q.Lt 0 x) : 0 < x.num := by
  unfold Q.Lt at h; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h; push_cast at h; omega

theorem cM_nonneg (D : Nat) : Q.Le 0 (1 + 2 + mq D * (mq 2 * Q.inv qR52 (by decide))) :=
  Q.add_nonneg (by decide) (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (qinv_nonneg _)))

theorem kz_pos {z1 T1 z2 T2 Mm : Nat} : 0 < (KZ z1 T1 z2 T2 Mm).num := by
  refine num_pos_of_lt (Q.lt_of_lt_of_le (show Q.Lt 0 (3 * 1) by decide) ?_)
  have ha : Q.Le 1 (mq (Mm + 1) + mq C0n) := by
    unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  have h3 := Q.mul_le_mul_left' (show Q.Le 0 3 by decide) ha
  refine Q.le_trans h3 ?_
  have hc := Q.add_nonneg (Q.mul_nonneg (show Q.Le 0 4 by decide) (cM_nonneg (DM z1 T1 + 2))) (cM_nonneg (DM z2 T2 + 3))
  have e0 : Q.Eqv (3 * (mq (Mm + 1) + mq C0n)) (3 * (mq (Mm + 1) + mq C0n) + 0) := by
    unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    push_cast; iring
  refine Q.le_trans (Q.le_of_eqv e0) (Q.le_trans (Q.add_le_add (Q.le_refl _) hc) (Q.le_of_eqv ?_))
  unfold KZ; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- `K ≤ (7/2)(n+1)` gives `4/K ≥ 8/(7(n+1))`. -/
theorem inv_bound {K : Q} (hK : 0 < K.num) {n : Nat} (hKB : Q.Le K (mq (7 * (n + 1)) * invSucc 1)) :
    Q.Le (mq 8 * invSucc (7 * n + 6)) (Q.inv K hK * 4) := by
  have hx : Q.Le 0 (mq 8 * invSucc (7 * n + 6)) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have h1 := Q.mul_le_mul_left' hx hKB
  have e1 : Q.Eqv (mq 8 * invSucc (7 * n + 6) * (mq (7 * (n + 1)) * invSucc 1)) 4 := by
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (4 : Q).num = 4 from rfl,
      show (4 : Q).den = 1 from rfl]; push_cast; iring
  have h2 : Q.Le (mq 8 * invSucc (7 * n + 6) * K) 4 := Q.le_trans h1 (Q.le_of_eqv e1)
  have h3 := Q.mul_le_mul_left' (qinv_nonneg hK) h2
  refine Q.le_trans (Q.le_of_eqv (Q.eqv_trans (qinv_cancel hK _) (Q.mul_respects (Q.eqv_refl _) (Q.mul_comm _ _)))) h3

/-- The final arithmetic: `σ − β ≥ 8/(7(M+1))` gives `β ≤ 1 − 1/(7(M+1))`. -/
theorem final_re {β : R} {Mm : Nat} (h : R.Le (R.ofQ (mq 8 * invSucc (7 * Mm + 6))) (σM Mm + -β)) :
    R.Le β (R.ofQ 1 + -R.ofQ (invSucc (7 * Mm + 6))) := by
  have t : R.Le β (σM Mm + -R.ofQ (mq 8 * invSucc (7 * Mm + 6))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [β, σM Mm] (e1 := .var 0) (e2 := .add (.var 1) (.neg (.add (.var 1) (.neg (.var 0)))))
      fun v => by qrc)) (R.add_le_add (R.le_refl (σM Mm)) (R.neg_le_neg h))
  refine R.le_trans t (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc Mm)))
    (.neg (.const (mq 8 * invSucc (7 * Mm + 6))))) (e2 := .add (.const 1) (.neg (.const (invSucc (7 * Mm + 6))))) fun v => ?_))
  simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- **The zero-free region, generic in the degree bound `D ≤ a·blen + b`.** -/
theorem zf_log_gen (a b : Nat) (hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b) {T1 T2 : Nat} (hT1 : 6 ≤ T1)
    (h12 : T1 ≤ T2) (h21 : T2 ≤ 2 * T1 + 2) (hbig : 2 * blen (4 * CcZ a b C0n) + 32 ≤ blen (T1 + 8)) {ρ : Cx}
    (hρZ : Zone T1 ρ) (hγ1 : R.Le (R.abs (ρ.im + -R.ofQ (mq T1))) (R.ofQ qH))
    (hγ2 : R.Le (R.abs ((ρ.im + ρ.im) + -R.ofQ (mq T2))) (R.ofQ qH))
    (hzero : Eqv (ofR (R.ofQ 1) + (ρ + -ofR (R.ofQ 1)) * eta 1 (T1 + 6) ρ hρZ.hs hρZ.hS) (ofR (R.ofQ 0))) :
    R.Le ρ.re (R.ofQ 1 + -R.ofQ (invSucc (7 * MmL a b C0n (blen (T2 + 8)) + 6))) := by
  have hbig' := big_ok a b C0n h12 h21 hbig
  generalize hL : blen (T2 + 8) = L at hbig' ⊢
  -- the degrees
  have hD1 : DM (T1 + 6 + 2) T1 ≤ DmL a b L := by
    have h := hdeg (T1 + 6)
    have hm : blen (T1 + 6 + 2) ≤ L := hL ▸ blen_mono (by omega)
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left a hm) b)
  have hD2 : DM (T2 + 6 + 2) T2 ≤ DmL a b L := by
    have h := hdeg (T2 + 6)
    have hm : blen (T2 + 6 + 2) ≤ L := hL ▸ blen_mono (by omega)
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left a hm) b)
  -- the precisions
  have hA1 := bpA_ge (T1 + 6 + 2) (T1 + 6)
  have hA2 := bpA_ge (T2 + 6 + 2) (T2 + 6)
  have hMm1 : MmL a b C0n L + 1 = 8 * DmL a b L + 6 * C0n + 48 := by unfold MmL; omega
  generalize MmL a b C0n L = Mm at hbig' hMm1 ⊢
  generalize DmL a b L = Dm at hbig' hD1 hD2 hMm1
  -- the size facts
  have hy : 4 * Mm + 8 ≤ 4 * Mm + 12 := by omega
  have hbX : 2 * 116 * (4 * Mm + 12) ≤ T1 + 8 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_add_right 116 _))) hbig'
  have hq1 : 116 + 2 * (2 * (2 * Mm + 2) + (DM (T1 + 6 + 2) T1 + 2) * (2 * (2 * Mm + 2))) ≤
      116 + 8 * (Mm + 1) * (Dm + 3) := by
    have e : 2 * (2 * (2 * Mm + 2) + (DM (T1 + 6 + 2) T1 + 2) * (2 * (2 * Mm + 2))) =
        8 * (Mm + 1) * (DM (T1 + 6 + 2) T1 + 3) := by iring
    rw [e]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have hq2 : 116 + 1 * ((DM (T2 + 6 + 2) T2 + 3) * (2 * (2 * Mm + 2))) ≤ 116 + 8 * (Mm + 1) * (Dm + 3) := by
    have e : 1 * ((DM (T2 + 6 + 2) T2 + 3) * (2 * (2 * Mm + 2))) = 4 * (Mm + 1) * (DM (T2 + 6 + 2) T2 + 3) := by iring
    rw [e]
    have := Nat.mul_le_mul_left (4 * (Mm + 1)) (show DM (T2 + 6 + 2) T2 + 3 ≤ Dm + 3 by omega)
    have e2 : 8 * (Mm + 1) * (Dm + 3) = 2 * (4 * (Mm + 1) * (Dm + 3)) := by iring
    omega
  -- the Cauchy scales
  have hKK1 : 2 * (T1 + 7 + 1) ≤ bpA (T1 + 6 + 2) (T1 + 6) ∧ T1 + 8 ≤ T1 + 7 + 1 := ⟨by omega, by omega⟩
  have hA1' : 1 ≤ bpA (T1 + 6 + 2) (T1 + 6) := by omega
  have hA2' : 1 ≤ bpA (T2 + 6 + 2) (T2 + 6) := by omega
  -- the conditions
  have hX1 := condX (A := bpA (T1 + 6 + 2) (T1 + 6)) (X := 2 * ((2 * Mm + 1) + 2) + 2 - 1) hA1'
    (xs_cond (by omega) (by omega))
  have hX2 := condX2 (A := bpA (T2 + 6 + 2) (T2 + 6)) (X := 2 * ((2 * Mm + 1) + 2) + 2 - 1) hA2'
    (by have := xs_cond (A := bpA (T2 + 6 + 2) (T2 + 6)) (X := 2 * ((2 * Mm + 1) + 2) + 2 - 1) (by omega) (by omega); omega)
  have hK1 := condK1 hA1' hKK1.1
  have hK2 := condK2 (KK := bpA (T2 + 6 + 2) (T2 + 6) - 1) hA2' (by omega)
  have hC1 := condC_core (hqb := qbM_eqv (T1 + 6 + 2) T1 Mm) (hε := two_e (bpA (T1 + 6 + 2) (T1 + 6) - 1))
    (KK := T1 + 7) (hKA := by omega) (hg := gMz_sq Mm) (h := by
      rw [kprod_G Mm]
      refine sq_cond (Nat.le_trans ?_ hKK1.2)
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq1)) hbig')
  have hC2 := condC_core (hqb := qbF_eqv (T2 + 6 + 2) T2 Mm) (hε := one_e (bpA (T2 + 6 + 2) (T2 + 6) - 1))
    (KK := bpA (T2 + 6 + 2) (T2 + 6) - 1) (hKA := Nat.le_refl _) (hg := gMz_sq Mm) (h := by
      rw [kprod_G Mm]
      refine sq_cond (Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq2)) hbig') ?_)
      omega)
  have hg : 0 < (gMz Mm).num := by unfold gMz; simp only [mul_num, invSucc]; decide
  have heg : 0 < (gMz Mm * 1).num := by unfold gMz; simp only [mul_num, invSucc, show (1 : Q).num = 1 from rfl]; decide
  have hB : 2 * etaB 0 2 ≤ Mm + 1 := by unfold C0n at hMm1; omega
  have zfc := zf_core (T1 + 6 + 2) T1 (T2 + 6 + 2) T2 Mm (T1 + 7)
    (bpA (T2 + 6 + 2) (T2 + 6) - 1) hT1 (by omega) (by omega) hB hρZ hγ1 hγ2 hzero hX1 hK1 hC1 hX2 hK2 hC2 hg heg kz_pos
  have kb := kz_bound (z1 := T1 + 6 + 2) (T1 := T1) (z2 := T2 + 6 + 2) (T2 := T2) hD1 hD2 hMm1
  exact final_re (R.le_trans (R.ofQ_le (inv_bound kz_pos kb)) zfc)

/-- **The zero-free region `σ ≥ 1 − c/log t`.** For a zero `ρ = β + iγ` of `ζ` (`G(ρ) = 0`) with
`|γ − T₁| ≤ 1/2`, `|2γ − T₂| ≤ 1/2` (`T₁ ≤ T₂ ≤ 2T₁ + 2`) and `T₁` beyond the explicit threshold
`blen(T₁ + 8) ≥ 2 blen(4C) + 32`: **`β ≤ 1 − 1/(7(M + 1))`**, `M + 1 = 8(a L + b) + 6C₀ + 48` (`a, b` from `Cx.degZ_le`),
`L = blen(T₂ + 8) = log₂ γ + O(1)`. -/
theorem zero_free_log {T1 T2 : Nat} (hT1 : 6 ≤ T1) (h12 : T1 ≤ T2) (h21 : T2 ≤ 2 * T1 + 2)
    (hbig : 2 * blen (4 * CcZ (kDz * pbz_C.e) (kDz * blen pbz_C.c + b0Dz) C0n) + 32 ≤ blen (T1 + 8)) {ρ : Cx} (hρZ : Zone T1 ρ)
    (hγ1 : R.Le (R.abs (ρ.im + -R.ofQ (mq T1))) (R.ofQ qH))
    (hγ2 : R.Le (R.abs ((ρ.im + ρ.im) + -R.ofQ (mq T2))) (R.ofQ qH))
    (hzero : Eqv (ofR (R.ofQ 1) + (ρ + -ofR (R.ofQ 1)) * eta 1 (T1 + 6) ρ hρZ.hs hρZ.hS) (ofR (R.ofQ 0))) :
    R.Le ρ.re (R.ofQ 1 + -R.ofQ (invSucc (7 * MmL (kDz * pbz_C.e) (kDz * blen pbz_C.c + b0Dz) C0n (blen (T2 + 8)) + 6))) :=
  zf_log_gen (kDz * pbz_C.e) (kDz * blen pbz_C.c + b0Dz) degZ_le hT1 h12 h21 hbig hρZ hγ1 hγ2 hzero

end Cx

end TDLean.Constructive
