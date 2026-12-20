/-
  TDLean.Constructive.CxZetaRegion -- **W370: `|ζ| ≫ 1/log T` on `σ ≥ 1 − c/log T`** (Titchmarsh 3.11, with the model's
  roots as data).

  * `Cx.pointW_conds`: past the threshold, every precision condition of `Cx.point_W` at the line `M′ = 28(M+1) − 1`;
  * **`Cx.zeta_region_gen`**: for `s` in the zone of the model at height `T₁` with `|Im s − T₁| ≤ 1/4` and
    `1 − δ/4 ≤ Re s ≤ 1 + δ/4` (`δ = 1/(7(M+1))`, `M = O(log T₁)`):
    **`|G(s)| ≥ 1/(8C(4M′ + 12))`**, `G = 1 + (s − 1)η = (s − 1)ζ(s)`, `C = Cbd 34` a fixed constant.
  The proof: at `s₁ = 1 + δ/4 + i Im s`, `|G(s₁)| ≥ 1/(4M′+12)` (`point_W`) and the model's root sum is `O(log T)`; moving
  left by `h ≤ δ/2`, each root `a` changes `|s − c − a|²` by the factor `1 − 2h Re 1/(s₁ − c − a) ≥ e^{−5w_a}`
  (`root_K_bounds`: the zone roots are left of `1 − δ` by `zf_model_gen`), and `Σ w_a ≤ 6`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaRegionC
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `qrh2` without `push_cast` (core `push_cast` loops here). -/
local macro "qrh2N" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; (try unfold invSucc); simp only [add_num, add_den, neg_num,
    neg_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; try iring))


set_option maxHeartbeats 4000000 in
/-- **The precision conditions of `point_W` at the line `M′`**, past the threshold. -/
theorem pointW_conds (a b : Nat) (hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b) {T1 : Nat} (hT1 : 6 ≤ T1)
    (hbigW : 2 * blen (4 * CcW a b C0n (Cbd 34 + 1)) + 32 ≤ blen (T1 + 8)) :
    Q.Lt (mq 4 * (eM (T1 + 6 + 2) T1 * eM (T1 + 6 + 2) T1))
        (ℓx (MmW a b C0n (blen (2 * T1 + 10))) * ℓx (MmW a b C0n (blen (2 * T1 + 10)))) ∧
      Q.Le (mq (bpA (T1 + 6 + 2) (T1 + 6) - 1 + 1) * eM (T1 + 6 + 2) T1) (mq 1) ∧
      Q.Le (mq 2 * ((εd (bpA (T1 + 6 + 2) (T1 + 6) - 1) +
          qbF (T1 + 6 + 2) T1 (MmW a b C0n (blen (2 * T1 + 10))) * eM (T1 + 6 + 2) T1) *
        (εd (bpA (T1 + 6 + 2) (T1 + 6) - 1) +
          qbF (T1 + 6 + 2) T1 (MmW a b C0n (blen (2 * T1 + 10))) * eM (T1 + 6 + 2) T1)))
        ((gMz (MmW a b C0n (blen (2 * T1 + 10))) * 1) * (gMz (MmW a b C0n (blen (2 * T1 + 10))) * 1)) ∧
      2 * etaB 0 2 ≤ MmW a b C0n (blen (2 * T1 + 10)) + 1 ∧
      39 ≤ MmW a b C0n (blen (2 * T1 + 10)) ∧
      4 * (3 + C0n) + 32 * (DM (T1 + 6 + 2) T1 + 3) ≤ MmW a b C0n (blen (2 * T1 + 10)) + 1 ∧
      64 * (Cbd 34 + 1) * (4 * MmW a b C0n (blen (2 * T1 + 10)) + 12) ≤ T1 + 8 := by
  obtain ⟨hb1, hb2⟩ := big_okW a b C0n (Cbd 34 + 1) hbigW
  have hD1 : DM (T1 + 6 + 2) T1 ≤ DmL a b (blen (2 * T1 + 10)) := by
    have h := hdeg (T1 + 6)
    have hm : blen (T1 + 6 + 2) ≤ blen (2 * T1 + 10) := blen_mono (by omega)
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left a hm) b)
  have hA1 := bpA_ge (T1 + 6 + 2) (T1 + 6)
  generalize blen (2 * T1 + 10) = L at hb1 hb2 hD1 ⊢
  have hMm1 : MmW a b C0n L + 1 = 28 * (8 * DmL a b L + 6 * C0n + 48) := by unfold MmW MmL; omega
  generalize MmW a b C0n L = Mm at hb1 hb2 hMm1 ⊢
  generalize DmL a b L = Dm at hb1 hD1 hMm1
  have hbX : 2 * 116 * (4 * Mm + 12) ≤ T1 + 8 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_add_right 116 _))) hb1
  have hA1' : 1 ≤ bpA (T1 + 6 + 2) (T1 + 6) := by omega
  have hX := condX2 (A := bpA (T1 + 6 + 2) (T1 + 6)) (X := 2 * ((2 * Mm + 1) + 2) + 2 - 1) hA1'
    (by have := xs_cond (A := bpA (T1 + 6 + 2) (T1 + 6)) (X := 2 * ((2 * Mm + 1) + 2) + 2 - 1) (by omega) (by omega); omega)
  have hK := condK2 (KK := bpA (T1 + 6 + 2) (T1 + 6) - 1) hA1' (by omega)
  have hq1 : 116 + 1 * ((DM (T1 + 6 + 2) T1 + 3) * (2 * (2 * Mm + 2))) ≤ 116 + 8 * (Mm + 1) * (Dm + 3) := by
    have e : 1 * ((DM (T1 + 6 + 2) T1 + 3) * (2 * (2 * Mm + 2))) = 4 * (Mm + 1) * (DM (T1 + 6 + 2) T1 + 3) := by iring
    rw [e]
    have := Nat.mul_le_mul_left (4 * (Mm + 1)) (show DM (T1 + 6 + 2) T1 + 3 ≤ Dm + 3 by omega)
    have e2 : 8 * (Mm + 1) * (Dm + 3) = 2 * (4 * (Mm + 1) * (Dm + 3)) := by iring
    omega
  have hC := condC_core (hqb := qbF_eqv (T1 + 6 + 2) T1 Mm) (hε := one_e (bpA (T1 + 6 + 2) (T1 + 6) - 1))
    (KK := bpA (T1 + 6 + 2) (T1 + 6) - 1) (hKA := Nat.le_refl _) (hg := gMz_sq Mm) (h := by
      rw [kprod_G Mm]
      refine sq_cond (Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq1)) hb1) ?_)
      omega)
  have hB : 2 * etaB 0 2 ≤ Mm + 1 := by unfold C0n at hMm1; omega
  have h39 : 39 ≤ Mm := by omega
  have hs : 4 * (3 + C0n) + 32 * (DM (T1 + 6 + 2) T1 + 3) ≤ Mm + 1 := by omega
  exact ⟨hX, hK, hC, hB, h39, hs, hb2⟩

theorem qδ_eqv (M : Nat) : Q.Eqv (invSucc (7 * M + 6)) (mq 4 * invSucc (28 * M + 27)) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- A zone root left of `1 − δ` is at horizontal distance `≥ 5δ/4` from `s₁ = 1 + δ/4`. -/
theorem zone_q {M T : Nat} {y : R} {a0 : Cx}
    (hzr : R.Le (zcT T + a0).re (R.ofQ 1 + -R.ofQ (invSucc (7 * M + 6)))) :
    R.Le (R.ofQ (mq 5 * invSucc (28 * M + 27))) (((⟨σM (28 * M + 27), y⟩ : Cx) + -zcT T) + -a0).re := by
  change R.Le _ ((R.ofQ 1 + R.ofQ (invSucc (28 * M + 27))) + -R.ofQ σc + -a0.re)
  have h : R.Le (-(R.ofQ 1 + -R.ofQ (invSucc (7 * M + 6)))) (-(R.ofQ σc + a0.re)) := R.neg_le_neg hzr
  have e1 : R.Eqv (R.ofQ (mq 5 * invSucc (28 * M + 27)))
      ((R.ofQ 1 + R.ofQ (invSucc (28 * M + 27))) + -(R.ofQ 1 + -R.ofQ (invSucc (7 * M + 6)))) := by
    refine R.eqv_trans ?_ (RE.eqv [] (e1 := .const (invSucc (28 * M + 27) + invSucc (7 * M + 6)))
      (e2 := .add (.add (.const 1) (.const (invSucc (28 * M + 27)))) (.neg (.add (.const 1) (.neg (.const (invSucc (7 * M + 6)))))))
      fun v => by qr2)
    refine R.ofQ_eqv (Q.eqv_trans ?_ (Q.add_respects (Q.eqv_refl _) (Q.eqv_symm (qδ_eqv M))))
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring
  refine R.le_trans (R.le_of_eqv e1) (R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv ?_))
  exact RE.eqv [a0.re] (e1 := .add (.add (.const 1) (.const (invSucc (28 * M + 27)))) (.neg (.add (.const σc) (.var 0))))
    (e2 := .add (.add (.add (.const 1) (.const (invSucc (28 * M + 27)))) (.neg (.const σc))) (.neg (.var 0))) fun v => by qr2

/-- **From the shifted product to a lower bound**: `|P₁| ≥ g′`, `|P₁|²E ≤ |P|²`, `EC ≥ 1` give `|P| ≥ g′/(2C+1)`. -/
theorem low_chain {P1 P : Cx} {E : R} {g' : Q} {C : Nat} (hq : 0 < (g' * invSucc (2 * C)).num) (hg' : Q.Le 0 g')
    (h1 : R.Le (R.ofQ g') (norm P1)) (h2 : R.Le (normSq P1 * E) (normSq P))     (hE : R.Le (R.ofQ 1) (E * R.ofQ (mq C))) : R.Le (R.ofQ (g' * invSucc (2 * C))) (norm P) := by
  refine R.le_of_sq_ge_q hq (norm_nonneg _) ?_
  -- `g′² ≤ ‖P₁‖² ≤ 2|P₁|²`
  have a1 : R.Le (R.ofQ g' * R.ofQ g') (R.ofQ (mq 2) * normSq P1) :=
    R.le_trans (rmul_le2 h1 h1 (norm_nonneg _) (R.ofQ_le hg')) (norm_sq_le_two P1)
  -- `g′² ≤ 2|P₁|² ≤ 2|P₁|²·EC ≤ 2C|P|²`
  have a2 : R.Le (R.ofQ g' * R.ofQ g') (R.ofQ (mq 2) * (normSq P * R.ofQ (mq C))) := by
    refine R.le_trans a1 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) ?_)
    refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [normSq P1] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
      fun v => by qr2)) (R.mul_le_mul_left' (normSq_nonneg P1) hE)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [normSq P1, E] (e1 := .mul (.var 0) (.mul (.var 1) (.const (mq C))))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.const (mq C))) fun v => by qr2)) ?_
    exact R.mul_le_mul_nonneg h2 (R.ofQ_le (ofInt_nonneg _))
  have a3 := R.le_trans a2 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.mul_le_mul_nonneg (normSq_le_norm_sq P) (R.ofQ_le (ofInt_nonneg C))))
  -- `(1/(2C+1))² · 2C ≤ 1`
  have r : Q.Le (invSucc (2 * C) * invSucc (2 * C) * (mq 2 * mq C)) 1 := by
    have hsq : 2 * C ≤ (2 * C + 1) * (2 * C + 1) := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hsq' : ((2 * C : Nat) : Int) ≤ (((2 * C + 1) * (2 * C + 1) : Nat) : Int) := Int.ofNat_le.mpr hsq
    unfold Q.Le invSucc mq ofInt
    simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast at hsq' ⊢
    iring_nf at hsq' ⊢; omega
  have hi0 : Q.Le 0 (invSucc (2 * C) * invSucc (2 * C)) := Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)
  have b2 := R.mul_le_mul_left' (R.ofQ_le hi0) a3
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans b2 (R.le_trans (R.le_of_eqv ?_)
    (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le r) (R.mul_self_nonneg (norm P))) (R.le_of_eqv ?_))))
  · exact RE.eqv [] (e1 := .mul (.const (g' * invSucc (2 * C))) (.const (g' * invSucc (2 * C))))
      (e2 := .mul (.const (invSucc (2 * C) * invSucc (2 * C))) (.mul (.const g') (.const g'))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring
  · exact RE.eqv [norm P] (e1 := .mul (.const (invSucc (2 * C) * invSucc (2 * C)))
        (.mul (.const (mq 2)) (.mul (.mul (.var 0) (.var 0)) (.const (mq C)))))
      (e2 := .mul (.const (invSucc (2 * C) * invSucc (2 * C) * (mq 2 * mq C))) (.mul (.var 0) (.var 0))) fun v => by
        simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring
  · exact RE.eqv [norm P] (e1 := .mul (.const 1) (.mul (.var 0) (.var 0))) (e2 := .mul (.var 0) (.var 0)) fun v => by qr2

/-- The lower bound `λ = g/(8(2C+1))`, `g = 1/(4M′+12)`. -/
abbrev lamR (Mm C : Nat) : Q := gMz Mm * invSucc 1 * invSucc (2 * C) * invSucc 1

theorem e_le_lam {Mm C A T1 : Nat} (hA : 4 * (T1 + 6 + 2) + 4 ≤ A) (hT : 64 * (C + 1) * (4 * Mm + 12) ≤ T1 + 8) :
    Q.Le (invSucc (A - 1)) (lamR Mm (C + 1)) := by
  have hN : 16 * ((Mm + 3) * (2 * C + 3)) ≤ A := by
    have e2 : 64 * (C + 1) * (4 * Mm + 12) = 256 * ((Mm + 3) * (C + 1)) := by iring
    have h3 : (Mm + 3) * (2 * C + 3) ≤ (Mm + 3) * (3 * (C + 1)) := Nat.mul_le_mul_left _ (by omega)
    have e3 : (Mm + 3) * (3 * (C + 1)) = 3 * ((Mm + 3) * (C + 1)) := by iring
    rw [e2] at hT; omega
  unfold lamR gMz Q.Le invSucc
  simp only [mul_num, mul_den]
  push_cast
  have h1 := Int.ofNat_le.mpr hN
  push_cast at h1
  have e : (2 * ((Mm : Int) + 1 + 1) + 1 + 1) * 2 * 2 * (2 * ((C : Int) + 1) + 1) * 2 =
      16 * (((Mm : Int) + 1 + 1 + 1) * (2 * (C : Int) + 1 + 1 + 1)) := by iring
  rw [Int.one_mul, Int.one_mul, e]
  omega

theorem qhalf_le {g e L : Q} (hL : Q.Le L (g * invSucc 1)) (he : Q.Le e L) :
    Q.Le (g * invSucc 1) (g + -e) := by
  have h := Q.le_trans he hL
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.add_le_add (Q.le_refl g) (Q.neg_le_neg' h))
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem lamR_half (Mm C : Nat) : Q.Le (lamR Mm C) (gMz Mm * invSucc 1) := by
  have hg : Q.Le 0 (gMz Mm * invSucc 1) := Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _)
  have t1 := Q.mul_le_mul hg (Q.le_refl _) (invSucc_nonneg (2 * C)) (invSucc_le_one (2 * C))
  have t2 := Q.mul_le_mul (Q.mul_nonneg hg (invSucc_nonneg _)) t1 (invSucc_nonneg 1) (invSucc_le_one 1)
  refine Q.le_trans t2 (Q.le_of_eqv ?_)
  unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem qfin_lam {L q e : Q} (hq : Q.Eqv q (L + L)) (he : Q.Le e L) : Q.Le L (q + -e) := by
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans (Q.add_le_add (Q.le_refl (L + L)) (Q.neg_le_neg' he))
    (Q.add_le_add (Q.le_of_eqv (Q.eqv_symm hq)) (Q.le_refl _)))
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem lam_double (Mm C : Nat) : Q.Eqv (gMz Mm * invSucc 1 * invSucc (2 * C)) (lamR Mm C + lamR Mm C) := by
  unfold lamR Q.Eqv; simp only [mul_num, mul_den, add_num, add_den, invSucc]; push_cast; iring

theorem w_nonneg {A K : R} (hA : R.Le (R.ofQ 0) A) (hK : R.Le (-R.ofQ (mq 8)) K) :
    R.Le (R.ofQ 0) (A * K + A * R.ofQ (mq 8)) := by
  have h : R.Le (R.ofQ 0) (K + R.ofQ (mq 8)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.neg (.const (mq 8))) (.const (mq 8))) fun v => by qr2))
      (R.add_le_add hK (R.le_refl _))
  exact R.le_trans (R.mul_nonneg hA h) (R.le_of_eqv (RE.eqv [A, K] (e1 := .mul (.var 0) (.add (.var 1) (.const (mq 8))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.const (mq 8)))) fun v => by qr2))

theorem w_ge {A K : R} (hA : R.Le (R.ofQ 0) A) : R.Le (A * K) (A * K + A * R.ofQ (mq 8)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [A * K] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
    (R.add_le_add (R.le_refl _) (R.mul_nonneg hA (R.ofQ_le (ofInt_nonneg _))))

theorem kp_normSq {κ : Cx} {p zs : List Cx} (hfac : ∀ y, Eqv (peval p y) (prodLin zs y)) {x x1 : Cx} {E : R}
    (h : R.Le (normSq (prodLin zs x1) * E) (normSq (prodLin zs x))) :
    R.Le (normSq (κ * peval p x1) * E) (normSq (κ * peval p x)) := by
  have e1 : R.Eqv (normSq (κ * peval p x1) * E) (normSq κ * (normSq (prodLin zs x1) * E)) :=
    R.eqv_trans (R.mul_respects (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_respects (hfac x1))))
      (R.eqv_refl _)) (RE.eqv [normSq κ, normSq (prodLin zs x1), E] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
        (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qr2)
  have e2 : R.Eqv (normSq κ * normSq (prodLin zs x)) (normSq (κ * peval p x)) :=
    R.eqv_symm (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_respects (hfac x))))
  exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_left' (normSq_nonneg κ) h) (R.le_of_eqv e2))

theorem prodLowerR_inst {s x1 : Cx} {T1 Mm : Nat} {zs : List Cx}
    (hx : Eqv (x1 + -(s + -zcT T1)) (ofR (σM Mm + -s.re)))
    (hroots : ∀ zr, zr ∈ zs → R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((2 * Mm + 2) * (2 * Mm + 2))) * dsq 0 0 (x1 + -zr)) ∧
      (R.Le (R.ofQ 0) (x1 + -zr).re ∨ R.Le (R.ofQ qR52) (norm (x1 + -zr))))
    (hbounds : ∀ a0, a0 ∈ zs → R.Le (-R.ofQ (mq 8)) (wkn a0 (2 * Mm + 2) x1).re ∧
      R.Le (R.ofQ 2 * (σM Mm + -s.re) * (wkn a0 (2 * Mm + 2) x1).re) (R.ofQ q45))
    (h2h : R.Le (R.ofQ 0) (R.ofQ 2 * (σM Mm + -s.re))) :
    R.Le (normSq (prodLin zs x1) * R.exp (-(R.ofQ (mq 5) * rsumL (fun a0 => R.ofQ 2 * (σM Mm + -s.re) * (wkn a0 (2 * Mm + 2) x1).re +
        R.ofQ 2 * (σM Mm + -s.re) * R.ofQ (mq 8)) zs))) (normSq (prodLin zs (s + -zcT T1))) :=
  prod_lowerR hx (c := mq 5) (θ := q45) (ofInt_nonneg 5) (by unfold q45 Q.Le; decide) (by unfold q45 mq ofInt Q.Le; decide)
    (fun a0 => wkn a0 (2 * Mm + 2) x1) _ zs (fun a0 ha => wkn_mul (hroots a0 ha).1) (fun a0 ha => (hbounds a0 ha).2)
    (fun a0 ha => w_nonneg h2h (hbounds a0 ha).1) (fun a0 _ => w_ge h2h)

theorem exp_C_succ {E : R} {C : Nat} (h : R.Le (R.ofQ 1) (R.exp E * R.ofQ (mq C))) :
    R.Le (R.ofQ 1) (R.exp E * R.ofQ (mq (C + 1))) :=
  R.le_trans h (R.mul_le_mul_left' (R.exp_nonneg _) (mq_cast_le (Nat.le_succ C)))

theorem q25_30 : Q.Le (mq 5 * mq 5) (mq 30) := by unfold mq ofInt Q.Le; decide

/-- The line `M′` at height `T₁`. -/
abbrev MmR (a b T1 : Nat) : Nat := MmW a b C0n (blen (2 * T1 + 10))

set_option maxHeartbeats 8000000 in
/-- **`|ζ| ≫ 1/log T` on the zero-free region**: for `s` in the zone of the model at height `T₁` (past the
threshold), with `|Im s − T₁| ≤ 1/4` and `1 − δ/4 ≤ Re s ≤ 1 + δ/4`:
**`|G(s)| = |(s−1)ζ(s)| ≥ λ = g/(8(2C + 1))`**, `g = 1/(4M′ + 12)`, `M′ = O(log T₁)`, `C = Cbd 34 + 1`. -/
theorem zeta_region_gen (a b : Nat) (hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b) {T1 : Nat} (hT1 : 6 ≤ T1)
    (hbig0 : 2 * blen (4 * CcZ a b C0n) + 32 ≤ blen (T1 + 8))
    (hbigW : 2 * blen (4 * CcW a b C0n (Cbd 34 + 1)) + 32 ≤ blen (T1 + 8)) {s : Cx} (hz : Zone T1 s)
    (hre1 : R.Le (R.ofQ (1 + -invSucc (MmR a b T1))) s.re) (hre2 : R.Le s.re (σM (MmR a b T1)))
    (him : R.Le (R.abs (s.im + -R.ofQ (mq T1))) (R.ofQ q14)) :
    R.Le (R.ofQ (lamR (MmR a b T1) (Cbd 34 + 1)))
      (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 (T1 + 6) s hz.hs hz.hS)) := by
  obtain ⟨hX, hK, hC, hB, h39, hsum, hb2⟩ := pointW_conds a b hdeg hT1 hbigW
  have hγ : R.Le (R.abs (s.im + -R.ofQ (mq T1))) (R.ofQ qH) := R.le_trans him (R.ofQ_le (by unfold q14 qH Q.Le; decide))
  have hg : 0 < (gMz (MmR a b T1)).num := by unfold gMz; simp only [mul_num, invSucc]; decide
  have heg : 0 < (gMz (MmR a b T1) * 1).num := by
    unfold gMz; simp only [mul_num, invSucc, show (1 : Q).num = 1 from rfl]; decide
  obtain ⟨hW, hroots, hp1⟩ := point_W (T1 + 6 + 2) T1 (MmR a b T1) (bpA (T1 + 6 + 2) (T1 + 6) - 1) hT1
    (Nat.le_trans (by decide) h39) hB (τ := s.im) hγ hX hK hg heg hC
  -- the step `h = σ₁ − Re s ∈ [0, 2/(M′+1)]`
  have hh0 : R.Le (R.ofQ 0) (σM (MmR a b T1) + -s.re) := R.sub_nonneg hre2
  have hhδ : R.Le (σM (MmR a b T1) + -s.re) (R.ofQ (mq 2 * invSucc (MmR a b T1))) := by
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hre1)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc (MmR a b T1)))) (.neg (.const (1 + -invSucc (MmR a b T1)))))
      (e2 := .const (mq 2 * invSucc (MmR a b T1))) fun v => by qrh2N
  have hx : Eqv (((⟨σM (MmR a b T1), s.im⟩ : Cx) + -zcT T1) + -(s + -zcT T1)) (ofR (σM (MmR a b T1) + -s.re)) := by
    constructor
    · change R.Eqv ((σM (MmR a b T1) + -R.ofQ σc) + -(s.re + -R.ofQ σc)) (σM (MmR a b T1) + -s.re)
      exact RE.eqv [σM (MmR a b T1), s.re] (e1 := .add (.add (.var 0) (.neg (.const σc))) (.neg (.add (.var 1) (.neg (.const σc)))))
        (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qr2
    · change R.Eqv ((s.im + -R.ofQ (mq T1)) + -(s.im + -R.ofQ (mq T1))) (R.ofQ 0)
      exact RE.eqv [s.im] (e1 := .add (.add (.var 0) (.neg (.const (mq T1)))) (.neg (.add (.var 0) (.neg (.const (mq T1))))))
        (e2 := .const 0) fun v => by qr2
  have hx1n := x1_norm (Mm := MmR a b T1) (T := T1) (Nat.le_trans (by decide) h39) him
  -- the roots
  have hzone : ∀ a0, a0 ∈ (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).1 →
      R.Le (norm a0) (R.ofQ (mq 4)) → R.Le (R.abs a0.im) (R.ofQ qH) →
      R.Le (R.ofQ (mq 5 * invSucc (MmR a b T1))) ((((⟨σM (MmR a b T1), s.im⟩ : Cx) + -zcT T1) + -a0).re) := by
    intro a0 ha hza hai
    have hγ1 : R.Le (R.abs ((zcT T1 + a0).im + -R.ofQ (mq T1))) (R.ofQ qH) := by
      refine R.le_of_eqv_of_le (R.abs_respects ?_) hai
      change R.Eqv ((R.ofQ (mq T1) + a0.im) + -R.ofQ (mq T1)) a0.im
      exact RE.eqv [a0.im] (e1 := .add (.add (.const (mq T1)) (.var 0)) (.neg (.const (mq T1)))) (e2 := .var 0) fun v => by qr2
    exact zone_q (M := MmL a b C0n (blen (2 * T1 + 10))) (zf_model_gen a b hdeg hT1 hbig0 ha hza hγ1)
  have hbounds : ∀ a0, a0 ∈ (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).1 →
      R.Le (-R.ofQ (mq 8)) (wkn a0 (2 * MmR a b T1 + 2) ((⟨σM (MmR a b T1), s.im⟩ : Cx) + -zcT T1)).re ∧
      R.Le (R.ofQ 2 * (σM (MmR a b T1) + -s.re) * (wkn a0 (2 * MmR a b T1 + 2) ((⟨σM (MmR a b T1), s.im⟩ : Cx) + -zcT T1)).re)
        (R.ofQ q45) := fun a0 ha =>
    root_K_bounds (q5_pos _) (wkn_mul (hroots a0 ha).1) (hroots a0 ha).2 (hzone a0 ha) him hx1n hh0
      (hhq_of hh0 hhδ) (hh8_of h39 hhδ)
  -- the product over the roots
  have hlen := (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).2.1
  have hfac := (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).2.2
  have h2h : R.Le (R.ofQ 0) (R.ofQ 2 * (σM (MmR a b T1) + -s.re)) := R.mul_nonneg (R.ofQ_le (by decide)) hh0
  have hprod := prodLowerR_inst hx hroots hbounds h2h
  -- `Σ w ≤ 5`
  have hlin := rsumL_lin (R.ofQ 2 * (σM (MmR a b T1) + -s.re)) (R.ofQ 2 * (σM (MmR a b T1) + -s.re) * R.ofQ (mq 8))
    (2 * MmR a b T1 + 2) ((⟨σM (MmR a b T1), s.im⟩ : Cx) + -zcT T1)
    (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).1
  rw [hlen] at hlin
  have hA : R.Le (R.ofQ 2 * (σM (MmR a b T1) + -s.re)) (R.ofQ (mq 2 * (mq 2 * invSucc (MmR a b T1)))) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) hhδ) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const 2) (.const (mq 2 * invSucc (MmR a b T1)))) (e2 := .const (mq 2 * (mq 2 * invSucc (MmR a b T1))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, mq, ofInt]; push_cast; iring))
  have hs5 := R.le_of_eqv_of_le hlin (sumw_le h2h hA hW hsum)
  have hexp : R.Le (R.exp (-R.ofQ (mq 30))) (R.exp (-(R.ofQ (mq 5) *
      rsumL (fun a0 => R.ofQ 2 * (σM (MmR a b T1) + -s.re) * (wkn a0 (2 * MmR a b T1 + 2) ((⟨σM (MmR a b T1), s.im⟩ : Cx) + -zcT T1)).re +
        R.ofQ 2 * (σM (MmR a b T1) + -s.re) * R.ofQ (mq 8))
        (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).1))) :=
    R.exp_mono (R.neg_le_neg (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 5)) hs5)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 5)) (.const (mq 5))) (e2 := .const (mq 5 * mq 5))
        fun _ => Q.eqv_refl _)) (R.ofQ_le q25_30))))
  have hp30 := R.le_trans (R.mul_le_mul_left' (normSq_nonneg _) hexp) hprod
  have h2 := kp_normSq (κ := κM (T1 + 6 + 2) T1) hfac hp30
  -- `|κ p(s₁ − c)| ≥ g/2`
  have hel := e_le_lam (Mm := MmR a b T1) (C := Cbd 34) (bpA_ge (T1 + 6 + 2) (T1 + 6)) hb2
  have hg2 := qhalf_le (lamR_half (MmR a b T1) (Cbd 34 + 1)) hel
  have h1 : R.Le (R.ofQ (gMz (MmR a b T1) * invSucc 1)) (norm (κM (T1 + 6 + 2) T1 * peval (zpT (T1 + 6 + 2) T1)
      ((⟨σM (MmR a b T1), s.im⟩ : Cx) + -zcT T1))) :=
    R.le_trans (R.ofQ_le hg2) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (gMz (MmR a b T1) + -invSucc (bpA (T1 + 6 + 2) (T1 + 6) - 1)))
      (e2 := .add (.const (gMz (MmR a b T1))) (.neg (.const (invSucc (bpA (T1 + 6 + 2) (T1 + 6) - 1))))) fun _ => Q.eqv_refl _)) hp1)
  have hE : R.Le (R.ofQ 1) (R.exp (-R.ofQ (mq 30)) * R.ofQ (mq (Cbd 34 + 1))) :=
    exp_C_succ exp30_low
  have hq : 0 < (gMz (MmR a b T1) * invSucc 1 * invSucc (2 * (Cbd 34 + 1))).num := by
    unfold gMz; simp only [mul_num, invSucc]; decide
  have hg0 : Q.Le 0 (gMz (MmR a b T1) * invSucc 1) :=
    Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _)
  have hlow := low_chain hq hg0 h1 h2 hE
  -- the model at `s`
  have hm := zm_G (T1 + 6 + 2) T1 hz.hu hz.hS hz.hk hz.hσ hz.hs hz.hS
  have hfin := norm_lower_of_close hlow (R.le_of_eqv_of_le (norm_sub_comm _ _) hm)
  refine R.le_trans (R.ofQ_le (qfin_lam (lam_double (MmR a b T1) (Cbd 34 + 1)) hel)) (R.le_trans (R.le_of_eqv ?_) hfin)
  exact RE.eqv [] (e1 := .const (gMz (MmR a b T1) * invSucc 1 * invSucc (2 * (Cbd 34 + 1)) +
      -invSucc (bpA (T1 + 6 + 2) (T1 + 6) - 1)))
    (e2 := .add (.const (gMz (MmR a b T1) * invSucc 1 * invSucc (2 * (Cbd 34 + 1))))
      (.neg (.const (invSucc (bpA (T1 + 6 + 2) (T1 + 6) - 1))))) fun _ => Q.eqv_refl _

end Cx


end TDLean.Constructive
