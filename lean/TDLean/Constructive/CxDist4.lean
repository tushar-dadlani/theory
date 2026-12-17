/-
  TDLean.Constructive.CxDist4 -- **(Dist-t): the distribution relation of the Gaussian class sums at
  fixed `y`**, choice-free.

  Setting (`docs/c13_scoping.md` §3.3): `p = q + 1 = a₀² + b₀²` with `π = a₀ + b₀ i`, `a₀ ≠ 0`, `u a₀ + w b₀ = 1`;
  `M = P + 1 = 4p`, `d = 2p`, `g = (2+2i)p`, `g′ = (2+2i)π`; `Cx.ClsG P d b₁ b₂ (y) = Σ_{α ≡ b₁+b₂i (g)} e^{−π|α|²y}/ᾱ`.
  Labels are naturals given by their residues mod `M`: `B₁ c ≡ β₁ + 2c(a₀−b₀)`, `B₂ c ≡ β₂ + 2c(a₀+b₀)`
  (`β + g′c`), and `R₁ ≡ a₀β₁ + b₀β₂`, `R₂ ≡ a₀β₂ − b₀β₁` (`π̄β`).

  * **`Cx.dist_t`** (Dist-t):

        Σ_{c<p} ClsG(β + g′c)(y) = π · ClsG(π̄β)(y/p).

  Proof: both sides as lattice sums with indicator weights (`Cx.ClsG_lat`, `Cx.gS_ifc`); the left side by finite
  linearity and the coset count (`Cx.coset_count`) becomes `Σ_α [π̄(α−β) ∈ gℤ[i]] e^{−π|α|²y}/ᾱ`; the right side,
  after inserting `[π̄ ∣ v]` (`Cx.dvI_absorb`), is reindexed by `v = π̄α` (`Cx.rot_sum`), and
  `π e^{−π|π̄α|²y/p}/conj(π̄α) = e^{−π|α|²y}/ᾱ` (`Cx.wgt_pi`).

  * **`Cx.dist_lim`** (Dist): `Σ_{c<p} LgG(β + g′c) = π · LgG(π̄β)`, from `Cx.dist_t` at `y = 1/(T+1)` and
    `y/p`, the uniform modulus `Cx.clsG_lim_unif` and `|π| ≤ cxM π`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDist3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `ClsG` as a lattice sum -/

/-- The summand of `ClsG`. -/
abbrev gSG (P d b1 b2 : Nat) (y : R) (a b : Int) : Cx :=
  cgS P (b1 % (P + 1)) (b2 % (P + 1)) y a b + cgS P ((b1 + d) % (P + 1)) ((b2 + d) % (P + 1)) y a b

theorem gS_dom_alg (A B : Nat) (r s : R) :
    R.Eqv ((R.ofQ (mq A) * r) * (R.ofQ (mq B) * s) + (R.ofQ (mq A) * r) * (R.ofQ (mq B) * s))
      ((R.ofQ (mq (2 * A)) * r) * (R.ofQ (mq B) * s)) :=
  RE.eqv [r, s] (e1 := .add (.mul (.mul (.const (mq A)) (.var 0)) (.mul (.const (mq B)) (.var 1)))
      (.mul (.mul (.const (mq A)) (.var 0)) (.mul (.const (mq B)) (.var 1))))
    (e2 := .mul (.mul (.const (mq (2 * A))) (.var 0)) (.mul (.const (mq B)) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = x0; generalize v 1 = x1; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem gS_dom {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) (P d b1 b2 : Nat) (a b : Int) :
    R.Le (norm (gSG P d b1 b2 y a b))
      ((R.ofQ (mq (2 * (2 * (latKP L + 1)))) * bRp 0 (zi a)) * (R.ofQ (mq (latKP L + 1)) * bRp 0 (zi b))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (cgS_dom hy P _ _ a b) (cgS_dom hy P _ _ a b))
    (R.le_of_eqv (gS_dom_alg _ _ _ _)))

/-- **`ClsG` as one lattice sum.** -/
theorem ClsG_lat (P d b1 b2 : Nat) {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) :
    Eqv (ClsG P d b1 b2 hy)
      (bzs (fun a => bzs (fun b => gSG P d b1 b2 y a b) (pd_row (gS_dom hy P d b1 b2) a)) (pd_R (gS_dom hy P d b1 b2))) := by
  have hX := pd_R (cgS_dom hy P (b1 % (P + 1)) (b2 % (P + 1)))
  have hY := pd_R (cgS_dom hy P ((b1 + d) % (P + 1)) ((b2 + d) % (P + 1)))
  have inner : ∀ a, Eqv (bzs (fun b => gSG P d b1 b2 y a b) (pd_row (gS_dom hy P d b1 b2) a))
      (bzs _ (pd_row (cgS_dom hy P (b1 % (P + 1)) (b2 % (P + 1))) a) +
        bzs _ (pd_row (cgS_dom hy P ((b1 + d) % (P + 1)) ((b2 + d) % (P + 1))) a)) := fun a =>
    bzs_add (pd_row (cgS_dom hy P _ _) a) (pd_row (cgS_dom hy P _ _) a) (pd_row (gS_dom hy P d b1 b2) a)
  have hXY := zd_add hX hY
  have c1 := bzs_congr (pd_R (gS_dom hy P d b1 b2)) hXY inner
  have c2 := bzs_add hX hY hXY
  have fin := eqv_trans c1 c2
  exact eqv_symm fin

/-! ## The summand in indicator form -/

theorem ifc2_alg (X Y T : Cx) : Eqv (X * (Y * T)) ((X * Y) * T) := eqv_symm (mul_assoc _ _ _)

theorem add_mul_alg (X Y T : Cx) : Eqv (X * T + Y * T) ((X + Y) * T) :=
  CE.eqv [X, Y, T] (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.add (.var 0) (.var 1)) (.var 2)) (fun v => by cering) (fun v => by cering)

section Lab

variable {q P : Nat} (hP : P + 1 = 4 * (q + 1))

include hP in
theorem hM4 : (P : Int) + 1 = 4 * ((q + 1 : Nat) : Int) := by omega

include hP in
/-- **The `ClsG` summand**: `[α ∈ β + gℤ[i]] e^{−π|α|²y}/ᾱ`. -/
theorem gS_ifc (b1 b2 : Nat) (y : R) (a b : Int) :
    Eqv (gSG P (2 * (q + 1)) b1 b2 y a b) (ifc (cGc ((P : Int) + 1) (a - b1) (b - b2)) * cgT y a b) := by
  have e1 : Eqv (cgS P (b1 % (P + 1)) (b2 % (P + 1)) y a b)
      (ifc (a % ((P : Int) + 1) = (b1 : Int) % ((P : Int) + 1) ∧ b % ((P : Int) + 1) = (b2 : Int) % ((P : Int) + 1)) *
        cgT y a b) :=
    eqv_trans (mul_respects (icl_ifc P b1 a) (mul_respects (icl_ifc P b2 b) (eqv_refl _)))
      (eqv_trans (ifc2_alg _ _ _) (mul_respects ifc_and (eqv_refl _)))
  have e2 : Eqv (cgS P ((b1 + 2 * (q + 1)) % (P + 1)) ((b2 + 2 * (q + 1)) % (P + 1)) y a b)
      (ifc (a % ((P : Int) + 1) = ((b1 + 2 * (q + 1) : Nat) : Int) % ((P : Int) + 1) ∧
        b % ((P : Int) + 1) = ((b2 + 2 * (q + 1) : Nat) : Int) % ((P : Int) + 1)) * cgT y a b) :=
    eqv_trans (mul_respects (icl_ifc P _ a) (mul_respects (icl_ifc P _ b) (eqv_refl _)))
      (eqv_trans (ifc2_alg _ _ _) (mul_respects ifc_and (eqv_refl _)))
  have hM := hM4 hP
  have h1 : (1 : Int) ≤ ((q + 1 : Nat) : Int) := by omega
  have cA : (a % ((P : Int) + 1) = (b1 : Int) % ((P : Int) + 1) ∧ b % ((P : Int) + 1) = (b2 : Int) % ((P : Int) + 1)) ↔
      (4 * ((q + 1 : Nat) : Int) ∣ a - b1 ∧ 4 * ((q + 1 : Nat) : Int) ∣ b - b2) := by
    rw [emod_eq_iff_dvd, emod_eq_iff_dvd, hM]
  have cB : (a % ((P : Int) + 1) = ((b1 + 2 * (q + 1) : Nat) : Int) % ((P : Int) + 1) ∧
      b % ((P : Int) + 1) = ((b2 + 2 * (q + 1) : Nat) : Int) % ((P : Int) + 1)) ↔
      (4 * ((q + 1 : Nat) : Int) ∣ (a - b1) - 2 * ((q + 1 : Nat) : Int) ∧
        4 * ((q + 1 : Nat) : Int) ∣ (b - b2) - 2 * ((q + 1 : Nat) : Int)) := by
    rw [emod_eq_iff_dvd, emod_eq_iff_dvd, hM]
    have x1 : a - ((b1 + 2 * (q + 1) : Nat) : Int) = (a - b1) - 2 * ((q + 1 : Nat) : Int) := by push_cast; iring
    have x2 : b - ((b2 + 2 * (q + 1) : Nat) : Int) = (b - b2) - 2 * ((q + 1 : Nat) : Int) := by push_cast; iring
    rw [x1, x2]
  have hx : ¬((a % ((P : Int) + 1) = (b1 : Int) % ((P : Int) + 1) ∧ b % ((P : Int) + 1) = (b2 : Int) % ((P : Int) + 1)) ∧
      (a % ((P : Int) + 1) = ((b1 + 2 * (q + 1) : Nat) : Int) % ((P : Int) + 1) ∧
        b % ((P : Int) + 1) = ((b2 + 2 * (q + 1) : Nat) : Int) % ((P : Int) + 1))) := fun h =>
    coset_excl h1 (a - b1) (b - b2) ⟨cA.1 h.1, cB.1 h.2⟩
  have hiff : ((a % ((P : Int) + 1) = (b1 : Int) % ((P : Int) + 1) ∧ b % ((P : Int) + 1) = (b2 : Int) % ((P : Int) + 1)) ∨
      (a % ((P : Int) + 1) = ((b1 + 2 * (q + 1) : Nat) : Int) % ((P : Int) + 1) ∧
        b % ((P : Int) + 1) = ((b2 + 2 * (q + 1) : Nat) : Int) % ((P : Int) + 1))) ↔
      cGc ((P : Int) + 1) (a - b1) (b - b2) := by
    rw [cA, cB, hM]; exact coset_iff h1 (a - b1) (b - b2)
  exact eqv_trans (add_respects e1 e2) (eqv_trans (add_mul_alg _ _ _)
    (mul_respects (eqv_trans (ifc_add hx) (ifc_congr hiff)) (eqv_refl _)))

theorem dvd_iff_of_dvd_sub {m X Y : Int} (h : m ∣ X - Y) : m ∣ X ↔ m ∣ Y :=
  ⟨fun hX => by have := Int.dvd_sub hX h; rwa [show X - (X - Y) = Y by iring] at this,
   fun hY => by have := Int.dvd_add hY h; rwa [show Y + (X - Y) = X by iring] at this⟩

variable {a0 b0 : Int} {β1 β2 : Int}

include hP in
/-- The label congruence `β + g′c`. -/
theorem lab_iff {B1 B2 c : Nat} (hB1 : ((B1 : Nat) : Int) % ((P : Int) + 1) = (β1 + 2 * (c : Int) * (a0 - b0)) % ((P : Int) + 1))
    (hB2 : ((B2 : Nat) : Int) % ((P : Int) + 1) = (β2 + 2 * (c : Int) * (a0 + b0)) % ((P : Int) + 1)) (a b : Int) :
    cGc ((P : Int) + 1) (a - B1) (b - B2) ↔ Cc (q + 1) a0 b0 ((a - β1) + (b - β2)) ((b - β2) - (a - β1)) c := by
  have hM := hM4 hP
  rw [hM] at hB1 hB2
  rw [emod_eq_iff_dvd] at hB1 hB2
  unfold cGc Cc
  rw [hM, emz_iff, emz_iff, emz_iff, emz_iff]
  have d1 : 4 * ((q + 1 : Nat) : Int) ∣ (a - B1 + (b - B2)) - ((a - β1) + (b - β2) - 4 * (c : Int) * a0) := by
    have e : (a - B1 + (b - B2)) - ((a - β1) + (b - β2) - 4 * (c : Int) * a0) =
        -((B1 : Int) - (β1 + 2 * (c : Int) * (a0 - b0))) - ((B2 : Int) - (β2 + 2 * (c : Int) * (a0 + b0))) := by iring
    rw [e]; exact Int.dvd_sub (Int.dvd_neg.2 hB1) hB2
  have d2 : 4 * ((q + 1 : Nat) : Int) ∣ (b - B2 - (a - B1)) - ((b - β2) - (a - β1) - 4 * (c : Int) * b0) := by
    have e : (b - B2 - (a - B1)) - ((b - β2) - (a - β1) - 4 * (c : Int) * b0) =
        ((B1 : Int) - (β1 + 2 * (c : Int) * (a0 - b0))) - ((B2 : Int) - (β2 + 2 * (c : Int) * (a0 + b0))) := by iring
    rw [e]; exact Int.dvd_sub hB1 hB2
  rw [dvd_iff_of_dvd_sub d1, dvd_iff_of_dvd_sub d2]

include hP in
/-- The label congruence `π̄β`. -/
theorem rlab_iff {R1 R2 : Nat} (hR1 : ((R1 : Nat) : Int) % ((P : Int) + 1) = (a0 * β1 + b0 * β2) % ((P : Int) + 1))
    (hR2 : ((R2 : Nat) : Int) % ((P : Int) + 1) = (a0 * β2 - b0 * β1) % ((P : Int) + 1)) (a b : Int) :
    cGc ((P : Int) + 1) (a0 * a + b0 * b - R1) (a0 * b - b0 * a - R2) ↔
      Qc (q + 1) a0 b0 ((a - β1) + (b - β2)) ((b - β2) - (a - β1)) := by
  have hM := hM4 hP
  rw [hM] at hR1 hR2
  rw [emod_eq_iff_dvd] at hR1 hR2
  unfold cGc Qc
  rw [hM, emz_iff, emz_iff, emz_iff, emz_iff]
  have d1 : 4 * ((q + 1 : Nat) : Int) ∣ (a0 * a + b0 * b - R1 + (a0 * b - b0 * a - R2)) -
      (a0 * ((a - β1) + (b - β2)) + b0 * ((b - β2) - (a - β1))) := by
    have e : (a0 * a + b0 * b - R1 + (a0 * b - b0 * a - R2)) - (a0 * ((a - β1) + (b - β2)) + b0 * ((b - β2) - (a - β1))) =
        -((R1 : Int) - (a0 * β1 + b0 * β2)) - ((R2 : Int) - (a0 * β2 - b0 * β1)) := by iring
    rw [e]; exact Int.dvd_sub (Int.dvd_neg.2 hR1) hR2
  have d2 : 4 * ((q + 1 : Nat) : Int) ∣ (a0 * b - b0 * a - R2 - (a0 * a + b0 * b - R1)) -
      (a0 * ((b - β2) - (a - β1)) - b0 * ((a - β1) + (b - β2))) := by
    have e : (a0 * b - b0 * a - R2 - (a0 * a + b0 * b - R1)) - (a0 * ((b - β2) - (a - β1)) - b0 * ((a - β1) + (b - β2))) =
        ((R1 : Int) - (a0 * β1 + b0 * β2)) - ((R2 : Int) - (a0 * β2 - b0 * β1)) := by iring
    rw [e]; exact Int.dvd_sub hR1 hR2
  rw [dvd_iff_of_dvd_sub d1, dvd_iff_of_dvd_sub d2]

variable {R1 R2 : Nat}

include hP in
/-- **Inserting `[π̄ ∣ v]`**: the class `π̄β + gℤ[i]` lies in `π̄ℤ[i] = {p ∣ a₀v₁ − b₀v₂}`. -/
theorem dvI_absorb (hp : ((q + 1 : Nat) : Int) = a0 * a0 + b0 * b0)
    (hR1 : ((R1 : Nat) : Int) % ((P : Int) + 1) = (a0 * β1 + b0 * β2) % ((P : Int) + 1))
    (hR2 : ((R2 : Nat) : Int) % ((P : Int) + 1) = (a0 * β2 - b0 * β1) % ((P : Int) + 1)) (v1 v2 : Int) (T : Cx) :
    Eqv (dvI ((q + 1 : Nat) : Int) (a0 * v1 - b0 * v2) * (ifc (cGc ((P : Int) + 1) (v1 - R1) (v2 - R2)) * T))
      (ifc (cGc ((P : Int) + 1) (v1 - R1) (v2 - R2)) * T) := by
  by_cases h : cGc ((P : Int) + 1) (v1 - R1) (v2 - R2)
  · have hd : (a0 * v1 - b0 * v2) % ((q + 1 : Nat) : Int) = 0 := by
      have hM := hM4 hP
      obtain ⟨h1, h2⟩ := h
      rw [hM, emz_iff] at h1 h2
      obtain ⟨k, hk⟩ := h1
      obtain ⟨l, hl⟩ := h2
      rw [hM, emod_eq_iff_dvd] at hR1 hR2
      obtain ⟨k1, hk1⟩ := hR1
      obtain ⟨k2, hk2⟩ := hR2
      have he1 : v1 - R1 = 2 * ((q + 1 : Nat) : Int) * (k - l) := by
        have : 2 * (v1 - R1) = 2 * (2 * ((q + 1 : Nat) : Int) * (k - l)) := by ilinear_combination hk - hl
        omega
      have he2 : v2 - R2 = 2 * ((q + 1 : Nat) : Int) * (k + l) := by
        have : 2 * (v2 - R2) = 2 * (2 * ((q + 1 : Nat) : Int) * (k + l)) := by ilinear_combination hk + hl
        omega
      rw [emz_iff]
      exact ⟨2 * a0 * (k - l) - 2 * b0 * (k + l) + 4 * a0 * k1 - 4 * b0 * k2 + β1,
        by ilinear_combination a0 * he1 - b0 * he2 + a0 * hk1 - b0 * hk2 - β1 * hp⟩
    exact dvI_pos hd _
  · have z : Eqv (ifc (cGc ((P : Int) + 1) (v1 - R1) (v2 - R2)) * T) (ofR (R.ofQ 0)) :=
      eqv_trans (mul_respects (ifc_neg h) (eqv_refl _)) (zero_mul_eqv T)
    exact eqv_trans (mul_respects (eqv_refl _) z) (eqv_trans (mul_zero_eqv _) (eqv_symm z))

end Lab

/-! ## Weights and Gaussian factors under `α ↦ π̄α` -/

theorem esum_mulc (f : Nat → Cx) (T : Cx) : ∀ n, Eqv (esum (fun c => f c * T) n) (esum f n * T)
  | 0 => eqv_symm (zero_mul_eqv T)
  | n + 1 => eqv_trans (add_respects (esum_mulc f T n) (eqv_refl _)) (add_mul_alg _ _ _)

theorem gq_rs1 (q : Nat) (y : R) (N : Int) :
    Eqv (gq (R.ofQ (invSucc q) * y) (((q + 1 : Nat) : Int) * N)) (gq y N) :=
  ofR_respects' (R.exp_respects (R.neg_respects (RE.eqv [R.pi, y]
    (e1 := .mul (.mul (.var 0) (.const (ofInt (((q + 1 : Nat) : Int) * N)))) (.mul (.const (invSucc q)) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.const (ofInt N))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = x0; generalize v 1 = x1; unfold Q.Eqv ofInt invSucc
      simp only [mul_num, mul_den]; push_cast; iring)))

theorem gq_rs2 (q : Nat) (y : R) (N : Int) :
    Eqv (gq (R.ofQ (invSucc q) * y) N) (gq (R.ofQ (invSucc (q * q + 2 * q)) * y) (((q + 1 : Nat) : Int) * N)) :=
  ofR_respects' (R.exp_respects (R.neg_respects (RE.eqv [R.pi, y]
    (e1 := .mul (.mul (.var 0) (.const (ofInt N))) (.mul (.const (invSucc q)) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.const (ofInt (((q + 1 : Nat) : Int) * N)))) (.mul (.const (invSucc (q * q + 2 * q))) (.var 1)))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x0; generalize v 1 = x1; unfold Q.Eqv ofInt invSucc
      simp only [mul_num, mul_den]; push_cast; iring)))

theorem qw (X Y pz : Int) (hX : X = pz * Y) (hY : 1 ≤ Y) (hp : 1 ≤ pz) :
    Q.Eqv (invSucc (X.toNat - 1) * ofInt pz) (invSucc (Y.toNat - 1)) := by
  have hXp : 1 ≤ X := by
    rw [hX]; have := Int.mul_le_mul_of_nonneg_left hY (show (0 : Int) ≤ pz by omega); omega
  unfold Q.Eqv invSucc ofInt
  simp only [mul_num, mul_den]
  have e1 : ((Y.toNat - 1 + 1 : Nat) : Int) = Y := by omega
  have e2 : ((X.toNat - 1 + 1 : Nat) : Int) = X := by omega
  simp only [Nat.cast_mul, Nat.cast_one, e1, e2]
  rw [hX]; iring

theorem wA_zero : Eqv (wA 0 0) (ofR (R.ofQ 0)) := by
  unfold wA; exact eqv_trans (mul_respects (eqv_refl _) alpha_zero) (mul_zero_eqv _)

theorem oz_lin (a0 b0 x1 x2 : Int) : Eqv (ofZ (a0 * x1 + b0 * x2)) (ofZ a0 * ofZ x1 + ofZ b0 * ofZ x2) :=
  eqv_trans (eqv_symm (ofZ_add _ _)) (add_respects (ofZ_mul _ _) (ofZ_mul _ _))

theorem oz_sub (a0 b0 x1 x2 : Int) : Eqv (ofZ (a0 * x2 - b0 * x1)) (ofZ a0 * ofZ x2 + -(ofZ b0 * ofZ x1)) := by
  rw [Int.sub_eq_add_neg]
  exact eqv_trans (eqv_symm (ofZ_add _ _)) (add_respects (ofZ_mul _ _) (eqv_trans (ofZ_negE _) (neg_respects (ofZ_mul _ _))))

/-- **The weight under `α ↦ π̄α`**: `π · e^{−π|π̄α|²y/p}/conj(π̄α) = e^{−π|α|²y}/ᾱ`. -/
theorem wgt_pi {a0 b0 : Int} {q : Nat} (hp : ((q + 1 : Nat) : Int) = a0 * a0 + b0 * b0) (y : R) (x1 x2 : Int) :
    Eqv ((ofZ a0 + I * ofZ b0) * cgT (R.ofQ (invSucc q) * y) (a0 * x1 + b0 * x2) (a0 * x2 - b0 * x1)) (cgT y x1 x2) := by
  have hAB : (a0 * x1 + b0 * x2) * (a0 * x1 + b0 * x2) + (a0 * x2 - b0 * x1) * (a0 * x2 - b0 * x1) =
      ((q + 1 : Nat) : Int) * (x1 * x1 + x2 * x2) := by rw [hp]; iring
  have gpart : Eqv (gq (R.ofQ (invSucc q) * y) ((a0 * x1 + b0 * x2) * (a0 * x1 + b0 * x2)) *
      gq (R.ofQ (invSucc q) * y) ((a0 * x2 - b0 * x1) * (a0 * x2 - b0 * x1))) (gq y (x1 * x1) * gq y (x2 * x2)) :=
    eqv_trans (gq_mul _ _ _) (eqv_trans (gq_congr _ hAB) (eqv_trans (gq_rs1 q y _) (eqv_symm (gq_mul _ _ _))))
  have wpart : Eqv ((ofZ a0 + I * ofZ b0) * wA (a0 * x1 + b0 * x2) (a0 * x2 - b0 * x1)) (wA x1 x2) := by
    by_cases hN : x1 * x1 + x2 * x2 = 0
    · obtain ⟨e1, e2⟩ := sq_zero_both hN
      subst e1; subst e2
      rw [show a0 * 0 + b0 * 0 = 0 by iring, show a0 * 0 - b0 * 0 = 0 by iring]
      exact eqv_trans (mul_respects (eqv_refl _) wA_zero) (eqv_trans (mul_zero_eqv _) (eqv_symm wA_zero))
    · have hN1 : 1 ≤ x1 * x1 + x2 * x2 := by have := bsq_nn x1; have := bsq_nn x2; omega
      have palpha : Eqv ((ofZ a0 + I * ofZ b0) * (ofZ (a0 * x1 + b0 * x2) + I * ofZ (a0 * x2 - b0 * x1)))
          (ofZ ((q + 1 : Nat) : Int) * (ofZ x1 + I * ofZ x2)) := by
        rw [hp]
        refine eqv_trans (mul_respects (eqv_refl _) (add_respects (oz_lin a0 b0 x1 x2)
          (mul_respects (eqv_refl _) (oz_sub a0 b0 x1 x2)))) (eqv_trans ?_ (mul_respects (eqv_symm
            (eqv_trans (eqv_symm (ofZ_add _ _)) (add_respects (ofZ_mul _ _) (ofZ_mul _ _)))) (eqv_refl _)))
        exact CE.eqv [ofZ a0, ofZ b0, ofZ x1, ofZ x2]
          (e1 := .mul (.add (.var 0) (.mul .ci (.var 1))) (.add (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
            (.mul .ci (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.var 2)))))))
          (e2 := .mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.var 2) (.mul .ci (.var 3))))
          (fun v => by cering) (fun v => by cering)
      have ccoef : Eqv (ofR (R.ofQ (clnq (a0 * x1 + b0 * x2) (a0 * x2 - b0 * x1))) * ofZ ((q + 1 : Nat) : Int))
          (ofR (R.ofQ (clnq x1 x2))) :=
        eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (R.eqv_trans (rq_mul _ _) (R.ofQ_eqv
          (qw _ _ _ hAB hN1 (by omega)))))
      unfold wA
      exact eqv_trans (comm3 _ _ _) (eqv_trans (mul_respects (eqv_refl _) palpha)
        (eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects ccoef (eqv_refl _))))
  unfold cgT
  exact eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects wpart gpart)

/-- The function reindexed by `Cx.rot_sum`: `[v ∈ π̄β + gℤ[i]] e^{−π|v|²y/p}/v̄`. -/
abbrev FvD (P q R1 R2 : Nat) (y : R) (v1 v2 : Int) : Cx :=
  ifc (cGc ((P : Int) + 1) (v1 - R1) (v2 - R2)) * cgT (R.ofQ (invSucc q) * y) v1 v2

theorem FvD_bd (P q R1 R2 : Nat) (y : R) (v1 v2 : Int) (_h : v1 * v1 + v2 * v2 ≠ 0) :
    R.Le (norm (FvD P q R1 R2 y v1 v2))
      (R.ofQ (mq 2) * norm (gq (R.ofQ (invSucc (q * q + 2 * q)) * y) (((q + 1 : Nat) : Int) * (v1 * v1 + v2 * v2)))) :=
  R.le_trans (ifc_mul_le _ _) (R.le_trans (norm_mul_le_of (wA_le v1 v2)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_of_eqv (norm_respects (eqv_trans (gq_mul _ _ _) (gq_rs2 q y _))))))

theorem FvD_zero (P q R1 R2 : Nat) (y : R) : Eqv (FvD P q R1 R2 y 0 0) (ofR (R.ofQ 0)) := by
  have z : Eqv (cgT (R.ofQ (invSucc q) * y) 0 0) (ofR (R.ofQ 0)) := by
    unfold cgT; exact eqv_trans (mul_respects wA_zero (eqv_refl _)) (zero_mul_eqv _)
  exact eqv_trans (mul_respects (eqv_refl _) z) (mul_zero_eqv _)

theorem hs_lb (q : Nat) {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) :
    R.Le (R.ofQ (invSucc ((q * q + 2 * q + 1) * L + (q * q + 2 * q)))) (R.ofQ (invSucc (q * q + 2 * q)) * y) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc ((q * q + 2 * q + 1) * L + (q * q + 2 * q))))
    (e2 := .mul (.const (invSucc (q * q + 2 * q))) (.const (invSucc L))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring))
    (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hy)


/-! ## (Dist-t) -/

section DistT

variable {q P : Nat} (hP : P + 1 = 4 * (q + 1)) {a0 b0 u w : Int}
  (hp : ((q + 1 : Nat) : Int) = a0 * a0 + b0 * b0) (ha0 : a0 ≠ 0) (hbez : u * a0 + w * b0 = 1)
  {β1 β2 : Int} (B1 B2 : Nat → Nat)
  (hB1 : ∀ c : Nat, ((B1 c : Nat) : Int) % ((P : Int) + 1) = (β1 + 2 * (c : Int) * (a0 - b0)) % ((P : Int) + 1))
  (hB2 : ∀ c : Nat, ((B2 c : Nat) : Int) % ((P : Int) + 1) = (β2 + 2 * (c : Int) * (a0 + b0)) % ((P : Int) + 1))
  {R1 R2 : Nat} (hR1 : ((R1 : Nat) : Int) % ((P : Int) + 1) = (a0 * β1 + b0 * β2) % ((P : Int) + 1))
  (hR2 : ((R2 : Nat) : Int) % ((P : Int) + 1) = (a0 * β2 - b0 * β1) % ((P : Int) + 1))

include hP hp hbez hB1 hB2 hR1 hR2 in
/-- **The left side, pointwise**: `Σ_{c<p} [α ∈ β + g′c + gℤ[i]] = [π̄α ∈ π̄β + gℤ[i]]`. -/
theorem lhs_pt (y : R) (a b : Int) :
    Eqv (esum (fun c => gSG P (2 * (q + 1)) (B1 c) (B2 c) y a b) (q + 1))
      (ifc (cGc ((P : Int) + 1) (a0 * a + b0 * b - R1) (a0 * b - b0 * a - R2)) * cgT y a b) := by
  have e1 : Eqv (esum (fun c => gSG P (2 * (q + 1)) (B1 c) (B2 c) y a b) (q + 1))
      (esum (fun c => ifc (Cc (q + 1) a0 b0 ((a - β1) + (b - β2)) ((b - β2) - (a - β1)) c) * cgT y a b) (q + 1)) :=
    esum_respects' fun c _ => eqv_trans (gS_ifc hP (B1 c) (B2 c) y a b)
      (mul_respects (ifc_congr (lab_iff hP (hB1 c) (hB2 c) a b)) (eqv_refl _))
  have e2 := esum_mulc (fun c => ifc (Cc (q + 1) a0 b0 ((a - β1) + (b - β2)) ((b - β2) - (a - β1)) c)) (cgT y a b) (q + 1)
  have e3 := mul_respects (coset_count hp hbez (by omega : 1 ≤ q + 1) ((a - β1) + (b - β2)) ((b - β2) - (a - β1)))
    (eqv_refl (cgT y a b))
  have e4 := mul_respects (ifc_congr (rlab_iff hP hR1 hR2 a b).symm) (eqv_refl (cgT y a b))
  exact eqv_trans e1 (eqv_trans e2 (eqv_trans e3 e4))

include hP hp ha0 hbez hB1 hB2 hR1 hR2 in
/-- **(Dist-t)**: `Σ_{c<p} ClsG(β + g′c)(y) = π · ClsG(π̄β)(y/p)`. -/
theorem dist_t {L L' : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y)
    (hy' : R.Le (R.ofQ (invSucc L')) (R.ofQ (invSucc q) * y)) :
    Eqv (esum (fun c => ClsG P (2 * (q + 1)) (B1 c) (B2 c) hy) (q + 1))
      ((ofZ a0 + I * ofZ b0) * ClsG P (2 * (q + 1)) R1 R2 hy') := by
  -- the common lattice sum `Σ_α [π̄α ∈ π̄β + gℤ[i]] e^{−π|α|²y}/ᾱ`
  have dX : ∀ a b, R.Le (norm (ifc (cGc ((P : Int) + 1) (a0 * a + b0 * b - R1) (a0 * b - b0 * a - R2)) * cgT y a b))
      ((R.ofQ (mq (2 * (latKP L + 1))) * bRp 0 (zi a)) * (R.ofQ (mq (latKP L + 1)) * bRp 0 (zi b))) := fun a b =>
    R.le_trans (ifc_mul_le _ _) (cgT_dom hy a b)
  -- the left side
  have L1 : Eqv (esum (fun c => ClsG P (2 * (q + 1)) (B1 c) (B2 c) hy) (q + 1))
      (esum (fun c => bzs (fun a => bzs (fun b => gSG P (2 * (q + 1)) (B1 c) (B2 c) y a b)
        (pd_row (gS_dom hy P (2 * (q + 1)) (B1 c) (B2 c)) a)) (pd_R (gS_dom hy P (2 * (q + 1)) (B1 c) (B2 c)))) (q + 1)) :=
    esum_respects' fun c _ => ClsG_lat P _ (B1 c) (B2 c) hy
  have inner : ∀ a, Eqv (esum (fun c => bzs (fun b => gSG P (2 * (q + 1)) (B1 c) (B2 c) y a b)
      (pd_row (gS_dom hy P (2 * (q + 1)) (B1 c) (B2 c)) a)) (q + 1)) (bzs _ (pd_row dX a)) := fun a => by
    have hS2 : BZD (fun b => esum (fun c => gSG P (2 * (q + 1)) (B1 c) (B2 c) y a b) (q + 1)) _ _ :=
      zd_of_eqv (pd_row dX a) fun b => lhs_pt hP hp hbez B1 B2 hB1 hB2 hR1 hR2 y a b
    have s1 := bzs_esum (g := fun c b => gSG P (2 * (q + 1)) (B1 c) (B2 c) y a b)
      (fun c => pd_row (gS_dom hy P (2 * (q + 1)) (B1 c) (B2 c)) a) (q + 1) hS2
    have s2 := bzs_congr hS2 (pd_row dX a) fun b => lhs_pt hP hp hbez B1 B2 hB1 hB2 hR1 hR2 y a b
    have fin := eqv_trans s1 s2
    exact fin
  have hS1 : BZD (fun a => esum (fun c => bzs (fun b => gSG P (2 * (q + 1)) (B1 c) (B2 c) y a b)
      (pd_row (gS_dom hy P (2 * (q + 1)) (B1 c) (B2 c)) a)) (q + 1)) _ _ := zd_of_eqv (pd_R dX) inner
  have L2 := bzs_esum (g := fun c a => bzs (fun b => gSG P (2 * (q + 1)) (B1 c) (B2 c) y a b)
    (pd_row (gS_dom hy P (2 * (q + 1)) (B1 c) (B2 c)) a)) (fun c => pd_R (gS_dom hy P (2 * (q + 1)) (B1 c) (B2 c)))
    (q + 1) hS1
  have L3 := bzs_congr hS1 (pd_R dX) inner
  -- the right side
  have hs := hs_lb q hy
  have hF := fun v1 v2 h => FvD_bd P q R1 R2 y v1 v2 h
  have d1 := pdg hs (rgb1 hp ha0 (FvD P q R1 R2 y) hF (FvD_zero P q R1 R2 y))
  have d4 := pdg hs (rgb4 hp ha0 (FvD P q R1 R2 y) hF (FvD_zero P q R1 R2 y))
  have Rr1 := ClsG_lat P (2 * (q + 1)) R1 R2 hy'
  have pt4 : ∀ v1 v2, Eqv (gSG P (2 * (q + 1)) R1 R2 (R.ofQ (invSucc q) * y) v1 v2)
      (rT4 a0 b0 ((q + 1 : Nat) : Int) (FvD P q R1 R2 y) v1 v2) := fun v1 v2 =>
    eqv_trans (gS_ifc hP R1 R2 _ v1 v2) (eqv_symm (dvI_absorb hP hp hR1 hR2 v1 v2 _))
  have Rr2 : Eqv (bzs _ (pd_R (gS_dom hy' P (2 * (q + 1)) R1 R2))) (bzs _ (pd_R d4)) :=
    bzs_congr _ _ fun v1 => bzs_congr _ _ fun v2 => pt4 v1 v2
  have hr1 : ∀ x1, BZD (fun x2 => FvD P q R1 R2 y (a0 * x1 + b0 * x2) (a0 * x2 - b0 * x1)) _ _ := fun x1 =>
    zd_of_eqv (pd_row d1 x1) fun _ => eqv_refl _
  have hR1' : BZD (fun x1 => bzs _ (hr1 x1)) _ _ :=
    zd_of_eqv (pd_R d1) fun x1 => bzs_congr _ _ fun _ => eqv_refl _
  have hr4 : ∀ v1, BZD (fun v2 => dvI ((q + 1 : Nat) : Int) (a0 * v1 - b0 * v2) * FvD P q R1 R2 y v1 v2) _ _ :=
    fun v1 => zd_of_eqv (pd_row d4 v1) fun _ => eqv_refl _
  have hR4 : BZD (fun v1 => bzs _ (hr4 v1)) _ _ :=
    zd_of_eqv (pd_R d4) fun v1 => bzs_congr _ _ fun _ => eqv_refl _
  have rot := rot_sum hp ha0 hbez (FvD P q R1 R2 y) hF (FvD_zero P q R1 R2 y) hs hr1 hR1' hr4 hR4
  have c4 : Eqv (bzs _ hR4) (bzs _ (pd_R d4)) := bzs_congr _ _ fun v1 => bzs_congr _ _ fun _ => eqv_refl _
  -- the factor `π`
  have innerπ : ∀ x1, Eqv ((ofZ a0 + I * ofZ b0) * bzs _ (hr1 x1)) (bzs _ (pd_row dX x1)) := fun x1 => by
    have s1 := bzs_cmul (ofZ a0 + I * ofZ b0) (hr1 x1) (zd_cmul (ofZ a0 + I * ofZ b0) (hr1 x1))
    have s2 := bzs_congr (zd_cmul (ofZ a0 + I * ofZ b0) (hr1 x1)) (pd_row dX x1) fun x2 =>
      eqv_trans (comm3 _ _ _) (mul_respects (eqv_refl _) (wgt_pi hp y x1 x2))
    have fin := eqv_trans (eqv_symm s1) s2
    exact fin
  have πout : Eqv ((ofZ a0 + I * ofZ b0) * bzs _ hR1') (bzs _ (pd_R dX)) := by
    have s1 := bzs_cmul (ofZ a0 + I * ofZ b0) hR1' (zd_cmul (ofZ a0 + I * ofZ b0) hR1')
    have s2 := bzs_congr (zd_cmul (ofZ a0 + I * ofZ b0) hR1') (pd_R dX) innerπ
    have fin := eqv_trans (eqv_symm s1) s2
    exact fin
  have RHS : Eqv ((ofZ a0 + I * ofZ b0) * ClsG P (2 * (q + 1)) R1 R2 hy') (bzs _ (pd_R dX)) :=
    eqv_trans (mul_respects (eqv_refl _) (eqv_trans Rr1 (eqv_trans Rr2 (eqv_trans (eqv_symm c4) (eqv_symm rot)))))
      πout
  have fin := eqv_trans L1 (eqv_trans L2 (eqv_trans L3 (eqv_symm RHS)))
  exact fin

end DistT

/-! ## (Dist): the limit form -/

theorem esum_close_alg (n : Nat) (X : R) :
    R.Eqv (R.ofQ (mq n) * X + X) (R.ofQ (mq (n + 1)) * X) :=
  RE.eqv [X] (e1 := .add (.mul (.const (mq n)) (.var 0)) (.var 0)) (e2 := .mul (.const (mq (n + 1))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x0; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem esum_close (f g : Nat → Cx) (X : R) (hX : R.Le (R.ofQ 0) X) :
    ∀ n, (∀ c, c < n → R.Le (norm (f c + -g c)) X) → R.Le (norm (esum f n + -esum g n)) (R.ofQ (mq n) * X)
  | 0, _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (CE.eqv [ofR (R.ofQ 0)] (e1 := .add (.var 0) (.neg (.var 0)))
      (e2 := .const 0) (fun v => by cering) (fun v => by cering))))
      (R.le_of_eqv_of_le (R.eqv_symm (RE.eqv [X] (e1 := .mul (.const (mq 0)) (.var 0)) (e2 := .const 0) fun v => by
        simp only [RE.ev]; generalize v 0 = x0; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast
        have hn : num 0 = 0 := rfl
        rw [hn]; simp only [Int.zero_mul]))
        (R.le_refl _))
  | n + 1, h => by
    have ih := esum_close f g X hX n fun c hc => h c (by omega)
    have hn := h n (by omega)
    exact R.le_of_eqv_of_le (norm_respects (addsub_alg8 _ _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add ih hn) (R.le_of_eqv (esum_close_alg n X))))

/-- Uniform modulus for finitely many class limits. -/
theorem clsG_lim_unif (P d : Nat) (B1 B2 : Nat → Nat) (e : Nat) :
    ∀ n, ∃ T : Nat, ∀ c, c < n → ∀ (y : R) (k : Nat) (hy : R.Le (R.ofQ (invSucc k)) y), R.Le y (R.ofQ (invSucc T)) →
      R.Le (norm (ClsG P d (B1 c) (B2 c) hy + -LgG P d (B1 c) (B2 c))) (R.ofQ (invSucc e))
  | 0 => ⟨0, fun c hc => absurd hc (Nat.not_lt_zero c)⟩
  | n + 1 => by
    obtain ⟨T1, h1⟩ := clsG_lim_unif P d B1 B2 e n
    obtain ⟨T2, h2⟩ := clsG_lim P d (B1 n) (B2 n) e
    refine ⟨T1 + T2, fun c hc y k hy hT => ?_⟩
    by_cases hcn : c < n
    · exact h1 c hcn y k hy (R.le_trans hT (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
    · have hc' : c = n := by omega
      subst hc'
      exact h2 y k hy (R.le_trans hT (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))

theorem qfin (N i : Nat) : Q.Le (mq N * invSucc (N * (i + 1))) (0 + invSucc i) := by
  unfold Q.Le mq ofInt invSucc
  simp only [add_num, add_den, mul_num, mul_den]
  push_cast
  have hn : num 0 = 0 := rfl
  have hd : ((den 0 : Nat) : Int) = 1 := rfl
  rw [hn, hd]
  simp only [Int.one_mul, Int.mul_one, Int.zero_mul, Int.zero_add]
  exact Int.le_add_of_nonneg_right (by decide)

theorem lim_fin_alg (A B : Nat) (x : Q) :
    R.Eqv (R.ofQ (mq A) * R.ofQ x + R.ofQ (mq B) * R.ofQ x) (R.ofQ (mq (A + B) * x)) :=
  RE.eqv [] (e1 := .add (.mul (.const (mq A)) (.const x)) (.mul (.const (mq B)) (.const x)))
    (e2 := .const (mq (A + B) * x)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem lim_split_alg (A π C G : Cx) : Eqv (A + -(π * G)) ((A + -(π * C)) + π * (C + -G)) :=
  CE.eqv [A, π, C, G] (e1 := .add (.var 0) (.neg (.mul (.var 1) (.var 3))))
    (e2 := .add (.add (.var 0) (.neg (.mul (.var 1) (.var 2)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 3)))))
    (fun v => by cering) (fun v => by cering)

theorem y_pair (q T : Nat) :
    R.Le (R.ofQ (invSucc (q * T + q + T))) (R.ofQ (invSucc q) * R.ofQ (invSucc T)) :=
  R.le_of_eqv (R.eqv_symm (R.eqv_trans (rq_mul _ _) (R.ofQ_eqv (by
    unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring))))

theorem y_le (q T : Nat) : R.Le (R.ofQ (invSucc q) * R.ofQ (invSucc T)) (R.ofQ (invSucc T)) :=
  R.le_trans (R.le_of_eqv (rq_mul _ _)) (R.ofQ_le (by
    unfold Q.Le invSucc; simp only [mul_num, mul_den]; push_cast
    have : (0 : Int) ≤ (q : Int) * ((T : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
    have e : ((q : Int) + 1) * ((T : Int) + 1) = (q : Int) * ((T : Int) + 1) + ((T : Int) + 1) := by iring
    rw [Int.one_mul, Int.one_mul, e]
    generalize (q : Int) * ((T : Int) + 1) = Z at this ⊢
    omega))

section DistL

variable {q P : Nat} (hP : P + 1 = 4 * (q + 1)) {a0 b0 u w : Int}
  (hp : ((q + 1 : Nat) : Int) = a0 * a0 + b0 * b0) (ha0 : a0 ≠ 0) (hbez : u * a0 + w * b0 = 1)
  {β1 β2 : Int} (B1 B2 : Nat → Nat)
  (hB1 : ∀ c : Nat, ((B1 c : Nat) : Int) % ((P : Int) + 1) = (β1 + 2 * (c : Int) * (a0 - b0)) % ((P : Int) + 1))
  (hB2 : ∀ c : Nat, ((B2 c : Nat) : Int) % ((P : Int) + 1) = (β2 + 2 * (c : Int) * (a0 + b0)) % ((P : Int) + 1))
  {R1 R2 : Nat} (hR1 : ((R1 : Nat) : Int) % ((P : Int) + 1) = (a0 * β1 + b0 * β2) % ((P : Int) + 1))
  (hR2 : ((R2 : Nat) : Int) % ((P : Int) + 1) = (a0 * β2 - b0 * β1) % ((P : Int) + 1))

include hP hp ha0 hbez hB1 hB2 hR1 hR2 in
/-- **(Dist)**: `Σ_{c<p} LgG(β + g′c) = π · LgG(π̄β)` for the class limits. -/
theorem dist_lim :
    Eqv (esum (fun c => LgG P (2 * (q + 1)) (B1 c) (B2 c)) (q + 1))
      ((ofZ a0 + I * ofZ b0) * LgG P (2 * (q + 1)) R1 R2) := by
  apply eqv_of_norm_sub
  apply R.le_of_le_add_all
  intro i
  let E := (q + 1 + cxM (ofZ a0 + I * ofZ b0)) * (i + 1)
  obtain ⟨T1, h1⟩ := clsG_lim_unif P (2 * (q + 1)) B1 B2 E (q + 1)
  obtain ⟨T2, h2⟩ := clsG_lim P (2 * (q + 1)) R1 R2 E
  have hy : R.Le (R.ofQ (invSucc (T1 + T2))) (R.ofQ (invSucc (T1 + T2))) := R.le_refl _
  have hy' := y_pair q (T1 + T2)
  have dt := dist_t hP hp ha0 hbez B1 B2 hB1 hB2 hR1 hR2 hy hy'
  -- the left classes
  have bL : R.Le (norm (esum (fun c => ClsG P (2 * (q + 1)) (B1 c) (B2 c) hy) (q + 1) +
      -esum (fun c => LgG P (2 * (q + 1)) (B1 c) (B2 c)) (q + 1))) (R.ofQ (mq (q + 1)) * R.ofQ (invSucc E)) :=
    esum_close _ _ _ (R.ofQ_le (invSucc_nonneg _)) (q + 1) fun c hc =>
      h1 c hc _ _ hy (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  -- the right class
  have bR : R.Le (norm (ClsG P (2 * (q + 1)) R1 R2 hy' + -LgG P (2 * (q + 1)) R1 R2)) (R.ofQ (invSucc E)) :=
    h2 _ _ hy' (R.le_trans (y_le q _) (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  have bπ : R.Le (norm ((ofZ a0 + I * ofZ b0) * (ClsG P (2 * (q + 1)) R1 R2 hy' + -LgG P (2 * (q + 1)) R1 R2)))
      (R.ofQ (mq (cxM (ofZ a0 + I * ofZ b0))) * R.ofQ (invSucc E)) :=
    R.le_trans (norm_mul_le_of (norm_le_cxM _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) bR)
  have bA : R.Le (norm (esum (fun c => LgG P (2 * (q + 1)) (B1 c) (B2 c)) (q + 1) +
      -((ofZ a0 + I * ofZ b0) * ClsG P (2 * (q + 1)) R1 R2 hy'))) (R.ofQ (mq (q + 1)) * R.ofQ (invSucc E)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm dt))))
      (norm_sub_comm _ _)) bL
  exact R.le_of_eqv_of_le (norm_respects (lim_split_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add bA bπ) (R.le_of_eqv_of_le (lim_fin_alg _ _ _) (R.ofQ_le (qfin _ i)))))

end DistL

end Cx

end TDLean.Constructive

/-! ## Axiom audit -/

/-- info: 'TDLean.Constructive.Cx.wgt_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wgt_pi

/-- info: 'TDLean.Constructive.Cx.lhs_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lhs_pt

/-- info: 'TDLean.Constructive.Cx.dist_t' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dist_t

/-- info: 'TDLean.Constructive.Cx.dist_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dist_lim
