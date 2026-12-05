import TDLean.Millennium.HeckeC3CxBFinal
import TDLean.Constructive.CxLgIsog

/-!
# Route C, heH′ step S4: `eLab(v) = (1+i)/(4p)·(−i)·Hs(z₂ + wB v)` and heH′

`docs/heH_scoping.md` §2 (L1–L5), §5 (S4). For `p = q + 1 ≡ 1 (mod 4)`, a CRT label `v = (x, y)` with lift
`β = b₁ + b₂ i` (`Cx.dlB1`, `Cx.dlB2`), `M = 4p`, `(R₁, R₂) = ((b₁ + b₂) mod M, (b₂ − b₁) mod M)` (the class of
`(1−i)β`) and `ζ′ = (R₁ + R₂ i)/M`:

* **`conj_zeta_heh`**: `conj ζ′ ≈ i·(z₂ + wB v) + (−k₁ + k₂ i)` (`k₁, k₂` the quotients), from `wB_conj`
  (`(2+2i)p·(z₂ + wB v) = b₁ − b₂ i`);
* **`rs_ne_heh`**: `(R₁, R₂) ≠ (0, 0)` (`b₁ ≡ 1 mod 4`);
* **`eLab_Hs`**: `eLab v ≈ (1+i)·((1/M)·(−(i·Hs(z₂ + wB v))))` at **every** label (zero included), any rate:
  `Cx.lgG_isog` (L2), `Cx.LgC_Hs` (L1) at `ζ′`, `Cx.Hs_conj` (L3), `Hs_lat`, `Hs_mulI`;
* **`heHB_of_h2e`**: from `2·eT(0,0) = 1 + i` and an inverse `eh` of `h = id4h`, **heH′** in the form taken by
  `sixteen_dvd_birch_heH` (the constant `cN·(1+i)·(−i)/M` is identified with `viW eh` through the label `v = 0`,
  where `z₂ + wB 0 = z₂`);
* **`heHB`**: heH′ from the global data (`a₀, b₀, r, c`), via `h2e_eT` (sign of `b₀` chosen inside);
* **`sixteen_dvd_birch_uncond`**: **route C closed**: `16 ∣ Re S_p`, `Im S_p = 0` for every prime
  `p ≡ 1 (mod 8)`, from the global data alone (`sixteen_dvd_birch_heH'` with heH′ = `heHB`).

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Cx

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open Q
open TDLean.Millennium.BSD

/-! ## 1. Conjugation of the class point -/

theorem conj_lgm_heh (a b : ℤ) : Cx.Eqv (Cx.conj (Cx.lgm a b)) (Cx.lgm a (-b)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const (ofInt b))) (e2 := .const (ofInt (-b))) fun _ => by qrell⟩

theorem conj_cl_heh (c : Q) (a b : ℤ) :
    Cx.Eqv (Cx.conj (Cx.ofR (R.ofQ c) * Cx.lgm a b)) (Cx.ofR (R.ofQ c) * Cx.lgm a (-b)) :=
  Cx.eqv_trans (Cx.hc_conj_mul _ _) (Cx.mul_respects (Cx.hc_conj_ofR _) (conj_lgm_heh a b))

theorem conj_conj_heh (z : Cx) : Cx.Eqv (Cx.conj (Cx.conj z)) z := ⟨R.eqv_refl _, R.neg_neg_eqv _⟩

/-- `mk (1/(P+1)) · (P + 1) = 1`. -/
theorem mk_invSucc_heh (P : ℕ) : CxQ.mk (Cx.ofR (R.ofQ (invSucc P))) * (((P + 1 : ℕ) : ℤ) : CxQ) = 1 := by
  have h := mk_cq_mul_den (invSucc P)
  change CxQ.mk (Cx.ofR (R.ofQ (invSucc P))) * (((P + 1 : ℕ) : ℤ) : CxQ) = ((1 : ℤ) : CxQ) at h
  rw [h, Int.cast_one]

/-! ## 2. Label arithmetic -/

theorem toNat_emod_heh (a M : ℤ) (hM : 0 < M) : (((a % M).toNat : ℕ) : ℤ) = a % M :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hM))

theorem emod_lt_heh {P : ℕ} (a : ℤ) : ((a % ((P : ℤ) + 1)).toNat) < P + 1 := by
  have h1 := toNat_emod_heh a ((P : ℤ) + 1) (by omega)
  have h2 := Int.emod_lt_of_pos a (show (0 : ℤ) < (P : ℤ) + 1 by omega)
  generalize a % ((P : ℤ) + 1) = t at h1 h2
  omega

theorem emod_cls_heh {P : ℕ} (a : ℤ) :
    (((a % ((P : ℤ) + 1)).toNat : ℕ) : ℤ) % ((P : ℤ) + 1) = a % ((P : ℤ) + 1) := by
  rw [toNat_emod_heh a _ (by omega), Int.emod_emod]

theorem emod_split_heh (a M : ℤ) (hM : 0 < M) : (((a % M).toNat : ℕ) : ℤ) = a - M * (a / M) := by
  rw [toNat_emod_heh a M hM]
  have := Int.emod_add_mul_ediv a M
  linear_combination this

theorem rs_ne_aux {b1 b2 X1 X2 : ℤ} (hb : (4 : ℤ) ∣ b1 - 1) (h1 : b1 + b2 = 4 * X1) (h2 : b2 - b1 = 4 * X2) :
    False := by omega

/-- `(R₁, R₂) ≠ (0, 0)`: `R₁ = R₂ = 0` would give `M ∣ 2b₁`, against `b₁ ≡ 1 (mod 4)`. -/
theorem rs_ne_heh {P : ℕ} {Q : ℤ} (hP : (P : ℤ) + 1 = 4 * Q) {b1 b2 : ℤ} (hb : (4 : ℤ) ∣ b1 - 1) :
    (((b1 + b2) % ((P : ℤ) + 1)).toNat ≠ 0) ∨ (((b2 - b1) % ((P : ℤ) + 1)).toNat ≠ 0) := by
  by_cases h : ((b1 + b2) % ((P : ℤ) + 1)).toNat = 0
  · refine Or.inr fun h' => ?_
    have e1 := emod_split_heh (b1 + b2) ((P : ℤ) + 1) (by omega)
    have e2 := emod_split_heh (b2 - b1) ((P : ℤ) + 1) (by omega)
    rw [h] at e1
    rw [h'] at e2
    rw [hP] at e1 e2
    simp only [Nat.cast_zero] at e1 e2
    exact rs_ne_aux hb (b2 := b2) (X1 := Q * ((b1 + b2) / (4 * Q))) (X2 := Q * ((b2 - b1) / (4 * Q)))
      (by linear_combination -e1) (by linear_combination -e2)
  · exact Or.inl h

/-! ## 3. `eLab = (1+i)/M · (−i) · Hs(z₂ + wB)` -/

/-- The modulus `M = 4p` of `eLab` as `P + 1`. -/
theorem modM_heh (q : ℕ) : (((4 * (q + 1) - 1 : ℕ) : ℤ) + 1) = 4 * ((q : ℤ) + 1) := by omega

theorem modM_nat_heh (q : ℕ) : 4 * (q + 1) - 1 + 1 = 4 * (q + 1) := by omega

theorem b1_mod4_heh {p : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (x y : ℕ) :
    (4 : ℤ) ∣ (Cx.dlB1 p x y : ℤ) - 1 := by
  rw [dlB1_eq (p_pos_of4 hm)]
  exact Cx.lift_mod4 hm _ 1

/-- **`conj ζ′ ≈ i·(z₂ + wB v) + γ`** (in `CxQ`): with `M = P + 1 = 4p`, `R₁ = b₁ + b₂ − M k₁`,
`R₂ = b₂ − b₁ − M k₂`: `(R₁ − R₂ i)/M = i·(z₂ + wB v) − k₁ + k₂ i`. -/
theorem conj_zeta_q {C W b1 b2 R1 R2 k1 k2 pp : CxQ} (hC : C * (4 * pp) = 1)
    (hW : (2 * pp + CxQ.i * (2 * pp)) * W = b1 + -(CxQ.i * b2))
    (h1 : R1 = b1 + b2 - 4 * pp * k1) (h2 : R2 = b2 - b1 - 4 * pp * k2) :
    C * (R1 + CxQ.i * -R2) = CxQ.i * W + (-k1 + CxQ.i * k2) := by
  have hi := CxQ.i_sq
  rw [h1, h2]
  linear_combination (-(C * (1 + CxQ.i))) * hW + (CxQ.i * W - (k1 - CxQ.i * k2)) * hC
    + (2 * pp * C * W + C * b2) * hi

section ELab

variable {q r x y : ℕ} {m : ℤ} (hm : ((q + 1 : ℕ) : ℤ) = 4 * m + 1)

/-- The class `(R₁, R₂)` of `(1−i)β` mod `M`. -/
abbrev R1h (q r x y : ℕ) : ℕ :=
  (((Cx.dlB1 (q + 1) x y : ℤ) + (Cx.dlB2 (q + 1) r x y : ℤ)) % (((4 * (q + 1) - 1 : ℕ) : ℤ) + 1)).toNat
abbrev R2h (q r x y : ℕ) : ℕ :=
  (((Cx.dlB2 (q + 1) r x y : ℤ) - (Cx.dlB1 (q + 1) x y : ℤ)) % (((4 * (q + 1) - 1 : ℕ) : ℤ) + 1)).toNat
/-- `ζ′ = (R₁ + R₂ i)/M`. -/
abbrev zetaH (q r x y : ℕ) : Cx :=
  Cx.ofR (R.ofQ (invSucc (4 * (q + 1) - 1))) * Cx.lgm (R1h q r x y : ℤ) (R2h q r x y : ℤ)
abbrev k1h (q r x y : ℕ) : ℤ :=
  ((Cx.dlB1 (q + 1) x y : ℤ) + (Cx.dlB2 (q + 1) r x y : ℤ)) / (((4 * (q + 1) - 1 : ℕ) : ℤ) + 1)
abbrev k2h (q r x y : ℕ) : ℤ :=
  ((Cx.dlB2 (q + 1) r x y : ℤ) - (Cx.dlB1 (q + 1) x y : ℤ)) / (((4 * (q + 1) - 1 : ℕ) : ℤ) + 1)

include hm in
/-- The base identity in `CxQ`: `mk(conj ζ′) = i·mk(z₂ + wB) − k₁ + k₂ i`. -/
theorem conj_zeta_mk :
    CxQ.mk (Cx.conj (zetaH q r x y))
      = CxQ.i * (CxQ.mk Cx.ellZ2 + CxQ.mk (wB (q + 1) r x y)) + (-(k1h q r x y : CxQ) + CxQ.i * (k2h q r x y : CxQ)) := by
  rw [CxQ.mk_eq_mk (conj_cl_heh _ _ _), mkM, mk_lgm]
  have hC := mk_invSucc_heh (4 * (q + 1) - 1)
  rw [modM_nat_heh q] at hC
  have hW := CxQ.mk_eq_mk (wB_conj hm r x y)
  simp only [mkA, mkM, mkN, mkZ, mk_cI] at hW
  have e1 := emod_split_heh ((Cx.dlB1 (q + 1) x y : ℤ) + (Cx.dlB2 (q + 1) r x y : ℤ))
    (((4 * (q + 1) - 1 : ℕ) : ℤ) + 1) (by omega)
  have e2 := emod_split_heh ((Cx.dlB2 (q + 1) r x y : ℤ) - (Cx.dlB1 (q + 1) x y : ℤ))
    (((4 * (q + 1) - 1 : ℕ) : ℤ) + 1) (by omega)
  rw [modM_heh q] at e1 e2
  have e1' := congrArg (Int.cast : ℤ → CxQ) e1
  have e2' := congrArg (Int.cast : ℤ → CxQ) e2
  unfold R1h R2h k1h k2h
  rw [modM_heh q]
  push_cast at hC hW e1' e2' ⊢
  exact conj_zeta_q (pp := (q : CxQ) + 1) hC hW e1' e2'

include hm in
theorem conj_zeta_heh :
    Cx.Eqv (Cx.conj (zetaH q r x y))
      (Cx.cI * (Cx.ellZ2 + wB (q + 1) r x y) + (Cx.ofZ (-(k1h q r x y)) + Cx.cI * Cx.ofZ (k2h q r x y))) := by
  apply eqv_of_eq
  rw [conj_zeta_mk hm]
  simp only [mkA, mkM, mkZ, mk_cI]
  push_cast; ring

include hm in
theorem conj_zeta_heh' :
    Cx.Eqv (Cx.cI * (Cx.ellZ2 + wB (q + 1) r x y))
      (Cx.conj (zetaH q r x y) + (Cx.ofZ (k1h q r x y) + Cx.cI * Cx.ofZ (-(k2h q r x y)))) := by
  apply eqv_of_eq
  simp only [mkA, mkM, mkZ, mk_cI]
  rw [conj_zeta_mk hm]
  push_cast; ring

include hm in
/-- **heH′ up to the constant**: `eLab v ≈ (1+i)·((1/M)·(−(i·Hs(z₂ + wB v))))`, every label, any rate. -/
theorem eLab_Hs {k : ℕ} (hw : Cx.LA k (Cx.ellZ2 + wB (q + 1) r x y)) :
    Cx.Eqv (Cx.eLab (q + 1) r x y)
      ((Cx.ofZ 1 + Cx.I * Cx.ofZ 1) * (Cx.ofR (R.ofQ (invSucc (4 * (q + 1) - 1)))
        * -(Cx.cI * Cx.Hs k (Cx.ellZ2 + wB (q + 1) r x y) hw))) := by
  have hP : 4 * (q + 1) - 1 + 1 = 4 * (q + 1) := modM_nat_heh q
  have hR1 := emod_cls_heh (P := 4 * (q + 1) - 1)
    ((Cx.dlB1 (q + 1) x y : ℤ) + (Cx.dlB2 (q + 1) r x y : ℤ))
  have hR2 := emod_cls_heh (P := 4 * (q + 1) - 1)
    ((Cx.dlB2 (q + 1) r x y : ℤ) - (Cx.dlB1 (q + 1) x y : ℤ))
  have hR1lt := emod_lt_heh (P := 4 * (q + 1) - 1)
    ((Cx.dlB1 (q + 1) x y : ℤ) + (Cx.dlB2 (q + 1) r x y : ℤ))
  have hR2lt := emod_lt_heh (P := 4 * (q + 1) - 1)
    ((Cx.dlB2 (q + 1) r x y : ℤ) - (Cx.dlB1 (q + 1) x y : ℤ))
  have hne := rs_ne_heh (P := 4 * (q + 1) - 1) (Q := (q : ℤ) + 1) (modM_heh q) (b1_mod4_heh hm x y)
    (b2 := (Cx.dlB2 (q + 1) r x y : ℤ))
  -- L2
  have L2 := Cx.lgG_isog hP hR1 hR2 hR1lt hR2lt
  -- off-lattice conditions
  have hiw := Cx.la_mulI hw
  have h1 : Cx.LA k (Cx.conj (zetaH q r x y)) := la_lat hiw (conj_zeta_heh' hm)
  have hz : Cx.LA k (zetaH q r x y) := Cx.la_resp (Cx.la_conj h1) (conj_conj_heh _)
  -- L1, L3, periodicity, `Hs(iz) = −i Hs(z)`
  have L1 := Cx.LgC_Hs _ _ _ hR1lt hR2lt hne k (zetaH q r x y) hz (Cx.eqv_refl _)
  have L3 := Cx.Hs_conj k (zetaH q r x y) hz h1
  have Lp := Hs_lat hiw h1 (conj_zeta_heh hm)
  have Li := Cx.Hs_mulI k _ hw hiw
  refine Cx.eqv_trans (Cx.eqv_trans ?_ L2) (Cx.mul_respects (Cx.eqv_refl _) (Cx.eqv_trans L1
    (Cx.mul_respects (Cx.eqv_refl _) (Cx.eqv_trans (Cx.eqv_symm L3) (Cx.eqv_trans Lp Li)))))
  exact Cx.eqv_refl _

end ELab

/-! ## 4. The constant, through the label `v = 0` -/

theorem dlU00_heh (p : ℕ) : Cx.dlU p 0 0 = 0 := by
  unfold Cx.dlU
  simp only [Nat.cast_zero, Int.add_zero, Int.zero_mul, Int.zero_emod]

theorem dlV00_heh (p r : ℕ) : Cx.dlV p r 0 0 = 0 := by
  unfold Cx.dlV
  simp only [Nat.cast_zero, Int.sub_zero, Int.zero_mul, Int.zero_emod]

theorem dlB100_heh {p : ℕ} (hp : 0 < p) : ((Cx.dlB1 p 0 0 : ℕ) : ℤ) = p := by
  rw [dlB1_eq hp, dlU00_heh]
  have e : ((1 : ℤ) - 0) % 4 = 1 := by decide
  rw [e]; ring

theorem dlB200_heh {p : ℕ} (hp : 0 < p) (r : ℕ) : ((Cx.dlB2 p r 0 0 : ℕ) : ℤ) = 0 := by
  rw [dlB2_eq hp, dlV00_heh]
  have e : ((0 : ℤ) - 0) % 4 = 0 := by decide
  rw [e]; ring

theorem wbA00_heh {p : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (r : ℕ) : wbA p r 0 0 = 0 := by
  have h := wbA_mul hm r 0 0
  rw [dlB100_heh (p_pos_of4 hm), dlB200_heh (p_pos_of4 hm)] at h
  omega

theorem wbB00_heh {p : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (r : ℕ) : wbB p r 0 0 = 0 := by
  have h := wbB_mul hm r 0 0
  rw [dlB100_heh (p_pos_of4 hm), dlB200_heh (p_pos_of4 hm)] at h
  omega

/-- `Hs(z₂ + wB 0) ≈ h = id4h` (any rate). -/
theorem Hs00_heh {p : ℕ} {m : ℤ} (hm : (p : ℤ) = 4 * m + 1) (r : ℕ) {k : ℕ}
    (hw : Cx.LA k (Cx.ellZ2 + wB p r 0 0)) : Cx.Eqv (Cx.Hs k (Cx.ellZ2 + wB p r 0 0) hw) Cx.id4h := by
  refine Hs_lat (m := 0) (n := 0) Cx.la_z2 hw (eqv_of_eq ?_)
  unfold wB
  rw [wbA00_heh hm, wbB00_heh hm]
  simp only [mkA, mkM, mkZ, mk_cI]
  push_cast; ring

theorem mk_I_heh : CxQ.mk Cx.I = CxQ.i := rfl

/-- The rate used for heH′ (C3-7's `la_zp` at `wB_apz`). -/
theorem la_wB_heh (P r x y : ℕ) : Cx.LA (8 * P + 3) (Cx.ellZ2 + wB (2 * P + 1) r x y) :=
  Cx.la_resp (Cx.la_zp (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) P) (eqv_of_eq (by simp only [mkA, CxQ.mk_eq_mk (wB_apz P r x y)]))

/-- The `CxQ` algebra of the constant: `eT(v) = κ·H(v)`, `2κ·h = 1 + i`, `h·eh = 1` ⇒ `eT(v) = H(v)·(1+i)·eh·½`. -/
theorem const_q {κ H H0 E h2 : CxQ} (A : 2 * (κ * H0) = 1 + CxQ.i) (B : H0 * E = 1) (D : h2 * 2 = 1) :
    κ * H = H * ((1 + CxQ.i) * E * h2) := by
  linear_combination (H * E * h2) * A - (2 * κ * H * h2) * B - (κ * H) * D

theorem half_heh : CxQ.mk (Cx.ofR (R.ofQ (invSucc 1))) * 2 = 1 := by
  have h := mk_invSucc_heh 1
  push_cast at h
  exact h

/-- **heH′ from `2e(0,0) = 1 + i`**: for `p = 2P + 1 = 4m + 1`, `2·eT(0,0) = 1 + i` and an inverse `eh` of
`h = id4h`, at every label: `eTc v ≈ Hs(z₂ + wB v)·viW eh`. -/
theorem heHB_of_h2e (P r : ℕ) {m : ℤ} (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * m + 1)
    (h2e : 2 * HeckeC3Norm.eT (2 * P + 1) r 0 0 = 1 + CxQ.i)
    {eh : Cx} (heh : Cx.Eqv (Cx.id4h * eh) (Cx.ofR (R.ofQ 1))) (x y : ℕ) :
    Cx.Eqv (eTc (2 * P + 1) r x y) (Cx.Hs (8 * P + 3) (Cx.ellZ2 + wB (2 * P + 1) r x y) (la_wB_heh P r x y) * viW eh) := by
  have Ev := CxQ.mk_eq_mk (eLab_Hs (q := 2 * P) hm (la_wB_heh P r x y))
  have E0 := CxQ.mk_eq_mk (eLab_Hs (q := 2 * P) hm (la_wB_heh P r 0 0))
  have H0 := CxQ.mk_eq_mk (Hs00_heh hm r (la_wB_heh P r 0 0))
  have B := CxQ.mk_eq_mk heh
  simp only [mkM, mk_one'] at B
  rw [← H0] at B
  apply eqv_of_eq
  rw [mk_eTc]
  unfold HeckeC3Norm.eT at h2e ⊢
  rw [Ev]
  rw [E0] at h2e
  unfold viW
  simp only [mkA, mkM, mkN, mk_one', mk_cI, mkZ, mk_I_heh] at h2e ⊢
  push_cast at h2e ⊢
  linear_combination const_q (κ := HeckeC3Norm.cN (2 * P + 1) * ((1 + CxQ.i) *
      (CxQ.mk (Cx.ofR (R.ofQ (invSucc (4 * (2 * P + 1) - 1)))) * -CxQ.i)))
    (H := CxQ.mk (Cx.Hs (8 * P + 3) (Cx.ellZ2 + wB (2 * P + 1) r x y) (la_wB_heh P r x y)))
    (by linear_combination h2e) B half_heh

/-! ## 5. heH′ from the global data, and route C closed -/

theorem neg_b2_heh {b0 : ℤ} (hb2 : b0 % 2 = 0) : (-b0) % 2 = 0 := by omega

theorem neg_prim_heh {a0 b0 : ℤ} (hb2 : b0 % 2 = 0) (hprim : (a0 + b0) % 4 = 1) : (a0 + -b0) % 4 = 1 := by omega

/-- **`2e(0,0) = 1 + i`** without the sign hypothesis `p ∣ a₀ − b₀ r` (`Cx.sign_choice`; the other case is
`h2e_eT` at `−b₀`). -/
theorem h2e_signs {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀) :
    2 * HeckeC3Norm.eT p r 0 0 = 1 + CxQ.i := by
  have hs : (p : ℤ) = a₀ * a₀ + b₀ * b₀ := by rw [hsum]; ring
  have hr' : (p : ℤ) ∣ (r : ℤ) * r + 1 := by rw [← pow_two]; exact hr
  rcases Cx.sign_choice hp hs hr' with hA | hA
  · exact HeckeC3Norm.h2e_eT hp h8 hsum hb2 hprim hrp hr hA hc
  · refine HeckeC3Norm.h2e_eT hp h8 (b0 := -b₀) (by rw [hsum]; ring) (neg_b2_heh hb2)
      (neg_prim_heh hb2 hprim) hrp hr ?_ hc
    rw [show a₀ - -b₀ * (r : ℤ) = a₀ + b₀ * r by ring]
    exact hA

/-- **heH′, unconditionally** (for `p = 2P + 1` prime, `≡ 1 mod 8`, with the global data `a₀, b₀, r, c`): at
every label, `eTc v ≈ Hs(z₂ + wB v)·viW eh` for any inverse `eh` of `h = id4h`, with the rate `8P + 3`. -/
theorem heHB {P : ℕ} (hp : IsPrime (2 * P + 1)) (h8 : (2 * P + 1) % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : ((2 * P + 1 : ℕ) : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < 2 * P + 1) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + 1)
    (hc : ((2 * P + 1 : ℕ) : ℤ) ∣ (c : ℤ) - 2 * a₀)
    {eh : Cx} (heh : Cx.Eqv (Cx.id4h * eh) (Cx.ofR (R.ofQ 1))) (x y : ℕ) :
    Cx.Eqv (eTc (2 * P + 1) r x y)
      (Cx.Hs (8 * P + 3) (Cx.ellZ2 + wB (2 * P + 1) r x y) (la_wB_heh P r x y) * viW eh) :=
  heHB_of_h2e P r (four_of_p8 h8) (h2e_signs hp h8 hsum hb2 hprim hrp hr hc) heh x y

/-- **Route C, closed: `16 ∣ S_p` unconditionally.** For a prime `p ≡ 1 (mod 8)`, `p = a₀² + b₀²` (`b₀` even,
`a₀ + b₀ ≡ 1 mod 4`), `r < p` with `p ∣ r² + 1` and `c ≡ 2a₀ (mod p)`: `16 ∣ Re S_p` and `Im S_p = 0`
(Birch's sum `K41.S p`). heH′ is discharged by `heHB`; no analytic hypothesis remains. -/
theorem sixteen_dvd_birch_uncond {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀) :
    16 ∣ (K41.S p).1 ∧ (K41.S p).2 = 0 := by
  have hP2 := odd_of_p8 h8
  generalize p / 2 = P at hP2
  subst hP2
  exact sixteen_dvd_birch_heH' hp h8 hsum hb2 hprim hrp hr hc fun x y _ _ _ =>
    ⟨8 * P + 3, la_wB_heh P r x y, heHB hp h8 hsum hb2 hprim hrp hr hc Cx.id4h_inv.spec x y⟩

end TDLean.Millennium.HeckeC3Cx

/-! ## Axiom audit -/

/-- info: 'TDLean.Millennium.HeckeC3Cx.conj_cl_heh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Cx.conj_cl_heh

/-- info: 'TDLean.Millennium.HeckeC3Cx.rs_ne_heh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Cx.rs_ne_heh

/-- info: 'TDLean.Millennium.HeckeC3Cx.conj_zeta_heh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Cx.conj_zeta_heh

/-- info: 'TDLean.Millennium.HeckeC3Cx.conj_zeta_heh'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Cx.conj_zeta_heh'

/-- info: 'TDLean.Millennium.HeckeC3Cx.eLab_Hs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Cx.eLab_Hs

/-- info: 'TDLean.Millennium.HeckeC3Cx.Hs00_heh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Cx.Hs00_heh

/-- info: 'TDLean.Millennium.HeckeC3Cx.la_wB_heh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Cx.la_wB_heh

/-- info: 'TDLean.Millennium.HeckeC3Cx.heHB_of_h2e' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Cx.heHB_of_h2e

/-- info: 'TDLean.Millennium.HeckeC3Cx.h2e_signs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Cx.h2e_signs

/-- info: 'TDLean.Millennium.HeckeC3Cx.heHB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Cx.heHB

/-- info: 'TDLean.Millennium.HeckeC3Cx.sixteen_dvd_birch_uncond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Cx.sixteen_dvd_birch_uncond
