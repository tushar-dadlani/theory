/-
  TDLean.Constructive.CxDist2 -- **(Dist), part 2: Gaussian product dominations and the rotation
  rearrangement `α ↦ π̄α` of a lattice sum over `ℤ²`**, choice-free.

  UNCONDITIONAL, generic. For `π = a₀ + b₀ i` with `p = a₀² + b₀²`, `a₀ ≠ 0` and a Bézout relation
  `u a₀ + w b₀ = 1`, and `F : ℤ² → ℂ` with a Gaussian bound `‖F v‖ ≤ C e^{−π s p |v|²}` (`v ≠ 0`, `F 0 = 0`):
  * **`Cx.pdg`**: a summand that is `0` or Gaussian-bounded with `(|a|′+1)² + (|b|′+1)² ≤ 16N` is product
    dominated (`gq_le_pt2` and the Jacobi domination `lat_dP`);
  * **`Cx.rot_sum`** (the rotation rearrangement):

        Σ_x Σ_y F(π̄(x + yi)) = Σ_{v₁} Σ_{v₂} [p ∣ a₀v₁ − b₀v₂] F(v₁, v₂),

    with `π̄(x + yi) = (a₀x + b₀y) + (a₀y − b₀x) i`. The image `π̄ℤ[i]` is the index-`p` sublattice
    `{a₀v₁ ≡ b₀v₂ (p)}`. Proof by four one-dimensional sparse reindexings (`Cx.bzs_sparse`, moduli `a₀`, `p`,
    `a₀`) and two swaps (`Cx.bzs_fubini`):
    `y ↦ v₂ = a₀y − b₀x`, swap, `x ↦ z = px + b₀v₂ = a₀v₁`, `z ↦ v₁ = z/a₀`, swap.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDist1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Gaussian product dominations -/

theorem zisqR (a : Int) : ((zi a : Nat) : Int) * ((zi a : Nat) : Int) + 2 * ((zi a : Nat) : Int) + 1 ≤
    2 * (a * a) + 2 := by
  have h := zi_spec a
  generalize ((zi a : Nat) : Int) = Z at *
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
  · subst h2
    have q := bsq_nn (Z - 1)
    have e : (Z - 1) * (Z - 1) = Z * Z - 2 * Z + 1 := by iring
    generalize Z * Z = X at *; omega
  · subst h2
    have e2 : (-a - 1) * (-a - 1) + 2 * (-a - 1) + 1 = a * a := by iring
    rw [e2]; have := bsq_nn a; omega

theorem zi_two_le (a b : Int) (N : Int) (hN : 1 ≤ N) (h : a * a + b * b ≤ 4 * N) :
    (((zi a : Nat) : Int) + 1) * (((zi a : Nat) : Int) + 1) + (((zi b : Nat) : Int) + 1) * (((zi b : Nat) : Int) + 1) ≤
      16 * N := by
  have ha := zisqR a
  have hb := zisqR b
  have ea : (((zi a : Nat) : Int) + 1) * (((zi a : Nat) : Int) + 1) =
      ((zi a : Nat) : Int) * ((zi a : Nat) : Int) + 2 * ((zi a : Nat) : Int) + 1 := by iring
  have eb : (((zi b : Nat) : Int) + 1) * (((zi b : Nat) : Int) + 1) =
      ((zi b : Nat) : Int) * ((zi b : Nat) : Int) + 2 * ((zi b : Nat) : Int) + 1 := by iring
  rw [ea, eb]
  generalize ((zi a : Nat) : Int) * ((zi a : Nat) : Int) + 2 * ((zi a : Nat) : Int) + 1 = A at *
  generalize ((zi b : Nat) : Int) * ((zi b : Nat) : Int) + 2 * ((zi b : Nat) : Int) + 1 = B at *
  generalize a * a = X at *
  generalize b * b = Y at *
  omega

/-- The disjunctive Gaussian bound of a lattice summand. -/
abbrev GBR (T : Int → Int → Cx) (C : Nat) (s : R) : Prop :=
  ∀ a b, Eqv (T a b) (ofR (R.ofQ 0)) ∨ ∃ N : Int, R.Le (norm (T a b)) (R.ofQ (mq C) * norm (gq s N)) ∧
    (((zi a : Nat) : Int) + 1) * (((zi a : Nat) : Int) + 1) + (((zi b : Nat) : Int) + 1) * (((zi b : Nat) : Int) + 1) ≤
      16 * N

theorem pdg_alg (C K : Nat) (x z : R) :
    R.Eqv (R.ofQ (mq C) * ((R.ofQ (mq K) * x) * (R.ofQ (mq K) * z)))
      ((R.ofQ (mq (C * K)) * x) * (R.ofQ (mq K) * z)) :=
  RE.eqv [x, z] (e1 := .mul (.const (mq C)) (.mul (.mul (.const (mq K)) (.var 0)) (.mul (.const (mq K)) (.var 1))))
    (e2 := .mul (.mul (.const (mq (C * K))) (.var 0)) (.mul (.const (mq K)) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = x0; generalize v 1 = x1; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **Gaussian bound ⇒ product domination.** -/
theorem pdg {T : Int → Int → Cx} {C L : Nat} {s : R} (hs : R.Le (R.ofQ (invSucc L)) s) (h : GBR T C s) :
    ∀ a b, R.Le (norm (T a b)) ((R.ofQ (mq (C * latKP L)) * bRp 0 (zi a)) * (R.ofQ (mq (latKP L)) * bRp 0 (zi b))) := by
  intro a b
  have h0 : R.Le (R.ofQ 0) ((R.ofQ (mq (C * latKP L)) * bRp 0 (zi a)) * (R.ofQ (mq (latKP L)) * bRp 0 (zi b))) :=
    R.mul_nonneg (nn_bA _ _) (nn_bA _ _)
  rcases h a b with hz | ⟨N, hN, hq⟩
  · exact R.le_trans (R.le_of_eqv (norm_zero_eqv hz)) h0
  · have g := gq_le_pt2 (lat_y0 hs) (a := zi a) (b := zi b) hq
    have da := lat_dP hs (zi a)
    have db := lat_dP hs (zi b)
    refine R.le_trans hN (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans g
      (cl_mul_le da db (norm_nonneg _) (norm_nonneg _)))) (R.le_of_eqv (pdg_alg _ _ _ _)))

/-! ## Integer facts -/

theorem F2c (F : Int → Int → Cx) {a a' b b' : Int} (h1 : a = a') (h2 : b = b') : Eqv (F a b) (F a' b') := by
  rw [h1, h2]; exact eqv_refl _

theorem sq_zero_both {a b : Int} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have h1 := nat_le_sq a
  have h2 := nat_le_sq b
  have h3 := bsq_nn a
  have h4 := bsq_nn b
  have hab : a.natAbs = 0 ∧ b.natAbs = 0 := by
    generalize a * a = X at *
    generalize b * b = Z at *
    exact ⟨by omega, by omega⟩
  exact ⟨Int.natAbs_eq_zero.1 hab.1, Int.natAbs_eq_zero.1 hab.2⟩

theorem sq_ge_one {a : Int} (h : a ≠ 0) : 1 ≤ a * a := by
  have h1 := nat_le_sq a
  have : a.natAbs ≠ 0 := fun e => h (Int.natAbs_eq_zero.1 e)
  omega

theorem mul_le_mul_one {p X : Int} (hp : 1 ≤ p) (hX : 0 ≤ X) : X ≤ p * X := by
  have := Int.mul_le_mul_of_nonneg_right hp hX
  rw [Int.one_mul] at this; exact this

section Rot

variable {a0 b0 p u w : Int} (hp : p = a0 * a0 + b0 * b0) (ha0 : a0 ≠ 0) (hbez : u * a0 + w * b0 = 1)

include hp ha0 in
theorem p_ge_one : 1 ≤ p := by
  have := sq_ge_one ha0
  have := bsq_nn b0
  omega

include hp ha0 in
/-- `|π̄(x+yi)|²`-bound for the first coordinates. -/
theorem rot_q1 (x y : Int) :
    x * x + y * y ≤ 4 * (p * ((a0 * x + b0 * y) * (a0 * x + b0 * y) + (a0 * y - b0 * x) * (a0 * y - b0 * x))) := by
  have hp1 := p_ge_one hp ha0
  have e : (a0 * x + b0 * y) * (a0 * x + b0 * y) + (a0 * y - b0 * x) * (a0 * y - b0 * x) = p * (x * x + y * y) := by
    rw [hp]; iring
  rw [e]
  have hS : 0 ≤ x * x + y * y := Int.add_nonneg (bsq_nn x) (bsq_nn y)
  have h1 := mul_le_mul_one hp1 hS
  have h2 := mul_le_mul_one hp1 (Int.le_trans hS h1)
  generalize x * x + y * y = S at *
  generalize p * S = T at *
  omega

include hp ha0 in
theorem rot_q2 {x v1 v2 : Int} (h : a0 * v1 = p * x + b0 * v2) :
    x * x + v2 * v2 ≤ 4 * (p * (v1 * v1 + v2 * v2)) := by
  have hp1 := p_ge_one hp ha0
  have e : (p * x) * (p * x) + (b0 * v1 + a0 * v2) * (b0 * v1 + a0 * v2) = p * (v1 * v1 + v2 * v2) := by
    have : p * x = a0 * v1 - b0 * v2 := by omega
    rw [this, hp]; iring
  have q1 := bsq_nn (b0 * v1 + a0 * v2)
  have hN : 0 ≤ v1 * v1 + v2 * v2 := Int.add_nonneg (bsq_nn v1) (bsq_nn v2)
  -- `x² ≤ (px)²`
  have e2 : (p * x) * (p * x) = (p * p) * (x * x) := by iring
  have hpp : 1 ≤ p * p := Int.le_trans hp1 (mul_le_mul_one hp1 (Int.le_trans (by decide) hp1))
  have q2 := mul_le_mul_one hpp (bsq_nn x)
  have q3 := mul_le_mul_one hp1 hN
  have q4 : v2 * v2 ≤ v1 * v1 + v2 * v2 := by have := bsq_nn v1; omega
  rw [e2] at e
  generalize (p * p) * (x * x) = A at *
  generalize (b0 * v1 + a0 * v2) * (b0 * v1 + a0 * v2) = B at *
  generalize v1 * v1 + v2 * v2 = N at *
  generalize p * N = PN at *
  generalize x * x = X at *
  omega

include hp ha0 in
theorem rot_q3 (v1 v2 : Int) :
    (a0 * v1) * (a0 * v1) + v2 * v2 ≤ 4 * (p * (v1 * v1 + v2 * v2)) := by
  have hp1 := p_ge_one hp ha0
  have e : p * (v1 * v1 + v2 * v2) = (a0 * v1) * (a0 * v1) + ((b0 * v1) * (b0 * v1) + p * (v2 * v2)) := by
    rw [hp]; iring
  have q1 := bsq_nn (b0 * v1)
  have q2 := mul_le_mul_one hp1 (bsq_nn v2)
  have q5 := bsq_nn (a0 * v1)
  have q6 := bsq_nn v2
  rw [e]
  generalize (a0 * v1) * (a0 * v1) = A at *
  generalize (b0 * v1) * (b0 * v1) = B at *
  generalize v2 * v2 = V at *
  generalize p * V = PV at *
  omega

include hp ha0 in
theorem rot_q4 (v1 v2 : Int) : v1 * v1 + v2 * v2 ≤ 4 * (p * (v1 * v1 + v2 * v2)) := by
  have hp1 := p_ge_one hp ha0
  have hN : 0 ≤ v1 * v1 + v2 * v2 := Int.add_nonneg (bsq_nn v1) (bsq_nn v2)
  have := mul_le_mul_one hp1 hN
  generalize v1 * v1 + v2 * v2 = N at *
  omega

include hbez hp in
/-- `a₀ ∣ v₂ + b₀x ⟺ a₀ ∣ px + b₀v₂` (Bézout). -/
theorem rot_dvd (x v2 : Int) : (v2 - -(b0 * x)) % a0 = 0 ↔ (p * x + b0 * v2) % a0 = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨a0 * x + b0 * k, by rw [hp]; ilinear_combination b0 * hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨u * (b0 * x + v2) + w * (k - a0 * x), by ilinear_combination (-(b0 * x + v2)) * hbez + w * hk - (w * x) * hp⟩

/-! ## The four summands -/

variable (F : Int → Int → Cx) {C L : Nat} {s : R}
  (hF : ∀ v1 v2, v1 * v1 + v2 * v2 ≠ 0 → R.Le (norm (F v1 v2)) (R.ofQ (mq C) * norm (gq s (p * (v1 * v1 + v2 * v2)))))
  (hF0 : Eqv (F 0 0) (ofR (R.ofQ 0)))

include hp ha0 hF hF0 in
/-- A summand equal to `F v` at a point with `a² + b² ≤ 4p|v|²` satisfies the Gaussian bound. -/
theorem gb_pt {T : Cx} (a b v1 v2 : Int) (hT : Eqv T (F v1 v2)) (hq : a * a + b * b ≤ 4 * (p * (v1 * v1 + v2 * v2))) :
    Eqv T (ofR (R.ofQ 0)) ∨ ∃ N : Int, R.Le (norm T) (R.ofQ (mq C) * norm (gq s N)) ∧
      (((zi a : Nat) : Int) + 1) * (((zi a : Nat) : Int) + 1) + (((zi b : Nat) : Int) + 1) * (((zi b : Nat) : Int) + 1) ≤
        16 * N := by
  by_cases h0 : v1 * v1 + v2 * v2 = 0
  · obtain ⟨e1, e2⟩ := sq_zero_both h0
    subst e1; subst e2
    exact Or.inl (eqv_trans hT hF0)
  · refine Or.inr ⟨p * (v1 * v1 + v2 * v2), R.le_of_eqv_of_le (norm_respects hT) (hF v1 v2 h0), ?_⟩
    have hp1 := p_ge_one hp ha0
    have hN : 1 ≤ v1 * v1 + v2 * v2 := by
      have := bsq_nn v1; have := bsq_nn v2; omega
    have hPN : 1 ≤ p * (v1 * v1 + v2 * v2) := Int.le_trans hN (mul_le_mul_one hp1 (by omega))
    exact zi_two_le a b _ hPN hq

/-- `T₁(x, y) = F(π̄(x + yi))`. -/
abbrev rT1 (a0 b0 : Int) (F : Int → Int → Cx) (x y : Int) : Cx := F (a0 * x + b0 * y) (a0 * y - b0 * x)
/-- `T₂(x, v₂) = [a₀ ∣ v₂ + b₀x] F((px + b₀v₂)/a₀, v₂)`. -/
abbrev rT2 (a0 b0 p : Int) (F : Int → Int → Cx) (x v2 : Int) : Cx :=
  dvI a0 (v2 - -(b0 * x)) * F ((p * x + b0 * v2) / a0) v2
/-- `T₃(v₂, z) = [p ∣ z − b₀v₂][a₀ ∣ z] F(z/a₀, v₂)`. -/
abbrev rT3 (a0 b0 p : Int) (F : Int → Int → Cx) (v2 z : Int) : Cx :=
  dvI p (z - b0 * v2) * (dvI a0 z * F (z / a0) v2)
/-- `T₄(v₁, v₂) = [p ∣ a₀v₁ − b₀v₂] F(v₁, v₂)`. -/
abbrev rT4 (a0 b0 p : Int) (F : Int → Int → Cx) (v1 v2 : Int) : Cx := dvI p (a0 * v1 - b0 * v2) * F v1 v2

include hp ha0 hF hF0 in
theorem rgb1 : GBR (rT1 a0 b0 F) C s := fun x y =>
  gb_pt hp ha0 F hF hF0 x y _ _ (eqv_refl _) (rot_q1 hp ha0 x y)

include hp ha0 hF hF0 in
theorem rgb2 : GBR (rT2 a0 b0 p F) C s := fun x v2 => by
  by_cases hd : (v2 - -(b0 * x)) % a0 = 0
  · have hz : (p * x + b0 * v2) % a0 = 0 := by
      rw [← Int.dvd_iff_emod_eq_zero] at hd ⊢
      obtain ⟨k, hk⟩ := hd
      exact ⟨a0 * x + b0 * k, by rw [hp]; ilinear_combination b0 * hk⟩
    have hv1 : a0 * ((p * x + b0 * v2) / a0) = p * x + b0 * v2 :=
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hz)
    exact gb_pt hp ha0 F hF hF0 x v2 _ _ (dvI_pos hd _) (rot_q2 hp ha0 hv1)
  · exact Or.inl (dvI_neg hd _)

include hp ha0 hF hF0 in
theorem rgb3 : GBR (rT3 a0 b0 p F) C s := fun v2 z => by
  by_cases hd : z % a0 = 0
  · have hv1 : a0 * (z / a0) = z := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)
    by_cases hp' : (z - b0 * v2) % p = 0
    · have hq := rot_q3 hp ha0 (z / a0) v2
      rw [hv1] at hq
      have hq' : v2 * v2 + z * z ≤ 4 * (p * ((z / a0) * (z / a0) + v2 * v2)) := by
        rw [Int.add_comm (v2 * v2)]; exact hq
      exact gb_pt hp ha0 F hF hF0 v2 z (z / a0) v2 (eqv_trans (dvI_pos hp' _) (dvI_pos hd _)) hq'
    · exact Or.inl (dvI_neg hp' _)
  · exact Or.inl (eqv_trans (mul_respects (eqv_refl _) (dvI_neg hd _)) (mul_zero_eqv _))

include hp ha0 hF hF0 in
theorem rgb4 : GBR (rT4 a0 b0 p F) C s := fun v1 v2 => by
  by_cases hd : (a0 * v1 - b0 * v2) % p = 0
  · exact gb_pt hp ha0 F hF hF0 v1 v2 _ _ (dvI_pos hd _) (rot_q4 hp ha0 v1 v2)
  · exact Or.inl (dvI_neg hd _)

include hp ha0 hF hF0 in
theorem rgb4' : GBR (fun v2 v1 => rT4 a0 b0 p F v1 v2) C s := fun v2 v1 => by
  by_cases hd : (a0 * v1 - b0 * v2) % p = 0
  · exact gb_pt hp ha0 F hF hF0 v2 v1 _ _ (dvI_pos hd _) (by have := rot_q4 hp ha0 v1 v2; omega)
  · exact Or.inl (dvI_neg hd _)

theorem comm3 (x y z : Cx) : Eqv (x * (y * z)) (y * (x * z)) :=
  CE.eqv [x, y, z] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)

include hp ha0 hbez hF hF0 in
/-- **The rotation rearrangement** `Σ_x Σ_y F(π̄(x+yi)) = Σ_{v₁} Σ_{v₂} [p ∣ a₀v₁ − b₀v₂] F(v₁, v₂)`
(any dominations of the rows and outer sums). -/
theorem rot_sum (hs : R.Le (R.ofQ (invSucc L)) s) {K1 j1 K2 j2 K3 j3 K4 j4 : Nat}
    (hr1 : ∀ x, BZD (fun y => F (a0 * x + b0 * y) (a0 * y - b0 * x)) K1 j1) (hR1 : BZD (fun x => bzs _ (hr1 x)) K2 j2)
    (hr4 : ∀ v1, BZD (fun v2 => dvI p (a0 * v1 - b0 * v2) * F v1 v2) K3 j3) (hR4 : BZD (fun v1 => bzs _ (hr4 v1)) K4 j4) :
    Eqv (bzs _ hR1) (bzs _ hR4) := by
  have d2 := pdg hs (rgb2 hp ha0 F hF hF0)
  have d3 := pdg hs (rgb3 hp ha0 F hF hF0)
  have d4 := pdg hs (rgb4 hp ha0 F hF hF0)
  have hp0 : p ≠ 0 := by have := p_ge_one hp ha0; omega
  -- step 1: `y ↦ v₂ = a₀y − b₀x`
  have S1 : ∀ x, Eqv (bzs _ (hr1 x)) (bzs _ (pd_row d2 x)) := fun x => by
    have e : ∀ n, Eqv (F ((p * x + b0 * (a0 * n + -(b0 * x))) / a0) (a0 * n + -(b0 * x)))
        (F (a0 * x + b0 * n) (a0 * n - b0 * x)) := fun n => by
      refine F2c F ?_ (by omega)
      rw [show p * x + b0 * (a0 * n + -(b0 * x)) = a0 * (a0 * x + b0 * n) by rw [hp]; iring]
      exact Int.mul_ediv_cancel_left _ ha0
    have hg : BZD (fun n => (fun v2 => F ((p * x + b0 * v2) / a0) v2) (a0 * n + -(b0 * x))) K1 j1 :=
      zd_of_eqv (hr1 x) e
    have hI : BZD (fun z => dvI a0 (z - -(b0 * x)) * (fun v2 => F ((p * x + b0 * v2) / a0) v2) z) _ _ :=
      zd_of_eqv (pd_row d2 x) fun _ => eqv_refl _
    have sp := bzs_sparse a0 (-(b0 * x)) ha0 (g := fun v2 => F ((p * x + b0 * v2) / a0) v2) hg hI
    have c1 : Eqv (bzs _ (hr1 x)) (bzs _ hg) := bzs_congr _ _ fun n => eqv_symm (e n)
    have c2 : Eqv (bzs _ hI) (bzs _ (pd_row d2 x)) := bzs_congr _ _ fun _ => eqv_refl _
    have fin := eqv_trans c1 (eqv_trans sp c2)
    exact fin
  have E1 : Eqv (bzs _ hR1) (bzs _ (pd_R d2)) := bzs_congr hR1 (pd_R d2) S1
  have E2 := bzs_fubini d2 (pd_row d2) (pd_col d2) (pd_R d2) (pd_C d2)
  -- step 3: `x ↦ z = px + b₀v₂`
  have S3 : ∀ v2, Eqv (bzs _ (pd_col d2 v2)) (bzs _ (pd_row d3 v2)) := fun v2 => by
    have e : ∀ n, Eqv ((fun z => dvI a0 z * F (z / a0) v2) (p * n + b0 * v2)) (rT2 a0 b0 p F n v2) := fun n =>
      mul_respects (dvI_congr (rot_dvd hp hbez n v2).symm) (eqv_refl _)
    have hg : BZD (fun n => (fun z => dvI a0 z * F (z / a0) v2) (p * n + b0 * v2)) _ _ :=
      zd_of_eqv (pd_col d2 v2) e
    have hI : BZD (fun z => dvI p (z - b0 * v2) * (fun z => dvI a0 z * F (z / a0) v2) z) _ _ :=
      zd_of_eqv (pd_row d3 v2) fun _ => eqv_refl _
    have sp := bzs_sparse p (b0 * v2) hp0 (g := fun z => dvI a0 z * F (z / a0) v2) hg hI
    have c1 : Eqv (bzs _ (pd_col d2 v2)) (bzs _ hg) := bzs_congr _ _ fun n => eqv_symm (e n)
    have c2 : Eqv (bzs _ hI) (bzs _ (pd_row d3 v2)) := bzs_congr _ _ fun _ => eqv_refl _
    have fin := eqv_trans c1 (eqv_trans sp c2)
    exact fin
  -- step 4: `z ↦ v₁ = z/a₀`
  have S4 : ∀ v2, Eqv (bzs _ (pd_row d3 v2)) (bzs _ (pd_col d4 v2)) := fun v2 => by
    have e3 : ∀ z, Eqv (dvI a0 (z - 0) * (fun z => dvI p (z - b0 * v2) * F (z / a0) v2) z) (rT3 a0 b0 p F v2 z) :=
      fun z => eqv_trans (mul_respects (dvI_congr (by rw [Int.sub_zero])) (eqv_refl _)) (comm3 _ _ _)
    have e4 : ∀ n, Eqv ((fun z => dvI p (z - b0 * v2) * F (z / a0) v2) (a0 * n + 0)) (rT4 a0 b0 p F n v2) :=
      fun n => by
        show Eqv (dvI p (a0 * n + 0 - b0 * v2) * F ((a0 * n + 0) / a0) v2) (dvI p (a0 * n - b0 * v2) * F n v2)
        rw [Int.add_zero, Int.mul_ediv_cancel_left _ ha0]; exact eqv_refl _
    have hI : BZD (fun z => dvI a0 (z - 0) * (fun z => dvI p (z - b0 * v2) * F (z / a0) v2) z) _ _ :=
      zd_of_eqv (pd_row d3 v2) e3
    have hg : BZD (fun n => (fun z => dvI p (z - b0 * v2) * F (z / a0) v2) (a0 * n + 0)) _ _ :=
      zd_of_eqv (pd_col d4 v2) e4
    have sp := bzs_sparse a0 0 ha0 (g := fun z => dvI p (z - b0 * v2) * F (z / a0) v2) hg hI
    have c1 : Eqv (bzs _ (pd_row d3 v2)) (bzs _ hI) := bzs_congr _ _ fun z => eqv_symm (e3 z)
    have c2 : Eqv (bzs _ hg) (bzs _ (pd_col d4 v2)) := bzs_congr _ _ e4
    have fin := eqv_trans c1 (eqv_trans (eqv_symm sp) c2)
    exact fin
  have E3 : Eqv (bzs _ (pd_C d2)) (bzs _ (pd_C d4)) := bzs_congr _ _ fun v2 => eqv_trans (S3 v2) (S4 v2)
  have E4 := bzs_fubini d4 (pd_row d4) (pd_col d4) (pd_R d4) (pd_C d4)
  have E5 : Eqv (bzs _ hR4) (bzs _ (pd_R d4)) :=
    bzs_congr hR4 (pd_R d4) fun v1 => bzs_congr (hr4 v1) (pd_row d4 v1) fun _ => eqv_refl _
  have fin := eqv_trans E1 (eqv_trans E2 (eqv_trans E3 (eqv_trans (eqv_symm E4) (eqv_symm E5))))
  exact fin

end Rot

end Cx

end TDLean.Constructive

/-! ## Axiom audit -/

/-- info: 'TDLean.Constructive.Cx.pdg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pdg

/-- info: 'TDLean.Constructive.Cx.rot_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rot_sum
