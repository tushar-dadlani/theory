import TDLean.Millennium.BSDCubeGauss3
import TDLean.Millennium.BSDSTheta2

/-!
# Cube sums `x³ + y³ = p`, functional equation I: the finite Fourier transform of the theta table,
choice-free

For a prime `p ≡ 5 (mod 9)` and the linear theta table `TC p` (`BSDCubeTable`,
`TC p r s = [r ≡ s (2)] Re λ((r + s)/2 + sω)`, `λ = lamC p`), taken mod `N = 24p`:

    (1 + 2ω) · Û(k, l) = V(k, l),
    V(k, l) = [4 ∣ k, 4 ∣ l, k' ≡ l' (2)] · 96p · (Re + Im) λ((k' + l')/2 + k'ω),   k = 4k', l = 4l'
                                                                                   (`Uh_TC`).

Steps:

* `Uh_red4`: a table periodic mod `Q` has, mod `4Q`, the transform `16 [4 ∣ k][4 ∣ l] Û_Q(k/4, l/4)`
  (`Σ_{i<4} e(ki/4) = 4 [4 ∣ k]`, `e(1/4) = i`);
* `Uh6_TC`: mod `6p`, the shear `r ↦ r + s`, the parity split and the shear `x ↦ x − y` give
  `Û_{6p}(k, l) = 2 [k ≡ l (2)] D(γ)`, `D(γ) = Σ_{β mod 3p} Re λ(β) e((βγ)₂/3p)`,
  `γ = (k + l)/2 + kω`;
* `DRe_eq`: `(1 + 2ω) D(γ) = 3p (Re + Im) λ(γ)`, from `dftW_lamC` (`L(γ) = 3p conj λ(γ)`) and its
  reflection `Σ conj λ(β) e((βγ)₂/3p) = −3p λ(γ)` (`λ(β̄) = conj λ(β)`, `λ(−1) = −1`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QTh (Uh)
open TDLean.Millennium.BSD.QG (bsum bsum_respects bsum_perm md_eq md_dvd md_lt nat_cancel bsum_smul
  esum_mulM)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. Roots of unity -/

theorem eQ_congrN {P n n' : ℕ} (h : n % (P + 1) = n' % (P + 1)) : Eqv (eQ P n) (eQ P n') :=
  eqv_trans (eQ_mod P n) (by rw [h]; exact eqv_symm (eQ_mod P n'))

theorem eQ_scale {P S q0 : ℕ} (h0 : q0 + 1 = (P + 1) * (S + 1)) (a : ℕ) :
    Eqv (eQ q0 ((S + 1) * a)) (eQ P a) := by
  have := eQ_crtN P S q0 a 0 h0
  rw [Nat.mul_zero, Nat.add_zero] at this
  refine eqv_trans (eqv_symm this) (eqv_trans (mul_respects (eqv_refl _) (eQ_zeroP S)) ?_)
  exact CE.eqv [eQ P a] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (fun v => by cering2)
    (fun v => by cering2)

theorem eQ3_three : Eqv (eQ 3 3) (-I) := by
  refine eqv_trans (eqv_symm (eQ_mul41 3 1 2)) (eqv_trans (mul_respects eQ3_one41 eQ3_two41) ?_)
  exact CE.eqv [] (e1 := .mul .ci (.neg (.const 1))) (e2 := .neg .ci) (fun v => by cering2)
    (fun v => by cering2)

theorem eQ11 : Eqv (eQ 1 1) (-ofR (R.ofQ 1)) :=
  eqv_trans (eqv_symm (eQ_scale (P := 1) (S := 1) (q0 := 3) rfl 1)) eQ3_two41

/-- `Σ_{i<4} e(ki/4) = 4 [4 ∣ k]`. -/
theorem sum4 (k : ℕ) : Eqv (esum (fun i => eQ 3 (k * i)) 4)
    (ofZ (if k % 4 = 0 then 4 else 0)) := by
  show Eqv (((ofR (R.ofQ 0) + eQ 3 (k * 0)) + eQ 3 (k * 1)) + eQ 3 (k * 2) + eQ 3 (k * 3)) _
  have h0 : Eqv (eQ 3 (k * 0)) (ofR (R.ofQ 1)) := by rw [Nat.mul_zero]; exact eQ_zeroP 3
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk with h | h | h | h
  · rw [if_pos h]
    have e1 : Eqv (eQ 3 (k * 1)) (ofR (R.ofQ 1)) := eqv_trans (eQ_congrN (n' := 0) (by omega)) (eQ_zeroP 3)
    have e2 : Eqv (eQ 3 (k * 2)) (ofR (R.ofQ 1)) := eqv_trans (eQ_congrN (n' := 0) (by omega)) (eQ_zeroP 3)
    have e3 : Eqv (eQ 3 (k * 3)) (ofR (R.ofQ 1)) := eqv_trans (eQ_congrN (n' := 0) (by omega)) (eQ_zeroP 3)
    refine eqv_trans (add_respects (add_respects (add_respects (add_respects (eqv_refl _) h0) e1) e2) e3) ?_
    exact CE.eqv [] (e1 := .add (.add (.add (.add (.const 0) (.const 1)) (.const 1)) (.const 1)) (.const 1))
      (e2 := .const (ofInt 4)) (fun v => by cering2) (fun v => by cering2)
  · rw [if_neg (by omega)]
    have e1 : Eqv (eQ 3 (k * 1)) I := eqv_trans (eQ_congrN (n' := 1) (by omega)) eQ3_one41
    have e2 : Eqv (eQ 3 (k * 2)) (-ofR (R.ofQ 1)) := eqv_trans (eQ_congrN (n' := 2) (by omega)) eQ3_two41
    have e3 : Eqv (eQ 3 (k * 3)) (-I) := eqv_trans (eQ_congrN (n' := 3) (by omega)) eQ3_three
    refine eqv_trans (add_respects (add_respects (add_respects (add_respects (eqv_refl _) h0) e1) e2) e3) ?_
    exact CE.eqv [] (e1 := .add (.add (.add (.add (.const 0) (.const 1)) .ci) (.neg (.const 1))) (.neg .ci))
      (e2 := .const (ofInt 0)) (fun v => by cering2) (fun v => by cering2)
  · rw [if_neg (by omega)]
    have e1 : Eqv (eQ 3 (k * 1)) (-ofR (R.ofQ 1)) := eqv_trans (eQ_congrN (n' := 2) (by omega)) eQ3_two41
    have e2 : Eqv (eQ 3 (k * 2)) (ofR (R.ofQ 1)) := eqv_trans (eQ_congrN (n' := 0) (by omega)) (eQ_zeroP 3)
    have e3 : Eqv (eQ 3 (k * 3)) (-ofR (R.ofQ 1)) := eqv_trans (eQ_congrN (n' := 2) (by omega)) eQ3_two41
    refine eqv_trans (add_respects (add_respects (add_respects (add_respects (eqv_refl _) h0) e1) e2) e3) ?_
    exact CE.eqv [] (e1 := .add (.add (.add (.add (.const 0) (.const 1)) (.neg (.const 1))) (.const 1))
      (.neg (.const 1))) (e2 := .const (ofInt 0)) (fun v => by cering2) (fun v => by cering2)
  · rw [if_neg (by omega)]
    have e1 : Eqv (eQ 3 (k * 1)) (-I) := eqv_trans (eQ_congrN (n' := 3) (by omega)) eQ3_three
    have e2 : Eqv (eQ 3 (k * 2)) (-ofR (R.ofQ 1)) := eqv_trans (eQ_congrN (n' := 2) (by omega)) eQ3_two41
    have e3 : Eqv (eQ 3 (k * 3)) I := eqv_trans (eQ_congrN (n' := 1) (by omega)) eQ3_one41
    refine eqv_trans (add_respects (add_respects (add_respects (add_respects (eqv_refl _) h0) e1) e2) e3) ?_
    exact CE.eqv [] (e1 := .add (.add (.add (.add (.const 0) (.const 1)) (.neg .ci)) (.neg (.const 1))) .ci)
      (e2 := .const (ofInt 0)) (fun v => by cering2) (fun v => by cering2)

/-- `Σ_{j<2} e(kj/2) = 2 [2 ∣ k]`. -/
theorem sum2 (k : ℕ) : Eqv (esum (fun j => eQ 1 (k * j)) 2) (ofZ (if k % 2 = 0 then 2 else 0)) := by
  show Eqv ((ofR (R.ofQ 0) + eQ 1 (k * 0)) + eQ 1 (k * 1)) _
  have h0 : Eqv (eQ 1 (k * 0)) (ofR (R.ofQ 1)) := by rw [Nat.mul_zero]; exact eQ_zeroP 1
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [if_pos h]
    have e1 : Eqv (eQ 1 (k * 1)) (ofR (R.ofQ 1)) := eqv_trans (eQ_congrN (n' := 0) (by omega)) (eQ_zeroP 1)
    refine eqv_trans (add_respects (add_respects (eqv_refl _) h0) e1) ?_
    exact CE.eqv [] (e1 := .add (.add (.const 0) (.const 1)) (.const 1))
      (e2 := .const (ofInt 2)) (fun v => by cering2) (fun v => by cering2)
  · rw [if_neg (by omega)]
    have e1 : Eqv (eQ 1 (k * 1)) (-ofR (R.ofQ 1)) := eqv_trans (eQ_congrN (n' := 1) (by omega)) eQ11
    refine eqv_trans (add_respects (add_respects (eqv_refl _) h0) e1) ?_
    exact CE.eqv [] (e1 := .add (.add (.const 0) (.const 1)) (.neg (.const 1)))
      (e2 := .const (ofInt 0)) (fun v => by cering2) (fun v => by cering2)

/-! ## 2. Periodic sums -/

/-- Splitting `r < (S+1)Q` as `r = Q i + r₀` for a summand periodic mod `Q` up to a phase. -/
theorem esum_split {Q S : ℕ} (g : ℕ → Cx) (A : ℕ → Cx) (B : ℕ → Cx)
    (hg : ∀ i r, i < S + 1 → r < Q → Eqv (g (Q * i + r)) (A i * B r)) :
    Eqv (esum g (Q * (S + 1))) (esum A (S + 1) * esum B Q) := by
  have hf := esum_flat (fun i r => g (Q * i + r)) Q (S + 1)
  refine eqv_trans (eqv_symm (eqv_trans hf (esum_respects' fun j _ => ?_))) ?_
  · show Eqv (g (Q * (j / Q) + j % Q)) (g j)
    rw [Nat.div_add_mod]; exact eqv_refl _
  · refine eqv_trans (esum_respects' fun i hi => esum_respects' fun r hr => hg i r hi hr) ?_
    refine eqv_trans (esum_respects' fun i _ => esum_smul _ _ _) ?_
    refine eqv_trans (esum_respects' fun i _ => Cx.mul_comm _ _) ?_
    refine eqv_trans (esum_smul _ _ _) (Cx.mul_comm _ _)

/-- One coordinate of the reduction mod `4Q`. -/
theorem red4_1 {Q P : ℕ} (hP : P + 1 = Q * 4) (f : ℕ → Cx) (hf : ∀ r, Eqv (f r) (f (r % Q))) (k : ℕ) :
    Eqv (esum (fun r => f r * eQ P (k * r)) (P + 1))
      (ofZ (if k % 4 = 0 then 4 else 0) * esum (fun r => f r * eQ P (k * r)) Q) := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (fun h => by rw [h] at hP; omega)
  rw [hP]
  refine eqv_trans (esum_split (S := 3) _ (fun i => eQ 3 (k * i)) _ fun i r _ hr => ?_)
    (mul_respects (sum4 k) (eqv_refl _))
  have e1 : Eqv (f (Q * i + r)) (f r) := by
    refine eqv_trans (hf _) ?_
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]; exact eqv_refl _
  have e2 : Eqv (eQ P (k * (Q * i + r))) (eQ 3 (k * i) * eQ P (k * r)) := by
    rw [show k * (Q * i + r) = Q * (k * i) + k * r by ring]
    refine eqv_trans (eqv_symm (eQ_mul41 P _ _)) (mul_respects ?_ (eqv_refl _))
    exact eQ_scale (P := 3) (S := Q - 1) (q0 := P) (by rw [hP, Nat.sub_add_cancel hQ]; ring) (k * i) |>
      fun h => by rw [Nat.sub_add_cancel hQ] at h; exact h
  refine eqv_trans (mul_respects e1 e2) ?_
  exact CE.eqv [f r, eQ 3 (k * i), eQ P (k * r)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun v => by cering2) (fun v => by cering2)

theorem scale4_1 {Q P : ℕ} (hP : P + 1 = Q * 4) (f : ℕ → Cx) (k' : ℕ) :
    Eqv (esum (fun r => f r * eQ P (4 * k' * r)) Q) (esum (fun r => f r * eQ (Q - 1) (k' * r)) Q) := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (fun h => by rw [h] at hP; omega)
  refine esum_respects' fun r _ => mul_respects (eqv_refl _) ?_
  rw [show 4 * k' * r = (3 + 1) * (k' * r) by ring]
  exact eQ_scale (P := Q - 1) (S := 3) (q0 := P) (by rw [hP, Nat.sub_add_cancel hQ]) _

theorem ofZ0_mul (Y : Cx) : Eqv (ofZ 0 * Y) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects (eqv_symm ofZ_zero) (eqv_refl _)) (zero_mul_eqv _)

/-- `4 [4 ∣ k]`. -/
abbrev G4 (k : ℕ) : Cx := ofZ (if k % 4 = 0 then 4 else 0)

theorem Uh_red4' {Q P : ℕ} (hP : P + 1 = Q * 4) (T : ℕ → ℕ → ℤ)
    (hT : ∀ r s, T r s = T (r % Q) (s % Q)) (k l : ℕ) :
    Eqv (Uh P T k l) (G4 k * (G4 l * esum (fun r => esum (fun s =>
      ofZ (T r s) * (eQ P (k * r) * eQ P (l * s))) Q) Q)) := by
  unfold Uh
  have hin : ∀ r, Eqv (esum (fun s => ofZ (T r s) * (eQ P (k * r) * eQ P (l * s))) (P + 1))
      ((G4 l * esum (fun s => ofZ (T r s) * eQ P (l * s)) Q) * eQ P (k * r)) := fun r => by
    refine eqv_trans (esum_respects' fun s _ => ?_) (eqv_trans (esum_mulR' _ _ _)
      (mul_respects (red4_1 hP (fun s => ofZ (T r s)) (fun s => by
        show Eqv (ofZ (T r s)) (ofZ (T r (s % Q)))
        rw [hT r s, hT r (s % Q), Nat.mod_mod]; exact eqv_refl _) l) (eqv_refl _)))
    exact CE.eqv [ofZ (T r s), eQ P (k * r), eQ P (l * s)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) (fun v => by cering2) (fun v => by cering2)
  refine eqv_trans (esum_respects' fun r _ => hin r) ?_
  refine eqv_trans (red4_1 hP (fun r => G4 l * esum (fun s => ofZ (T r s) * eQ P (l * s)) Q) (fun r => by
    show Eqv (G4 l * esum (fun s => ofZ (T r s) * eQ P (l * s)) Q)
      (G4 l * esum (fun s => ofZ (T (r % Q) s) * eQ P (l * s)) Q)
    refine mul_respects (eqv_refl _) (esum_respects' fun s _ => ?_)
    rw [hT r s, hT (r % Q) s, Nat.mod_mod]; exact eqv_refl _) k) (mul_respects (eqv_refl _) ?_)
  refine eqv_trans (esum_respects' fun r _ => ?_) (esum_smul _ _ _)
  refine eqv_trans (Cx.mul_assoc _ _ _) (mul_respects (eqv_refl _) ?_)
  refine eqv_trans (eqv_symm (esum_mulR' _ _ _)) (esum_respects' fun s _ => ?_)
  exact CE.eqv [ofZ (T r s), eQ P (k * r), eQ P (l * s)] (e1 := .mul (.mul (.var 0) (.var 2)) (.var 1))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) (fun v => by cering2) (fun v => by cering2)

/-- **The reduction mod `4Q`**: `Û_{4Q}(k, l) = 16 [4 ∣ k][4 ∣ l] Û_Q(k/4, l/4)` for a table periodic
mod `Q`. -/
theorem Uh_red4 {Q P : ℕ} (hP : P + 1 = Q * 4) (T : ℕ → ℕ → ℤ)
    (hT : ∀ r s, T r s = T (r % Q) (s % Q)) (k l : ℕ) :
    Eqv (Uh P T k l) (ofZ (if k % 4 = 0 ∧ l % 4 = 0 then 16 else 0) * Uh (Q - 1) T (k / 4) (l / 4)) := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (fun h => by rw [h] at hP; omega)
  refine eqv_trans (Uh_red4' hP T hT k l) ?_
  by_cases h : k % 4 = 0 ∧ l % 4 = 0
  · rw [if_pos h]
    obtain ⟨a, rfl⟩ : ∃ a, k = 4 * a := ⟨k / 4, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, l = 4 * b := ⟨l / 4, by omega⟩
    rw [Nat.mul_div_cancel_left a (by decide), Nat.mul_div_cancel_left b (by decide)]
    unfold G4 Uh
    rw [if_pos h.1, if_pos h.2, Nat.sub_add_cancel hQ]
    refine eqv_trans (eqv_symm (Cx.mul_assoc _ _ _)) (mul_respects (eqv_trans (eqv_symm (ofZ_mul _ _))
      (by norm_num; exact eqv_refl _)) ?_)
    refine esum_respects' fun r _ => esum_respects' fun s _ => mul_respects (eqv_refl _) (mul_respects ?_ ?_)
    · rw [show 4 * a * r = (3 + 1) * (a * r) by ring]
      exact eQ_scale (P := Q - 1) (S := 3) (q0 := P) (by rw [hP, Nat.sub_add_cancel hQ]) _
    · rw [show 4 * b * s = (3 + 1) * (b * s) by ring]
      exact eQ_scale (P := Q - 1) (S := 3) (q0 := P) (by rw [hP, Nat.sub_add_cancel hQ]) _
  · rw [if_neg h]
    refine eqv_trans ?_ (eqv_symm (ofZ0_mul _))
    unfold G4
    by_cases hk : k % 4 = 0
    · rw [if_pos hk, if_neg (fun h' => h ⟨hk, h'⟩)]
      exact eqv_trans (mul_respects (eqv_refl _) (ofZ0_mul _)) (mul_zero_eqv _)
    · rw [if_neg hk]; exact ofZ0_mul _

/-- A cyclic shift permutes `[0, M)`. -/
theorem esum_shiftN {M : ℕ} (hM : 0 < M) (F : ℕ → Cx) (a : ℕ) :
    Eqv (esum (fun y => F ((y + a) % M)) M) (esum F M) := by
  refine esum_perm F (fun y => (y + a) % M) M (fun _ _ => Nat.mod_lt _ hM) ?_ ?_
  · intro x hx
    refine ⟨(x + (M - a % M)) % M, Nat.mod_lt _ hM, ?_⟩
    show ((x + (M - a % M)) % M + a) % M = x
    rw [Nat.mod_add_mod]
    have ha := Nat.mod_lt a hM
    have hd := Nat.div_add_mod a M
    have e : x + (M - a % M) + a = x + M * (1 + a / M) := by
      have : M - a % M + a % M = M := Nat.sub_add_cancel (Nat.le_of_lt ha)
      calc x + (M - a % M) + a = x + (M - a % M) + (M * (a / M) + a % M) := by rw [hd]
        _ = x + (M - a % M + a % M) + M * (a / M) := by ring
        _ = x + M * (1 + a / M) := by rw [this]; ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  · intro c c' hc hc' he
    have h1 : (c + a) % M = (c' + a) % M := he
    have h2 : c % M = c' % M := Nat.ModEq.add_right_cancel' a h1
    rwa [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at h2

/-! ## 3. The transform mod `6p` -/

/-- `D(γ) = Σ_{β mod 3p} Re λ(β) e((βγ)₂/3p)`. -/
def DRe (p : ℕ) (g : ZW) : Cx := bsumW (p * 3) (fun β => ofZ ((lamC p β).re) * phW (p * 3 - 1) (β * g))

/-- `Σ_{β mod 3p} Im λ(β) e((βγ)₂/3p)`. -/
def DIm (p : ℕ) (g : ZW) : Cx := bsumW (p * 3) (fun β => ofZ ((lamC p β).im) * phW (p * 3 - 1) (β * g))

theorem eQ_phW {P n : ℕ} {z : ZW} (h : ((P + 1 : ℕ) : ℤ) ∣ (n : ℤ) - z.im) : Eqv (eQ P n) (phW P z) := by
  unfold phW
  have hq : 0 < P + 1 := Nat.succ_pos P
  refine eqv_trans (eQ_mod P n) ?_
  rw [md_eq (Nat.mod_lt n hq) (show ((P + 1 : ℕ) : ℤ) ∣ z.im - ((n % (P + 1) : ℕ) : ℤ) by
    obtain ⟨c, hc⟩ := h
    have hd := Nat.div_add_mod n (P + 1)
    generalize n / (P + 1) = q at hd
    generalize n % (P + 1) = t at hd ⊢
    subst hd
    exact ⟨(q : ℤ) - c, by push_cast at hc ⊢; linear_combination -hc⟩)]
  exact eqv_refl _

section P5

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5)
include hp hp9

theorem lamC_eqv {z z' : ZW} (h : WDvd ((p * 3 : ℕ) : ℤ) (z - z')) : lamC p z = lamC p z' :=
  lamC_congr hp (p3 hp hp9) (by obtain ⟨w, hw⟩ := h; exact ⟨w, by rw [hw]; push_cast; ring⟩)

theorem wdvd_pair {a b : ℤ} (ha : ((p * 3 : ℕ) : ℤ) ∣ a) (hb : ((p * 3 : ℕ) : ℤ) ∣ b) :
    WDvd ((p * 3 : ℕ) : ℤ) (⟨a, b⟩ : ZW) := wdvd_iff.mpr ⟨ha, hb⟩

/-- The table after the shear `r = r'' + s` and the parity split `r'' = 2x + v`. -/
theorem TC_shear {x v s : ℕ} (hv : v < 2) :
    TC p ((2 * x + v + s) % (p * 3 * 2)) s = if v = 0 then (lamC p ⟨(x : ℤ) + s, s⟩).re else 0 := by
  have hd := Nat.div_add_mod (2 * x + v + s) (p * 3 * 2)
  generalize (2 * x + v + s) / (p * 3 * 2) = c at hd
  generalize (2 * x + v + s) % (p * 3 * 2) = r at hd ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = p * 3 * c := ⟨_, rfl⟩
  have hd' : r + 2 * W = 2 * x + v + s := by rw [hW, ← hd]; ring
  unfold TC
  rcases (by omega : v = 0 ∨ v = 1) with h | h
  · rw [if_pos (by omega), if_pos h]
    congr 1
    refine lamC_eqv hp hp9 (wdvd_pair hp hp9 ⟨-(c : ℤ), ?_⟩ ⟨0, by ring⟩)
    have e : (r : ℤ) + s = 2 * ((x : ℤ) + s - W) := by omega
    rw [e, Int.mul_ediv_cancel_left _ (by decide), hW]; push_cast; ring
  · rw [if_neg (by omega), if_neg (by omega)]

/-- The `r`-sum at fixed `s`. -/
theorem rsum (k l s : ℕ) :
    Eqv (esum (fun r => ofZ (TC p r s) * (eQ (p * 3 * 2 - 1) (k * r) * eQ (p * 3 * 2 - 1) (l * s))) (p * 3 * 2))
      (esum (fun x => ofZ ((lamC p ⟨(x : ℤ) + s, s⟩).re) * eQ (p * 3 * 2 - 1) (2 * k * x + (k + l) * s)) (p * 3)) := by
  have h5 := p_ge5 hp hp9
  have hQ : 0 < p * 3 * 2 := by omega
  have hQ1 : p * 3 * 2 - 1 + 1 = p * 3 * 2 := Nat.sub_add_cancel hQ
  refine eqv_trans (eqv_symm (esum_shiftN hQ _ s)) ?_
  have hf := esum_flat (fun x v => ofZ (TC p ((2 * x + v + s) % (p * 3 * 2)) s) *
    (eQ (p * 3 * 2 - 1) (k * ((2 * x + v + s) % (p * 3 * 2))) * eQ (p * 3 * 2 - 1) (l * s))) 2 (p * 3)
  rw [show 2 * (p * 3) = p * 3 * 2 by ring] at hf
  refine eqv_trans (eqv_symm (eqv_trans hf (esum_respects' fun j _ => ?_))) ?_
  · show Eqv (ofZ (TC p ((2 * (j / 2) + j % 2 + s) % (p * 3 * 2)) s) * _) (ofZ (TC p ((j + s) % (p * 3 * 2)) s) * _)
    rw [Nat.div_add_mod]; exact eqv_refl _
  refine esum_respects' fun x _ => ?_
  show Eqv ((ofR (R.ofQ 0) + _) + _) _
  beta_reduce
  rw [TC_shear hp hp9 (v := 0) (by decide), TC_shear hp hp9 (v := 1) (by decide), if_pos rfl, if_neg (by decide)]
  refine eqv_trans (add_respects (zero_add' _) (ofZ0_mul _)) (eqv_trans (eqv_symm (add_zero' _)) ?_)
  refine mul_respects (eqv_refl _) ?_
  refine eqv_trans (mul_respects (eQ_congrN (n' := k * (2 * x + 0 + s)) ?_) (eqv_refl _))
    (eqv_trans (eQ_mul41 _ _ _) (by rw [show k * (2 * x + 0 + s) + l * s = 2 * k * x + (k + l) * s by ring]; exact eqv_refl _))
  rw [hQ1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- The `s = 3p·j + y` split. -/
theorem ssplit (k l j y x : ℕ) :
    Eqv (ofZ ((lamC p ⟨(x : ℤ) + ((p * 3 * j + y : ℕ) : ℤ), ((p * 3 * j + y : ℕ) : ℤ)⟩).re) *
        eQ (p * 3 * 2 - 1) (2 * k * x + (k + l) * (p * 3 * j + y)))
      (eQ 1 ((k + l) * j) * (ofZ ((lamC p ⟨(x : ℤ) + y, y⟩).re) * eQ (p * 3 * 2 - 1) (2 * k * x + (k + l) * y))) := by
  have h5 := p_ge5 hp hp9
  have e1 : lamC p ⟨(x : ℤ) + ((p * 3 * j + y : ℕ) : ℤ), ((p * 3 * j + y : ℕ) : ℤ)⟩ = lamC p ⟨(x : ℤ) + y, y⟩ :=
    lamC_eqv hp hp9 (wdvd_pair hp hp9 ⟨(j : ℤ), by push_cast; ring⟩ ⟨(j : ℤ), by push_cast; ring⟩)
  rw [e1]
  have e2 : Eqv (eQ (p * 3 * 2 - 1) (2 * k * x + (k + l) * (p * 3 * j + y)))
      (eQ 1 ((k + l) * j) * eQ (p * 3 * 2 - 1) (2 * k * x + (k + l) * y)) := by
    rw [show 2 * k * x + (k + l) * (p * 3 * j + y) = (p * 3 - 1 + 1) * ((k + l) * j) + (2 * k * x + (k + l) * y) by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p * 3)]; ring]
    refine eqv_trans (eqv_symm (eQ_mul41 _ _ _)) (mul_respects ?_ (eqv_refl _))
    exact eQ_scale (P := 1) (S := p * 3 - 1) (q0 := p * 3 * 2 - 1) (by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p * 3 * 2), Nat.sub_add_cancel (by omega : 1 ≤ p * 3)]; ring) _
  refine eqv_trans (mul_respects (eqv_refl _) e2) ?_
  exact CE.eqv [ofZ ((lamC p ⟨(x : ℤ) + y, y⟩).re), eQ 1 ((k + l) * j), eQ (p * 3 * 2 - 1) (2 * k * x + (k + l) * y)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering2) (fun v => by cering2)

/-- The shear `x = x' − y` and the phase `e((βγ)₂/3p)`. -/
theorem xshear (k m y : ℕ) (hy : y < p * 3) :
    Eqv (esum (fun x => ofZ ((lamC p ⟨(x : ℤ) + y, y⟩).re) * eQ (p * 3 * 2 - 1) (2 * k * x + 2 * m * y)) (p * 3))
      (esum (fun x => ofZ ((lamC p ⟨(x : ℤ), (y : ℤ)⟩).re) *
        phW (p * 3 - 1) (⟨(x : ℤ), (y : ℤ)⟩ * ⟨(m : ℤ), (k : ℤ)⟩)) (p * 3)) := by
  have h5 := p_ge5 hp hp9
  have hH : 0 < p * 3 := by omega
  have hH1 : p * 3 - 1 + 1 = p * 3 := Nat.sub_add_cancel hH
  refine eqv_trans (eqv_symm (esum_shiftN hH _ (p * 3 - y))) (esum_respects' fun x _ => ?_)
  beta_reduce
  have hd := Nat.div_add_mod (x + (p * 3 - y)) (p * 3)
  generalize (x + (p * 3 - y)) / (p * 3) = c at hd
  generalize (x + (p * 3 - y)) % (p * 3) = r at hd ⊢
  have hd' : (r : ℤ) + y - x = (p * 3 : ℕ) * (1 - (c : ℤ)) := by
    have : ((p * 3 * c + r : ℕ) : ℤ) = ((x + (p * 3 - y) : ℕ) : ℤ) := by rw [hd]
    push_cast [Nat.cast_sub (Nat.le_of_lt hy)] at this
    push_cast; linear_combination this
  refine mul_respects ?_ ?_
  · rw [lamC_eqv hp hp9 (z' := ⟨(x : ℤ), (y : ℤ)⟩) (wdvd_pair hp hp9 ⟨1 - (c : ℤ), by
      show (r : ℤ) + y - x = _; exact hd'⟩ ⟨0, by ring⟩)]
    exact eqv_refl _
  · rw [show 2 * k * r + 2 * m * y = (1 + 1) * (k * r + m * y) by ring]
    refine eqv_trans (eQ_scale (P := p * 3 - 1) (S := 1) (q0 := p * 3 * 2 - 1) (by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p * 3 * 2), hH1]) _) (eQ_phW ?_)
    rw [hH1]
    refine ⟨(k : ℤ) * (1 - c), ?_⟩
    simp only [ZW.im_mul]
    push_cast at hd' ⊢
    linear_combination (k : ℤ) * hd'

/-- **The transform mod `6p`**: `Û(k, l) = 2 [k ≡ l (2)] D((k + l)/2 + kω)`. -/
theorem Uh6_TC (k l : ℕ) :
    Eqv (Uh (p * 3 * 2 - 1) (TC p) k l)
      (ofZ (if (k + l) % 2 = 0 then 2 else 0) * DRe p ⟨(((k + l) / 2 : ℕ) : ℤ), (k : ℤ)⟩) := by
  have h5 := p_ge5 hp hp9
  have hQ1 : p * 3 * 2 - 1 + 1 = p * 3 * 2 := Nat.sub_add_cancel (by omega)
  unfold Uh
  rw [hQ1]
  refine eqv_trans (esum_swap _ _ _) ?_
  refine eqv_trans (esum_respects' fun s _ => rsum hp hp9 k l s) ?_
  have hf := esum_flat (fun j y => esum (fun x => ofZ ((lamC p ⟨(x : ℤ) + ((p * 3 * j + y : ℕ) : ℤ),
    ((p * 3 * j + y : ℕ) : ℤ)⟩).re) * eQ (p * 3 * 2 - 1) (2 * k * x + (k + l) * (p * 3 * j + y))) (p * 3)) (p * 3) 2
  refine eqv_trans (eqv_symm (eqv_trans hf (esum_respects' fun s _ => ?_))) ?_
  · beta_reduce
    rw [Nat.div_add_mod]; exact eqv_refl _
  refine eqv_trans (esum_respects' fun j _ => esum_respects' fun y _ => esum_respects' fun x _ =>
    ssplit hp hp9 k l j y x) ?_
  refine eqv_trans (esum_respects' fun j _ => esum_respects' fun y _ => esum_smul _ _ _) ?_
  refine eqv_trans (esum_respects' fun j _ => esum_smul _ _ _) ?_
  refine eqv_trans (esum_mulR' _ _ _) (eqv_trans (mul_respects (sum2 (k + l)) (eqv_refl _)) ?_)
  by_cases hkl : (k + l) % 2 = 0
  · rw [if_pos hkl]
    refine mul_respects (eqv_refl _) ?_
    obtain ⟨m, hm⟩ : ∃ m, k + l = 2 * m := ⟨(k + l) / 2, by omega⟩
    rw [hm, Nat.mul_div_cancel_left m (by decide)]
    refine eqv_trans (esum_respects' fun y hy => ?_) (esum_swap _ _ _)
    exact xshear hp hp9 k m y hy
  · rw [if_neg hkl]
    exact eqv_trans (ofZ0_mul _) (eqv_symm (ofZ0_mul _))

end P5

/-! ## 4. Conjugation -/

/-- `kP` of the conjugate. -/
def kcj (k : ℕ) : ℕ := if k < 6 then (6 - k) % 6 else 6

theorem kP_cj_fin : ∀ a : ℕ, a < 3 → ∀ b : ℕ, b < 3 → kP (cjW ⟨(a : ℤ), (b : ℤ)⟩) = kcj (kTab a b) := by
  decide +kernel

theorem cjW_uW_kcj : ∀ k, k < 7 → uW (kcj k) = cjW (uW k) := by decide +kernel

theorem kP_cj (z : ZW) : kP (cjW z) = kcj (kP z) := by
  have h1 : kP (cjW z) = kP (cjW (z3 z)) := by
    refine kP_congr ?_ ?_
    · show (z.re - z.im) % 3 = (((r3 z.re : ℕ) : ℤ) - ((r3 z.im : ℕ) : ℤ)) % 3
      rw [r3_cast, r3_cast]; omega
    · show (-z.im) % 3 = (-((r3 z.im : ℕ) : ℤ)) % 3
      rw [r3_cast]; omega
  rw [h1, kP_cj_fin _ (r3_lt _) _ (r3_lt _)]
  rfl

theorem wdvd_cj {l : ℤ} {z : ZW} (h : WDvd l z) : WDvd l (cjW z) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨cjW w, by rw [hw, cjW_mul, cjW_intCast]⟩

/-- **Conjugation permutes the box.** -/
theorem bsumW_cj {q : ℕ} (hq : 0 < q) (G : ZW → Cx) :
    Eqv (bsumW q (fun β => G (mdW q (cjW β)))) (bsumW q G) := by
  have inv : ∀ x y : ℕ, x < q → y < q →
      mdP q (cjW ⟨((mdP q (cjW ⟨(x : ℤ), (y : ℤ)⟩).re : ℕ) : ℤ), ((mdP q (cjW ⟨(x : ℤ), (y : ℤ)⟩).im : ℕ) : ℤ)⟩).re = x ∧
      mdP q (cjW ⟨((mdP q (cjW ⟨(x : ℤ), (y : ℤ)⟩).re : ℕ) : ℤ), ((mdP q (cjW ⟨(x : ℤ), (y : ℤ)⟩).im : ℕ) : ℤ)⟩).im = y := by
    intro x y hx hy
    have e : mdW q (cjW (mdW q (cjW ⟨x, y⟩))) = ⟨x, y⟩ := by
      refine mdW_eq hx hy ?_
      have e : cjW (mdW q (cjW ⟨x, y⟩)) - ⟨x, y⟩ = cjW (mdW q (cjW ⟨x, y⟩) - cjW ⟨x, y⟩) := by
        rw [cjW_sub, cjW_cjW]
      rw [e]
      exact wdvd_cj (mdW_dvd hq _)
    exact ⟨Int.natCast_inj.mp (congrArg ZW.re e), Int.natCast_inj.mp (congrArg ZW.im e)⟩
  have hP := bsum_perm q (fun (a b : ℕ) => G ⟨(a : ℤ), (b : ℤ)⟩)
    (fun (x y : ℕ) => mdP q (cjW ⟨(x : ℤ), (y : ℤ)⟩).re) (fun (x y : ℕ) => mdP q (cjW ⟨(x : ℤ), (y : ℤ)⟩).im)
    (fun (x y : ℕ) => mdP q (cjW ⟨(x : ℤ), (y : ℤ)⟩).re) (fun (x y : ℕ) => mdP q (cjW ⟨(x : ℤ), (y : ℤ)⟩).im)
    (fun x y _ _ => ⟨md_lt hq _, md_lt hq _⟩) (fun x y _ _ => ⟨md_lt hq _, md_lt hq _⟩)
    (fun x y hx hy => by have := inv x y hx hy; beta_reduce; exact this)
    (fun x y hx hy => by have := inv x y hx hy; beta_reduce; exact this)
  exact hP

theorem bsum_add2 (M : ℕ) (F G : ℕ → ℕ → Cx) :
    Eqv (bsum M (fun x y => F x y + G x y)) (bsum M F + bsum M G) := by
  unfold QG.bsum
  exact eqv_trans (esum_respects' fun x _ => esum_add2 _ _ _) (esum_add2 _ _ _)

theorem ofZ_sub' (a b : ℤ) : Eqv (ofZ (a - b)) (ofZ a + -ofZ b) := by
  rw [Int.sub_eq_add_neg]
  exact eqv_trans (eqv_symm (ofZ_add _ _)) (add_respects (eqv_refl _) (ofZ_negE _))

theorem ofW_split (z : ZW) (X : Cx) : Eqv (ofW z * X) (ofZ z.re * X + Wc * (ofZ z.im * X)) :=
  CE.eqv [ofZ z.re, ofZ z.im, Wc, X] (e1 := .mul (.add (.var 0) (.mul (.var 1) (.var 2))) (.var 3))
    (e2 := .add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.mul (.var 1) (.var 3))))
    (fun v => by cering2) (fun v => by cering2)

theorem ofW_cj_split (z : ZW) (X : Cx) :
    Eqv (ofW (cjW z) * X) (ofZ z.re * X + (-ofR (R.ofQ 1) + -Wc) * (ofZ z.im * X)) := by
  show Eqv ((ofZ (z.re - z.im) + ofZ (-z.im) * Wc) * X) _
  refine eqv_trans (mul_respects (add_respects (ofZ_sub' _ _) (mul_respects (ofZ_negE _) (eqv_refl _)))
    (eqv_refl _)) ?_
  exact CE.eqv [ofZ z.re, ofZ z.im, Wc, X]
    (e1 := .mul (.add (.add (.var 0) (.neg (.var 1))) (.mul (.neg (.var 1)) (.var 2))) (.var 3))
    (e2 := .add (.mul (.var 0) (.var 3)) (.mul (.add (.neg (.const 1)) (.neg (.var 2))) (.mul (.var 1) (.var 3))))
    (fun v => by cering2) (fun v => by cering2)

section P5b

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5)
include hp hp9

/-- **`λ(β̄) = conj λ(β)`.** -/
theorem lamC_cj (z : ZW) : lamC p (cjW z) = cjW (lamC p z) := by
  unfold lamC
  rw [kP_cj, cjW_uW_kcj _ (kP_lt7 z), ← cjW_mul (uW (kP z)) z, chiI_cj hp (p3 hp hp9),
    cjW_mul (cjW (chiI p (uW (kP z) * z))) (uW (kP z))]

theorem lamC_neg1 : lamC p (-1) = -1 := by
  unfold lamC
  rw [show kP (-1) = 3 by decide, show uW 3 * -1 = ((1 : ℤ) : ZW) by decide,
    chiI_int hp (p3 hp hp9) (fun h => by have := Int.le_of_dvd (by decide) h; have := p_ge5 hp hp9; omega)]
  decide

theorem dft_split (g : ZW) : Eqv (dftW (p * 3 - 1) (lamC p) g) (DRe p g + Wc * DIm p g) := by
  have h5 := p_ge5 hp hp9
  have e : dftW (p * 3 - 1) (lamC p) g = bsumW (p * 3) (fun β => ofW (lamC p β) * phW (p * 3 - 1) (β * g)) := by
    unfold dftW; rw [Nat.sub_add_cancel (by omega : 1 ≤ p * 3)]
  rw [e]
  have hb : Eqv (bsumW (p * 3) (fun β => ofW (lamC p β) * phW (p * 3 - 1) (β * g)))
      (bsum (p * 3) (fun x y => ofZ (lamC p ⟨x, y⟩).re * phW (p * 3 - 1) (⟨x, y⟩ * g) +
        Wc * (ofZ (lamC p ⟨x, y⟩).im * phW (p * 3 - 1) (⟨x, y⟩ * g)))) :=
    bsum_respects fun x _ y _ => ofW_split _ _
  have ha := bsum_add2 (p * 3) (fun x y => ofZ (lamC p ⟨x, y⟩).re * phW (p * 3 - 1) (⟨x, y⟩ * g))
    (fun x y => Wc * (ofZ (lamC p ⟨x, y⟩).im * phW (p * 3 - 1) (⟨x, y⟩ * g)))
  have hs := bsum_smul (p * 3) Wc (fun x y => ofZ (lamC p ⟨x, y⟩).im * phW (p * 3 - 1) (⟨x, y⟩ * g))
  exact eqv_trans hb (eqv_trans ha (add_respects (eqv_refl _) hs))

/-- The transform of `conj λ`. -/
def dftC (p : ℕ) (g : ZW) : Cx := bsumW (p * 3) (fun β => ofW (cjW (lamC p β)) * phW (p * 3 - 1) (β * g))

theorem dftC_split (g : ZW) : Eqv (dftC p g) (DRe p g + (-ofR (R.ofQ 1) + -Wc) * DIm p g) := by
  have hb : Eqv (dftC p g)
      (bsum (p * 3) (fun x y => ofZ (lamC p ⟨x, y⟩).re * phW (p * 3 - 1) (⟨x, y⟩ * g) +
        (-ofR (R.ofQ 1) + -Wc) * (ofZ (lamC p ⟨x, y⟩).im * phW (p * 3 - 1) (⟨x, y⟩ * g)))) :=
    bsum_respects fun x _ y _ => ofW_cj_split _ _
  have ha := bsum_add2 (p * 3) (fun x y => ofZ (lamC p ⟨x, y⟩).re * phW (p * 3 - 1) (⟨x, y⟩ * g))
    (fun x y => (-ofR (R.ofQ 1) + -Wc) * (ofZ (lamC p ⟨x, y⟩).im * phW (p * 3 - 1) (⟨x, y⟩ * g)))
  have hs := bsum_smul (p * 3) (-ofR (R.ofQ 1) + -Wc)
    (fun x y => ofZ (lamC p ⟨x, y⟩).im * phW (p * 3 - 1) (⟨x, y⟩ * g))
  exact eqv_trans hb (eqv_trans ha (add_respects (eqv_refl _) hs))

theorem dftC_pt (g : ZW) (x y : ℕ) :
    Eqv (ofW (cjW (lamC p ⟨x, y⟩)) * phW (p * 3 - 1) (⟨x, y⟩ * g))
      (ofW (lamC p (mdW (p * 3) (cjW ⟨x, y⟩))) * phW (p * 3 - 1) (mdW (p * 3) (cjW ⟨x, y⟩) * (-cjW g))) := by
  have h5 := p_ge5 hp hp9
  have hq : 0 < p * 3 := by omega
  have hP : p * 3 - 1 + 1 = p * 3 := Nat.sub_add_cancel (by omega)
  have hd0 := mdW_dvd hq (cjW ⟨(x : ℤ), (y : ℤ)⟩)
  rw [← lamC_cj hp hp9, lamC_eqv hp hp9 (z := cjW ⟨x, y⟩) (z' := mdW (p * 3) (cjW ⟨x, y⟩)) (by
    have e : cjW ⟨(x : ℤ), (y : ℤ)⟩ - mdW (p * 3) (cjW ⟨(x : ℤ), (y : ℤ)⟩) =
      -(mdW (p * 3) (cjW ⟨(x : ℤ), (y : ℤ)⟩) - cjW ⟨(x : ℤ), (y : ℤ)⟩) := by ring
    rw [e]; exact wdvd_neg hd0)]
  refine mul_respects (eqv_refl _) (phW_congr ?_)
  rw [hP]
  have hd := wdvd_mul_right' (-cjW g) hd0
  obtain ⟨-, h2⟩ := wdvd_iff.mp hd
  generalize mdW (p * 3) (cjW ⟨(x : ℤ), (y : ℤ)⟩) = m at h2 ⊢
  have e : (⟨(x : ℤ), (y : ℤ)⟩ * g).im - (m * -cjW g).im =
      -((m - cjW ⟨(x : ℤ), (y : ℤ)⟩) * -cjW g).im := by
    simp only [ZW.im_mul, ZW.re_mul, ZW.im_sub, ZW.re_sub, ZW.im_neg, ZW.re_neg, cjW]; ring
  rw [e]; exact dvd_neg.mpr h2

/-- **The reflected transform**: `Σ conj λ(β) e((βγ)₂/3p) = −3p λ(γ)`. -/
theorem dftC_eq (g : ZW) : Eqv (dftC p g) (ofW (-lamC p g) * ofZ ((p * 3 : ℕ) : ℤ)) := by
  have h5 := p_ge5 hp hp9
  have hq : 0 < p * 3 := by omega
  have hP : p * 3 - 1 + 1 = p * 3 := Nat.sub_add_cancel (by omega)
  have e1 : Eqv (dftC p g) (bsumW (p * 3) (fun β => ofW (lamC p (mdW (p * 3) (cjW β))) *
      phW (p * 3 - 1) (mdW (p * 3) (cjW β) * (-cjW g)))) :=
    bsum_respects fun x _ y _ => dftC_pt hp hp9 g x y
  have e2 := bsumW_cj hq (fun β => ofW (lamC p β) * phW (p * 3 - 1) (β * (-cjW g)))
  have h2 := dftW_lamC hp hp9 hP (-cjW g)
  have e3 : dftW (p * 3 - 1) (lamC p) (-cjW g) =
      bsumW (p * 3) (fun β => ofW (lamC p β) * phW (p * 3 - 1) (β * (-cjW g))) := by
    unfold dftW; rw [hP]
  rw [e3] at h2
  refine eqv_trans e1 (eqv_trans e2 (eqv_trans h2 (mul_respects (ofW_eq ?_) (eqv_refl _))))
  rw [show -cjW g = (-1) * cjW g by ring, lamC_mul hp hp9, lamC_neg1 hp hp9, lamC_cj hp hp9]
  rw [show (-1 : ZW) * cjW (lamC p g) = cjW (-lamC p g) by rw [cjW_neg]; ring, cjW_cjW]

/-- **`(1 + 2ω) D(γ) = 3p (Re + Im) λ(γ)`.** -/
theorem DRe_eq (g : ZW) :
    Eqv ((ofR (R.ofQ 1) + ofZ 2 * Wc) * DRe p g)
      (ofZ ((p * 3 : ℕ) : ℤ) * (ofZ (lamC p g).re + ofZ (lamC p g).im)) := by
  have h5 := p_ge5 hp hp9
  have hP : p * 3 - 1 + 1 = p * 3 := Nat.sub_add_cancel (by omega)
  have h1 := eqv_trans (eqv_symm (dft_split hp hp9 g)) (dftW_lamC hp hp9 hP g)
  have h2 := eqv_trans (eqv_symm (dftC_split hp hp9 g)) (dftC_eq hp hp9 g)
  generalize DRe p g = D at h1 h2 ⊢
  generalize DIm p g = E at h1 h2
  have hc : Eqv (ofW (cjW (lamC p g))) (ofZ (lamC p g).re + -ofZ (lamC p g).im + -ofZ (lamC p g).im * Wc) := by
    show Eqv (ofZ ((lamC p g).re - (lamC p g).im) + ofZ (-(lamC p g).im) * Wc) _
    exact add_respects (ofZ_sub' _ _) (mul_respects (ofZ_negE _) (eqv_refl _))
  have hn : Eqv (ofW (-lamC p g)) (-ofZ (lamC p g).re + -ofZ (lamC p g).im * Wc) := by
    show Eqv (ofZ (-(lamC p g).re) + ofZ (-(lamC p g).im) * Wc) _
    exact add_respects (ofZ_negE _) (mul_respects (ofZ_negE _) (eqv_refl _))
  rw [show cjW (lamC p g) = cjW (lamC p g) from rfl] at h1
  generalize ofZ ((p * 3 : ℕ) : ℤ) = K at h1 h2 ⊢
  have h1' := eqv_trans h1 (mul_respects hc (eqv_refl _))
  have h2' := eqv_trans h2 (mul_respects hn (eqv_refl _))
  generalize ofZ (lamC p g).re = A at h1' h2' ⊢
  generalize ofZ (lamC p g).im = B at h1' h2' ⊢
  -- `(1 + W) h1 + W h2`
  have hcomb : Eqv ((ofR (R.ofQ 1) + ofZ 2 * Wc) * D)
      ((ofR (R.ofQ 1) + Wc) * (D + Wc * E) + Wc * (D + (-ofR (R.ofQ 1) + -Wc) * E)) :=
    CE.eqv [D, E, Wc] (e1 := .mul (.add (.const 1) (.mul (.const (ofInt 2)) (.var 2))) (.var 0))
      (e2 := .add (.mul (.add (.const 1) (.var 2)) (.add (.var 0) (.mul (.var 2) (.var 1))))
        (.mul (.var 2) (.add (.var 0) (.mul (.add (.neg (.const 1)) (.neg (.var 2))) (.var 1)))))
      (fun v => by cering2) (fun v => by cering2)
  refine eqv_trans hcomb (eqv_trans (add_respects (mul_respects (eqv_refl _) h1') (mul_respects (eqv_refl _) h2')) ?_)
  have hW := Wc_sq
  refine eqv_trans (CE.eqv [A, B, Wc, K]
    (e1 := .add (.mul (.add (.const 1) (.var 2)) (.mul (.add (.add (.var 0) (.neg (.var 1))) (.mul (.neg (.var 1)) (.var 2))) (.var 3)))
      (.mul (.var 2) (.mul (.add (.neg (.var 0)) (.mul (.neg (.var 1)) (.var 2))) (.var 3))))
    (e2 := .mul (.var 3) (.add (.add (.var 0) (.neg (.var 1))) (.add (.mul (.mul (.const (ofInt (-2))) (.var 1)) (.var 2))
      (.mul (.mul (.const (ofInt (-2))) (.var 1)) (.mul (.var 2) (.var 2))))))
    (fun v => by cering2) (fun v => by cering2)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) hW)))) ?_
  exact CE.eqv [A, B, Wc, K]
    (e1 := .mul (.var 3) (.add (.add (.var 0) (.neg (.var 1))) (.add (.mul (.mul (.const (ofInt (-2))) (.var 1)) (.var 2))
      (.mul (.mul (.const (ofInt (-2))) (.var 1)) (.add (.neg (.const 1)) (.neg (.var 2)))))))
    (e2 := .mul (.var 3) (.add (.var 0) (.var 1))) (fun v => by cering2) (fun v => by cering2)

/-! ## 5. The transform mod `24p` -/

/-- `TC p` is periodic mod `6p`. -/
theorem TC_per (r s : ℕ) : TC p r s = TC p (r % (p * 3 * 2)) (s % (p * 3 * 2)) := by
  have hr := Nat.div_add_mod r (p * 3 * 2)
  have hs := Nat.div_add_mod s (p * 3 * 2)
  generalize r / (p * 3 * 2) = c1 at hr
  generalize r % (p * 3 * 2) = r' at hr ⊢
  generalize s / (p * 3 * 2) = c2 at hs
  generalize s % (p * 3 * 2) = s' at hs ⊢
  obtain ⟨W1, hW1⟩ : ∃ W, W = p * 3 * c1 := ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W, W = p * 3 * c2 := ⟨_, rfl⟩
  have hr' : r = r' + 2 * W1 := by rw [hW1, ← hr]; ring
  have hs' : s = s' + 2 * W2 := by rw [hW2, ← hs]; ring
  unfold TC
  by_cases h : (r' + s') % 2 = 0
  · rw [if_pos (by omega), if_pos h]
    congr 1
    refine lamC_eqv hp hp9 (wdvd_pair hp hp9 ⟨(c1 : ℤ) + c2, ?_⟩ ⟨2 * (c2 : ℤ), ?_⟩)
    · have e1 : (r : ℤ) + s = 2 * (W1 + W2) + (r' + s') := by rw [hr', hs']; push_cast; ring
      have e2 : ((r' : ℤ) + s') = 2 * (((r' : ℤ) + s') / 2) := by omega
      show ((r : ℤ) + s) / 2 - ((r' : ℤ) + s') / 2 = _
      rw [e1, e2, show (2 : ℤ) * (W1 + W2) + 2 * (((r' : ℤ) + s') / 2) = 2 * (W1 + W2 + ((r' : ℤ) + s') / 2) by ring,
        Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide), hW1, hW2]
      push_cast; ring
    · show (s : ℤ) - s' = _
      rw [hs', hW2]; push_cast; ring
  · rw [if_neg (by omega), if_neg h]

/-- **The integer dual table** `V(k, l) = [4 ∣ k, 4 ∣ l, k' ≡ l' (2)] 96p (Re + Im) λ((k' + l')/2 + k'ω)`. -/
def VC (p : ℕ) (k l : ℕ) : ℤ :=
  if k % 4 = 0 ∧ l % 4 = 0 ∧ (k / 4 + l / 4) % 2 = 0 then
    96 * p * ((lamC p ⟨(((k / 4 + l / 4) / 2 : ℕ) : ℤ), ((k / 4 : ℕ) : ℤ)⟩).re +
      (lamC p ⟨(((k / 4 + l / 4) / 2 : ℕ) : ℤ), ((k / 4 : ℕ) : ℤ)⟩).im)
  else 0

/-- **The finite Fourier transform of the theta table mod `24p`**: `(1 + 2ω) Û(k, l) = V(k, l)`. -/
theorem Uh_TC (k l : ℕ) :
    Eqv ((ofR (R.ofQ 1) + ofZ 2 * Wc) * Uh (p * 3 * 2 * 4 - 1) (TC p) k l) (ofZ (VC p k l)) := by
  have h5 := p_ge5 hp hp9
  have hN : p * 3 * 2 * 4 - 1 + 1 = p * 3 * 2 * 4 := Nat.sub_add_cancel (by omega)
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (Uh_red4 hN (TC p) (TC_per hp hp9) k l)
    (mul_respects (eqv_refl _) (Uh6_TC hp hp9 (k / 4) (l / 4))))) ?_
  generalize hg : (⟨(((k / 4 + l / 4) / 2 : ℕ) : ℤ), ((k / 4 : ℕ) : ℤ)⟩ : ZW) = g
  have hD := DRe_eq hp hp9 g
  unfold VC
  rw [hg]
  by_cases h : k % 4 = 0 ∧ l % 4 = 0 ∧ (k / 4 + l / 4) % 2 = 0
  · rw [if_pos ⟨h.1, h.2.1⟩, if_pos h.2.2, if_pos h]
    refine eqv_trans (CE.eqv [ofR (R.ofQ 1) + ofZ 2 * Wc, ofZ 16, ofZ 2, DRe p g]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (e2 := .mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 3)))) (fun v => by cering2) (fun v => by cering2)) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) hD)) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (mul_respects (eqv_refl _) (ofZ_add _ _)))) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm (ofZ_mul _ _)))) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (eqv_symm (ofZ_mul _ _))) (eqv_trans (eqv_symm (ofZ_mul _ _)) ?_)
    rw [show (16 : ℤ) * (2 * (((p * 3 : ℕ) : ℤ) * ((lamC p g).re + (lamC p g).im))) =
      96 * (p : ℤ) * ((lamC p g).re + (lamC p g).im) by push_cast; ring]
    exact eqv_refl _
  · rw [if_neg h]
    by_cases h1 : k % 4 = 0 ∧ l % 4 = 0
    · rw [if_pos h1, if_neg (fun h' => h ⟨h1.1, h1.2, h'⟩)]
      refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (ofZ0_mul _))) ?_
      refine eqv_trans (mul_respects (eqv_refl _) (mul_zero_eqv _)) (eqv_trans (mul_zero_eqv _) ofZ_zero)
    · rw [if_neg h1]
      exact eqv_trans (mul_respects (eqv_refl _) (ofZ0_mul _)) (eqv_trans (mul_zero_eqv _) ofZ_zero)

end P5b

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.Uh_red4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.Uh_red4

/-- info: 'TDLean.Millennium.BSD.SX.CS.DRe_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.DRe_eq

/-- info: 'TDLean.Millennium.BSD.SX.CS.Uh_TC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.Uh_TC
