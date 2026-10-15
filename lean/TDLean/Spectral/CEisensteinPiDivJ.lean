/-
  TDLean.Spectral.CEisensteinPiDivJ

  ORACLE: spectral-theory/CEisensteinPiDivJ.v

  WHAT IS PROVED. For `p` prime, `N(π) = p`, `3 ∣ p − 1`, `π ∣ t₀ − ω` and the cubic
  character `χ = chn p π`: `π` divides the Jacobi sum `J = Σ_t χ(t) χ(1 − t)`
  (`pi_dvd_Jsum`), hence `J` is exactly the primary associate `π u` of `π`
  (`jacobi_eq_primary`). The route, as in Rocq: integer list sums `Zsum` (`Zsum_*`,
  `fold_Zadd_perm`, `eZ_Zsum`, `econg_add`, `econg_Esum`); power sums
  `p ∣ Σ_{t<p} tᵃ` for `a < p − 1` (`power_sum`); `p ∣ Σ_{t<p} tᵃ (1 − t)ᵇ` for
  `a + b < p − 1`, by induction on `b` without binomial coefficients (`poly_sum`);
  `χ(t) ≡ t^{(p−1)/3} (mod π)` including `t = 0` (`ch_pow`, `ch_sb_pow`, `fJ_cong`).
  All 24 Rocq results (and `Zsum`) are ported.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `power_sum` is mathlib's `FiniteField.sum_pow_lt_card_sub_one` for `ZMod p`
    (`power_sum_zmod`: `Σ_{x : ZMod p} xᵃ = 0`), and the Lean proof goes through it. The Rocq
    header's claim that the bound is sharp is proved: `p ∤ Σ_{t<p} t^{p−1}` (`power_sum_top`,
    the sum is `−1` in `ZMod p`).
  * `pi_dvd_Jsum` and `jacobi_eq_primary` for mathlib's `jacobiSum χ χ` of the `MulChar`
    `chnMC` (`dvd_jacobiSum`, `jacobiSum_eq_primary`).

  FINDINGS. All true as stated, nothing vacuous. `Hp7 : 7 ≤ p` is not needed for `Zpow_cong`,
  `power_sum`, `poly_sum`, `Zsum_reindex0`, `cgmod0` (only `p` prime, or nothing); those are
  stated without it (Rocq's section variable is kept only where used). Rocq's own
  `mulmod_perm0` duplicates `CycIndex.mulmod_perm0`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinJPrimary
import TDLean.Spectral.PrimitiveRoot
import Mathlib.FieldTheory.Finite.Basic

namespace TDLean.Spectral.CEisensteinPiDivJ

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinCubicFun TDLean.Spectral.CEisensteinSum
  TDLean.Spectral.CEisensteinJacobi TDLean.Spectral.CEisensteinGcd
open TDLean.Spectral.CEisensteinUnits (edvd eunit eunit_iff_isUnit edvd_iff_dvd)
open TDLean.Spectral.CEisensteinNormJ (sb fJ cg sb_lt cg_sb JsumF eZ_add Jsum_eq_jacobiSum)
open TDLean.Spectral.CEisensteinPrimary (primary primaryQA primary_iff primary_prime)

/-! ## A. integer-valued sums over a list of indices -/

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : Zsum. -/
def Zsum (f : ℕ → ℤ) (l : List ℕ) : ℤ := (l.map f).foldr (· + ·) 0

/-- `Zsum` is mathlib's list sum. -/
theorem Zsum_eq (f : ℕ → ℤ) (l : List ℕ) : Zsum f l = (l.map f).sum := by
  rw [Zsum, List.sum_eq_foldr]

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : Zsum_nil. -/
theorem Zsum_nil (f : ℕ → ℤ) : Zsum f [] = 0 := rfl

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : Zsum_cons. -/
theorem Zsum_cons (f : ℕ → ℤ) (x : ℕ) (l : List ℕ) : Zsum f (x :: l) = f x + Zsum f l := rfl

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : Zsum_ext. -/
theorem Zsum_ext (f h : ℕ → ℤ) (l : List ℕ) (He : ∀ x ∈ l, f x = h x) : Zsum f l = Zsum h l := by
  unfold Zsum; rw [List.map_congr_left He]

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : Zsum_sub. -/
theorem Zsum_sub (f h : ℕ → ℤ) (l : List ℕ) :
    Zsum (fun x => f x - h x) l = Zsum f l - Zsum h l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [Zsum_cons, Zsum_cons, Zsum_cons, ih]; ring

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : Zsum_scale. -/
theorem Zsum_scale (c : ℤ) (f : ℕ → ℤ) (l : List ℕ) :
    Zsum (fun x => c * f x) l = c * Zsum f l := by
  induction l with
  | nil => simp [Zsum_nil]
  | cons x l ih => rw [Zsum_cons, Zsum_cons, ih]; ring

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : Zsum_const. -/
theorem Zsum_const (c : ℤ) (l : List ℕ) : Zsum (fun _ => c) l = (l.length : ℤ) * c := by
  induction l with
  | nil => simp [Zsum_nil]
  | cons x l ih => rw [Zsum_cons, ih, List.length_cons]; push_cast; ring

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : Zsum_dvd_diff. -/
theorem Zsum_dvd_diff (d : ℤ) (f h : ℕ → ℤ) (l : List ℕ) (He : ∀ x ∈ l, d ∣ f x - h x) :
    d ∣ Zsum f l - Zsum h l := by
  rw [← Zsum_sub, Zsum_eq]
  exact List.dvd_sum fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact He x hx

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : fold_Zadd_perm. -/
theorem fold_Zadd_perm (l1 l2 : List ℤ) (H : l1.Perm l2) :
    l1.foldr (· + ·) 0 = l2.foldr (· + ·) 0 := by
  rw [← List.sum_eq_foldr, ← List.sum_eq_foldr]; exact H.sum_eq

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : eZ_Zsum. The bridge to `ℤ[ω]`-valued sums. -/
theorem eZ_Zsum (f : ℕ → ℤ) (l : List ℕ) : Esum (fun t => eZ (f t)) l = eZ (Zsum f l) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [Esum_cons, ih, Zsum_cons, eZ_add]

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : econg_add. -/
theorem econg_add (π a b c d : Eis) (H1 : econg π a b) (H2 : econg π c d) :
    econg π (eadd a c) (eadd b d) := by
  unfold econg at *
  have E : esub (eadd a c) (eadd b d) = eadd (esub a b) (esub c d) := by
    apply toQA_injective; simp only [toQA_esub, toQA_eadd]; ring
  rw [E]; exact edvd_add _ _ _ H1 H2

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : econg_Esum. -/
theorem econg_Esum (π : Eis) (F G : ℕ → Eis) (l : List ℕ) (He : ∀ x ∈ l, econg π (F x) (G x)) :
    econg π (Esum F l) (Esum G l) := by
  induction l with
  | nil => exact econg_refl _ _
  | cons x l ih =>
    rw [Esum_cons, Esum_cons]
    exact econg_add _ _ _ _ _ (He x (List.mem_cons_self ..))
      (ih fun y hy => He y (List.mem_cons_of_mem _ hy))

/-! ## B. power sums over `F_p` -/

section PowerSums

variable {p : ℕ}

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : Zpow_cong. (No hypothesis on `p` needed.) -/
theorem Zpow_cong (x y : ℤ) (n : ℕ) (H : (p : ℤ) ∣ x - y) : (p : ℤ) ∣ x ^ n - y ^ n :=
  H.trans (sub_dvd_pow_sub_pow x y n)

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : mulmod_perm0. (= `CycIndex.mulmod_perm0`.) -/
theorem mulmod_perm0 (Hp : p.Prime) (g : ℕ) (Hg : ¬ p ∣ g) :
    (List.map (fun x => (g * x) % p) (List.range' 0 p)).Perm (List.range' 0 p) :=
  CycIndex.mulmod_perm0 p Hp.one_lt.le Hp g Hg

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : Zsum_reindex0. -/
theorem Zsum_reindex0 (Hp : p.Prime) (f : ℕ → ℤ) (g : ℕ) (Hg : ¬ p ∣ g) :
    Zsum f (List.range' 0 p) = Zsum (fun x => f ((g * x) % p)) (List.range' 0 p) := by
  rw [Zsum_eq, Zsum_eq, ← ((mulmod_perm0 Hp g Hg).map f).sum_eq, List.map_map]
  rfl

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : cgmod0. -/
theorem cgmod0 (a : ℕ) : (p : ℤ) ∣ ((a % p : ℕ) : ℤ) - a :=
  CEisensteinNormJ.cg_mod a

/-- A list sum over `seq 0 p` is a sum over `ZMod p`. -/
theorem sum_range'_zmod [NeZero p] {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ((List.range' 0 p).map F).sum = ∑ x : ZMod p, F x.val := by
  rw [← List.sum_toFinset _ List.nodup_range']
  have hfs : (List.range' 0 p).toFinset = Finset.range p := by
    ext k; simp [List.mem_range'_1]
  rw [hfs]
  refine Finset.sum_nbij' (fun n : ℕ => (n : ZMod p)) ZMod.val (by simp)
    (fun x _ => Finset.mem_range.2 (ZMod.val_lt x)) (fun n hn => ?_)
    (fun x _ => ZMod.natCast_zmod_val x) (fun n hn => ?_)
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hn)]
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hn)]

/-- `Zsum` over `seq 0 p`, read in `ZMod p`, is a sum over the field. -/
theorem cast_Zsum (Hp : p.Prime) (f : ℕ → ℤ) :
    haveI : NeZero p := ⟨Hp.ne_zero⟩
    ((Zsum f (List.range' 0 p) : ℤ) : ZMod p) = ∑ x : ZMod p, ((f x.val : ℤ) : ZMod p) := by
  haveI : NeZero p := ⟨Hp.ne_zero⟩
  rw [Zsum_eq, Int.cast_list_sum, List.map_map]
  exact sum_range'_zmod _

/-- `power_sum` in `ZMod p`: mathlib's `FiniteField.sum_pow_lt_card_sub_one`. -/
theorem power_sum_zmod [NeZero p] (Hp : p.Prime) (a : ℕ) (Ha : a < p - 1) :
    ∑ x : ZMod p, x ^ a = 0 := by
  haveI := Fact.mk Hp
  exact FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) a (by rw [ZMod.card]; exact Ha)

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : power_sum.
`p ∣ Σ_{t<p} tᵃ` for `a < p − 1` (`7 ≤ p` is not needed). -/
theorem power_sum (Hp : p.Prime) (a : ℕ) (Ha : a < p - 1) :
    (p : ℤ) ∣ Zsum (fun t => (t : ℤ) ^ a) (List.range' 0 p) := by
  haveI : NeZero p := ⟨Hp.ne_zero⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, cast_Zsum Hp]
  simpa using power_sum_zmod Hp a Ha

/-- The degree bound of `power_sum` is sharp: at `a = p − 1` the sum is `−1` mod `p`. -/
theorem power_sum_top (Hp : p.Prime) :
    ¬ (p : ℤ) ∣ Zsum (fun t => (t : ℤ) ^ (p - 1)) (List.range' 0 p) := by
  haveI := Fact.mk Hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, cast_Zsum Hp]
  simp only [Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h : ∀ x : ZMod p, x ^ (p - 1) = if x = 0 then 0 else 1 := by
    intro x
    split_ifs with hx
    · rw [hx, zero_pow (by have := Hp.two_le; omega)]
    · exact ZMod.pow_card_sub_one_eq_one hx
  simp only [h, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_one]
  rw [show (Finset.univ.filter fun x : ZMod p => ¬ x = 0) = Finset.univ.erase 0 by
      ext; simp, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card, Nat.cast_sub Hp.one_lt.le, ZMod.natCast_self, zero_sub]
  rw [Nat.cast_one]; exact neg_ne_zero.2 one_ne_zero

/-! ## C. low-degree polynomial sums vanish -/

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : poly_sum.
`p ∣ Σ_{t<p} tᵃ (1 − t)ᵇ` for `a + b < p − 1`, by induction on `b`. -/
theorem poly_sum (Hp : p.Prime) (b a : ℕ) (Hab : a + b < p - 1) :
    (p : ℤ) ∣ Zsum (fun t => (t : ℤ) ^ a * (1 - (t : ℤ)) ^ b) (List.range' 0 p) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one]
    exact power_sum Hp a (by omega)
  | succ b ih =>
    rw [Zsum_ext _ (fun t => (t : ℤ) ^ a * (1 - (t : ℤ)) ^ b
        - (t : ℤ) ^ (a + 1) * (1 - (t : ℤ)) ^ b) _ fun x _ => by ring, Zsum_sub]
    exact dvd_sub (ih a (by omega)) (ih (a + 1) (by omega))

end PowerSums

/-! ## D. `π` divides the Jacobi sum -/

section PiDivJ

variable {p : ℕ} {π : Eis} {t0 : ℤ}

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : kk_spec. -/
theorem kk_spec (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) : p - 1 = 3 * ((p - 1) / 3) ∧ 2 ≤ (p - 1) / 3 := by
  omega

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : Hpip. -/
theorem Hpip (Hn : enorm π = p) : edvd π (eZ p) := pi_dvd_p π p Hn

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : ch_pow. `χ(t) ≡ t^{(p−1)/3}`, also at `0`. -/
theorem ch_pow (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (t : ℕ) (Htp : t < p) :
    econg π (chn p π t) (eZ ((t : ℤ) ^ ((p - 1) / 3))) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · rw [CEisensteinJacobi.chn_zero Hp Hn, Nat.cast_zero, zero_pow (by omega)]
    exact econg_refl _ _
  · have Hnd : ¬ edvd π (eZ (t : ℤ)) := pi_ndvd_small Hp Hn t ⟨ht0, by omega⟩
    have H := chiv_cong Hp Hp7 Hdiv Hn Ht (eZ (t : ℤ)) Hnd
    rw [epow_eZ] at H
    exact econg_sym _ _ _ H

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : ch_sb_pow. -/
theorem ch_sb_pow (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (t : ℕ) (Htp : t < p) :
    econg π (chn p π (sb p t)) (eZ ((1 - (t : ℤ)) ^ ((p - 1) / 3))) := by
  refine econg_trans π _ _ _ (ch_pow Hp Hp7 Hdiv Hn Ht (sb p t) (sb_lt Hp7 t)) ?_
  exact econg_eZ_of_dvd Hp Hn _ _ (Zpow_cong _ _ _ (cg_sb t Htp.le))

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : fJ_cong. -/
theorem fJ_cong (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (t : ℕ) (Htp : t < p) :
    econg π (fJ p π t)
      (eZ ((t : ℤ) ^ ((p - 1) / 3) * (1 - (t : ℤ)) ^ ((p - 1) / 3))) := by
  rw [fJ, eZ_mul]
  exact econg_mul _ _ _ _ _ (ch_pow Hp Hp7 Hdiv Hn Ht t Htp) (ch_sb_pow Hp Hp7 Hdiv Hn Ht t Htp)

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : pi_dvd_Jsum. **`π ∣ J`.** -/
theorem pi_dvd_Jsum (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) : edvd π (Jsum p π) := by
  set k := (p - 1) / 3
  set W := Zsum (fun t => (t : ℤ) ^ k * (1 - (t : ℤ)) ^ k) (List.range' 0 p)
  have HJ : econg π (Jsum p π) (eZ W) := by
    rw [← JsumF Hp Hp7 Hn, ← eZ_Zsum]
    exact econg_Esum π _ _ _ fun x hx =>
      fJ_cong Hp Hp7 Hdiv Hn Ht x (by rw [List.mem_range'_1] at hx; omega)
  have HW : (p : ℤ) ∣ W := poly_sum Hp k k (by omega)
  have HdW : edvd π (eZ W) := (int_cong_iff π p W ((EuclidPrimes.zprime_natCast_iff p).2 Hp) Hn
    (Hpip Hn)).2 HW
  have E : Jsum p π = eadd (esub (Jsum p π) (eZ W)) (eZ W) := by
    apply toQA_injective; simp only [toQA_eadd, toQA_esub]; ring
  rw [E]
  exact edvd_add _ _ _ HJ HdW

/-! ## E. the Jacobi sum is the primary prime -/

/-- ORACLE: spectral-theory/CEisensteinPiDivJ.v : jacobi_eq_primary.
`J = π u` for the unique unit `u` making `π u` primary. -/
theorem jacobi_eq_primary (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) :
    ∃ u, eunit u ∧ primary (emul π u) ∧ Jsum p π = emul π u := by
  obtain ⟨u, hu, hpr, -⟩ := primary_prime π p ((EuclidPrimes.zprime_natCast_iff p).2 Hp)
    (by omega) Hn
  exact ⟨u, hu, hpr,
    CEisensteinJPrimary.Jsum_eq_primary Hp Hp7 Hdiv Hn Ht u hu hpr
      (pi_dvd_Jsum Hp Hp7 Hdiv Hn Ht)⟩

/-! ## mathlib: the statements for `jacobiSum χ χ` -/

/-- **`π ∣ J(χ, χ)`** for mathlib's Jacobi sum of the cubic character `chnMC`. -/
theorem dvd_jacobiSum [NeZero p] (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1)
    (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom)) :
    toQA π ∣ jacobiSum (chnMC Hp Hp7 Hdiv Hn Ht) (chnMC Hp Hp7 Hdiv Hn Ht) := by
  rw [← Jsum_eq_jacobiSum Hp Hp7 Hdiv Hn Ht, ← edvd_iff_dvd]
  exact pi_dvd_Jsum Hp Hp7 Hdiv Hn Ht

/-- **`J(χ, χ) = π u`** with `u` a unit and `π u` primary, for mathlib's `jacobiSum`. -/
theorem jacobiSum_eq_primary [NeZero p] (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1)
    (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom)) :
    ∃ u : EisQA, IsUnit u ∧ primaryQA (toQA π * u) ∧
      jacobiSum (chnMC Hp Hp7 Hdiv Hn Ht) (chnMC Hp Hp7 Hdiv Hn Ht) = toQA π * u := by
  obtain ⟨u, hu, hpr, hJ⟩ := jacobi_eq_primary Hp Hp7 Hdiv Hn Ht
  refine ⟨toQA u, (eunit_iff_isUnit u).1 hu, ?_, ?_⟩
  · rw [← toQA_emul, ← primary_iff]; exact hpr
  · rw [← Jsum_eq_jacobiSum Hp Hp7 Hdiv Hn Ht, hJ, toQA_emul]

end PiDivJ

end TDLean.Spectral.CEisensteinPiDivJ
