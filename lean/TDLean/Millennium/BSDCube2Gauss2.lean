import TDLean.Millennium.BSDCube2Gauss1

/-!
# Cube sums `x³ + y³ = p`, `p ≡ 2 (mod 9)`, Gauss sums II: `L(κγ') = conj λ(γ') · 3pκ`, choice-free

For a prime `p ≡ 2 (mod 9)`, `p ≠ 2`, and `λ = lamC p` (`BSDCube2Gauss1`), `κ = 1 + 2ω`:

* the `p`-part `Σ_{u,u' < p} conj χ_p(u + u'ω) e(m u'/p) = p` (`sumAK`, as `BSDCubeGauss3.sumA`; here
  `χ_p(ω) = ω`);
* by the CRT, **`dftW_oneK`**: `L(1) = 0` (the `3`-part `Σ_{β mod 3} η(β) e(2β₂/3)` vanishes) and
  **`dftW_g0`**: `L(γ₀) = p · 3κ` at `γ₀ = (1 + 6p) + 4pω` (the `3`-part is
  `Σ_{β mod 3} η(β) e((β₁ + β₂)/3) = 3κ`, kernel checks in `ℤ[ω]`);
* **`dftW_offK`**: `L(γ) = 0` unless `κ ∣ γ` (i.e. `kP γ = 6`);
* **`dftW_lamK`**: `L(κγ') = conj λ(γ') · p · 3κ` for every `γ'`, via `L(κ) = L(γ₀)`
  (`γ₁ κ ≡ γ₀ mod 3p` for the unit `γ₁ = (8k + 5) + (4k + 2)ω`, `p = 3k + 2`, with `λ(γ₁) = 1`:
  `χ_p(γ₁)² = χ_p(2k + 1) = 1`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QG (bsum bsum_respects md_eq md_dvd md_lt nat_cancel bsum_smul esum_mulM
  esum_constZ tau_alg)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-- `κ = 1 + 2ω`. -/
abbrev kapW : ZW := ⟨1, 2⟩

/-- `γ₀ = (1 + 6p) + 4pω` (`≡ 1 mod p`, `≡ κ mod 3`). -/
abbrev g0K (p : ℕ) : ZW := ⟨((1 + 6 * p : ℕ) : ℤ), ((4 * p : ℕ) : ℤ)⟩

/-- The `3`-part summand at `γ₀`. -/
def B3k (p : ℕ) (v v' : ℕ) : Cx := ofW (etaC p ⟨v, v'⟩) * eQ 2 ((v + v') % 3)

theorem B3_sum0_fin : zs (fun v => zs (fun v' => etaF2 (kP ⟨v, v'⟩) * wq ((2 * v') % 3)) 3) 3 = 0 := by
  decide +kernel

theorem B3k_sum_fin : zs (fun v => zs (fun v' => etaF2 (kP ⟨v, v'⟩) * wq ((v + v') % 3)) 3) 3 = ⟨3, 6⟩ := by
  decide +kernel

section P2

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (h2 : p ≠ 2)
include hp hp9 h2

/-! ## 1. The `3`-parts -/

theorem sumB0K : Eqv (esum (fun v => esum (fun v' => B3 p v v') 3) 3) (ofR (R.ofQ 0)) := by
  have e : ∀ v v', Eqv (B3 p v v') (ofW (etaF2 (kP ⟨v, v'⟩) * wq ((2 * v') % 3))) := fun v v' => by
    unfold B3
    rw [etaC_eqK hp hp9 h2]
    exact eqv_trans (mul_respects (eqv_refl _) (eQ3_wq (Nat.mod_lt _ (by decide)))) (eqv_symm (ofW_mul _ _))
  refine eqv_trans (esum_respects' fun v _ => esum_respects' fun v' _ => e v v') ?_
  refine eqv_trans (esum_respects' fun v _ => esum_ofW _ 3) ?_
  refine eqv_trans (esum_ofW _ 3) ?_
  rw [B3_sum0_fin]
  exact ofW_zero

theorem sumBk : Eqv (esum (fun v => esum (fun v' => B3k p v v') 3) 3) (ofW ⟨3, 6⟩) := by
  have e : ∀ v v', Eqv (B3k p v v') (ofW (etaF2 (kP ⟨v, v'⟩) * wq ((v + v') % 3))) := fun v v' => by
    unfold B3k
    rw [etaC_eqK hp hp9 h2]
    exact eqv_trans (mul_respects (eqv_refl _) (eQ3_wq (Nat.mod_lt _ (by decide)))) (eqv_symm (ofW_mul _ _))
  refine eqv_trans (esum_respects' fun v _ => esum_respects' fun v' _ => e v v') ?_
  refine eqv_trans (esum_respects' fun v _ => esum_ofW _ 3) ?_
  refine eqv_trans (esum_ofW _ 3) ?_
  rw [B3k_sum_fin]
  exact eqv_refl _

/-! ## 2. The `p`-part -/

theorem p_ndvdK {k : ℕ} (h1 : 1 ≤ k) (h2' : k < p) : ¬ (p : ℤ) ∣ (k : ℤ) := fun h => by
  have := Int.le_of_dvd (by omega) h; omega

theorem chiI_natK {k : ℕ} (h1 : 1 ≤ k) (h2' : k < p) : chiI p ⟨k, 0⟩ = 1 :=
  chiI_int (n := (k : ℤ)) hp (p3K hp hp9 h2) (p_ndvdK hp hp9 h2 h1 h2')

theorem row0K : Eqv (Rw p 0) (ofZ ((p - 2 + 1 : ℕ) : ℤ) * ofR (R.ofQ 1)) := by
  have h5 := p_ge11 hp hp9 h2
  unfold Rw
  refine eqv_trans (esum_eq_succ (m := p - 1) (by omega) _) ?_
  have h0 : Eqv (ofW (cjW (chiI p ⟨((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)⟩))) (ofR (R.ofQ 0)) := by
    rw [show (⟨((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)⟩ : ZW) = 0 from rfl, chiI_zeroK hp hp9 h2]; exact ofW_zero
  have h1 : ∀ i, i < p - 1 → Eqv (ofW (cjW (chiI p ⟨((i + 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)⟩))) (ofR (R.ofQ 1)) :=
    fun i hi => eqv_trans (ofW_eq (by show cjW (chiI p ⟨((i + 1 : ℕ) : ℤ), 0⟩) = 1; rw [chiI_natK hp hp9 h2 (by omega) (by omega)]; rfl)) ofW_one
  refine eqv_trans (add_respects h0 (esum_respects' h1)) ?_
  refine eqv_trans (zero_add' _) (eqv_trans (esum_constZ _ _) ?_)
  rw [show p - 1 = p - 2 + 1 by omega]; exact eqv_refl _

theorem row_eqK {u' : ℕ} (h1 : 1 ≤ u') (h2' : u' < p) : Eqv (Rw p u') (Rw p 1) := by
  have hp0 : 0 < p := by have := p_ge11 hp hp9 h2; omega
  have hinv := invp_mul hp u' (p_ndvdK hp hp9 h2 h1 h2')
  refine eqv_trans (eqv_symm (esum_mulM hp0 (fun u => ofW (cjW (chiI p ⟨u, u'⟩))) hinv)) ?_
  refine esum_respects' fun y _ => ofW_eq ?_
  have e : chiI p ⟨((mdP p ((u' : ℤ) * y) : ℕ) : ℤ), (u' : ℤ)⟩ = chiI p (((u' : ℤ) : ZW) * ⟨y, 1⟩) := by
    refine chiI_congr hp (p3K hp hp9 h2) ?_
    obtain ⟨c, hc⟩ := md_dvd hp0 ((u' : ℤ) * y)
    exact ⟨⟨c, 0⟩, by
      refine ZW.ext ?_ ?_ <;> simp only [ZW.re_sub, ZW.im_sub, ZW.re_mul, ZW.im_mul, re_intCast, im_intCast]
      · linear_combination hc
      · ring⟩
  show cjW (chiI p ⟨((mdP p ((u' : ℤ) * y) : ℕ) : ℤ), (u' : ℤ)⟩) = cjW (chiI p ⟨(y : ℤ), ((1 : ℕ) : ℤ)⟩)
  rw [e, chiI_mul hp (p3K hp hp9 h2), chiI_int hp (p3K hp hp9 h2) (p_ndvdK hp hp9 h2 h1 h2'), _root_.one_mul]
  rfl

theorem row_sumK : Eqv (esum (fun u' => Rw p u') p) (ofR (R.ofQ 0)) := by
  have hp0 : 0 < p := by have := p_ge11 hp hp9 h2; omega
  unfold Rw
  refine eqv_trans (esum_swap (fun u' u => ofW (cjW (chiI p ⟨u, u'⟩))) p p) ?_
  have hb := bsumW_mul hp0 (fun β => ofW (cjW (chiI p β))) (μ := uW 2) (ν := uW 4)
    (by rw [show uW 2 * uW 4 - 1 = 0 by decide]; exact wdvd_zero _)
  have hs : Eqv (bsumW p (fun β => ofW (cjW (chiI p (mdW p (uW 2 * β))))))
      (ofW (uW 4) * bsumW p (fun β => ofW (cjW (chiI p β)))) :=
    eqv_trans (bsum_respects fun x _ y _ => by
      show Eqv (ofW (cjW (chiI p (mdW p (uW 2 * ⟨x, y⟩))))) (ofW (uW 4) * ofW (cjW (chiI p ⟨x, y⟩)))
      rw [chiI_congr hp (p3K hp hp9 h2) (mdW_dvd hp0 _), chiI_mul hp (p3K hp hp9 h2), chiI_uWkK hp hp9 h2 (by decide),
        cjW_mul, show cjW (uW ((4 * 2) % 6)) = uW 4 by decide]
      exact ofW_mul _ _) (bsum_smul _ _ _)
  exact fixW_zero (Or.inr rfl) (eqv_symm (eqv_trans (eqv_symm hb) hs))

theorem sum_eAK : Eqv (esum (fun u' => eQ (p - 1) (((p + 1) / 3 * u') % p)) p) (ofR (R.ofQ 0)) := by
  have h5 := p_ge11 hp hp9 h2
  have hp0 : 0 < p := by omega
  have hm : (p : ℤ) ∣ (((p + 1) / 3 : ℕ) : ℤ) * 3 - 1 := ⟨1, by
    have : (p + 1) / 3 * 3 = p + 1 := by omega
    have h' : ((((p + 1) / 3 : ℕ) : ℤ)) * 3 = (p : ℤ) + 1 := by exact_mod_cast this
    linear_combination h'⟩
  refine eqv_trans (esum_respects' fun u' _ => ?_) (eqv_trans (esum_mulM hp0 (eQ (p - 1)) hm) ?_)
  · show Eqv _ (eQ (p - 1) (mdP p ((((p + 1) / 3 : ℕ) : ℤ) * (u' : ℤ))))
    rw [show ((((p + 1) / 3 : ℕ) : ℤ) * (u' : ℤ)) = (((p + 1) / 3 * u' : ℕ) : ℤ) by push_cast; ring, md_nat]
    exact eqv_refl _
  · have hq : p - 1 = 4 ∨ 6 ≤ p - 1 := by omega
    have := sum_eP (p - 1) (by omega)
    rwa [show p - 1 + 1 = p by omega] at this

theorem sumAK : Eqv (esum (fun u => esum (fun u' => Ap p u u') p) p) (ofZ (p : ℤ)) := by
  have h5 := p_ge11 hp hp9 h2
  have hsw := esum_swap (fun u u' => Ap p u u') p p
  refine eqv_trans hsw ?_
  have e1 : ∀ u', Eqv (esum (fun u => Ap p u u') p) (Rw p u' * eQ (p - 1) (((p + 1) / 3 * u') % p)) :=
    fun u' => esum_mulR' _ _ _
  refine eqv_trans (esum_respects' fun u' _ => e1 u') ?_
  have hE : Eqv (esum (fun i => eQ (p - 1) (((p + 1) / 3 * (i + 1)) % p)) (p - 1)) (-ofR (R.ofQ 1)) := by
    have h := eqv_trans (eqv_symm (esum_eq_succ (n := p) (m := p - 1) (by omega)
      (fun u' => eQ (p - 1) (((p + 1) / 3 * u') % p)))) (sum_eAK hp hp9 h2)
    have h0 : Eqv (eQ (p - 1) (((p + 1) / 3 * 0) % p)) (ofR (R.ofQ 1)) := by
      rw [Nat.mul_zero, Nat.zero_mod]; exact eQ_zeroP _
    generalize esum (fun i => eQ (p - 1) (((p + 1) / 3 * (i + 1)) % p)) (p - 1) = Y at h ⊢
    refine eqv_trans (CE.eqv [eQ (p - 1) (((p + 1) / 3 * 0) % p), Y] (e1 := .var 1)
      (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (fun v => by cering2) (fun v => by cering2)) ?_
    refine eqv_trans (add_respects h (neg_respects h0)) ?_
    exact CE.eqv [] (e1 := .add (.const 0) (.neg (.const 1))) (e2 := .neg (.const 1))
      (fun v => by cering2) (fun v => by cering2)
  have hτ : Eqv (esum (fun u' => Rw p u' * eQ (p - 1) (((p + 1) / 3 * u') % p)) p) (Rw p 0 + -Rw p 1) := by
    refine eqv_trans (esum_eq_succ (m := p - 1) (by omega) _) ?_
    have h0 : Eqv (eQ (p - 1) (((p + 1) / 3 * 0) % p)) (ofR (R.ofQ 1)) := by
      rw [Nat.mul_zero, Nat.zero_mod]; exact eQ_zeroP _
    refine eqv_trans (add_respects (mul_respects (eqv_refl _) h0) (esum_respects' fun i hi =>
      mul_respects (row_eqK hp hp9 h2 (u' := i + 1) (by omega) (by omega)) (eqv_refl _))) ?_
    refine eqv_trans (add_respects (eqv_refl _) (eqv_trans (esum_smul _ _ _) (mul_respects (eqv_refl _) hE))) ?_
    exact CE.eqv [Rw p 0, Rw p 1] (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.neg (.const 1))))
      (e2 := .add (.var 0) (.neg (.var 1))) (fun v => by cering2) (fun v => by cering2)
  have hS : Eqv (Rw p 0 + ofZ ((p - 2 + 1 : ℕ) : ℤ) * Rw p 1) (ofR (R.ofQ 0)) := by
    refine eqv_trans ?_ (row_sumK hp hp9 h2)
    refine eqv_symm (eqv_trans (esum_eq_succ (m := p - 1) (by omega) _) (add_respects (eqv_refl _) ?_))
    refine eqv_trans (esum_respects' fun i hi => row_eqK hp hp9 h2 (u' := i + 1) (by omega) (by omega)) ?_
    refine eqv_trans (esum_constZ _ _) ?_
    rw [show p - 1 = p - 2 + 1 by omega]; exact eqv_refl _
  have := tau_alg (p - 2) (row0K hp hp9 h2) hS hτ
  refine eqv_trans this ?_
  rw [show p - 2 + 2 = p by omega]
  exact CE.eqv [ofZ (p : ℤ)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
    (fun v => by cering2) (fun v => by cering2)

/-! ## 3. The CRT -/

theorem lam_splitK (r s : ℕ) :
    lamC p ⟨r, s⟩ = etaC p ⟨(r % 3 : ℕ), (s % 3 : ℕ)⟩ * cjW (chiI p ⟨(r % p : ℕ), (s % p : ℕ)⟩) := by
  have hp3 := p3K hp hp9 h2
  rw [lamC_eq hp hp3, etaC_eqK hp hp9 h2, etaC_eqK hp hp9 h2, kP_congr (z' := ⟨(r % 3 : ℕ), (s % 3 : ℕ)⟩)
    (by show (r : ℤ) % 3 = ((r % 3 : ℕ) : ℤ) % 3; omega) (by show (s : ℤ) % 3 = ((s % 3 : ℕ) : ℤ) % 3; omega)]
  congr 2
  refine chiI_congr hp hp3 (wdvd_iff.mpr ⟨⟨(r / p : ℕ), ?_⟩, ⟨(s / p : ℕ), ?_⟩⟩)
  · show (r : ℤ) - ((r % p : ℕ) : ℤ) = (p : ℤ) * ((r / p : ℕ) : ℤ)
    have h := Nat.div_add_mod r p
    generalize r / p = a at h ⊢; generalize r % p = b at h ⊢; subst h; push_cast; ring
  · show (s : ℤ) - ((s % p : ℕ) : ℤ) = (p : ℤ) * ((s / p : ℕ) : ℤ)
    have h := Nat.div_add_mod s p
    generalize s / p = a at h ⊢; generalize s % p = b at h ⊢; subst h; push_cast; ring

theorem split_eQK {P : ℕ} (hP : P + 1 = p * 3) (n : ℕ) :
    Eqv (eQ P n) (eQ (p - 1) (((p + 1) / 3 * n) % p) * eQ 2 ((2 * n) % 3)) := by
  have h5 := p_ge11 hp hp9 h2
  have h0 : P + 1 = (p - 1 + 1) * (2 + 1) := by rw [hP, Nat.sub_add_cancel (by omega)]
  have hb : (((p - 1 + 1) * (2 + 1) : ℕ) : ℤ) ∣ (((2 + 1) * ((p + 1) / 3) + (p - 1 + 1) * 2 : ℕ) : ℤ) - 1 := by
    rw [Nat.sub_add_cancel (by omega)]
    have hm : 3 * ((p + 1) / 3) = p + 1 := by omega
    exact ⟨1, by
      have h' : (((2 + 1) * ((p + 1) / 3) + p * 2 : ℕ) : ℤ) = ((p * (2 + 1) : ℕ) : ℤ) + 1 := by
        rw [show (2 + 1) * ((p + 1) / 3) + p * 2 = p * (2 + 1) + 1 by omega]; push_cast; ring
      rw [h']; ring⟩
  have e3 := Cx.eQ_splitN (p - 1) 2 P ((p + 1) / 3) 2 h0 hb n
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), show 2 + 1 = 3 from rfl] at e3
  exact e3

theorem pt_split1K {P : ℕ} (hP : P + 1 = p * 3) {r s : ℕ} (hs : s < P + 1) :
    Eqv (ofW (lamC p ⟨r, s⟩) * phW P (⟨r, s⟩ * 1)) (Ap p (r % p) (s % p) * B3 p (r % 3) (s % 3)) := by
  have e2 : Eqv (phW P (⟨r, s⟩ * 1)) (eQ P s) := by
    unfold phW
    rw [_root_.mul_one, show (⟨(r : ℤ), (s : ℤ)⟩ : ZW).im = (s : ℤ) from rfl, md_eq hs ⟨0, by ring⟩]
    exact eqv_refl _
  rw [lam_splitK hp hp9 h2]
  refine eqv_trans (mul_respects (ofW_mul _ _) (eqv_trans e2 (split_eQK hp hp9 h2 hP s))) ?_
  unfold Ap B3
  rw [nat_mod_mul ((p + 1) / 3) s p, nat_mod_mul 2 s 3]
  exact CE.eqv [ofW (etaC p ⟨(r % 3 : ℕ), (s % 3 : ℕ)⟩), ofW (cjW (chiI p ⟨(r % p : ℕ), (s % p : ℕ)⟩)),
      eQ (p - 1) (((p + 1) / 3 * (s % p)) % p), eQ 2 ((2 * (s % 3)) % 3)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) (fun v => by cering2) (fun v => by cering2)

theorem mod_g0p (r s : ℕ) :
    ((p + 1) / 3 * (4 * p * r + (1 + 2 * p) * s)) % p = ((p + 1) / 3 * (s % p)) % p := by
  rw [show (p + 1) / 3 * (4 * p * r + (1 + 2 * p) * s) = (p + 1) / 3 * s + p * ((p + 1) / 3 * (4 * r + 2 * s)) by ring,
    Nat.add_mul_mod_self_left, nat_mod_mul]

theorem mod_g03 (r s : ℕ) : (2 * (4 * p * r + (1 + 2 * p) * s)) % 3 = (r % 3 + s % 3) % 3 := by
  obtain ⟨k, hk⟩ : ∃ k, p = 3 * k + 2 := ⟨p / 3, by have := p3K hp hp9 h2; omega⟩
  rw [show 2 * (4 * p * r + (1 + 2 * p) * s) = 3 * (8 * k * r + 5 * r + 3 * s + 4 * k * s) + (r + s) by
    rw [hk]; ring]
  generalize 8 * k * r + 5 * r + 3 * s + 4 * k * s = X
  omega

theorem pt_split0K {P : ℕ} (hP : P + 1 = p * 3) (r s : ℕ) :
    Eqv (ofW (lamC p ⟨r, s⟩) * phW P (⟨r, s⟩ * g0K p)) (Ap p (r % p) (s % p) * B3k p (r % 3) (s % 3)) := by
  have e2 : Eqv (phW P (⟨r, s⟩ * g0K p)) (eQ P (4 * p * r + (1 + 2 * p) * s)) := by
    unfold phW
    have e : (⟨(r : ℤ), (s : ℤ)⟩ * g0K p).im = ((4 * p * r + (1 + 2 * p) * s : ℕ) : ℤ) := by
      simp only [ZW.im_mul, ZW.re_mul]; push_cast; ring
    rw [e, md_nat]
    exact eqv_symm (eQ_mod P _)
  rw [lam_splitK hp hp9 h2]
  refine eqv_trans (mul_respects (ofW_mul _ _) (eqv_trans e2 (split_eQK hp hp9 h2 hP _))) ?_
  unfold Ap B3k
  rw [mod_g0p hp hp9 h2, mod_g03 hp hp9 h2]
  exact CE.eqv [ofW (etaC p ⟨(r % 3 : ℕ), (s % 3 : ℕ)⟩), ofW (cjW (chiI p ⟨(r % p : ℕ), (s % p : ℕ)⟩)),
      eQ (p - 1) (((p + 1) / 3 * (s % p)) % p), eQ 2 ((r % 3 + s % 3) % 3)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) (fun v => by cering2) (fun v => by cering2)

/-- **`L(1) = 0`.** -/
theorem dftW_oneK {P : ℕ} (hP : P + 1 = p * 3) : Eqv (dftW P (lamC p) 1) (ofR (R.ofQ 0)) := by
  unfold dftW bsumW QG.bsum
  refine eqv_trans (esum_respects' fun r _ => esum_respects' fun s hs => pt_split1K hp hp9 h2 hP hs) ?_
  rw [hP]
  refine eqv_trans (crt_prodK hp (p_dvd_three_falseK hp hp9 h2) (Ap p) (B3 p)) ?_
  refine eqv_trans (mul_respects (sumAK hp hp9 h2) (sumB0K hp hp9 h2)) (mul_zero_eqv _)

/-- **`L(γ₀) = p · 3κ`.** -/
theorem dftW_g0 {P : ℕ} (hP : P + 1 = p * 3) : Eqv (dftW P (lamC p) (g0K p)) (ofZ (p : ℤ) * ofW ⟨3, 6⟩) := by
  unfold dftW bsumW QG.bsum
  refine eqv_trans (esum_respects' fun r _ => esum_respects' fun s _ => pt_split0K hp hp9 h2 hP r s) ?_
  rw [hP]
  refine eqv_trans (crt_prodK hp (p_dvd_three_falseK hp hp9 h2) (Ap p) (B3k p)) ?_
  exact mul_respects (sumAK hp hp9 h2) (sumBk hp hp9 h2)

/-! ## 4. The transform -/

/-- **`L(γ) = 0` unless `κ ∣ γ`.** -/
theorem dftW_offK {P : ℕ} (hP : P + 1 = p * 3) {g : ZW} (hg : kP g ≠ 6) :
    Eqv (dftW P (lamC p) g) (ofR (R.ofQ 0)) := by
  obtain ⟨k, hk⟩ := lamC_isU p g
  rcases Nat.lt_or_ge k 6 with h | h
  · have hne : lamC p g ≠ 0 := by rw [hk]; exact uW_ne_zero k h
    have e := dftW_unitK hp hp9 h2 hP hne 1
    rw [_root_.mul_one] at e
    exact eqv_trans e (eqv_trans (mul_respects (eqv_refl _) (dftW_oneK hp hp9 h2 hP)) (mul_zero_eqv _))
  · have h0 : lamC p g = 0 := by rw [hk, uW_big k h]
    rcases lamC_zero_casesK hp hp9 h2 h0 with h6 | hd
    · exact absurd h6 hg
    · exact dftW_pdvdK hp hp9 h2 hP hd

/-- `γ₁ = (8k + 5) + (4k + 2)ω`, `p = 3k + 2`. -/
abbrev g1K (p : ℕ) : ZW := ⟨8 * ((p : ℤ) / 3) + 5, 4 * ((p : ℤ) / 3) + 2⟩

theorem chiI_g1 : chiI p (g1K p) = 1 := by
  have hp3 := p3K hp hp9 h2
  have h11 := p_ge11 hp hp9 h2
  have hsq : chiI p (g1K p) * chiI p (g1K p) = 1 := by
    rw [← chiI_mul hp hp3]
    show chiI p (⟨8 * ((p : ℤ) / 3) + 5, 4 * ((p : ℤ) / 3) + 2⟩ * ⟨8 * ((p : ℤ) / 3) + 5, 4 * ((p : ℤ) / 3) + 2⟩) = 1
    have hk : (p : ℤ) = 3 * ((p : ℤ) / 3) + 2 := by omega
    have hk3 : 3 ≤ (p : ℤ) / 3 := by omega
    generalize (p : ℤ) / 3 = k at hk hk3
    have e : chiI p (⟨8 * k + 5, 4 * k + 2⟩ * ⟨8 * k + 5, 4 * k + 2⟩) = chiI p (((2 * k + 1 : ℤ)) : ZW) := by
      refine chiI_congr hp hp3 ⟨⟨16 * k + 10, 16 * k + 8⟩, ?_⟩
      refine ZW.ext ?_ ?_ <;> simp only [ZW.re_sub, ZW.im_sub, ZW.re_mul, ZW.im_mul, re_intCast, im_intCast] <;>
        rw [hk] <;> ring
    rw [e]
    refine chiI_int hp hp3 (fun h => ?_)
    have := Int.le_of_dvd (by omega) h
    omega
  have hc := chiKI_cases hp hp3 (g1K p)
  unfold chiI at hsq ⊢
  rw [uW_sq_one (chiKI p (g1K p)) (by omega) hc hsq]
  rfl

theorem lamC_g1 : lamC p (g1K p) = 1 := by
  have hp3 := p3K hp hp9 h2
  rw [lamC_eq hp hp3, etaC_eqK hp hp9 h2, chiI_g1 hp hp9 h2]
  have hk : kP (g1K p) = kP ⟨2, 2⟩ := kP_congr
    (by show (8 * ((p : ℤ) / 3) + 5) % 3 = (2 : ℤ) % 3; omega)
    (by show (4 * ((p : ℤ) / 3) + 2) % 3 = (2 : ℤ) % 3; omega)
  rw [hk]
  decide

/-- **`L(κ) = p · 3κ`.** -/
theorem dftW_kap {P : ℕ} (hP : P + 1 = p * 3) : Eqv (dftW P (lamC p) kapW) (ofZ (p : ℤ) * ofW ⟨3, 6⟩) := by
  have H : LocM (P + 1) (lamC p) := by rw [hP]; exact lamC_locM hp hp9 h2
  have hne : lamC p (g1K p) ≠ 0 := by rw [lamC_g1 hp hp9 h2]; decide
  have e := dftW_unitK hp hp9 h2 hP hne kapW
  rw [lamC_g1 hp hp9 h2] at e
  have hc : Eqv (dftW P (lamC p) (g1K p * kapW)) (dftW P (lamC p) (g0K p)) := by
    refine dftW_congrM H ?_
    rw [hP]
    have hk : (p : ℤ) = 3 * ((p : ℤ) / 3) + 2 := by have := p3K hp hp9 h2; omega
    show WDvd (((p * 3 : ℕ) : ℤ)) (⟨8 * ((p : ℤ) / 3) + 5, 4 * ((p : ℤ) / 3) + 2⟩ * ⟨1, 2⟩ -
      ⟨((1 + 6 * p : ℕ) : ℤ), ((4 * p : ℕ) : ℤ)⟩)
    push_cast
    generalize (p : ℤ) / 3 = k at hk
    refine ⟨⟨-2, 0⟩, ?_⟩
    refine ZW.ext ?_ ?_ <;> simp only [ZW.re_sub, ZW.im_sub, ZW.re_mul, ZW.im_mul, re_natCast, im_natCast,
      re_intCast, im_intCast] <;> rw [hk] <;> ring
  have h1 : Eqv (ofW (cjW 1) * dftW P (lamC p) kapW) (dftW P (lamC p) kapW) := by
    rw [show cjW 1 = 1 by decide]
    refine eqv_trans (mul_respects ofW_one (eqv_refl _)) ?_
    exact CE.eqv [dftW P (lamC p) kapW] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
      (fun v => by cering2) (fun v => by cering2)
  exact eqv_trans (eqv_symm h1) (eqv_trans (eqv_symm e) (eqv_trans hc (dftW_g0 hp hp9 h2 hP)))

/-- **`L(κγ') = conj λ(γ') · p · 3κ`** for every `γ'`. -/
theorem dftW_lamK {P : ℕ} (hP : P + 1 = p * 3) (g : ZW) :
    Eqv (dftW P (lamC p) (kapW * g)) (ofW (cjW (lamC p g)) * (ofZ (p : ℤ) * ofW ⟨3, 6⟩)) := by
  obtain ⟨k, hk⟩ := lamC_isU p g
  rcases Nat.lt_or_ge k 6 with h | h
  · have hne : lamC p g ≠ 0 := by rw [hk]; exact uW_ne_zero k h
    rw [_root_.mul_comm kapW g]
    exact eqv_trans (dftW_unitK hp hp9 h2 hP hne kapW) (mul_respects (eqv_refl _) (dftW_kap hp hp9 h2 hP))
  · have h0 : lamC p g = 0 := by rw [hk, uW_big k h]
    have hz : Eqv (ofW (cjW (lamC p g)) * (ofZ (p : ℤ) * ofW ⟨3, 6⟩)) (ofR (R.ofQ 0)) := by
      rw [h0, show cjW 0 = 0 from rfl]
      exact eqv_trans (mul_respects ofW_zero (eqv_refl _)) (zero_mul_eqv _)
    refine eqv_trans ?_ (eqv_symm hz)
    rcases lamC_zero_casesK hp hp9 h2 h0 with h6 | hd
    · refine dftW_3dvdK hp hp9 h2 hP ?_
      rw [show kapW * g = (⟨0, 1⟩ : ZW) * ((⟨1, -1⟩ : ZW) * g) by
        rw [← _root_.mul_assoc]; congr 1]
      exact wdvd_mul_left _ (kP6_dvd h6)
    · exact dftW_pdvdK hp hp9 h2 hP (wdvd_mul_left _ hd)

end P2

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.dftW_oneK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.dftW_oneK

/-- info: 'TDLean.Millennium.BSD.SX.CS.dftW_g0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.dftW_g0

/-- info: 'TDLean.Millennium.BSD.SX.CS.dftW_offK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.dftW_offK

/-- info: 'TDLean.Millennium.BSD.SX.CS.dftW_lamK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.dftW_lamK
