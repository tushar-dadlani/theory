import TDLean.Millennium.BSDCubeGauss2

/-!
# Cube sums `x³ + y³ = p`, Gauss sums III: `L(1) = 3p` for `p ≡ 5 (mod 9)`, choice-free

For a prime `p ≡ 5 (mod 9)` and `λ = lamC p` (`BSDCubeGauss2`),

    L(1) = Σ_{x,y < 3p} λ(x + yω) e(y/3p) = 3p                      (`dftW_one`),

so with `dftW_eq` (`BSDCubeGauss1`), **`dftW_lamC`**: `L(γ) = 3p · conj λ(γ)` for every `γ`.

The proof: `λ = η · conj χ_p` with `η` periodic mod `3` and `χ_p` mod `p`, and the CRT
(`crt_prodK`, `eQ_splitN` with `3·(p+1)/3 + 2p ≡ 1 mod 3p`) splits `L(1)` into

* the `p`-part `S_p = Σ_{u,u' < p} conj χ_p(u + u'ω) e(m u'/p)`, `m = (p+1)/3`: with the row sums
  `R(u') = Σ_u conj χ_p(u + u'ω)`, `R(0) = p − 1` (`χ_p = 1` on `𝔽_p^×`), `R(u') = R(1)` for
  `u' ≢ 0` (scaling a row), `Σ R = 0` (`β ↦ ωβ`, `χ_p(ω) = ω² ≠ 1`), so `R(1) = −1` and
  `S_p = R(0) − R(1) = p` (`QG.tau_alg`);
* the `3`-part `Σ_{v,v' < 3} η(v + v'ω) e(2v'/3) = 3` (a kernel check in `ℤ[ω]`, `e(1/3) = ω`).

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

/-! ## 1. Finite sums in `ℤ[ω]` -/

/-- `Σ_{i<n} f(i)` in `ℤ[ω]`. -/
def zs (f : ℕ → ZW) : ℕ → ZW
  | 0 => 0
  | n + 1 => zs f n + f n

theorem esum_ofW (f : ℕ → ZW) : ∀ n, Eqv (esum (fun i => ofW (f i)) n) (ofW (zs f n))
  | 0 => eqv_symm ofW_zero
  | n + 1 => eqv_trans (add_respects (esum_ofW f n) (eqv_refl _)) (eqv_symm (ofW_add _ _))

/-- `e(m/3) = ω^m`. -/
def wq (m : ℕ) : ZW := if m = 0 then 1 else if m = 1 then ⟨0, 1⟩ else ⟨-1, -1⟩

theorem ofW_om : Eqv (ofW ⟨0, 1⟩) Wc := by
  show Eqv (ofZ 0 + ofZ 1 * Wc) Wc
  refine eqv_trans (add_respects (eqv_symm ofZ_zero) (mul_respects ofZ_one (eqv_refl _))) ?_
  exact CE.eqv [Wc] (e1 := .add (.const 0) (.mul (.const 1) (.var 0))) (e2 := .var 0)
    (fun v => by cering2) (fun v => by cering2)

theorem eQ3_wq {m : ℕ} (hm : m < 3) : Eqv (eQ 2 m) (ofW (wq m)) := by
  match m, hm with
  | 0, _ => exact eqv_trans (eQ_zeroP 2) (eqv_symm ofW_one)
  | 1, _ => exact eqv_symm ofW_om
  | 2, _ =>
    refine eqv_trans (eqv_symm (eQ_mul41 2 1 1)) (eqv_trans (mul_respects (eqv_symm ofW_om) (eqv_symm ofW_om))
      (eqv_trans (eqv_symm (ofW_mul _ _)) (ofW_eq (by decide))))

theorem esum_eq_succ {n m : ℕ} (h : n = m + 1) (f : ℕ → Cx) :
    Eqv (esum f n) (f 0 + esum (fun i => f (i + 1)) m) := by
  subst h; exact esum_shift1 f m

theorem esum_mulR' (a : ℕ → Cx) (E : Cx) (n : ℕ) : Eqv (esum (fun l => a l * E) n) (esum a n * E) :=
  eqv_trans (esum_respects' fun _ _ => Cx.mul_comm _ _) (eqv_trans (esum_smul _ _ _) (Cx.mul_comm _ _))

theorem nat_mod_mul (a b p : ℕ) : (a * b) % p = (a * (b % p)) % p := by
  rw [Nat.mul_mod, Nat.mul_mod a (b % p), Nat.mod_mod]

theorem md_nat (a b : ℕ) : mdP b (a : ℤ) = a % b := by
  unfold mdP; rw [← Int.natCast_mod]; rfl

section P5

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5)
include hp hp9

/-! ## 2. The `3`-part -/

/-- The `3`-part summand. -/
def B3 (p : ℕ) (v v' : ℕ) : Cx := ofW (etaC p ⟨v, v'⟩) * eQ 2 ((2 * v') % 3)

theorem B3_sum_fin : zs (fun v => zs (fun v' => etaF (kP ⟨v, v'⟩) * wq ((2 * v') % 3)) 3) 3 = ((3 : ℤ) : ZW) := by
  decide +kernel

theorem sumB : Eqv (esum (fun v => esum (fun v' => B3 p v v') 3) 3) (ofZ 3) := by
  have e : ∀ v v', Eqv (B3 p v v') (ofW (etaF (kP ⟨v, v'⟩) * wq ((2 * v') % 3))) := fun v v' => by
    unfold B3
    rw [etaC_eq hp hp9]
    exact eqv_trans (mul_respects (eqv_refl _) (eQ3_wq (Nat.mod_lt _ (by decide)))) (eqv_symm (ofW_mul _ _))
  refine eqv_trans (esum_respects' fun v _ => esum_respects' fun v' _ => e v v') ?_
  refine eqv_trans (esum_respects' fun v _ => esum_ofW _ 3) ?_
  refine eqv_trans (esum_ofW _ 3) ?_
  rw [B3_sum_fin hp hp9]
  exact ofW_intCast 3

/-! ## 3. The `p`-part -/

/-- The row sums `R(u') = Σ_u conj χ_p(u + u'ω)`. -/
def Rw (p : ℕ) (u' : ℕ) : Cx := esum (fun u => ofW (cjW (chiI p ⟨u, u'⟩))) p

theorem p_ndvd {k : ℕ} (h1 : 1 ≤ k) (h2 : k < p) : ¬ (p : ℤ) ∣ (k : ℤ) := fun h => by
  have := Int.le_of_dvd (by omega) h; omega

theorem chiI_nat {k : ℕ} (h1 : 1 ≤ k) (h2 : k < p) : chiI p ⟨k, 0⟩ = 1 :=
  chiI_int (n := (k : ℤ)) hp (p3 hp hp9) (p_ndvd hp hp9 h1 h2)

theorem row0 : Eqv (Rw p 0) (ofZ ((p - 2 + 1 : ℕ) : ℤ) * ofR (R.ofQ 1)) := by
  have h5 := p_ge5 hp hp9
  unfold Rw
  refine eqv_trans (esum_eq_succ (m := p - 1) (by omega) _) ?_
  have h0 : Eqv (ofW (cjW (chiI p ⟨((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)⟩))) (ofR (R.ofQ 0)) := by
    rw [show (⟨((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)⟩ : ZW) = 0 from rfl, chiI_zero hp hp9]; exact ofW_zero
  have h1 : ∀ i, i < p - 1 → Eqv (ofW (cjW (chiI p ⟨((i + 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)⟩))) (ofR (R.ofQ 1)) :=
    fun i hi => eqv_trans (ofW_eq (by show cjW (chiI p ⟨((i + 1 : ℕ) : ℤ), 0⟩) = 1; rw [chiI_nat hp hp9 (by omega) (by omega)]; rfl)) ofW_one
  refine eqv_trans (add_respects h0 (esum_respects' h1)) ?_
  refine eqv_trans (zero_add' _) (eqv_trans (esum_constZ _ _) ?_)
  rw [show p - 1 = p - 2 + 1 by omega]; exact eqv_refl _

theorem row_eq {u' : ℕ} (h1 : 1 ≤ u') (h2 : u' < p) : Eqv (Rw p u') (Rw p 1) := by
  have hp0 : 0 < p := by have := p_ge5 hp hp9; omega
  have hinv := invp_mul hp u' (p_ndvd hp hp9 h1 h2)
  refine eqv_trans (eqv_symm (esum_mulM hp0 (fun u => ofW (cjW (chiI p ⟨u, u'⟩))) hinv)) ?_
  refine esum_respects' fun y _ => ofW_eq ?_
  have e : chiI p ⟨((mdP p ((u' : ℤ) * y) : ℕ) : ℤ), (u' : ℤ)⟩ = chiI p (((u' : ℤ) : ZW) * ⟨y, 1⟩) := by
    refine chiI_congr hp (p3 hp hp9) ?_
    obtain ⟨c, hc⟩ := md_dvd hp0 ((u' : ℤ) * y)
    exact ⟨⟨c, 0⟩, by
      refine ZW.ext ?_ ?_ <;> simp only [ZW.re_sub, ZW.im_sub, ZW.re_mul, ZW.im_mul, re_intCast, im_intCast]
      · linear_combination hc
      · ring⟩
  show cjW (chiI p ⟨((mdP p ((u' : ℤ) * y) : ℕ) : ℤ), (u' : ℤ)⟩) = cjW (chiI p ⟨(y : ℤ), ((1 : ℕ) : ℤ)⟩)
  rw [e, chiI_mul hp (p3 hp hp9), chiI_int hp (p3 hp hp9) (p_ndvd hp hp9 h1 h2), _root_.one_mul]
  rfl

theorem row_sum : Eqv (esum (fun u' => Rw p u') p) (ofR (R.ofQ 0)) := by
  have hp0 : 0 < p := by have := p_ge5 hp hp9; omega
  unfold Rw
  refine eqv_trans (esum_swap (fun u' u => ofW (cjW (chiI p ⟨u, u'⟩))) p p) ?_
  have hb := bsumW_mul hp0 (fun β => ofW (cjW (chiI p β))) (μ := uW 2) (ν := uW 4)
    (by rw [show uW 2 * uW 4 - 1 = 0 by decide]; exact wdvd_zero _)
  have hs : Eqv (bsumW p (fun β => ofW (cjW (chiI p (mdW p (uW 2 * β))))))
      (ofW (uW 2) * bsumW p (fun β => ofW (cjW (chiI p β)))) :=
    eqv_trans (bsum_respects fun x _ y _ => by
      show Eqv (ofW (cjW (chiI p (mdW p (uW 2 * ⟨x, y⟩))))) (ofW (uW 2) * ofW (cjW (chiI p ⟨x, y⟩)))
      rw [chiI_congr hp (p3 hp hp9) (mdW_dvd hp0 _), chiI_mul hp (p3 hp hp9), chiI_uWk hp hp9 (by decide),
        cjW_mul, show cjW (uW ((2 * 2) % 6)) = uW 2 by decide]
      exact ofW_mul _ _) (bsum_smul _ _ _)
  exact fixW_zero (Or.inl rfl) (eqv_symm (eqv_trans (eqv_symm hb) hs))

/-- The `p`-part summand. -/
def Ap (p : ℕ) (u u' : ℕ) : Cx := ofW (cjW (chiI p ⟨u, u'⟩)) * eQ (p - 1) (((p + 1) / 3 * u') % p)

theorem sum_eA : Eqv (esum (fun u' => eQ (p - 1) (((p + 1) / 3 * u') % p)) p) (ofR (R.ofQ 0)) := by
  have h5 := p_ge5 hp hp9
  have hp0 : 0 < p := by omega
  have hm : (p : ℤ) ∣ (((p + 1) / 3 : ℕ) : ℤ) * 3 - 1 := ⟨1, by
    have : (p + 1) / 3 * 3 = p + 1 := by omega
    have h' : ((((p + 1) / 3 : ℕ) : ℤ)) * 3 = (p : ℤ) + 1 := by exact_mod_cast this
    linear_combination h'⟩
  refine eqv_trans (esum_respects' fun u' _ => ?_) (eqv_trans (esum_mulM hp0 (eQ (p - 1)) hm) ?_)
  · show Eqv _ (eQ (p - 1) (mdP p ((((p + 1) / 3 : ℕ) : ℤ) * (u' : ℤ))))
    rw [show ((((p + 1) / 3 : ℕ) : ℤ) * (u' : ℤ)) = (((p + 1) / 3 * u' : ℕ) : ℤ) by push_cast; ring, md_nat]
    exact eqv_refl _
  · have hq : p - 1 = 4 ∨ 6 ≤ p - 1 := by
      have := prime_odd hp (by omega)
      omega
    have := sum_eP (p - 1) (by omega)
    rwa [show p - 1 + 1 = p by omega] at this

theorem sumA : Eqv (esum (fun u => esum (fun u' => Ap p u u') p) p) (ofZ (p : ℤ)) := by
  have h5 := p_ge5 hp hp9
  have hsw := esum_swap (fun u u' => Ap p u u') p p
  refine eqv_trans hsw ?_
  have e1 : ∀ u', Eqv (esum (fun u => Ap p u u') p) (Rw p u' * eQ (p - 1) (((p + 1) / 3 * u') % p)) :=
    fun u' => esum_mulR' _ _ _
  refine eqv_trans (esum_respects' fun u' _ => e1 u') ?_
  -- `τ = R(0) − R(1)`
  have hE : Eqv (esum (fun i => eQ (p - 1) (((p + 1) / 3 * (i + 1)) % p)) (p - 1)) (-ofR (R.ofQ 1)) := by
    have h := eqv_trans (eqv_symm (esum_eq_succ (n := p) (m := p - 1) (by omega)
      (fun u' => eQ (p - 1) (((p + 1) / 3 * u') % p)))) (sum_eA hp hp9)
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
      mul_respects (row_eq hp hp9 (u' := i + 1) (by omega) (by omega)) (eqv_refl _))) ?_
    refine eqv_trans (add_respects (eqv_refl _) (eqv_trans (esum_smul _ _ _) (mul_respects (eqv_refl _) hE))) ?_
    exact CE.eqv [Rw p 0, Rw p 1] (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.neg (.const 1))))
      (e2 := .add (.var 0) (.neg (.var 1))) (fun v => by cering2) (fun v => by cering2)
  have hS : Eqv (Rw p 0 + ofZ ((p - 2 + 1 : ℕ) : ℤ) * Rw p 1) (ofR (R.ofQ 0)) := by
    refine eqv_trans ?_ (row_sum hp hp9)
    refine eqv_symm (eqv_trans (esum_eq_succ (m := p - 1) (by omega) _) (add_respects (eqv_refl _) ?_))
    refine eqv_trans (esum_respects' fun i hi => row_eq hp hp9 (u' := i + 1) (by omega) (by omega)) ?_
    refine eqv_trans (esum_constZ _ _) ?_
    rw [show p - 1 = p - 2 + 1 by omega]; exact eqv_refl _
  have := tau_alg (p - 2) (row0 hp hp9) hS hτ
  refine eqv_trans this ?_
  rw [show p - 2 + 2 = p by omega]
  exact CE.eqv [ofZ (p : ℤ)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
    (fun v => by cering2) (fun v => by cering2)

/-! ## 4. The CRT -/

theorem pt_split {P : ℕ} (hP : P + 1 = p * 3) {r s : ℕ} (hs : s < P + 1) :
    Eqv (ofW (lamC p ⟨r, s⟩) * phW P (⟨r, s⟩ * 1)) (Ap p (r % p) (s % p) * B3 p (r % 3) (s % 3)) := by
  have h5 := p_ge5 hp hp9
  have hp3 := p3 hp hp9
  have e1 : lamC p ⟨r, s⟩ = etaC p ⟨(r % 3 : ℕ), (s % 3 : ℕ)⟩ * cjW (chiI p ⟨(r % p : ℕ), (s % p : ℕ)⟩) := by
    rw [lamC_eq hp hp3, etaC_eq hp hp9, etaC_eq hp hp9, kP_congr (z' := ⟨(r % 3 : ℕ), (s % 3 : ℕ)⟩)
      (by show (r : ℤ) % 3 = ((r % 3 : ℕ) : ℤ) % 3; omega) (by show (s : ℤ) % 3 = ((s % 3 : ℕ) : ℤ) % 3; omega)]
    congr 2
    refine chiI_congr hp hp3 (wdvd_iff.mpr ⟨⟨(r / p : ℕ), ?_⟩, ⟨(s / p : ℕ), ?_⟩⟩)
    · show (r : ℤ) - ((r % p : ℕ) : ℤ) = (p : ℤ) * ((r / p : ℕ) : ℤ)
      have h := Nat.div_add_mod r p
      generalize r / p = a at h ⊢; generalize r % p = b at h ⊢; subst h; push_cast; ring
    · show (s : ℤ) - ((s % p : ℕ) : ℤ) = (p : ℤ) * ((s / p : ℕ) : ℤ)
      have h := Nat.div_add_mod s p
      generalize s / p = a at h ⊢; generalize s % p = b at h ⊢; subst h; push_cast; ring
  have e2 : Eqv (phW P (⟨r, s⟩ * 1)) (eQ P s) := by
    unfold phW
    rw [_root_.mul_one, show (⟨(r : ℤ), (s : ℤ)⟩ : ZW).im = (s : ℤ) from rfl, md_eq hs ⟨0, by ring⟩]
    exact eqv_refl _
  have h0 : P + 1 = (p - 1 + 1) * (2 + 1) := by rw [hP, Nat.sub_add_cancel (by omega)]
  have hb : (((p - 1 + 1) * (2 + 1) : ℕ) : ℤ) ∣ (((2 + 1) * ((p + 1) / 3) + (p - 1 + 1) * 2 : ℕ) : ℤ) - 1 := by
    rw [Nat.sub_add_cancel (by omega)]
    have hm : 3 * ((p + 1) / 3) = p + 1 := by omega
    exact ⟨1, by
      have h' : (((2 + 1) * ((p + 1) / 3) + p * 2 : ℕ) : ℤ) = ((p * (2 + 1) : ℕ) : ℤ) + 1 := by
        rw [show (2 + 1) * ((p + 1) / 3) + p * 2 = p * (2 + 1) + 1 by omega]; push_cast; ring
      rw [h']; ring⟩
  have e3 := Cx.eQ_splitN (p - 1) 2 P ((p + 1) / 3) 2 h0 hb s
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), show 2 + 1 = 3 from rfl] at e3
  rw [e1]
  refine eqv_trans (mul_respects (ofW_mul _ _) (eqv_trans e2 e3)) ?_
  unfold Ap B3
  rw [nat_mod_mul ((p + 1) / 3) s p, nat_mod_mul 2 s 3]
  exact CE.eqv [ofW (etaC p ⟨(r % 3 : ℕ), (s % 3 : ℕ)⟩), ofW (cjW (chiI p ⟨(r % p : ℕ), (s % p : ℕ)⟩)),
      eQ (p - 1) (((p + 1) / 3 * (s % p)) % p), eQ 2 ((2 * (s % 3)) % 3)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) (fun v => by cering2) (fun v => by cering2)

/-- **`L(1) = 3p`.** -/
theorem dftW_one {P : ℕ} (hP : P + 1 = p * 3) : Eqv (dftW P (lamC p) 1) (ofZ ((p * 3 : ℕ) : ℤ)) := by
  unfold dftW bsumW QG.bsum
  refine eqv_trans (esum_respects' fun r _ => esum_respects' fun s hs => pt_split hp hp9 hP hs) ?_
  rw [hP]
  refine eqv_trans (crt_prodK hp (p_dvd_three_false hp hp9) (Ap p) (B3 p)) ?_
  refine eqv_trans (mul_respects (sumA hp hp9) (sumB hp hp9)) ?_
  exact eqv_trans (eqv_symm (ofZ_mul _ _)) (by push_cast; exact eqv_refl _)

/-- **`L(γ) = 3p · conj λ(γ)`** for every `γ` (root number `+1`). -/
theorem dftW_lamC {P : ℕ} (hP : P + 1 = p * 3) (g : ZW) :
    Eqv (dftW P (lamC p) g) (ofW (cjW (lamC p g)) * ofZ ((p * 3 : ℕ) : ℤ)) := by
  have H : LocW (P + 1) (lamC p) := by rw [hP]; exact lamC_loc hp hp9
  exact eqv_trans (dftW_eq H g) (mul_respects (eqv_refl _) (dftW_one hp hp9 hP))

end P5

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.dftW_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.dftW_one

/-- info: 'TDLean.Millennium.BSD.SX.CS.dftW_lamC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.dftW_lamC
