import TDLean.Millennium.BSDAdelGlue

/-!
# Adelic-lite layer over `ℤ[ω]`, P1 part I: tame local data from an abstract character mod `ℓ`,
choice-free

`docs/adelic_scoping.md` §4.1 (tame places `ℓ ≥ 5`). For a prime `ℓ ≥ 5` and `λ : ℤ[ω] → ℤ[ω]` with
the hypotheses **`TameW ℓ λ`**:

* `λ` periodic mod `ℓ`, multiplicative, values `0` or units (`UZ`), `λ(0) = 0`;
* `λ(n) = 1` for rational integers `n` prime to `ℓ` (trivial on `ℤ_ℓ^×`: the restriction of a
  Hecke character of an `E/ℚ` to `ℤ` is `χ_K`, which is unramified at `ℓ ≥ 5`);
* `λ(z) ≠ 0` ⇒ `z` invertible mod `ℓ`;
* **primitivity**: for every zero `γ` of `λ` there is a unit `ν` mod `ℓ` with `ν ≡ 1` along `γ`
  (`ℓ ∣ (ν − 1)γ`) and **`λ(ν) ≠ 1`** — any unit value `≠ 1`, not only `ω, ω²` as in `LocW.wit`
  (`fixU_zero`: `uX = X` with a unit `u ≠ 1` forces `X = 0`), so characters of order `2` and `6`
  are covered as well as cubic ones; `γ = 0` gives `Σ_{x mod ℓ} λ(x) = 0` (`sumT`);

we prove:

* `dftW_eqT`: `L(γ) = conj λ(γ) · L(1)` (Tate's local functional equation, `κ = 1`);
* **`dftW_oneT`: `L(1) = ℓ`**, i.e. **the local Gauss sum is `τ_ℓ = ℓ = f̄_ℓ`** — the observation of the
  scoping note (§7.2) that at tame places all the sign information lives in the cross terms. Proof by
  row sums: `R(y) = Σ_x λ(x + yω)`, `R(0) = ℓ − 1` (`λ = 1` on `𝔽_ℓ^×`), `R(y) = R(1)` for `y ≢ 0`
  (scaling a row by `y ∈ 𝔽_ℓ^×`), `Σ_y R(y) = 0`, so `R(1) = −1` and `L(1) = R(0) − R(1) = ℓ`
  (`QG.tau_alg`);
* **`tameLoc H : LocD`**: the local datum `(q, κ, f, λ, W) = (ℓ, 1, ℓ, λ, ℓ)` at the place `ℓ`, and
  `tameLoc_tau`: `W = conj f` (`τ_ℓ = +f̄_ℓ`).

The concrete tame components of the sextic characters (inert and split `ℓ`, orders `2, 3, 6`) are
instances: `BSDAdelTame2`, `BSDAdelTame3`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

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

/-! ## 1. Fixed points of unit multiplication -/

/-- `uX ≈ X` for a unit `u ≠ 1` of `ℤ[ω]` forces `X ≈ 0`. -/
theorem fixU_zero {X : Cx} {u : ZW} (hu : UZ u) (h0 : u ≠ 0) (h1 : u ≠ 1) (h : Eqv (ofW u * X) X) :
    Eqv X (ofR (R.ofQ 0)) := by
  rcases hu with e | ⟨k, hk, rfl⟩
  · exact absurd e h0
  have hsq : Eqv (ofW (uW k * uW k) * X) X :=
    eqv_trans (mul_respects (ofW_mul _ _) (eqv_refl _))
      (eqv_trans (Cx.mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) h) h))
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rw [show uW 1 * uW 1 = uW 2 from rfl] at hsq
    exact fixW_zeroK (Or.inl rfl) hsq
  · exact fixW_zeroK (Or.inl rfl) h
  · exact fixW_zeroK (Or.inr (Or.inr rfl)) h
  · exact fixW_zeroK (Or.inr (Or.inl rfl)) h
  · rw [show uW 5 * uW 5 = uW 4 from rfl] at hsq
    exact fixW_zeroK (Or.inr (Or.inl rfl)) hsq

/-! ## 2. Tame characters -/

/-- **A tame local character** mod a prime `ℓ ≥ 5`: periodic, multiplicative, unit-or-zero valued,
trivial on `ℤ` prime to `ℓ`, and primitive (`wit`: `λ(ν) ≠ 1` for a unit `ν ≡ 1` along every zero). -/
structure TameW (l : ℕ) (lam : ZW → ZW) : Prop where
  prime : IsPrime l
  five : 5 ≤ l
  cong : ∀ z z' : ZW, WDvd l (z - z') → lam z = lam z'
  mul : ∀ z w : ZW, lam (z * w) = lam z * lam w
  unit : ∀ z : ZW, UZ (lam z)
  int : ∀ n : ℤ, ¬ (l : ℤ) ∣ n → lam (n : ZW) = 1
  zero : lam 0 = 0
  inv : ∀ z : ZW, lam z ≠ 0 → ∃ w : ZW, WDvd l (z * w - 1)
  wit : ∀ g : ZW, lam g = 0 → ∃ ν w : ZW, WDvd l (ν * w - 1) ∧ WDvd l ((ν - 1) * g) ∧ lam ν ≠ 1

/-- The row sums `R(y) = Σ_{x<ℓ} λ(x + yω)`. -/
def RT (l : ℕ) (lam : ZW → ZW) (y : ℕ) : Cx := esum (fun x => ofW (lam ⟨x, y⟩)) l

theorem natW (k : ℕ) : (⟨((k : ℕ) : ℤ), ((0 : ℕ) : ℤ)⟩ : ZW) = (((k : ℕ) : ℤ) : ZW) :=
  ZW.ext (by rw [re_intCast]) (by rw [im_intCast]; rfl)

theorem ndvd_natT {l k : ℕ} (h1 : 1 ≤ k) (h2 : k < l) : ¬ (l : ℤ) ∣ (k : ℤ) := fun h => by
  have := Int.le_of_dvd (by omega) h; omega

section Tame

variable {l : ℕ} {lam : ZW → ZW} (H : TameW l lam)
include H

theorem TameW.l_pos : 0 < l := by have := H.five; omega

theorem TameW.ndvd_one : ¬ (l : ℤ) ∣ 1 := fun h => by
  have := Int.le_of_dvd (by decide) h; have := H.five; omega

theorem TameW.one : lam 1 = 1 := by
  have := H.int 1 H.ndvd_one; rwa [Int.cast_one] at this

theorem TameW.locM : LocM l lam := ⟨H.cong, H.mul, H.one⟩

theorem TameW.ne_zero_of_inv {ν w : ZW} (h : WDvd l (ν * w - 1)) : lam ν ≠ 0 := fun e => by
  have e1 : lam (ν * w) = lam 1 := H.cong _ _ h
  rw [H.mul, e, MulZeroClass.zero_mul, H.one] at e1
  exact zw_zero_ne_one e1

/-- **Tate's local functional equation**: `L(γ) = conj λ(γ) · L(1)`. -/
theorem dftW_eqT (g : ZW) : Eqv (dftW (l - 1) lam g) (ofW (cjW (lam g)) * dftW (l - 1) lam 1) := by
  obtain ⟨P, hP⟩ : ∃ P, l = P + 1 := ⟨l - 1, by have := H.five; omega⟩
  subst hP
  rw [Nat.add_sub_cancel]
  have HM := H.locM
  rcases H.unit g with h0 | ⟨k, hk, hg⟩
  · obtain ⟨ν, w, hνw, hνg, hν⟩ := H.wit g h0
    have hs := dftW_subM HM hνw g
    have hc : Eqv (dftW P lam (ν * g)) (dftW P lam g) := dftW_congrM HM (by
      rw [show ν * g - g = (ν - 1) * g by ring]; exact hνg)
    have hz : Eqv (dftW P lam g) (ofR (R.ofQ 0)) :=
      fixU_zero (H.unit ν) (H.ne_zero_of_inv hνw) hν (eqv_symm (eqv_trans hs (mul_respects (eqv_refl _) hc)))
    rw [h0, show cjW 0 = 0 from rfl]
    exact eqv_trans hz (eqv_symm (eqv_trans (mul_respects ofW_zero (eqv_refl _)) (zero_mul_eqv _)))
  · have hne : lam g ≠ 0 := by rw [hg]; intro h; exact uW_ne_zero k hk h
    obtain ⟨w, hw⟩ := H.inv g hne
    have := dftW_unitM HM hw hk hg 1
    rw [_root_.mul_one] at this
    exact this

/-- **`Σ_{x mod ℓ} λ(x) = 0`** (from the witness at `γ = 0`). -/
theorem sumT : Eqv (bsumW l (fun β => ofW (lam β))) (ofR (R.ofQ 0)) := by
  obtain ⟨ν, w, hνw, -, hν⟩ := H.wit 0 H.zero
  have hl0 := H.l_pos
  have hb := bsumW_mul hl0 (fun β => ofW (lam β)) hνw
  have hs : Eqv (bsumW l (fun β => ofW (lam (mdW l (ν * β))))) (ofW (lam ν) * bsumW l (fun β => ofW (lam β))) :=
    eqv_trans (bsum_respects fun x _ y _ => by
      show Eqv (ofW (lam (mdW l (ν * ⟨x, y⟩)))) (ofW (lam ν) * ofW (lam ⟨x, y⟩))
      rw [H.cong _ _ (mdW_dvd hl0 _), H.mul]
      exact ofW_mul _ _) (bsum_smul _ _ _)
  exact fixU_zero (H.unit ν) (H.ne_zero_of_inv hνw) hν (eqv_symm (eqv_trans (eqv_symm hb) hs))

/-! ## 3. Row sums and `τ_ℓ = ℓ` -/

theorem rowT0 : Eqv (RT l lam 0) (ofZ ((l - 2 + 1 : ℕ) : ℤ) * ofR (R.ofQ 1)) := by
  have h5 := H.five
  unfold RT
  refine eqv_trans (esum_eq_succ (m := l - 1) (by omega) _) ?_
  have h0 : Eqv (ofW (lam ⟨((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)⟩)) (ofR (R.ofQ 0)) := by
    rw [show (⟨((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)⟩ : ZW) = 0 from rfl, H.zero]; exact ofW_zero
  have h1 : ∀ i, i < l - 1 → Eqv (ofW (lam ⟨((i + 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)⟩)) (ofR (R.ofQ 1)) :=
    fun i hi => by
      rw [natW, H.int _ (ndvd_natT (by omega) (by omega))]
      exact ofW_one
  refine eqv_trans (add_respects h0 (esum_respects' h1)) ?_
  refine eqv_trans (zero_add' _) (eqv_trans (esum_constZ _ _) ?_)
  rw [show l - 1 = l - 2 + 1 by omega]; exact eqv_refl _

theorem rowT_eq {y : ℕ} (h1 : 1 ≤ y) (h2 : y < l) : Eqv (RT l lam y) (RT l lam 1) := by
  have hp0 := H.l_pos
  have hinv := invp_mul H.prime y (ndvd_natT h1 h2)
  refine eqv_trans (eqv_symm (esum_mulM hp0 (fun x => ofW (lam ⟨x, y⟩)) hinv)) ?_
  refine esum_respects' fun x _ => ofW_eq ?_
  have e : lam ⟨((mdP l ((y : ℤ) * x) : ℕ) : ℤ), (y : ℤ)⟩ = lam (((y : ℤ) : ZW) * ⟨x, 1⟩) := by
    refine H.cong _ _ ?_
    obtain ⟨c, hc⟩ := md_dvd hp0 ((y : ℤ) * x)
    exact ⟨⟨c, 0⟩, by
      refine ZW.ext ?_ ?_ <;> simp only [ZW.re_sub, ZW.im_sub, ZW.re_mul, ZW.im_mul, re_intCast, im_intCast]
      · linear_combination hc
      · ring⟩
  show lam ⟨((mdP l ((y : ℤ) * x) : ℕ) : ℤ), (y : ℤ)⟩ = lam ⟨(x : ℤ), ((1 : ℕ) : ℤ)⟩
  rw [e, H.mul, H.int _ (ndvd_natT h1 h2), _root_.one_mul]
  rfl

theorem rowT_sum : Eqv (esum (fun y => RT l lam y) l) (ofR (R.ofQ 0)) := by
  unfold RT
  exact eqv_trans (esum_swap (fun y x => ofW (lam ⟨x, y⟩)) l l) (sumT H)

theorem sum_eT : Eqv (esum (fun y => eQ (l - 1) y) l) (ofR (R.ofQ 0)) := by
  have h5 := H.five
  have hq : l - 1 = 4 ∨ 6 ≤ l - 1 := by
    have := prime_odd H.prime (by omega)
    omega
  have := sum_eP (l - 1) (by omega)
  rwa [show l - 1 + 1 = l by omega] at this

/-- **`L(1) = ℓ`**: the tame local Gauss sum is `τ_ℓ = ℓ`. -/
theorem dftW_oneT : Eqv (dftW (l - 1) lam 1) (ofZ (l : ℤ)) := by
  have h5 := H.five
  have hl1 : l - 1 + 1 = l := by omega
  -- the summand
  have hpt : ∀ x y : ℕ, y < l → Eqv (ofW (lam ⟨(x : ℤ), (y : ℤ)⟩) * phW (l - 1) (⟨(x : ℤ), (y : ℤ)⟩ * 1))
      (ofW (lam ⟨(x : ℤ), (y : ℤ)⟩) * eQ (l - 1) y) :=
    fun x y hy => mul_respects (eqv_refl _) (by
      unfold phW
      rw [_root_.mul_one, show (⟨(x : ℤ), (y : ℤ)⟩ : ZW).im = (y : ℤ) from rfl, hl1, md_eq hy ⟨0, by ring⟩]
      exact eqv_refl _)
  unfold dftW bsumW QG.bsum
  rw [hl1]
  refine eqv_trans (esum_respects' fun x _ => esum_respects' fun y hy => hpt x y hy) ?_
  refine eqv_trans (esum_swap (fun (x y : ℕ) => ofW (lam ⟨(x : ℤ), (y : ℤ)⟩) * eQ (l - 1) y) l l) ?_
  have e1 : ∀ y : ℕ, Eqv (esum (fun (x : ℕ) => ofW (lam ⟨(x : ℤ), (y : ℤ)⟩) * eQ (l - 1) y) l) (RT l lam y * eQ (l - 1) y) :=
    fun y => esum_mulR' _ _ _
  refine eqv_trans (esum_respects' fun y _ => e1 y) ?_
  have hE : Eqv (esum (fun i => eQ (l - 1) (i + 1)) (l - 1)) (-ofR (R.ofQ 1)) := by
    have h := eqv_trans (eqv_symm (esum_eq_succ (n := l) (m := l - 1) (by omega)
      (fun y => eQ (l - 1) y))) (sum_eT H)
    have h0 : Eqv (eQ (l - 1) 0) (ofR (R.ofQ 1)) := eQ_zeroP _
    generalize esum (fun i => eQ (l - 1) (i + 1)) (l - 1) = Y at h ⊢
    refine eqv_trans (CE.eqv [eQ (l - 1) 0, Y] (e1 := .var 1)
      (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (fun v => by cering2) (fun v => by cering2)) ?_
    refine eqv_trans (add_respects h (neg_respects h0)) ?_
    exact CE.eqv [] (e1 := .add (.const 0) (.neg (.const 1))) (e2 := .neg (.const 1))
      (fun v => by cering2) (fun v => by cering2)
  have hτ : Eqv (esum (fun y => RT l lam y * eQ (l - 1) y) l) (RT l lam 0 + -RT l lam 1) := by
    refine eqv_trans (esum_eq_succ (m := l - 1) (by omega) _) ?_
    have h0 : Eqv (eQ (l - 1) 0) (ofR (R.ofQ 1)) := eQ_zeroP _
    refine eqv_trans (add_respects (mul_respects (eqv_refl _) h0) (esum_respects' fun i hi =>
      mul_respects (rowT_eq H (y := i + 1) (by omega) (by omega)) (eqv_refl _))) ?_
    refine eqv_trans (add_respects (eqv_refl _) (eqv_trans (esum_smul _ _ _) (mul_respects (eqv_refl _) hE))) ?_
    exact CE.eqv [RT l lam 0, RT l lam 1] (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.neg (.const 1))))
      (e2 := .add (.var 0) (.neg (.var 1))) (fun v => by cering2) (fun v => by cering2)
  have hS : Eqv (RT l lam 0 + ofZ ((l - 2 + 1 : ℕ) : ℤ) * RT l lam 1) (ofR (R.ofQ 0)) := by
    refine eqv_trans ?_ (rowT_sum H)
    refine eqv_symm (eqv_trans (esum_eq_succ (m := l - 1) (by omega) _) (add_respects (eqv_refl _) ?_))
    refine eqv_trans (esum_respects' fun i hi => rowT_eq H (y := i + 1) (by omega) (by omega)) ?_
    refine eqv_trans (esum_constZ _ _) ?_
    rw [show l - 1 = l - 2 + 1 by omega]; exact eqv_refl _
  have := tau_alg (l - 2) (rowT0 H) hS hτ
  refine eqv_trans this ?_
  rw [show l - 2 + 2 = l by omega]
  exact CE.eqv [ofZ (l : ℤ)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
    (fun v => by cering2) (fun v => by cering2)

/-- **`L(γ) = ℓ · conj λ(γ)`** for every `γ`. -/
theorem dftW_tame (g : ZW) : Eqv (dftW (l - 1) lam g) (ofW (cjW (lam g)) * ofZ (l : ℤ)) :=
  eqv_trans (dftW_eqT H g) (mul_respects (eqv_refl _) (dftW_oneT H))

end Tame

/-! ## 4. The local datum -/

/-- **The tame box datum** `(ℓ, 1, ℓ, λ, ℓ)`. -/
def tameBox {l : ℕ} {lam : ZW → ZW} (H : TameW l lam) : BoxD where
  q := l
  κ := 1
  f := (l : ZW)
  lam := lam
  W := (l : ZW)
  hq := H.l_pos
  hκf := _root_.one_mul _
  cong := H.cong
  mul := H.mul
  one := H.one
  unit := H.unit
  onK g := by
    rw [_root_.one_mul, show nW 1 = 1 by decide]
    refine eqv_trans (dftW_tame H g) ?_
    rw [← Int.cast_natCast (R := ZW) l]
    refine eqv_trans (mul_respects (eqv_refl _) (eqv_symm (ofW_intCast _))) ?_
    refine eqv_trans (eqv_symm (ofW_mul _ _)) ?_
    refine eqv_trans ?_ (mul_respects (eqv_symm ofZ_one) (eqv_refl _))
    exact CE.eqv [ofW (cjW (lam g) * ((l : ℤ) : ZW))] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      (fun v => by cering2) (fun v => by cering2)
  offK g hg := absurd (kdv_one g) hg

/-- **The tame local datum** at the place `ℓ`. -/
def tameLoc {l : ℕ} {lam : ZW → ZW} (H : TameW l lam) : LocD :=
  { tameBox H with ℓ := l, prime := H.prime, ppow := ⟨1, (pow_one l).symm⟩ }

theorem tameLoc_q {l : ℕ} {lam : ZW → ZW} (H : TameW l lam) : (tameLoc H).q = l := rfl
theorem tameLoc_κ {l : ℕ} {lam : ZW → ZW} (H : TameW l lam) : (tameLoc H).κ = 1 := rfl
theorem tameLoc_f {l : ℕ} {lam : ZW → ZW} (H : TameW l lam) : (tameLoc H).f = (l : ZW) := rfl
theorem tameLoc_lam {l : ℕ} {lam : ZW → ZW} (H : TameW l lam) : (tameLoc H).lam = lam := rfl
theorem tameLoc_ℓ {l : ℕ} {lam : ZW → ZW} (H : TameW l lam) : (tameLoc H).ℓ = l := rfl

/-- **`τ_ℓ = +f̄_ℓ`** at every tame place. -/
theorem tameLoc_tau {l : ℕ} {lam : ZW → ZW} (H : TameW l lam) : (tameLoc H).W = cjW (tameLoc H).f := by
  show (l : ZW) = cjW (l : ZW)
  refine ZW.ext ?_ ?_ <;> simp only [cjW, re_natCast, im_natCast, sub_zero, neg_zero]

/-! ## 5. Inverses mod `ℓ` -/

/-- `ℓ ∤ N z` ⇒ `z` is invertible mod `ℓ` (`w = z̄ · (N z)^{ℓ−2}`). -/
theorem inv_of_norm {l : ℕ} (hl : IsPrime l) {z : ZW} (h : ¬ (l : ℤ) ∣ nW z) :
    ∃ w : ZW, WDvd l (z * w - 1) := by
  have hl0 : 0 < l := by have := hl.1; omega
  set n := nW z with hn
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (l : ℤ) ∣ n * m - 1 := by
    have hr : ¬ (l : ℤ) ∣ (((n % l).toNat : ℕ) : ℤ) := by
      rw [cast_toNat_emod hl0]; intro hd; exact h (by
        obtain ⟨c, hc⟩ := hd; exact ⟨c + n / l, by have := Int.emod_add_mul_ediv n l; linear_combination hc - this⟩)
    have hinv := invp_mul hl _ hr
    refine ⟨invp l (n % l).toNat, ?_⟩
    rw [cast_toNat_emod hl0] at hinv
    obtain ⟨c, hc⟩ := hinv
    exact ⟨c + (n / l) * invp l (n % l).toNat, by
      have := Int.emod_add_mul_ediv n l; linear_combination hc - (invp l (n % l).toNat : ℤ) * this⟩
  refine ⟨cjW z * ((m : ℤ) : ZW), ?_⟩
  obtain ⟨c, hc⟩ := hm
  refine ⟨(c : ZW), ?_⟩
  rw [← _root_.mul_assoc, mul_cjW, ← hn]
  have := congrArg (fun t : ℤ => (t : ZW)) hc
  push_cast at this ⊢
  linear_combination this

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.fixU_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.fixU_zero

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.dftW_oneT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.dftW_oneT

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.dftW_tame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.dftW_tame

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.tameLoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.tameLoc

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.tameLoc_tau' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.tameLoc_tau

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.inv_of_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.inv_of_norm
