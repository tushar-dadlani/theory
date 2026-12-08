import TDLean.Millennium.BSDAdelThree1

/-!
# Adelic-lite layer over `ℤ[ω]`, place 3, II: box transforms on `O/3` and `O/9` as `ℤ[ω]`-sums,
choice-free

The box transform `L_q(λ, γ) = Σ_{x,y<q} λ(x + yω) e((βγ)₂/q)` (`dftW`) for `q = 3` and `q = 9`, written so
that its value is decided by `decide +kernel` on `ℤ[ω]`-valued finite sums:

* **`dft3_eq`**: `L_3(λ, γ) = Y₃(λ, γ)`, `Y₃ = Σ λ(β) ω^{(βγ)₂ mod 3}` (`e(1/3) = ω`, `eQ3_wq`);
* **`dft9_eq`**: `L_9(λ, γ) = X₀ + X₁ ζ + X₂ ζ²`, `ζ = e(1/9) ∉ ℤ[ω]`, with
  `X_r = Σ_{(βγ)₂ ≡ 3a + r} λ(β) ω^a ∈ ℤ[ω]` (`e(3a/9) = e(a/3)`: `eQ93`). A kernel check `X₁ = X₂ = 0`
  removes `ζ` (the `X + ζY` trick of `BSDQFE3.eQM_val`).
* `dftW_congrG`: `L_q(λ, γ)` depends only on `γ mod q` (any `λ`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QG (bsum bsum_respects md_eq md_dvd md_lt bsum_smul)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. Generic congruence -/

/-- `L_q(λ, γ)` depends only on `γ mod q`. -/
theorem dftW_congrG (P : ℕ) (lam : ZW → ZW) {g g' : ZW} (h : WDvd (P + 1 : ℕ) (g - g')) :
    Eqv (dftW P lam g) (dftW P lam g') :=
  bsum_respects fun x _ y _ => mul_respects (eqv_refl _) (phW_congr (by
    have := wdvd_mul_left (⟨x, y⟩ : ZW) h
    rw [mul_sub] at this
    obtain ⟨_, h2⟩ := wdvd_iff.mp this
    rwa [ZW.im_sub] at h2))

/-! ## 2. `q = 3` -/

/-- `Y₃(λ, γ) = Σ_{x,y<3} λ(x + yω) ω^{(βγ)₂ mod 3}`. -/
def Y3 (lam : ZW → ZW) (g : ZW) : ZW :=
  zs (fun x => zs (fun y => lam ⟨(x : ℤ), (y : ℤ)⟩ * wq (mdP 3 ((⟨(x : ℤ), (y : ℤ)⟩ * g).im))) 3) 3

theorem term3 (a : ZW) (z : ZW) : Eqv (ofW a * phW 2 z) (ofW (a * wq (mdP 3 z.im))) := by
  unfold phW
  exact eqv_trans (mul_respects (eqv_refl _) (eQ3_wq (md_lt (by decide) _))) (eqv_symm (ofW_mul _ _))

/-- **`L_3(λ, γ) = Y₃(λ, γ)`.** -/
theorem dft3_eq (lam : ZW → ZW) (g : ZW) : Eqv (dftW 2 lam g) (ofW (Y3 lam g)) := by
  unfold dftW bsumW QG.bsum Y3
  refine eqv_trans (esum_respects' (g := fun x => esum (fun y => ofW (lam ⟨(x : ℤ), (y : ℤ)⟩ *
    wq (mdP 3 ((⟨(x : ℤ), (y : ℤ)⟩ * g).im)))) 3) fun x _ => esum_respects' fun y _ => term3 _ _) ?_
  refine eqv_trans (esum_respects' fun x _ => esum_ofW _ 3) ?_
  exact esum_ofW _ 3

/-! ## 3. `q = 9` -/

/-- `e(3a/9) = e(a/3)`. -/
theorem eQ93 (a : ℕ) : Eqv (eQ 8 (3 * a)) (eQ 2 a) := by
  unfold eQ
  exact ee_respects (RE.eqv [] (e1 := .const (mq (3 * a) * invSucc 8)) (e2 := .const (mq a * invSucc 2))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; ring)

/-- The phase index `(βγ)₂ mod 9`. -/
abbrev m9 (g : ZW) (x y : ℕ) : ℕ := mdP 9 ((⟨(x : ℤ), (y : ℤ)⟩ * g).im)

/-- The `ζ^r`-coefficient `X_r(λ, γ) = Σ_{(βγ)₂ ≡ 3a + r (9)} λ(β) ω^a`. -/
def X9 (lam : ZW → ZW) (g : ZW) (r : ℕ) : ZW :=
  zs (fun x => zs (fun y => if m9 g x y % 3 = r then lam ⟨(x : ℤ), (y : ℤ)⟩ * wq (m9 g x y / 3) else 0) 9) 9

theorem ofW_zeroC (X : Cx) : Eqv (ofW 0 * X) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects ofW_zero (eqv_refl _)) (zero_mul_eqv _)

/-- One term: `a e(m/9) = A₀ + A₁ ζ + A₂ ζ²`. -/
theorem term9 (a : ZW) {m : ℕ} (hm : m < 9) :
    Eqv (ofW a * eQ 8 m)
      (ofW (if m % 3 = 0 then a * wq (m / 3) else 0) + ofW (if m % 3 = 1 then a * wq (m / 3) else 0) * eQ 8 1 +
        ofW (if m % 3 = 2 then a * wq (m / 3) else 0) * eQ 8 2) := by
  have hA : Eqv (eQ 8 (3 * (m / 3))) (ofW (wq (m / 3))) := eqv_trans (eQ93 _) (eQ3_wq (by omega))
  have hB : Eqv (eQ 8 m) (eQ 8 (3 * (m / 3)) * eQ 8 (m % 3)) := by
    have h := eQ_mul41 8 (3 * (m / 3)) (m % 3)
    rw [Nat.div_add_mod] at h
    exact eqv_symm h
  have e1 : Eqv (eQ 8 m) (ofW (wq (m / 3)) * eQ 8 (m % 3)) := eqv_trans hB (mul_respects hA (eqv_refl _))
  refine eqv_trans (mul_respects (eqv_refl _) e1) ?_
  refine eqv_trans (eqv_symm (Cx.mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_symm (ofW_mul _ _)) (eqv_refl _)) ?_)
  have hr : m % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize m % 3 = r at hr ⊢
  generalize a * wq (m / 3) = A
  match r, hr with
  | 0, _ =>
    rw [if_pos rfl, if_neg (by decide), if_neg (by decide)]
    refine eqv_symm (eqv_trans (add_respects (add_respects (eqv_refl _) (ofW_zeroC _)) (ofW_zeroC _)) ?_)
    refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm (eQ_zeroP 8)))
    exact CE.eqv [ofW A] (e1 := .add (.add (.var 0) (.const 0)) (.const 0)) (e2 := .mul (.var 0) (.const 1))
      (fun v => by cering2) (fun v => by cering2)
  | 1, _ =>
    rw [if_neg (by decide), if_pos rfl, if_neg (by decide)]
    refine eqv_symm (eqv_trans (add_respects (add_respects ofW_zero (eqv_refl _)) (ofW_zeroC _)) ?_)
    exact CE.eqv [ofW A, eQ 8 1] (e1 := .add (.add (.const 0) (.mul (.var 0) (.var 1))) (.const 0))
      (e2 := .mul (.var 0) (.var 1)) (fun v => by cering2) (fun v => by cering2)
  | 2, _ =>
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    refine eqv_symm (eqv_trans (add_respects (add_respects ofW_zero (ofW_zeroC _)) (eqv_refl _)) ?_)
    exact CE.eqv [ofW A, eQ 8 2] (e1 := .add (.add (.const 0) (.const 0)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.var 0) (.var 1)) (fun v => by cering2) (fun v => by cering2)

theorem esum_lin3 (n : ℕ) (A B C : ℕ → Cx) (s t : Cx) :
    Eqv (esum (fun i => A i + B i * s + C i * t) n) (esum A n + esum B n * s + esum C n * t) := by
  refine eqv_trans (esum_add2 _ _ n) (add_respects (eqv_trans (esum_add2 _ _ n) (add_respects (eqv_refl _) ?_)) ?_)
  · exact eqv_trans (esum_respects' fun _ _ => Cx.mul_comm _ _) (eqv_trans (esum_smul _ _ _) (Cx.mul_comm _ _))
  · exact eqv_trans (esum_respects' fun _ _ => Cx.mul_comm _ _) (eqv_trans (esum_smul _ _ _) (Cx.mul_comm _ _))

/-- **`L_9(λ, γ) = X₀ + X₁ ζ + X₂ ζ²`**, `ζ = e(1/9)`. -/
theorem dft9_eq (lam : ZW → ZW) (g : ZW) :
    Eqv (dftW 8 lam g) (ofW (X9 lam g 0) + ofW (X9 lam g 1) * eQ 8 1 + ofW (X9 lam g 2) * eQ 8 2) := by
  unfold dftW bsumW QG.bsum X9
  refine eqv_trans (esum_respects' fun x _ => esum_respects' fun y _ =>
    term9 (lam ⟨(x : ℤ), (y : ℤ)⟩) (md_lt (by decide) _)) ?_
  refine eqv_trans (esum_respects' fun x _ => esum_lin3 9 _ _ _ _ _) ?_
  refine eqv_trans (esum_lin3 9 _ _ _ _ _) ?_
  refine add_respects (add_respects ?_ (mul_respects ?_ (eqv_refl _))) (mul_respects ?_ (eqv_refl _)) <;>
    exact eqv_trans (esum_respects' fun x _ => esum_ofW _ 9) (esum_ofW _ 9)

/-- With `X₁ = X₂ = 0`: `L_9(λ, γ) = X₀`. -/
theorem dft9_of (lam : ZW → ZW) (g : ZW) (h1 : X9 lam g 1 = 0) (h2 : X9 lam g 2 = 0) :
    Eqv (dftW 8 lam g) (ofW (X9 lam g 0)) := by
  refine eqv_trans (dft9_eq lam g) ?_
  rw [h1, h2]
  refine eqv_trans (add_respects (add_respects (eqv_refl _) (ofW_zeroC _)) (ofW_zeroC _)) ?_
  exact CE.eqv [ofW (X9 lam g 0)] (e1 := .add (.add (.var 0) (.const 0)) (.const 0)) (e2 := .var 0)
    (fun v => by cering2) (fun v => by cering2)

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.dft9_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.dft9_eq

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.dft3_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.dft3_eq
