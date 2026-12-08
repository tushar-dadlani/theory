import TDLean.Millennium.BSDAdelTwo1

/-!
# Adelic-lite layer over `ℤ[ω]`, place `2`, II: transforms on `ℤ[ω]/2^e` through `ζ₈`, choice-free

The box transform `L_q(λ, γ) = Σ_{β mod q} λ(β) e((βγ)₂/q)` (`dftW`) at `q = 2^e`, `e ≤ 3`, involves the
`8`-th roots of unity, which are not in `ℤ[ω]`. Writing `e(n/8) = Σ_{j<4} c_j(n) ζ₈^j` with
`c_j(n) ∈ {0, ±1}` (`eQ7_decP2`; `ζ₈⁴ = −1`) and `e(m/q) = e((8/q) m / 8)` (`eQ_scale8P2`):

* **`dft_decP2`**: `L_q(λ, γ) = X₀ + X₁ ζ₈ + X₂ ζ₈² + X₃ ζ₈³` with `X_j = XsP2 P S λ γ j ∈ ℤ[ω]` explicit
  finite sums (`q = P + 1`, `(P + 1)(S + 1) = 8`), for every `λ : ℤ[ω] → ℤ[ω]`;
* **`onK_tabP2`**: if `λ` is periodic mod `q` and, for every residue `γ mod q`, a kernel check gives
  `X₁ = X₂ = X₃ = 0` and `X₀ = conj λ(γ) · q`, then `L_q(λ, γ) = conj λ(γ) · q` for all `γ`.

The model is the `X + ζY` decomposition of `BSDQFE1`/`BSDQFE3` (`QY_zero`, `eQM_val`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QG (bsum bsum_respects md_eq md_dvd md_lt)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. `e(n/8)` in the basis `1, ζ₈, ζ₈², ζ₈³` -/

/-- The coefficient of `ζ₈^j` in `e(n/8)`. -/
def ccZP2 (j n : ℕ) : ℤ := if n % 4 = j then (if n % 8 < 4 then 1 else -1) else 0

/-- `ccZP2` as an element of `ℤ[ω]`. -/
def cc8P2 (j n : ℕ) : ZW := ⟨ccZP2 j n, 0⟩

theorem ccZ_modP2 (j n : ℕ) : ccZP2 j (n % 8) = ccZP2 j n := by
  unfold ccZP2
  rw [show n % 8 % 4 = n % 4 by omega, Nat.mod_mod]

theorem eQ7_fourP2 : Eqv (eQ 7 4) (-ofR (R.ofQ 1)) := by
  have h := eQ_crtN 3 1 7 2 0 (by decide)
  refine eqv_trans (eqv_symm h) (eqv_trans (mul_respects eQ3_two41 (eQ_zeroP 1)) ?_)
  exact CE.eqv [] (e1 := .mul (.neg (.const 1)) (.const 1)) (e2 := .neg (.const 1)) (fun v => by cering2)
    (fun v => by cering2)

/-- The `ζ₈`-expansion as a `Cx` expression. -/
abbrev Z8P2 (c0 c1 c2 c3 : ℤ) : Cx := ofZ c0 + (ofZ c1 * eQ 7 1 + (ofZ c2 * eQ 7 2 + ofZ c3 * eQ 7 3))

theorem eQ7_dec_ltP2 : ∀ t, t < 8 → Eqv (eQ 7 t) (Z8P2 (ccZP2 0 t) (ccZP2 1 t) (ccZP2 2 t) (ccZP2 3 t))
  | 0, _ => by
    refine eqv_trans (eQ_zero41 7) ?_
    exact CE.eqv [eQ 7 1, eQ 7 2, eQ 7 3] (e1 := .const 1)
      (e2 := .add (.const (ofInt 1)) (.add (.mul (.const (ofInt 0)) (.var 0)) (.add (.mul (.const (ofInt 0)) (.var 1))
        (.mul (.const (ofInt 0)) (.var 2))))) (fun v => by cering2) (fun v => by cering2)
  | 1, _ => CE.eqv [eQ 7 1, eQ 7 2, eQ 7 3] (e1 := .var 0)
      (e2 := .add (.const (ofInt 0)) (.add (.mul (.const (ofInt 1)) (.var 0)) (.add (.mul (.const (ofInt 0)) (.var 1))
        (.mul (.const (ofInt 0)) (.var 2))))) (fun v => by cering2) (fun v => by cering2)
  | 2, _ => CE.eqv [eQ 7 1, eQ 7 2, eQ 7 3] (e1 := .var 1)
      (e2 := .add (.const (ofInt 0)) (.add (.mul (.const (ofInt 0)) (.var 0)) (.add (.mul (.const (ofInt 1)) (.var 1))
        (.mul (.const (ofInt 0)) (.var 2))))) (fun v => by cering2) (fun v => by cering2)
  | 3, _ => CE.eqv [eQ 7 1, eQ 7 2, eQ 7 3] (e1 := .var 2)
      (e2 := .add (.const (ofInt 0)) (.add (.mul (.const (ofInt 0)) (.var 0)) (.add (.mul (.const (ofInt 0)) (.var 1))
        (.mul (.const (ofInt 1)) (.var 2))))) (fun v => by cering2) (fun v => by cering2)
  | 4, _ => by
    refine eqv_trans eQ7_fourP2 ?_
    exact CE.eqv [eQ 7 1, eQ 7 2, eQ 7 3] (e1 := .neg (.const 1))
      (e2 := .add (.const (ofInt (-1))) (.add (.mul (.const (ofInt 0)) (.var 0)) (.add (.mul (.const (ofInt 0)) (.var 1))
        (.mul (.const (ofInt 0)) (.var 2))))) (fun v => by cering2) (fun v => by cering2)
  | 5, _ => by
    refine eqv_trans (eqv_symm (eQ_mul41 7 1 4)) (eqv_trans (mul_respects (eqv_refl _) eQ7_fourP2) ?_)
    exact CE.eqv [eQ 7 1, eQ 7 2, eQ 7 3] (e1 := .mul (.var 0) (.neg (.const 1)))
      (e2 := .add (.const (ofInt 0)) (.add (.mul (.const (ofInt (-1))) (.var 0)) (.add (.mul (.const (ofInt 0)) (.var 1))
        (.mul (.const (ofInt 0)) (.var 2))))) (fun v => by cering2) (fun v => by cering2)
  | 6, _ => by
    refine eqv_trans (eqv_symm (eQ_mul41 7 2 4)) (eqv_trans (mul_respects (eqv_refl _) eQ7_fourP2) ?_)
    exact CE.eqv [eQ 7 1, eQ 7 2, eQ 7 3] (e1 := .mul (.var 1) (.neg (.const 1)))
      (e2 := .add (.const (ofInt 0)) (.add (.mul (.const (ofInt 0)) (.var 0)) (.add (.mul (.const (ofInt (-1))) (.var 1))
        (.mul (.const (ofInt 0)) (.var 2))))) (fun v => by cering2) (fun v => by cering2)
  | 7, _ => by
    refine eqv_trans (eqv_symm (eQ_mul41 7 3 4)) (eqv_trans (mul_respects (eqv_refl _) eQ7_fourP2) ?_)
    exact CE.eqv [eQ 7 1, eQ 7 2, eQ 7 3] (e1 := .mul (.var 2) (.neg (.const 1)))
      (e2 := .add (.const (ofInt 0)) (.add (.mul (.const (ofInt 0)) (.var 0)) (.add (.mul (.const (ofInt 0)) (.var 1))
        (.mul (.const (ofInt (-1))) (.var 2))))) (fun v => by cering2) (fun v => by cering2)

/-- **`e(n/8) = Σ_{j<4} c_j(n) ζ₈^j`.** -/
theorem eQ7_decP2 (n : ℕ) : Eqv (eQ 7 n) (Z8P2 (ccZP2 0 n) (ccZP2 1 n) (ccZP2 2 n) (ccZP2 3 n)) := by
  refine eqv_trans (eQ_mod 7 n) ?_
  rw [show n % (7 + 1) = n % 8 from rfl, ← ccZ_modP2 0 n, ← ccZ_modP2 1 n, ← ccZ_modP2 2 n, ← ccZ_modP2 3 n]
  exact eQ7_dec_ltP2 (n % 8) (Nat.mod_lt _ (by decide))

/-- `e(m/q) = e((8/q) m/8)`. -/
theorem eQ_scale8P2 {P S : ℕ} (h0 : 7 + 1 = (P + 1) * (S + 1)) (m : ℕ) : Eqv (eQ P m) (eQ 7 ((S + 1) * m)) := by
  have h := eQ_crtN P S 7 m 0 h0
  rw [Nat.mul_zero, Nat.add_zero] at h
  refine eqv_trans ?_ h
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm (eQ_zeroP S)))
  exact CE.eqv [eQ P m] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) (fun v => by cering2) (fun v => by cering2)

theorem ofW_ccP2 (c : ℤ) : Eqv (ofW ⟨c, 0⟩) (ofZ c) :=
  CE.eqv [ofZ c, Wc] (e1 := .add (.var 0) (.mul (.const (ofInt 0)) (.var 1))) (e2 := .var 0)
    (fun v => by cering2) (fun v => by cering2)

/-! ## 2. The transform in the basis -/

/-- `X_j = Σ_{x,y<q} λ(x + yω) c_j((8/q) · (βγ)₂ mod q)`. -/
def XsP2 (P S : ℕ) (lam : ZW → ZW) (g : ZW) (j : ℕ) : ZW :=
  zs (fun x => zs (fun y => lam ⟨(x : ℤ), (y : ℤ)⟩ *
    cc8P2 j ((S + 1) * mdP (P + 1) ((⟨(x : ℤ), (y : ℤ)⟩ * g).im))) (P + 1)) (P + 1)

abbrev Z8WP2 (X0 X1 X2 X3 : ZW) : Cx := ofW X0 + (ofW X1 * eQ 7 1 + (ofW X2 * eQ 7 2 + ofW X3 * eQ 7 3))

theorem term_decP2 {P S : ℕ} (h0 : 7 + 1 = (P + 1) * (S + 1)) (a : ZW) (m : ℕ) :
    Eqv (ofW a * eQ P m) (Z8WP2 (a * cc8P2 0 ((S + 1) * m)) (a * cc8P2 1 ((S + 1) * m)) (a * cc8P2 2 ((S + 1) * m))
      (a * cc8P2 3 ((S + 1) * m))) := by
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (eQ_scale8P2 h0 m) (eQ7_decP2 _))) ?_
  generalize (S + 1) * m = n
  have e : ∀ j, Eqv (ofW (a * cc8P2 j n)) (ofW a * ofZ (ccZP2 j n)) := fun j =>
    eqv_trans (ofW_mul _ _) (mul_respects (eqv_refl _) (ofW_ccP2 _))
  refine eqv_symm (eqv_trans (add_respects (e 0) (add_respects (mul_respects (e 1) (eqv_refl _))
    (add_respects (mul_respects (e 2) (eqv_refl _)) (mul_respects (e 3) (eqv_refl _))))) ?_)
  exact CE.eqv [ofW a, ofZ (ccZP2 0 n), ofZ (ccZP2 1 n), ofZ (ccZP2 2 n), ofZ (ccZP2 3 n), eQ 7 1, eQ 7 2, eQ 7 3]
    (e1 := .add (.mul (.var 0) (.var 1)) (.add (.mul (.mul (.var 0) (.var 2)) (.var 5))
      (.add (.mul (.mul (.var 0) (.var 3)) (.var 6)) (.mul (.mul (.var 0) (.var 4)) (.var 7)))))
    (e2 := .mul (.var 0) (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.add (.mul (.var 3) (.var 6))
      (.mul (.var 4) (.var 7)))))) (fun v => by cering2) (fun v => by cering2)

theorem esum_dec4P2 (A0 A1 A2 A3 : ℕ → Cx) (E1 E2 E3 : Cx) (n : ℕ) :
    Eqv (esum (fun x => A0 x + (A1 x * E1 + (A2 x * E2 + A3 x * E3))) n)
      (esum A0 n + (esum A1 n * E1 + (esum A2 n * E2 + esum A3 n * E3))) := by
  refine eqv_trans (esum_add2 _ _ n) (add_respects (eqv_refl _) ?_)
  refine eqv_trans (esum_add2 _ _ n) (add_respects (esum_mulR' _ _ n) ?_)
  exact eqv_trans (esum_add2 _ _ n) (add_respects (esum_mulR' _ _ n) (esum_mulR' _ _ n))

theorem bsum_dec4P2 (M : ℕ) (A0 A1 A2 A3 : ℕ → ℕ → ZW) :
    Eqv (bsum M (fun x y => Z8WP2 (A0 x y) (A1 x y) (A2 x y) (A3 x y)))
      (Z8WP2 (zs (fun x => zs (A0 x) M) M) (zs (fun x => zs (A1 x) M) M) (zs (fun x => zs (A2 x) M) M)
        (zs (fun x => zs (A3 x) M) M)) := by
  unfold TDLean.Millennium.BSD.QG.bsum
  refine eqv_trans (esum_respects' fun x _ => esum_dec4P2 (fun y => ofW (A0 x y)) (fun y => ofW (A1 x y))
    (fun y => ofW (A2 x y)) (fun y => ofW (A3 x y)) _ _ _ M) ?_
  refine eqv_trans (esum_dec4P2 _ _ _ _ _ _ _ M) ?_
  have e : ∀ A : ℕ → ℕ → ZW, Eqv (esum (fun x => esum (fun y => ofW (A x y)) M) M) (ofW (zs (fun x => zs (A x) M) M)) :=
    fun A => eqv_trans (esum_respects' fun x _ => esum_ofW (A x) M) (esum_ofW _ M)
  exact add_respects (e A0) (add_respects (mul_respects (e A1) (eqv_refl _))
    (add_respects (mul_respects (e A2) (eqv_refl _)) (mul_respects (e A3) (eqv_refl _))))

/-- **The `ζ₈`-decomposition of the box transform.** -/
theorem dft_decP2 {P S : ℕ} (h0 : 7 + 1 = (P + 1) * (S + 1)) (lam : ZW → ZW) (g : ZW) :
    Eqv (dftW P lam g) (Z8WP2 (XsP2 P S lam g 0) (XsP2 P S lam g 1) (XsP2 P S lam g 2) (XsP2 P S lam g 3)) := by
  unfold dftW bsumW
  refine eqv_trans (bsum_respects fun x _ y _ => ?_) (bsum_dec4P2 (P + 1) _ _ _ _)
  exact term_decP2 h0 (lam ⟨(x : ℤ), (y : ℤ)⟩) _

theorem Z8W_valP2 (X : ZW) : Eqv (Z8WP2 X 0 0 0) (ofW X) := by
  refine eqv_trans (add_respects (eqv_refl _) (add_respects (mul_respects ofW_zero (eqv_refl _))
    (add_respects (mul_respects ofW_zero (eqv_refl _)) (mul_respects ofW_zero (eqv_refl _))))) ?_
  exact CE.eqv [ofW X, eQ 7 1, eQ 7 2, eQ 7 3]
    (e1 := .add (.var 0) (.add (.mul (.const 0) (.var 1)) (.add (.mul (.const 0) (.var 2)) (.mul (.const 0) (.var 3)))))
    (e2 := .var 0) (fun v => by cering2) (fun v => by cering2)

/-! ## 3. From a kernel table to the box identity -/

/-- `L_q(λ, γ)` depends only on `γ mod q`. -/
theorem dftW_congrGP2 {P : ℕ} (lam : ZW → ZW) {g g' : ZW} (h : WDvd (P + 1 : ℕ) (g - g')) :
    Eqv (dftW P lam g) (dftW P lam g') :=
  bsum_respects fun x _ y _ => mul_respects (eqv_refl _) (phW_congr (by
    have := wdvd_mul_left (⟨x, y⟩ : ZW) h
    rw [mul_sub] at this
    obtain ⟨_, h2⟩ := wdvd_iff.mp this
    rwa [ZW.im_sub] at h2))

/-- The table predicate: for every residue `γ = x + yω mod q`, `X₁ = X₂ = X₃ = 0` and `X₀ = conj λ(γ) · q`. -/
def TabOKP2 (P S : ℕ) (lam : ZW → ZW) : Prop :=
  ∀ x, x < P + 1 → ∀ y, y < P + 1 →
    (XsP2 P S lam ⟨(x : ℤ), (y : ℤ)⟩ 1 = 0 ∧ XsP2 P S lam ⟨(x : ℤ), (y : ℤ)⟩ 2 = 0 ∧
      XsP2 P S lam ⟨(x : ℤ), (y : ℤ)⟩ 3 = 0) ∧
    XsP2 P S lam ⟨(x : ℤ), (y : ℤ)⟩ 0 = cjW (lam ⟨(x : ℤ), (y : ℤ)⟩) * ⟨((P + 1 : ℕ) : ℤ), 0⟩

/-- **The box identity from the kernel table**: `L_q(λ, γ) = conj λ(γ) · q` for all `γ`. -/
theorem onK_tabP2 {P S : ℕ} (h0 : 7 + 1 = (P + 1) * (S + 1)) {lam : ZW → ZW}
    (hper : ∀ z z' : ZW, WDvd ((P + 1 : ℕ) : ℤ) (z - z') → lam z = lam z') (T : TabOKP2 P S lam) (g : ZW) :
    Eqv (dftW P lam g) (ofW (cjW (lam g) * ⟨((P + 1 : ℕ) : ℤ), 0⟩)) := by
  have hq : 0 < P + 1 := Nat.succ_pos P
  have hd := mdW_dvd hq g
  have hd' : WDvd ((P + 1 : ℕ) : ℤ) (g - mdW (P + 1) g) := by
    obtain ⟨w, hw⟩ := hd
    exact ⟨-w, by rw [show g - mdW (P + 1) g = -(mdW (P + 1) g - g) by ring, hw]; ring⟩
  rw [hper g (mdW (P + 1) g) hd']
  refine eqv_trans (dftW_congrGP2 lam hd') ?_
  obtain ⟨⟨T1, T2, T3⟩, T0⟩ := T (mdP (P + 1) g.re) (md_lt hq _) (mdP (P + 1) g.im) (md_lt hq _)
  refine eqv_trans (dft_decP2 h0 lam _) ?_
  show Eqv (Z8WP2 (XsP2 P S lam ⟨(mdP (P + 1) g.re : ℤ), (mdP (P + 1) g.im : ℤ)⟩ 0)
    (XsP2 P S lam ⟨(mdP (P + 1) g.re : ℤ), (mdP (P + 1) g.im : ℤ)⟩ 1)
    (XsP2 P S lam ⟨(mdP (P + 1) g.re : ℤ), (mdP (P + 1) g.im : ℤ)⟩ 2)
    (XsP2 P S lam ⟨(mdP (P + 1) g.re : ℤ), (mdP (P + 1) g.im : ℤ)⟩ 3)) _
  rw [T1, T2, T3, T0]
  exact Z8W_valP2 _

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.dft_decP2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.dft_decP2

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.onK_tabP2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.onK_tabP2
