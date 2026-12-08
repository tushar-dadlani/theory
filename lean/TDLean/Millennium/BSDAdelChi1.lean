import TDLean.Millennium.BSDAdelTame3
import TDLean.Millennium.BSDSXChar

/-!
# Adelic-lite layer over `ℤ[ω]`, F1: the sextic Hecke characters as products of local components,
choice-free

`docs/adelic_scoping.md` §1.1, §5 (cost item F1). The finite Hecke character of `y² = x³ + D` on all of
`ℤ[ω]` is

    λ_D(z) = u · conj χ_D(u z),     u = uW (kP z)   (u z primary; u = 0 if 3 ∣ N z)      (`lamD`)

(`λ_D = conj χ_D` on primary `z`, `λ_D(εz) = ε̄ λ_D(z)`; for the cube sums it is `lamC`). **`lamD_regroup`**:

    λ_D = λ_2 · λ_3 · ∏_{ℓ^e ∥ D, ℓ ≥ 5} λ_{ℓ,e}

with

* `lam2 D` (place `2`): `χ₄(Nz)^{[D<0] + Σ_{ℓ≡3(4)} e_ℓ} · χ₈(Nz)^{v₂(D)} · χ_2(z)^{2 + v₂(D)}` — periodic
  mod `8` (`lam2_congr`), multiplicative (`lam2_mul`), unit-or-zero valued (`lam2_UZ`);
* `lam3 D` (place `3`): `u · (Nz/3)^{v₃(D)} · χ₃(uz)^{v₃(D)} · Π_{ℓ ∣ 4D, ℓ ≠ 3} χ_ℓ(u)^{e_ℓ}` — the
  primary normaliser `u` and all cross values `χ_ℓ(u)` live here; periodic mod `9` (`lam3_congr`),
  multiplicative (`lam3_mul`), `UZ` (`lam3_UZ`);
* `lamTm D = Π_{ℓ^e ∥ D, ℓ ≥ 5} tameF ℓ ^ e` (`pf`), whose factors are exactly the tame local characters
  `lamT ℓ e` of `BSDAdelTame3` (`lamTm_eq`: `pf` evaluates `g(ℓ)^e`); periodic mod `D` (`lamTm_congr`),
  multiplicative (`lamTm_mul`), `UZ`.

The `2`- and `3`-parts are opaque here (no Gauss sums: P2, P3). Consequences: `lamD_mul` (λ_D is
multiplicative on all of `ℤ[ω]`) and `lamD_congr` (periodic mod `72 D`).

For the class `D = 16E`, `E ≡ 1 (mod 4)` (`BSDSXChar.chiX`, good reduction at `2`): **`lamX_regroup`**:
`λ̃_E = λ̃_3 · lamTm E` — **no factor at `2`** (`λ_2 = 1`, `q₂ = 1`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. `pf` utilities -/

theorem pf_castW (g : ℕ → ℤ) : ∀ f n : ℕ, ((pf g f n : ℤ) : ZW) = pf (fun l => ((g l : ℤ) : ZW)) f n
  | 0, n => by unfold pf; rw [Int.cast_one]
  | f + 1, n => by
    unfold pf
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2, if_pos h2, Int.cast_mul, pf_castW g f]
    · rw [if_neg h2, if_neg h2, Int.cast_one]

/-- A multiplicatively closed property of the prime factors holds for `pf`. -/
theorem pf_prop {M : Type*} [CommRing M] (P : M → Prop) (h1 : P 1) (hm : ∀ a b, P a → P b → P (a * b))
    (g : ℕ → M) : ∀ f n : ℕ, n ≤ f → (∀ l, IsPrime l → l ∣ n → P (g l)) → P (pf g f n)
  | 0, _, _, _ => by unfold pf; exact h1
  | f + 1, n, hn, hg => by
    unfold pf
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2]
      obtain ⟨hlp, hl2, he, hlt, hm0⟩ := TDLean.Millennium.BSD.QT.lf_facts h2
      have hdl : TDLean.Factor.EuclidLoop.lf n ∣ n := ⟨_, he⟩
      have hdm : n / TDLean.Factor.EuclidLoop.lf n ∣ n := ⟨TDLean.Factor.EuclidLoop.lf n, by
        rw [Nat.mul_comm]; exact he⟩
      exact hm _ _ (hg _ hlp hdl) (pf_prop P h1 hm g f _ (by omega)
        (fun l hl hd => hg l hl (Nat.dvd_trans hd hdm)))
    · rw [if_neg h2]; exact h1

/-- `pf` of pointwise multiplicative factors is multiplicative. -/
theorem pf_mulF {M : Type*} [CommRing M] (g : ℕ → M → M) {f n : ℕ} (hn : n ≤ f) {a b : M}
    (h : ∀ l, IsPrime l → l ∣ n → g l (a * b) = g l a * g l b) :
    pf (fun l => g l (a * b)) f n = pf (fun l => g l a) f n * pf (fun l => g l b) f n := by
  rw [← pf_mul]; exact pf_congr f n hn h

theorem uz_one : UZ (1 : ZW) := Or.inr ⟨0, by decide, rfl⟩

theorem uz_pf (g : ℕ → ZW) {f n : ℕ} (hn : n ≤ f) (hg : ∀ l, IsPrime l → l ∣ n → UZ (g l)) :
    UZ (pf g f n) := pf_prop UZ uz_one (fun _ _ => uz_mul) g f n hn hg

/-- `χ_ℓ` is unit-or-zero valued for every `ℓ` (no primality needed). -/
theorem uz_chiLa (l : ℕ) (z : ZW) : UZ (chiL l z) := by
  unfold chiL
  by_cases h1 : l % 3 = 1
  · rw [if_pos h1]
    unfold chiS c3 chi6
    exact uz_mul (uz_pow (uz_uW7 _ (chiK6_lt _ _ _)) 2) (uz_cj (uz_pow (uz_uW7 _ (chiK6_lt _ _ _)) 2))
  · rw [if_neg h1]
    by_cases h2 : l % 3 = 2
    · rw [if_pos h2]
      unfold chiI
      exact uz_uW7 _ (by unfold chiKI; split_ifs <;> decide)
    · rw [if_neg h2]; exact uz_one

theorem uz_om (j : ℕ) : UZ (om j) := Or.inr ⟨_, Nat.mod_lt _ (by decide), rfl⟩

theorem uz_chi3S (z : ZW) : UZ (chi3S z) := uz_om _

theorem uz_int1 {t : ℤ} (h : t = 1 ∨ t = -1 ∨ t = 0) : UZ ((t : ℤ) : ZW) := by
  rcases h with rfl | rfl | rfl
  · exact uz_one
  · exact Or.inr ⟨3, by decide, rfl⟩
  · exact Or.inl rfl

theorem chi4s_val (t : ℤ) : chi4s t = 1 ∨ chi4s t = -1 ∨ chi4s t = 0 := by
  unfold chi4s c4r
  split_ifs <;> simp only [true_or, or_true]

theorem c8s_val (t : ℤ) : c8s t = 1 ∨ c8s t = -1 ∨ c8s t = 0 := by
  unfold c8s TDLean.Millennium.BSD.BC.c8r
  split_ifs <;> simp only [true_or, or_true]

theorem leg_val {l : ℕ} (hl : IsPrime l) (h3 : 3 ≤ l) (t : ℤ) : leg l t = 1 ∨ leg l t = -1 ∨ leg l t = 0 := by
  rcases Int.decEq (t % l) 0 with h | h
  · rcases leg_unit hl h3 t (fun hd => h (Int.emod_eq_zero_of_dvd hd)) with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (leg_dvd hl (Int.dvd_of_emod_eq_zero h)))

theorem nW_uW : ∀ k, k < 6 → nW (uW k) = 1 := by decide +kernel

theorem uW_kcomb : ∀ a, a < 7 → ∀ b, b < 7 → uW (kcomb a b) = uW a * uW b := by decide +kernel

theorem cjW_cjW (z : ZW) : cjW (cjW z) = z := by
  unfold cjW; refine ZW.ext ?_ ?_ <;> simp only <;> ring

theorem cjW_intW (n : ℤ) : cjW (n : ZW) = n := by
  refine ZW.ext ?_ ?_ <;> simp only [cjW, re_intCast, im_intCast, sub_zero, neg_zero]

/-! ## 2. The global character and its local components -/

/-- **The finite Hecke character** `λ_D(z) = u · conj χ_D(uz)`, `u = uW (kP z)`. -/
def lamD (D : ℤ) (z : ZW) : ZW := cjW (chiD D (uW (kP z) * z)) * uW (kP z)

/-- The quadratic characters at the place `2`: `χ₄^{[D<0]} Π_{ℓ^e ∥ D} (χ₈ if ℓ = 2, χ₄ if ℓ ≡ 3 (4))^e`. -/
def q2 (D : ℤ) (t : ℤ) : ℤ :=
  (if D < 0 then chi4s t else 1) *
    pf (fun l => if l = 2 then c8s t else if l % 4 = 3 then chi4s t else 1) D.natAbs D.natAbs

/-- **The place-`2` component** `λ_2(z) = q₂(Nz) · χ_2(z)^{2 + v₂(D)}`. -/
def lam2 (D : ℤ) (z : ZW) : ZW :=
  ((q2 D (nW z) : ℤ) : ZW) * pf (fun l => if l = 2 then chiL 2 z else 1) (4 * D.natAbs) (4 * D.natAbs)

/-- The place-`3` component with fuels `nq` (quadratic) and `nc` (cubic). -/
def lam3G (nq nc : ℕ) (z : ZW) : ZW :=
  uW (kP z) * ((pf (fun l => if l = 3 then leg 3 (nW z) else 1) nq nq : ℤ) : ZW) *
    pf (fun l => if l = 3 then chi3S (uW (kP z) * z) else chiL l (uW (kP z))) nc nc

/-- **The place-`3` component** `λ_3(z) = u (Nz/3)^{v₃} χ₃(uz)^{v₃} Π_{ℓ ≠ 3} χ_ℓ(u)^{e_ℓ}`. -/
def lam3 (D : ℤ) (z : ZW) : ZW := lam3G D.natAbs (4 * D.natAbs) z

/-- **The tame part** `Π_{ℓ^e ∥ n, ℓ ≥ 5} tameF ℓ ^ e`. -/
def lamTm (D : ℤ) (z : ZW) : ZW := pf (fun l => if 5 ≤ l then tameF l z else 1) D.natAbs D.natAbs

/-! ## 3. Pointwise factorisations of the local symbols -/

theorem prime_cases {l : ℕ} (hl : IsPrime l) : l = 2 ∨ l = 3 ∨ 5 ≤ l := by
  have h2 := hl.1
  rcases Nat.lt_or_ge l 4 with h | h
  · rcases Nat.lt_or_ge l 3 with h' | h'
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · rcases Nat.lt_or_ge l 5 with h' | h'
    · exfalso
      have e : l = 4 := by omega
      subst e
      rcases hl.2 2 ⟨2, rfl⟩ with e | e <;> exact absurd e (by decide)
    · exact Or.inr (Or.inr h')

/-- `qL ℓ = (place-2 part) · (place-3 part) · (tame part)` at a prime `ℓ`. -/
theorem qL_split {l : ℕ} (hl : IsPrime l) (t : ℤ) :
    qL l t = (if l = 2 then c8s t else if l % 4 = 3 then chi4s t else 1) *
      ((if l = 3 then leg 3 t else 1) * (if 5 ≤ l then leg l t else 1)) := by
  unfold qL
  rcases prime_cases hl with rfl | rfl | h5
  · rw [if_pos rfl, if_pos rfl, if_neg (by decide), if_neg (by decide)]; ring
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, if_pos rfl, if_neg (by decide)]; ring
  · have hodd := prime_odd hl (by omega)
    have a2 : l ≠ 2 := by omega
    have a3 : l ≠ 3 := by omega
    simp only [a2, a3, h5, if_false, if_true]
    by_cases h4 : l % 4 = 1
    · simp only [h4, if_true]; rw [if_neg (by decide)]; ring
    · have b : l % 4 = 3 := by omega
      simp only [h4, b, if_false, if_true]; rw [if_neg (by decide)]; ring

theorem qD_split (D t : ℤ) : qD D t = q2 D t *
    (pf (fun l => if l = 3 then leg 3 t else 1) D.natAbs D.natAbs *
      pf (fun l => if 5 ≤ l then leg l t else 1) D.natAbs D.natAbs) := by
  unfold qD q2
  rw [← pf_mul, pf_congr (h := fun l => (if l = 2 then c8s t else if l % 4 = 3 then chi4s t else 1) *
      ((if l = 3 then leg 3 t else 1) * (if 5 ≤ l then leg l t else 1))) _ _ (le_refl _)
      (fun l hl _ => qL_split hl t), pf_mul]
  ring

/-- `χ'_ℓ(uz) = (place-3 part at u) · (tame part) · (place-2 part)` at a prime `ℓ`. -/
theorem chiL'_split {l : ℕ} (hl : IsPrime l) (u z : ZW) :
    chiL' l (u * z) = (if l = 3 then chi3S (u * z) else chiL l u) *
      ((if 5 ≤ l then chiL l z else 1) * (if l = 2 then chiL 2 z else 1)) := by
  unfold chiL'
  rcases prime_cases hl with rfl | rfl | h5
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
      chiL_mul isPrime2 (by decide)]; ring
  · rw [if_pos rfl, if_pos rfl, if_neg (by decide), if_neg (by decide)]; ring
  · rw [if_neg (by omega), if_neg (by omega), if_pos h5, if_neg (by omega), chiL_mul hl (by omega)]; ring

theorem pf_four (g : ℕ → ZW) (hg : g 2 = 1) {D : ℤ} (hD : D ≠ 0) :
    pf g (4 * D.natAbs) (4 * D.natAbs) = pf g D.natAbs D.natAbs := by
  have h := pf_pow2X g (natAbs_pos hD) 2 (4 * D.natAbs) D.natAbs (by omega) (le_refl _)
  rw [show 2 ^ 2 * D.natAbs = 4 * D.natAbs by ring, hg, one_pow, one_mul] at h
  exact h

theorem tameF_split (l : ℕ) (z : ZW) :
    (if 5 ≤ l then tameF l z else 1) = ((if 5 ≤ l then leg l (nW z) else 1 : ℤ) : ZW) *
      (if 5 ≤ l then chiL l z else 1) := by
  by_cases h : 5 ≤ l
  · rw [if_pos h, if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h, if_neg h, Int.cast_one, one_mul]

/-! ## 4. The regrouping -/

/-- **F1: `λ_D = λ_2 · λ_3 · Π_{ℓ ≥ 5} λ_{ℓ,e}`.** -/
theorem lamD_regroup {D : ℤ} (hD : D ≠ 0) (z : ZW) : lamD D z = lam2 D z * lam3 D z * lamTm D z := by
  unfold lamD lam2 lam3 lam3G lamTm
  rcases Nat.lt_or_ge (kP z) 6 with hk | hk
  · have hN : nW (uW (kP z) * z) = nW z := by rw [nW_mul, nW_uW _ hk, one_mul]
    unfold chiD
    rw [hN, cjW_mul, cjW_intW, cjW_cjW, qD_split]
    unfold cubD
    rw [pf_congr (h := fun l => (if l = 3 then chi3S (uW (kP z) * z) else chiL l (uW (kP z))) *
        ((if 5 ≤ l then chiL l z else 1) * (if l = 2 then chiL 2 z else 1))) _ _ (le_refl _)
        (fun l hl _ => chiL'_split hl _ z), pf_mul, pf_mul,
      pf_four (fun l => if 5 ≤ l then chiL l z else 1) (if_neg (by decide)) hD,
      pf_congr (h := fun l => ((if 5 ≤ l then leg l (nW z) else 1 : ℤ) : ZW) *
        (if 5 ≤ l then chiL l z else 1)) _ _ (le_refl _) (fun l _ _ => tameF_split l z), pf_mul,
      ← pf_castW]
    push_cast
    ring
  · have h6 : kP z = 6 := by have := kP_lt7 z; omega
    rw [h6, show uW 6 = 0 from rfl]; ring

/-! ## 5. Properties of the components -/

theorem q2_mul (D t s : ℤ) : q2 D (t * s) = q2 D t * q2 D s := by
  unfold q2
  have e := pf_mulF (M := ℤ) (fun l t => if l = 2 then c8s t else if l % 4 = 3 then chi4s t else 1)
    (f := D.natAbs) (n := D.natAbs) (le_refl _) (a := t) (b := s) (fun l _ _ => by
      beta_reduce
      by_cases h2 : l = 2
      · rw [if_pos h2, if_pos h2, if_pos h2, c8s_mul]
      · rw [if_neg h2, if_neg h2, if_neg h2]
        by_cases h4 : l % 4 = 3
        · rw [if_pos h4, if_pos h4, if_pos h4, chi4s_mul]
        · rw [if_neg h4, if_neg h4, if_neg h4]; ring)
  simp only at e
  rw [e]
  by_cases hD : D < 0
  · rw [if_pos hD, if_pos hD, if_pos hD, chi4s_mul]; ring
  · rw [if_neg hD, if_neg hD, if_neg hD]; ring

theorem lam2_mul (D : ℤ) (z w : ZW) : lam2 D (z * w) = lam2 D z * lam2 D w := by
  unfold lam2
  rw [nW_mul, q2_mul, pf_mulF (fun l z => if l = 2 then chiL 2 z else 1) (le_refl _) (fun l _ _ => by
    beta_reduce
    by_cases h2 : l = 2
    · rw [if_pos h2, if_pos h2, if_pos h2, chiL_mul isPrime2 (by decide)]
    · rw [if_neg h2, if_neg h2, if_neg h2]; ring), Int.cast_mul]
  ring

theorem q2_congr (D : ℤ) {t s : ℤ} (h : (8 : ℤ) ∣ t - s) : q2 D t = q2 D s := by
  have h4 : (4 : ℤ) ∣ t - s := dvd_trans ⟨2, by ring⟩ h
  unfold q2
  rw [pf_congr (h := fun l => if l = 2 then c8s s else if l % 4 = 3 then chi4s s else 1) _ _ (le_refl _)
    (fun l _ _ => by rw [c8s_congr h, chi4s_congr h4])]
  rw [chi4s_congr h4]

/-- **`λ_2` is periodic mod `8`.** -/
theorem lam2_congr (D : ℤ) {z z' : ZW} (h : WDvd 8 (z - z')) : lam2 D z = lam2 D z' := by
  unfold lam2
  rw [q2_congr D (nW_sub_dvd h), chiL_congr isPrime2 (by decide) (wdvd_of_dvd (l := 2) ⟨4, by ring⟩ h)]

theorem lam2_UZ (D : ℤ) (z : ZW) : UZ (lam2 D z) := by
  unfold lam2 q2
  rw [Int.cast_mul, pf_castW]
  refine uz_mul (uz_mul ?_ (uz_pf _ (le_refl _) fun l _ _ => ?_)) (uz_pf _ (le_refl _) fun l _ _ => ?_)
  · by_cases hD : D < 0
    · rw [if_pos hD]; exact uz_int1 (chi4s_val _)
    · rw [if_neg hD]; exact uz_one
  · show UZ (((if l = 2 then c8s (nW z) else if l % 4 = 3 then chi4s (nW z) else 1 : ℤ)) : ZW)
    by_cases h2 : l = 2
    · rw [if_pos h2]; exact uz_int1 (c8s_val _)
    · rw [if_neg h2]
      by_cases h4 : l % 4 = 3
      · rw [if_pos h4]; exact uz_int1 (chi4s_val _)
      · rw [if_neg h4]; exact uz_int1 (Or.inl rfl)
  · show UZ (if l = 2 then chiL 2 z else 1)
    by_cases h2 : l = 2
    · rw [if_pos h2]; exact uz_chiLa 2 z
    · rw [if_neg h2]; exact uz_one

theorem kP_congr9 {z z' : ZW} (h : WDvd 9 (z - z')) : kP z = kP z' := by
  obtain ⟨h1, h2⟩ := wdvd_iff.mp h
  rw [ZW.re_sub] at h1; rw [ZW.im_sub] at h2
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact kP_congr (by omega) (by omega)

/-- **`λ_3` is periodic mod `9`.** -/
theorem lam3G_congr (nq nc : ℕ) {z z' : ZW} (h : WDvd 9 (z - z')) : lam3G nq nc z = lam3G nq nc z' := by
  unfold lam3G
  have hk := kP_congr9 h
  have h3 : WDvd 3 (z - z') := wdvd_of_dvd (l := 3) ⟨3, by ring⟩ h
  rw [hk, pf_congr (h := fun l => if l = 3 then leg 3 (nW z') else 1) _ _ (le_refl _)
      (fun l _ _ => by rw [leg_congr 3 (nW_sub_dvd h3)]),
    pf_congr (h := fun l => if l = 3 then chi3S (uW (kP z') * z') else chiL l (uW (kP z'))) _ _ (le_refl _)
      (fun l _ _ => by
        rw [chi3S_congr (z := uW (kP z') * z) (u := uW (kP z') * z') (by
          have := (wdvd_iff.mp (wdvd_mul_left (uW (kP z')) h)).2
          rwa [mul_sub, im_sub] at this)])]

theorem lam3_congr (D : ℤ) {z z' : ZW} (h : WDvd 9 (z - z')) : lam3 D z = lam3 D z' := lam3G_congr _ _ h

theorem lam3G_UZ (nq nc : ℕ) (z : ZW) : UZ (lam3G nq nc z) := by
  unfold lam3G
  rw [pf_castW]
  refine uz_mul (uz_mul (uz_uW7 _ (kP_lt7 z)) (uz_pf _ (le_refl _) fun l _ _ => ?_))
    (uz_pf _ (le_refl _) fun l _ _ => ?_)
  · show UZ (((if l = 3 then leg 3 (nW z) else 1 : ℤ)) : ZW)
    by_cases h3 : l = 3
    · rw [if_pos h3]; exact uz_int1 (leg_val isPrime3 (le_refl 3) _)
    · rw [if_neg h3]; exact uz_one
  · show UZ (if l = 3 then chi3S (uW (kP z) * z) else chiL l (uW (kP z)))
    by_cases h3 : l = 3
    · rw [if_pos h3]; exact uz_chi3S _
    · rw [if_neg h3]; exact uz_chiLa l _

/-- **`λ_3` is multiplicative** (`kP (zw) = kP z ⊕ kP w`, `χ₃` multiplicative on primary elements). -/
theorem lam3G_mul (nq nc : ℕ) (z w : ZW) : lam3G nq nc (z * w) = lam3G nq nc z * lam3G nq nc w := by
  unfold lam3G
  rcases Nat.lt_or_ge (kP z) 6 with hz | hz
  · rcases Nat.lt_or_ge (kP w) 6 with hw | hw
    · have hk : uW (kP (z * w)) = uW (kP z) * uW (kP w) := by
        rw [kP_mul]; exact uW_kcomb _ (kP_lt7 z) _ (kP_lt7 w)
      have hp : uW (kP (z * w)) * (z * w) = (uW (kP z) * z) * (uW (kP w) * w) := by rw [hk]; ring
      rw [hp, hk, nW_mul,
        pf_mulF (M := ℤ) (fun l t => if l = 3 then leg 3 t else 1) (le_refl _) (a := nW z) (b := nW w)
          (fun l _ _ => by
            beta_reduce
            by_cases h3 : l = 3
            · rw [if_pos h3, if_pos h3, if_pos h3, leg_mul isPrime3 (le_refl 3)]
            · rw [if_neg h3, if_neg h3, if_neg h3]; ring), Int.cast_mul]
      have e : pf (fun l => if l = 3 then chi3S ((uW (kP z) * z) * (uW (kP w) * w)) else
            chiL l (uW (kP z) * uW (kP w))) nc nc =
          pf (fun l => if l = 3 then chi3S (uW (kP z) * z) else chiL l (uW (kP z))) nc nc *
          pf (fun l => if l = 3 then chi3S (uW (kP w) * w) else chiL l (uW (kP w))) nc nc := by
        rw [← pf_mul]
        refine pf_congr nc nc (le_refl _) fun l hl _ => ?_
        by_cases h3 : l = 3
        · rw [if_pos h3, if_pos h3, if_pos h3, chi3S_mul (kP_spec hz) (kP_spec hw)]
        · rw [if_neg h3, if_neg h3, if_neg h3, chiL_mul hl h3]
      rw [e]
      ring
    · have h6 : kP w = 6 := by have := kP_lt7 w; omega
      have h6' : kP (z * w) = 6 := by rw [kP_mul, h6]; unfold kcomb; rw [if_neg (by omega)]
      rw [h6, h6', show uW 6 = 0 from rfl]; ring
  · have h6 : kP z = 6 := by have := kP_lt7 z; omega
    have h6' : kP (z * w) = 6 := by rw [kP_mul, h6]; unfold kcomb; rw [if_neg (by omega)]
    rw [h6, h6', show uW 6 = 0 from rfl]; ring

theorem lam3_mul (D : ℤ) (z w : ZW) : lam3 D (z * w) = lam3 D z * lam3 D w := lam3G_mul _ _ z w

theorem lam3_UZ (D : ℤ) (z : ZW) : UZ (lam3 D z) := lam3G_UZ _ _ z

theorem dvd_natAbs' {D : ℤ} {l : ℕ} (h : l ∣ D.natAbs) : (l : ℤ) ∣ D := by
  exact Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast]; exact h)

theorem lamTm_mul (D : ℤ) (z w : ZW) : lamTm D (z * w) = lamTm D z * lamTm D w := by
  unfold lamTm
  exact pf_mulF (fun l z => if 5 ≤ l then tameF l z else 1) (le_refl _) (fun l hl _ => by
    beta_reduce
    by_cases h5 : 5 ≤ l
    · rw [if_pos h5, if_pos h5, if_pos h5, tameF_mul hl h5]
    · rw [if_neg h5, if_neg h5, if_neg h5]; ring)

/-- **The tame part is periodic mod `D`.** -/
theorem lamTm_congr (D : ℤ) {z z' : ZW} (h : WDvd D (z - z')) : lamTm D z = lamTm D z' := by
  unfold lamTm
  refine pf_congr _ _ (le_refl _) fun l hl hd => ?_
  by_cases h5 : 5 ≤ l
  · rw [if_pos h5, if_pos h5, tameF_congr hl h5 (wdvd_of_dvd (dvd_natAbs' hd) h)]
  · rw [if_neg h5, if_neg h5]

theorem lamTm_UZ (D : ℤ) (z : ZW) : UZ (lamTm D z) := by
  unfold lamTm
  refine uz_pf _ (le_refl _) fun l hl _ => ?_
  by_cases h5 : 5 ≤ l
  · rw [if_pos h5]
    have := (lamT_tame (e := 1) hl h5 (by decide)).unit z
    unfold lamT at this; rwa [pow_one] at this
  · rw [if_neg h5]; exact uz_one

/-- The only prime dividing `ℓ^e` is `ℓ`. -/
theorem prime_dvd_ppow {l p : ℕ} (hl : IsPrime l) (hp : IsPrime p) : ∀ e, p ∣ l ^ e → p = l
  | 0, h => by
    exfalso; rw [pow_zero] at h; have := Nat.le_of_dvd (by decide) h; have := hp.1; omega
  | e + 1, h => by
    have h' : (p : ℤ) ∣ ((l ^ e : ℕ) : ℤ) * (l : ℤ) := by
      rw [← Nat.cast_mul, ← pow_succ]; exact Int.ofNat_dvd.mpr h
    rcases zdvd_mul hp _ _ h' with h1 | h1
    · exact prime_dvd_ppow hl hp e (Int.ofNat_dvd.mp h1)
    · rcases hl.2 p (Int.ofNat_dvd.mp h1) with e1 | e1
      · exfalso; have := hp.1; omega
      · exact e1

/-- `pf g` at a prime power: `g(ℓ)^e`. -/
theorem pf_ppow {M : Type*} [CommRing M] (g : ℕ → M) {l : ℕ} (hl : IsPrime l) :
    ∀ e f : ℕ, l ^ e ≤ f → pf g f (l ^ e) = g l ^ e
  | 0, f, _ => by
    cases f with
    | zero => unfold pf; rw [pow_zero]
    | succ f =>
      have h1 : ¬ 2 ≤ l ^ 0 := by rw [pow_zero]; omega
      unfold pf; rw [if_neg h1, pow_zero]
  | e + 1, f, hf => by
    have hl2 := hl.1
    have hpos : 0 < l ^ e := Nat.pow_pos (by omega)
    have hlt : l ^ e < l ^ (e + 1) := by
      rw [pow_succ]; exact Nat.lt_of_lt_of_le (by omega : l ^ e < l ^ e * 2) (Nat.mul_le_mul_left _ hl2)
    have h2 : 2 ≤ l ^ (e + 1) := by rw [pow_succ]; exact Nat.le_trans hl2 (Nat.le_mul_of_pos_left l hpos)
    obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 1 := ⟨f - 1, by omega⟩
    unfold pf
    rw [if_pos h2]
    obtain ⟨hlp, -, he, -, -⟩ := TDLean.Millennium.BSD.QT.lf_facts h2
    have hq : TDLean.Factor.EuclidLoop.lf (l ^ (e + 1)) = l := prime_dvd_ppow hl hlp (e + 1) ⟨_, he⟩
    have hdiv : l ^ (e + 1) / l = l ^ e := by rw [pow_succ, Nat.mul_div_cancel _ (by omega : 0 < l)]
    rw [hq, hdiv, pf_ppow g hl e f0 (by omega), pow_succ]
    ring

/-- **The tame factors are the P1 local characters**: at `D = ℓ^e`, `lamTm = lamT ℓ e`. -/
theorem lamTm_pow {l : ℕ} (hl : IsPrime l) (h5 : 5 ≤ l) (e : ℕ) (z : ZW) :
    lamTm ((l ^ e : ℕ) : ℤ) z = lamT l e z := by
  unfold lamTm lamT
  rw [Int.natAbs_natCast, pf_ppow _ hl e _ (le_refl _), if_pos h5]

/-! ## 6. Consequences for `λ_D` -/

/-- **`λ_D` is multiplicative on all of `ℤ[ω]`.** -/
theorem lamD_mul {D : ℤ} (hD : D ≠ 0) (z w : ZW) : lamD D (z * w) = lamD D z * lamD D w := by
  rw [lamD_regroup hD, lamD_regroup hD, lamD_regroup hD, lam2_mul, lam3_mul, lamTm_mul]; ring

/-- **`λ_D` is periodic mod `72 D`.** -/
theorem lamD_congr {D : ℤ} (hD : D ≠ 0) {z z' : ZW} (h : WDvd (72 * D) (z - z')) : lamD D z = lamD D z' := by
  rw [lamD_regroup hD, lamD_regroup hD, lam2_congr D (wdvd_of_dvd ⟨9 * D, by ring⟩ h),
    lam3_congr D (wdvd_of_dvd ⟨8 * D, by ring⟩ h), lamTm_congr D (wdvd_of_dvd ⟨72, by ring⟩ h)]

theorem lamD_UZ {D : ℤ} (hD : D ≠ 0) (z : ZW) : UZ (lamD D z) := by
  rw [lamD_regroup hD]; exact uz_mul (uz_mul (lam2_UZ D z) (lam3_UZ D z)) (lamTm_UZ D z)

/-! ## 7. The class `D ≡ 16 (mod 64)`: no factor at `2` -/

/-- The finite Hecke character of `y² + y = x³ + k` (`E = 4k + 1`): `λ̃_E(z) = u · conj χ̃_E(uz)`. -/
def lamX (E : ℤ) (z : ZW) : ZW := cjW (chiX E (uW (kP z) * z)) * uW (kP z)

/-- The place-`3` component of `λ̃_E`. -/
def lam3X (E : ℤ) (z : ZW) : ZW := lam3G E.natAbs E.natAbs z

theorem odd_prime_cases {l : ℕ} (hl : IsPrime l) (h2 : l ≠ 2) : l = 3 ∨ 5 ≤ l := by
  rcases prime_cases hl with h | h | h
  · exact absurd h h2
  · exact Or.inl h
  · exact Or.inr h

theorem dvd_odd_ne2 {E : ℤ} (hE : E % 2 = 1) {l : ℕ} (hd : l ∣ E.natAbs) : l ≠ 2 := fun e => by
  subst e
  obtain ⟨c, hc⟩ := dvd_natAbs' hd
  omega

/-- **F1 for the class `D = 16E`: `λ̃_E = λ̃_3 · Π_{ℓ ≥ 5} λ_{ℓ,e}`** (no factor at `2`). -/
theorem lamX_regroup {E : ℤ} (hE : E % 2 = 1) (z : ZW) : lamX E z = lam3X E z * lamTm E z := by
  unfold lamX lam3X lam3G lamTm
  rcases Nat.lt_or_ge (kP z) 6 with hk | hk
  · have hN : nW (uW (kP z) * z) = nW z := by rw [nW_mul, nW_uW _ hk, one_mul]
    unfold chiX qX cubX
    rw [hN, cjW_mul, cjW_intW, cjW_cjW]
    rw [pf_congr (h := fun l => (if l = 3 then leg 3 (nW z) else 1) * (if 5 ≤ l then leg l (nW z) else 1))
        _ _ (le_refl _) (fun l hl hd => by
          beta_reduce
          rcases odd_prime_cases hl (dvd_odd_ne2 hE hd) with rfl | h5
          · rw [if_pos rfl, if_neg (by decide)]; ring
          · rw [if_neg (by omega), if_pos h5]; ring), pf_mul,
      pf_congr (h := fun l => (if l = 3 then chi3S (uW (kP z) * z) else chiL l (uW (kP z))) *
        (if 5 ≤ l then chiL l z else 1)) _ _ (le_refl _) (fun l hl hd => by
          beta_reduce
          unfold chiL'
          rcases odd_prime_cases hl (dvd_odd_ne2 hE hd) with rfl | h5
          · rw [if_pos rfl, if_pos rfl, if_neg (by decide)]; ring
          · rw [if_neg (by omega), if_neg (by omega), if_pos h5, chiL_mul hl (by omega)]), pf_mul,
      pf_congr (h := fun l => ((if 5 ≤ l then leg l (nW z) else 1 : ℤ) : ZW) *
        (if 5 ≤ l then chiL l z else 1)) _ _ (le_refl _) (fun l _ _ => tameF_split l z), pf_mul,
      ← pf_castW]
    push_cast
    ring
  · have h6 : kP z = 6 := by have := kP_lt7 z; omega
    rw [h6, show uW 6 = 0 from rfl]; ring

theorem lamX_mul {E : ℤ} (hE : E % 2 = 1) (z w : ZW) : lamX E (z * w) = lamX E z * lamX E w := by
  rw [lamX_regroup hE, lamX_regroup hE, lamX_regroup hE]
  unfold lam3X
  rw [lam3G_mul, lamTm_mul]; ring

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamD_regroup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamD_regroup

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamX_regroup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamX_regroup

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamD_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamD_mul

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamD_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamD_congr

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamD_UZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamD_UZ

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam2_UZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam2_UZ

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamTm_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamTm_pow

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamX_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamX_mul

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam2_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam2_mul

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam2_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam2_congr

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam3_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam3_mul

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam3_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam3_congr

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam3_UZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam3_UZ

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamTm_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamTm_mul

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamTm_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamTm_congr

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamTm_UZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamTm_UZ
