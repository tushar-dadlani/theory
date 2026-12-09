/-
  TDLean.Audit.RVZGal1 -- **route T, T3: the `p`-torsion of `E₁ : Y² = X³ − 432` over a field, generically**
  (Classical, Audit only).

  Let `F` be a field of characteristic `0`, `p = 2m + 1`, and `Q : ℤ × ℤ →+ E₁(F)` an additive map with kernel
  exactly `pℤ × pℤ` (in the application `Q(a, b)` is the image of `(a + bω)/p` under the complex uniformisation,
  lifted to the algebraic numbers).

  * `tors_surj`: **every** `p`-torsion point of `E₁(F)` is some `Q x` (counting: the `p² − 1` points `Q x`,
    `x ≠ 0`, have at least `(p² − 1)/2` distinct `X`-coordinates, all roots of `preΨ_p`, which has degree
    `(p² − 1)/2`; so they exhaust the roots, and `Y` is fixed up to sign by `X`);
  * `omegaPt w : (X, Y) ↦ (wX, Y)` (the automorphism `[ω]` for `w³ = 1`) and `xc` (the `X`-coordinate, `0` at
    `0`), with `Point.map f ∘ omegaPt w = omegaPt (f w) ∘ Point.map f`;
  * `gal_action`: if moreover `Q (ω x) = [w] (Q x)` (`w² + w + 1 = 0`), then every ring automorphism `σ` of `F`
    acts on the torsion `ℤ[ω]`-semilinearly: for some `ρ`, either `σ w = w` and `σ(Q x) = Q(x ρ)` for all `x`,
    or `σ w = w²` and `σ(Q x) = Q(x̄ ρ)` for all `x`.

  `ℤ × ℤ` carries the multiplication of `ℤ[ω]`, `(a, b) ↔ a + bω`: `omul`, `oconj`, `onrm`, `omulω`.
-/
import TDLean.Audit.RVZEdsBridge
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Data.Int.Interval

open Polynomial WeierstrassCurve

noncomputable section

set_option linter.unusedSectionVars false

namespace TDLean.Audit.RVZGal

open TDLean.Audit.RVZEdsBridge

/-! ### `ℤ[ω]` on `ℤ × ℤ` -/

/-- `(a + bω)(c + dω) = (ac − bd) + (ad + bc − bd)ω`. -/
def omul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- `conj(a + bω) = (a − b) − bω`. -/
def oconj (x : ℤ × ℤ) : ℤ × ℤ := (x.1 - x.2, -x.2)

/-- `N(a + bω) = a² − ab + b²`. -/
def onrm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- `ω (a + bω) = −b + (a − b)ω`. -/
def omulω (x : ℤ × ℤ) : ℤ × ℤ := (-x.2, x.1 - x.2)

lemma omul_oconj (x : ℤ × ℤ) : omul x (oconj x) = (onrm x, 0) := by
  simp only [omul, oconj, onrm, Prod.mk.injEq]; constructor <;> ring

lemma onrm_oconj (x : ℤ × ℤ) : onrm (oconj x) = onrm x := by
  simp only [onrm, oconj]; ring

/-- The reduction of `x` into `[0, p)²`. -/
def red (p : ℕ) (x : ℤ × ℤ) : ℤ × ℤ := (x.1 % p, x.2 % p)

/-- The nonzero residues `[0, p)² ∖ {0}`. -/
def Sset (p : ℕ) : Finset (ℤ × ℤ) := (Finset.Ico (0 : ℤ) p ×ˢ Finset.Ico (0 : ℤ) p).erase 0

lemma mem_Sset {p : ℕ} {x : ℤ × ℤ} :
    x ∈ Sset p ↔ x ≠ 0 ∧ (0 ≤ x.1 ∧ x.1 < p) ∧ (0 ≤ x.2 ∧ x.2 < p) := by
  simp [Sset, Finset.mem_Ico]

lemma card_Sset (p : ℕ) : (Sset p).card = p * p - 1 := by
  have h0 : (0 : ℤ × ℤ) ∈ Finset.Ico (0 : ℤ) p ×ˢ Finset.Ico (0 : ℤ) p ↔ 0 < p := by
    simp [Finset.mem_Ico]
  by_cases hp : 0 < p
  · rw [Sset, Finset.card_erase_of_mem (h0.2 hp), Finset.card_product, Int.card_Ico]; simp
  · have : p = 0 := by omega
    subst this; simp [Sset]

/-- Two residues in `[0, p)` congruent mod `p` are equal. -/
lemma eq_of_dvd_sub {p : ℕ} {a b : ℤ} (ha : 0 ≤ a ∧ a < p) (hb : 0 ≤ b ∧ b < p)
    (h : (p : ℤ) ∣ a - b) : a = b := by
  have h1 : a % p = a := Int.emod_eq_of_lt ha.1 ha.2
  have h2 : b % p = b := Int.emod_eq_of_lt hb.1 hb.2
  have : a % p = b % p := ((Int.modEq_iff_dvd).2 h).symm
  omega

lemma red_bounds {p : ℕ} (hp : 0 < p) (a : ℤ) : 0 ≤ a % p ∧ a % p < p :=
  ⟨Int.emod_nonneg _ (by exact_mod_cast hp.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast hp)⟩

lemma dvd_sub_emod (p : ℕ) (a : ℤ) : (p : ℤ) ∣ a % p - a := by
  have := Int.emod_add_mul_ediv a p
  exact ⟨-(a / p), by linarith⟩

/-! ### The curve `E₁` over a field -/

variable {F : Type*} [Field F]

/-- Points of `E₁` over `F`. -/
abbrev Pt (F : Type*) [Field F] := (E1.baseChange F).toAffine.Point

lemma E1F_a : (E1.baseChange F).a₁ = 0 ∧ (E1.baseChange F).a₂ = 0 ∧ (E1.baseChange F).a₃ = 0 ∧
    (E1.baseChange F).a₄ = 0 ∧ (E1.baseChange F).a₆ = -432 := by
  simp [E1]

lemma E1F_equation_iff {x y : F} :
    (E1.baseChange F).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 432 := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := E1F_a (F := F)
  rw [Affine.equation_iff, h1, h2, h3, h4, h6]
  constructor <;> intro h <;> linear_combination h

lemma E1F_nonsingular_iff [CharZero F] {x y : F} :
    (E1.baseChange F).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - 432 := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := E1F_a (F := F)
  rw [Affine.nonsingular_iff', E1F_equation_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rw [h1, h2, h3, h4]
  by_contra hc
  push_neg at hc
  obtain ⟨hx, hy⟩ := hc
  have hy0 : y = 0 := by
    have : (2 : F) * y = 0 := by linear_combination hy
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have hx0 : x = 0 := by
    have : (3 : F) * x ^ 2 = 0 := by linear_combination -hx
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 this).resolve_left (by norm_num : (3 : F) ≠ 0))
  rw [hx0, hy0] at h
  norm_num at h

lemma E1F_negY (x y : F) : (E1.baseChange F).toAffine.negY x y = -y := by
  simp [Affine.negY, E1]

/-- The `X`-coordinate (junk `0` at the origin). -/
def xc : Pt F → F
  | .zero => 0
  | .some x _ _ => x

@[simp] lemma xc_zero : xc (0 : Pt F) = 0 := rfl
@[simp] lemma xc_some {x y : F} (h : (E1.baseChange F).toAffine.Nonsingular x y) :
    xc (.some x y h : Pt F) = x := rfl

open Classical in
/-- `[w] : (X, Y) ↦ (wX, Y)` (meaningful for `w³ = 1`; junk `0` otherwise). -/
def omegaPt (w : F) : Pt F → Pt F
  | .zero => 0
  | .some x y _ =>
    if h : (E1.baseChange F).toAffine.Nonsingular (w * x) y then .some (w * x) y h else 0

lemma omegaPt_zero (w : F) : omegaPt w (0 : Pt F) = 0 := rfl

lemma omegaPt_nonsingular [CharZero F] {w x y : F} (hw : w ^ 3 = 1)
    (h : (E1.baseChange F).toAffine.Nonsingular x y) :
    (E1.baseChange F).toAffine.Nonsingular (w * x) y := by
  rw [E1F_nonsingular_iff] at h ⊢
  rw [mul_pow, hw, one_mul]; exact h

lemma omegaPt_some [CharZero F] {w x y : F} (hw : w ^ 3 = 1)
    (h : (E1.baseChange F).toAffine.Nonsingular x y) :
    omegaPt w (.some x y h) = .some (w * x) y (omegaPt_nonsingular hw h) := by
  simp only [omegaPt, dif_pos (omegaPt_nonsingular hw h)]

lemma some_eq_some {x y x' y' : F} {h : (E1.baseChange F).toAffine.Nonsingular x y}
    {h' : (E1.baseChange F).toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    (Affine.Point.some x y h : Pt F) = .some x' y' h' := by
  subst hx hy; rfl

lemma omegaPt_omegaPt [CharZero F] {w : F} (hw : w ^ 3 = 1) (R : Pt F) :
    omegaPt w (omegaPt w R) = omegaPt (w ^ 2) R := by
  have hw2 : (w ^ 2) ^ 3 = 1 := by rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hw, one_pow]
  rcases R with _ | ⟨x, y, h⟩
  · rfl
  · rw [omegaPt_some hw, omegaPt_some hw, omegaPt_some hw2]
    exact some_eq_some (by ring) rfl

variable [DecidableEq F]

section Map

variable {K : Type*} [Field K] [DecidableEq K] (f : F →+* K)

/-- `Point.map` along a ring hom (via `ℤ`-algebra homs). -/
def pmap : Pt F →+ Pt K := Affine.Point.map (W' := E1) (S := ℤ) f.toIntAlgHom

lemma pmap_some {x y : F} (h : (E1.baseChange F).toAffine.Nonsingular x y) :
    ∃ h', pmap f (.some x y h) = (.some (f x) (f y) h' : Pt K) :=
  ⟨_, rfl⟩

lemma pmap_injective : Function.Injective (pmap f) :=
  Affine.Point.map_injective _

lemma xc_pmap (R : Pt F) : xc (pmap f R) = f (xc R) := by
  rcases R with _ | ⟨x, y, h⟩
  · change xc (pmap f 0) = f 0
    rw [map_zero, xc_zero, map_zero]
  · rfl

lemma pmap_omegaPt [CharZero F] [CharZero K] {w : F} (hw : w ^ 3 = 1) (R : Pt F) :
    pmap f (omegaPt w R) = omegaPt (f w) (pmap f R) := by
  have hw' : f w ^ 3 = 1 := by rw [← map_pow, hw, map_one]
  rcases R with _ | ⟨x, y, h⟩
  · rfl
  · rw [omegaPt_some hw]
    obtain ⟨h1, e1⟩ := pmap_some f (omegaPt_nonsingular hw h)
    obtain ⟨h2, e2⟩ := pmap_some f h
    rw [e1, e2, omegaPt_some hw']
    exact some_eq_some (map_mul f w x) rfl

end Map

/-! ### Torsion: every `p`-torsion point is some `Q x` -/

section Tors

variable [CharZero F] {p : ℕ} (Q : ℤ × ℤ →+ Pt F)

lemma Q_eq_iff (hker : ∀ x, Q x = 0 ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2) (x y : ℤ × ℤ) :
    Q x = Q y ↔ (p : ℤ) ∣ x.1 - y.1 ∧ (p : ℤ) ∣ x.2 - y.2 := by
  rw [← sub_eq_zero, ← map_sub, hker]; rfl

lemma Q_red (hker : ∀ x, Q x = 0 ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2) (x : ℤ × ℤ) :
    Q (red p x) = Q x :=
  (Q_eq_iff Q hker _ _).2 ⟨dvd_sub_emod p x.1, dvd_sub_emod p x.2⟩

lemma Q_ne_zero_of_mem (hker : ∀ x, Q x = 0 ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2) {x : ℤ × ℤ}
    (hx : x ∈ Sset p) : Q x ≠ 0 := by
  rw [mem_Sset] at hx
  obtain ⟨hx0, h1, h2⟩ := hx
  rw [Ne, hker]
  rintro ⟨d1, d2⟩
  apply hx0
  have e1 := eq_of_dvd_sub (p := p) h1 ⟨le_refl 0, by omega⟩ (by simpa using d1)
  have e2 := eq_of_dvd_sub (p := p) h2 ⟨le_refl 0, by omega⟩ (by simpa using d2)
  exact Prod.ext e1 e2

lemma eq_of_Q_eq (hker : ∀ x, Q x = 0 ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2) {x y : ℤ × ℤ}
    (hx : x ∈ Sset p) (hy : y ∈ Sset p) (h : Q x = Q y) : x = y := by
  rw [mem_Sset] at hx hy
  obtain ⟨d1, d2⟩ := (Q_eq_iff Q hker x y).1 h
  exact Prod.ext (eq_of_dvd_sub hx.2.1 hy.2.1 d1) (eq_of_dvd_sub hx.2.2 hy.2.2 d2)

lemma red_mem_Sset (hker : ∀ x, Q x = 0 ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2) (hp : 0 < p) {x : ℤ × ℤ}
    (hx : Q x ≠ 0) : red p x ∈ Sset p := by
  rw [mem_Sset]
  refine ⟨?_, red_bounds hp _, red_bounds hp _⟩
  intro h0
  apply hx
  rw [← Q_red Q hker, h0, map_zero]

lemma psmul_Q (hker : ∀ x, Q x = 0 ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2) (x : ℤ × ℤ) :
    (p : ℤ) • Q x = 0 := by
  rw [← map_zsmul, hker]
  exact ⟨⟨x.1, by simp⟩, ⟨x.2, by simp⟩⟩

/-- Two points of `E₁` with the same `X` are equal up to sign. -/
lemma eq_or_eq_neg_of_xc {R R' : Pt F} (hR : R ≠ 0) (hR' : R' ≠ 0) (hx : xc R = xc R') :
    R = R' ∨ R = -R' := by
  rcases R with _ | ⟨x, y, h⟩
  · exact absurd rfl hR
  rcases R' with _ | ⟨x', y', h'⟩
  · exact absurd rfl hR'
  simp only [xc_some] at hx
  rcases Affine.Y_eq_of_X_eq h.1 h'.1 hx with hy | hy
  · exact Or.inl (some_eq_some hx hy)
  · right
    rw [Affine.Point.neg_some]
    exact some_eq_some hx hy

/-- **Every `p`-torsion point is some `Q x`** (`p = 2m + 1`, `Q` has kernel `pℤ²`). -/
theorem tors_surj (m : ℕ) (hpm : p = 2 * m + 1)
    (hker : ∀ x, Q x = 0 ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2) (R : Pt F) (hR : (p : ℤ) • R = 0) :
    ∃ x, Q x = R := by
  have hp : 0 < p := by omega
  rcases eq_or_ne R 0 with h0 | hR0
  · exact ⟨0, by rw [map_zero, h0]⟩
  set g := (E1.baseChange F).preΨ (p : ℤ) with hg
  have hpF : ((p : ℤ) : F) ≠ 0 := by exact_mod_cast hp.ne'
  have hg0 : g ≠ 0 := WeierstrassCurve.preΨ_ne_zero _ hpF
  have hodd : ¬ Even (p : ℤ) := by
    rw [hpm, Int.not_even_iff_odd]; exact ⟨m, by push_cast; ring⟩
  have hdeg : g.natDegree ≤ (p * p - 1) / 2 := by
    have := WeierstrassCurve.natDegree_preΨ_le (E1.baseChange F) (p : ℤ)
    rw [if_neg hodd, Int.natAbs_natCast, sq] at this
    exact this
  -- roots of `g` at the torsion points
  have hroot : ∀ R' : Pt F, R' ≠ 0 → (p : ℤ) • R' = 0 → xc R' ∈ g.roots.toFinset := by
    intro R' hR'0 hR'
    rcases R' with _ | ⟨x, y, h⟩
    · exact absurd rfl hR'0
    rw [Multiset.mem_toFinset, mem_roots hg0, IsRoot.def, xc_some]
    have := ((E1.baseChange F).zsmul_some_eq_zero_iff_preΨ_odd h m).1 (by rw [← hpm]; exact hR')
    rw [hg, hpm]; exact this
  set S := Sset p
  set V := S.image (fun x ↦ xc (Q x)) with hV
  have hVsub : V ⊆ g.roots.toFinset := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    exact hroot _ (Q_ne_zero_of_mem Q hker hx) (psmul_Q Q hker x)
  -- fibres have at most two elements
  have hfib : ∀ b ∈ V, (S.filter (fun x ↦ xc (Q x) = b)).card ≤ 2 := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    have hsub : S.filter (fun y ↦ xc (Q y) = xc (Q x)) ⊆ {x, red p (-x)} := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rcases eq_or_eq_neg_of_xc (Q_ne_zero_of_mem Q hker hy.1) (Q_ne_zero_of_mem Q hker hx) hy.2
        with e | e
      · rw [eq_of_Q_eq Q hker hy.1 hx e]; simp
      · have hn : -x ∈ ({-x} : Set (ℤ × ℤ)) := rfl
        rw [← map_neg, ← Q_red Q hker (-x)] at e
        have hm : red p (-x) ∈ S := by
          apply red_mem_Sset Q hker hp
          rw [map_neg, neg_ne_zero]; exact Q_ne_zero_of_mem Q hker hx
        rw [eq_of_Q_eq Q hker hy.1 hm e]; simp
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hcard : S.card ≤ 2 * V.card := Finset.card_le_mul_card_image S 2 hfib
  rw [card_Sset] at hcard
  have hVr : g.roots.toFinset.card ≤ V.card := by
    have h1 := Multiset.toFinset_card_le g.roots
    have h2 := Polynomial.card_roots' g
    omega
  have hVeq : V = g.roots.toFinset := Finset.eq_of_subset_of_card_le hVsub hVr
  have hR := hroot R hR0 hR
  rw [← hVeq] at hR
  obtain ⟨x, hx, hxR⟩ := Finset.mem_image.1 hR
  rcases eq_or_eq_neg_of_xc (Q_ne_zero_of_mem Q hker hx) hR0 hxR with e | e
  · exact ⟨x, e⟩
  · exact ⟨-x, by rw [map_neg, e, neg_neg]⟩

/-! ### Semilinearity of automorphisms -/

lemma omul_decomp (x ρ : ℤ × ℤ) : omul x ρ = x.1 • ρ + x.2 • omulω ρ := by
  ext <;> simp only [omul, omulω, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

lemma omul_oconj_decomp (x ρ : ℤ × ℤ) :
    omul (oconj x) ρ = x.1 • ρ + x.2 • omulω (omulω ρ) := by
  ext <;> simp only [omul, oconj, omulω, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

lemma decomp (x : ℤ × ℤ) : x = x.1 • ((1, 0) : ℤ × ℤ) + x.2 • omulω (1, 0) := by
  ext <;> simp only [omulω, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

omit [DecidableEq F] in
lemma sigma_w {σ : F ≃+* F} {w : F} (hw : w ^ 2 + w + 1 = 0) : σ w = w ∨ σ w = w ^ 2 := by
  have h : σ w ^ 2 + σ w + 1 = 0 := by
    have := congrArg σ hw
    simpa [map_add, map_pow, map_one, map_zero] using this
  have : (σ w - w) * (σ w - w ^ 2) = 0 := by
    linear_combination h - σ w * hw + (w - 1) * hw
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

omit [DecidableEq F] in
lemma cube_of_w {w : F} (hw : w ^ 2 + w + 1 = 0) : w ^ 3 = 1 := by
  linear_combination (w - 1) * hw

/-- **Galois acts on the `p`-torsion `ℤ[ω]`-semilinearly.** -/
theorem gal_action (m : ℕ) (hpm : p = 2 * m + 1)
    (hker : ∀ x, Q x = 0 ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2) {w : F} (hw : w ^ 2 + w + 1 = 0)
    (hQω : ∀ x, Q (omulω x) = omegaPt w (Q x)) (σ : F ≃+* F) :
    ∃ ρ : ℤ × ℤ, (σ w = w ∧ ∀ x, pmap (σ : F →+* F) (Q x) = Q (omul x ρ)) ∨
      (σ w = w ^ 2 ∧ ∀ x, pmap (σ : F →+* F) (Q x) = Q (omul (oconj x) ρ)) := by
  have hw3 := cube_of_w hw
  have hR : (p : ℤ) • pmap (σ : F →+* F) (Q (1, 0)) = 0 := by
    rw [← map_zsmul, psmul_Q Q hker, map_zero]
  obtain ⟨ρ, hρ⟩ := tors_surj Q m hpm hker _ hR
  refine ⟨ρ, ?_⟩
  have base : ∀ x, pmap (σ : F →+* F) (Q x) =
      x.1 • Q ρ + x.2 • omegaPt (σ w) (Q ρ) := by
    intro x
    conv_lhs => rw [decomp x]
    rw [map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul, hQω,
      pmap_omegaPt _ hw3, ← hρ]
    rfl
  rcases sigma_w hw (σ := σ) with h | h
  · refine Or.inl ⟨h, fun x ↦ ?_⟩
    rw [base, h, ← hQω, ← map_zsmul, ← map_zsmul, ← map_add, omul_decomp]
  · refine Or.inr ⟨h, fun x ↦ ?_⟩
    rw [base, h, ← omegaPt_omegaPt hw3, ← hQω, ← hQω, ← map_zsmul, ← map_zsmul, ← map_add,
      omul_oconj_decomp]

end Tors

end TDLean.Audit.RVZGal

/-! Axioms. -/
#print axioms TDLean.Audit.RVZGal.tors_surj
#print axioms TDLean.Audit.RVZGal.gal_action
