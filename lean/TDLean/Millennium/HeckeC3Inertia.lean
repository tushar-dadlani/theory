import TDLean.Millennium.HeckeC3RouteCLab

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# PairCong consolidation L3.2: inertia at the class `e_ι = (1, −1)`

`docs/paircong_consolidation.md` §8, row L3.2. `HeckeC3Unram.TorAct.exists_inertia` gives `α` with
`α ᾱ = 1` such that every conjugate `τ_{g α ḡ⁻¹} = σ_{g α ḡ⁻¹} ∘ c` fixes a residue point. This file does the
consumer arithmetic in `G = (𝒪/p)^×/μ₄` (`HeckeC3GroupG`, CRT coordinates):

* **`norm_one_cases`**: `α ᾱ = 1` ⟹ for `g = (1, a)` (`α = (a, b)`), `g α ḡ⁻¹ = (1, ab)` with `ab = ±1`:
  `α ᾱ = (ab, ab) ∈ μ₄ = ⟨(r, −r)⟩` forces an even power, `ab = ±1`. So `g α ḡ⁻¹ ∈ {1, e_ι}`,
  `e_ι = [(1, −1)]` (**`eI`**).
* **`rfix_eI`**: the class of `1` is excluded by `no_fixed_label` as soon as one `w ≡ 1 (mod 1+i)` has
  `c w = −i w` (intended: `w` at the conj-fixed label `(x, x)`, where N1 reads `c w = −i w`). Unlike
  `TorAct.not_rfix_class_one`, no `σ`-invariance of `w` is needed: here `bar` is the coordinate swap, so
  `τ_{g·1·ḡ⁻¹}` conjugates back to `τ_1 = c` itself. Output: **`RFix D (M.tau eI D.T)`**, the `hfix` that
  `TorAct.localPC` and `HeckeC3TorBridge.localWit_of_torAct` consume (`e = e_ι` is the class for which
  `τ_e w(x, y) = −i·w(y, −x)`, the pairing `ι` of `TorBridge.iota`).
* **`localPC_eI`**: `TorAct.localPC` at `e_ι`; **`rfix_eI_u`**: the instance for route C's `torAct_u`.
* **`cc_of_vals`**: for the torsor from values (`HeckeC3TorU.TorVals`), `c z = −i z` follows from the
  values `conj(z(bar k)) = −i z(k)`, the form in which the conj-fixed element will be supplied.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3Inertia

open TDLean.Constructive (CxQ)
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3Unram (Pres TorAct RFix no_fixed_label rh_neg)
open TDLean.Millennium.HeckeC3GroupG (K Un G rho_sq pow4 npow4 pow_mod4 mod4_cases K_two_ne unit_ne rel0 uone)
open TDLean.Millennium.HeckeC3PolyQuot (AF)
open TDLean.Millennium.HeckeC3OddLoc (OL)
open TDLean.Millennium.HeckeC3Frob (presOL)
open TDLean.Millennium.HeckeC3Conj (cjQ)

variable {P r : ℕ} {hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1}

/-- **`e_ι`**: the class of `(1, −1)` (`β ≡ 1 mod π`, `β ≡ −1 mod π̄`) -/
def eI (P r : ℕ) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) : G P r hr' :=
  G.mk ⟨1, 1, -1, -1, mul_one 1, by ring⟩

/-- `g = (1, a)` conjugates `α = (a, b)` to `(1, ab)` -/
def gOf (u : Un P) : Un P := ⟨1, 1, u.a, u.a', mul_one 1, u.ha⟩

theorem conj_mk (u : Un P) (t : Un P) (h1 : t.a = 1) (h2 : t.b = u.a * u.b) :
    (G.mk (gOf u) : G P r hr') * G.mk u * G.bar (G.mk (gOf u))⁻¹ = G.mk t := by
  refine G.sound (rel0 ?_ ?_)
  · change t.a = 1 * u.a * u.a'
    rw [h1]; linear_combination (-1 : K P) * u.ha
  · change t.b = u.a * u.b * 1
    rw [h2, mul_one]

theorem ab_cases (hP : 1 ≤ P) (u : Un P) (h : (G.mk u : G P r hr') * G.bar (G.mk u) = 1) :
    u.a * u.b = 1 ∨ u.a * u.b = -1 := by
  have hR := G.exact (u := TDLean.Millennium.HeckeC3GroupG.umul u (TDLean.Millennium.HeckeC3GroupG.ubar u))
    (v := uone) (hr := hr') h
  obtain ⟨k, hk1, hk2⟩ := hR
  change (1 : K P) = (r : K P) ^ k * (u.a * u.b) at hk1
  change (1 : K P) = (-(r : K P)) ^ k * (u.b * u.a) at hk2
  have hρ := rho_sq P hr'
  rw [pow_mod4 _ (pow4 hρ) k] at hk1
  rw [pow_mod4 _ (npow4 hρ) k] at hk2
  rcases mod4_cases k with e | e | e | e
  · rw [e] at hk1
    exact Or.inl (by linear_combination (-1 : K P) * hk1)
  · rw [e] at hk1 hk2
    exact (K_two_ne P hP (by linear_combination hk1 + hk2)).elim
  · rw [e] at hk1
    exact Or.inr (by linear_combination hk1 + (u.a * u.b) * hρ)
  · rw [e] at hk1 hk2
    exact (K_two_ne P hP (by linear_combination hk1 + hk2)).elim

/-- **norm-one classes**: `α ᾱ = 1` ⟹ some conjugate `g α ḡ⁻¹` is `1` or `e_ι` -/
theorem norm_one_cases (hP : 1 ≤ P) (α : G P r hr') (h : α * G.bar α = 1) :
    ∃ g : G P r hr', g * α * G.bar g⁻¹ = 1 ∨ g * α * G.bar g⁻¹ = eI P r hr' := by
  obtain ⟨u, rfl⟩ := G.exists_mk α
  refine ⟨G.mk (gOf u), ?_⟩
  rcases ab_cases hP u h with hc | hc
  · exact Or.inl (conj_mk u uone rfl (by rw [hc]; rfl))
  · exact Or.inr (conj_mk u _ rfl (by rw [hc]))

/-- **L3.2: a residue-fixed `τ` at `e_ι`**, for any torsor action of `G` whose `bar` is the coordinate
swap, given one `w ≡ 1 (mod 1+i)` with `c w = −i w` (the conj-fixed label) -/
theorem rfix_eI {A : Type} [CommRing A] {D : Pres A} (M : TorAct D (G P r hr')) (hP : 1 ≤ P)
    (hbar : ∀ g, M.bar g = G.bar g) {w y : A} (hw : w = 1 + (1 + D.i) * y) (hc : M.c w = -D.i * w) :
    RFix D (M.tau (eI P r hr') D.T) := by
  obtain ⟨α, hα, hfix⟩ := M.exists_inertia
  rw [hbar] at hα
  obtain ⟨g, hg⟩ := norm_one_cases hP α hα
  have hf := hfix g
  rw [hbar] at hf
  rcases hg with h1 | h1
  · rw [h1] at hf
    exact (no_fixed_label D (M.place 1 hf) hw (by rw [M.tau_apply, M.σ_one, hc])).elim
  · rw [h1] at hf
    exact hf

/-- **`TorAct.localPC` at `e_ι`** (the shape consumed by L3.3 / `HeckeC3TorBridge`) -/
theorem localPC_eI {A : Type} [CommRing A] {D : Pres A} (M : TorAct D (G P r hr')) (hP : 1 ≤ P)
    (hbar : ∀ g, M.bar g = G.bar g) {w0 y0 : A} (hw0 : w0 = 1 + (1 + D.i) * y0) (hc : M.c w0 = -D.i * w0)
    {L : Type} (w yy : L → A) (ι : L → L) (hw : ∀ h, w h = 1 + (1 + D.i) * yy h)
    (hpair : ∀ h, M.tau (eI P r hr') (w h) = -D.i * w (ι h)) :
    ∃ (B : Type) (_ : CommRing B) (φ : A →+* B), (∀ x : B, 2 * x = 0 → x = 0) ∧
      (∀ x : B, (1 + φ D.i) * x = 1 → False) ∧
      (∀ h, ∃ t, φ (w h) + φ (w (ι h)) = (1 + φ D.i) + 2 * (1 + φ D.i) * t) ∧
      (∀ h, ∃ s, φ (w h) = 1 + (1 + φ D.i) * s) :=
  M.localPC (rfix_eI M hP hbar hw0 hc) w yy ι hw hpair

/-! ## The conj-fixed element from values -/

section vals

open TDLean.Millennium.HeckeC3TorU

variable {G' : Type} [CommGroup G'] [DecidableEq G'] {E : TDLean.Millennium.HeckeC3GroupG.Enum G'}
  {Fd : FData E}

/-- **`c z = −i z` from values**: `conj(z(ρ(bar(en k)))) = −i·z(ρ(en k))` at every root -/
theorem cc_of_vals (V : TorVals Fd) (z : AF Fd.Q)
    (h : ∀ k (hk : k < Fd.m + 1), cjQ (AF.val (E.ix (V.bar (E.en k))) (Fd.ixl _) z) = -CxQ.i * AF.val k hk z) :
    V.cc z = -(presOL Fd.Q).i * z := by
  refine AF.eq_of_val fun k hk => ?_
  change AF.val k hk (V.cc z) = AF.val k hk (-AF.of OL.iR * z)
  rw [map_mul, rh_neg, AF.val_of, V.val_cc, h k hk]
  change _ = -OL.toCxQ OL.iR * _
  rw [OL.toCxQ_iR]

end vals

/-! ## Route C -/

open TDLean.Millennium.HeckeC3Cx (Per2)
open TDLean.Millennium.HeckeC3Digit (tP)
open TDLean.Millennium.HeckeC3TorU.RouteC

/-- **L3.2 for route C's `torAct_u`** -/
theorem rfix_eI_u {P r : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
    (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (h2k : Per2 P P (tP P)) (hrp : r < 2 * P + 1) (F : FOff P r hP hm hr' h2k)
    (H : RouteCHyp hp hP hm hr' h2k hrp F) {w y : AF (fdata hp hP hm hr' h2k hrp F H.hap).Q}
    (hw : w = 1 + (1 + (presOL (fdata hp hP hm hr' h2k hrp F H.hap).Q).i) * y)
    (hc : (torAct_u hp hP hm hr' h2k hrp F H).c w = -(presOL (fdata hp hP hm hr' h2k hrp F H.hap).Q).i * w) :
    RFix (presOL (fdata hp hP hm hr' h2k hrp F H.hap).Q) ((torAct_u hp hP hm hr' h2k hrp F H).tau (eI P r hr')
      (presOL (fdata hp hP hm hr' h2k hrp F H.hap).Q).T) :=
  rfix_eI (torAct_u hp hP hm hr' h2k hrp F H) hP (fun _ => rfl) hw hc

end TDLean.Millennium.HeckeC3Inertia

/-! ## Axiom guards -/
open TDLean.Millennium.HeckeC3Inertia

/-- info: 'TDLean.Millennium.HeckeC3Inertia.ab_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ab_cases

/-- info: 'TDLean.Millennium.HeckeC3Inertia.norm_one_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_one_cases

/-- info: 'TDLean.Millennium.HeckeC3Inertia.rfix_eI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rfix_eI

/-- info: 'TDLean.Millennium.HeckeC3Inertia.localPC_eI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localPC_eI

/-- info: 'TDLean.Millennium.HeckeC3Inertia.cc_of_vals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cc_of_vals

/-- info: 'TDLean.Millennium.HeckeC3Inertia.rfix_eI_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rfix_eI_u
