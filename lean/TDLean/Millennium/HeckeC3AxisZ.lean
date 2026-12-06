import TDLean.Millennium.HeckeC3FOff

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# PairCong consolidation L2.3 (axis factor): the polynomial `Z_u` and `AxisU` from two analytic facts

`docs/paircong_consolidation.md` §5 step 2. Instead of `gcd(F_u^full, Z_r)`, the axis factor is written
down directly. For `p = a² + b²` (one of `a, b` even) the axis `E[π] ∪ E[π̄]` (`π = a ± bi`) is
`{P : x([a]P) + x([b]P) = 0}`; in the good coordinate (`x_D = 2iX + 1`) this is `X_a + X_b = i`,
`X_n = φ_n/ψ_n²`, so (numerators cleared)

  `Z(X) = φ_aψ_b² + φ_bψ_a² − iψ_a²ψ_b²`, `ψ_n² = B f_n²` (even `n`), `f_n²` (odd `n`),
  `φ_n = Xψ_n² − ψ_{n+1}ψ_{n−1}`,

of degree `p − 1` and leading coefficient `p` (`deg_ZG`), invariant under `X ↦ i − X` (`ZG_refl`), hence a
polynomial `ZU i u a b` of degree `P` in `u = X² − iX` (`ZG_eq_ZU`, `deg_ZU`). Checked exactly
(`scripts/explore/sp_nonzero/l2_axis_check.py`, p = 5, 13, 17, 29, 41): `Z | ψ_p` with monic quotient over
`ℤ[i][1/p]`.

**`AxisAn P a b`** keeps only the two analytic facts about route C's values (`P` apart common roots of
`Z_u` and `ψ_p(u)` on the axis; `Z_u(u_O)` invertible off the axis), and **`axisU_of_an`** builds
`HeckeC3FOff.AxisU P` from it; **`rootPoly_of_an`** is `RootPoly` from `AxisAn`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3AxisZ

open TDLean.TorsorAlg
open TDLean.Millennium.HeckeC3EdsRoot (edsW)
open TDLean.Millennium.HeckeC3EDS
open TDLean.Millennium.HeckeC3EDS.Q2
open TDLean.Millennium.HeckeC3PolyU
open TDLean.Millennium.HeckeC3TorsorRoots (gI gi_I)

/-! ## 1. `Z` in the good coordinate (any commutative ring) -/

section gen

variable {S : Type} [CommRing S]

/-- `B = ψ₂²` of the good model -/
def BG (i X : S) : S := Bb (-6 * i) (-1 + i) 1 X

/-- `ψ_n²` -/
def ps2 (i X : S) (n : ℕ) : S := if n % 2 = 0 then BG i X * psiG i X n ^ 2 else psiG i X n ^ 2

/-- `ψ_{n+1}ψ_{n−1}` -/
def ppG (i X : S) (n : ℕ) : S :=
  if n % 2 = 0 then psiG i X (n + 1) * psiG i X (n - 1) else BG i X * psiG i X (n + 1) * psiG i X (n - 1)

/-- `φ_n = Xψ_n² − ψ_{n+1}ψ_{n−1}` -/
def phiG (i X : S) (n : ℕ) : S := X * ps2 i X n - ppG i X n

/-- **the axis polynomial** `Z = φ_aψ_b² + φ_bψ_a² − iψ_a²ψ_b²` -/
def ZG (i X : S) (a b : ℕ) : S := phiG i X a * ps2 i X b + phiG i X b * ps2 i X a - i * ps2 i X a * ps2 i X b

theorem BG_map {T : Type} [CommRing T] (φ : S →+* T) (i X : S) : φ (BG i X) = BG (φ i) (φ X) := by
  simp only [BG, Bb, φ.map_add, φ.map_mul, φ.map_pow, φ.map_neg, φ.map_one, map_ofNat]

theorem ps2_map {T : Type} [CommRing T] (φ : S →+* T) (i X : S) (n : ℕ) : φ (ps2 i X n) = ps2 (φ i) (φ X) n := by
  by_cases h : n % 2 = 0
  · simp only [ps2, h, ↓reduceIte, φ.map_mul, φ.map_pow, BG_map, psiG_map]
  · simp only [ps2, h, ↓reduceIte, φ.map_pow, psiG_map]

theorem ppG_map {T : Type} [CommRing T] (φ : S →+* T) (i X : S) (n : ℕ) : φ (ppG i X n) = ppG (φ i) (φ X) n := by
  by_cases h : n % 2 = 0
  · simp only [ppG, h, ↓reduceIte, φ.map_mul, psiG_map]
  · simp only [ppG, h, ↓reduceIte, φ.map_mul, BG_map, psiG_map]

theorem ZG_map {T : Type} [CommRing T] (φ : S →+* T) (i X : S) (a b : ℕ) : φ (ZG i X a b) = ZG (φ i) (φ X) a b := by
  simp only [ZG, phiG, rh_sub, φ.map_add, φ.map_mul, ps2_map, ppG_map]

variable {i : S} (hi : i * i = -1)

include hi in
theorem BG_refl (X : S) : BG i (i - X) = -BG i X := by
  unfold BG Bb; linear_combination (2 - 2 * i) * hi

include hi in
theorem ps2_refl (X : S) (n : ℕ) : ps2 i (i - X) n = if n % 2 = 0 then -ps2 i X n else ps2 i X n := by
  by_cases h : n % 2 = 0
  · simp only [ps2, h, ↓reduceIte, BG_refl hi, psiG_refl hi]; ring
  · simp only [ps2, h, ↓reduceIte, psiG_refl hi]

include hi in
theorem phiG_refl (X : S) (n : ℕ) :
    phiG i (i - X) n = if n % 2 = 0 then phiG i X n - i * ps2 i X n else i * ps2 i X n - phiG i X n := by
  by_cases h : n % 2 = 0
  · simp only [phiG, ppG, ps2_refl hi, h, ↓reduceIte, psiG_refl hi]; ring
  · simp only [phiG, ppG, ps2_refl hi, h, ↓reduceIte, psiG_refl hi, BG_refl hi]; ring

include hi in
/-- **`Z` is `[i]`-invariant** (`a`, `b` of different parity) -/
theorem ZG_refl (X : S) {a b : ℕ} (hab : a % 2 ≠ b % 2) : ZG i (i - X) a b = ZG i X a b := by
  unfold ZG
  rw [phiG_refl hi, phiG_refl hi, ps2_refl hi, ps2_refl hi]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · have hb' : ¬ (b % 2 = 0) := fun e => by rw [hb] at e; exact Nat.one_ne_zero e
    simp only [ha, hb', ↓reduceIte]; ring
  · have ha' : ¬ (a % 2 = 0) := fun e => by rw [ha] at e; exact Nat.one_ne_zero e
    simp only [ha', hb, ↓reduceIte]; ring
  · exact absurd (ha.trans hb.symm) hab

end gen

/-! ## 2. Descent to `u` -/

section descent

variable {S : Type} [CommRing S]

/-- **`Z_u`**: `Z` as a polynomial in `u = X² − iX` -/
def ZU (i u : S) (a b : ℕ) : S := (ZG (ofS i : Q2 i u) Xh a b).a

theorem ZG_b {i u : S} (hi : i * i = -1) (h2 : ∀ z : S, 2 * z = 0 → z = 0) {a b : ℕ} (hab : a % 2 ≠ b % 2) :
    (ZG (ofS i : Q2 i u) Xh a b).b = 0 := by
  have hI : (ofS i : Q2 i u) * ofS i = -1 := by
    rw [← map_mul, hi, map_neg, map_one]
  have e : refl (ZG (ofS i : Q2 i u) Xh a b) = ZG (ofS i : Q2 i u) Xh a b := by
    rw [ZG_map, refl_ofS, refl_Xh, ZG_refl hI _ hab]
  have eb := congrArg Q2.b e
  rw [refl_b] at eb
  exact h2 _ (by linear_combination -eb)

theorem ZG_eq_ZU {i : S} (hi : i * i = -1) (h2 : ∀ z : S, 2 * z = 0 → z = 0) (t : S) {a b : ℕ}
    (hab : a % 2 ≠ b % 2) : ZG i t a b = ZU i (t ^ 2 - i * t) a b := by
  have ht : t * t = i * t + (t ^ 2 - i * t) := by ring
  have e := ZG_map (eval (i := i) (u := t ^ 2 - i * t) t ht) (ofS i) Xh a b
  have e1 : eval (i := i) (u := t ^ 2 - i * t) t ht (ofS i) = i := by
    rw [eval_apply, ofS_a, ofS_b, mul_zero, add_zero]
  have e2 : eval (i := i) (u := t ^ 2 - i * t) t ht Xh = t := by
    rw [eval_apply]; show 0 + t * 1 = t; ring
  rw [e1, e2, eval_apply, ZG_b hi h2 hab, mul_zero, add_zero] at e
  exact e.symm

theorem ZU_map {T : Type} [CommRing T] (φ : S →+* T) (i u : S) (a b : ℕ) :
    φ (ZU i u a b) = ZU (φ i) (φ u) a b := by
  unfold ZU
  rw [← map_a, ZG_map, map_ofS, map_Xh]

end descent

/-! ## 3. Degrees over `ℤ[i]` -/

section deg

theorem deg_zero (d : ℕ) : Deg (0 : PU GaussianInt) d 0 :=
  ⟨[], rfl, fun k _ => gc_nil k, gc_nil d⟩

theorem deg_f0 (d : ℕ) : Deg (psiG iP (X : PU GaussianInt) 0) d 0 := by
  have e : psiG iP (X : PU GaussianInt) 0 = 0 := by unfold psiG psiB; rw [edsW]
  rw [e]; exact deg_zero d

theorem deg_BG : Deg (BG iP (X : PU GaussianInt)) 3 4 := deg_Bg

theorem deg_f_odd (h : ℕ) : Deg (psiG iP (X : PU GaussianInt) (2 * h + 1)) (2 * (h * (h + 1))) ((2 * h + 1 : ℕ) : GaussianInt) := by
  have e := deg_psiG (2 * h + 1) (by omega)
  rw [wt_odd, lcw_odd] at e; exact e

theorem deg_f_even (h : ℕ) : Deg (psiG iP (X : PU GaussianInt) (2 * h + 2)) (2 * (h * (h + 2))) ((h + 1 : ℕ) : GaussianInt) := by
  have e := deg_psiG (2 * h + 2) (by omega)
  rw [wt_even, lcw_even] at e; exact e

/-- `ψ_n²`: degree `n² − 1`, leading coefficient `n²` -/
theorem deg_ps2 (n : ℕ) (hn : 1 ≤ n) : Deg (ps2 iP (X : PU GaussianInt) n) (n * n - 1) ((n : GaussianInt) ^ 2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨n / 2 - 1, by omega⟩
    have e := deg_mul deg_BG (deg_pow (deg_f_even k) 2)
    unfold ps2
    rw [if_pos h]
    refine deg_congr e ?_ (by push_cast; ring)
    rw [show (2 * k + 2) * (2 * k + 2) = 3 + 2 * (2 * (k * (k + 2))) + 1 by ring, Nat.add_sub_cancel]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have e := deg_pow (deg_f_odd k) 2
    unfold ps2
    rw [if_neg (odd_ne k)]
    refine deg_congr e ?_ (by push_cast; ring)
    rw [show (2 * k + 1) * (2 * k + 1) = 2 * (2 * (k * (k + 1))) + 1 by ring, Nat.add_sub_cancel]

/-- `ψ_{n+1}ψ_{n−1}`: degree `n²`, leading coefficient `n² − 1` -/
theorem deg_ppG (n : ℕ) (hn : 1 ≤ n) : Deg (ppG iP (X : PU GaussianInt) n) (n * n) ((n : GaussianInt) ^ 2 - 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨n / 2 - 1, by omega⟩
    unfold ppG
    rw [if_pos h, show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, show 2 * k + 2 - 1 = 2 * k + 1 by omega]
    exact deg_congr (deg_mul (deg_f_odd (k + 1)) (deg_f_odd k)) (by ring) (by push_cast; ring)
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    unfold ppG
    rw [if_neg (odd_ne k), show 2 * k + 1 + 1 = 2 * k + 2 by ring, show 2 * k + 1 - 1 = 2 * k by omega]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have e : psiG iP (X : PU GaussianInt) (2 * 0) = 0 := by unfold psiG psiB; rw [edsW]
      rw [e, mul_zero]
      exact deg_congr (deg_zero _) rfl (by push_cast; ring)
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have f1 : Deg (psiG iP (X : PU GaussianInt) (2 * (j + 1) + 2)) (2 * ((j + 1) * (j + 1 + 2))) ((j + 1 + 1 : ℕ) : GaussianInt) :=
        deg_f_even (j + 1)
      have f2 : Deg (psiG iP (X : PU GaussianInt) (2 * (j + 1))) (2 * (j * (j + 2))) ((j + 1 : ℕ) : GaussianInt) := by
        have e := deg_f_even j
        rw [show 2 * j + 2 = 2 * (j + 1) by ring] at e
        exact e
      exact deg_congr (deg_mul (deg_mul deg_BG f1) f2) (by ring) (by push_cast; ring)

/-- `φ_n`: degree `n²`, leading coefficient `1` -/
theorem deg_phiG (n : ℕ) (hn : 1 ≤ n) : Deg (phiG iP (X : PU GaussianInt) n) (n * n) 1 := by
  have e := deg_mul deg_X (deg_ps2 n hn)
  have hnn : 1 + (n * n - 1) = n * n := by
    have : 1 ≤ n * n := Nat.mul_le_mul hn hn
    omega
  unfold phiG
  exact deg_congr (deg_sub (deg_congr e hnn rfl) (deg_ppG n hn)) rfl (by ring)

/-- **degree `p − 1`, leading coefficient `p`** of `Z` in `X` -/
theorem deg_ZG {a b P : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : a * a + b * b = 2 * P + 1) :
    Deg (ZG iP (X : PU GaussianInt) a b) (2 * P) (HeckeC3FOff.pN P) := by
  have t1 := deg_mul (deg_phiG a ha) (deg_ps2 b hb)
  have t2 := deg_mul (deg_phiG b hb) (deg_ps2 a ha)
  have t3 := deg_mul (deg_mul (deg_C gI) (deg_ps2 a ha)) (deg_ps2 b hb)
  have hA : 1 ≤ a * a := Nat.mul_le_mul ha ha
  have hB : 1 ≤ b * b := Nat.mul_le_mul hb hb
  have hc : ((a : GaussianInt) ^ 2 + (b : GaussianInt) ^ 2) = HeckeC3FOff.pN P := by
    unfold HeckeC3FOff.pN
    rw [← hp]; push_cast; ring
  unfold ZG
  generalize a * a = A at *
  generalize b * b = B at *
  have s := deg_add (deg_congr t1 (show A + (B - 1) = 2 * P by omega) rfl)
    (deg_congr t2 (show B + (A - 1) = 2 * P by omega) rfl)
  have s3 := deg_sub s (deg_up (deg_congr t3 (show 0 + (A - 1) + (B - 1) = 2 * P - 1 by omega) rfl)
    (show 2 * P - 1 < 2 * P by omega))
  exact deg_congr s3 rfl (by rw [← hc]; ring)

/-- **degree `P`, leading coefficient `p`** of `Z_u` in `u` -/
theorem deg_ZU {a b P : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : a * a + b * b = 2 * P + 1) (hab : a % 2 ≠ b % 2) :
    Deg (ZU iP (X : PU GaussianInt) a b) P (HeckeC3FOff.pN P) := by
  refine deg_comp faithG deg_qu ?_
  rw [ZU_map, lift_X]
  have e1 : lift C qu iP = iP := lift_C C qu gI
  rw [e1]
  have h := deg_ZG ha hb hp
  rw [ZG_eq_ZU iP_sq pu_can2 _ hab] at h
  exact h

end deg

/-! ## 4. The analytic remainder and `RootPoly` -/

section an

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.HeckeC3Digit (tP)
open TDLean.Millennium.HeckeC3TorsorRoots
open TDLean.Millennium.HeckeC3LocalPC (RootPoly)
open TDLean.Millennium.HeckeC3FOff

/-- **the analytic remainder** (named hypothesis): for `p = a² + b²`, `P` pairwise apart common roots of
`Z_u` and `ψ_p(u)` (the axis `u`-values), and `Z_u(u_O)` invertible at every transversal label -/
structure AxisAn (P a b : ℕ) : Prop where
  ha : 1 ≤ a
  hb : 1 ≤ b
  hp : a * a + b * b = 2 * P + 1
  hab : a % 2 ≠ b % 2
  axis : ∃ ρ : ℕ → CxQ, (∀ j k, j < P → k < P → j ≠ k → ∃ u, (ρ j - ρ k) * u = 1) ∧
    ∀ j, j < P → ZU CxQ.i (ρ j) a b = 0 ∧ psiU CxQ.i (ρ j) (2 * P + 1) = 0
  off : ∀ (r : ℕ) (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)), r < 2 * P + 1 →
    ∀ g1 g2 : ℕ, 1 ≤ g1 → g1 ≤ P → 1 ≤ g2 → g2 ≤ 2 * P →
      ∃ v, ZU CxQ.i (uO (xv P r hP hm hr' h2k (g1, g2))) a b * v = 1

theorem ZU_eval (t : CxQ) (a b : ℕ) : lift gC t (ZU iP (X : PU GaussianInt) a b) = ZU CxQ.i t a b := by
  rw [ZU_map, lift_X]
  congr 1
  exact (lift_C gC t gI).trans (gi_I CxQ.i CxQ.i_sq)

/-- **`AxisU` from the analytic remainder** -/
theorem axisU_of_an {P a b : ℕ} (h : AxisAn P a b) : Nonempty (AxisU P) := by
  obtain ⟨zl, hz, htop, hlc⟩ := deg_ZU h.ha h.hb h.hp h.hab
  have hev : ∀ t, ev gC t zl = ZU CxQ.i t a b := fun t => by rw [← lift_mk, hz, ZU_eval]
  obtain ⟨ρ, hap, hρ⟩ := h.axis
  exact ⟨⟨zl, htop, hlc, ⟨ρ, hap, fun j hj => ⟨by rw [hev]; exact (hρ j hj).1, (hρ j hj).2⟩⟩,
    fun r hP hm hr' h2k hr g1 g2 c1 c2 c3 c4 => by
      obtain ⟨v, hv⟩ := h.off r hP hm hr' h2k hr g1 g2 c1 c2 c3 c4
      exact ⟨v, by rw [hev]; exact hv⟩⟩⟩

/-- **`RootPoly` for route C's family from the EDS and the analytic remainder `AxisAn`** -/
theorem rootPoly_of_an {P a b : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P) {m : ℕ} (hmP : m + 1 = 2 * P * P)
    (h : AxisAn P a b) : ∃ D : FOffData P, RootPoly P (fx D) (lcx D) m := by
  obtain ⟨A⟩ := axisU_of_an h
  exact rootPoly_of_eds hp hP hmP A

end an

end TDLean.Millennium.HeckeC3AxisZ

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3AxisZ.ZG_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisZ.ZG_refl

/-- info: 'TDLean.Millennium.HeckeC3AxisZ.ZG_eq_ZU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisZ.ZG_eq_ZU

/-- info: 'TDLean.Millennium.HeckeC3AxisZ.ZU_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisZ.ZU_map

/-- info: 'TDLean.Millennium.HeckeC3AxisZ.deg_phiG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisZ.deg_phiG

/-- info: 'TDLean.Millennium.HeckeC3AxisZ.deg_ZG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisZ.deg_ZG

/-- info: 'TDLean.Millennium.HeckeC3AxisZ.deg_ZU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisZ.deg_ZU

/-- info: 'TDLean.Millennium.HeckeC3AxisZ.axisU_of_an' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisZ.axisU_of_an

/-- info: 'TDLean.Millennium.HeckeC3AxisZ.rootPoly_of_an' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisZ.rootPoly_of_an
