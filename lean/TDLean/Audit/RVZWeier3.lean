/-
  TDLean.Audit.RVZWeier3 -- **route T, M2, piece 3: addition theorems for `ζ` and `℘`** (Classical, Audit only).

  With `A(z, w) = ζ(z + w) - ζ(z) - ζ(w)` (`zetaAdd`), for `z, w, z + w ∉ L`:

  * `two_mul_zetaAdd_mul` (division-free T1c): `2 A(z,w) (℘z - ℘w) = ℘'z - ℘'w`;
  * `weierstrassP_add_eq` (division-free addition theorem): `℘(z + w) = A(z,w)² - ℘z - ℘w`;
  * `derivWeierstrassP_add_eq`: `℘'(z + w) = 2 A(z,w) (℘z - ℘(z + w)) - ℘'z` (the `y`-coordinate);
  * `weierstrassZeta_add_formula` (**T1c**): if moreover `℘z ≠ ℘w`,
    `ζ(z + w) - ζ(z) - ζ(w) = ½ (℘'z - ℘'w)/(℘z - ℘w)`;
  * `weierstrassP_add_formula`: if `℘z ≠ ℘w`, `℘(z + w) = ¼ ((℘'z - ℘'w)/(℘z - ℘w))² - ℘z - ℘w`.

  Proof: for fixed `w`, `G(z) = 2A(℘z - ℘w) - (℘'z - ℘'w)` and `H(z) = ℘(z + w) + ℘z + ℘w - A²` are
  `L`-periodic in `z` with removable singularities at `L` and `-w + L` (explicit Laurent bookkeeping with
  `dslope`), hence constant (`RVZWeier1`). `H → 0` at `z = 0`; `G(w) = 0` and `G_w(z) = -G_z(w)` give `G = 0`.
-/
import TDLean.Audit.RVZWeier2

open Filter Topology Set

noncomputable section

namespace PeriodPair

variable (L : PeriodPair)

/-- `A(z, w) = ζ(z + w) - ζ(z) - ζ(w)`. -/
def zetaAdd (z w : ℂ) : ℂ := L.weierstrassZeta (z + w) - L.weierstrassZeta z - L.weierstrassZeta w

lemma zetaAdd_comm (z w : ℂ) : L.zetaAdd z w = L.zetaAdd w z := by
  unfold zetaAdd; rw [add_comm z w]; ring

lemma eventually_add_notMem_punctured (x a : ℂ) : ∀ᶠ y in 𝓝[≠] x, y + a ∉ L.lattice := by
  have h1 :=
    ((continuous_add_const a).tendsto x).eventually (L.compl_lattice_diff_singleton_mem_nhds _)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy hyx
  intro hmem
  apply hy
  refine ⟨hmem, ?_⟩
  simp only [mem_singleton_iff, add_left_inj]
  exact hyx

lemma eventually_notMem_punctured (x : ℂ) : ∀ᶠ y in 𝓝[≠] x, y ∉ L.lattice := by
  simpa using L.eventually_add_notMem_punctured x 0

lemma RemAt.add_lattice {f : ℂ → ℂ} {S : Set ℂ} (hS : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ S)
    (hper : ∀ z, z ∉ S → ∀ l ∈ L.lattice, z + l ∉ S ∧ f (z + l) = f z)
    {x l : ℂ} (h : RemAt f x) (hl : l ∈ L.lattice) : RemAt f (x + l) := by
  have h' : RemAt (fun y ↦ f (y + -l)) (x + l) := RemAt.comp_add (by simpa using h)
  refine h'.congr ?_
  filter_upwards [hS (x + l)] with y hy
  exact ((hper y hy (-l) (neg_mem hl)).2).symm

/-! ### The function `G` -/

/-- `G_w(z) = 2 A(z,w) (℘z - ℘w) - (℘'z - ℘'w)`. -/
def addG (w z : ℂ) : ℂ :=
  2 * L.zetaAdd z w * (L.weierstrassP z - L.weierstrassP w) -
    (L.derivWeierstrassP z - L.derivWeierstrassP w)

/-- `H_w(z) = ℘(z + w) + ℘z + ℘w - A(z,w)²`. -/
def addH (w z : ℂ) : ℂ :=
  L.weierstrassP (z + w) + L.weierstrassP z + L.weierstrassP w - L.zetaAdd z w ^ 2

/-- The singular set `L ∪ (L - w)`. -/
def addS (w : ℂ) : Set ℂ := {z | z ∈ L.lattice ∨ z + w ∈ L.lattice}

lemma addS_eventually (w x : ℂ) : ∀ᶠ y in 𝓝[≠] x, y ∉ L.addS w := by
  filter_upwards [L.eventually_notMem_punctured x, L.eventually_add_notMem_punctured x w]
    with y h1 h2
  rintro (h | h) <;> contradiction

lemma notMem_addS {w z : ℂ} : z ∉ L.addS w ↔ z ∉ L.lattice ∧ z + w ∉ L.lattice := by
  simp [addS, not_or]

lemma zetaAdd_add_coe {w z : ℂ} (hz : z ∉ L.lattice) (hzw : z + w ∉ L.lattice) (l : L.lattice) :
    L.zetaAdd (z + l) w = L.zetaAdd z w := by
  unfold zetaAdd
  rw [show z + l + w = (z + w) + l by ring, L.weierstrassZeta_add_coe hzw,
    L.weierstrassZeta_add_coe hz]
  ring

lemma addS_periodic (w : ℂ) (z : ℂ) (hz : z ∉ L.addS w) (l : ℂ) (hl : l ∈ L.lattice) :
    z + l ∉ L.addS w := by
  rw [notMem_addS] at hz ⊢
  refine ⟨L.add_coe_notMem hz.1 ⟨l, hl⟩, ?_⟩
  rw [show z + l + w = (z + w) + l by ring]
  exact L.add_coe_notMem hz.2 ⟨l, hl⟩

lemma addG_periodic (w : ℂ) (z : ℂ) (hz : z ∉ L.addS w) (l : ℂ) (hl : l ∈ L.lattice) :
    z + l ∉ L.addS w ∧ L.addG w (z + l) = L.addG w z := by
  refine ⟨L.addS_periodic w z hz l hl, ?_⟩
  rw [notMem_addS] at hz
  have h1 := L.zetaAdd_add_coe hz.1 hz.2 ⟨l, hl⟩
  have h2 := L.weierstrassP_add_coe z ⟨l, hl⟩
  have h3 := L.derivWeierstrassP_add_coe z ⟨l, hl⟩
  simp only at h1 h2 h3
  unfold addG
  rw [h1, h2, h3]

lemma addH_periodic (w : ℂ) (z : ℂ) (hz : z ∉ L.addS w) (l : ℂ) (hl : l ∈ L.lattice) :
    z + l ∉ L.addS w ∧ L.addH w (z + l) = L.addH w z := by
  refine ⟨L.addS_periodic w z hz l hl, ?_⟩
  rw [notMem_addS] at hz
  have h1 := L.zetaAdd_add_coe hz.1 hz.2 ⟨l, hl⟩
  have h2 := L.weierstrassP_add_coe z ⟨l, hl⟩
  have h4 := L.weierstrassP_add_coe (z + w) ⟨l, hl⟩
  simp only at h1 h2 h4
  unfold addH
  rw [h1, h2, show z + l + w = z + w + l by ring, h4]

lemma analyticAt_zetaAdd {w z : ℂ} (hw : w ∉ L.lattice) (hz : z ∉ L.lattice)
    (hzw : z + w ∉ L.lattice) : AnalyticAt ℂ (fun y ↦ L.zetaAdd y w) z := by
  unfold zetaAdd
  have h1 : AnalyticAt ℂ (fun y ↦ L.weierstrassZeta (y + w)) z :=
    AnalyticAt.comp (f := fun y ↦ y + w) (g := L.weierstrassZeta)
      (L.analyticAt_weierstrassZeta hzw) (by fun_prop)
  exact (h1.sub (L.analyticAt_weierstrassZeta hz)).sub analyticAt_const

lemma addG_analyticAt {w z : ℂ} (hw : w ∉ L.lattice) (hz : z ∉ L.addS w) :
    AnalyticAt ℂ (L.addG w) z := by
  rw [notMem_addS] at hz
  have hA := L.analyticAt_zetaAdd hw hz.1 hz.2
  have hP := L.analyticAt_weierstrassP hz.1
  have hP' := L.analyticAt_derivWeierstrassP hz.1
  unfold addG
  exact ((analyticAt_const.mul hA).mul (hP.sub analyticAt_const)).sub (hP'.sub analyticAt_const)

lemma addH_analyticAt {w z : ℂ} (hw : w ∉ L.lattice) (hz : z ∉ L.addS w) :
    AnalyticAt ℂ (L.addH w) z := by
  rw [notMem_addS] at hz
  have hA := L.analyticAt_zetaAdd hw hz.1 hz.2
  have hP := L.analyticAt_weierstrassP hz.1
  have hPw : AnalyticAt ℂ (fun y ↦ L.weierstrassP (y + w)) z :=
    AnalyticAt.comp (f := fun y ↦ y + w) (g := L.weierstrassP)
      (L.analyticAt_weierstrassP hz.2) (by fun_prop)
  unfold addH
  exact ((hPw.add hP).add analyticAt_const).sub (hA.pow 2)

/-! ### Local data at `0` -/

section LocalZero

variable {L}
variable {w : ℂ} (hw : w ∉ L.lattice)

/-- `a(y) = ζ(y + w) - ζ(w) - ζ_{L∖0}(y)`, analytic at `0` with `a(0) = 0`. -/
def locA (L : PeriodPair) (w y : ℂ) : ℂ :=
  L.weierstrassZeta (y + w) - L.weierstrassZeta w - L.weierstrassZetaExcept 0 y

include hw in
lemma locA_analyticAt : AnalyticAt ℂ (locA L w) 0 := by
  have h1 : AnalyticAt ℂ (fun y ↦ L.weierstrassZeta (y + w)) 0 :=
    AnalyticAt.comp (f := fun y ↦ y + w) (g := L.weierstrassZeta)
      (by simpa using L.analyticAt_weierstrassZeta hw) (by fun_prop)
  exact (h1.sub analyticAt_const).sub L.analyticAt_weierstrassZetaExcept_zero

lemma locA_zero : locA L w 0 = 0 := by simp [locA]

include hw in
lemma deriv_locA_zero : deriv (locA L w) 0 = -L.weierstrassP w := by
  have h1 : HasDerivAt (fun y ↦ L.weierstrassZeta (y + w)) (-L.weierstrassP w) 0 := by
    have := (L.hasDerivAt_weierstrassZeta (z := 0 + w) (by simpa using hw)).comp_add_const 0 w
    simpa using this
  have h2 : HasDerivAt (L.weierstrassZetaExcept 0) 0 0 := by
    have := L.analyticAt_weierstrassZetaExcept_zero.differentiableAt.hasDerivAt
    rwa [L.deriv_weierstrassZetaExcept_zero] at this
  have := (h1.sub_const (L.weierstrassZeta w)).sub h2
  simpa [locA] using this.deriv

/-- `b = dslope a 0`, so `a(y) = y b(y)` and `b(0) = -℘(w)`. -/
def locB (L : PeriodPair) (w : ℂ) : ℂ → ℂ := dslope (locA L w) 0

lemma locA_eq (y : ℂ) : locA L w y = y * locB L w y := by
  simpa using eq_mul_dslope_of_eq_zero (f := locA L w) (x := 0) locA_zero y

include hw in
lemma locB_analyticAt : AnalyticAt ℂ (locB L w) 0 := analyticAt_dslope (locA_analyticAt hw)

include hw in
lemma locB_zero : locB L w 0 = -L.weierstrassP w := by
  rw [locB, dslope_same, deriv_locA_zero hw]

/-- `c = dslope (b + ℘ w) 0`. -/
def locC (L : PeriodPair) (w : ℂ) : ℂ → ℂ := dslope (fun y ↦ locB L w y + L.weierstrassP w) 0

include hw in
lemma locC_eq (y : ℂ) : locB L w y + L.weierstrassP w = y * locC L w y := by
  simpa using eq_mul_dslope_of_eq_zero (f := fun y ↦ locB L w y + L.weierstrassP w) (x := 0)
    (by simp [locB_zero hw]) y

include hw in
lemma locC_analyticAt : AnalyticAt ℂ (locC L w) 0 :=
  analyticAt_dslope ((locB_analyticAt hw).add analyticAt_const)

/-- `ψ₁ = dslope ℘_{L∖0} 0`. -/
def locPsi (L : PeriodPair) : ℂ → ℂ := dslope (L.weierstrassPExcept 0) 0

lemma locPsi_eq (y : ℂ) : L.weierstrassPExcept 0 y = y * locPsi L y := by
  simpa using eq_mul_dslope_of_eq_zero (f := L.weierstrassPExcept 0) (x := 0) (by simp) y

lemma locPsi_analyticAt : AnalyticAt ℂ (locPsi L) 0 :=
  analyticAt_dslope L.analyticAt_weierstrassPExcept_zero

include hw in
/-- `ζ(y + w) = ζ(w) + ζ_{L∖0}(y) + y b(y)`. -/
lemma zeta_add_w_eq (y : ℂ) :
    L.weierstrassZeta (y + w) = L.weierstrassZeta w + L.weierstrassZetaExcept 0 y + y * locB L w y := by
  rw [← locA_eq]; unfold locA; ring

include hw in
lemma remAt_addG_zero : RemAt (L.addG w) 0 := by
  refine ⟨fun y ↦ 2 * locC L w y - 2 * locPsi L y +
      2 * locA L w y * (L.weierstrassPExcept 0 y - L.weierstrassP w) -
      L.derivWeierstrassPExcept 0 y + L.derivWeierstrassP w, ?_, ?_⟩
  · have := locC_analyticAt hw
    have := locPsi_analyticAt (L := L)
    have := locA_analyticAt hw
    have := L.analyticAt_weierstrassPExcept_zero
    have := L.analyticAt_derivWeierstrassPExcept_zero
    fun_prop (disch := assumption)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := hy
    have hb : locB L w y = y * locC L w y - L.weierstrassP w := by
      rw [← locC_eq hw]; ring
    have hA := locA_eq (L := L) (w := w) y
    simp only [addG, zetaAdd]
    rw [zeta_add_w_eq hw, L.weierstrassZeta_eq_inv_add y, L.weierstrassP_eq_inv_sq_add y,
      L.derivWeierstrassP_eq y, hA, hb, locPsi_eq]
    field_simp
    ring

include hw in
lemma remAt_addH_zero :
    ∃ g, AnalyticAt ℂ g 0 ∧ (∀ᶠ y in 𝓝[≠] 0, L.addH w y = g y) ∧ g 0 = 0 := by
  refine ⟨fun y ↦ L.weierstrassP (y + w) + L.weierstrassPExcept 0 y + L.weierstrassP w -
      locA L w y ^ 2 + 2 * locB L w y, ?_, ?_, ?_⟩
  · have := locB_analyticAt hw
    have := locA_analyticAt hw
    have := L.analyticAt_weierstrassPExcept_zero
    have hPw : AnalyticAt ℂ (fun y ↦ L.weierstrassP (y + w)) 0 :=
      AnalyticAt.comp (f := fun y ↦ y + w) (g := L.weierstrassP)
        (by simpa using L.analyticAt_weierstrassP hw) (by fun_prop)
    fun_prop (disch := assumption)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := hy
    have hA := locA_eq (L := L) (w := w) y
    simp only [addH, zetaAdd]
    rw [zeta_add_w_eq hw, L.weierstrassZeta_eq_inv_add y, L.weierstrassP_eq_inv_sq_add y, hA]
    field_simp
    ring
  · simp [locA_zero, locB_zero hw]
    ring

end LocalZero

/-! ### Local data at `-w` -/

section LocalW

variable {L}
variable {w : ℂ} (hw : w ∉ L.lattice)

include hw in
lemma neg_notMem : -w ∉ L.lattice := fun h ↦ hw (by simpa using neg_mem h)

/-- `p₁ = dslope (℘ - ℘ w) (-w)`. -/
def locP1 (L : PeriodPair) (w : ℂ) : ℂ → ℂ := dslope (fun y ↦ L.weierstrassP y - L.weierstrassP w) (-w)

lemma locP1_eq (y : ℂ) : L.weierstrassP y - L.weierstrassP w = (y + w) * locP1 L w y := by
  have := eq_mul_dslope_of_eq_zero (f := fun y ↦ L.weierstrassP y - L.weierstrassP w) (x := -w)
    (by simp) y
  simpa using this

include hw in
lemma remAt_addG_neg : RemAt (L.addG w) (-w) := by
  have hnw := neg_notMem hw
  refine ⟨fun y ↦ 2 * locP1 L w y + 2 * (L.weierstrassZetaExcept 0 (y + w) - L.weierstrassZeta y -
      L.weierstrassZeta w) * (L.weierstrassP y - L.weierstrassP w) - L.derivWeierstrassP y +
      L.derivWeierstrassP w, ?_, ?_⟩
  · have h1 : AnalyticAt ℂ (locP1 L w) (-w) :=
      analyticAt_dslope ((L.analyticAt_weierstrassP hnw).sub analyticAt_const)
    have h2 : AnalyticAt ℂ (fun y ↦ L.weierstrassZetaExcept 0 (y + w)) (-w) :=
      AnalyticAt.comp (f := fun y ↦ y + w) (g := L.weierstrassZetaExcept 0)
        (by simpa using L.analyticAt_weierstrassZetaExcept_zero) (by fun_prop)
    have h3 := L.analyticAt_weierstrassZeta hnw
    have h4 := L.analyticAt_weierstrassP hnw
    have h5 := L.analyticAt_derivWeierstrassP hnw
    fun_prop (disch := assumption)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y + w ≠ 0 := fun h ↦ hy (by simpa using eq_neg_of_add_eq_zero_left h)
    have hP := locP1_eq (L := L) (w := w) y
    simp only [addG, zetaAdd]
    rw [L.weierstrassZeta_eq_inv_add (y + w), hP]
    field_simp
    ring

lemma addH_reflect (y : ℂ) : L.addH w (-w - y) = L.addH w y := by
  simp only [addH, zetaAdd]
  rw [show -w - y + w = -y by ring, show -w - y = -(y + w) by ring]
  simp only [weierstrassP_neg, weierstrassZeta_neg]
  ring

end LocalW

/-! ### The theorems -/

lemma addG_const {w : ℂ} (hw : w ∉ L.lattice) :
    ∃ c, ∀ z, z ∉ L.lattice → z + w ∉ L.lattice → L.addG w z = c := by
  have hsing : ∀ x ∈ L.addS w, RemAt (L.addG w) x := by
    rintro x (hx | hx)
    · simpa using RemAt.add_lattice L (L.addS_eventually w) (L.addG_periodic w)
        (remAt_addG_zero hw) hx
    · simpa using RemAt.add_lattice L (L.addS_eventually w) (L.addG_periodic w)
        (remAt_addG_neg hw) hx
  obtain ⟨c, hc, -⟩ := L.exists_const_of_periodic_remAt (L.addG w) (L.addS w)
    (L.addS_eventually w) (L.addG_periodic w) (fun x hx ↦ L.addG_analyticAt hw hx) hsing
  exact ⟨c, fun z h1 h2 ↦ hc z (L.notMem_addS.2 ⟨h1, h2⟩)⟩

lemma addG_self (w : ℂ) : L.addG w w = 0 := by simp [addG]

lemma addG_swap (z w : ℂ) : L.addG w z = -L.addG z w := by
  simp only [addG, L.zetaAdd_comm z w]; ring

lemma exists_generic (w : ℂ) :
    ∃ t, t ∉ L.lattice ∧ t + t ∉ L.lattice ∧ t + w ∉ L.lattice := by
  have h1 := L.countable_lattice
  have h2 : ((· + w) ⁻¹' (L.lattice : Set ℂ)).Countable :=
    h1.preimage (add_left_injective w)
  have h3 : ((fun t : ℂ ↦ t + t) ⁻¹' (L.lattice : Set ℂ)).Countable :=
    h1.preimage (fun a b h ↦ by simpa [← two_mul] using h)
  obtain ⟨t, ht⟩ := exists_notMem_countable ((h1.union h2).union h3)
  simp only [mem_union, mem_preimage, SetLike.mem_coe, not_or] at ht
  exact ⟨t, ht.1.1, ht.2, ht.1.2⟩

/-- **T1c, division-free**: `2 (ζ(z + w) - ζ z - ζ w) (℘ z - ℘ w) = ℘' z - ℘' w`. -/
theorem two_mul_zetaAdd_mul {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hzw : z + w ∉ L.lattice) :
    2 * L.zetaAdd z w * (L.weierstrassP z - L.weierstrassP w) =
      L.derivWeierstrassP z - L.derivWeierstrassP w := by
  suffices L.addG w z = 0 by unfold addG at this; linear_combination this
  obtain ⟨cw, hcw⟩ := L.addG_const hw
  obtain ⟨t, ht, htt, htw⟩ := L.exists_generic w
  obtain ⟨ct, hct⟩ := L.addG_const ht
  have hct0 : ct = 0 := by rw [← hct t ht htt, addG_self]
  have hwt : w + t ∉ L.lattice := by rwa [add_comm]
  rw [hcw z hz hzw, ← hcw t ht htw, addG_swap, hct w hw hwt, hct0, neg_zero]

/-- **Addition theorem, division-free**: `℘(z + w) = A(z,w)² - ℘ z - ℘ w`. -/
theorem weierstrassP_add_eq {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hzw : z + w ∉ L.lattice) :
    L.weierstrassP (z + w) = L.zetaAdd z w ^ 2 - L.weierstrassP z - L.weierstrassP w := by
  suffices L.addH w z = 0 by unfold addH at this; linear_combination this
  obtain ⟨g, hg, hHg, hg0⟩ := remAt_addH_zero hw
  have hsing : ∀ x ∈ L.addS w, RemAt (L.addH w) x := by
    have h0 : RemAt (L.addH w) 0 := ⟨g, hg, hHg⟩
    have hneg : RemAt (L.addH w) (-w) := by
      have := RemAt.comp_const_sub (f := L.addH w) (x := -w) (a := -w) (by simpa using h0)
      exact this.congr (.of_forall fun y ↦ (addH_reflect y).symm)
    rintro x (hx | hx)
    · simpa using RemAt.add_lattice L (L.addS_eventually w) (L.addH_periodic w) h0 hx
    · simpa using RemAt.add_lattice L (L.addS_eventually w) (L.addH_periodic w) hneg hx
  obtain ⟨c, hc, hcev⟩ := L.exists_const_of_periodic_remAt (L.addH w) (L.addS w)
    (L.addS_eventually w) (L.addH_periodic w) (fun x hx ↦ L.addH_analyticAt hw hx) hsing
  have : c = 0 := by
    rw [eq_of_eventually_of_analyticAt hg.continuousAt hHg (hcev 0), hg0]
  rw [hc z (L.notMem_addS.2 ⟨hz, hzw⟩), this]

/-- The `y`-coordinate of the sum: `℘'(z + w) = 2 A(z,w) (℘ z - ℘(z + w)) - ℘' z`. -/
theorem derivWeierstrassP_add_eq {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hzw : z + w ∉ L.lattice) :
    L.derivWeierstrassP (z + w) =
      2 * L.zetaAdd z w * (L.weierstrassP z - L.weierstrassP (z + w)) - L.derivWeierstrassP z := by
  have hu : -(z + w) ∉ L.lattice := fun h ↦ hzw (by simpa using neg_mem h)
  have hzu : z + -(z + w) ∉ L.lattice := by
    rw [show z + -(z + w) = -w by ring]; exact fun h ↦ hw (by simpa using neg_mem h)
  have h := L.two_mul_zetaAdd_mul hz hu hzu
  have hA : L.zetaAdd z (-(z + w)) = L.zetaAdd z w := by
    unfold zetaAdd
    rw [show z + -(z + w) = -w by ring, weierstrassZeta_neg, weierstrassZeta_neg]; ring
  rw [hA, weierstrassP_neg, derivWeierstrassP_neg] at h
  linear_combination -h

/-- **T1c**: `ζ(z + w) - ζ(z) - ζ(w) = ½ (℘'z - ℘'w)/(℘z - ℘w)`. -/
theorem weierstrassZeta_add_formula {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hzw : z + w ∉ L.lattice) (hne : L.weierstrassP z ≠ L.weierstrassP w) :
    L.weierstrassZeta (z + w) - L.weierstrassZeta z - L.weierstrassZeta w =
      (1 / 2) * (L.derivWeierstrassP z - L.derivWeierstrassP w) /
        (L.weierstrassP z - L.weierstrassP w) := by
  have h := L.two_mul_zetaAdd_mul hz hw hzw
  have hne' : L.weierstrassP z - L.weierstrassP w ≠ 0 := sub_ne_zero.2 hne
  unfold zetaAdd at h
  field_simp
  linear_combination h

/-- **Addition theorem**: `℘(z + w) = ¼ ((℘'z - ℘'w)/(℘z - ℘w))² - ℘z - ℘w`. -/
theorem weierstrassP_add_formula {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hzw : z + w ∉ L.lattice) (hne : L.weierstrassP z ≠ L.weierstrassP w) :
    L.weierstrassP (z + w) =
      (1 / 4) * ((L.derivWeierstrassP z - L.derivWeierstrassP w) /
        (L.weierstrassP z - L.weierstrassP w)) ^ 2 - L.weierstrassP z - L.weierstrassP w := by
  rw [L.weierstrassP_add_eq hz hw hzw]
  have h := L.weierstrassZeta_add_formula hz hw hzw hne
  unfold zetaAdd
  rw [h]
  ring

end PeriodPair
