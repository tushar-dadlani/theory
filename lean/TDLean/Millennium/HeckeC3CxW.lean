import TDLean.Millennium.HeckeC3CxTor
import TDLean.Constructive.CxEllID4b

/-!
# Route C, step C3-8 (part 5, world W): `OrbShape` from C3-6's `ell_ORB` at the torsion labels

With `Hv v = H(z₂ + wpt v) = Hs(z₂ + wpt v)` and `vi = (1+i)·h⁻¹·½` (`ϖ⁻¹`, `ϖ = 2h/(1+i)`, `h = id4h = H(z₂)`):

* **`lgm_eqv`**, **`la_lat`**, **`Hs_lat`**: `H` is `ℤ[i]`-periodic (`Hs(z') ≈ Hs(z)` for `z' ≈ z + (m + ni)`, any
  rates and `LA` proofs), from `Hs_add1`, `Hs_addI`, `Hs_congr`;
* **`XD_inv_mulI`**: an inverse of `XD(wpt σv)` gives one of `XD(i·wpt v)`;
* **`orbShape_W`**: `OrbShape p r Ob (HvW …) (viW eh)` from
  - `TorData p r Ob dX` (C3-7: `HeckeC3CxEll.torData`),
  - `LA` (distance from the lattice) of `z₂ + wpt v` at nonzero labels,
  - the global inverses of `XD(v₀)`, `XD(½)`, `h`, `XD(z₂)` (`Cx.ell_ORB`'s `f0`, `fh`, `eh`, `eT`).
  The four orbit labels `v, σv, σ²v, σ³v` become `z₂ + w, z₂ + iw, z₂ − w, z₂ − iw` modulo `ℤ[i]` by
  `wpt_sig`, `wpt_sig2`, `wpt_sig3`.

World W imports `CxEllID4b` (hence `CxEllWr` and `CxEllCM`), so it can be imported neither next to
`HeckeC3Norm` nor next to `CxEllOrbit`; its output crosses over as the `Prop` `OrbShape` (stated in
`HeckeC3CxTor`) consumed by `HeckeC3CxOrb.sixteen_dvd_birch_orb_cx`.

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Cx

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open Q

/-! ## 1. `ℤ[i]`-periodicity of `H` -/

/-- `γ = a + bi` as `ofZ a + i·ofZ b`. -/
theorem lgm_eqv (a b : ℤ) : Cx.Eqv (Cx.lgm a b) (Cx.ofZ a + Cx.cI * Cx.ofZ b) := by
  refine ⟨?_, ?_⟩
  · exact RE.eqv [] (e1 := .const (ofInt a))
      (e2 := .add (.const (ofInt a)) (.add (.mul (.const 0) (.const (ofInt b))) (.neg (.mul (.const 1) (.const 0)))))
      fun _ => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (ofInt a).num = a from rfl, show (ofInt a).den = 1 from rfl,
        show (ofInt b).num = b from rfl, show (ofInt b).den = 1 from rfl]
      push_cast; ring
  · exact RE.eqv [] (e1 := .const (ofInt b))
      (e2 := .add (.const 0) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const (ofInt b)))))
      fun _ => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (ofInt b).num = b from rfl, show (ofInt b).den = 1 from rfl]
      push_cast; ring

theorem mkA (z w : Cx) : CxQ.mk (z + w) = CxQ.mk z + CxQ.mk w := rfl
theorem mkM (z w : Cx) : CxQ.mk (z * w) = CxQ.mk z * CxQ.mk w := rfl
theorem mkZ (m : ℤ) : CxQ.mk (Cx.ofZ m) = (m : CxQ) := rfl
theorem mkN (z : Cx) : CxQ.mk (-z) = -CxQ.mk z := rfl

theorem mk_lgm (a b : ℤ) : CxQ.mk (Cx.lgm a b) = (a : CxQ) + CxQ.i * (b : CxQ) := CxQ.mk_eq_mk (lgm_eqv a b)

/-- `LA` is invariant under lattice shifts (in the `ofZ` form). -/
theorem la_lat {k : ℕ} {z z' : Cx} {m n : ℤ} (h : Cx.LA k z') (e : Cx.Eqv z' (z + (Cx.ofZ m + Cx.cI * Cx.ofZ n))) :
    Cx.LA k z := by
  refine Cx.la_resp (Cx.la_shift h (-m) (-n)) (eqv_of_eq ?_)
  simp only [mkA, mk_lgm, CxQ.mk_eq_mk e, mkM, mkZ, mk_cI]
  push_cast; ring

theorem Hs_shiftR {k : ℕ} : ∀ (a : ℕ) (z : Cx) (hz : Cx.LA k z),
    Cx.Eqv (Cx.Hs k (z + Cx.lgm a 0) (Cx.la_shift hz a 0)) (Cx.Hs k z hz)
  | 0, z, hz => Cx.Hs_congr (eqv_of_eq (by simp only [mkA, mk_lgm]; push_cast; ring)) _ _
  | a + 1, z, hz => by
    have h1 := Cx.la_shift hz a 0
    refine Cx.eqv_trans (Cx.Hs_congr (k' := k) (eqv_of_eq ?_) _ (Cx.la_add1 h1))
      (Cx.eqv_trans (Cx.Hs_add1 k _ h1 (Cx.la_add1 h1)) (Hs_shiftR a z hz))
    simp only [mkA, mk_lgm, mk_one']
    push_cast; ring

theorem Hs_shiftI {k : ℕ} : ∀ (b : ℕ) (z : Cx) (hz : Cx.LA k z),
    Cx.Eqv (Cx.Hs k (z + Cx.lgm 0 b) (Cx.la_shift hz 0 b)) (Cx.Hs k z hz)
  | 0, z, hz => Cx.Hs_congr (eqv_of_eq (by simp only [mkA, mk_lgm]; push_cast; ring)) _ _
  | b + 1, z, hz => by
    have h1 := Cx.la_shift hz 0 b
    refine Cx.eqv_trans (Cx.Hs_congr (k' := k) (eqv_of_eq ?_) _ (Cx.la_addI h1))
      (Cx.eqv_trans (Cx.Hs_addI k _ h1 (Cx.la_addI h1)) (Hs_shiftI b z hz))
    simp only [mkA, mk_lgm, mk_cI]
    push_cast; ring

/-- Shift by `m` (any sign). -/
theorem Hs_shiftR' {k : ℕ} (m : ℤ) (z : Cx) (hz : Cx.LA k z) :
    Cx.Eqv (Cx.Hs k (z + Cx.lgm m 0) (Cx.la_shift hz m 0)) (Cx.Hs k z hz) := by
  match m with
  | Int.ofNat a => exact Hs_shiftR a z hz
  | Int.negSucc a =>
    have hz' := Cx.la_shift hz (Int.negSucc a) 0
    refine Cx.eqv_symm (Cx.eqv_trans (Cx.Hs_congr (eqv_of_eq ?_) hz (Cx.la_shift hz' (a + 1 : ℕ) 0))
      (Hs_shiftR (a + 1) _ hz'))
    simp only [mkA, mk_lgm, Int.negSucc_eq]
    push_cast; ring

theorem Hs_shiftI' {k : ℕ} (n : ℤ) (z : Cx) (hz : Cx.LA k z) :
    Cx.Eqv (Cx.Hs k (z + Cx.lgm 0 n) (Cx.la_shift hz 0 n)) (Cx.Hs k z hz) := by
  match n with
  | Int.ofNat b => exact Hs_shiftI b z hz
  | Int.negSucc b =>
    have hz' := Cx.la_shift hz 0 (Int.negSucc b)
    refine Cx.eqv_symm (Cx.eqv_trans (Cx.Hs_congr (eqv_of_eq ?_) hz (Cx.la_shift hz' 0 (b + 1 : ℕ)))
      (Hs_shiftI (b + 1) _ hz'))
    simp only [mkA, mk_lgm, Int.negSucc_eq]
    push_cast; ring

/-- **`H` is `ℤ[i]`-periodic**: `z' ≈ z + (m + ni)` ⇒ `Hs(z') ≈ Hs(z)` (any rates, any `LA` proofs). -/
theorem Hs_lat {k k' : ℕ} {z z' : Cx} {m n : ℤ} (hz : Cx.LA k z) (hz' : Cx.LA k' z')
    (e : Cx.Eqv z' (z + (Cx.ofZ m + Cx.cI * Cx.ofZ n))) : Cx.Eqv (Cx.Hs k' z' hz') (Cx.Hs k z hz) := by
  have h1 := Cx.la_shift hz m 0
  refine Cx.eqv_trans (Cx.Hs_congr (eqv_of_eq ?_) hz' (Cx.la_shift h1 0 n))
    (Cx.eqv_trans (Hs_shiftI' n _ h1) (Hs_shiftR' m z hz))
  simp only [CxQ.mk_eq_mk e, mkA, mk_lgm, mkM, mkZ, mk_cI]
  push_cast; ring

/-! ## 2. Inverses of `XD` at `iw` -/

/-- An inverse of `XD(w')` with `w' ≈ iw + (m + ni)` gives an inverse of `XD(iw)`. -/
theorem XD_inv_mulI {w w' d' : Cx} {m n : ℤ} (hw : Cx.Eqv w' (Cx.cI * w + (Cx.ofZ m + Cx.cI * Cx.ofZ n)))
    (hd' : Cx.Eqv (Cx.ellXD w' * d') (Cx.ofR (R.ofQ 1))) :
    ∃ e : Cx, Cx.Eqv (Cx.ellXD (Cx.cI * w) * e) (Cx.ofR (R.ofQ 1)) := by
  obtain ⟨μ, _, _, _, hD⟩ := Cx.ellXEq_trans (Cx.ellXEq_of_eqv hw) (Cx.ellXEq_lat (Cx.cI * w) m n)
  refine ⟨μ * d', eqv_of_eq ?_⟩
  have qD : CxQ.mk (Cx.ellXD w') = CxQ.mk μ * CxQ.mk (Cx.ellXD (Cx.cI * w)) := CxQ.mk_eq_mk hD
  have qd' : CxQ.mk (Cx.ellXD w') * CxQ.mk d' = 1 := CxQ.mk_eq_mk hd'
  change CxQ.mk (Cx.ellXD (Cx.cI * w)) * (CxQ.mk μ * CxQ.mk d') = 1
  linear_combination -(CxQ.mk d') * qD + qd'

/-! ## 3. `OrbShape` -/

/-- `ϖ⁻¹ = (1+i)·h⁻¹·½`. -/
def viW (eh : Cx) : Cx := (Cx.ofR (R.ofQ 1) + Cx.cI) * eh * Cx.ofR (R.ofQ (invSucc 1))

/-- `Hv v = H(z₂ + wpt v)` at nonzero labels (`0` elsewhere). -/
def HvW (p r : ℕ) (kv : ℕ → ℕ → ℕ)
    (hLA : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → Cx.LA (kv x y) (Cx.ellZ2 + wpt p r x y)) (x y : ℕ) : Cx :=
  if h : x < p ∧ y < p ∧ (x ≠ 0 ∨ y ≠ 0) then Cx.Hs (kv x y) (Cx.ellZ2 + wpt p r x y) (hLA x y h.1 h.2.1 h.2.2)
  else Cx.ofR (R.ofQ 0)

theorem HvW_eq {p r : ℕ} {kv : ℕ → ℕ → ℕ}
    {hLA : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → Cx.LA (kv x y) (Cx.ellZ2 + wpt p r x y)} {x y : ℕ}
    (hx : x < p) (hy : y < p) (hne : x ≠ 0 ∨ y ≠ 0) :
    HvW p r kv hLA x y = Cx.Hs (kv x y) (Cx.ellZ2 + wpt p r x y) (hLA x y hx hy hne) := by
  unfold HvW
  rw [dif_pos ⟨hx, hy, hne⟩]

/-- `z₂ + w' ≈ (z₂ + u) + γ` from `w' ≈ u + γ`. -/
theorem z2_shift {w' u : Cx} {m n : ℤ} (e : Cx.Eqv w' (u + (Cx.ofZ m + Cx.cI * Cx.ofZ n))) :
    Cx.Eqv (Cx.ellZ2 + w') ((Cx.ellZ2 + u) + (Cx.ofZ m + Cx.cI * Cx.ofZ n)) := by
  apply eqv_of_eq
  simp only [mkA, CxQ.mk_eq_mk e]
  ring

/-- **`OrbShape` from C3-6's `ell_ORB`** at the torsion labels, given `TorData` (C3-7), `LA` of `z₂ + wpt v`,
and the four global inverses. -/
theorem orbShape_W {p r : ℕ} (hp : IsPrime p) (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1)
    {Ob : ℕ → ℕ → InvOrbitCx} {dX : ℕ → ℕ → Cx} (hT : TorData p r Ob dX)
    (kv : ℕ → ℕ → ℕ)
    (hLA : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → Cx.LA (kv x y) (Cx.ellZ2 + wpt p r x y))
    {f0 fh eh eT : Cx} (hf0 : Cx.Eqv (Cx.ellXD Cx.ellV0 * f0) (Cx.ofR (R.ofQ 1)))
    (hfh : Cx.Eqv (Cx.ellXD Cx.ellHalf * fh) (Cx.ofR (R.ofQ 1)))
    (heh : Cx.Eqv (Cx.id4h * eh) (Cx.ofR (R.ofQ 1))) (heT : Cx.Eqv (Cx.ellXD Cx.ellZ2 * eT) (Cx.ofR (R.ofQ 1))) :
    OrbShape p r Ob (HvW p r kv hLA) (viW eh) := by
  intro x y hx hy hne s hs
  have hr' : (p : ℤ) ∣ (r : ℤ) * r + 1 := by rw [← pow_two]; exact hr
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.1
  have b1x := Nat.mod_lt (r * x) hp0
  have b1y := Nat.mod_lt ((p - r) * y) hp0
  have b2x := Nat.mod_lt ((p - 1) * x) hp0
  have b2y := Nat.mod_lt ((p - 1) * y) hp0
  have b3x := Nat.mod_lt ((p - r) * x) hp0
  have b3y := Nat.mod_lt (r * y) hp0
  have n1 := sig_ne hp hrp.le hr' hx hy hne
  have n2 := sig2_ne hp hx hy hne
  have n3 := sig3_ne hp hrp.le hr' hx hy hne
  obtain ⟨m1, n1', e1⟩ := wpt_sig hp0 hrp.le hr' x y
  obtain ⟨m2, n2', e2⟩ := wpt_sig2 hp0 r x y
  obtain ⟨m3, n3', e3⟩ := wpt_sig3 hp0 hrp.le hr' x y
  have L0 := hLA x y hx hy hne
  have L1 := la_lat (hLA _ _ b1x b1y n1) (z2_shift e1)
  have L2 := la_lat (hLA _ _ b2x b2y n2) (z2_shift e2)
  have L3 := la_lat (hLA _ _ b3x b3y n3) (z2_shift e3)
  obtain ⟨ei, hei⟩ := XD_inv_mulI e1 (hT _ _ b1x b1y n1).2
  have hO := Cx.ell_ORB (wpt p r x y) L0 L2 L1 L3 (hT x y hx hy hne).1 hf0 hfh heh heT
    (hT x y hx hy hne).2 hei hs
  rw [HvW_eq hx hy hne, HvW_eq b1x b1y n1, HvW_eq b2x b2y n2, HvW_eq b3x b3y n3]
  refine Cx.eqv_trans (Cx.mul_respects (Cx.add_respects (Cx.add_respects (Cx.eqv_refl _)
    (Hs_lat L2 _ (z2_shift e2))) (Cx.add_respects (Hs_lat L1 _ (z2_shift e1)) (Hs_lat L3 _ (z2_shift e3))))
    (Cx.eqv_refl _)) ?_
  exact hO

end TDLean.Millennium.HeckeC3Cx
