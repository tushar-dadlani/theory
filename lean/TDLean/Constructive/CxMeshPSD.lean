/-
  TDLean.Constructive.CxMeshPSD -- **W1129: the mesh-1 Toeplitz sections `T₃`, `T₄` are positive definite (certified)**
  (move 16, hypothesis H1; rungs `N = 3, 4`).

  Entries (Lean units, π·q₁(m)): `qM 0 = gZ0` (W925), `qM 1 = gW1` (W920), `qM 2` (W1127), `qM 3` (W1128).
  * `Cx.mesh3S`, `Cx.mesh4S`: the shifted sections `T_N − ε·I`, inside the boxes `m3Lo/m3Hi`, `m4Lo/m4Hi`; the Gram
    certificates (`D = 10¹²`, `d = 20046`, `40047`) pass by one kernel decision each (`Cx.gram_psd_cx`, as W930);
  * **`Cx.mesh_psd3 c₀ c₁ c₂ : 10⁻⁴·Σ c_i² ≤ Σ_{i,j<3} c_i c_j qM |i − j|`** (λ_min(T₃) ≈ 2.0·10⁻⁴),
    **`Cx.mesh_psd4 c₀ … c₃ : 3·10⁻⁵·Σ c_i² ≤ Σ_{i,j<4} c_i c_j qM |i − j|`** (λ_min(T₄) ≈ 7.1·10⁻⁵), with list forms;
  * **`Cx.mesh_meaning N c`**: the explicit formula (`Cx.gweil_explicit`) for the weight `|Σ c_j e^{ijz}|²·ĝ`
    (`Cx.wQF`, W1124) has limit `qfC (meshT N) c c`, i.e. the section's quadratic form is `π·Σ_ρ |Σ c_j e^{ijγ}|²ĝ(γ)`
    along good heights (W922).

  Meaning: Weil's functional is positive on the lattice splines `Σ_{j<N} c_j·hat(· − j)` (support `N + 1`) for
  `N = 3, 4`, unconditionally — a finite-dimensional positivity statement (expected, heuristically and not proved, to follow from RH to height 308). It is not an
  RH-equivalent index: “PSD at one fixed mesh for all `N` ⇒ RH” is conjecture H1′ of move 16, open; only the dyadic
  family is RH-equivalent and its converse is Weil's criterion, open in the tower. RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMeshQ3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Cx

open PureBridge

theorem qM0_b : R.Le (R.ofQ wZL) (qM 0) ∧ R.Le (qM 0) (R.ofQ wZU) :=
  ⟨R.le_trans WFam0_in.1.1 (R.le_of_eqv (R.eqv_symm qM_zero)), R.le_trans (R.le_of_eqv qM_zero) WFam0_in.1.2⟩

theorem qM1_b : R.Le (R.ofQ wFL) (qM 1) ∧ R.Le (qM 1) (R.ofQ wFU) :=
  ⟨R.le_trans WFam1_in.1.1 (R.le_of_eqv (R.eqv_symm qM_one)), R.le_trans (R.le_of_eqv qM_one) WFam1_in.1.2⟩

theorem mshift_lo {x : R} {a l e : Q} (h1 : Q.Le l (a + -e)) (h : R.Le (R.ofQ a) x) : R.Le (R.ofQ l) (x + -R.ofQ e) :=
  R.le_trans (R.ofQ_le h1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (a + -e)) (e2 := .add (.const a) (.neg (.const e)))
    fun v => Q.eqv_refl _)) (R.add_le_add h (R.le_refl _)))

theorem mshift_hi {x : R} {b u e : Q} (h1 : Q.Le (b + -e) u) (h : R.Le x (R.ofQ b)) : R.Le (x + -R.ofQ e) (R.ofQ u) :=
  R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const b) (.neg (.const e)))
    (e2 := .const (b + -e)) fun v => Q.eqv_refl _)) (R.ofQ_le h1))

/-! ## The meaning of a section, through the explicit formula -/

/-- The weight `Σ_{i,j<N} c_i c_j cos((i − j) z)·ĝ(z)` of the section's quadratic form. -/
abbrev meshA (N : Nat) (c : List R) : AdmW := wQF (List.range N) c (List.range N) c

/-- **The explicit formula for the section's weight has limit `qfC (meshT N) c c`** (unconditional, every `N`, `c`). -/
theorem mesh_meaning (N : Nat) (c : List R) :
    ∃ K : Nat, ∀ n k, gkW (meshA N c) n ≤ k → ∃ G : WSide k (KZw K),
      R.Le (norm (gwindW (meshA N c) G + -(cI * ofR (qfC (meshT N) c c) + cI * ofR (qfC (meshT N) c c))))
        (R.ofQ (mq (8 + 16 * (gedgeF_dec (meshA N c)).1 + 4 * ((meshA N c).CH * KZw K)) * invSucc n)) :=
  match gweil_explicit (meshA N c) with
  | ⟨K, hK⟩ => ⟨K, fun n k hk => match hK n k hk with
    | ⟨G, hG⟩ => ⟨G, lim_resp (wQF_val (List.range N) c (List.range N) c) hG⟩⟩

/-! ## The certified rungs -/

/-- The shift `ε = 1/10000`. -/
abbrev m3e : Q := ⟨1, 10000, by decide⟩

def m3Lo : List (List PureReal.Q) := [[(PureReal.Q.frac (96150863) 99999999999), (PureReal.Q.frac (-25029765603) 99999999999999), (PureReal.Q.frac (-89378468711) 124999999999999)], [(PureReal.Q.frac (-25029765603) 99999999999999), (PureReal.Q.frac (96150863) 99999999999), (PureReal.Q.frac (-25029765603) 99999999999999)], [(PureReal.Q.frac (-89378468711) 124999999999999), (PureReal.Q.frac (-25029765603) 99999999999999), (PureReal.Q.frac (96150863) 99999999999)]]
def m3Hi : List (List PureReal.Q) := [[(PureReal.Q.frac (9615087) 9999999999), (PureReal.Q.frac (-50059527477) 199999999999999), (PureReal.Q.frac (-89373468711) 124999999999999)], [(PureReal.Q.frac (-50059527477) 199999999999999), (PureReal.Q.frac (9615087) 9999999999), (PureReal.Q.frac (-50059527477) 199999999999999)], [(PureReal.Q.frac (-89373468711) 124999999999999), (PureReal.Q.frac (-50059527477) 199999999999999), (PureReal.Q.frac (9615087) 9999999999)]]
def m3K : List (List PureReal.Z) := [[⟨961508665,0⟩, ⟨0,250297647⟩, ⟨0,715007750⟩], [⟨0,250297647⟩, ⟨961508665,0⟩, ⟨0,250297647⟩], [⟨0,715007750⟩, ⟨0,250297647⟩, ⟨961508665,0⟩]]
def m3Rho : List (List PureReal.Z) := [[⟨35,0⟩, ⟨10,0⟩, ⟨20001,0⟩], [⟨10,0⟩, ⟨35,0⟩, ⟨10,0⟩], [⟨20001,0⟩, ⟨10,0⟩, ⟨35,0⟩]]
-- D = 1000000000000, d = 20046

/-- **The shifted section** `T_3 − ε·I`. -/
def mesh3S : List (List R) := [[(qM 0 + -R.ofQ m3e), qM 1, qM 2], [qM 1, (qM 0 + -R.ofQ m3e), qM 1], [qM 2, qM 1, (qM 0 + -R.ofQ m3e)]]

theorem m3_l0 : Q.Le (toQ (PureReal.Q.frac (96150863) 99999999999)) (wZL + -m3e) := by decide +kernel
theorem m3_h0 : Q.Le (wZU + -m3e) (toQ (PureReal.Q.frac (9615087) 9999999999)) := by decide +kernel
theorem m3_b0l : R.Le (R.ofQ (toQ (PureReal.Q.frac (96150863) 99999999999))) (qM 0 + -R.ofQ m3e) := mshift_lo m3_l0 qM0_b.1
theorem m3_b0h : R.Le (qM 0 + -R.ofQ m3e) (R.ofQ (toQ (PureReal.Q.frac (9615087) 9999999999))) := mshift_hi m3_h0 qM0_b.2

theorem m3_l1 : Q.Le (toQ (PureReal.Q.frac (-25029765603) 99999999999999)) wFL := by decide +kernel
theorem m3_h1 : Q.Le wFU (toQ (PureReal.Q.frac (-50059527477) 199999999999999)) := by decide +kernel
theorem m3_b1l : R.Le (R.ofQ (toQ (PureReal.Q.frac (-25029765603) 99999999999999))) (qM 1) := R.le_trans (R.ofQ_le m3_l1) qM1_b.1
theorem m3_b1h : R.Le (qM 1) (R.ofQ (toQ (PureReal.Q.frac (-50059527477) 199999999999999))) := R.le_trans qM1_b.2 (R.ofQ_le m3_h1)

theorem m3_l2 : Q.Le (toQ (PureReal.Q.frac (-89378468711) 124999999999999)) mQ2L := by decide +kernel
theorem m3_h2 : Q.Le mQ2U (toQ (PureReal.Q.frac (-89373468711) 124999999999999)) := by decide +kernel
theorem m3_b2l : R.Le (R.ofQ (toQ (PureReal.Q.frac (-89378468711) 124999999999999))) (qM 2) := R.le_trans (R.ofQ_le m3_l2) qM2_in.1
theorem m3_b2h : R.Le (qM 2) (R.ofQ (toQ (PureReal.Q.frac (-89373468711) 124999999999999))) := R.le_trans qM2_in.2 (R.ofQ_le m3_h2)

theorem m3_box : InBoxC m3Lo m3Hi mesh3S :=
  ⟨⟨m3_b0l, m3_b0h, m3_b1l, m3_b1h, m3_b2l, m3_b2h, trivial⟩, ⟨m3_b1l, m3_b1h, m3_b0l, m3_b0h, m3_b1l, m3_b1h, trivial⟩, ⟨m3_b2l, m3_b2h, m3_b1l, m3_b1h, m3_b0l, m3_b0h, trivial⟩, trivial⟩

theorem m3_cert : PureReal.Ram.gramCert 3 1000000000000 20046 1 m3K m3Rho m3Lo m3Hi = true := by decide +kernel

theorem mesh3_shift (c0 c1 c2 : R) : R.Le (R.ofQ 0) (qfC mesh3S [c0, c1, c2] [c0, c1, c2]) :=
  gram_psd_cx m3_cert mesh3S m3_box [c0, c1, c2] rfl

theorem mesh3_T : meshT 3 = [[qM 0, qM 1, qM 2], [qM 1, qM 0, qM 1], [qM 2, qM 1, qM 0]] := rfl

theorem mesh3_qf (c0 c1 c2 : R) : R.Eqv (qfC [[qM 0, qM 1, qM 2], [qM 1, qM 0, qM 1], [qM 2, qM 1, qM 0]] [c0, c1, c2] [c0, c1, c2])
    (qfC mesh3S [c0, c1, c2] [c0, c1, c2] + R.ofQ m3e * innerC [c0, c1, c2] [c0, c1, c2]) :=
  RE.eqv [c0, c1, c2, qM 0, qM 1, qM 2] (e1 := (.add (.mul (.var 0) (.add (.mul (.var 0) (.var 3)) (.add (.mul (.var 1) (.var 4)) (.add (.mul (.var 2) (.var 5)) (.const 0))))) (.add (.mul (.var 1) (.add (.mul (.var 0) (.var 4)) (.add (.mul (.var 1) (.var 3)) (.add (.mul (.var 2) (.var 4)) (.const 0))))) (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.add (.mul (.var 1) (.var 4)) (.add (.mul (.var 2) (.var 3)) (.const 0))))) (.const 0)))))
    (e2 := .add (.add (.mul (.var 0) (.add (.mul (.var 0) (.add (.var 3) (.neg (.const m3e)))) (.add (.mul (.var 1) (.var 4)) (.add (.mul (.var 2) (.var 5)) (.const 0))))) (.add (.mul (.var 1) (.add (.mul (.var 0) (.var 4)) (.add (.mul (.var 1) (.add (.var 3) (.neg (.const m3e)))) (.add (.mul (.var 2) (.var 4)) (.const 0))))) (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.add (.mul (.var 1) (.var 4)) (.add (.mul (.var 2) (.add (.var 3) (.neg (.const m3e)))) (.const 0))))) (.const 0)))) (.mul (.const m3e) (.add (.mul (.var 0) (.var 0)) (.add (.mul (.var 1) (.var 1)) (.add (.mul (.var 2) (.var 2)) (.const 0))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]
      push_cast; iring

/-- **Rung `N = 3` at mesh 1**: `Σ_{i,j<3} c_i c_j qM |i − j| ≥ ε·Σ c_i²` (`ε = 1/10000`), unconditionally. -/
theorem mesh_psd3 (c0 c1 c2 : R) : R.Le (R.ofQ m3e * innerC [c0, c1, c2] [c0, c1, c2]) (qfC (meshT 3) [c0, c1, c2] [c0, c1, c2]) := by
  have h := mesh3_shift c0 c1 c2
  rw [mesh3_T]
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (mesh3_qf c0 c1 c2)))
  generalize qfC mesh3S [c0, c1, c2] [c0, c1, c2] = X at h
  generalize R.ofQ m3e * innerC [c0, c1, c2] [c0, c1, c2] = Y
  exact R.le_trans (R.le_of_eqv (RE.eqv [Y] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrc))
    (R.add_le_add h (R.le_refl _))

/-- `mesh_psd3` for a list of length 3. -/
theorem mesh_psd3_list (c : List R) (hc : c.length = 3) : R.Le (R.ofQ m3e * innerC c c) (qfC (meshT 3) c c) := by
  match c, hc with
  | [c0, c1, c2], _ => exact mesh_psd3 c0 c1 c2

/-- The shift `ε = 3/100000`. -/
abbrev m4e : Q := ⟨3, 100000, by decide⟩

def m4Lo : List (List PureReal.Q) := [[(PureReal.Q.frac (103150863) 99999999999), (PureReal.Q.frac (-25029765603) 99999999999999), (PureReal.Q.frac (-89378468711) 124999999999999), (PureReal.Q.frac (67033056183) 249999999999999)], [(PureReal.Q.frac (-25029765603) 99999999999999), (PureReal.Q.frac (103150863) 99999999999), (PureReal.Q.frac (-25029765603) 99999999999999), (PureReal.Q.frac (-89378468711) 124999999999999)], [(PureReal.Q.frac (-89378468711) 124999999999999), (PureReal.Q.frac (-25029765603) 99999999999999), (PureReal.Q.frac (103150863) 99999999999), (PureReal.Q.frac (-25029765603) 99999999999999)], [(PureReal.Q.frac (67033056183) 249999999999999), (PureReal.Q.frac (-89378468711) 124999999999999), (PureReal.Q.frac (-25029765603) 99999999999999), (PureReal.Q.frac (103150863) 99999999999)]]
def m4Hi : List (List PureReal.Q) := [[(PureReal.Q.frac (10315087) 9999999999), (PureReal.Q.frac (-50059527477) 199999999999999), (PureReal.Q.frac (-89373468711) 124999999999999), (PureReal.Q.frac (67043056183) 249999999999999)], [(PureReal.Q.frac (-50059527477) 199999999999999), (PureReal.Q.frac (10315087) 9999999999), (PureReal.Q.frac (-50059527477) 199999999999999), (PureReal.Q.frac (-89373468711) 124999999999999)], [(PureReal.Q.frac (-89373468711) 124999999999999), (PureReal.Q.frac (-50059527477) 199999999999999), (PureReal.Q.frac (10315087) 9999999999), (PureReal.Q.frac (-50059527477) 199999999999999)], [(PureReal.Q.frac (67043056183) 249999999999999), (PureReal.Q.frac (-89373468711) 124999999999999), (PureReal.Q.frac (-50059527477) 199999999999999), (PureReal.Q.frac (10315087) 9999999999)]]
def m4K : List (List PureReal.Z) := [[⟨1031508665,0⟩, ⟨0,250297647⟩, ⟨0,715007750⟩, ⟨268152225,0⟩], [⟨0,250297647⟩, ⟨1031508665,0⟩, ⟨0,250297647⟩, ⟨0,715007750⟩], [⟨0,715007750⟩, ⟨0,250297647⟩, ⟨1031508665,0⟩, ⟨0,250297647⟩], [⟨268152225,0⟩, ⟨0,715007750⟩, ⟨0,250297647⟩, ⟨1031508665,0⟩]]
def m4Rho : List (List PureReal.Z) := [[⟨35,0⟩, ⟨10,0⟩, ⟨20001,0⟩, ⟨20001,0⟩], [⟨10,0⟩, ⟨35,0⟩, ⟨10,0⟩, ⟨20001,0⟩], [⟨20001,0⟩, ⟨10,0⟩, ⟨35,0⟩, ⟨10,0⟩], [⟨20001,0⟩, ⟨20001,0⟩, ⟨10,0⟩, ⟨35,0⟩]]
-- D = 1000000000000, d = 40047

/-- **The shifted section** `T_4 − ε·I`. -/
def mesh4S : List (List R) := [[(qM 0 + -R.ofQ m4e), qM 1, qM 2, qM 3], [qM 1, (qM 0 + -R.ofQ m4e), qM 1, qM 2], [qM 2, qM 1, (qM 0 + -R.ofQ m4e), qM 1], [qM 3, qM 2, qM 1, (qM 0 + -R.ofQ m4e)]]

theorem m4_l0 : Q.Le (toQ (PureReal.Q.frac (103150863) 99999999999)) (wZL + -m4e) := by decide +kernel
theorem m4_h0 : Q.Le (wZU + -m4e) (toQ (PureReal.Q.frac (10315087) 9999999999)) := by decide +kernel
theorem m4_b0l : R.Le (R.ofQ (toQ (PureReal.Q.frac (103150863) 99999999999))) (qM 0 + -R.ofQ m4e) := mshift_lo m4_l0 qM0_b.1
theorem m4_b0h : R.Le (qM 0 + -R.ofQ m4e) (R.ofQ (toQ (PureReal.Q.frac (10315087) 9999999999))) := mshift_hi m4_h0 qM0_b.2

theorem m4_l1 : Q.Le (toQ (PureReal.Q.frac (-25029765603) 99999999999999)) wFL := by decide +kernel
theorem m4_h1 : Q.Le wFU (toQ (PureReal.Q.frac (-50059527477) 199999999999999)) := by decide +kernel
theorem m4_b1l : R.Le (R.ofQ (toQ (PureReal.Q.frac (-25029765603) 99999999999999))) (qM 1) := R.le_trans (R.ofQ_le m4_l1) qM1_b.1
theorem m4_b1h : R.Le (qM 1) (R.ofQ (toQ (PureReal.Q.frac (-50059527477) 199999999999999))) := R.le_trans qM1_b.2 (R.ofQ_le m4_h1)

theorem m4_l2 : Q.Le (toQ (PureReal.Q.frac (-89378468711) 124999999999999)) mQ2L := by decide +kernel
theorem m4_h2 : Q.Le mQ2U (toQ (PureReal.Q.frac (-89373468711) 124999999999999)) := by decide +kernel
theorem m4_b2l : R.Le (R.ofQ (toQ (PureReal.Q.frac (-89378468711) 124999999999999))) (qM 2) := R.le_trans (R.ofQ_le m4_l2) qM2_in.1
theorem m4_b2h : R.Le (qM 2) (R.ofQ (toQ (PureReal.Q.frac (-89373468711) 124999999999999))) := R.le_trans qM2_in.2 (R.ofQ_le m4_h2)

theorem m4_l3 : Q.Le (toQ (PureReal.Q.frac (67033056183) 249999999999999)) mQ3L := by decide +kernel
theorem m4_h3 : Q.Le mQ3U (toQ (PureReal.Q.frac (67043056183) 249999999999999)) := by decide +kernel
theorem m4_b3l : R.Le (R.ofQ (toQ (PureReal.Q.frac (67033056183) 249999999999999))) (qM 3) := R.le_trans (R.ofQ_le m4_l3) qM3_in.1
theorem m4_b3h : R.Le (qM 3) (R.ofQ (toQ (PureReal.Q.frac (67043056183) 249999999999999))) := R.le_trans qM3_in.2 (R.ofQ_le m4_h3)

theorem m4_box : InBoxC m4Lo m4Hi mesh4S :=
  ⟨⟨m4_b0l, m4_b0h, m4_b1l, m4_b1h, m4_b2l, m4_b2h, m4_b3l, m4_b3h, trivial⟩, ⟨m4_b1l, m4_b1h, m4_b0l, m4_b0h, m4_b1l, m4_b1h, m4_b2l, m4_b2h, trivial⟩, ⟨m4_b2l, m4_b2h, m4_b1l, m4_b1h, m4_b0l, m4_b0h, m4_b1l, m4_b1h, trivial⟩, ⟨m4_b3l, m4_b3h, m4_b2l, m4_b2h, m4_b1l, m4_b1h, m4_b0l, m4_b0h, trivial⟩, trivial⟩

theorem m4_cert : PureReal.Ram.gramCert 4 1000000000000 40047 1 m4K m4Rho m4Lo m4Hi = true := by decide +kernel

theorem mesh4_shift (c0 c1 c2 c3 : R) : R.Le (R.ofQ 0) (qfC mesh4S [c0, c1, c2, c3] [c0, c1, c2, c3]) :=
  gram_psd_cx m4_cert mesh4S m4_box [c0, c1, c2, c3] rfl

theorem mesh4_T : meshT 4 = [[qM 0, qM 1, qM 2, qM 3], [qM 1, qM 0, qM 1, qM 2], [qM 2, qM 1, qM 0, qM 1], [qM 3, qM 2, qM 1, qM 0]] := rfl

theorem mesh4_qf (c0 c1 c2 c3 : R) : R.Eqv (qfC [[qM 0, qM 1, qM 2, qM 3], [qM 1, qM 0, qM 1, qM 2], [qM 2, qM 1, qM 0, qM 1], [qM 3, qM 2, qM 1, qM 0]] [c0, c1, c2, c3] [c0, c1, c2, c3])
    (qfC mesh4S [c0, c1, c2, c3] [c0, c1, c2, c3] + R.ofQ m4e * innerC [c0, c1, c2, c3] [c0, c1, c2, c3]) :=
  RE.eqv [c0, c1, c2, c3, qM 0, qM 1, qM 2, qM 3] (e1 := (.add (.mul (.var 0) (.add (.mul (.var 0) (.var 4)) (.add (.mul (.var 1) (.var 5)) (.add (.mul (.var 2) (.var 6)) (.add (.mul (.var 3) (.var 7)) (.const 0)))))) (.add (.mul (.var 1) (.add (.mul (.var 0) (.var 5)) (.add (.mul (.var 1) (.var 4)) (.add (.mul (.var 2) (.var 5)) (.add (.mul (.var 3) (.var 6)) (.const 0)))))) (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 6)) (.add (.mul (.var 1) (.var 5)) (.add (.mul (.var 2) (.var 4)) (.add (.mul (.var 3) (.var 5)) (.const 0)))))) (.add (.mul (.var 3) (.add (.mul (.var 0) (.var 7)) (.add (.mul (.var 1) (.var 6)) (.add (.mul (.var 2) (.var 5)) (.add (.mul (.var 3) (.var 4)) (.const 0)))))) (.const 0))))))
    (e2 := .add (.add (.mul (.var 0) (.add (.mul (.var 0) (.add (.var 4) (.neg (.const m4e)))) (.add (.mul (.var 1) (.var 5)) (.add (.mul (.var 2) (.var 6)) (.add (.mul (.var 3) (.var 7)) (.const 0)))))) (.add (.mul (.var 1) (.add (.mul (.var 0) (.var 5)) (.add (.mul (.var 1) (.add (.var 4) (.neg (.const m4e)))) (.add (.mul (.var 2) (.var 5)) (.add (.mul (.var 3) (.var 6)) (.const 0)))))) (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 6)) (.add (.mul (.var 1) (.var 5)) (.add (.mul (.var 2) (.add (.var 4) (.neg (.const m4e)))) (.add (.mul (.var 3) (.var 5)) (.const 0)))))) (.add (.mul (.var 3) (.add (.mul (.var 0) (.var 7)) (.add (.mul (.var 1) (.var 6)) (.add (.mul (.var 2) (.var 5)) (.add (.mul (.var 3) (.add (.var 4) (.neg (.const m4e)))) (.const 0)))))) (.const 0))))) (.mul (.const m4e) (.add (.mul (.var 0) (.var 0)) (.add (.mul (.var 1) (.var 1)) (.add (.mul (.var 2) (.var 2)) (.add (.mul (.var 3) (.var 3)) (.const 0)))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]
      push_cast; iring

/-- **Rung `N = 4` at mesh 1**: `Σ_{i,j<4} c_i c_j qM |i − j| ≥ ε·Σ c_i²` (`ε = 3/100000`), unconditionally. -/
theorem mesh_psd4 (c0 c1 c2 c3 : R) : R.Le (R.ofQ m4e * innerC [c0, c1, c2, c3] [c0, c1, c2, c3]) (qfC (meshT 4) [c0, c1, c2, c3] [c0, c1, c2, c3]) := by
  have h := mesh4_shift c0 c1 c2 c3
  rw [mesh4_T]
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (mesh4_qf c0 c1 c2 c3)))
  generalize qfC mesh4S [c0, c1, c2, c3] [c0, c1, c2, c3] = X at h
  generalize R.ofQ m4e * innerC [c0, c1, c2, c3] [c0, c1, c2, c3] = Y
  exact R.le_trans (R.le_of_eqv (RE.eqv [Y] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrc))
    (R.add_le_add h (R.le_refl _))

/-- `mesh_psd4` for a list of length 4. -/
theorem mesh_psd4_list (c : List R) (hc : c.length = 4) : R.Le (R.ofQ m4e * innerC c c) (qfC (meshT 4) c c) := by
  match c, hc with
  | [c0, c1, c2, c3], _ => exact mesh_psd4 c0 c1 c2 c3

end Cx

end TDLean.Constructive
