/-
  TDLean.Constructive.CxEFLocal -- **EF1: residue sums over rational points**.

  The first step toward the explicit formula with zeros as data. For `F` holomorphic on a rectangle `r₀ ⊇ r`
  (`Cx.HoloR`) and lists of rational points, each inside `r` or outside `r` with a margin `1/(E+1)`
  (`Cx.InM`, `Cx.OutM`):

    **`∮_{∂r} F(z)·Σ_i 1/(z − q_i) dz = 2πi Σ_{q_i inside} F(q_i)`** (`Cx.rint_res`),

  with `Σ_i 1/(z − q_i)` the kernel sum `Cx.kSum` (equal to it on `∂r`). Inside points by the Cauchy integral
  formula (`Cx.cif_pt`), outside points by Cauchy's theorem for `F/(z − q)` (`Cx.cauchy_pt`). Later waves take the
  `q_i` to be rational approximations of the roots of a polynomial model of `ζ`, so that `−ζ′/ζ` integrates to a
  sum over model roots.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiX

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `q` lies inside `r` with margin `1/(E+1)`. -/
structure InM (r : Rct) (E : Nat) (q : Q × Q) : Prop where
  x1 : Q.Lt r.x1 (q.1 + -invSucc E)
  x2 : Q.Lt (q.1 + invSucc E) r.x2
  y1 : Q.Lt r.y1 (q.2 + -invSucc E)
  y2 : Q.Lt (q.2 + invSucc E) r.y2

/-- `q` lies outside `r` with margin `1/(E+1)`. -/
def OutM (r : Rct) (E : Nat) (q : Q × Q) : Prop :=
  Q.Le (q.1 + invSucc E) r.x1 ∨ Q.Le r.x2 (q.1 + -invSucc E) ∨ Q.Le (q.2 + invSucc E) r.y1 ∨
    Q.Le r.y2 (q.2 + -invSucc E)

/-- `|q| ≤ C` in both coordinates. -/
structure QBd (C : Nat) (q : Q × Q) : Prop where
  x : Q.Le (Q.abs q.1) (mq C)
  y : Q.Le (Q.abs q.2) (mq C)

theorem far_of_out {r : Rct} {E : Nat} {q : Q × Q} (h : OutM r E q) {z : Cx} (hz : r.In z) :
    Far q.1 q.2 E z := by
  rcases h with h | h | h | h
  · exact Or.inl (farLo h hz.1.1)
  · exact Or.inl (farHi h hz.1.2)
  · exact Or.inr (farLo h hz.2.1)
  · exact Or.inr (farHi h hz.2.2)

/-- A rectangle point lies in a box around `p` with `|p| ≤ C`. -/
theorem in_pboxC {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z) {px py : Q} {C : Nat}
    (hpx : Q.Le (Q.abs px) (mq C)) (hpy : Q.Le (Q.abs py) (mq C)) : PBox px py (M + C) z :=
  ⟨R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (in_re_abs hM hz)
      (abs_negq_le hpx)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq M)) (.const (mq C)))
        (e2 := .const (mq (M + C))) fun v => by qr2))),
   R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (in_im_abs hM hz)
      (abs_negq_le hpy)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq M)) (.const (mq C)))
        (e2 := .const (mq (M + C))) fun v => by qr2)))⟩

/-! ### Sums over points -/

/-- **`Σ_i 1/(z − q_i)`**, as the kernels `kern q_i m`. -/
def kSum (m : Nat) : List (Q × Q) → Cx → Cx
  | [], _ => ofR (R.ofQ 0)
  | q :: qs, z => kern q.1 q.2 m z + kSum m qs z

/-- `Σ_i F(q_i)`. -/
def fSum (F : Cx → Cx) : List (Q × Q) → Cx
  | [] => ofR (R.ofQ 0)
  | q :: qs => F (ctr q.1 q.2) + fSum F qs

theorem mdist_alg (a b c : Cx) : Eqv (a * (b + c)) (a * b + a * c) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im]
    (e1 := .add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3) (.var 5)))))
    (e2 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) fun v => by qr2,
   RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im]
    (e1 := .add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4))))
    (e2 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
      (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) fun v => by qr2⟩

theorem mulz_alg (a : Cx) : Eqv (a * ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [a.re, a.im] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0))))
    (e2 := .const 0) fun v => by qr2,
   RE.eqv [a.re, a.im] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0)))
    (e2 := .const 0) fun v => by qr2⟩

theorem kSum_ucs {r : Rct} {M C : Nat} (hM : r.Bd M) (m : Nat) :
    ∀ qs : List (Q × Q), (∀ q ∈ qs, QBd C q) →
      ∃ ω B, UCS r.In (kSum m qs) ω ∧ ∀ z, r.In z → R.Le (norm (kSum m qs z)) (R.ofQ (mq B))
  | [], _ => ⟨_, 0, ucs_const _ _, fun _ _ => zero_le_mq0⟩
  | q :: qs, h => by
    obtain ⟨ω, B, hu, hb⟩ := kSum_ucs hM m qs fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    have hq := h q List.mem_cons_self
    have hbox : ∀ z, r.In z → PBox q.1 q.2 (M + C) z := fun z hz => in_pboxC hM hz hq.x hq.y
    exact ⟨_, _, ucs_add ((kern_ucs q.1 q.2 m (M + C)).mono hbox) hu,
      fun z hz => bd_add (kern_bd_box (hbox z hz)) (hb z hz)⟩

/-! ### One point -/

section
variable {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F') {M : Nat} (hM1 : 1 ≤ M) (r : Rct)
  (sub : ∀ z, r.In z → r0.In z) (hM : r.Bd M)

include H hM1 sub in
/-- **An inside point**: `∮_{∂r} F/(z − q) = 2πi F(q)`. -/
theorem cif_pt {C E : Nat} {q : Q × Q} (hq : QBd C q) (hin : InM r E q) {ωH : Nat → Nat}
    (hH : UCS r.In (fun z => F z * kern q.1 q.2 (E + 1) z) ωH) :
    Eqv (rint (fun z => F z * kern q.1 q.2 (E + 1) z) r hH hM) (c2pi * F (ctr q.1 q.2)) :=
  rect_cif H.eF H.uF H.der H.bF (fun z hz => H.bF' z hz) hM1 hq.x hq.y r sub hM
    (fun z hz => in_pboxC hM hz hq.x hq.y) hin.x1 hin.x2 hin.y1 hin.y2 hH

include H hM1 sub in
/-- **An outside point**: `∮_{∂r} F/(z − q) = 0`. -/
theorem cauchy_pt {E : Nat} {q : Q × Q} (hout : OutM r E q) {ωH : Nat → Nat}
    (hH : UCS r.In (fun z => F z * kern q.1 q.2 (E + 1) z) ωH) :
    Eqv (rint (fun z => F z * kern q.1 q.2 (E + 1) z) r hH hM) (ofR (R.ofQ 0)) := by
  have hB : ∀ z, r.In z → R.Le (norm z) (R.ofQ (mq (M + M))) := fun z hz => in_ball hM hz
  have hF0 : HoloOn r0.In (fun z _ => F z) :=
    ⟨fun z _ => F' z, H.ωd, H.B, H.B', H.der, H.bF, fun z hz => H.bF' z hz⟩
  have hF1 := holo_mono (D := r0.In) (F := fun z _ => F z) sub hF0
  have h0 : HoloOn r.In (fun z hz => inv (z + -ctr q.1 q.2) ⟨E, far_norm (far_of_out hout hz)⟩) :=
    holo_inv (F := fun z _ => z + -ctr q.1 q.2) (holo_add (holo_id hB) (holo_const _ (norm_le_cxM _)))
      (fun z hz => far_norm (far_of_out hout hz))
  have hk := holo_congr (holo_mul hF1 h0) (F' := fun z _ => F z * kern q.1 q.2 (E + 1) z) fun z hz =>
    mul_respects (eqv_refl _) (eqv_symm (kern_eq_inv (far_dsq (Nat.le_refl E) (far_of_out hout hz)) _))
  obtain ⟨G, ωd, B, B', hd, _, hb'⟩ := hk
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a * kern q.1 q.2 (E + 1) a) (F b * kern q.1 q.2 (E + 1) b) :=
    fun h => mul_respects (H.eF h) (kern_respects _ _ _ h)
  have hDe : ∀ {a b : Cx}, Eqv a b → r.In a → r.In b := fun h ha => Rct.In_respects h ha
  have hF := ucs_of_deriv hDe hFe hd hb'
  have e := rect_cauchy hFe hF hd hM1 r (fun _ h => h) hM
  exact eqv_trans (rint_congr hH (hF.mono fun _ h => h) hM hM fun z _ => eqv_refl _) e

/-! ### Lists of points -/

include H hM1 sub in
theorem rint_kSum_in {C E : Nat} : ∀ (qs : List (Q × Q)), (∀ q ∈ qs, QBd C q ∧ InM r E q) →
    ∀ {ω : Nat → Nat} (hH : UCS r.In (fun z => F z * kSum (E + 1) qs z) ω),
      Eqv (rint (fun z => F z * kSum (E + 1) qs z) r hH hM) (c2pi * fSum F qs)
  | [], _, _, hH => by
    have h0 := ucs_const r.In (ofR (R.ofQ 0))
    exact eqv_trans (rint_congr hH h0 hM hM fun z _ => mulz_alg (F z))
      (eqv_trans (rint_zero h0 hM) (eqv_symm (mulz_alg c2pi)))
  | q :: qs, h, _, hH => by
    have hq := h q List.mem_cons_self
    have ht : ∀ q' ∈ qs, QBd C q' ∧ InM r E q' := fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    obtain ⟨ωk, Bk, hku, hkb⟩ := kSum_ucs hM (E + 1) qs fun q' hq' => (ht q' hq').1
    have hbox : ∀ z, r.In z → PBox q.1 q.2 (M + C) z := fun z hz => in_pboxC hM hz hq.1.x hq.1.y
    have u1 : UCS r.In (fun z => F z * kern q.1 q.2 (E + 1) z) _ :=
      ucs_mul (H.uF.mono sub) ((kern_ucs q.1 q.2 (E + 1) (M + C)).mono hbox) (fun z hz => H.bF z (sub z hz))
        (fun z hz => kern_bd_box (hbox z hz))
    have u2 : UCS r.In (fun z => F z * kSum (E + 1) qs z) _ :=
      ucs_mul (H.uF.mono sub) hku (fun z hz => H.bF z (sub z hz)) hkb
    have u12 := ucs_add u1 u2
    have e1 := rint_congr hH u12 hM hM fun z _ => mdist_alg (F z) (kern q.1 q.2 (E + 1) z) (kSum (E + 1) qs z)
    exact eqv_trans e1 (eqv_trans (rint_add u1 u2 u12 hM) (eqv_trans (add_respects (cif_pt H hM1 r sub hM hq.1 hq.2 u1)
      (rint_kSum_in qs ht u2)) (eqv_symm (mdist_alg c2pi _ _))))

include H hM1 sub in
theorem rint_kSum_out {C E : Nat} : ∀ (qs : List (Q × Q)), (∀ q ∈ qs, QBd C q ∧ OutM r E q) →
    ∀ {ω : Nat → Nat} (hH : UCS r.In (fun z => F z * kSum (E + 1) qs z) ω),
      Eqv (rint (fun z => F z * kSum (E + 1) qs z) r hH hM) (ofR (R.ofQ 0))
  | [], _, _, hH => by
    have h0 := ucs_const r.In (ofR (R.ofQ 0))
    exact eqv_trans (rint_congr hH h0 hM hM fun z _ => mulz_alg (F z)) (rint_zero h0 hM)
  | q :: qs, h, _, hH => by
    have hq := h q List.mem_cons_self
    have ht : ∀ q' ∈ qs, QBd C q' ∧ OutM r E q' := fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    obtain ⟨ωk, Bk, hku, hkb⟩ := kSum_ucs hM (E + 1) qs fun q' hq' => (ht q' hq').1
    have hbox : ∀ z, r.In z → PBox q.1 q.2 (M + C) z := fun z hz => in_pboxC hM hz hq.1.x hq.1.y
    have u1 : UCS r.In (fun z => F z * kern q.1 q.2 (E + 1) z) _ :=
      ucs_mul (H.uF.mono sub) ((kern_ucs q.1 q.2 (E + 1) (M + C)).mono hbox) (fun z hz => H.bF z (sub z hz))
        (fun z hz => kern_bd_box (hbox z hz))
    have u2 : UCS r.In (fun z => F z * kSum (E + 1) qs z) _ :=
      ucs_mul (H.uF.mono sub) hku (fun z hz => H.bF z (sub z hz)) hkb
    have u12 := ucs_add u1 u2
    have e1 := rint_congr hH u12 hM hM fun z _ => mdist_alg (F z) (kern q.1 q.2 (E + 1) z) (kSum (E + 1) qs z)
    exact eqv_trans e1 (eqv_trans (rint_add u1 u2 u12 hM) (eqv_trans (add_respects (cauchy_pt H hM1 r sub hM hq.2 u1)
      (rint_kSum_out qs ht u2)) (addz_alg _)))

include H hM1 sub in
/-- **The residue sum**: `∮_{∂r} F·(Σ_{inside} + Σ_{outside}) 1/(z − q) = 2πi Σ_{inside} F(q)`. -/
theorem rint_res {C E : Nat} (qi qo : List (Q × Q)) (hi : ∀ q ∈ qi, QBd C q ∧ InM r E q)
    (ho : ∀ q ∈ qo, QBd C q ∧ OutM r E q) {ω : Nat → Nat}
    (hH : UCS r.In (fun z => F z * (kSum (E + 1) qi z + kSum (E + 1) qo z)) ω) :
    Eqv (rint (fun z => F z * (kSum (E + 1) qi z + kSum (E + 1) qo z)) r hH hM) (c2pi * fSum F qi) := by
  obtain ⟨ωi, Bi, hiu, hib⟩ := kSum_ucs hM (E + 1) qi fun q hq => (hi q hq).1
  obtain ⟨ωo, Bo, hou, hob⟩ := kSum_ucs hM (E + 1) qo fun q hq => (ho q hq).1
  have u1 : UCS r.In (fun z => F z * kSum (E + 1) qi z) _ :=
    ucs_mul (H.uF.mono sub) hiu (fun z hz => H.bF z (sub z hz)) hib
  have u2 : UCS r.In (fun z => F z * kSum (E + 1) qo z) _ :=
    ucs_mul (H.uF.mono sub) hou (fun z hz => H.bF z (sub z hz)) hob
  have u12 := ucs_add u1 u2
  have e1 := rint_congr hH u12 hM hM fun z _ => mdist_alg (F z) (kSum (E + 1) qi z) (kSum (E + 1) qo z)
  exact eqv_trans e1 (eqv_trans (rint_add u1 u2 u12 hM) (eqv_trans (add_respects
    (rint_kSum_in H hM1 r sub hM qi hi u1) (rint_kSum_out H hM1 r sub hM qo ho u2)) (addz_alg _)))

end

end Cx

end TDLean.Constructive
