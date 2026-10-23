/-
  TDLean.Constructive.CxEFBox -- **EF3: the residue formula on a box, roots as data**.

  Let `F` be holomorphic on `r₀ ⊇ r`, `zs` a list of points (the roots of a polynomial model), each read at
  precision `n` (`Cx.rqa`) and separated from `∂r`: its reading is inside or outside `r` with margin `1/(E+1)`.
  Sort the readings with the decidable test `Cx.inB`. If `L` agrees with `Σⱼ 1/(x − zⱼ)` (`Cx.wsumL`) to within
  `ε` on `∂r`, then

    **`‖∮_{∂r} F·L − 2πi Σ_{readings inside} F(q)‖ ≤ 4 B (ε + deg·kL·2/(n+1)) · (|Δx| + |Δy|)`** (`Cx.box_formula`),

  `B` the bound of `F`. With `L` the logarithmic derivative of a model of `(s−1)ζ`, the residues of `F·ζ′/ζ`
  become a finite sum over data.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFRoots

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The inside test** for a rational point (decidable: rational comparisons). -/
def inB (r : Rct) (E : Nat) (q : Q × Q) : Bool :=
  decide (Q.Lt r.x1 (q.1 + -invSucc E)) && decide (Q.Lt (q.1 + invSucc E) r.x2) &&
    decide (Q.Lt r.y1 (q.2 + -invSucc E)) && decide (Q.Lt (q.2 + invSucc E) r.y2)

theorem inB_spec {r : Rct} {E : Nat} {q : Q × Q} (h : inB r E q = true) : InM r E q := by
  unfold inB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem inB_of {r : Rct} {E : Nat} {q : Q × Q} (h : InM r E q) : inB r E q = true := by
  unfold inB
  simp only [decide_eq_true h.x1, decide_eq_true h.x2, decide_eq_true h.y1, decide_eq_true h.y2, Bool.and_self]

theorem out_of_not {r : Rct} {E : Nat} {q : Q × Q} (hs : InM r E q ∨ OutM r E q) (h : (!inB r E q) = true) :
    OutM r E q := by
  rcases hs with hi | ho
  · have := inB_of hi
    rw [this] at h
    exact absurd h (by decide)
  · exact ho

/-! ### Bounds for readings -/

theorem efabs_seq_le {y : R} {C : Nat} (hy : R.Le (R.abs y) (R.ofQ (mq C))) (n : Nat) :
    Q.Le (Q.abs (y.seq n)) (mq (C + 1)) := by
  refine R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv _))) ?_)
  have e : R.Eqv (R.ofQ (y.seq n)) (y + -(y + -R.ofQ (y.seq n))) :=
    RE.eqv [y] (e1 := .const (y.seq n)) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const (y.seq n))))))
      fun v => by qr2
  refine R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.le_trans (R.abs_add_le _ _) (R.le_trans
    (R.add_le_add hy (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (abs_seq y n))) (R.le_trans
      (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_le_one n))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq C)) (.const 1)) (e2 := .const (mq (C + 1))) fun v => by qr2)))))

theorem rqa_bd {z : Cx} {C : Nat} (hz : R.Le (norm z) (R.ofQ (mq C))) (n : Nat) : QBd (C + 1) (rqa n z) :=
  ⟨efabs_seq_le (R.le_trans (abs_re_le z) hz) n, efabs_seq_le (R.le_trans (abs_im_le z) hz) n⟩

theorem pbox_diff {x w : Cx} {M C : Nat} (hx : R.Le (R.abs x.re) (R.ofQ (mq M)))
    (hxi : R.Le (R.abs x.im) (R.ofQ (mq M))) (hw : R.Le (R.abs w.re) (R.ofQ (mq C)))
    (hwi : R.Le (R.abs w.im) (R.ofQ (mq C))) : PBox 0 0 (M + C) (x + -w) := by
  have k : ∀ a b : R, R.Le (R.abs a) (R.ofQ (mq M)) → R.Le (R.abs b) (R.ofQ (mq C)) →
      R.Le (R.abs (a + -b + -R.ofQ 0)) (R.ofQ (mq (M + C))) := fun a b ha hb =>
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [a, b] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.const 0)))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qr2))) (R.le_trans (R.abs_add_le _ _)
        (R.le_trans (R.add_le_add ha (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) hb)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (mq M)) (.const (mq C))) (e2 := .const (mq (M + C))) fun v => by qr2))))
  exact ⟨k _ _ hx hw, k _ _ hxi hwi⟩

theorem ctr_abs {q : Q × Q} {C : Nat} (h : QBd C q) :
    R.Le (R.abs (ctr q.1 q.2).re) (R.ofQ (mq C)) ∧ R.Le (R.abs (ctr q.1 q.2).im) (R.ofQ (mq C)) :=
  ⟨R.abs_ofQ_le h.x, R.abs_ofQ_le h.y⟩

/-! ### Algebra -/

theorem efsplit_alg (f l k : Cx) : Eqv (f * l) (f * k + f * (l + -k)) :=
  ⟨RE.eqv [f.re, f.im, l.re, l.im, k.re, k.im]
    (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
    (e2 := .add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))
      (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))))
    fun v => by qr2,
   RE.eqv [f.re, f.im, l.re, l.im, k.re, k.im]
    (e1 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
    (e2 := .add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))
      (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))))
    fun v => by qr2⟩

theorem efdsplit_alg (l k w s : Cx) (h : Eqv s k) : Eqv (l + -k) (l + -w + (w + -s)) :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm h)))
    ⟨RE.eqv [l.re, w.re, s.re] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) fun v => by qr2,
     RE.eqv [l.im, w.im, s.im] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) fun v => by qr2⟩

theorem cancelA_alg (A B : Cx) : Eqv (A + B + -A) B :=
  ⟨RE.eqv [A.re, B.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qr2,
   RE.eqv [A.im, B.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qr2⟩

/-! ### The box formula -/

section
variable {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F') {M : Nat} (hM1 : 1 ≤ M) (r : Rct)
  (sub : ∀ z, r.In z → r0.In z) (hM : r.Bd M)

set_option maxHeartbeats 2000000 in
include H hM1 sub in
/-- **The residue formula on a box, roots as data.** -/
theorem box_formula {E n C : Nat} (zs : List Cx) (hzC : ∀ z ∈ zs, R.Le (norm z) (R.ofQ (mq C)))
    (hsep : ∀ z ∈ zs, InM r E (rqa n z) ∨ OutM r E (rqa n z))
    {L : Cx → Cx} {ωL : Nat → Nat} (hL : UCS r.In L ωL) {BL : Nat}
    (hLb : ∀ z, r.In z → R.Le (norm (L z)) (R.ofQ (mq BL)))
    {ε : R} (hε : R.Le (R.ofQ 0) ε) (hLc : OnBd r (fun x => R.Le (norm (L x + -wsumL zs (E + 1) x)) ε))
    {ω : Nat → Nat} (hH : UCS r.In (fun z => F z * L z) ω) :
    R.Le (norm (rint (fun z => F z * L z) r hH hM + -(c2pi * fSum F ((zs.map (rqa n)).filter (inB r E)))))
      (R.ofQ 4 * ((R.ofQ (mq H.B) * (ε + R.ofQ (mq zs.length * (mq (kL (E + 1) (M + (C + 1))) *
        (invSucc n + invSucc n))))) * (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1))))) := by
  have hqC : ∀ q ∈ zs.map (rqa n), QBd (C + 1) q := fun q hq => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
    exact rqa_bd (hzC z hz) n
  have hi : ∀ q ∈ (zs.map (rqa n)).filter (inB r E), QBd (C + 1) q ∧ InM r E q := fun q hq => by
    obtain ⟨hm, hb⟩ := List.mem_filter.mp hq
    exact ⟨hqC q hm, inB_spec hb⟩
  have ho : ∀ q ∈ (zs.map (rqa n)).filter (fun q => !inB r E q), QBd (C + 1) q ∧ OutM r E q := fun q hq => by
    obtain ⟨hm, hb⟩ := List.mem_filter.mp hq
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    exact ⟨hqC _ hm, out_of_not (hsep z hz) hb⟩
  obtain ⟨ωi, Bi, hiu, hib⟩ := kSum_ucs hM (E + 1) _ fun q hq => (hi q hq).1
  obtain ⟨ωo, Bo, hou, hob⟩ := kSum_ucs hM (E + 1) _ fun q hq => (ho q hq).1
  generalize hqi : (zs.map (rqa n)).filter (inB r E) = qi at hi hiu hib ⊢
  generalize hqo : (zs.map (rqa n)).filter (fun q => !inB r E q) = qo at ho hou hob
  have hK := ucs_add hiu hou
  have hKb : ∀ z, r.In z → R.Le (norm (kSum (E + 1) qi z + kSum (E + 1) qo z)) (R.ofQ (mq (Bi + Bo))) :=
    fun z hz => bd_add (hib z hz) (hob z hz)
  have hD := ucs_add hL (ucs_neg hK)
  have uFK := ucs_mul (H.uF.mono sub) hK (fun z hz => H.bF z (sub z hz)) hKb
  have uFD := ucs_mul (H.uF.mono sub) hD (fun z hz => H.bF z (sub z hz))
    (fun z hz => bd_add (hLb z hz) (bd_neg (hKb z hz)))
  have uS := ucs_add uFK uFD
  have e1 := rint_congr hH uS hM hM fun z _ => efsplit_alg (F z) (L z) (kSum (E + 1) qi z + kSum (E + 1) qo z)
  have e2 := rint_add uFK uFD uS hM
  have e3 := rint_res H hM1 r sub hM qi qo hi ho uFK
  -- the pointwise bound on the boundary
  have pt : ∀ x, r.In x → R.Le (norm (L x + -wsumL zs (E + 1) x)) ε →
      R.Le (norm (F x * (L x + -(kSum (E + 1) qi x + kSum (E + 1) qo x))))
        (R.ofQ (mq H.B) * (ε + R.ofQ (mq zs.length * (mq (kL (E + 1) (M + (C + 1))) * (invSucc n + invSucc n))))) := by
    intro x hx hxε
    have hpb : ∀ z ∈ zs, PBox 0 0 (M + (C + 1)) (x + -z) ∧ PBox 0 0 (M + (C + 1)) (x + -ctr (rqa n z).1 (rqa n z).2) :=
      fun z hz => ⟨pbox_diff (in_re_abs hM hx) (in_im_abs hM hx)
          (R.le_trans (abs_re_le z) (R.le_trans (hzC z hz) (mq_cast_le (Nat.le_succ C))))
          (R.le_trans (abs_im_le z) (R.le_trans (hzC z hz) (mq_cast_le (Nat.le_succ C)))),
        pbox_diff (in_re_abs hM hx) (in_im_abs hM hx) (ctr_abs (rqa_bd (hzC z hz) n)).1 (ctr_abs (rqa_bd (hzC z hz) n)).2⟩
    have hw := wsum_kSum (E + 1) n (M + (C + 1)) x zs hpb
    have hsplit := kSum_filter (E + 1) (inB r E) x (zs.map (rqa n))
    rw [hqi, hqo] at hsplit
    have hd : R.Le (norm (L x + -(kSum (E + 1) qi x + kSum (E + 1) qo x)))
        (ε + R.ofQ (mq zs.length * (mq (kL (E + 1) (M + (C + 1))) * (invSucc n + invSucc n)))) :=
      R.le_of_eqv_of_le (norm_respects (efdsplit_alg _ _ (wsumL zs (E + 1) x) _ hsplit))
        (R.le_trans (norm_add_le _ _) (R.add_le_add hxε hw))
    exact R.le_trans (norm_mul_le _ _) (rmul_le2 (H.bF x (sub x hx)) hd (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have hC0 : R.Le (R.ofQ 0) (R.ofQ (mq H.B) * (ε + R.ofQ (mq zs.length * (mq (kL (E + 1) (M + (C + 1))) *
      (invSucc n + invSucc n))))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.add_nonneg' hε (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
      (Q.mul_nonneg (ofInt_nonneg _) (Q.add_nonneg (invSucc_nonneg n) (invSucc_nonneg n))))))
  have hb := rint_bound_bd uFD hM hC0 fun t =>
    ⟨pt _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) (hLc t).1,
     pt _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) (hLc t).2.1,
     pt _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t) (hLc t).2.2.1,
     pt _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t) (hLc t).2.2.2⟩
  refine R.le_of_eqv_of_le (norm_respects ?_) hb
  exact eqv_trans (add_respects (eqv_trans e1 (eqv_trans e2 (add_respects e3 (eqv_refl _)))) (eqv_refl _))
    (cancelA_alg _ _)

end

end Cx

end TDLean.Constructive
