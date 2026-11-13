import TDLean.Constructive.CxLineCount
import TDLean.Constructive.CxHardyGrid

/-!
# Wave 783: a list as long as the count is the complete list

`Cx.wind_ge` bounds the number of located zeros of a holomorphic function `F` in a rectangle by the winding
count `N`. This module treats the case of equality: `N` located zeros, pairwise apart, and the winding count `N`.
Then the list is complete, with no further hypothesis:

* `Cx.no_extra`: no zero of `F` in the rectangle is apart from all the listed zeros;
* `Cx.zero_listed`: every zero of `F` in the rectangle **is** one of the listed zeros (equal as complex numbers);
* `Cx.simple_unif`, `Cx.simple_all`: one positive rational `q` with `‖F′(w)‖ ≥ q` at every zero `w` of `F` in the
  rectangle, so every zero is simple.

The second point removes a decision from `Cx.rh_upto_51`-style proofs: those proofs show `Re w = ¼` for a zero `w`
by an argument special to the critical line; here the zero is identified with a listed point, so every property
of the listed points that respects equality passes to all the zeros in the rectangle. It needs a finite search
through the list with the approximate dichotomy `Cx.R.dichQ` for real numbers (no decision of equality of reals).

For a line function (`Cx.LineFn`, `Cx.CData`) with a certified sign sample whose number of sign changes equals the
count (`deficit 0`):

* `Cx.LSample.full_listed`: every zero of `F` in the rectangle is `¼ + iγ/2` for a real zero `γ` of the line
  function;
* `Cx.LSample.full_online`: every zero of `F` in the rectangle has `Re w = ¼`;
* `Cx.LSample.full_simple`: every zero of `F` in the rectangle is simple, with one explicit bound.

All statements are about a fixed rectangle with a known count. They are tools; they say nothing about other
rectangles.
-/

namespace TDLean.Constructive

open Q

open TDLean.PureReal (Sg SV.V SV.cnt)

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Cx

/-! ## A table with one more point -/

/-- The table `zs` with the point `p` placed at index `n`. -/
def zsExt {r : Rct} {M : Nat} (n : Nat) (zs : Nat → ZPt r M) (p : ZPt r M) (i : Nat) : ZPt r M :=
  if i = n then p else zs i

theorem zsExt_last {r : Rct} {M : Nat} (n : Nat) (zs : Nat → ZPt r M) (p : ZPt r M) : zsExt n zs p n = p := by
  simp [zsExt]

theorem zsExt_lt {r : Rct} {M : Nat} (n : Nat) (zs : Nat → ZPt r M) (p : ZPt r M) {i : Nat} (h : i < n) :
    zsExt n zs p i = zs i := by simp [zsExt, Nat.ne_of_lt h]

/-- `3/(4k+4) ≤ 1/(k+1)`. -/
theorem cf_three (k : Nat) : Q.Le (invSucc (4 * k + 3) + invSucc (4 * k + 3) + invSucc (4 * k + 3)) (invSucc k) :=
  Q.le_trans (Q.add_le_add (Q.le_of_eqv (q_two_quarter k)) (Q.le_refl _))
    (Q.le_trans (Q.le_of_eqv (Q.add_comm _ _)) (q_rou k))

/-- A finite search: if each index below `n` satisfies `P₁` or `P₂`, some index satisfies `P₁` or all satisfy
`P₂` (induction on `n`; no axiom). -/
theorem fin_search {P₁ P₂ : Nat → Prop} : ∀ n : Nat, (∀ j, j < n → P₁ j ∨ P₂ j) →
    (∃ j, j < n ∧ P₁ j) ∨ (∀ j, j < n → P₂ j)
  | 0, _ => Or.inr fun j hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, h => by
    rcases fin_search n (fun j hj => h j (Nat.lt_succ_of_lt hj)) with ⟨j, hj, hP⟩ | hall
    · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, hP⟩
    · rcases h n (Nat.lt_succ_self n) with hP | hQ
      · exact Or.inl ⟨n, Nat.lt_succ_self n, hP⟩
      · refine Or.inr fun j hj => ?_
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · exact hall j hlt
        · rw [heq]; exact hQ

/-! ## The complete list -/

/-- **No zero apart from a full list.** `n` located zeros of `F` in the rectangle, pairwise `1/(A+1)` apart, and
winding count `n`: a zero `w` of `F` in the rectangle cannot be `1/(A′+1)` away from every listed zero. (With
`w` the list would have `n + 1` separated zeros, and `Cx.wind_ge` would give a count of at least `n + 1`.) -/
theorem no_extra {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat} (n : Nat)
    {F F' : Cx → Cx} (hF : HoloR r F F') (hB : ∀ H : Nat, HoloR (bigSq x0 y0 H) F F')
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r F c)
    (hcount : Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n))))
    {w : Cx} (hw : r.In w) (h0 : Eqv (F w) (ofR (R.ofQ 0))) {A' : Nat}
    (hfar : ∀ j, j < n → R.Le (R.ofQ (invSucc A')) (norm (w + -(zs j).z))) : False := by
  have hmar := margin_sides hF hlow hw h0
  have h0s' : ∀ i, i < n + 1 → Eqv (F (zsExt n zs (ZPt.ofMargin hM hw hmar) i).z) (ofR (R.ofQ 0)) := by
    intro i hi
    by_cases h : i = n
    · rw [h, zsExt_last]; exact h0
    · have hlt : i < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) h
      rw [zsExt_lt _ _ _ hlt]; exact h0s i hlt
  have hap' : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j →
      R.Le (R.ofQ (invSucc (A' + A))) (norm ((zsExt n zs (ZPt.ofMargin hM hw hmar) i).z +
        -(zsExt n zs (ZPt.ofMargin hM hw hmar) j).z)) := by
    intro i j hi hj hij
    by_cases h1 : i = n
    · have hlt : j < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun h => hij (h1.trans h.symm))
      rw [h1, zsExt_last, zsExt_lt _ _ _ hlt]
      exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (hfar j hlt)
    · have hlti : i < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) h1
      by_cases h2 : j = n
      · rw [h2, zsExt_last, zsExt_lt _ _ _ hlti]
        exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
          (R.le_of_le_of_eqv (hfar i hlti) (norm_sub_comm _ _))
      · have hltj : j < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) h2
        rw [zsExt_lt _ _ _ hlti, zsExt_lt _ _ _ hltj]
        exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) (hap i j hlti hltj hij)
  obtain ⟨m, hm, hwind⟩ := wind_ge hM hM1 hin (n + 1) hF (hB _) _ h0s' hap' hlow
  have e : Eqv (c2pi * ofR (R.ofQ (ofInt (m : Int)))) (c2pi * ofR (R.ofQ (ofInt (n : Int)))) :=
    eqv_trans (eqv_symm hwind) hcount
  have hmn : (m : Int) = (n : Int) := int_close (R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans
    (add_respects e (eqv_refl _)) (sub_self_zero _)))) (R.ofQ_le (by decide)))
  have hmn' : m = n := Int.ofNat.inj hmn
  exact Nat.not_succ_le_self n (hmn' ▸ hm)

/-- **A zero is near a listed zero.** For every `k`, a zero `w` of `F` in the rectangle is within `1/(k+1)` of
one of the listed zeros. The index is found by a finite search with the approximate dichotomy `Cx.R.dichQ`. -/
theorem zero_near {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat} (n : Nat)
    {F F' : Cx → Cx} (hF : HoloR r F F') (hB : ∀ H : Nat, HoloR (bigSq x0 y0 H) F F')
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r F c)
    (hcount : Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n))))
    {w : Cx} (hw : r.In w) (h0 : Eqv (F w) (ofR (R.ofQ 0))) (k : Nat) :
    ∃ j, j < n ∧ R.Le (norm (w + -(zs j).z)) (R.ofQ (invSucc k)) := by
  have hd : ∀ j, j < n → R.Le (norm (w + -(zs j).z)) (R.ofQ (invSucc k)) ∨
      R.Le (R.ofQ (invSucc (4 * k + 3))) (norm (w + -(zs j).z)) := by
    intro j _
    rcases R.dichQ (norm (w + -(zs j).z)) (invSucc (4 * k + 3)) (4 * k + 3) with h | h
    · exact Or.inl (R.le_trans h (R.ofQ_le (cf_three k)))
    · exact Or.inr h
  rcases fin_search n hd with ⟨j, hj, hP⟩ | hall
  · exact ⟨j, hj, hP⟩
  · exact (no_extra hM hM1 hin n hF hB zs h0s hap hlow hcount hw h0 hall).elim

/-- **Every zero is a listed zero.** `n` located zeros of `F` in the rectangle, pairwise apart, and winding count
`n`: every zero `w` of `F` in the rectangle is equal to one of the listed zeros. -/
theorem zero_listed {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat} (n : Nat)
    {F F' : Cx → Cx} (hF : HoloR r F F') (hB : ∀ H : Nat, HoloR (bigSq x0 y0 H) F F')
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r F c)
    (hcount : Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n))))
    {w : Cx} (hw : r.In w) (h0 : Eqv (F w) (ofR (R.ofQ 0))) : ∃ j, j < n ∧ Eqv w (zs j).z := by
  obtain ⟨j0, hj0, hn0⟩ := zero_near hM hM1 hin n hF hB zs h0s hap hlow hcount hw h0 (4 * A + 3)
  refine ⟨j0, hj0, eqv_of_norm_sub (R.le_of_le_add_small (c := 1) (Y := R.ofQ 0) fun k => ?_)⟩
  obtain ⟨j, hj, hnj⟩ := zero_near hM hM1 hin n hF hB zs h0s hap hlow hcount hw h0 (k + (4 * A + 3))
  have hjj : j = j0 := by
    by_cases hjj : j = j0
    · exact hjj
    · exfalso
      have h1 := hap j j0 hj hj0 hjj
      have h2 : R.Le (norm ((zs j).z + -(zs j0).z)) (norm ((zs j).z + -w) + norm (w + -(zs j0).z)) :=
        norm_tri3 _ _ _
      have h3 : R.Le (norm ((zs j).z + -w)) (R.ofQ (invSucc (4 * A + 3))) :=
        R.le_trans (R.le_of_eqv (norm_sub_comm _ _))
          (R.le_trans hnj (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
      have h4 : R.Le (R.ofQ (invSucc A)) (R.ofQ (invSucc (2 * A + 1))) :=
        R.le_trans h1 (R.le_trans h2 (R.le_trans (R.add_le_add h3 hn0)
          (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (q_two_quarter A))))))
      exact inv_not_le A (R.ofQ_le_reflect h4)
  rw [hjj] at hnj
  exact R.le_of_le_of_eqv (R.le_trans hnj (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
    (R.eqv_trans (R.ofQ_eqv (q_small_one k)) (R.eqv_symm R.ofQ_add))

/-- **Simple zeros, one bound for the whole list** (`Cx.simple_of_count` with the bound outside the quantifier):
`‖F′(zⱼ)‖ ≥ q` for every listed zero, `q` a positive rational that does not depend on `j`. -/
theorem simple_unif {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat} (n : Nat)
    {F F' : Cx → Cx} (hF : HoloR r F F') (hB : ∀ H : Nat, HoloR (bigSq x0 y0 H) F F')
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r F c)
    (hcount : Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    ∃ q : Q, Q.Lt 0 q ∧ ∀ j, j < n → R.Le (R.ofQ q) (norm (F' (zs j).z)) := by
  obtain ⟨H, H', hH, hHB, cH, hlowH, _, derH, windH⟩ := quot_ge hM hM1 hin (A := A) 1 n hF (hB _) zs h0s hap hlow
  have hw0 : Eqv (windI hH (2 * (2 * cH + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq 0))) :=
    eqv_trans (cancel_add_alg (c2pi * ofR (R.ofQ (mq n))) _) (eqv_trans (add_respects (eqv_trans (eqv_symm windH) hcount) (eqv_refl _))
      (eqv_trans (sub_self_zero _) (eqv_symm c2pi_mq0)))
  refine ⟨invSucc 1 * Constructive.qpw (invSucc (2 * A + 1)) n * invSucc (2 * (2 * cH + 1) + 1),
    Q.lt_zero_mul (Q.lt_zero_mul (invSucc_posQ 1) (qpw_posW (invSucc_posQ _) n)) (invSucc_posQ _), fun j hj => ?_⟩
  have hHj := low_inside hM hM1 hin hH hHB hlowH hw0 (zs j)
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulW _ _))) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg 1) (qpw_nonneg' (invSucc_nonneg _) n))) hHj) (derH j hj))

/-- **Every zero in the rectangle is simple, with one bound.** `n` located zeros of `F`, pairwise apart, and
winding count `n`: there is a positive rational `q` with `‖F′(w)‖ ≥ q` at every zero `w` of `F` in the
rectangle. -/
theorem simple_all {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat} (n : Nat)
    {F F' : Cx → Cx} (hF : HoloR r F F') (hB : ∀ H : Nat, HoloR (bigSq x0 y0 H) F F')
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r F c)
    (hcount : Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    ∃ q : Q, Q.Lt 0 q ∧ ∀ w, r.In w → Eqv (F w) (ofR (R.ofQ 0)) → R.Le (R.ofQ q) (norm (F' w)) := by
  obtain ⟨q, hq, hall⟩ := simple_unif hM hM1 hin n hF hB zs h0s hap hlow hcount
  refine ⟨q, hq, fun w hw h0 => ?_⟩
  obtain ⟨j, hj, e⟩ := zero_listed hM hM1 hin n hF hB zs h0s hap hlow hcount hw h0
  exact R.le_of_le_of_eqv (hall j hj) (norm_respects (hF.eF' (eqv_symm e)))

/-- **A property of the listed zeros that respects equality holds at every zero in the rectangle.** -/
theorem zero_prop {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat} (n : Nat)
    {F F' : Cx → Cx} (hF : HoloR r F F') (hB : ∀ H : Nat, HoloR (bigSq x0 y0 H) F F')
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r F c)
    (hcount : Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n))))
    (P : Cx → Prop) (hP : ∀ {a b : Cx}, Eqv a b → P a → P b) (hl : ∀ j, j < n → P (zs j).z)
    {w : Cx} (hw : r.In w) (h0 : Eqv (F w) (ofR (R.ofQ 0))) : P w := by
  obtain ⟨j, hj, e⟩ := zero_listed hM hM1 hin n hF hB zs h0s hap hlow hcount hw h0
  exact hP (eqv_symm e) (hl j hj)

/-! ## Line functions: a sample with deficit `0` -/

namespace LList

variable {F F' : Cx → Cx} {f : R → R} {r : Rct} (L : LineFn F F' f)

/-- **A full list of sign changes carries every zero.** With `N` sign changes of the line function, `N` the
count of the rectangle, every zero of `F` in the rectangle is the point `¼ + iγ/2` of one of the sign changes. -/
theorem full_listed (st : LStart f) (D : CData L.E r) (S : LList f r D.N) {w : Cx} (hw : r.In w)
    (h0 : Eqv (F w) (ofR (R.ofQ 0))) : ∃ i, ∃ hi : i < D.N, Eqv w (wLine ((S.s i hi).γ L st)) := by
  have hmar := margin_sides (L.E.holo D.hM) D.hlow hw h0
  have zs0 : Nat → ZPt r D.M := fun _ => ZPt.ofMargin D.hM hw hmar
  obtain ⟨j, hj, e⟩ := zero_listed D.hM D.hM1 D.hin D.N (L.E.holo D.hM)
    (fun H => L.E.holo (bigSq_bd D.hx0 D.hy0 H)) (S.pts L st D.hM D.hx1 D.hx2 zs0)
    (S.pts_zero L st D.hM D.hx1 D.hx2 zs0) (S.pts_apart L st D.hM D.hx1 D.hx2 zs0) D.hlow D.hcount hw h0
  rw [S.pts_z L st D.hM D.hx1 D.hx2 zs0 hj] at e
  exact ⟨j, hj, e⟩

/-- Simple zeros from a list of `n` sign changes when the count is `n` (the two cases build the default entry of
the table). -/
theorem full_simple_aux (st : LStart f) (D : CData L.E r) : ∀ {n : Nat} (_ : LList f r n) (_ : D.N = n),
    ∃ q : Q, Q.Lt 0 q ∧ ∀ w, r.In w → Eqv (F w) (ofR (R.ofQ 0)) → R.Le (R.ofQ q) (norm (F' w))
  | 0, _, hn => ⟨1, by decide, fun w hw h0 => by
      have hmar := margin_sides (L.E.holo D.hM) D.hlow hw h0
      obtain ⟨j, hj, _⟩ := zero_listed D.hM D.hM1 D.hin (A := 0) 0 (L.E.holo D.hM)
        (fun H => L.E.holo (bigSq_bd D.hx0 D.hy0 H)) (fun _ => ZPt.ofMargin D.hM hw hmar)
        (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun i j hi _ _ => absurd hi (Nat.not_lt_zero i)) D.hlow
        (hn ▸ D.hcount) hw h0
      exact absurd hj (Nat.not_lt_zero j)⟩
  | k + 1, S, hn => by
      have zs0 : Nat → ZPt r D.M := fun _ => (S.s 0 (Nat.succ_pos k)).zpt L st D.hM D.hx1 D.hx2
      exact simple_all D.hM D.hM1 D.hin (k + 1) (L.E.holo D.hM) (fun H => L.E.holo (bigSq_bd D.hx0 D.hy0 H))
        (S.pts L st D.hM D.hx1 D.hx2 zs0) (S.pts_zero L st D.hM D.hx1 D.hx2 zs0)
        (S.pts_apart L st D.hM D.hx1 D.hx2 zs0) D.hlow (hn ▸ D.hcount)

end LList

namespace LSample

variable {F F' : Cx → Cx} {f : R → R} {r : Rct} (L : LineFn F F' f)

/-- **Deficit `0` locates every zero.** A certified sign sample of the line function whose number of sign changes
equals the count `N` of the rectangle: every zero `w` of `F` in the rectangle is `¼ + iγ/2` for a real `γ` with
`f(γ) = 0`. -/
theorem full_listed (st : LStart f) (D : CData L.E r) (S : LSample f r) (hV : SV.V S.signs = D.N) {w : Cx} (hw : r.In w)
    (h0 : Eqv (F w) (ofR (R.ofQ 0))) : ∃ γ : R, R.Eqv (f γ) (R.ofQ 0) ∧ Eqv w (wLine γ) := by
  obtain ⟨i, hi, e⟩ := LList.full_listed L st D (hV ▸ S.llist L) hw h0
  exact ⟨_, LChg.f0 L st _, e⟩

/-- **Deficit `0` puts every zero on the line**: `Re w = ¼` for every zero `w` of `F` in the rectangle. -/
theorem full_online (st : LStart f) (D : CData L.E r) (S : LSample f r) (hV : SV.V S.signs = D.N) {w : Cx} (hw : r.In w)
    (h0 : Eqv (F w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ (invSucc 3)) := by
  obtain ⟨γ, _, e⟩ := full_listed L st D S hV hw h0
  exact e.1

/-- **Deficit `0` makes every zero simple**: one positive rational `q` with `‖F′(w)‖ ≥ q` at every zero `w` of
`F` in the rectangle. -/
theorem full_simple (st : LStart f) (D : CData L.E r) (S : LSample f r) (hV : SV.V S.signs = D.N) :
    ∃ q : Q, Q.Lt 0 q ∧ ∀ w, r.In w → Eqv (F w) (ofR (R.ofQ 0)) → R.Le (R.ofQ q) (norm (F' w)) :=
  LList.full_simple_aux L st D (S.llist L) hV.symm

end LSample

end Cx

end TDLean.Constructive
