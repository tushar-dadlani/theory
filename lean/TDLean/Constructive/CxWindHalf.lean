/-
  TDLean.Constructive.CxWindHalf -- **W1402a: the winding integral from half-plane pieces, counted in quarter turns**
  (move 21, explicit formula, step E7c-ii-6).

  UNCONDITIONAL, generic. On a piece where `Re(uγ) > 0` for a fixed unit `u`, `∫ γ'/γ = log(uγ(b)) − log(uγ(a))`
  (`Cx.arg_half`, W-ArgSeg). Here the units are the four quarter turns `i^q` (`Cx.dirQ`), and:
  * **`Cx.log_quarter`**: `log(B + iA) − log(A − iB) = iπ/2` for `A, B > 0` (real parts agree, and
    `arctan(A/B) + arctan(B/A) = π/2`, `R.arctan_add_inv`); hence **`Cx.junction`**: where two consecutive pieces
    meet, `log(i^{q'} z) − log(i^q z) = i(π/2)·d` exactly, `d ∈ {0, ±1}` the quarter step from `q` to `q'`
    (`Cx.qstep`);
  * a side split into half-plane pieces (`Cx.SideOK`: breakpoints, quarter-turn directions, `LD` on every rational
    point of every piece) gives **`Cx.side_half`**: `∫ₐᵇ γ'/γ = log(i^{q_last} γ(b)) − log(i^{q₀} γ(a)) − i(π/2)·D`,
    `D` the sum of the quarter steps along the side (`Cx.dsumQ`). No argument is evaluated: only the directions
    and the exact junction identity enter, so the winding number of a closed contour is a count of quarter turns.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxArgSeg
import TDLean.Constructive.CxStirTel
import TDLean.Constructive.LogAgree
import TDLean.Constructive.CxPolyQ
import TDLean.Constructive.CxCE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The quarter-turn junction -/

/-- `i · (A − iB) = B + iA`: the logarithms differ by `iπ/2` when `A, B > 0`. -/
theorem log_quarter (A B : R) (hA : R.PosBound A) (hB : R.PosBound B) :
    Eqv (Cx.log ⟨B, A⟩ hB + -Cx.log ⟨A, -B⟩ hA) ⟨R.ofQ 0, R.piHalf⟩ := by
  constructor
  · show R.Eqv (R.ofQ qhalf * R.log (B * B + A * A) _ + -(R.ofQ qhalf * R.log (A * A + -B * -B) _)) (R.ofQ 0)
    have eL : R.Eqv (R.log (A * A + -B * -B) ((show R.PosBound (⟨A, -B⟩ : Cx).re from hA).sumSq (-B)))
        (R.log (B * B + A * A) ((show R.PosBound (⟨B, A⟩ : Cx).re from hB).sumSq A)) :=
      R.log_respects _ _ (RE.eqv [A, B] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.neg (.var 1)) (.neg (.var 1))))
        (e2 := .add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))) fun v => by qrc)
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) eL))) ?_
    generalize R.log (B * B + A * A) _ = L
    exact RE.eqv [L] (e1 := .add (.mul (.const qhalf) (.var 0)) (.neg (.mul (.const qhalf) (.var 0))))
      (e2 := .const 0) fun v => by qrc
  · show R.Eqv (R.arctan (A * R.inv B hB) + -R.arctan (-B * R.inv A hA)) R.piHalf
    have en : R.Eqv (R.arctan (-B * R.inv A hA)) (-R.arctan (B * R.inv A hA)) :=
      R.eqv_trans (R.arctan_respects (RE.eqv [B, R.inv A hA] (e1 := .mul (.neg (.var 0)) (.var 1))
        (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qrc))
        (R.arctan_neg (M := R.bound (B * R.inv A hA) + 1) (by omega) (R.abs_le_bound1 _))
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects en)) ?_
    refine R.eqv_trans ?_ (R.arctan_add_inv hA hB)
    generalize R.arctan (A * R.inv B hB) = X
    generalize R.arctan (B * R.inv A hA) = Y
    exact RE.eqv [X, Y] (e1 := .add (.var 0) (.neg (.neg (.var 1)))) (e2 := .add (.var 1) (.var 0)) fun v => by qrc

/-- **A quarter turn between two half-plane logarithms**: if `a' = i a`, `log a' − log a = iπ/2`. -/
theorem junction_up {e S e' S' : Nat} {a a' : Cx} (h : LD e S a) (h' : LD e' S' a')
    (hrot : Eqv a' ⟨-a.im, a.re⟩) : Eqv (lgD e' S' a' h' + -lgD e S a h) ⟨R.ofQ 0, R.piHalf⟩ := by
  have hA : R.PosBound a.re := R.posBound_of_ge e h.1
  have hB : R.PosBound (-a.im) := R.posBound_of_ge e' (R.le_trans h'.1 (R.le_of_eqv hrot.1))
  have e1 : Eqv (lgD e' S' a' h') (Cx.log ⟨-a.im, a.re⟩ hB) := log_resp _ _ hrot
  have e2 : Eqv (lgD e S a h) (Cx.log ⟨a.re, -(-a.im)⟩ hA) :=
    log_resp _ _ ⟨R.eqv_refl _, RE.eqv [a.im] (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qrc⟩
  exact eqv_trans (add_respects e1 (neg_respects e2)) (log_quarter _ _ hA hB)

/-- The four quarter turns `i^q` as complex rationals. -/
def dirR : Nat → CQ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

abbrev dirQ (q : Nat) : CQ := dirR (q % 4)
abbrev uDir (q : Nat) : Cx := cqc (dirQ q)

theorem dirQ_norm (q : Nat) : R.Le (norm (uDir q)) (R.ofQ (mq 1)) := by
  refine R.le_trans (norm_cq _ _) (R.ofQ_le ?_)
  have : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases this with h | h | h | h <;> (show Q.Le (Q.abs (dirR (q % 4)).1 + Q.abs (dirR (q % 4)).2) (mq 1); rw [h]; decide)

/-- `i (p + iq) = −q + ip`. -/
theorem rot_gen (p q : Q) (z : Cx) : Eqv (cq (-q) p * z) ⟨-(cq p q * z).im, (cq p q * z).re⟩ :=
  ⟨RE.eqv [z.re, z.im] (e1 := .add (.mul (.const (-q)) (.var 0)) (.neg (.mul (.const p) (.var 1))))
      (e2 := .neg (.add (.mul (.const p) (.var 1)) (.mul (.const q) (.var 0)))) fun v => by qrc,
    RE.eqv [z.re, z.im] (e1 := .add (.mul (.const (-q)) (.var 1)) (.mul (.const p) (.var 0)))
      (e2 := .add (.mul (.const p) (.var 0)) (.neg (.mul (.const q) (.var 1)))) fun v => by qrc⟩

theorem rot_succ (q : Nat) (z : Cx) : Eqv (uDir (q + 1) * z) ⟨-(uDir q * z).im, (uDir q * z).re⟩ := by
  have hs : (q + 1) % 4 = (q % 4 + 1) % 4 := by omega
  have : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  show Eqv (cqc (dirR ((q + 1) % 4)) * z) ⟨-(cqc (dirR (q % 4)) * z).im, (cqc (dirR (q % 4)) * z).re⟩
  rw [hs]
  rcases this with h | h | h | h <;> rw [h]
  · exact eqv_trans (mul_respects (cq_respects (by decide) (by decide)) (eqv_refl z)) (rot_gen 1 0 z)
  · exact eqv_trans (mul_respects (cq_respects (by decide) (by decide)) (eqv_refl z)) (rot_gen 0 1 z)
  · exact eqv_trans (mul_respects (cq_respects (by decide) (by decide)) (eqv_refl z)) (rot_gen (-1) 0 z)
  · exact eqv_trans (mul_respects (cq_respects (by decide) (by decide)) (eqv_refl z)) (rot_gen 0 (-1) z)

/-- The quarter step from direction `q` to `q'`: `0`, `+1`, `−1`, or none (a half turn). -/
def qstep (q q' : Nat) : Option Int :=
  if q' % 4 = q % 4 then some 0 else if q' % 4 = (q + 1) % 4 then some 1
  else if q % 4 = (q' + 1) % 4 then some (-1) else none

/-- `i(π/2)·d`. -/
abbrev Yq (d : Int) : Cx := ⟨R.ofQ 0, R.ofQ (ofInt d) * R.piHalf⟩

theorem lgD_same {e S e' S' : Nat} {z w : Cx} (h : LD e S z) (h' : LD e' S' w) (hzw : Eqv z w) :
    Eqv (lgD e S z h) (lgD e' S' w h') := log_resp _ _ hzw

/-- **The junction identity**: `log(i^{q'} z) − log(i^q z) = i(π/2)·d` for the quarter step `d`. -/
theorem junction {e S e' S' : Nat} {q q' : Nat} {z : Cx} {d : Int} (hd : qstep q q' = some d)
    (h : LD e S (uDir q * z)) (h' : LD e' S' (uDir q' * z)) :
    Eqv (lgD e' S' _ h' + -lgD e S _ h) (Yq d) := by
  unfold qstep at hd
  -- `split_ifs` (Mathlib), by hand
  by_cases h1 : q' % 4 = q % 4
  · rw [if_pos h1] at hd
    cases hd
    have eu : uDir q' = uDir q := by show cqc (dirR (q' % 4)) = cqc (dirR (q % 4)); rw [h1]
    have e := lgD_same h' h (by rw [eu]; exact eqv_refl _)
    refine eqv_trans (add_respects e (eqv_refl _)) (eqv_trans (sub_self_zero _) ?_)
    exact ⟨R.eqv_refl _, RE.eqv [R.piHalf] (e1 := .const 0) (e2 := .mul (.const (ofInt 0)) (.var 0)) fun v => by qrc⟩
  rw [if_neg h1] at hd
  by_cases h2 : q' % 4 = (q + 1) % 4
  · rw [if_pos h2] at hd
    cases hd
    have eu : uDir q' = uDir (q + 1) := by show cqc (dirR (q' % 4)) = cqc (dirR ((q + 1) % 4)); rw [h2]
    have hr : Eqv (uDir q' * z) ⟨-(uDir q * z).im, (uDir q * z).re⟩ := by rw [eu]; exact rot_succ q z
    refine eqv_trans (junction_up h h' hr) ⟨R.eqv_refl _, ?_⟩
    exact RE.eqv [R.piHalf] (e1 := .var 0) (e2 := .mul (.const (ofInt 1)) (.var 0)) fun v => by qrc
  rw [if_neg h2] at hd
  by_cases h3 : q % 4 = (q' + 1) % 4
  · rw [if_pos h3] at hd
    cases hd
    have eu : uDir q = uDir (q' + 1) := by show cqc (dirR (q % 4)) = cqc (dirR ((q' + 1) % 4)); rw [h3]
    have hr : Eqv (uDir q * z) ⟨-(uDir q' * z).im, (uDir q' * z).re⟩ := by rw [eu]; exact rot_succ q' z
    have j := junction_up h' h hr
    refine eqv_trans (eqv_trans (CE.eqv [lgD e' S' _ h', lgD e S _ h] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .neg (.add (.var 1) (.neg (.var 0)))) (fun v => by cering) (fun v => by cering)) (neg_respects j)) ?_
    exact ⟨RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide,
      RE.eqv [R.piHalf] (e1 := .neg (.var 0)) (e2 := .mul (.const (ofInt (-1))) (.var 0)) fun v => by qrc⟩
  rw [if_neg h3] at hd
  cases hd

theorem Yq_add (d D : Int) : Eqv (Yq (d + D)) (Yq d + Yq D) :=
  ⟨RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide,
    RE.eqv [R.piHalf] (e1 := .mul (.const (ofInt (d + D))) (.var 0))
      (e2 := .add (.mul (.const (ofInt d)) (.var 0)) (.mul (.const (ofInt D)) (.var 0))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring⟩

theorem Yq_zero : Eqv (Yq 0) (ofR (R.ofQ 0)) :=
  ⟨R.eqv_refl _, RE.eqv [R.piHalf] (e1 := .mul (.const (ofInt 0)) (.var 0)) (e2 := .const 0) fun v => by qrc⟩

theorem nzC0 : Eqv (-ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide,
    RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩

/-! ## A side split into half-plane pieces -/

section Side
variable {γ γ' : R → Cx} {M : Nat} {ωd ωg ωγ : Nat → Nat} {c B B' : Nat}
  (hγe : ∀ x y, R.Eqv x y → Eqv (γ x) (γ y))
  (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (γ t)))
  (hB : ∀ t, R.Le (norm (γ t)) (R.ofQ (mq B))) (hB' : ∀ t, R.Le (norm (γ' t)) (R.ofQ (mq B')))
  (hgu : UCI (fun t => γ' t * inv (γ t) ⟨c, hlow t⟩) M ωg)
  (hge : ∀ x y, R.Eqv x y → Eqv (γ' x * inv (γ x) ⟨c, hlow x⟩) (γ' y * inv (γ y) ⟨c, hlow y⟩))
  (hM : 1 ≤ M) (hγu : UCI γ M ωγ)

/-- **A side certificate**: from `a` in direction `q`, breakpoints `(t₁, q₁), …`, to `b`; every rational point of
every piece has `i^{q_k} γ` in `LD e S`, and consecutive directions differ by at most a quarter turn. -/
def SideOK (γ : R → Cx) (e S : Nat) : Q → Nat → List (Q × Nat) → Q → Prop
  | a, q, [], b => Q.Lt a b ∧ ∀ t : Q, Q.Le a t → Q.Le t b → LD e S (uDir q * γ (R.ofQ t))
  | a, q, (t1, q1) :: rest, b => Q.Lt a t1 ∧ (∀ t : Q, Q.Le a t → Q.Le t t1 → LD e S (uDir q * γ (R.ofQ t))) ∧
      (qstep q q1).isSome = true ∧ SideOK γ e S t1 q1 rest b

/-- The last direction of a side. -/
def lastQ : Nat → List (Q × Nat) → Nat
  | q, [] => q
  | _, (_, q1) :: rest => lastQ q1 rest

/-- The sum of the quarter steps along a side. -/
def dsumQ : Nat → List (Q × Nat) → Int
  | _, [] => 0
  | q, (_, q1) :: rest => (qstep q q1).getD 0 + dsumQ q1 rest

theorem SideOK_lt {γ : R → Cx} {e S : Nat} : ∀ (rest : List (Q × Nat)) (a : Q) (q : Nat) (b : Q),
    SideOK γ e S a q rest b → Q.Lt a b
  | [], _, _, _, h => h.1
  | (_, q1) :: rest, _, _, b, h => Q.lt_trans h.1 (SideOK_lt rest _ q1 b h.2.2.2)

theorem SideOK_start {γ : R → Cx} {e S : Nat} : ∀ (rest : List (Q × Nat)) (a : Q) (q : Nat) (b : Q),
    SideOK γ e S a q rest b → LD e S (uDir q * γ (R.ofQ a))
  | [], _, _, _, h => h.2 _ (Q.le_refl _) (Q.le_of_lt h.1)
  | _ :: _, _, _, _, h => h.2.1 _ (Q.le_refl _) (Q.le_of_lt h.1)

theorem SideOK_end {γ : R → Cx} {e S : Nat} : ∀ (rest : List (Q × Nat)) (a : Q) (q : Nat) (b : Q),
    SideOK γ e S a q rest b → LD e S (uDir (lastQ q rest) * γ (R.ofQ b))
  | [], _, _, _, h => h.2 _ (Q.le_of_lt h.1) (Q.le_refl _)
  | (_, q1) :: rest, _, _, b, h => SideOK_end rest _ q1 b h.2.2.2

theorem qabs_between {a t b : Q} {M : Nat} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (h1 : Q.Le a t) (h2 : Q.Le t b) : Q.Le (Q.abs t) (mq M) :=
  R.ofQ_le_reflect (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (Q.abs t)) (e2 := .abs (.const t))
    fun _ => Q.eqv_refl _) (R.abs_le_of_both
      (R.le_trans (R.ofQ_le h2) (R.le_trans (R.le_abs_self' _) (abs_ofQ_le hb)))
      (R.le_trans (R.neg_le_neg (R.ofQ_le h1)) (R.le_trans (R.le_trans (R.le_abs_self' _)
        (R.le_of_eqv (R.abs_neg_eqv _))) (abs_ofQ_le ha)))))

theorem side_alg (I1 I2 La Lt Lt' Lb J X : Cx) (hj : Eqv (Lt' + -Lt) J) :
    Eqv ((Lt + -La) + ((Lb + -Lt') + -X)) ((Lb + -La) + -(J + X)) := by
  refine eqv_trans ?_ (add_respects (eqv_refl _) (neg_respects (add_respects hj (eqv_refl _))))
  exact CE.eqv [La, Lt, Lt', Lb, X] (e1 := .add (.add (.var 1) (.neg (.var 0))) (.add (.add (.var 3) (.neg (.var 2)))
      (.neg (.var 4))))
    (e2 := .add (.add (.var 3) (.neg (.var 0))) (.neg (.add (.add (.var 2) (.neg (.var 1))) (.var 4))))
    (fun v => by cering) (fun v => by cering)

include hγe hB hB' hge hM hγu in
/-- **A side of half-plane pieces**: `∫ₐᵇ γ'/γ = log(i^{q_last} γ(b)) − log(i^{q₀} γ(a)) − i(π/2)·D`. -/
theorem side_half {e S : Nat} : ∀ (rest : List (Q × Nat)) (a : Q) (q : Nat) (b : Q) (hS : SideOK γ e S a q rest b)
    (hd : HasDerivI γ γ' a b ωd) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)),
    Eqv (intI _ hgu ha hb) ((lgD e S _ (SideOK_end rest a q b hS) + -lgD e S _ (SideOK_start rest a q b hS)) +
      -Yq (dsumQ q rest))
  | [], a, q, b, hS, hd, ha, hb => by
    have h := arg_half hd hγe hlow hB hB' hgu hge hS.1 ha hb hM (dirQ_norm q) (fun t h1 h2 => hS.2 t h1 h2) hγu
    refine eqv_trans h (eqv_trans (add_zero' _) (add_respects ?_ (eqv_symm (eqv_trans (neg_respects Yq_zero) nzC0))))
    exact add_respects (lg_resp _ _ (eqv_refl _)) (neg_respects (lg_resp _ _ (eqv_refl _)))
  | (t1, q1) :: rest, a, q, b, hS, hd, ha, hb => by
    obtain ⟨h1, hp, hj, hr⟩ := hS
    have hlt := SideOK_lt rest t1 q1 b hr
    have ht1 : Q.Le (Q.abs t1) (mq M) := qabs_between ha hb (Q.le_of_lt h1) (Q.le_of_lt hlt)
    have sp := intI_split hgu hge ha ht1 hb h1 hlt
    have A := arg_half (hd.sub (Q.le_refl a) (Q.le_of_lt hlt)) hγe hlow hB hB' hgu hge h1 ha ht1 hM (dirQ_norm q)
      (fun t u1 u2 => hp t u1 u2) hγu
    have IH := side_half rest t1 q1 b hr (hd.sub (Q.le_of_lt h1) (Q.le_refl b)) ht1 hb
    obtain ⟨d, hdd⟩ := Option.isSome_iff_exists.mp hj
    have J := junction hdd (hp t1 (Q.le_of_lt h1) (Q.le_refl _)) (SideOK_start rest t1 q1 b hr)
    have hds : dsumQ q ((t1, q1) :: rest) = d + dsumQ q1 rest := by show (qstep q q1).getD 0 + _ = _; rw [hdd]; rfl
    refine eqv_trans sp (eqv_trans (add_respects A IH) ?_)
    refine eqv_trans (side_alg (intI _ hgu ha ht1) (intI _ hgu ht1 hb) _ _ _ _ _ _ J) ?_
    refine add_respects (add_respects (lg_resp _ _ (eqv_refl _)) (neg_respects (lg_resp _ _ (eqv_refl _)))) ?_
    rw [hds]; exact neg_respects (eqv_symm (Yq_add _ _))

end Side

end Cx

end TDLean.Constructive
