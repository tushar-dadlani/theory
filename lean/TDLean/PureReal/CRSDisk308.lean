/-
  TDLean.PureReal.CRSDisk308 -- **H265: Euclidean disks for the Riemann–Siegel chains, with no axioms at all** (the
  parts of `TDLean.Constructive.CxRSDisk` the height-308 chain uses).

  Disks `(c, r)` with membership `|z − c|² ≤ r²` (`C.InDk`), their sum, products, rounding, the conversions to and
  from boxes, the checkpointed runs (`C.seg_chain`) and the Kummer and asymptotic chains through checkpoints
  (`C.term_kumS`, `C.term_asyS`).

  Pure differences: positivity of numerators is `Z.Lt 0 q.num`; the centre rounding is the checked `C.rdnE`
  (`rdn` with its error bound checked, falling back to the identity); the checkpoint list is read with `C.dkGet`
  (`List.getD` carries `propext`); the checks `phOK`, `expBoxOK` are propositions; the inverse of `λₙ` carries
  `normSqPB (apart_of_re …)`. The disk-only chains `kumD`/`asyD` and the generator helper `dkCps` are not ported.

  Guards: `TDLean/Audit/PureRealWave312.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRSTerm308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## Positivity of numerators -/

theorem qpos_of_num {a : Q} (h : Z.Lt 0 a.num) : Q.Lt 0 a := by
  show Z.Lt (0 * a.den) (a.num * 1)
  exact Z.lt_respects (by pring) (by pring) h

theorem num_pos_of_q {a : Q} (h : Q.Lt 0 a) : Z.Lt 0 a.num := by
  have h' : Z.Lt (0 * a.den) (a.num * 1) := h
  exact Z.lt_respects (by pring) (by pring) h'

theorem qnum_add_pos' {a b : Q} (ha : Z.Le 0 a.num) (hb : Z.Lt 0 b.num) : Z.Lt 0 (a + b).num := by
  show Z.Lt 0 (a.num * b.den + b.num * a.den)
  have h1 : Z.Le 0 (a.num * b.den) := Z.mul_nonneg ha (Z.le_of_lt' b.pos)
  have h2 : Z.Lt 0 (b.num * a.den) := Z.mul_pos hb a.pos
  exact Z.lt_respects (show Z.Eqv (0 + 0) 0 by pring) (by pring) (Z.add_lt_add_of_lt_of_le h2 h1)

theorem qnum_add_pos {a b : Q} (ha : Z.Lt 0 a.num) (hb : Z.Lt 0 b.num) : Z.Lt 0 (a + b).num :=
  qnum_add_pos' (Z.le_of_lt' ha) hb

theorem qnum_mul_pos {a b : Q} (ha : Z.Lt 0 a.num) (hb : Z.Lt 0 b.num) : Z.Lt 0 (a * b).num := Z.mul_pos ha hb

theorem qnum_pos_of_le {a b : Q} (ha : Z.Lt 0 a.num) (h : Q.Le a b) : Z.Lt 0 b.num :=
  num_pos_of_q (Q.lt_of_lt_of_le (qpos_of_num ha) h)

theorem qnum_rup_pos {q : Q} (hq : Z.Lt 0 q.num) : Z.Lt 0 (rup PRC q).num := qnum_pos_of_le hq (rup_ge PRC q)

theorem qle_zero_of_num {a : Q} (h : Z.Lt 0 a.num) : Q.Le 0 a := Q.le_of_lt (qpos_of_num h)

/-- A decided `if` on rationals. -/
theorem dk_ite {p : Prop} [inst : Decidable p] {a b : Q} {P : Q → Prop} (h1 : p → P a) (h2 : ¬p → P b) :
    P (if p then a else b) := by
  cases inst with
  | isTrue h => exact h1 h
  | isFalse h => exact h2 h

/-- **Rounding down with the error checked**: `rdn` when `q ≤ rdn q + 2^{−PRC}`, else `q`. -/
def rdnE (q : Q) : Q := if Q.Le q (rdn PRC q + dy 1) then rdn PRC q else q

theorem rdnE_le (q : Q) : Q.Le (rdnE q) q :=
  dk_ite (P := fun x => Q.Le x q) (fun _ => rdn_le PRC q) (fun _ => Q.le_refl q)

/-- The rounding error: `q ≤ rdnE q + 2^{−PRC}`. -/
theorem rdn_err (q : Q) : Q.Le q (rdnE q + dy 1) :=
  dk_ite (P := fun x => Q.Le q (x + dy 1)) (fun h => h) (fun _ => Q.le_add_of_nonneg_right (by decide))

/-! ## A square-root upper bound -/

/-- Newton's iteration from above, rounded up, stopped once it no longer decreases. -/
def newtUb (q : Q) : Nat → Q → Q
  | 0, u => u
  | k + 1, u =>
    let u' := rup PRC (qhalf * (u + q * qinvS u))
    if Q.Le u u' then u else newtUb q k u'

/-- The Newton value from the start `(1 + q)/2 ≥ √q`. -/
def newtS (q : Q) : Q := newtUb q 40 (rup PRC (qhalf * (1 + q)))

/-- **`sqrtUb q ≥ √q`**, `sqrtUb q ≥ 0`: the Newton value when it passes the check `q ≤ u²`, else `|q| + 1`. -/
def sqrtUb (q : Q) : Q :=
  if Q.Le 0 (newtS q) ∧ Q.Le q (newtS q * newtS q) then newtS q else Q.abs q + 1

theorem sqrtUb_spec (q : Q) : Q.Le 0 (sqrtUb q) ∧ R.Le (R.ofQ q) (R.ofQ (sqrtUb q) * R.ofQ (sqrtUb q)) := by
  unfold sqrtUb
  refine dk_ite (P := fun x => Q.Le 0 x ∧ R.Le (R.ofQ q) (R.ofQ x * R.ofQ x))
    (fun h => ⟨h.1, R.le_of_le_of_eqv (R.ofQ_le h.2) (ofQ_mul2 _ _)⟩) (fun _ => ?_)
  have h1 : Q.Le 1 (Q.abs q + 1) :=
    Q.le_of_eqv_of_le (show Q.Eqv (0 + 1) 1 by pring) (Q.add_le_add (Q.abs_nonneg q) (Q.le_refl _))
  have h0 : Q.Le 0 (Q.abs q + 1) := Q.le_trans (by decide) h1
  refine ⟨h0, ?_⟩
  have h2 : R.Le (R.ofQ q) (R.ofQ (Q.abs q + 1)) :=
    R.ofQ_le (Q.le_trans (Q.le_abs_self q) (Q.le_add_of_nonneg_right (by decide)))
  refine R.le_trans h2 (R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ (Q.abs q + 1)] (e1 := .var 0)
    (e2 := .mul (.var 0) (.const 1)) (by decide +kernel))) ?_)
  exact R.mul_le_mul_left (R.ofQ_le h0) (R.ofQ_le h1)

/-! ## Disks -/

/-- **A disk**: a rational centre and a rational radius. -/
abbrev Dsk := CQ × Q

/-- `z` lies in the disk `d`: the radius is positive and `|z − c|² ≤ r²`. -/
def InDk (z : C) (d : Dsk) : Prop :=
  Z.Lt 0 d.2.num ∧ R.Le (normSq (z + -cqc d.1)) (R.ofQ d.2 * R.ofQ d.2)

theorem normSq_resp {z w : C} (h : Eqv z w) : R.Eqv (normSq z) (normSq w) :=
  R.add_respects (R.mul_respects h.1 h.1) (R.mul_respects h.2 h.2)

theorem inDk_eqv {z w : C} {d : Dsk} (h : Eqv z w) (hz : InDk z d) : InDk w d :=
  ⟨hz.1, R.le_of_eqv_of_le (normSq_resp (add_respects (eqv_symm h) (eqv_refl _))) hz.2⟩

/-- `x² ≤ q² ⇒ |x| ≤ q` for a rational `q > 0`. -/
theorem abs_le_of_sq_le {x : R} {q : Q} (hq : Z.Lt 0 q.num) (h : R.Le (x * x) (R.ofQ q * R.ofQ q)) :
    R.Le (R.abs x) (R.ofQ q) :=
  R.le_of_sq_le_q hq (R.abs_nonneg x) (R.le_of_eqv_of_le (st_abs_sq x) h)

/-- Lagrange's identity. -/
theorem lagrange_id (a b : C) : R.Eqv (normSq a * normSq b)
    ((a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im) +
      (a.re * b.im + -(a.im * b.re)) * (a.re * b.im + -(a.im * b.re))) :=
  RE.eqvQ [a.re, a.im, b.re, b.im]
    (e1 := .mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
    (e2 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
      (.mul (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.var 2)))) (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.var 2))))))
    (by decide +kernel)

theorem sq4_eqv (r s : Q) : R.Eqv (R.ofQ r * R.ofQ r * (R.ofQ s * R.ofQ s)) (R.ofQ (r * s) * R.ofQ (r * s)) :=
  R.eqv_trans (RE.eqvQ [R.ofQ r, R.ofQ s] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (by decide +kernel))
    (R.eqv_symm (R.mul_respects (ofQ_mul2 r s) (ofQ_mul2 r s)))

/-- `a·b ≤ r s` for `|a| ≤ r`, `|b| ≤ s`. -/
theorem dot_le {a b : C} {r s : Q} (hr : Z.Lt 0 r.num) (hs : Z.Lt 0 s.num)
    (ha : R.Le (normSq a) (R.ofQ r * R.ofQ r)) (hb : R.Le (normSq b) (R.ofQ s * R.ofQ s)) :
    R.Le (a.re * b.re + a.im * b.im) (R.ofQ (r * s)) := by
  have hrs : Z.Lt 0 (r * s).num := qnum_mul_pos hr hs
  have h1 : R.Le ((a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im)) (normSq a * normSq b) :=
    R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqvQ [(a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im)]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) (by decide +kernel)))
      (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))) (R.eqv_symm (lagrange_id a b))
  have h2 : R.Le (normSq a * normSq b) (R.ofQ (r * s) * R.ofQ (r * s)) :=
    R.le_trans (rmul_le2 ha hb (R.mul_self_nonneg _) (normSq_nonneg b)) (R.le_of_eqv (sq4_eqv r s))
  exact R.le_trans (R.le_abs_self' _) (abs_le_of_sq_le hrs (R.le_trans h1 h2))

/-- **The triangle inequality in `normSq` form.** -/
theorem normSq_add_le {a b : C} {r s : Q} (hr : Z.Lt 0 r.num) (hs : Z.Lt 0 s.num)
    (ha : R.Le (normSq a) (R.ofQ r * R.ofQ r)) (hb : R.Le (normSq b) (R.ofQ s * R.ofQ s)) :
    R.Le (normSq (a + b)) (R.ofQ (r + s) * R.ofQ (r + s)) := by
  have hd := dot_le hr hs ha hb
  have e1 : R.Eqv (normSq (a + b))
      (normSq a + normSq b + ((a.re * b.re + a.im * b.im) + (a.re * b.re + a.im * b.im))) :=
    RE.eqvQ [a.re, a.im, b.re, b.im]
      (e1 := .add (.mul (.add (.var 0) (.var 2)) (.add (.var 0) (.var 2))) (.mul (.add (.var 1) (.var 3)) (.add (.var 1) (.var 3))))
      (e2 := .add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
        (.add (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))))
      (by decide +kernel)
  have h2 : R.Le (normSq a + normSq b + ((a.re * b.re + a.im * b.im) + (a.re * b.re + a.im * b.im)))
      (R.ofQ r * R.ofQ r + R.ofQ s * R.ofQ s + (R.ofQ (r * s) + R.ofQ (r * s))) :=
    R.add_le_add (R.add_le_add ha hb) (R.add_le_add hd hd)
  have e2 : R.Eqv (R.ofQ r * R.ofQ r + R.ofQ s * R.ofQ s + (R.ofQ (r * s) + R.ofQ (r * s))) (R.ofQ (r + s) * R.ofQ (r + s)) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.add_respects (ofQ_mul2 r s) (ofQ_mul2 r s))) ?_
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_symm R.ofQ_add) (R.eqv_symm R.ofQ_add))
    exact RE.eqvQ [R.ofQ r, R.ofQ s] (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
      (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (by decide +kernel)
  exact R.le_of_eqv_of_le e1 (R.le_of_le_of_eqv h2 e2)

/-- `|c|² = c₁² + c₂²` for a rational complex number. -/
abbrev cnsq (c : CQ) : Q := c.1 * c.1 + c.2 * c.2

theorem normSq_cqc (c : CQ) : R.Eqv (normSq (cqc c)) (R.ofQ (cnsq c)) :=
  R.eqv_symm (R.eqv_trans (R.eqv_symm R.ofQ_add) (R.add_respects (ofQ_mul2 _ _) (ofQ_mul2 _ _)))

/-- The modulus bound of a rational complex number, made positive. -/
abbrev modUb (c : CQ) : Q := sqrtUb (cnsq c) + dy 1

theorem modUb_pos (c : CQ) : Z.Lt 0 (modUb c).num :=
  qnum_add_pos' (Q.num_nonneg_of_le (sqrtUb_spec (cnsq c)).1) (by decide)

theorem modUb_spec (c : CQ) : R.Le (normSq (cqc c)) (R.ofQ (modUb c) * R.ofQ (modUb c)) := by
  obtain ⟨h0, h⟩ := sqrtUb_spec (cnsq c)
  have hle : Q.Le (sqrtUb (cnsq c)) (modUb c) := Q.le_add_of_nonneg_right (by decide)
  exact R.le_trans (R.le_of_eqv (normSq_cqc c)) (R.le_trans h (rmul_le2 (R.ofQ_le hle) (R.ofQ_le hle)
    (R.ofQ_le (Q.le_trans h0 hle)) (R.ofQ_le h0)))

/-- `normSq (c·e) ≤ (u r)²` for `normSq c ≤ u²`, `normSq e ≤ r²`. -/
theorem normSq_mul_le {c e : C} {u r : Q} (hu : Q.Le 0 u) (hc : R.Le (normSq c) (R.ofQ u * R.ofQ u))
    (he : R.Le (normSq e) (R.ofQ r * R.ofQ r)) : R.Le (normSq (c * e)) (R.ofQ (u * r) * R.ofQ (u * r)) :=
  R.le_trans (R.le_of_eqv (normSq_mul c e)) (R.le_trans (rmul_le2 hc he (R.mul_nonneg (R.ofQ_le hu) (R.ofQ_le hu))
    (normSq_nonneg e)) (R.le_of_eqv (sq4_eqv u r)))

/-! ## The operations -/

/-- The sum of disks. -/
def dkAdd (d e : Dsk) : Dsk := (qcAdd d.1 e.1, d.2 + e.2)

theorem inDk_add {z w : C} {d e : Dsk} (hz : InDk z d) (hw : InDk w e) : InDk (z + w) (dkAdd d e) := by
  refine ⟨qnum_add_pos hz.1 hw.1, ?_⟩
  have e1 : Eqv (z + w + -cqc (qcAdd d.1 e.1)) ((z + -cqc d.1) + (w + -cqc e.1)) := by
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects (qcAdd_spec _ _))) ?_
    exact CE.eqvQ [z, w, cqc d.1, cqc e.1] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) (by decide +kernel) (by decide +kernel)
  exact R.le_of_eqv_of_le (normSq_resp e1) (normSq_add_le hz.1 hw.1 hz.2 hw.2)

/-- The product with a rational complex constant: the radius scales by the modulus bound. -/
def dkMulC (c : CQ) (d : Dsk) : Dsk := (qcMul c d.1, modUb c * d.2)

theorem inDk_mulC {z : C} {d : Dsk} (c : CQ) (hz : InDk z d) : InDk (cqc c * z) (dkMulC c d) := by
  refine ⟨qnum_mul_pos (modUb_pos c) hz.1, ?_⟩
  have e1 : Eqv (cqc c * z + -cqc (qcMul c d.1)) (cqc c * (z + -cqc d.1)) := by
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects (qcMul_spec _ _))) ?_
    exact CE.eqvQ [cqc c, z, cqc d.1] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (by decide +kernel) (by decide +kernel)
  exact R.le_of_eqv_of_le (normSq_resp e1)
    (normSq_mul_le (qle_zero_of_num (modUb_pos c)) (modUb_spec c) hz.2)

/-- The product of disks: `z w − c c' = c (w − c') + (z − c) w` with `|w| ≤ |c'| + s`. -/
def dkMul (d e : Dsk) : Dsk := (qcMul d.1 e.1, modUb d.1 * e.2 + d.2 * (modUb e.1 + e.2))

theorem inDk_mul {z w : C} {d e : Dsk} (hz : InDk z d) (hw : InDk w e) : InDk (z * w) (dkMul d e) := by
  refine ⟨qnum_add_pos (qnum_mul_pos (modUb_pos _) hw.1) (qnum_mul_pos hz.1 (qnum_add_pos (modUb_pos _) hw.1)), ?_⟩
  have e1 : Eqv (z * w + -cqc (qcMul d.1 e.1)) (cqc d.1 * (w + -cqc e.1) + (z + -cqc d.1) * w) := by
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects (qcMul_spec _ _))) ?_
    exact CE.eqvQ [z, w, cqc d.1, cqc e.1] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3))))
      (e2 := .add (.mul (.var 2) (.add (.var 1) (.neg (.var 3)))) (.mul (.add (.var 0) (.neg (.var 2))) (.var 1)))
      (by decide +kernel) (by decide +kernel)
  have hw' : R.Le (normSq w) (R.ofQ (modUb e.1 + e.2) * R.ofQ (modUb e.1 + e.2)) := by
    have h := normSq_add_le (modUb_pos e.1) hw.1 (modUb_spec e.1) hw.2
    refine R.le_of_eqv_of_le (normSq_resp ?_) h
    exact CE.eqvQ [w, cqc e.1] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
      (by decide +kernel) (by decide +kernel)
  have hA := normSq_mul_le (qle_zero_of_num (modUb_pos d.1)) (modUb_spec d.1) hw.2
  have hB := normSq_mul_le (qle_zero_of_num hz.1) hz.2 hw'
  exact R.le_of_eqv_of_le (normSq_resp e1) (normSq_add_le (qnum_mul_pos (modUb_pos _) hw.1)
    (qnum_mul_pos hz.1 (qnum_add_pos (modUb_pos _) hw.1)) hA hB)

theorem sq_le_of_in {x : R} {e : Q} (h0 : R.Le (R.ofQ 0) x) (h1 : R.Le x (R.ofQ e)) :
    R.Le (x * x) (R.ofQ e * R.ofQ e) :=
  rmul_le2 h1 h1 (R.le_trans h0 h1) h0

theorem dk_sub_add_cancel (A B : Q) : Q.Eqv (A + B + -A) B := by pring

theorem dk_two_sq {D : R} (h0 : R.Le (R.ofQ 0) D) : R.Le (D * D + D * D) ((D + D) * (D + D)) := by
  have h : R.Le (R.ofQ 0) (D * D + D * D) := R.add_nonneg' (R.mul_nonneg h0 h0) (R.mul_nonneg h0 h0)
  refine R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _))) (R.add_le_add (R.le_refl _) h)) (R.le_of_eqv ?_)
  exact RE.eqvQ [D] (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.add (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))))
    (e2 := .mul (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0))) (by decide +kernel)

theorem rdn_in (q : Q) : R.Le (R.ofQ 0) (R.ofQ q + -R.ofQ (rdnE q)) ∧ R.Le (R.ofQ q + -R.ofQ (rdnE q)) (R.ofQ (dy 1)) :=
  ⟨R.sub_nonneg (R.ofQ_le (rdnE_le _)),
   R.le_of_le_of_eqv (zx_sub_hi (R.ofQ_le (rdn_err q)) (R.le_refl _))
     (R.ofQ_eqv (dk_sub_add_cancel _ _))⟩

/-- **Rounding the centre** to `2^{−PRC}`, the error added to the radius. -/
def dkRound (d : Dsk) : Dsk := ((rdnE d.1.1, rdnE d.1.2), rup PRC (d.2 + (dy 1 + dy 1)))

theorem inDk_round {z : C} {d : Dsk} (hz : InDk z d) : InDk z (dkRound d) := by
  have hpos2 : Z.Lt 0 (dy 1 + dy 1).num := by decide
  refine ⟨qnum_rup_pos (qnum_add_pos hz.1 hpos2), ?_⟩
  have e1 : Eqv (z + -cqc (rdnE d.1.1, rdnE d.1.2))
      ((z + -cqc d.1) + (cqc d.1 + -cqc (rdnE d.1.1, rdnE d.1.2))) :=
    CE.eqvQ [z, cqc d.1, cqc (rdnE d.1.1, rdnE d.1.2)] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (by decide +kernel) (by decide +kernel)
  have hc : R.Le (normSq (cqc d.1 + -cqc (rdnE d.1.1, rdnE d.1.2))) (R.ofQ (dy 1 + dy 1) * R.ofQ (dy 1 + dy 1)) := by
    have h1 := rdn_in d.1.1
    have h2 := rdn_in d.1.2
    have hA := sq_le_of_in h1.1 h1.2
    have hB := sq_le_of_in h2.1 h2.2
    show R.Le ((R.ofQ d.1.1 + -R.ofQ (rdnE d.1.1)) * (R.ofQ d.1.1 + -R.ofQ (rdnE d.1.1)) +
      (R.ofQ d.1.2 + -R.ofQ (rdnE d.1.2)) * (R.ofQ d.1.2 + -R.ofQ (rdnE d.1.2))) _
    refine R.le_trans (R.add_le_add hA hB) ?_
    have hd0 : R.Le (R.ofQ 0) (R.ofQ (dy 1)) := R.ofQ_le (by decide)
    exact R.le_trans (dk_two_sq hd0) (R.le_of_eqv (R.mul_respects R.ofQ_add R.ofQ_add))
  have h := normSq_add_le hz.1 hpos2 hz.2 hc
  have hr : Q.Le (d.2 + (dy 1 + dy 1)) (rup PRC (d.2 + (dy 1 + dy 1))) := rup_ge _ _
  have h0 : Q.Le 0 (d.2 + (dy 1 + dy 1)) := qle_zero_of_num (qnum_add_pos hz.1 hpos2)
  exact R.le_of_eqv_of_le (normSq_resp e1) (R.le_trans h (rmul_le2 (R.ofQ_le hr) (R.ofQ_le hr)
    (R.ofQ_le (Q.le_trans h0 hr)) (R.ofQ_le h0)))

/-- A box as a disk around its lower corner. -/
def dkOfZB (b : ZBox) : Dsk := ((b.1.1, b.2.1), Q.abs (b.1.2 + -b.1.1) + Q.abs (b.2.2 + -b.2.1) + dy 1)

theorem inDk_ofZB {z : C} {b : ZBox} (hz : InZB z b) : InDk z (dkOfZB b) := by
  refine ⟨qnum_add_pos' (Q.num_nonneg_of_le (Q.add_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _))) (by decide), ?_⟩
  have h1 : R.Le (R.abs (z.re + -R.ofQ b.1.1)) (R.ofQ (Q.abs (b.1.2 + -b.1.1))) :=
    R.le_trans (R.le_of_eqv_of_le (R.abs_of_nonneg' (R.sub_nonneg hz.1)) (zx_sub_hi hz.2.1 (R.le_refl _)))
      (R.ofQ_le (Q.le_abs_self _))
  have h2 : R.Le (R.abs (z.im + -R.ofQ b.2.1)) (R.ofQ (Q.abs (b.2.2 + -b.2.1))) :=
    R.le_trans (R.le_of_eqv_of_le (R.abs_of_nonneg' (R.sub_nonneg hz.2.2.1)) (zx_sub_hi hz.2.2.2 (R.le_refl _)))
      (R.ofQ_le (Q.le_abs_self _))
  have hn : R.Le (n1 (z + -cqc (b.1.1, b.2.1))) (R.ofQ (Q.abs (b.1.2 + -b.1.1) + Q.abs (b.2.2 + -b.2.1) + dy 1)) := by
    show R.Le (R.abs (z.re + -R.ofQ b.1.1) + R.abs (z.im + -R.ofQ b.2.1)) _
    exact R.le_trans (R.add_le_add h1 h2) (R.le_trans (R.le_of_eqv R.ofQ_add)
      (R.ofQ_le (Q.le_add_of_nonneg_right (by decide))))
  exact R.le_trans (normSq_le_norm_sq _) (sq_le_of_in (n1_nonneg _) hn)

/-- A disk as a box. -/
def dkBox (d : Dsk) : ZBox := ((d.1.1 + -d.2, d.1.1 + d.2), (d.1.2 + -d.2, d.1.2 + d.2))

theorem re_sq_le_normSq (u : C) : R.Le (u.re * u.re) (normSq u) := re_sq_le u

theorem im_sq_le_normSq (u : C) : R.Le (u.im * u.im) (normSq u) := im_sq_le u

theorem iv_of_abs {x : R} {c r : Q} (h : R.Le (R.abs (x + -R.ofQ c)) (R.ofQ r)) :
    R.Le (R.ofQ (c + -r)) x ∧ R.Le x (R.ofQ (c + r)) := by
  have ex : R.Eqv ((x + -R.ofQ c) + R.ofQ c) x :=
    RE.eqvQ [x, R.ofQ c] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (e2 := .var 0) (by decide +kernel)
  refine ⟨?_, ?_⟩
  · refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (-r + c) (c + -r) by pring))))
      (R.le_of_le_of_eqv (R.add_le_add (R.neg_le_of_abs_le h) (R.le_refl (R.ofQ c))) ex)
  · refine R.le_of_eqv_of_le (R.eqv_symm ex) (R.le_of_le_of_eqv (R.add_le_add (R.le_trans (R.le_abs_self' _) h)
      (R.le_refl (R.ofQ c))) (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (r + c) (c + r) by pring))))

theorem inDk_box {z : C} {d : Dsk} (hz : InDk z d) : InZB z (dkBox d) := by
  have hre : R.Le (R.abs (z.re + -R.ofQ d.1.1)) (R.ofQ d.2) :=
    abs_le_of_sq_le hz.1 (R.le_trans (re_sq_le_normSq (z + -cqc d.1)) hz.2)
  have him : R.Le (R.abs (z.im + -R.ofQ d.1.2)) (R.ofQ d.2) :=
    abs_le_of_sq_le hz.1 (R.le_trans (im_sq_le_normSq (z + -cqc d.1)) hz.2)
  exact ⟨(iv_of_abs hre).1, (iv_of_abs hre).2, (iv_of_abs him).1, (iv_of_abs him).2⟩

/-- `‖z‖ ≤ e` puts `z` in the disk of radius `e` about `0`. -/
theorem inDk_of_norm {z : C} {e : Q} (he : Z.Lt 0 e.num) (h : R.Le (n1 z) (R.ofQ e)) : InDk z (qc0, e) :=
  ⟨he, R.le_of_eqv_of_le (normSq_resp ⟨RE.eqvQ [z.re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel),
      RE.eqvQ [z.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel)⟩)
    (R.le_trans (normSq_le_norm_sq z) (sq_le_of_in (n1_nonneg z) h))⟩

/-! ## Checkpointed runs -/

/-- `len` steps of `step`, from index `k0 + len − 1` down to `k0`. -/
def dkRun (step : Nat → Dsk → Dsk) (k0 : Nat) : Nat → Dsk → Dsk
  | 0, d => d
  | len + 1, d => dkRun step k0 len (step (k0 + len) d)

theorem dkRun_spec {P : Nat → C} {step : Nat → Dsk → Dsk} {K : Nat}
    (hstep : ∀ k d, k < K → InDk (P (k + 1)) d → InDk (P k) (step k d)) (k0 : Nat) :
    ∀ len, k0 + len ≤ K → ∀ d, InDk (P (k0 + len)) d → InDk (P k0) (dkRun step k0 len d)
  | 0, _, _, h => h
  | len + 1, hb, d, h =>
    dkRun_spec hstep k0 len (Nat.le_trans (Nat.le_succ _) hb) (step (k0 + len) d)
      (hstep (k0 + len) d (show k0 + len < K from hb) (show InDk (P (k0 + len + 1)) d from h))

/-- **Disk inclusion**: `|c − c'| + r ≤ r'`. -/
def dkSub (d e : Dsk) : Bool := decide (Q.Le (modUb (qcAdd d.1 (qcNeg e.1)) + d.2) e.2)

theorem inDk_sub {z : C} {d e : Dsk} (h : dkSub d e = true) (hz : InDk z d) : InDk z e := by
  have h' : Q.Le (modUb (qcAdd d.1 (qcNeg e.1)) + d.2) e.2 := of_decide_eq_true h
  have hpos : Z.Lt 0 e.2.num := qnum_pos_of_le (qnum_add_pos (modUb_pos _) hz.1) h'
  refine ⟨hpos, ?_⟩
  have e1 : Eqv (z + -cqc e.1) (cqc (qcAdd d.1 (qcNeg e.1)) + (z + -cqc d.1)) := by
    refine eqv_trans ?_ (add_respects (eqv_symm (eqv_trans (qcAdd_spec _ _) (add_respects (eqv_refl _) (qcNeg_spec _))))
      (eqv_refl _))
    exact CE.eqvQ [z, cqc d.1, cqc e.1] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 1) (.neg (.var 2))) (.add (.var 0) (.neg (.var 1)))) (by decide +kernel) (by decide +kernel)
  have h2 := normSq_add_le (modUb_pos _) hz.1 (modUb_spec (qcAdd d.1 (qcNeg e.1))) hz.2
  have h0 : Q.Le 0 (modUb (qcAdd d.1 (qcNeg e.1)) + d.2) := qle_zero_of_num (qnum_add_pos (modUb_pos _) hz.1)
  exact R.le_of_eqv_of_le (normSq_resp e1) (R.le_trans h2 (rmul_le2 (R.ofQ_le h') (R.ofQ_le h')
    (R.ofQ_le (Q.le_trans h0 h')) (R.ofQ_le h0)))

/-- Segment `j` of a chain of `K` steps in blocks of `L`: the indices `[K − (j+1)L, K − jL)`, clamped at `0`. -/
abbrev segLo (K L j : Nat) : Nat := K - (j + 1) * L
abbrev segLen (K L j : Nat) : Nat := K - j * L - segLo K L j

/-- The default disk. -/
def dk0 : Dsk := (qc0, 1)

/-- The `j`-th checkpoint, `dk0` beyond the list (`List.getD` carries `propext`). -/
def dkGet : List Dsk → Nat → Dsk
  | [], _ => dk0
  | d :: _, 0 => d
  | _ :: l, n + 1 => dkGet l n

/-- The check of segment `j`: the run from checkpoint `j` lands inside checkpoint `j + 1`. -/
def segOK (step : Nat → Dsk → Dsk) (K L : Nat) (cps : List Dsk) (j : Nat) : Bool :=
  dkSub (dkRun step (segLo K L j) (segLen K L j) (dkGet cps j)) (dkGet cps (j + 1))

theorem dk_sub_le_sub (K a : Nat) : ∀ b, K - (a + b) ≤ K - a
  | 0 => Nat.le_refl _
  | b + 1 => Nat.le_trans (Nat.pred_le _) (dk_sub_le_sub K a b)

theorem dk_sub_eq_zero : ∀ {K A : Nat}, K ≤ A → K - A = 0
  | 0, A, _ => Nat.zero_sub A
  | K + 1, A + 1, h => (Nat.succ_sub_succ K A).trans (dk_sub_eq_zero (Nat.le_of_succ_le_succ h))
  | K + 1, 0, h => absurd h (Nat.not_succ_le_zero K)

/-- **The checkpointed chain**: `P(K − jL) ∈ cps[j]` from `P K ∈ cps[0]` and the segment checks below `j`. -/
theorem seg_chain {P : Nat → C} {step : Nat → Dsk → Dsk} {K : Nat}
    (hstep : ∀ k d, k < K → InDk (P (k + 1)) d → InDk (P k) (step k d)) {L : Nat} {cps : List Dsk}
    (h0 : InDk (P K) (dkGet cps 0)) :
    ∀ j, (∀ i, i < j → segOK step K L cps i = true) → InDk (P (K - j * L)) (dkGet cps j)
  | 0, _ => by rw [Nat.zero_mul, Nat.sub_zero]; exact h0
  | j + 1, hs => by
    have ih := seg_chain hstep h0 j (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    have hseg := hs j (Nat.lt_succ_self j)
    have hle : segLo K L j ≤ K - j * L := by
      show K - (j + 1) * L ≤ K - j * L
      rw [Nat.succ_mul]; exact dk_sub_le_sub K (j * L) L
    have hlen : segLo K L j + segLen K L j = K - j * L := TDLean.Factor.Pure.add_sub_of_le' hle
    have hb : segLo K L j + segLen K L j ≤ K := by rw [hlen]; exact Nat.sub_le K (j * L)
    have ih' : InDk (P (segLo K L j + segLen K L j)) (dkGet cps j) := by rw [hlen]; exact ih
    exact inDk_sub hseg (dkRun_spec hstep (segLo K L j) (segLen K L j) hb (dkGet cps j) ih')

/-! ## The chains through checkpoints -/

/-- One Kummer step: `L(w+k) = iwₖ (e^{−λ} + λ L(w+k+1))`. -/
def kumStepD (bl bel : Dsk) (iw : Nat → CQ) (k : Nat) (d : Dsk) : Dsk :=
  dkRound (dkMulC (iw k) (dkAdd bel (dkMul bl d)))

theorem kum_step {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (n : Nat) {bl bel : Dsk} {iw : Nat → CQ}
    (hbl : InDk (lamRS n φ) bl) (hbel : InDk (cexp (-lamRS n φ)) bel) (k : Nat)
    (hone : Eqv (cqc (iw k) * cqc (wkq t k)) (ofR (R.ofQ 1))) (d : Dsk)
    (ih : InDk (Lneg (wk (wLine (R.ofQ t)) (k + 1)) (lamRS n φ) (re_shift (wLine_hd (R.ofQ t)) (k + 1)) (lamRS_re_ge hc hφ n)) d) :
    InDk (Lneg (wk (wLine (R.ofQ t)) k) (lamRS n φ) (re_shift (wLine_hd (R.ofQ t)) k) (lamRS_re_ge hc hφ n))
      (kumStepD bl bel iw k d) := by
  have hrec := Lneg_rec (re_shift (wLine_hd (R.ofQ t)) k) (zstrip_succ k) (lamRS_re_ge hc hφ n)
  have hnext := Lneg_resp (eqv_symm (wk_succ (wLine (R.ofQ t)) k)) (zstrip_succ k) (re_shift (wLine_hd (R.ofQ t)) (k + 1))
    (lamRS_re_ge hc hφ n)
  have hsum : InDk (cexp (-lamRS n φ) + lamRS n φ * Lneg (wk (wLine (R.ofQ t)) k + ofR (R.ofQ 1)) (lamRS n φ) (zstrip_succ k)
      (lamRS_re_ge hc hφ n)) (dkAdd bel (dkMul bl d)) :=
    inDk_add hbel (inDk_mul hbl (inDk_eqv (eqv_symm hnext) ih))
  have e : Eqv (Lneg (wk (wLine (R.ofQ t)) k) (lamRS n φ) (re_shift (wLine_hd (R.ofQ t)) k) (lamRS_re_ge hc hφ n))
      (cqc (iw k) * (cexp (-lamRS n φ) + lamRS n φ * Lneg (wk (wLine (R.ofQ t)) k + ofR (R.ofQ 1)) (lamRS n φ) (zstrip_succ k)
        (lamRS_re_ge hc hφ n))) := by
    refine eqv_trans (eqv_symm (one_mul_eqv' _)) (eqv_trans (mul_respects (eqv_symm hone) (eqv_refl _)) ?_)
    refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (eqv_symm (wk_cq t k))) (eqv_refl _)) ?_
    exact eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl _) hrec)
  exact inDk_round (inDk_eqv (eqv_symm e) (inDk_mulC _ hsum))

/-- **The Kummer term through checkpoints**: `Tₙ ∈ mainB − dkBox cps[J]` for `J·L ≥ K`. -/
theorem term_kumS {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) (D : PhaseD)
    (hD : phOK t D) {cI : Q × Q} (hC : InIv cStir cI) {n : Nat} {lI : Q × Q} (hl : InIv (R.lnat n) lI) (neg : Bool)
    (kM : Nat) (hkM : expBoxOK (mReI t φ D lI) (if neg then ivNegR (mImI t φ D lI) else mImI t φ D lI) kM)
    {bl bel : ZBox} {iw : Nat → CQ} {K : Nat} (hK : 1 ≤ K) (hbl : InZB (lamRS n φ) bl) (hbel : InZB (cexp (-lamRS n φ)) bel)
    (hiw : ∀ k, k < K → Eqv (cqc (iw k) * cqc (wkq t k)) (ofR (R.ofQ 1))) {L J : Nat} {cps : List Dsk}
    (hJ : K ≤ J * L) (h0 : dkSub (qc0, qn 48) (dkGet cps 0) = true)
    (hs : ∀ i, i < J → segOK (kumStepD (dkOfZB bl) (dkOfZB bel) iw) K L cps i = true) :
    InZB (Tint (wLine (R.ofQ t)) (lamRS n φ) (n1_le_cxM _) (lamRS_re_ge hc hφ n))
      (zbAdd (mainB t φ D cI lI neg kM) (zbNeg (dkBox (dkGet cps J)))) := by
  have hinit : InDk (Lneg (wk (wLine (R.ofQ t)) K) (lamRS n φ) (re_shift (wLine_hd (R.ofQ t)) K) (lamRS_re_ge hc hφ n))
      (dkGet cps 0) :=
    inDk_sub h0 (inDk_of_norm (by decide) (Lneg_bd _ _ (wk_re_ge_one hK)))
  have hch := seg_chain (P := fun k => Lneg (wk (wLine (R.ofQ t)) k) (lamRS n φ) (re_shift (wLine_hd (R.ofQ t)) k)
    (lamRS_re_ge hc hφ n)) (fun k d hk ih => kum_step hc hφ n (inDk_ofZB hbl) (inDk_ofZB hbel) k (hiw k hk) d ih) hinit J hs
  have hz : K - J * L = 0 := dk_sub_eq_zero hJ
  rw [hz] at hch
  have hL' : InDk (Lneg (wLine (R.ofQ t)) (lamRS n φ) (wLine_hd (R.ofQ t)) (lamRS_re_ge hc hφ n)) (dkGet cps J) :=
    inDk_eqv (Lneg_resp (wk_zero _) _ _ _) hch
  exact inZB_eqv (eqv_symm (Tint_main hc hφ hbB n)) (inZB_add (main_box D hD hC hl neg kM hkM) (inZB_neg (inDk_box hL')))

/-- One asymptotic step: `T(w−k) = λ^{−1} (e^{−λ} + (w−k−1) T(w−k−1))`. -/
def asyStepD (bel binv : Dsk) (t : Q) (k : Nat) (d : Dsk) : Dsk :=
  dkRound (dkMul binv (dkAdd bel (dkMulC (wmq t (k + 1)) d)))

theorem asy_step {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (n : Nat) {bel binv : Dsk}
    (hbel : InDk (cexp (-lamRS n φ)) bel)
    (hbinv : InDk (inv (lamRS n φ) (normSqPB (apart_of_re (lamRS_re_ge hc hφ n)))) binv) (k : Nat) (d : Dsk)
    (ih : InDk (Tint (wm (wLine (R.ofQ t)) (k + 1)) (lamRS n φ) (n1_le_cxM _) (lamRS_re_ge hc hφ n)) d) :
    InDk (Tint (wm (wLine (R.ofQ t)) k) (lamRS n φ) (n1_le_cxM _) (lamRS_re_ge hc hφ n)) (asyStepD bel binv t k d) := by
  have hrec := Tint_rec (n1_le_cxM (wm (wLine (R.ofQ t)) k)) (n1_le_cxM (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)))
    (lamRS_re_ge hc hφ n)
  have hnext := Tint_resp (wm_succ t k) (eqv_refl (lamRS n φ)) (n1_le_cxM _) (n1_le_cxM (cqc (wmq t (k + 1))))
    (lamRS_re_ge hc hφ n) (lamRS_re_ge hc hφ n)
  have hnext' : Eqv (Tint (cqc (wmq t (k + 1))) (lamRS n φ) (n1_le_cxM _) (lamRS_re_ge hc hφ n))
      (Tint (wm (wLine (R.ofQ t)) (k + 1)) (lamRS n φ) (n1_le_cxM _) (lamRS_re_ge hc hφ n)) :=
    Tint_resp (eqv_symm (wm_succ' t k)) (eqv_refl _) _ _ _ _
  have hsum : InDk (cexp (-lamRS n φ) + (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) *
      Tint (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) (lamRS n φ) (n1_le_cxM _) (lamRS_re_ge hc hφ n))
      (dkAdd bel (dkMulC (wmq t (k + 1)) d)) :=
    inDk_add hbel (inDk_eqv (mul_respects (eqv_symm (wm_succ t k)) (eqv_symm (eqv_trans hnext hnext'))) (inDk_mulC _ ih))
  have hone : Eqv (inv (lamRS n φ) (normSqPB (apart_of_re (lamRS_re_ge hc hφ n))) * lamRS n φ) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_comm _ _) (mul_inv _ _)
  have e2 : Eqv (Tint (wm (wLine (R.ofQ t)) k) (lamRS n φ) (n1_le_cxM _) (lamRS_re_ge hc hφ n))
      (inv (lamRS n φ) (normSqPB (apart_of_re (lamRS_re_ge hc hφ n))) * (cexp (-lamRS n φ) + (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) *
        Tint (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) (lamRS n φ) (n1_le_cxM _) (lamRS_re_ge hc hφ n))) := by
    refine eqv_trans (eqv_symm (one_mul_eqv' _)) (eqv_trans (mul_respects (eqv_symm hone) (eqv_refl _)) ?_)
    exact eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl _) hrec)
  exact inDk_round (inDk_eqv (eqv_symm e2) (inDk_mul hbinv hsum))

/-- **The asymptotic term through checkpoints**: `Tₙ ∈ dkBox cps[J]` for `J·L ≥ K`. -/
theorem term_asyS {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (n : Nat) {bel binv : ZBox} {K : Nat} {e : Q}
    (hK : 2 ≤ K) (hbel : InZB (cexp (-lamRS n φ)) bel)
    (hbinv : InZB (inv (lamRS n φ) (normSqPB (apart_of_re (lamRS_re_ge hc hφ n)))) binv) (he0 : Z.Lt 0 e.num)
    (he : R.Le (R.ofQ (qn 48) * R.exp (-(lamRS n φ).re)) (R.ofQ e)) {L J : Nat} {cps : List Dsk}
    (hJ : K ≤ J * L) (h0 : dkSub (qc0, e) (dkGet cps 0) = true)
    (hs : ∀ i, i < J → segOK (asyStepD (dkOfZB bel) (dkOfZB binv) t) K L cps i = true) :
    InZB (Tint (wLine (R.ofQ t)) (lamRS n φ) (n1_le_cxM _) (lamRS_re_ge hc hφ n)) (dkBox (dkGet cps J)) := by
  have hinit : InDk (Tint (wm (wLine (R.ofQ t)) K) (lamRS n φ) (n1_le_cxM _) (lamRS_re_ge hc hφ n)) (dkGet cps 0) :=
    inDk_sub h0 (inDk_of_norm he0 (R.le_trans (Tint_bd _ _ (wm_re_le hK)) he))
  have hch := seg_chain (P := fun k => Tint (wm (wLine (R.ofQ t)) k) (lamRS n φ) (n1_le_cxM _) (lamRS_re_ge hc hφ n))
    (fun k d _ ih => asy_step hc hφ n (inDk_ofZB hbel) (inDk_ofZB hbinv) k d ih) hinit J hs
  have hz : K - J * L = 0 := dk_sub_eq_zero hJ
  rw [hz] at hch
  exact inDk_box (inDk_eqv (Tint_resp (wm_zero t) (eqv_refl _) _ _ _ _) hch)

end C

end TDLean.PureReal
