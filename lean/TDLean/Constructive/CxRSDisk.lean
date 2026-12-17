/-
  TDLean.Constructive.CxRSDisk -- **Euclidean disks for the Riemann–Siegel chains** (W592, RS7b).

  The rectangular boxes of `CxRSTerm` inflate under multiplication by a complex number by the ratio of the `ℓ¹` norm
  to the modulus (up to `√2` per step), so Kummer's chain for `n` near `√(t/2π)` -- two hundred steps with a true
  contraction `|λ|/|w+k| ≈ 0.9` -- diverges in boxes. A **disk** `(c, r)` (rational centre, positive rational radius)
  with membership `|z − c|² ≤ r²` through `normSq` is **exactly multiplicative**: `normSq (c·e) = normSq c · normSq e`
  (`Cx.normSq_mul`), so multiplying a disk by a constant scales the radius by an upper bound of the modulus of the
  constant (`Cx.sqrtUb`: Newton from above, rounded up, checked by `q ≤ u²`, with the fallback `|q| + 1`).
  The triangle inequality in `normSq` form (`Cx.normSq_add_le`) is Lagrange's identity
  `normSq a · normSq b = (a·b)² + (a×b)²` and `x² ≤ q² ⇒ |x| ≤ q` (`Cx.abs_le_of_sq_le`).

  * disks: `Cx.Dsk`, `Cx.InDk`; sum `Cx.dkAdd`, product with a constant `Cx.dkMulC`, product of disks `Cx.dkMul`
    (`z w − c c' = c (w − c') + (z − c) w`), rounding of the centre `Cx.dkRound`, conversions `Cx.dkOfZB`, `Cx.dkBox`;
  * **Kummer's chain in disks** `Cx.kumD` (`Cx.kumD_chain`, `Cx.term_kumD`) and **the asymptotic chain in disks**
    `Cx.asyD` (`Cx.asyD_chain`, `Cx.term_asyD`), the disk versions of `CxRSTerm`'s `kumStep`/`asyStep`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRSTerm
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Positivity of numerators -/

theorem qnum_add_pos {a b : Q} (ha : 0 < a.num) (hb : 0 < b.num) : 0 < (a + b).num := by
  show 0 < a.num * (b.den : Int) + b.num * (a.den : Int)
  have h1 := a.den_pos; have h2 := b.den_pos
  exact Int.add_pos (Int.mul_pos ha (by omega)) (Int.mul_pos hb (by omega))

theorem qnum_add_pos' {a b : Q} (ha : 0 ≤ a.num) (hb : 0 < b.num) : 0 < (a + b).num := by
  show 0 < a.num * (b.den : Int) + b.num * (a.den : Int)
  have h1 := a.den_pos; have h2 := b.den_pos
  exact Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg ha (by omega)) (Int.mul_pos hb (by omega))

theorem qnum_mul_pos {a b : Q} (ha : 0 < a.num) (hb : 0 < b.num) : 0 < (a * b).num := Int.mul_pos ha hb

theorem qnum_rup_pos {q : Q} (hq : 0 < q.num) : 0 < (rup PRC q).num := by
  show 0 < -(fdiv (-(q.num * ((2 ^ PRC : Nat) : Int))) q.den)
  rw [fdiv_eq _ q.den_pos]
  have hD : (0 : Int) < ((2 ^ PRC : Nat) : Int) := by decide
  have h1 : -(q.num * ((2 ^ PRC : Nat) : Int)) < 0 := by
    have := Int.mul_pos hq hD
    omega
  have h2 : -(q.num * ((2 ^ PRC : Nat) : Int)) / (q.den : Int) < 0 :=
    (Int.ediv_lt_iff_lt_mul (by have := q.den_pos; omega)).mpr (by omega)
  omega

theorem qnum_pos_of_le {a b : Q} (ha : 0 < a.num) (h : Q.Le a b) : 0 < b.num := by
  unfold Q.Le at h
  have h1 := a.den_pos; have h2 := b.den_pos
  have h3 : 0 < a.num * (b.den : Int) := Int.mul_pos ha (by omega)
  have h4 : (0 : Int) * (a.den : Int) < b.num * (a.den : Int) := by rw [Int.zero_mul]; omega
  exact Int.lt_of_mul_lt_mul_right h4 (by omega)

theorem qle_zero_of_num {a : Q} (h : 0 < a.num) : Q.Le 0 a := by
  unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega

/-- The rounding error of `rdn`: `q ≤ rdn q + 2^{−PRC}`. -/
theorem rdn_err (q : Q) : Q.Le q (rdn PRC q + dy 1) := by
  show q.num * ((2 ^ PRC : Nat) * 1208925819614629174706176 : Nat) ≤
    (fdiv (q.num * ((2 ^ PRC : Nat) : Int)) q.den * (1208925819614629174706176 : Nat) + 1 * ((2 ^ PRC : Nat) : Int)) * q.den
  rw [fdiv_eq _ q.den_pos]
  have hD : ((2 ^ PRC : Nat) : Int) = 1208925819614629174706176 := by decide
  have hd : (0 : Int) < q.den := by have := q.den_pos; omega
  have hD' : (((2 ^ PRC : Nat) * 1208925819614629174706176 : Nat) : Int) =
      1208925819614629174706176 * 1208925819614629174706176 := by decide
  have h := Int.lt_ediv_add_one_mul_self (q.num * ((2 ^ PRC : Nat) : Int)) hd
  generalize q.num * ((2 ^ PRC : Nat) : Int) / (q.den : Int) = E at h ⊢
  rw [hD', hD] at *
  have h' : q.num * 1208925819614629174706176 ≤ (E + 1) * q.den := Int.le_of_lt h
  have h'' := Int.mul_le_mul_of_nonneg_right h' (by decide : (0 : Int) ≤ 1208925819614629174706176)
  calc q.num * (1208925819614629174706176 * 1208925819614629174706176)
      = q.num * 1208925819614629174706176 * 1208925819614629174706176 := by iring
    _ ≤ (E + 1) * q.den * 1208925819614629174706176 := h''
    _ = (E * 1208925819614629174706176 + 1 * 1208925819614629174706176) * q.den := by iring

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
  split
  · rename_i h
    exact ⟨h.1, R.le_of_le_of_eqv (R.ofQ_le h.2) (ofQ_mul2 _ _)⟩
  · have h1 : Q.Le 1 (Q.abs q + 1) :=
      Q.le_of_eqv_of_le (by decide : Q.Eqv (0 + 1) 1) (Q.add_le_add (Q.abs_nonneg q) (Q.le_refl _))
    have h0 : Q.Le 0 (Q.abs q + 1) := Q.le_trans (by decide) h1
    refine ⟨h0, ?_⟩
    have h2 : R.Le (R.ofQ q) (R.ofQ (Q.abs q + 1)) :=
      R.ofQ_le (Q.le_trans (le_abs_self q) (Q.le_add_of_nonneg_right (by decide)))
    refine R.le_trans h2 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Q.abs q + 1))
      (e2 := .mul (.const (Q.abs q + 1)) (.const 1)) fun _ => by qev)) ?_)
    exact R.mul_le_mul_left' (R.ofQ_le h0) (R.ofQ_le h1)

/-! ## Disks -/

/-- **A disk**: a rational centre and a rational radius. -/
abbrev Dsk := CQ × Q

/-- `z` lies in the disk `d`: the radius is positive and `|z − c|² ≤ r²`. -/
def InDk (z : Cx) (d : Dsk) : Prop :=
  0 < d.2.num ∧ R.Le (normSq (z + -cqc d.1)) (R.ofQ d.2 * R.ofQ d.2)

theorem normSq_resp {z w : Cx} (h : Eqv z w) : R.Eqv (normSq z) (normSq w) :=
  R.add_respects (R.mul_respects h.1 h.1) (R.mul_respects h.2 h.2)

theorem inDk_eqv {z w : Cx} {d : Dsk} (h : Eqv z w) (hz : InDk z d) : InDk w d :=
  ⟨hz.1, R.le_of_eqv_of_le (normSq_resp (add_respects (eqv_symm h) (eqv_refl _))) hz.2⟩

/-- `x² ≤ q² ⇒ |x| ≤ q` for a rational `q > 0`. -/
theorem abs_le_of_sq_le {x : R} {q : Q} (hq : 0 < q.num) (h : R.Le (x * x) (R.ofQ q * R.ofQ q)) :
    R.Le (R.abs x) (R.ofQ q) :=
  R.le_of_sq_le_q hq (R.abs_nonneg x) (R.le_of_eqv_of_le (st_abs_sq x) h)

/-- Lagrange's identity. -/
theorem lagrange_id (a b : Cx) : R.Eqv (normSq a * normSq b)
    ((a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im) +
      (a.re * b.im + -(a.im * b.re)) * (a.re * b.im + -(a.im * b.re))) :=
  RE.eqv [a.re, a.im, b.re, b.im]
    (e1 := .mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
    (e2 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
      (.mul (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.var 2)))) (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.var 2))))))
    fun v => by qring

/-- `a·b ≤ r s` for `|a| ≤ r`, `|b| ≤ s`. -/
theorem dot_le {a b : Cx} {r s : Q} (hr : 0 < r.num) (hs : 0 < s.num)
    (ha : R.Le (normSq a) (R.ofQ r * R.ofQ r)) (hb : R.Le (normSq b) (R.ofQ s * R.ofQ s)) :
    R.Le (a.re * b.re + a.im * b.im) (R.ofQ (r * s)) := by
  have hrs : 0 < (r * s).num := qnum_mul_pos hr hs
  have h1 : R.Le ((a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im)) (normSq a * normSq b) :=
    R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [(a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im)]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
      (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))) (R.eqv_symm (lagrange_id a b))
  have h2 : R.Le (normSq a * normSq b) (R.ofQ (r * s) * R.ofQ (r * s)) :=
    R.le_trans (rmul_le2 ha hb (R.mul_self_nonneg _) (normSq_nonneg b))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const r) (.const r)) (.mul (.const s) (.const s)))
        (e2 := .mul (.const (r * s)) (.const (r * s))) fun _ => by qev))
  exact R.le_trans (R.le_abs_self' _) (abs_le_of_sq_le hrs (R.le_trans h1 h2))

/-- **The triangle inequality in `normSq` form.** -/
theorem normSq_add_le {a b : Cx} {r s : Q} (hr : 0 < r.num) (hs : 0 < s.num)
    (ha : R.Le (normSq a) (R.ofQ r * R.ofQ r)) (hb : R.Le (normSq b) (R.ofQ s * R.ofQ s)) :
    R.Le (normSq (a + b)) (R.ofQ (r + s) * R.ofQ (r + s)) := by
  have hd := dot_le hr hs ha hb
  have e1 : R.Eqv (normSq (a + b))
      (normSq a + normSq b + ((a.re * b.re + a.im * b.im) + (a.re * b.re + a.im * b.im))) :=
    RE.eqv [a.re, a.im, b.re, b.im]
      (e1 := .add (.mul (.add (.var 0) (.var 2)) (.add (.var 0) (.var 2))) (.mul (.add (.var 1) (.var 3)) (.add (.var 1) (.var 3))))
      (e2 := .add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
        (.add (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))))
      fun v => by qringc
  have h2 : R.Le (normSq a + normSq b + ((a.re * b.re + a.im * b.im) + (a.re * b.re + a.im * b.im)))
      (R.ofQ r * R.ofQ r + R.ofQ s * R.ofQ s + (R.ofQ (r * s) + R.ofQ (r * s))) :=
    R.add_le_add (R.add_le_add ha hb) (R.add_le_add hd hd)
  have e2 : R.Eqv (R.ofQ r * R.ofQ r + R.ofQ s * R.ofQ s + (R.ofQ (r * s) + R.ofQ (r * s))) (R.ofQ (r + s) * R.ofQ (r + s)) :=
    RE.eqv [] (e1 := .add (.add (.mul (.const r) (.const r)) (.mul (.const s) (.const s))) (.add (.const (r * s)) (.const (r * s))))
      (e2 := .mul (.const (r + s)) (.const (r + s))) fun _ => by qev
  exact R.le_of_eqv_of_le e1 (R.le_of_le_of_eqv h2 e2)

/-- `|c|² = c₁² + c₂²` for a rational complex number. -/
abbrev cnsq (c : CQ) : Q := c.1 * c.1 + c.2 * c.2

theorem normSq_cqc (c : CQ) : R.Eqv (normSq (cqc c)) (R.ofQ (cnsq c)) :=
  RE.eqv [] (e1 := .add (.mul (.const c.1) (.const c.1)) (.mul (.const c.2) (.const c.2))) (e2 := .const (cnsq c))
    fun _ => by qev

/-- The modulus bound of a rational complex number, made positive. -/
abbrev modUb (c : CQ) : Q := sqrtUb (cnsq c) + dy 1

theorem modUb_pos (c : CQ) : 0 < (modUb c).num :=
  qnum_add_pos' (num_nonneg_of_le (sqrtUb_spec (cnsq c)).1) (by decide)

theorem modUb_spec (c : CQ) : R.Le (normSq (cqc c)) (R.ofQ (modUb c) * R.ofQ (modUb c)) := by
  obtain ⟨h0, h⟩ := sqrtUb_spec (cnsq c)
  have hle : Q.Le (sqrtUb (cnsq c)) (modUb c) := Q.le_add_of_nonneg_right (by decide)
  exact R.le_trans (R.le_of_eqv (normSq_cqc c)) (R.le_trans h (rmul_le2 (R.ofQ_le hle) (R.ofQ_le hle)
    (R.ofQ_le (Q.le_trans h0 hle)) (R.ofQ_le h0)))

/-- `normSq (c·e) ≤ (u r)²` for `normSq c ≤ u²`, `normSq e ≤ r²`. -/
theorem normSq_mul_le {c e : Cx} {u r : Q} (hu : Q.Le 0 u) (hc : R.Le (normSq c) (R.ofQ u * R.ofQ u))
    (he : R.Le (normSq e) (R.ofQ r * R.ofQ r)) : R.Le (normSq (c * e)) (R.ofQ (u * r) * R.ofQ (u * r)) :=
  R.le_trans (R.le_of_eqv (normSq_mul c e)) (R.le_trans (rmul_le2 hc he (R.mul_nonneg (R.ofQ_le hu) (R.ofQ_le hu))
    (normSq_nonneg e)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const u) (.const u)) (.mul (.const r) (.const r)))
      (e2 := .mul (.const (u * r)) (.const (u * r))) fun _ => by qev)))

/-! ## The operations -/

/-- The sum of disks. -/
def dkAdd (d e : Dsk) : Dsk := (qcAdd d.1 e.1, d.2 + e.2)

theorem inDk_add {z w : Cx} {d e : Dsk} (hz : InDk z d) (hw : InDk w e) : InDk (z + w) (dkAdd d e) := by
  refine ⟨?_, ?_⟩
  · show 0 < (d.2 + e.2).num
    exact qnum_add_pos hz.1 hw.1
  have e1 : Eqv (z + w + -cqc (qcAdd d.1 e.1)) ((z + -cqc d.1) + (w + -cqc e.1)) := by
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects (qcAdd_spec _ _))) ?_
    exact ⟨RE.eqv [z.re, w.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.const d.1.1) (.const e.1.1))))
        (e2 := .add (.add (.var 0) (.neg (.const d.1.1))) (.add (.var 1) (.neg (.const e.1.1)))) fun v => by qringc,
      RE.eqv [z.im, w.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.const d.1.2) (.const e.1.2))))
        (e2 := .add (.add (.var 0) (.neg (.const d.1.2))) (.add (.var 1) (.neg (.const e.1.2)))) fun v => by qringc⟩
  exact R.le_of_eqv_of_le (normSq_resp e1) (normSq_add_le hz.1 hw.1 hz.2 hw.2)

/-- The product with a rational complex constant: the radius scales by the modulus bound. -/
def dkMulC (c : CQ) (d : Dsk) : Dsk := (qcMul c d.1, modUb c * d.2)

theorem inDk_mulC {z : Cx} {d : Dsk} (c : CQ) (hz : InDk z d) : InDk (cqc c * z) (dkMulC c d) := by
  refine ⟨?_, ?_⟩
  · show 0 < (modUb c * d.2).num
    exact qnum_mul_pos (modUb_pos c) hz.1
  have e1 : Eqv (cqc c * z + -cqc (qcMul c d.1)) (cqc c * (z + -cqc d.1)) := by
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects (qcMul_spec _ _))) ?_
    exact ⟨RE.eqv [z.re, z.im]
        (e1 := .add (.add (.mul (.const c.1) (.var 0)) (.neg (.mul (.const c.2) (.var 1))))
          (.neg (.add (.mul (.const c.1) (.const d.1.1)) (.neg (.mul (.const c.2) (.const d.1.2))))))
        (e2 := .add (.mul (.const c.1) (.add (.var 0) (.neg (.const d.1.1)))) (.neg (.mul (.const c.2) (.add (.var 1) (.neg (.const d.1.2))))))
        fun v => by qringc,
      RE.eqv [z.re, z.im]
        (e1 := .add (.add (.mul (.const c.1) (.var 1)) (.mul (.const c.2) (.var 0)))
          (.neg (.add (.mul (.const c.1) (.const d.1.2)) (.mul (.const c.2) (.const d.1.1)))))
        (e2 := .add (.mul (.const c.1) (.add (.var 1) (.neg (.const d.1.2)))) (.mul (.const c.2) (.add (.var 0) (.neg (.const d.1.1)))))
        fun v => by qringc⟩
  exact R.le_of_eqv_of_le (normSq_resp e1)
    (normSq_mul_le (qle_zero_of_num (modUb_pos c)) (modUb_spec c) hz.2)

/-- The product of disks: `z w − c c' = c (w − c') + (z − c) w` with `|w| ≤ |c'| + s`. -/
def dkMul (d e : Dsk) : Dsk := (qcMul d.1 e.1, modUb d.1 * e.2 + d.2 * (modUb e.1 + e.2))

theorem inDk_mul {z w : Cx} {d e : Dsk} (hz : InDk z d) (hw : InDk w e) : InDk (z * w) (dkMul d e) := by
  refine ⟨?_, ?_⟩
  · show 0 < (modUb d.1 * e.2 + d.2 * (modUb e.1 + e.2)).num
    exact qnum_add_pos (qnum_mul_pos (modUb_pos _) hw.1) (qnum_mul_pos hz.1 (qnum_add_pos (modUb_pos _) hw.1))
  have e1 : Eqv (z * w + -cqc (qcMul d.1 e.1)) (cqc d.1 * (w + -cqc e.1) + (z + -cqc d.1) * w) := by
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects (qcMul_spec _ _))) ?_
    exact ⟨RE.eqv [z.re, z.im, w.re, w.im]
        (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
          (.neg (.add (.mul (.const d.1.1) (.const e.1.1)) (.neg (.mul (.const d.1.2) (.const e.1.2))))))
        (e2 := .add (.add (.mul (.const d.1.1) (.add (.var 2) (.neg (.const e.1.1))))
            (.neg (.mul (.const d.1.2) (.add (.var 3) (.neg (.const e.1.2))))))
          (.add (.mul (.add (.var 0) (.neg (.const d.1.1))) (.var 2)) (.neg (.mul (.add (.var 1) (.neg (.const d.1.2))) (.var 3)))))
        fun v => by qringc,
      RE.eqv [z.re, z.im, w.re, w.im]
        (e1 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
          (.neg (.add (.mul (.const d.1.1) (.const e.1.2)) (.mul (.const d.1.2) (.const e.1.1)))))
        (e2 := .add (.add (.mul (.const d.1.1) (.add (.var 3) (.neg (.const e.1.2))))
            (.mul (.const d.1.2) (.add (.var 2) (.neg (.const e.1.1)))))
          (.add (.mul (.add (.var 0) (.neg (.const d.1.1))) (.var 3)) (.mul (.add (.var 1) (.neg (.const d.1.2))) (.var 2))))
        fun v => by qringc⟩
  have hw' : R.Le (normSq w) (R.ofQ (modUb e.1 + e.2) * R.ofQ (modUb e.1 + e.2)) := by
    have h := normSq_add_le (modUb_pos e.1) hw.1 (modUb_spec e.1) hw.2
    refine R.le_of_eqv_of_le (normSq_resp ⟨?_, ?_⟩) h
    · exact RE.eqv [w.re] (e1 := .var 0) (e2 := .add (.const e.1.1) (.add (.var 0) (.neg (.const e.1.1)))) fun v => by qringc
    · exact RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.const e.1.2) (.add (.var 0) (.neg (.const e.1.2)))) fun v => by qringc
  have hA := normSq_mul_le (qle_zero_of_num (modUb_pos d.1)) (modUb_spec d.1) hw.2
  have hB := normSq_mul_le (qle_zero_of_num hz.1) hz.2 hw'
  exact R.le_of_eqv_of_le (normSq_resp e1) (normSq_add_le (qnum_mul_pos (modUb_pos _) hw.1)
    (qnum_mul_pos hz.1 (qnum_add_pos (modUb_pos _) hw.1)) hA hB)

theorem sq_le_of_in {x : R} {e : Q} (h0 : R.Le (R.ofQ 0) x) (h1 : R.Le x (R.ofQ e)) :
    R.Le (x * x) (R.ofQ e * R.ofQ e) :=
  rmul_le2 h1 h1 (R.le_trans h0 h1) h0

theorem rdn_in (q : Q) : R.Le (R.ofQ 0) (R.ofQ q + -R.ofQ (rdn PRC q)) ∧ R.Le (R.ofQ q + -R.ofQ (rdn PRC q)) (R.ofQ (dy 1)) :=
  ⟨R.sub_nonneg (R.ofQ_le (rdn_le _ _)),
   R.le_of_le_of_eqv (zx_sub_hi (R.ofQ_le (rdn_err q)) (R.le_refl _))
     (RE.eqv [] (e1 := .add (.add (.const (rdn PRC q)) (.const (dy 1))) (.neg (.const (rdn PRC q)))) (e2 := .const (dy 1))
       fun _ => by qringc)⟩

/-- **Rounding the centre** to `2^{−PRC}`, the error added to the radius. -/
def dkRound (d : Dsk) : Dsk := ((rdn PRC d.1.1, rdn PRC d.1.2), rup PRC (d.2 + (dy 1 + dy 1)))

theorem inDk_round {z : Cx} {d : Dsk} (hz : InDk z d) : InDk z (dkRound d) := by
  refine ⟨?_, ?_⟩
  · show 0 < (rup PRC (d.2 + (dy 1 + dy 1))).num
    exact qnum_rup_pos (qnum_add_pos hz.1 (by decide))
  have e1 : Eqv (z + -cqc (rdn PRC d.1.1, rdn PRC d.1.2))
      ((z + -cqc d.1) + (cqc d.1 + -cqc (rdn PRC d.1.1, rdn PRC d.1.2))) :=
    ⟨RE.eqv [z.re] (e1 := .add (.var 0) (.neg (.const (rdn PRC d.1.1))))
      (e2 := .add (.add (.var 0) (.neg (.const d.1.1))) (.add (.const d.1.1) (.neg (.const (rdn PRC d.1.1))))) fun v => by qringc,
     RE.eqv [z.im] (e1 := .add (.var 0) (.neg (.const (rdn PRC d.1.2))))
      (e2 := .add (.add (.var 0) (.neg (.const d.1.2))) (.add (.const d.1.2) (.neg (.const (rdn PRC d.1.2))))) fun v => by qringc⟩
  have hc : R.Le (normSq (cqc d.1 + -cqc (rdn PRC d.1.1, rdn PRC d.1.2))) (R.ofQ (dy 1 + dy 1) * R.ofQ (dy 1 + dy 1)) := by
    have h1 := rdn_in d.1.1
    have h2 := rdn_in d.1.2
    have hA := sq_le_of_in h1.1 h1.2
    have hB := sq_le_of_in h2.1 h2.2
    show R.Le ((R.ofQ d.1.1 + -R.ofQ (rdn PRC d.1.1)) * (R.ofQ d.1.1 + -R.ofQ (rdn PRC d.1.1)) +
      (R.ofQ d.1.2 + -R.ofQ (rdn PRC d.1.2)) * (R.ofQ d.1.2 + -R.ofQ (rdn PRC d.1.2))) _
    refine R.le_trans (R.add_le_add hA hB) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (dy 1)) (.const (dy 1))) (.mul (.const (dy 1)) (.const (dy 1))))
      (e2 := .const (dy 1 * dy 1 + dy 1 * dy 1)) fun _ => by qev)) ?_
    exact R.le_trans (R.ofQ_le (by decide : Q.Le (dy 1 * dy 1 + dy 1 * dy 1) ((dy 1 + dy 1) * (dy 1 + dy 1))))
      (R.le_of_eqv (ofQ_mul2 _ _))
  have h := normSq_add_le hz.1 (by decide) hz.2 hc
  have hr : Q.Le (d.2 + (dy 1 + dy 1)) (rup PRC (d.2 + (dy 1 + dy 1))) := rup_ge _ _
  have h0 : Q.Le 0 (d.2 + (dy 1 + dy 1)) := qle_zero_of_num (qnum_add_pos hz.1 (by decide))
  exact R.le_of_eqv_of_le (normSq_resp e1) (R.le_trans h (rmul_le2 (R.ofQ_le hr) (R.ofQ_le hr)
    (R.ofQ_le (Q.le_trans h0 hr)) (R.ofQ_le h0)))

/-- A box as a disk around its lower corner. -/
def dkOfZB (b : ZBox) : Dsk := ((b.1.1, b.2.1), Q.abs (b.1.2 + -b.1.1) + Q.abs (b.2.2 + -b.2.1) + dy 1)

theorem inDk_ofZB {z : Cx} {b : ZBox} (hz : InZB z b) : InDk z (dkOfZB b) := by
  refine ⟨?_, ?_⟩
  · show 0 < (Q.abs (b.1.2 + -b.1.1) + Q.abs (b.2.2 + -b.2.1) + dy 1).num
    exact qnum_add_pos' (num_nonneg_of_le (Q.add_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _))) (by decide)
  have h1 : R.Le (R.abs (z.re + -R.ofQ b.1.1)) (R.ofQ (Q.abs (b.1.2 + -b.1.1))) :=
    R.le_trans (R.le_of_eqv_of_le (R.abs_of_nonneg (R.sub_nonneg hz.1)) (zx_sub_hi hz.2.1 (R.le_refl _)))
      (R.ofQ_le (le_abs_self _))
  have h2 : R.Le (R.abs (z.im + -R.ofQ b.2.1)) (R.ofQ (Q.abs (b.2.2 + -b.2.1))) :=
    R.le_trans (R.le_of_eqv_of_le (R.abs_of_nonneg (R.sub_nonneg hz.2.2.1)) (zx_sub_hi hz.2.2.2 (R.le_refl _)))
      (R.ofQ_le (le_abs_self _))
  have hn : R.Le (norm (z + -cqc (b.1.1, b.2.1))) (R.ofQ (Q.abs (b.1.2 + -b.1.1) + Q.abs (b.2.2 + -b.2.1) + dy 1)) := by
    show R.Le (R.abs (z.re + -R.ofQ b.1.1) + R.abs (z.im + -R.ofQ b.2.1)) _
    exact R.le_trans (R.add_le_add h1 h2) (R.le_trans (R.le_of_eqv R.ofQ_add)
      (R.ofQ_le (Q.le_add_of_nonneg_right (by decide))))
  exact R.le_trans (normSq_le_norm_sq _) (sq_le_of_in (norm_nonneg _) hn)

/-- A disk as a box. -/
def dkBox (d : Dsk) : ZBox := ((d.1.1 + -d.2, d.1.1 + d.2), (d.1.2 + -d.2, d.1.2 + d.2))

theorem re_sq_le_normSq (u : Cx) : R.Le (u.re * u.re) (normSq u) :=
  R.le_trans (R.le_of_eqv (RE.eqv [u.re * u.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))

theorem im_sq_le_normSq (u : Cx) : R.Le (u.im * u.im) (normSq u) :=
  R.le_trans (R.le_of_eqv (RE.eqv [u.im * u.im] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qringc))
    (R.add_le_add (R.mul_self_nonneg _) (R.le_refl _))

theorem iv_of_abs {x : R} {c r : Q} (h : R.Le (R.abs (x + -R.ofQ c)) (R.ofQ r)) :
    R.Le (R.ofQ (c + -r)) x ∧ R.Le x (R.ofQ (c + r)) :=
  ⟨R.le_of_eqv_of_le (R.eqv_symm (ofQ_sub_eqv _ _)) (le_shift_lo (R.le_of_abs_add (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) h))),
   R.le_of_le_of_eqv (R.le_of_abs_add h) R.ofQ_add⟩

theorem inDk_box {z : Cx} {d : Dsk} (hz : InDk z d) : InZB z (dkBox d) := by
  have hre : R.Le (R.abs (z.re + -R.ofQ d.1.1)) (R.ofQ d.2) :=
    abs_le_of_sq_le hz.1 (R.le_trans (re_sq_le_normSq (z + -cqc d.1)) hz.2)
  have him : R.Le (R.abs (z.im + -R.ofQ d.1.2)) (R.ofQ d.2) :=
    abs_le_of_sq_le hz.1 (R.le_trans (im_sq_le_normSq (z + -cqc d.1)) hz.2)
  exact ⟨(iv_of_abs hre).1, (iv_of_abs hre).2, (iv_of_abs him).1, (iv_of_abs him).2⟩

/-- `‖z‖ ≤ e` puts `z` in the disk of radius `e` about `0`. -/
theorem inDk_of_norm {z : Cx} {e : Q} (he : 0 < e.num) (h : R.Le (norm z) (R.ofQ e)) : InDk z (qc0, e) :=
  ⟨he, R.le_of_eqv_of_le (normSq_resp ⟨RE.eqv [z.re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qringc,
      RE.eqv [z.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qringc⟩)
    (R.le_trans (normSq_le_norm_sq z) (sq_le_of_in (norm_nonneg z) h))⟩

/-! ## Kummer's chain in disks -/

/-- `kumD bl bel iw K m` contains `L(w + (K − m))`, from `‖L(w+K)‖ ≤ 48`. -/
def kumD (bl bel : Dsk) (iw : Nat → CQ) (K : Nat) : Nat → Dsk
  | 0 => (qc0, mq 48)
  | m + 1 => dkRound (dkMulC (iw (K - (m + 1))) (dkAdd bel (dkMul bl (kumD bl bel iw K m))))

/-- **Kummer's chain in disks.** -/
theorem kumD_chain {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (n : Nat) {bl bel : Dsk} {iw : Nat → CQ} {K : Nat}
    (hK : 1 ≤ K) (hbl : InDk (lamRS n φ) bl) (hbel : InDk (exp (-lamRS n φ)) bel)
    (hiw : ∀ k, k < K → Eqv (cqc (iw k) * cqc (wkq t k)) (ofR (R.ofQ 1))) :
    ∀ m k, k + m = K →
      InDk (Lneg (wk (wLine (R.ofQ t)) k) (lamRS n φ) (re_shift (wLine_hd (R.ofQ t)) k) (lamRS_re_ge hc hφ n))
        (kumD bl bel iw K m)
  | 0, k, hk => by
    have hkK : k = K := by omega
    subst hkK
    exact inDk_of_norm (by decide) (Lneg_bd _ _ (wk_re_ge_one hK))
  | m + 1, k, hk => by
    have ih := kumD_chain hc hφ n hK hbl hbel hiw m (k + 1) (by omega)
    have hrec := Lneg_rec (re_shift (wLine_hd (R.ofQ t)) k) (zstrip_succ k) (lamRS_re_ge hc hφ n)
    have hnext := Lneg_resp (eqv_symm (wk_succ (wLine (R.ofQ t)) k)) (zstrip_succ k) (re_shift (wLine_hd (R.ofQ t)) (k + 1))
      (lamRS_re_ge hc hφ n)
    have hsum : InDk (exp (-lamRS n φ) + lamRS n φ * Lneg (wk (wLine (R.ofQ t)) k + ofR (R.ofQ 1)) (lamRS n φ) (zstrip_succ k)
        (lamRS_re_ge hc hφ n)) (dkAdd bel (dkMul bl (kumD bl bel iw K m))) :=
      inDk_add hbel (inDk_mul hbl (inDk_eqv (eqv_symm hnext) ih))
    have hone := hiw k (by omega)
    have e : Eqv (Lneg (wk (wLine (R.ofQ t)) k) (lamRS n φ) (re_shift (wLine_hd (R.ofQ t)) k) (lamRS_re_ge hc hφ n))
        (cqc (iw k) * (exp (-lamRS n φ) + lamRS n φ * Lneg (wk (wLine (R.ofQ t)) k + ofR (R.ofQ 1)) (lamRS n φ) (zstrip_succ k)
          (lamRS_re_ge hc hφ n))) := by
      refine eqv_trans (eqv_symm (one_mul_eqv' _)) (eqv_trans (mul_respects (eqv_symm hone) (eqv_refl _)) ?_)
      refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (eqv_symm (wk_cq t k))) (eqv_refl _)) ?_
      exact eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl _) hrec)
    have hidx : K - (m + 1) = k := by omega
    show InDk _ (dkRound (dkMulC (iw (K - (m + 1))) (dkAdd bel (dkMul bl (kumD bl bel iw K m)))))
    rw [hidx]
    exact inDk_round (inDk_eqv (eqv_symm e) (inDk_mulC _ hsum))

/-- **The term by Kummer's chain in disks**: `Tₙ ∈ mainB − dkBox (kumD K)`, the disks of `λₙ`, `e^{−λₙ}` from their boxes. -/
theorem term_kumD {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) (D : PhaseD)
    (hD : phOK t D = true) {cI : Q × Q} (hC : InIv cStir cI) {n : Nat} {lI : Q × Q} (hl : InIv (R.lnat n) lI) (neg : Bool)
    (kM : Nat) (hkM : expBoxOK (mReI t φ D lI) (if neg then ivNegR (mImI t φ D lI) else mImI t φ D lI) kM = true)
    {bl bel : ZBox} {iw : Nat → CQ} {K : Nat} (hK : 1 ≤ K) (hbl : InZB (lamRS n φ) bl) (hbel : InZB (exp (-lamRS n φ)) bel)
    (hiw : ∀ k, k < K → Eqv (cqc (iw k) * cqc (wkq t k)) (ofR (R.ofQ 1))) :
    InZB (Tint (wLine (R.ofQ t)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))
      (zbAdd (mainB t φ D cI lI neg kM) (zbNeg (dkBox (kumD (dkOfZB bl) (dkOfZB bel) iw K K)))) := by
  have hL := kumD_chain hc hφ n hK (inDk_ofZB hbl) (inDk_ofZB hbel) hiw K 0 (by omega)
  have hL' : InDk (Lneg (wLine (R.ofQ t)) (lamRS n φ) (wLine_hd (R.ofQ t)) (lamRS_re_ge hc hφ n))
      (kumD (dkOfZB bl) (dkOfZB bel) iw K K) :=
    inDk_eqv (Lneg_resp (wk_zero _) _ _ _) hL
  exact inZB_eqv (eqv_symm (Tint_main hc hφ hbB n)) (inZB_add (main_box D hD hC hl neg kM hkM) (inZB_neg (inDk_box hL')))

/-! ## The asymptotic chain in disks -/

/-- `asyD bel binv t K e m` contains `T(w − (K − m))`, from `‖T(w−K)‖ ≤ e`. -/
def asyD (bel binv : Dsk) (t : Q) (K : Nat) (e : Q) : Nat → Dsk
  | 0 => (qc0, e)
  | m + 1 => dkRound (dkMul binv (dkAdd bel (dkMulC (wmq t (K - m)) (asyD bel binv t K e m))))

/-- **The asymptotic chain in disks.** -/
theorem asyD_chain {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (n : Nat) {bel binv : Dsk} {K : Nat} {e : Q}
    (hK : 2 ≤ K) (hbel : InDk (exp (-lamRS n φ)) bel)
    (hbinv : InDk (inv (lamRS n φ) (apart_of_re (lamRS_re_ge hc hφ n))) binv) (he0 : 0 < e.num)
    (he : R.Le (R.ofQ (mq 48) * R.exp (-(lamRS n φ).re)) (R.ofQ e)) :
    ∀ m k, k + m = K →
      InDk (Tint (wm (wLine (R.ofQ t)) k) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) (asyD bel binv t K e m)
  | 0, k, hk => by
    have hkK : k = K := by omega
    subst hkK
    exact inDk_of_norm he0 (R.le_trans (Tint_bd _ _ (wm_re_le hK)) he)
  | m + 1, k, hk => by
    have ih := asyD_chain (t := t) hc hφ n hK hbel hbinv he0 he m (k + 1) (by omega)
    have hrec := Tint_rec (norm_le_cxM (wm (wLine (R.ofQ t)) k)) (norm_le_cxM (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)))
      (lamRS_re_ge hc hφ n)
    have hnext := Tint_resp (wm_succ t k) (eqv_refl (lamRS n φ)) (norm_le_cxM _) (norm_le_cxM (cqc (wmq t (k + 1))))
      (lamRS_re_ge hc hφ n) (lamRS_re_ge hc hφ n)
    have hnext' : Eqv (Tint (cqc (wmq t (k + 1))) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))
        (Tint (wm (wLine (R.ofQ t)) (k + 1)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) :=
      Tint_resp (eqv_symm (wm_succ' t k)) (eqv_refl _) _ _ _ _
    have hsum : InDk (exp (-lamRS n φ) + (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) *
        Tint (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))
        (dkAdd bel (dkMulC (wmq t (k + 1)) (asyD bel binv t K e m))) :=
      inDk_add hbel (inDk_eqv (mul_respects (eqv_symm (wm_succ t k)) (eqv_symm (eqv_trans hnext hnext')))
        (inDk_mulC _ ih))
    have hone : Eqv (inv (lamRS n φ) (apart_of_re (lamRS_re_ge hc hφ n)) * lamRS n φ) (ofR (R.ofQ 1)) :=
      eqv_trans (mul_comm _ _) (mul_inv _ _)
    have e2 : Eqv (Tint (wm (wLine (R.ofQ t)) k) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))
        (inv (lamRS n φ) (apart_of_re (lamRS_re_ge hc hφ n)) * (exp (-lamRS n φ) + (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) *
          Tint (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))) := by
      refine eqv_trans (eqv_symm (one_mul_eqv' _)) (eqv_trans (mul_respects (eqv_symm hone) (eqv_refl _)) ?_)
      exact eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl _) hrec)
    have hidx : K - m = k + 1 := by omega
    show InDk _ (dkRound (dkMul binv (dkAdd bel (dkMulC (wmq t (K - m)) (asyD bel binv t K e m)))))
    rw [hidx]
    exact inDk_round (inDk_eqv (eqv_symm e2) (inDk_mul hbinv hsum))

/-- **The term by the asymptotic chain in disks**: `Tₙ ∈ dkBox (asyD K)`. -/
theorem term_asyD {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (n : Nat) {bel binv : ZBox} {K : Nat} {e : Q}
    (hK : 2 ≤ K) (hbel : InZB (exp (-lamRS n φ)) bel)
    (hbinv : InZB (inv (lamRS n φ) (apart_of_re (lamRS_re_ge hc hφ n))) binv) (he0 : 0 < e.num)
    (he : R.Le (R.ofQ (mq 48) * R.exp (-(lamRS n φ).re)) (R.ofQ e)) :
    InZB (Tint (wLine (R.ofQ t)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))
      (dkBox (asyD (dkOfZB bel) (dkOfZB binv) t K e K)) :=
  inDk_box (inDk_eqv (Tint_resp (wm_zero t) (eqv_refl _) _ _ _ _)
    (asyD_chain hc hφ n hK (inDk_ofZB hbel) (inDk_ofZB hbinv) he0 he K 0 (by omega)))

/-! ## Checkpointed runs

  The kernel evaluates a chain of `K` nested steps recursively, and overflows its stack beyond a hundred-odd steps
  (`t = 1000.5` needs `K = 457` for `n = 12`). The chain is cut into **segments** of `L` steps with **checkpoint disks**
  `cps[j] ∋ P(K − jL)` as data: segment `j` is one kernel call checking that the run from `cps[j]` lands inside
  `cps[j+1]` (`Cx.segOK`, disk inclusion `Cx.dkSub`), and `Cx.seg_chain` assembles the segments. -/

/-- `len` steps of `step`, from index `k0 + len − 1` down to `k0`. -/
def dkRun (step : Nat → Dsk → Dsk) (k0 : Nat) : Nat → Dsk → Dsk
  | 0, d => d
  | len + 1, d => dkRun step k0 len (step (k0 + len) d)

theorem dkRun_spec {P : Nat → Cx} {step : Nat → Dsk → Dsk} {K : Nat}
    (hstep : ∀ k d, k < K → InDk (P (k + 1)) d → InDk (P k) (step k d)) (k0 : Nat) :
    ∀ len, k0 + len ≤ K → ∀ d, InDk (P (k0 + len)) d → InDk (P k0) (dkRun step k0 len d)
  | 0, _, d, h => h
  | len + 1, hb, d, h =>
    dkRun_spec hstep k0 len (by omega) (step (k0 + len) d) (hstep (k0 + len) d (by omega) h)

/-- **Disk inclusion**: `|c − c'| + r ≤ r'`. -/
def dkSub (d e : Dsk) : Bool := decide (Q.Le (modUb (qcAdd d.1 (qcNeg e.1)) + d.2) e.2)

theorem inDk_sub {z : Cx} {d e : Dsk} (h : dkSub d e = true) (hz : InDk z d) : InDk z e := by
  simp only [dkSub, decide_eq_true_eq] at h
  have hpos : 0 < e.2.num := qnum_pos_of_le (qnum_add_pos (modUb_pos _) hz.1) h
  refine ⟨hpos, ?_⟩
  have e1 : Eqv (z + -cqc e.1) (cqc (qcAdd d.1 (qcNeg e.1)) + (z + -cqc d.1)) := by
    refine eqv_trans ?_ (add_respects (eqv_symm (eqv_trans (qcAdd_spec _ _) (add_respects (eqv_refl _) (qcNeg_spec _))))
      (eqv_refl _))
    exact ⟨RE.eqv [z.re] (e1 := .add (.var 0) (.neg (.const e.1.1)))
        (e2 := .add (.add (.const d.1.1) (.neg (.const e.1.1))) (.add (.var 0) (.neg (.const d.1.1)))) fun v => by qringc,
      RE.eqv [z.im] (e1 := .add (.var 0) (.neg (.const e.1.2)))
        (e2 := .add (.add (.const d.1.2) (.neg (.const e.1.2))) (.add (.var 0) (.neg (.const d.1.2)))) fun v => by qringc⟩
  have h2 := normSq_add_le (modUb_pos _) hz.1 (modUb_spec (qcAdd d.1 (qcNeg e.1))) hz.2
  have h0 : Q.Le 0 (modUb (qcAdd d.1 (qcNeg e.1)) + d.2) := qle_zero_of_num (qnum_add_pos (modUb_pos _) hz.1)
  exact R.le_of_eqv_of_le (normSq_resp e1) (R.le_trans h2 (rmul_le2 (R.ofQ_le h) (R.ofQ_le h)
    (R.ofQ_le (Q.le_trans h0 h)) (R.ofQ_le h0)))

/-- Segment `j` of a chain of `K` steps in blocks of `L`: the indices `[K − (j+1)L, K − jL)`, clamped at `0`. -/
abbrev segLo (K L j : Nat) : Nat := K - (j + 1) * L
abbrev segLen (K L j : Nat) : Nat := K - j * L - segLo K L j

/-- The default disk. -/
def dk0 : Dsk := (qc0, 1)

/-- The check of segment `j`: the run from checkpoint `j` lands inside checkpoint `j + 1`. -/
def segOK (step : Nat → Dsk → Dsk) (K L : Nat) (cps : List Dsk) (j : Nat) : Bool :=
  dkSub (dkRun step (segLo K L j) (segLen K L j) (cps.getD j dk0)) (cps.getD (j + 1) dk0)

/-- **The checkpointed chain**: `P(K − jL) ∈ cps[j]` from `P K ∈ cps[0]` and the segment checks below `j`. -/
theorem seg_chain {P : Nat → Cx} {step : Nat → Dsk → Dsk} {K : Nat}
    (hstep : ∀ k d, k < K → InDk (P (k + 1)) d → InDk (P k) (step k d)) {L : Nat} {cps : List Dsk}
    (h0 : InDk (P K) (cps.getD 0 dk0)) :
    ∀ j, (∀ i, i < j → segOK step K L cps i = true) → InDk (P (K - j * L)) (cps.getD j dk0)
  | 0, _ => by rw [Nat.zero_mul, Nat.sub_zero]; exact h0
  | j + 1, hs => by
    have ih := seg_chain hstep h0 j (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    have hseg := hs j (Nat.lt_succ_self j)
    have hm : (j + 1) * L = j * L + L := by rw [Nat.add_mul, Nat.one_mul]
    have hlen : segLo K L j + segLen K L j = K - j * L := by
      unfold segLen segLo; rw [hm]; generalize j * L = A; omega
    have hb : segLo K L j + segLen K L j ≤ K := by rw [hlen]; generalize j * L = A; omega
    have ih' : InDk (P (segLo K L j + segLen K L j)) (cps.getD j dk0) := by rw [hlen]; exact ih
    exact inDk_sub hseg (dkRun_spec hstep (segLo K L j) (segLen K L j) hb (cps.getD j dk0) ih')

/-- The checkpoints of a chain (for the generator): `J + 1` disks, the radii widened by `2^{−40}` for the inclusion. -/
def dkCps (step : Nat → Dsk → Dsk) (K L : Nat) (d0 : Dsk) : Nat → List Dsk
  | 0 => [d0]
  | j + 1 =>
    let l := dkCps step K L d0 j
    let d := dkRun step (segLo K L j) (segLen K L j) (l.getD j dk0)
    l ++ [(d.1, rup PRC (d.2 + dy 1099511627776))]

/-! ## The chains through checkpoints -/

/-- One Kummer step: `L(w+k) = iwₖ (e^{−λ} + λ L(w+k+1))`. -/
def kumStepD (bl bel : Dsk) (iw : Nat → CQ) (k : Nat) (d : Dsk) : Dsk :=
  dkRound (dkMulC (iw k) (dkAdd bel (dkMul bl d)))

theorem kum_step {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (n : Nat) {bl bel : Dsk} {iw : Nat → CQ}
    (hbl : InDk (lamRS n φ) bl) (hbel : InDk (exp (-lamRS n φ)) bel) (k : Nat)
    (hone : Eqv (cqc (iw k) * cqc (wkq t k)) (ofR (R.ofQ 1))) (d : Dsk)
    (ih : InDk (Lneg (wk (wLine (R.ofQ t)) (k + 1)) (lamRS n φ) (re_shift (wLine_hd (R.ofQ t)) (k + 1)) (lamRS_re_ge hc hφ n)) d) :
    InDk (Lneg (wk (wLine (R.ofQ t)) k) (lamRS n φ) (re_shift (wLine_hd (R.ofQ t)) k) (lamRS_re_ge hc hφ n))
      (kumStepD bl bel iw k d) := by
  have hrec := Lneg_rec (re_shift (wLine_hd (R.ofQ t)) k) (zstrip_succ k) (lamRS_re_ge hc hφ n)
  have hnext := Lneg_resp (eqv_symm (wk_succ (wLine (R.ofQ t)) k)) (zstrip_succ k) (re_shift (wLine_hd (R.ofQ t)) (k + 1))
    (lamRS_re_ge hc hφ n)
  have hsum : InDk (exp (-lamRS n φ) + lamRS n φ * Lneg (wk (wLine (R.ofQ t)) k + ofR (R.ofQ 1)) (lamRS n φ) (zstrip_succ k)
      (lamRS_re_ge hc hφ n)) (dkAdd bel (dkMul bl d)) :=
    inDk_add hbel (inDk_mul hbl (inDk_eqv (eqv_symm hnext) ih))
  have e : Eqv (Lneg (wk (wLine (R.ofQ t)) k) (lamRS n φ) (re_shift (wLine_hd (R.ofQ t)) k) (lamRS_re_ge hc hφ n))
      (cqc (iw k) * (exp (-lamRS n φ) + lamRS n φ * Lneg (wk (wLine (R.ofQ t)) k + ofR (R.ofQ 1)) (lamRS n φ) (zstrip_succ k)
        (lamRS_re_ge hc hφ n))) := by
    refine eqv_trans (eqv_symm (one_mul_eqv' _)) (eqv_trans (mul_respects (eqv_symm hone) (eqv_refl _)) ?_)
    refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (eqv_symm (wk_cq t k))) (eqv_refl _)) ?_
    exact eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl _) hrec)
  exact inDk_round (inDk_eqv (eqv_symm e) (inDk_mulC _ hsum))

/-- **The Kummer term through checkpoints**: `Tₙ ∈ mainB − dkBox cps[J]` for `J·L ≥ K`. -/
theorem term_kumS {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) (D : PhaseD)
    (hD : phOK t D = true) {cI : Q × Q} (hC : InIv cStir cI) {n : Nat} {lI : Q × Q} (hl : InIv (R.lnat n) lI) (neg : Bool)
    (kM : Nat) (hkM : expBoxOK (mReI t φ D lI) (if neg then ivNegR (mImI t φ D lI) else mImI t φ D lI) kM = true)
    {bl bel : ZBox} {iw : Nat → CQ} {K : Nat} (hK : 1 ≤ K) (hbl : InZB (lamRS n φ) bl) (hbel : InZB (exp (-lamRS n φ)) bel)
    (hiw : ∀ k, k < K → Eqv (cqc (iw k) * cqc (wkq t k)) (ofR (R.ofQ 1))) {L J : Nat} {cps : List Dsk}
    (hJ : K ≤ J * L) (h0 : dkSub (qc0, mq 48) (cps.getD 0 dk0) = true)
    (hs : ∀ i, i < J → segOK (kumStepD (dkOfZB bl) (dkOfZB bel) iw) K L cps i = true) :
    InZB (Tint (wLine (R.ofQ t)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))
      (zbAdd (mainB t φ D cI lI neg kM) (zbNeg (dkBox (cps.getD J dk0)))) := by
  have hinit : InDk (Lneg (wk (wLine (R.ofQ t)) K) (lamRS n φ) (re_shift (wLine_hd (R.ofQ t)) K) (lamRS_re_ge hc hφ n))
      (cps.getD 0 dk0) :=
    inDk_sub h0 (inDk_of_norm (by decide) (Lneg_bd _ _ (wk_re_ge_one hK)))
  have hch := seg_chain (P := fun k => Lneg (wk (wLine (R.ofQ t)) k) (lamRS n φ) (re_shift (wLine_hd (R.ofQ t)) k)
    (lamRS_re_ge hc hφ n)) (fun k d hk ih => kum_step hc hφ n (inDk_ofZB hbl) (inDk_ofZB hbel) k (hiw k hk) d ih) hinit J hs
  have hz : K - J * L = 0 := by generalize J * L = A at hJ ⊢; omega
  rw [hz] at hch
  have hL' : InDk (Lneg (wLine (R.ofQ t)) (lamRS n φ) (wLine_hd (R.ofQ t)) (lamRS_re_ge hc hφ n)) (cps.getD J dk0) :=
    inDk_eqv (Lneg_resp (wk_zero _) _ _ _) hch
  exact inZB_eqv (eqv_symm (Tint_main hc hφ hbB n)) (inZB_add (main_box D hD hC hl neg kM hkM) (inZB_neg (inDk_box hL')))

/-- One asymptotic step: `T(w−k) = λ^{−1} (e^{−λ} + (w−k−1) T(w−k−1))`. -/
def asyStepD (bel binv : Dsk) (t : Q) (k : Nat) (d : Dsk) : Dsk :=
  dkRound (dkMul binv (dkAdd bel (dkMulC (wmq t (k + 1)) d)))

theorem asy_step {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (n : Nat) {bel binv : Dsk}
    (hbel : InDk (exp (-lamRS n φ)) bel)
    (hbinv : InDk (inv (lamRS n φ) (apart_of_re (lamRS_re_ge hc hφ n))) binv) (k : Nat) (d : Dsk)
    (ih : InDk (Tint (wm (wLine (R.ofQ t)) (k + 1)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) d) :
    InDk (Tint (wm (wLine (R.ofQ t)) k) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) (asyStepD bel binv t k d) := by
  have hrec := Tint_rec (norm_le_cxM (wm (wLine (R.ofQ t)) k)) (norm_le_cxM (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)))
    (lamRS_re_ge hc hφ n)
  have hnext := Tint_resp (wm_succ t k) (eqv_refl (lamRS n φ)) (norm_le_cxM _) (norm_le_cxM (cqc (wmq t (k + 1))))
    (lamRS_re_ge hc hφ n) (lamRS_re_ge hc hφ n)
  have hnext' : Eqv (Tint (cqc (wmq t (k + 1))) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))
      (Tint (wm (wLine (R.ofQ t)) (k + 1)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) :=
    Tint_resp (eqv_symm (wm_succ' t k)) (eqv_refl _) _ _ _ _
  have hsum : InDk (exp (-lamRS n φ) + (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) *
      Tint (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))
      (dkAdd bel (dkMulC (wmq t (k + 1)) d)) :=
    inDk_add hbel (inDk_eqv (mul_respects (eqv_symm (wm_succ t k)) (eqv_symm (eqv_trans hnext hnext'))) (inDk_mulC _ ih))
  have hone : Eqv (inv (lamRS n φ) (apart_of_re (lamRS_re_ge hc hφ n)) * lamRS n φ) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_comm _ _) (mul_inv _ _)
  have e2 : Eqv (Tint (wm (wLine (R.ofQ t)) k) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))
      (inv (lamRS n φ) (apart_of_re (lamRS_re_ge hc hφ n)) * (exp (-lamRS n φ) + (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) *
        Tint (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))) := by
    refine eqv_trans (eqv_symm (one_mul_eqv' _)) (eqv_trans (mul_respects (eqv_symm hone) (eqv_refl _)) ?_)
    exact eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl _) hrec)
  exact inDk_round (inDk_eqv (eqv_symm e2) (inDk_mul hbinv hsum))

/-- **The asymptotic term through checkpoints**: `Tₙ ∈ dkBox cps[J]` for `J·L ≥ K`. -/
theorem term_asyS {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (n : Nat) {bel binv : ZBox} {K : Nat} {e : Q}
    (hK : 2 ≤ K) (hbel : InZB (exp (-lamRS n φ)) bel)
    (hbinv : InZB (inv (lamRS n φ) (apart_of_re (lamRS_re_ge hc hφ n))) binv) (he0 : 0 < e.num)
    (he : R.Le (R.ofQ (mq 48) * R.exp (-(lamRS n φ).re)) (R.ofQ e)) {L J : Nat} {cps : List Dsk}
    (hJ : K ≤ J * L) (h0 : dkSub (qc0, e) (cps.getD 0 dk0) = true)
    (hs : ∀ i, i < J → segOK (asyStepD (dkOfZB bel) (dkOfZB binv) t) K L cps i = true) :
    InZB (Tint (wLine (R.ofQ t)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) (dkBox (cps.getD J dk0)) := by
  have hinit : InDk (Tint (wm (wLine (R.ofQ t)) K) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) (cps.getD 0 dk0) :=
    inDk_sub h0 (inDk_of_norm he0 (R.le_trans (Tint_bd _ _ (wm_re_le hK)) he))
  have hch := seg_chain (P := fun k => Tint (wm (wLine (R.ofQ t)) k) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))
    (fun k d _ ih => asy_step hc hφ n (inDk_ofZB hbel) (inDk_ofZB hbinv) k d ih) hinit J hs
  have hz : K - J * L = 0 := by generalize J * L = A at hJ ⊢; omega
  rw [hz] at hch
  exact inDk_box (inDk_eqv (Tint_resp (wm_zero t) (eqv_refl _) _ _ _ _) hch)

end Cx

end TDLean.Constructive
