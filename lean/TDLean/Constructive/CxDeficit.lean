/-
  TDLean.Constructive.CxDeficit -- **The deficit: zeros of `ξ` minus sign changes of `Ξ`, and RH as "deficit zero".**

  A reformulation of RH, not progress towards it. With height data `H : Cx.HData n` (a rectangle in `w = s/2`
  around `[0, 1] × [−T, T]`, the exact count `N` of the zeros of `ξ` in it as a winding number, and the `N` zeros
  as apart located points), sign changes of `Ξ(t) = ξ(¼ + it/2)` on the critical line are counted as explicit data
  and compared with `N`.

  * `Cx.SChg r`: a sign change, as data: rationals `a < b`, a direction flag and the two weak signs of `Ξ` at `a`,
    `b`, with the segment `¼ + i[a/2, b/2]` inside `r`. `Cx.SChg.ofZ`, `Cx.SChg.ofZ'`: from signs of the Hardy
    function `Z`.
  * T1 `Cx.SChg.γ`, `Cx.SChg.zero`, `Cx.SChg.lz`: a sign change carries an exact zero `γ ∈ [a, b]`, computed by
    bisection: `ξ(¼ + iγ/2) = 0`, `ζ(½ + iγ) = 0`.
  * `Cx.SList r k`: `k` sign changes on pairwise disjoint intervals with a uniform gap.
  * T2 `Cx.SList.le_count`: `k ≤ N`. `Cx.SList.deficit`: `N − k`, the zeros not accounted for by the list.
  * T3 `Cx.SList.halts`, `Cx.SList.simple`, `Cx.SList.online`: a full list (`k = N`, deficit `0`) makes the search
    of box `n` halt, its zeros are simple, and the listed zeros of `H` are on the line. `Cx.rh_of_full`: full
    lists at every height give RH.
  * T4 `Cx.SList.of_online`: if the listed zeros of `H` are on the line, there is a full list: each listed zero is
    simple (`Cx.gd_simple`), `ξ′` is purely imaginary there, and the first-order estimate gives the two signs of
    `Ξ` on a short rational interval around it (`Cx.sc_local`).
  * `Cx.deficit_iff`: given `G : Cx.GoodHeights`,
    **`RiemannHypothesis ↔ ∀ n, Nonempty (SList (G n).r (G n).N)`**; `Cx.deficit_zero_iff`: the same with
    `S.deficit (G n) = 0`.

  **What is not formalized.** `GoodHeights` (height data for every box) is a hypothesis; it is not supplied here or
  elsewhere unconditionally, and it presupposes that all zeros of `ξ` are simple (`N` apart zeros with winding
  number `2πi·N`). With a multiple zero there would be no height data above it and nothing here applies: a zero of
  even order on the line is not a sign change, so "zeros minus sign changes" would then be positive even under RH;
  this case is not treated. Nor is it shown that a full list of sign changes can be *computed* without knowing RH:
  T4 produces the sign changes from zeros that are already located on the line, and a search for `N` sign changes
  terminates if and only if they exist. Neither side of `Cx.deficit_iff` is established. RH remains open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHGood
import TDLean.Constructive.CxZetaLineZero
import TDLean.Constructive.CxXiLocNZ
import TDLean.Constructive.CxRH51
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Sign changes of `Ξ` as data -/

/-- The two weak sign conditions of a sign change of `Ξ` on `[a, b]`. `dn = false`: `Ξ(a) ≤ 0 ≤ Ξ(b)` (`Ξ` goes
up); `dn = true`: `Ξ(a) ≥ 0 ≥ Ξ(b)` (`Ξ` goes down). The Boolean records the direction as data: a `Prop`-level
disjunction could not be eliminated into the bisection. -/
def SgnChg (dn : Bool) (a b : Q) : Prop :=
  match dn with
  | false => R.Le (RXi (R.ofQ a)) (R.ofQ 0) ∧ R.Le (R.ofQ 0) (RXi (R.ofQ b))
  | true => R.Le (R.ofQ 0) (RXi (R.ofQ a)) ∧ R.Le (RXi (R.ofQ b)) (R.ofQ 0)

/-- **A sign change of `Ξ` inside the rectangle `r`** (coordinates `w = s/2`): rationals `a < b` with
`Ξ(a)`, `Ξ(b)` of weakly opposite signs in the direction `dn` (`Cx.SgnChg`), such that the segment
`¼ + i[a/2, b/2]` keeps the distance `1/(μ+1)` from the horizontal edges of `r`. -/
structure SChg (r : Rct) where
  a : Q
  b : Q
  dn : Bool
  μ : Nat
  hab : Q.Lt 0 (b + -a)
  hlo : Q.Le (r.y1 + invSucc μ) (a * invSucc 1)
  hhi : Q.Le (b * invSucc 1 + invSucc μ) r.y2
  hsgn : SgnChg dn a b

/-- A natural bound for two rationals: `|a|, |b| ≤ scB a b`. -/
def scB (a b : Q) : Nat := a.num.natAbs + b.num.natAbs

theorem sc_le_mq (x : Q) {n : Nat} (h : x.num.natAbs ≤ n) : Q.Le x (mq n) := by
  unfold Q.Le mq ofInt
  have h1 : x.num ≤ (x.num.natAbs : Int) := Int.le_natAbs
  have h2 : (n : Int) * 1 ≤ (n : Int) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.2 x.den_pos) (Int.natCast_nonneg _)
  have h3 : (x.num.natAbs : Int) ≤ (n : Int) := Int.ofNat_le.2 h
  show x.num * ((1 : Nat) : Int) ≤ (n : Int) * (x.den : Int)
  omega

theorem sc_neg_mq_le (x : Q) {n : Nat} (h : x.num.natAbs ≤ n) : Q.Le (-(mq n)) x := by
  unfold Q.Le mq ofInt
  have h1 : -(x.num.natAbs : Int) ≤ x.num := by omega
  have h2 : (n : Int) * 1 ≤ (n : Int) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.2 x.den_pos) (Int.natCast_nonneg _)
  have h3 : (x.num.natAbs : Int) ≤ (n : Int) := Int.ofNat_le.2 h
  show (-(n : Int)) * (x.den : Int) ≤ x.num * ((1 : Nat) : Int)
  have h4 : (-(n : Int)) * (x.den : Int) = -((n : Int) * (x.den : Int)) := Int.neg_mul _ _
  omega

theorem scB_lo (a b : Q) : Q.Le (-(mq (scB a b))) a := sc_neg_mq_le a (Nat.le_add_right _ _)
theorem scB_hi (a b : Q) : Q.Le b (mq (scB a b)) := sc_le_mq b (Nat.le_add_left _ _)

theorem scB_len (a b : Q) : Q.Le (b + -a) (mq (2 * scB a b + 1)) := by
  have h1 : Q.Le (-a) (mq (scB a b)) :=
    Q.le_trans (Q.neg_le_neg' (scB_lo a b)) (Q.le_of_eqv (by unfold Q.Eqv; simp only [neg_num, neg_den]; iring))
  exact Q.le_trans (Q.add_le_add (scB_hi a b) h1) (Q.le_trans (Q.le_of_eqv (mq_addQ _ _)) (mqw_mono (by omega)))

theorem sc_inv_up {a b : Q} (hab : Q.Lt 0 (b + -a)) (h : SgnChg false a b) : BInv RXi a b (a, b) :=
  ⟨hab, h.1, h.2, Q.le_refl _, Q.le_refl _⟩

theorem sc_inv_dn {a b : Q} (hab : Q.Lt 0 (b + -a)) (h : SgnChg true a b) : BInv (fun t => -RXi t) a b (a, b) :=
  ⟨hab, R.le_trans (R.neg_le_neg h.1) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)),
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qr2))
      (R.neg_le_neg h.2), Q.le_refl _, Q.le_refl _⟩

/-- The bisection limit of a sign change (`Cx.exactZ` for `Ξ` or `−Ξ`, with `Cx.xiLocNZ`). -/
def sgnZero : (dn : Bool) → (a b : Q) → Q.Lt 0 (b + -a) → SgnChg dn a b → R
  | false, a, b, hab, h => exactZ RXi (xiLocNZ (scB_lo a b) (scB_hi a b)) (sc_inv_up hab h) (scB_len a b)
  | true, a, b, hab, h => exactZ (fun t => -RXi t) (xiLocNZ' (scB_lo a b) (scB_hi a b)) (sc_inv_dn hab h) (scB_len a b)

theorem sgnZero_spec : ∀ (dn : Bool) (a b : Q) (hab : Q.Lt 0 (b + -a)) (h : SgnChg dn a b),
    R.Eqv (RXi (sgnZero dn a b hab h)) (R.ofQ 0) ∧ R.Le (R.ofQ a) (sgnZero dn a b hab h) ∧
      R.Le (sgnZero dn a b hab h) (R.ofQ b)
  | false, a, b, hab, h =>
    exact_ivt RXi (xiLocNZ (scB_lo a b) (scB_hi a b)) (sc_inv_up hab h) (scB_len a b) (scB_lo a b) (scB_hi a b)
      (xiω (scB a b + 1)) (fun k _ _ hx hy hh => RXi_uc k hx hy hh)
  | true, a, b, hab, h => by
    have hneg : ∀ u v : R, R.Eqv (R.abs (-u + -(-v))) (R.abs (u + -v)) := fun u v =>
      R.eqv_trans (R.abs_respects (RE.eqv [u, v] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
        (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qringc)) (R.abs_neg_eqv _)
    obtain ⟨h1, h2, h3⟩ := exact_ivt (fun t => -RXi t) (xiLocNZ' (scB_lo a b) (scB_hi a b)) (sc_inv_dn hab h)
      (scB_len a b) (scB_lo a b) (scB_hi a b) (xiω (scB a b + 1))
      (fun k _ _ hx hy hh => R.le_of_eqv_of_le (hneg _ _) (RXi_uc k hx hy hh))
    exact ⟨eqv0_of_neg h1, h2, h3⟩

namespace SChg

variable {r : Rct}

/-- **The zero of a sign change**: the limit of the bisection, a real number computed from the data. -/
def γ (s : SChg r) : R := sgnZero s.dn s.a s.b s.hab s.hsgn

/-- **T1.** `Ξ(γ) = 0` exactly. -/
theorem xi0 (s : SChg r) : R.Eqv (RXi s.γ) (R.ofQ 0) := (sgnZero_spec s.dn s.a s.b s.hab s.hsgn).1
theorem lo (s : SChg r) : R.Le (R.ofQ s.a) s.γ := (sgnZero_spec s.dn s.a s.b s.hab s.hsgn).2.1
theorem hi (s : SChg r) : R.Le s.γ (R.ofQ s.b) := (sgnZero_spec s.dn s.a s.b s.hab s.hsgn).2.2

/-- **T1.** The zero of `ζ` on the critical line carried by a sign change: `ζ(½ + iγ) = 0`, `a ≤ γ ≤ b`. -/
def lz (s : SChg r) : LZ s.a s.b := ⟨s.γ, s.lo, s.hi, zeta_of_xi s.xi0⟩

/-- **T1.** `ξ(¼ + iγ/2) = 0`. -/
theorem zero (s : SChg r) : Eqv (Xi (wLine s.γ)) (ofR (R.ofQ 0)) := xi_zero_lz s.lz

/-- **A sign change from the Hardy function**: `Z(a) ≥ 0 ≥ Z(b)` (then `Ξ(a) ≤ 0 ≤ Ξ(b)`,
`Cx.RXi_nonpos_of`). -/
def ofZ (a b : Q) (μ : Nat) (hab : Q.Lt 0 (b + -a)) (hlo : Q.Le (r.y1 + invSucc μ) (a * invSucc 1))
    (hhi : Q.Le (b * invSucc 1 + invSucc μ) r.y2) (ha : R.Le (R.ofQ 0) (HZ (R.ofQ a)))
    (hb : R.Le (HZ (R.ofQ b)) (R.ofQ 0)) : SChg r :=
  ⟨a, b, false, μ, hab, hlo, hhi, ⟨RXi_nonpos_of ha, RXi_nonneg_of hb⟩⟩

/-- **A sign change from the Hardy function**: `Z(a) ≤ 0 ≤ Z(b)` (then `Ξ(a) ≥ 0 ≥ Ξ(b)`). -/
def ofZ' (a b : Q) (μ : Nat) (hab : Q.Lt 0 (b + -a)) (hlo : Q.Le (r.y1 + invSucc μ) (a * invSucc 1))
    (hhi : Q.Le (b * invSucc 1 + invSucc μ) r.y2) (ha : R.Le (HZ (R.ofQ a)) (R.ofQ 0))
    (hb : R.Le (R.ofQ 0) (HZ (R.ofQ b))) : SChg r :=
  ⟨a, b, true, μ, hab, hlo, hhi, ⟨RXi_nonneg_of ha, RXi_nonpos_of hb⟩⟩

end SChg

/-! ## Sign changes as located zeros of `ξ` -/

/-- The four side gaps of the zero of a sign change, in a rectangle that contains the line `Re w = ¼` with margin. -/
theorem sc_gaps {r : Rct} (hx1 : Q.Le (r.x1 + invSucc 3) 0) (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2)
    (s : SChg r) :
    R.Le (R.ofQ r.x1 + R.ofQ (invSucc (s.μ + 3))) (wLine s.γ).re ∧
      R.Le ((wLine s.γ).re + R.ofQ (invSucc (s.μ + 3))) (R.ofQ r.x2) ∧
      R.Le (R.ofQ r.y1 + R.ofQ (invSucc (s.μ + 3))) (wLine s.γ).im ∧
      R.Le ((wLine s.γ).im + R.ofQ (invSucc (s.μ + 3))) (R.ofQ r.y2) := by
  have q3 : Q.Le (invSucc (s.μ + 3)) (invSucc 3) := invSucc_anti (Nat.le_add_left _ _)
  have qμ : Q.Le (invSucc (s.μ + 3)) (invSucc s.μ) := invSucc_anti (Nat.le_add_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show R.Le (R.ofQ r.x1 + R.ofQ (invSucc (s.μ + 3))) (R.ofQ (invSucc 3))
    exact R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _) q3)
      (Q.le_trans hx1 (invSucc_nonneg 3))))
  · show R.Le (R.ofQ (invSucc 3) + R.ofQ (invSucc (s.μ + 3))) (R.ofQ r.x2)
    exact R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_trans (Q.add_le_add (by decide) q3) hx2))
  · exact R.le_trans (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _) qμ) s.hlo)))
      (lz_im_lo s.lz)
  · exact R.le_trans (R.add_le_add (lz_im_hi s.lz) (R.ofQ_le qμ)) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le s.hhi))

/-- A point with four side gaps is in the rectangle. -/
theorem sc_in_of_gaps {r : Rct} {w : Cx} {μ' : Nat}
    (g : R.Le (R.ofQ r.x1 + R.ofQ (invSucc μ')) w.re ∧ R.Le (w.re + R.ofQ (invSucc μ')) (R.ofQ r.x2) ∧
      R.Le (R.ofQ r.y1 + R.ofQ (invSucc μ')) w.im ∧ R.Le (w.im + R.ofQ (invSucc μ')) (R.ofQ r.y2)) : r.In w :=
  have q4 : Q.Le 0 (invSucc μ') := invSucc_nonneg μ'
  ⟨⟨R.le_trans (R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right q4)) (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add)
      (R.le_refl _))) g.1,
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [w.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.ofQ_le q4))) g.2.1⟩,
   ⟨R.le_trans (R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right q4)) (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add)
      (R.le_refl _))) g.2.2.1,
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.ofQ_le q4))) g.2.2.2⟩⟩

/-- **The zero of a sign change as a located point** of the rectangle (`Cx.mod_zpt`): `¼ + iγ/2`. -/
def SChg.zpt {r : Rct} {M : Nat} (hM : r.Bd M) (hx1 : Q.Le (r.x1 + invSucc 3) 0)
    (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2) (s : SChg r) : ZPt r M :=
  mod_zpt hM (sc_in_of_gaps (sc_gaps hx1 hx2 s)) (sc_gaps hx1 hx2 s)

theorem SChg.zpt_z {r : Rct} {M : Nat} (hM : r.Bd M) (hx1 : Q.Le (r.x1 + invSucc 3) 0)
    (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2) (s : SChg r) : (s.zpt hM hx1 hx2).z = wLine s.γ := rfl

/-- `‖z − w‖ ≥ G` when `Im z ≤ hi`, `lo ≤ Im w` and `hi + G ≤ lo` (`Cx.apart_of_im_gap` with any gap). -/
theorem sc_apart {z w : Cx} {hi lo G : Q} (hz : R.Le z.im (R.ofQ hi)) (hw : R.Le (R.ofQ lo) w.im)
    (h : Q.Le (hi + G) lo) : R.Le (R.ofQ G) (norm (z + -w)) :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.ofQ hi, R.ofQ lo] (e1 := .const G)
      (e2 := .add (.add (.var 0) (.const G)) (.neg (.var 0))) fun v => by qringc)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le h)) (R.le_refl _))
      (R.le_trans (R.add_le_add hw (R.neg_le_neg hz)) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.eqv_trans
        (R.abs_respects (RE.eqv [w.im, z.im] (e1 := .add (.var 0) (.neg (.var 1)))
          (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qringc))
        (R.abs_neg_eqv _))))))) (abs_im_le (z + -w))

/-- A gap `1/(g+1)` between the intervals is a gap `1/(2g+2)` between the half-intervals. -/
theorem sc_half_gap {b a' : Q} {g : Nat} (h : Q.Le (b + invSucc g) a') :
    Q.Le (b * invSucc 1 + invSucc (2 * g + 1)) (a' * invSucc 1) :=
  Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring))
    (Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg 1) h) (Q.le_of_eqv (Q.mul_comm _ _)))

/-! ## Lists of sign changes and the deficit -/

/-- **A list of `n` sign changes of `Ξ` inside `r`**, on pairwise disjoint intervals with a uniform gap `1/(g+1)`:
for `i ≠ j`, `bᵢ + 1/(g+1) ≤ aⱼ` or `bⱼ + 1/(g+1) ≤ aᵢ`. -/
structure SList (r : Rct) (n : Nat) where
  s : ∀ i, i < n → SChg r
  g : Nat
  hgap : ∀ i j (hi : i < n) (hj : j < n), i ≠ j →
    Q.Le ((s i hi).b + invSucc g) (s j hj).a ∨ Q.Le ((s j hj).b + invSucc g) (s i hi).a

namespace SList

variable {r : Rct} {M : Nat} {k : Nat}

/-- The zeros of the list as located points; beyond the list, the points of a given table `zs0`. -/
def pts (hM : r.Bd M) (hx1 : Q.Le (r.x1 + invSucc 3) 0) (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2)
    (S : SList r k) (zs0 : Nat → ZPt r M) (i : Nat) : ZPt r M :=
  if h : i < k then (S.s i h).zpt hM hx1 hx2 else zs0 i

theorem pts_z (hM : r.Bd M) (hx1 : Q.Le (r.x1 + invSucc 3) 0) (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2)
    (S : SList r k) (zs0 : Nat → ZPt r M) {i : Nat} (h : i < k) :
    (S.pts hM hx1 hx2 zs0 i).z = wLine (S.s i h).γ := by
  unfold pts; rw [dif_pos h]; rfl

theorem pts_zero (hM : r.Bd M) (hx1 : Q.Le (r.x1 + invSucc 3) 0) (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2)
    (S : SList r k) (zs0 : Nat → ZPt r M) :
    ∀ i, i < k → Eqv (Xi (S.pts hM hx1 hx2 zs0 i).z) (ofR (R.ofQ 0)) := fun i h => by
  rw [pts_z hM hx1 hx2 S zs0 h]; exact (S.s i h).zero

theorem pts_re (hM : r.Bd M) (hx1 : Q.Le (r.x1 + invSucc 3) 0) (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2)
    (S : SList r k) (zs0 : Nat → ZPt r M) :
    ∀ i, i < k → R.Eqv (S.pts hM hx1 hx2 zs0 i).z.re (R.ofQ (invSucc 3)) := fun i h => by
  rw [pts_z hM hx1 hx2 S zs0 h]; exact R.eqv_refl _

/-- The zeros of the list are `1/(2g+2)` apart. -/
theorem pts_apart (hM : r.Bd M) (hx1 : Q.Le (r.x1 + invSucc 3) 0) (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2)
    (S : SList r k) (zs0 : Nat → ZPt r M) : ∀ i j, i < k → j < k → i ≠ j →
      R.Le (R.ofQ (invSucc (2 * S.g + 1))) (norm ((S.pts hM hx1 hx2 zs0 i).z + -(S.pts hM hx1 hx2 zs0 j).z)) := by
  intro i j hi hj hij
  rw [pts_z hM hx1 hx2 S zs0 hi, pts_z hM hx1 hx2 S zs0 hj]
  cases S.hgap i j hi hj hij with
  | inl h => exact sc_apart (lz_im_hi (S.s i hi).lz) (lz_im_lo (S.s j hj).lz) (sc_half_gap h)
  | inr h =>
    exact R.le_of_le_of_eqv (sc_apart (lz_im_hi (S.s j hj).lz) (lz_im_lo (S.s i hi).lz) (sc_half_gap h))
      (norm_sub_comm _ _)

end SList

/-- **T2. Sign changes are at most the zeros.** With height data `H` (exact count `N` of the zeros of `ξ` in the
rectangle, as a winding number), a list of `k` separated sign changes of `Ξ` inside the rectangle has `k ≤ N`:
the `k` zeros of the sign changes are `k` apart zeros of `ξ` (`Cx.wind_ge`). -/
theorem SList.le_count {n : Nat} (H : HData n) {k : Nat} (S : SList H.r k) : k ≤ H.N := by
  obtain ⟨m, hm, hwind⟩ := wind_ge H.hM H.hM1 H.hin k (xiHolo H.hM) (xiHolo (bigSq_bd H.hx0 H.hy0 _))
    (S.pts H.hM H.hx1 H.hx2 H.zs) (S.pts_zero H.hM H.hx1 H.hx2 H.zs) (S.pts_apart H.hM H.hx1 H.hx2 H.zs) H.hlow
  have e : Eqv (c2pi * ofR (R.ofQ (ofInt (m : Int)))) (c2pi * ofR (R.ofQ (ofInt (H.N : Int)))) :=
    eqv_trans (eqv_symm hwind) H.hcount
  have hmN : (m : Int) = (H.N : Int) := int_close (R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans
    (add_respects e (eqv_refl _)) (sub_self_zero _)))) (R.ofQ_le (by decide)))
  have : m = H.N := Int.ofNat.inj hmN
  exact this ▸ hm

/-- **The deficit** of a list of `k` sign changes against height data: `N − k`, the zeros of `ξ` in the rectangle
not accounted for by the list. -/
def SList.deficit {n : Nat} (H : HData n) {k : Nat} (_S : SList H.r k) : Nat := H.N - k

theorem SList.deficit_add {n : Nat} (H : HData n) {k : Nat} (S : SList H.r k) : k + S.deficit H = H.N :=
  Nat.add_sub_cancel' (S.le_count H)

theorem SList.deficit_zero {n : Nat} (H : HData n) {k : Nat} (S : SList H.r k) (h : S.deficit H = 0) : k = H.N := by
  have := S.deficit_add H; rw [h] at this; exact this

/-! ## Deficit zero: the zeros are on the line -/

/-- **The height data of a full list**: the data `H` with its table of zeros replaced by the zeros of `N` sign
changes. -/
def SList.hdata {n : Nat} (H : HData n) (S : SList H.r H.N) : HData n :=
  { H with
    A := 2 * S.g + 1
    zs := S.pts H.hM H.hx1 H.hx2 H.zs
    h0s := S.pts_zero H.hM H.hx1 H.hx2 H.zs
    hap := S.pts_apart H.hM H.hx1 H.hx2 H.zs }

/-- The zeros of a full list are on the line, by construction. -/
theorem SList.hdata_online {n : Nat} (H : HData n) (S : SList H.r H.N) : OnLine (S.hdata H) :=
  S.pts_re H.hM H.hx1 H.hx2 H.zs

/-- **T3. Deficit zero makes the search of box `n` halt**: `N` separated sign changes, `N` the exact count of the
height data, give `rhTest n k = true` at the explicit level of `Cx.kexp_pass`. -/
theorem SList.halts {n : Nat} (H : HData n) (S : SList H.r H.N) : ∃ k, rhTest n k = true :=
  ⟨_, kexp_pass (S.hdata H) (S.hdata_online H)⟩

/-- **T3. The zeros of a full list are simple**: `|ξ′(¼ + iγⱼ/2)| ≥ q > 0` (`Cx.gd_simple`). -/
theorem SList.simple {n : Nat} (H : HData n) (S : SList H.r H.N) :
    ∀ j (hj : j < H.N), ∃ q : Q, Q.Lt 0 q ∧ R.Le (R.ofQ q) (norm (Xid (wLine (S.s j hj).γ))) := fun j hj => by
  have h := gd_simple (S.hdata H) j hj
  have e : ((S.hdata H).zs j).z = wLine (S.s j hj).γ := SList.pts_z H.hM H.hx1 H.hx2 S H.zs hj
  rw [e] at h; exact h

/-- With a full list of sign changes, `ξ` has no zero off the line in the rectangle (`Cx.mod_xi_low`). -/
theorem sc_off_false {n : Nat} (H : HData n) (S : SList H.r H.N) (p : ZPt H.r H.M)
    (h0 : Eqv (Xi p.z) (ofR (R.ofQ 0))) {m : Nat}
    (hδ : R.Le (R.ofQ (invSucc (4 * m + 3))) (R.abs (p.z.re + -R.ofQ (invSucc 3)))) : False := by
  have h := mod_xi_low H.hM H.hM1 H.hin H.hx0 H.hy0 H.N (S.pts H.hM H.hx1 H.hx2 H.zs)
    (S.pts_zero H.hM H.hx1 H.hx2 H.zs) (S.pts_re H.hM H.hx1 H.hx2 H.zs) (S.pts_apart H.hM H.hx1 H.hx2 H.zs)
    H.hlow H.hcount H.hD1 H.hW (invSucc_nonneg (4 * m + 3)) (invSucc_le_one _) p hδ
  exact Q.not_lt_of_le (R.ofQ_le_reflect (R.le_trans h (R.le_of_eqv (norm_zero_eqv h0))))
    (mod_pos (2 * S.g + 1) H.N H.D H.c m)

/-- **T3. Deficit zero puts the listed zeros of the height data on the line**: the original table `H.zs`, not
only the zeros of the sign changes. -/
theorem SList.online {n : Nat} (H : HData n) (S : SList H.r H.N) : OnLine H := fun i hi => by
  refine R.le_antisymm (R.le_of_not_lt fun hl => ?_) (R.le_of_not_lt fun hl => ?_)
  · have hg := gd_gap hl
    refine sc_off_false H S (H.zs i) (H.h0s i hi) (m := hl.n) ?_
    refine R.le_trans ?_ (R.le_abs_self' _)
    refine R.le_trans ?_ (R.add_le_add hg (R.le_refl _))
    exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (4 * hl.n + 3)))
      (e2 := .add (.const (invSucc 3 + invSucc (4 * hl.n + 3))) (.neg (.const (invSucc 3)))) fun v => by qr2)
  · have hg := gd_gap2 hl
    refine sc_off_false H S (H.zs i) (H.h0s i hi) (m := hl.n) ?_
    refine R.le_trans (R.ofQ_le (invSucc_anti (show hl.n ≤ 4 * hl.n + 3 by omega))) (R.le_trans ?_ (R.neg_le_abs _))
    refine R.le_trans ?_ (R.le_trans (R.add_le_add (R.neg_le_neg hg) (R.le_refl (R.ofQ (invSucc 3)))) ?_)
    · exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc hl.n))
        (e2 := .add (.neg (.const (invSucc 3 + -invSucc hl.n))) (.const (invSucc 3))) fun v => by qr2)
    · exact R.le_of_eqv (RE.eqv [(H.zs i).z.re] (e1 := .add (.neg (.var 0)) (.const (invSucc 3)))
        (e2 := .neg (.add (.var 0) (.neg (.const (invSucc 3))))) fun v => by qr2)

/-- **Deficit zero at every height implies RH** (`Cx.rh_iff_halts`). This is the easy direction of
`Cx.deficit_iff`; it does not prove RH, since the full lists are a hypothesis. -/
theorem rh_of_full (G : GoodHeights) (h : ∀ n, Nonempty (SList (G n).r (G n).N)) : RiemannHypothesis :=
  rh_iff_halts.2 fun n => (h n).elim fun S => S.halts (G n)

/-! ## From zeros on the line to sign changes

At a simple zero `z = ¼ + iy` of `ξ` on the line, `Ξ` changes sign: `ξ′(z)` is purely imaginary there (the
real part is killed by `Ξ` being real on the line), so `|Im ξ′(z)|` has a positive rational lower bound, its sign
is decided on a rational approximation, and the first-order estimate `|Ξ(x) + Im ξ′(z)·t| ≤ ε|t|`
(`t = x/2 − y`) gives the two weak signs on a short rational interval around `2y`. -/

theorem sc_q1 {y p e d c : Q} (h1 : Q.Le y (p + -e)) (h2 : Q.Le (d + c) e) : Q.Le (y + c) (p + -d) :=
  Q.le_of_add_le_add_right (w := d) (Q.le_trans (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring))
    (Q.le_trans (Q.add_le_add h1 h2) (Q.le_of_eqv (by
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring))))

theorem sc_q2 {y p e d c : Q} (h1 : Q.Le (p + e) y) (h2 : Q.Le (d + c) e) : Q.Le ((p + d) + c) y :=
  Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring))
    (Q.le_trans (Q.add_le_add (Q.le_refl p) h2) h1)

theorem sc_q3 {y p ρ m C : Q} (h : Q.Le (y + C) (p + ρ)) (hm : Q.Le (m + (ρ + ρ)) C) : Q.Le (y + m) (p + -ρ) :=
  Q.le_of_add_le_add_right (w := ρ + ρ) (Q.le_trans (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring))
    (Q.le_trans (Q.add_le_add (Q.le_refl y) hm) (Q.le_trans h (Q.le_of_eqv (by
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)))))

theorem sc_q4 {y p ρ m C : Q} (h : Q.Le ((p + -ρ) + C) y) (hm : Q.Le (m + (ρ + ρ)) C) : Q.Le ((p + ρ) + m) y :=
  Q.le_trans (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring))
    (Q.le_trans (Q.add_le_add (Q.le_refl (p + -ρ)) hm) h)

theorem sc_two_half (x : Q) : Q.Eqv ((mq 2 * x) * invSucc 1) x := by
  unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

theorem sc_q5 {p ρ E : Q} (h : Q.Le (ρ + ρ) E) :
    Q.Le ((mq 2 * (p + ρ)) * invSucc 1) ((mq 2 * (p + -ρ)) * invSucc 1 + E) :=
  Q.le_trans (Q.le_of_eqv (sc_two_half _)) (Q.le_trans (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring))
    (Q.add_le_add (Q.le_of_eqv (Q.eqv_symm (sc_two_half (p + -ρ)))) h))

theorem sc_pos4 {p ρ : Q} (h : Q.Lt 0 ρ) : Q.Lt 0 (mq 2 * (p + ρ) + -(mq 2 * (p + -ρ))) :=
  Q.lt_of_lt_of_le (Q.lt_zero_mul (by decide : Q.Lt 0 (mq 4)) h) (Q.le_of_eqv (by
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]
    push_cast; iring))

theorem sc_ofQ_sub (p ρ : Q) : R.Eqv (R.ofQ (p + -ρ)) (R.ofQ p + -R.ofQ ρ) :=
  RE.eqv [] (e1 := .const (p + -ρ)) (e2 := .add (.const p) (.neg (.const ρ))) fun _ => Q.eqv_refl _

/-- The side margins of a located point, on the horizontal edges. -/
theorem sc_zpt_marg {r : Rct} {M : Nat} (Z : ZPt r M) :
    R.Le (R.ofQ r.y1 + R.ofQ (invSucc Z.c')) Z.z.im ∧ R.Le (Z.z.im + R.ofQ (invSucc Z.c')) (R.ofQ r.y2) := by
  have hab : R.Le (R.abs (Z.z.im + -R.ofQ Z.py)) (R.ofQ Z.δ) :=
    R.le_trans (abs_im_le (Z.z + -ctr Z.px Z.py)) Z.hδ
  have h1 : R.Le (R.ofQ (Z.py + -Z.δ)) Z.z.im := by
    have t : R.Le (-(Z.z.im + -R.ofQ Z.py)) (R.ofQ Z.δ) := R.le_trans (R.neg_le_abs _) hab
    refine R.le_trans (R.le_of_eqv (sc_ofQ_sub _ _)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg t))
      (R.le_of_eqv ?_))
    exact RE.eqv [Z.z.im, R.ofQ Z.py] (e1 := .add (.var 1) (.neg (.neg (.add (.var 0) (.neg (.var 1))))))
      (e2 := .var 0) fun v => by qringc
  have h2 : R.Le Z.z.im (R.ofQ (Z.py + Z.δ)) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ Z.py))
      (R.le_trans (R.le_abs_self' _) hab)) (R.le_of_eqv R.ofQ_add))
    exact RE.eqv [Z.z.im, R.ofQ Z.py] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
      fun v => by qringc
  exact ⟨R.le_of_eqv_of_le R.ofQ_add (R.le_trans (R.ofQ_le (sc_q1 (Q.le_of_lt Z.hy1) Z.hdc)) h1),
    R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv_of_le R.ofQ_add
      (R.ofQ_le (sc_q2 (Q.le_of_lt Z.hy2) Z.hdc)))⟩

/-- `X ≤ 0` from `|X + D·t| ≤ ε|t|`, `D ≥ ε` and `t ≥ 0`. -/
theorem sc_sgn_pos {X D t : R} {e : Q} (hD : R.Le (R.ofQ e) D)
    (h : R.Le (R.abs (X + D * t)) (R.ofQ e * R.abs t)) (ht : R.Le (R.ofQ 0) t) : R.Le X (R.ofQ 0) := by
  have h1 : R.Le (X + D * t) (R.ofQ e * t) := R.le_trans (R.le_abs_self' _) (R.le_trans h
    (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg ht))))
  have h2 : R.Le (R.ofQ e * t) (D * t) := R.mul_le_mul_nonneg hD ht
  exact R.le_trans (R.le_of_eqv (RE.eqv [X, D, t] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.mul (.var 1) (.var 2))) (.neg (.mul (.var 1) (.var 2)))) fun v => by qringc))
    (R.le_trans (R.add_le_add (R.le_trans h1 h2) (R.le_refl _)) (R.le_of_eqv (RE.eqv [D, t]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 1)))) (e2 := .const 0) fun v => by qringc)))

/-- `X ≥ 0` from `|X + D·t| ≤ ε|t|`, `D ≥ ε` and `t ≤ 0`. -/
theorem sc_sgn_neg {X D t : R} {e : Q} (hD : R.Le (R.ofQ e) D)
    (h : R.Le (R.abs (X + D * t)) (R.ofQ e * R.abs t)) (ht : R.Le t (R.ofQ 0)) : R.Le (R.ofQ 0) X := by
  have h1 : R.Le (-(X + D * t)) (R.ofQ e * -t) := R.le_trans (R.neg_le_abs _) (R.le_trans h
    (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (abs_of_nonpos' ht))))
  have ht' : R.Le (R.ofQ 0) (-t) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0))
    fun v => by qr2)) (R.neg_le_neg ht)
  have h2 : R.Le (R.ofQ e * -t) (D * -t) := R.mul_le_mul_nonneg hD ht'
  have h3 := R.add_le_add (R.neg_le_neg (R.le_trans h1 h2)) (R.le_refl (-(D * t)))
  exact R.le_trans (R.le_of_eqv (RE.eqv [D, t] (e1 := .const 0)
      (e2 := .add (.neg (.mul (.var 0) (.neg (.var 1)))) (.neg (.mul (.var 0) (.var 1)))) fun v => by qringc))
    (R.le_trans h3 (R.le_of_eqv (RE.eqv [X, D, t]
      (e1 := .add (.neg (.neg (.add (.var 0) (.mul (.var 1) (.var 2))))) (.neg (.mul (.var 1) (.var 2))))
      (e2 := .var 0) fun v => by qringc)))

theorem sc_nonpos_of_neg {X : R} (h : R.Le (R.ofQ 0) (-X)) : R.Le X (R.ofQ 0) :=
  R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qringc))
    (R.le_trans (R.neg_le_neg h) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)))

theorem sc_nonneg_of_neg {X : R} (h : R.Le (-X) (R.ofQ 0)) : R.Le (R.ofQ 0) X :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qr2))
    (R.neg_le_neg h)) (R.le_of_eqv (RE.eqv [X] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qringc))

/-- `t = y − x ≤ 0` and `|t| ≤ e` from `y ≤ x ≤ y + e`. -/
theorem sc_t_lo {x y : R} {e : Q} (h1 : R.Le y x) (h2 : R.Le x (y + R.ofQ e)) :
    R.Le (y + -x) (R.ofQ 0) ∧ R.Le (R.abs (y + -x)) (R.ofQ e) := by
  have a1 : R.Le (y + -x) (R.ofQ 0) := R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_of_eqv (RE.eqv [x]
    (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qringc))
  have a2 : R.Le (-(y + -x)) (R.ofQ e) := R.le_trans (R.le_of_eqv (RE.eqv [x, y]
      (e1 := .neg (.add (.var 1) (.neg (.var 0)))) (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qringc))
    (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv [y, R.ofQ e]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qringc)))
  exact ⟨a1, R.abs_le_of_both (R.le_trans a1 (R.le_trans (sc_nonneg_of_neg (R.le_trans (R.le_of_eqv (RE.eqv [x, y]
    (e1 := .neg (.neg (.add (.var 1) (.neg (.var 0))))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc))
    a1)) a2)) a2⟩

/-- `t = y − x ≥ 0` and `|t| ≤ e` from `x ≤ y ≤ x + e`. -/
theorem sc_t_hi {x y : R} {e : Q} (h1 : R.Le x y) (h2 : R.Le y (x + R.ofQ e)) :
    R.Le (R.ofQ 0) (y + -x) ∧ R.Le (R.abs (y + -x)) (R.ofQ e) := by
  have a1 : R.Le (R.ofQ 0) (y + -x) := R.le_trans (R.le_of_eqv (RE.eqv [x]
    (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qringc)) (R.add_le_add h1 (R.le_refl _))
  have a2 : R.Le (y + -x) (R.ofQ e) := R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv [x, R.ofQ e]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qringc))
  exact ⟨a1, R.abs_le_of_both a2 (R.le_trans (sc_nonpos_of_neg (R.le_trans a1 (R.le_of_eqv (RE.eqv [x, y]
    (e1 := .add (.var 1) (.neg (.var 0))) (e2 := .neg (.neg (.add (.var 1) (.neg (.var 0))))) fun v => by qringc))))
    (R.le_trans a1 a2))⟩

/-- A vertical shift of a point of the rectangle that stays between the horizontal edges is in the rectangle. -/
theorem sc_in_shift {r : Rct} {z : Cx} (hz : r.In z) {t : R} (h1 : R.Le (R.ofQ r.y1) (z.im + t))
    (h2 : R.Le (z.im + t) (R.ofQ r.y2)) : r.In (z + (⟨R.ofQ 0, t⟩ : Cx)) :=
  ⟨⟨R.le_trans hz.1.1 (R.le_of_eqv (RE.eqv [z.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qringc)),
    R.le_trans (R.le_of_eqv (RE.eqv [z.re] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qringc))
      hz.1.2⟩, ⟨h1, h2⟩⟩

theorem sc_in_line {r : Rct} {z : Cx} (hz : r.In z) {y : R} (h1 : R.Le (R.ofQ r.y1) y) (h2 : R.Le y (R.ofQ r.y2)) :
    r.In (z + (⟨R.ofQ 0, y + -z.im⟩ : Cx)) :=
  have e : R.Eqv (z.im + (y + -z.im)) y :=
    RE.eqv [z.im, y] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qringc
  sc_in_shift hz (R.le_trans h1 (R.le_of_eqv (R.eqv_symm e))) (R.le_trans (R.le_of_eqv e) h2)

/-- A point of the line, as a vertical shift of a point `z` with `Re z = ¼`. -/
theorem sc_on_line {z : Cx} (hre : R.Eqv z.re (R.ofQ (invSucc 3))) (x : R) :
    Eqv (z + (⟨R.ofQ 0, (wLine x).im + -z.im⟩ : Cx)) (wLine x) :=
  ⟨R.eqv_trans (R.add_respects hre (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const (invSucc 3)) (.const 0))
      (e2 := .const (invSucc 3)) fun v => by qringc),
    RE.eqv [z.im, (wLine x).im] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1)
      fun v => by qringc⟩

/-- **The first-order estimate of `ξ` along the line at a zero `z`**: for a vertical shift `t` landing on the point
`wLine x` of the line, `|Ξ(x) + Im ξ′(z)·t| ≤ |t|/(k+1)` and `|Re ξ′(z)·t| ≤ |t|/(k+1)` (`Ξ` is real). -/
theorem sc_der {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z) (h0 : Eqv (Xi z) (ofR (R.ofQ 0)))
    (k : Nat) {t x : R} (hzh : r.In (z + (⟨R.ofQ 0, t⟩ : Cx))) (hx : Eqv (z + (⟨R.ofQ 0, t⟩ : Cx)) (wLine x))
    (ht : R.Le (R.abs t) (R.ofQ (invSucc ((xiHolo hM).ωd k)))) :
    R.Le (R.abs (RXi x + (Xid z).im * t)) (R.ofQ (invSucc k) * R.abs t) ∧
      R.Le (R.abs ((Xid z).re * t)) (R.ofQ (invSucc k) * R.abs t) := by
  have en : R.Eqv (norm (⟨R.ofQ 0, t⟩ : Cx)) (R.abs t) :=
    R.eqv_trans (R.add_respects R.abs_zero_eqv (R.eqv_refl _)) (zero_addW _)
  have hd := (xiHolo hM).der k z ⟨R.ofQ 0, t⟩ hz hzh (R.le_of_eqv_of_le en ht)
  have hb : R.Le (norm (Xi (z + (⟨R.ofQ 0, t⟩ : Cx)) + -Xi z + -(Xid z * (⟨R.ofQ 0, t⟩ : Cx))))
      (R.ofQ (invSucc k) * R.abs t) := R.le_trans hd (R.le_of_eqv (R.mul_respects (R.eqv_refl _) en))
  have hX := Xi_respects hx
  have e1 : R.Eqv (Xi (z + (⟨R.ofQ 0, t⟩ : Cx)) + -Xi z + -(Xid z * (⟨R.ofQ 0, t⟩ : Cx))).re
      (RXi x + (Xid z).im * t) := by
    show R.Eqv ((Xi (z + (⟨R.ofQ 0, t⟩ : Cx))).re + -(Xi z).re + -((Xid z).re * R.ofQ 0 + -((Xid z).im * t))) _
    refine R.eqv_trans (R.add_respects (R.add_respects hX.1 (R.neg_respects h0.1)) (R.eqv_refl _)) ?_
    exact RE.eqv [RXi x, (Xid z).re, (Xid z).im, t]
      (e1 := .add (.add (.var 0) (.neg (.const 0))) (.neg (.add (.mul (.var 1) (.const 0))
        (.neg (.mul (.var 2) (.var 3)))))) (e2 := .add (.var 0) (.mul (.var 2) (.var 3))) fun v => by qringc
  have e2 : R.Eqv (Xi (z + (⟨R.ofQ 0, t⟩ : Cx)) + -Xi z + -(Xid z * (⟨R.ofQ 0, t⟩ : Cx))).im
      (-((Xid z).re * t)) := by
    show R.Eqv ((Xi (z + (⟨R.ofQ 0, t⟩ : Cx))).im + -(Xi z).im + -((Xid z).re * t + (Xid z).im * R.ofQ 0)) _
    refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_trans hX.2 (Xi_line x).2) (R.neg_respects h0.2))
      (R.eqv_refl _)) ?_
    exact RE.eqv [(Xid z).re, (Xid z).im, t]
      (e1 := .add (.add (.const 0) (.neg (.const 0))) (.neg (.add (.mul (.var 0) (.var 2))
        (.mul (.var 1) (.const 0))))) (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qringc
  exact ⟨R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_symm e1))) (R.le_trans (abs_re_le _) hb),
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_neg_eqv _)) (R.abs_respects (R.eqv_symm e2))))
      (R.le_trans (abs_im_le _) hb)⟩

theorem sc_rho {n m : Nat} (h : 2 * m + 1 ≤ n) : Q.Le (invSucc n + invSucc n) (invSucc m) :=
  Q.le_trans (Q.add_le_add (invSucc_anti h) (invSucc_anti h)) (Q.le_of_eqv (invSucc_double m))

theorem sc_half_two (x : Q) : Q.Eqv (invSucc 1 * (mq 2 * x)) x := by
  unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

theorem sc_q6 {y m a : Q} (hm : Q.Le 0 m) (h : Q.Le (y + m) a) : Q.Le y a :=
  Q.le_trans (Q.le_add_of_nonneg_right hm) h

theorem sc_le_add (x : R) {e : Q} (he : Q.Le 0 e) : R.Le x (x + R.ofQ e) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
    (R.add_le_add (R.le_refl x) (R.ofQ_le he))

theorem sc_cancel {a b : R} {N : Nat} (h : R.Le (a * R.ofQ (invSucc N)) (b * R.ofQ (invSucc N))) : R.Le a b := by
  have e : ∀ x : R, R.Eqv (x * R.ofQ (invSucc N) * R.ofQ (mq (N + 1))) x := fun x =>
    RE.eqv [x] (e1 := .mul (.mul (.var 0) (.const (invSucc N))) (.const (mq (N + 1)))) (e2 := .var 0)
      fun v => by qrpr
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (e a))) (R.le_trans (R.mul_le_mul_nonneg h (mq_nn (N + 1)))
    (R.le_of_eqv (e b)))

theorem sc_abs_flip {X D t E : R} (h : R.Le (R.abs (X + D * t)) E) : R.Le (R.abs (-X + -D * t)) E :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [X, D, t]
    (e1 := .add (.neg (.var 0)) (.mul (.neg (.var 1)) (.var 2)))
    (e2 := .neg (.add (.var 0) (.mul (.var 1) (.var 2)))) fun v => by qringc)) (R.abs_neg_eqv _))) h

theorem sc_half_twoR (x : R) : R.Eqv (R.ofQ (invSucc 1) * (R.ofQ (mq 2) * x)) x :=
  RE.eqv [x] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .var 0) fun v => by qrpr

/-- **`ξ′` is purely imaginary at a zero on the line**: `|Re ξ′(z)| ≤ 1/(k+1)` for every `k`. -/
theorem sc_u_small {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z)
    (hre : R.Eqv z.re (R.ofQ (invSucc 3))) (h0 : Eqv (Xi z) (ofR (R.ofQ 0))) (k : Nat) {c : Nat}
    (hy2 : R.Le (z.im + R.ofQ (invSucc c)) (R.ofQ r.y2)) : R.Le (R.abs (Xid z).re) (R.ofQ (invSucc k)) := by
  obtain ⟨N, hN1, hN2⟩ : ∃ N, c ≤ N ∧ (xiHolo hM).ωd k ≤ N :=
    ⟨c + (xiHolo hM).ωd k, Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  have ey : R.Eqv (wLine (R.ofQ (mq 2) * (z.im + R.ofQ (invSucc N)))).im (z.im + R.ofQ (invSucc N)) :=
    sc_half_twoR _
  have et0 : R.Eqv ((wLine (R.ofQ (mq 2) * (z.im + R.ofQ (invSucc N)))).im + -z.im) (R.ofQ (invSucc N)) :=
    R.eqv_trans (R.add_respects ey (R.eqv_refl _)) (RE.eqv [z.im, R.ofQ (invSucc N)]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qringc)
  have et : R.Eqv (R.abs ((wLine (R.ofQ (mq 2) * (z.im + R.ofQ (invSucc N)))).im + -z.im)) (R.ofQ (invSucc N)) :=
    R.eqv_trans (R.abs_respects et0) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg N)))
  have hin : r.In (z + (⟨R.ofQ 0, (wLine (R.ofQ (mq 2) * (z.im + R.ofQ (invSucc N)))).im + -z.im⟩ : Cx)) :=
    sc_in_line hz (R.le_trans hz.2.1 (R.le_trans (sc_le_add _ (invSucc_nonneg N)) (R.le_of_eqv (R.eqv_symm ey))))
      (R.le_trans (R.le_of_eqv ey) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_anti hN1))) hy2))
  have hd := (sc_der hM hz h0 k hin (sc_on_line hre _) (R.le_of_eqv_of_le et (R.ofQ_le (invSucc_anti hN2)))).2
  exact sc_cancel (N := N) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm et))
    (R.eqv_symm (R.abs_mul_eqv _ _)))) (R.le_trans hd (R.le_of_eqv (R.mul_respects (R.eqv_refl _) et))))

/-- A lower bound `|Im w| ≥ 1/(2·den q + 2)` from `|w| ≥ q > 0` and `|Re w| ≤ 1/(4·den q + 4)`. -/
theorem sc_d_low {w : Cx} {q : Q} (hq : Q.Lt 0 q) (hd : R.Le (R.ofQ q) (norm w))
    (hu : R.Le (R.abs w.re) (R.ofQ (invSucc (4 * q.den + 3)))) :
    R.Le (R.ofQ (invSucc (2 * q.den + 1))) (R.abs w.im) := by
  have hQ : Q.Le (invSucc (2 * q.den + 1) + invSucc (4 * q.den + 3)) q :=
    Q.le_trans (Q.add_le_add (Q.le_refl _) (invSucc_anti (show 2 * q.den + 1 ≤ 4 * q.den + 3 by omega)))
      (Q.le_trans (Q.le_of_eqv (invSucc_double q.den)) (mod_den_le hq))
  refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc (4 * q.den + 3))) ?_
  exact R.le_trans (R.le_of_eqv R.ofQ_add) (R.le_trans (R.ofQ_le hQ) (R.le_trans hd
    (R.le_trans (R.add_le_add hu (R.le_refl _)) (R.le_of_eqv (R.add_commW _ _)))))

/-- The first-order estimate at the lower end `2a′` of a short interval around `2·Im z`. -/
theorem sc_end_lo {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z)
    (hre : R.Eqv z.re (R.ofQ (invSucc 3))) (h0 : Eqv (Xi z) (ofR (R.ofQ 0))) (k : Nat) {a' e : Q}
    (hy : R.Le (R.ofQ r.y1) (R.ofQ a')) (h1 : R.Le (R.ofQ a') z.im) (h2 : R.Le z.im (R.ofQ a' + R.ofQ e))
    (he : Q.Le e (invSucc ((xiHolo hM).ωd k))) :
    ∃ t : R, R.Le t (R.ofQ 0) ∧
      R.Le (R.abs (RXi (R.ofQ (mq 2 * a')) + (Xid z).im * t)) (R.ofQ (invSucc k) * R.abs t) := by
  have ey : R.Eqv (wLine (R.ofQ (mq 2 * a'))).im (R.ofQ a') :=
    R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (sc_half_two a'))
  have T := sc_t_lo (x := z.im) (y := (wLine (R.ofQ (mq 2 * a'))).im) (e := e) (R.le_of_eqv_of_le ey h1)
    (R.le_trans h2 (R.add_le_add (R.le_of_eqv (R.eqv_symm ey)) (R.le_refl _)))
  have hin : r.In (z + (⟨R.ofQ 0, (wLine (R.ofQ (mq 2 * a'))).im + -z.im⟩ : Cx)) :=
    sc_in_line hz (R.le_trans hy (R.le_of_eqv (R.eqv_symm ey))) (R.le_trans (R.le_of_eqv_of_le ey h1) hz.2.2)
  exact ⟨_, T.1, (sc_der hM hz h0 k hin (sc_on_line hre _) (R.le_trans T.2 (R.ofQ_le he))).1⟩

/-- The first-order estimate at the upper end `2b′` of a short interval around `2·Im z`. -/
theorem sc_end_hi {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z)
    (hre : R.Eqv z.re (R.ofQ (invSucc 3))) (h0 : Eqv (Xi z) (ofR (R.ofQ 0))) (k : Nat) {b' e : Q}
    (hy : R.Le (R.ofQ b') (R.ofQ r.y2)) (h1 : R.Le z.im (R.ofQ b')) (h2 : R.Le (R.ofQ b') (z.im + R.ofQ e))
    (he : Q.Le e (invSucc ((xiHolo hM).ωd k))) :
    ∃ t : R, R.Le (R.ofQ 0) t ∧
      R.Le (R.abs (RXi (R.ofQ (mq 2 * b')) + (Xid z).im * t)) (R.ofQ (invSucc k) * R.abs t) := by
  have ey : R.Eqv (wLine (R.ofQ (mq 2 * b'))).im (R.ofQ b') :=
    R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (sc_half_two b'))
  have T := sc_t_hi (x := z.im) (y := (wLine (R.ofQ (mq 2 * b'))).im) (e := e)
    (R.le_trans h1 (R.le_of_eqv (R.eqv_symm ey))) (R.le_of_eqv_of_le ey h2)
  have hin : r.In (z + (⟨R.ofQ 0, (wLine (R.ofQ (mq 2 * b'))).im + -z.im⟩ : Cx)) :=
    sc_in_line hz (R.le_trans hz.2.1 (R.le_trans h1 (R.le_of_eqv (R.eqv_symm ey)))) (R.le_of_eqv_of_le ey hy)
  exact ⟨_, T.1, (sc_der hM hz h0 k hin (sc_on_line hre _) (R.le_trans T.2 (R.ofQ_le he))).1⟩

/-- The rational interval around a zero `z` on the line: endpoints, margins, width and the two first-order
estimates. -/
theorem sc_build {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z)
    (hre : R.Eqv z.re (R.ofQ (invSucc 3))) (h0 : Eqv (Xi z) (ofR (R.ofQ 0))) (k : Nat) {c : Nat}
    (hy1 : R.Le (R.ofQ r.y1 + R.ofQ (invSucc c)) z.im) (hy2 : R.Le (z.im + R.ofQ (invSucc c)) (R.ofQ r.y2))
    (A : Nat) {p ρ : Q} (hρ : Q.Lt 0 ρ) (lo : R.Le (R.ofQ p + -R.ofQ ρ) z.im) (hi : R.Le z.im (R.ofQ p + R.ofQ ρ))
    (hc : Q.Le (ρ + ρ) (invSucc (2 * c + 1))) (hω : Q.Le (ρ + ρ) (invSucc ((xiHolo hM).ωd k)))
    (hA : Q.Le (ρ + ρ) (invSucc (8 * A + 7))) :
    ∃ a b : Q, Q.Lt 0 (b + -a) ∧ Q.Le (r.y1 + invSucc (2 * c + 1)) (a * invSucc 1) ∧
      Q.Le (b * invSucc 1 + invSucc (2 * c + 1)) r.y2 ∧
      R.Le (R.ofQ (a * invSucc 1)) z.im ∧ R.Le z.im (R.ofQ (b * invSucc 1)) ∧
      Q.Le (b * invSucc 1) (a * invSucc 1 + invSucc (8 * A + 7)) ∧
      (∃ t : R, R.Le t (R.ofQ 0) ∧
        R.Le (R.abs (RXi (R.ofQ a) + (Xid z).im * t)) (R.ofQ (invSucc k) * R.abs t)) ∧
      (∃ t : R, R.Le (R.ofQ 0) t ∧
        R.Le (R.abs (RXi (R.ofQ b) + (Xid z).im * t)) (R.ofQ (invSucc k) * R.abs t)) := by
  have la : R.Le (R.ofQ (p + -ρ)) z.im := R.le_of_eqv_of_le (sc_ofQ_sub p ρ) lo
  have lb : R.Le z.im (R.ofQ (p + ρ)) := R.le_of_le_of_eqv hi R.ofQ_add
  have q1 : Q.Le (r.y1 + invSucc c) (p + ρ) :=
    R.ofQ_le_reflect (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) (R.le_trans hy1 lb))
  have q2 : Q.Le ((p + -ρ) + invSucc c) r.y2 :=
    R.ofQ_le_reflect (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) (R.le_trans (R.add_le_add la (R.le_refl _)) hy2))
  have hm : Q.Le (invSucc (2 * c + 1) + (ρ + ρ)) (invSucc c) :=
    Q.le_trans (Q.add_le_add (Q.le_refl _) hc) (Q.le_of_eqv (invSucc_double c))
  have hlo' : Q.Le (r.y1 + invSucc (2 * c + 1)) (p + -ρ) := sc_q3 q1 hm
  have hhi' : Q.Le ((p + ρ) + invSucc (2 * c + 1)) r.y2 := sc_q4 q2 hm
  have wid : R.Eqv (R.ofQ (p + ρ)) (R.ofQ (p + -ρ) + R.ofQ (ρ + ρ)) :=
    RE.eqv [] (e1 := .const (p + ρ)) (e2 := .add (.const (p + -ρ)) (.const (ρ + ρ))) fun v => by qringc
  exact ⟨mq 2 * (p + -ρ), mq 2 * (p + ρ), sc_pos4 hρ,
    Q.le_trans hlo' (Q.le_of_eqv (Q.eqv_symm (sc_two_half _))),
    Q.le_trans (Q.add_le_add (Q.le_of_eqv (sc_two_half _)) (Q.le_refl _)) hhi',
    R.le_of_eqv_of_le (R.ofQ_eqv (sc_two_half _)) la,
    R.le_of_le_of_eqv lb (R.ofQ_eqv (Q.eqv_symm (sc_two_half _))), sc_q5 hA,
    sc_end_lo hM hz hre h0 k (R.ofQ_le (sc_q6 (invSucc_nonneg _) hlo')) la
      (R.le_trans lb (R.le_of_eqv wid)) hω,
    sc_end_hi hM hz hre h0 k (R.ofQ_le (sc_q6 (invSucc_nonneg _) hhi')) lb
      (R.le_trans (R.le_of_eqv wid) (R.add_le_add la (R.le_refl _))) hω⟩

theorem sc_abs_seq (x : R) (N : Nat) : R.Le (R.abs (x + -R.ofQ (x.seq N))) (R.ofQ (invSucc N)) :=
  R.abs_le_of_both (R.le_trans (R.add_le_add (R.upper_seq x N) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.add (.const (x.seq N)) (.const (invSucc N))) (.neg (.const (x.seq N)))) (e2 := .const (invSucc N))
    fun v => by qringc)))
    (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const (x.seq N)))))
      (e2 := .add (.const (x.seq N)) (.neg (.var 0))) fun v => by qringc))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.lower_seq x N))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (x.seq N)) (.neg (.add (.const (x.seq N)) (.neg (.const (invSucc N))))))
        (e2 := .const (invSucc N)) fun v => by qringc))))

/-- **A simple zero of `ξ` on the line is a sign change of `Ξ`**: a zero `z` of `ξ` with `Re z = ¼`, away from the
horizontal edges and with `|ξ′(z)| ≥ q > 0`, lies in a sign change `[a, b]` of `Ξ`: `a/2 ≤ Im z ≤ b/2` and
`b/2 − a/2 ≤ 1/(8A+8)`, for any `A`. -/
theorem sc_local {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z)
    (hre : R.Eqv z.re (R.ofQ (invSucc 3))) (h0 : Eqv (Xi z) (ofR (R.ofQ 0)))
    {q : Q} (hq : Q.Lt 0 q) (hd : R.Le (R.ofQ q) (norm (Xid z))) {c : Nat}
    (hy1 : R.Le (R.ofQ r.y1 + R.ofQ (invSucc c)) z.im) (hy2 : R.Le (z.im + R.ofQ (invSucc c)) (R.ofQ r.y2))
    (A : Nat) :
    ∃ s : SChg r, R.Le (R.ofQ (s.a * invSucc 1)) z.im ∧ R.Le z.im (R.ofQ (s.b * invSucc 1)) ∧
      Q.Le (s.b * invSucc 1) (s.a * invSucc 1 + invSucc (8 * A + 7)) := by
  have hdl := sc_d_low hq hd (sc_u_small hM hz hre h0 (4 * q.den + 3) hy2)
  have hLk : Q.Le (invSucc (4 * q.den + 3)) (invSucc (2 * q.den + 1)) :=
    invSucc_anti (show 2 * q.den + 1 ≤ 4 * q.den + 3 by omega)
  obtain ⟨a, b, hab, hlo, hhi, h1, h2, hw, ⟨ta, hta, ea⟩, ⟨tb, htb, eb⟩⟩ :=
    sc_build hM hz hre h0 (4 * q.den + 3) hy1 hy2 A
      (p := z.im.seq (2 * (2 * c + 1) + 1 + (2 * (xiHolo hM).ωd (4 * q.den + 3) + 1) + (2 * (8 * A + 7) + 1)))
      (invSucc_posQ _) (R.lower_seq _ _) (R.upper_seq _ _) (sc_rho (by omega)) (sc_rho (by omega))
      (sc_rho (by omega))
  rcases Decidable.em (Q.Le 0 ((Xid z).im.seq (2 * (2 * q.den + 1) + 1))) with hs | hs
  · have hp : R.Le (R.ofQ 0) (Xid z).im := sign_pos hdl (sc_abs_seq _ _) hs
    have hD : R.Le (R.ofQ (invSucc (4 * q.den + 3))) (Xid z).im :=
      R.le_trans (R.ofQ_le hLk) (R.le_of_le_of_eqv hdl (R.abs_of_nonneg hp))
    exact ⟨⟨a, b, true, 2 * c + 1, hab, hlo, hhi, ⟨sc_sgn_neg hD ea hta, sc_sgn_pos hD eb htb⟩⟩, h1, h2, hw⟩
  · have hn : R.Le (Xid z).im (R.ofQ 0) := sign_neg hdl (sc_abs_seq _ _) hs
    have hD : R.Le (R.ofQ (invSucc (4 * q.den + 3))) (-(Xid z).im) :=
      R.le_trans (R.ofQ_le hLk) (R.le_of_le_of_eqv hdl (abs_of_nonpos' hn))
    exact ⟨⟨a, b, false, 2 * c + 1, hab, hlo, hhi,
      ⟨sc_nonpos_of_neg (sc_sgn_neg hD (sc_abs_flip ea) hta),
        sc_nonneg_of_neg (sc_sgn_pos hD (sc_abs_flip eb) htb)⟩⟩, h1, h2, hw⟩

/-- Each listed zero of height data with the zeros on the line lies in a sign change `[a, b]` with
`b/2 − a/2 ≤ 1/(8A+8)` (`Cx.gd_simple`: the listed zeros are simple). -/
theorem sc_exists {n : Nat} (H : HData n) (hL : OnLine H) (j : Nat) (hj : j < H.N) :
    ∃ s : SChg H.r, R.Le (R.ofQ (s.a * invSucc 1)) (H.zs j).z.im ∧ R.Le (H.zs j).z.im (R.ofQ (s.b * invSucc 1)) ∧
      Q.Le (s.b * invSucc 1) (s.a * invSucc 1 + invSucc (8 * H.A + 7)) := by
  obtain ⟨q, hq, hd⟩ := gd_simple H j hj
  exact sc_local H.hM (H.zs j).hz (hL j hj) (H.h0s j hj) hq hd (sc_zpt_marg (H.zs j)).1 (sc_zpt_marg (H.zs j)).2 H.A

theorem sc_half_gap' {b a' : Q} {g : Nat} (h : Q.Le a' (b + invSucc g)) :
    Q.Le (a' * invSucc 1) (b * invSucc 1 + invSucc (2 * g + 1)) :=
  Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _)) (Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg 1) h)
    (Q.le_of_eqv (by unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring)))

theorem sc_q7 {E G F : Q} (h1 : Q.Le (E + E) G) (h2 : Q.Le (G + G) F) : Q.Le (E + G + E) F :=
  Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring))
    (Q.le_trans (Q.add_le_add (Q.le_refl G) h1) h2)

theorem sc_close {yi yj : R} {Ai Bi Aj Bj E G : Q} (i2 : R.Le yi (R.ofQ Bi)) (i3 : Q.Le Bi (Ai + E))
    (j1 : R.Le (R.ofQ Aj) yj) (j3 : Q.Le Bj (Aj + E)) (h : Q.Le Ai (Bj + G)) :
    R.Le yi (yj + R.ofQ (E + G + E)) :=
  R.le_trans i2 (R.le_trans (R.ofQ_le (Q.le_trans i3 (Q.add_le_add (Q.le_trans h (Q.add_le_add j3 (Q.le_refl G)))
      (Q.le_refl E))))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Aj + E + G + E)) (e2 := .add (.const Aj) (.const (E + G + E)))
      fun v => by qringc)) (R.add_le_add j1 (R.le_refl _))))

theorem sc_abs_close {x y : R} {e : Q} (h1 : R.Le x (y + R.ofQ e)) (h2 : R.Le y (x + R.ofQ e)) :
    R.Le (R.abs (x + -y)) (R.ofQ e) :=
  R.abs_le_of_both
    (R.le_trans (R.add_le_add h1 (R.le_refl (-y))) (R.le_of_eqv (RE.eqv [y, R.ofQ e]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qringc)))
    (R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc))
      (R.le_trans (R.add_le_add h2 (R.le_refl (-x))) (R.le_of_eqv (RE.eqv [x, R.ofQ e]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qringc))))

/-- On a vertical line the distance is the distance of the imaginary parts. -/
theorem sc_norm_line {z w : Cx} {x : R} (hz : R.Eqv z.re x) (hw : R.Eqv w.re x) :
    R.Eqv (norm (z + -w)) (R.abs (z.im + -w.im)) :=
  R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects hz (R.neg_respects hw))
    (RE.eqv [x] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qringc))) R.abs_zero_eqv)
    (R.eqv_refl _)) (zero_addW _)

/-- **Sign changes around zeros `1/(A+1)` apart are disjoint with gap `1/(2A+2)`**, when `b/2 − a/2 ≤ 1/(8A+8)`
for both. The alternative is decided on the rational endpoints. -/
theorem sc_gap_of {zi zj : Cx} {x : R} (hi : R.Eqv zi.re x) (hj : R.Eqv zj.re x) {A : Nat}
    (hap : R.Le (R.ofQ (invSucc A)) (norm (zi + -zj))) {ai bi aj bj : Q}
    (i1 : R.Le (R.ofQ (ai * invSucc 1)) zi.im) (i2 : R.Le zi.im (R.ofQ (bi * invSucc 1)))
    (i3 : Q.Le (bi * invSucc 1) (ai * invSucc 1 + invSucc (8 * A + 7)))
    (j1 : R.Le (R.ofQ (aj * invSucc 1)) zj.im) (j2 : R.Le zj.im (R.ofQ (bj * invSucc 1)))
    (j3 : Q.Le (bj * invSucc 1) (aj * invSucc 1 + invSucc (8 * A + 7))) :
    Q.Le (bi + invSucc (2 * A + 1)) aj ∨ Q.Le (bj + invSucc (2 * A + 1)) ai := by
  rcases Decidable.em (Q.Le (bi + invSucc (2 * A + 1)) aj) with h1 | h1
  · exact Or.inl h1
  rcases Decidable.em (Q.Le (bj + invSucc (2 * A + 1)) ai) with h2 | h2
  · exact Or.inr h2
  exfalso
  have g1 := sc_half_gap' (Q.le_of_lt (Q.lt_of_not_le h1))
  have g2 := sc_half_gap' (Q.le_of_lt (Q.lt_of_not_le h2))
  have c1 := sc_close i2 i3 j1 j3 g2
  have c2 := sc_close j2 j3 i1 i3 g1
  have hQ : Q.Le (invSucc (8 * A + 7) + invSucc (2 * (2 * A + 1) + 1) + invSucc (8 * A + 7)) (invSucc (2 * A + 1)) :=
    sc_q7 (sc_rho (show 2 * (2 * (2 * A + 1) + 1) + 1 ≤ 8 * A + 7 by omega)) (sc_rho (Nat.le_refl _))
  exact inv_not_le A (R.ofQ_le_reflect (R.le_trans hap (R.le_trans (R.le_of_eqv (sc_norm_line hi hj))
    (R.le_trans (sc_abs_close c1 c2) (R.ofQ_le hQ)))))

/-- Finite choice: a table from pointwise existence below `N` (no axiom: induction on `N`). -/
theorem sc_fin_choice {α : Type} (P : Nat → α → Prop) : ∀ N : Nat, (∀ j, j < N → ∃ s, P j s) →
    ∃ f : ∀ i, i < N → α, ∀ i (h : i < N), P i (f i h)
  | 0, _ => ⟨fun i h => absurd h (Nat.not_lt_zero i), fun i h => absurd h (Nat.not_lt_zero i)⟩
  | N + 1, hP => by
    obtain ⟨f, hf⟩ := sc_fin_choice P N fun j hj => hP j (Nat.lt_succ_of_lt hj)
    obtain ⟨x, hx⟩ := hP N (Nat.lt_succ_self N)
    refine ⟨fun i _ => if h' : i < N then f i h' else x, fun i h => ?_⟩
    show P i (if h' : i < N then f i h' else x)
    rcases Nat.lt_or_ge i N with h' | h'
    · rw [dif_pos h']; exact hf i h'
    · rw [dif_neg (Nat.not_lt.2 h')]
      have e : i = N := Nat.le_antisymm (Nat.le_of_lt_succ h) h'
      rw [e]; exact hx

/-- **T4. With the zeros on the line, the deficit is zero**: height data whose listed zeros are on the line
(`Cx.OnLine`) has a full list of `N` sign changes of `Ξ`, one around each listed zero. The list is produced from
zeros that are already located on the line; it is not a search for sign changes. -/
theorem SList.of_online {n : Nat} (H : HData n) (hL : OnLine H) : Nonempty (SList H.r H.N) := by
  obtain ⟨f, hf⟩ := sc_fin_choice (fun j (s : SChg H.r) => R.Le (R.ofQ (s.a * invSucc 1)) (H.zs j).z.im ∧
      R.Le (H.zs j).z.im (R.ofQ (s.b * invSucc 1)) ∧
      Q.Le (s.b * invSucc 1) (s.a * invSucc 1 + invSucc (8 * H.A + 7))) H.N (sc_exists H hL)
  exact ⟨⟨f, 2 * H.A + 1, fun i j hi hj hij => sc_gap_of (hL i hi) (hL j hj) (H.hap i j hi hj hij)
    (hf i hi).1 (hf i hi).2.1 (hf i hi).2.2 (hf j hj).1 (hf j hj).2.1 (hf j hj).2.2⟩⟩

/-! ## The equivalence -/

/-- **RH ⇔ the deficit is zero at every height**, given height data `G` for every box (`Cx.GoodHeights`, which
presupposes that all zeros are simple): RH holds iff at every height there is a list of sign changes of `Ξ` as
long as the count `N` of the zeros of `ξ` in the rectangle. A reformulation of RH, not a proof: `GoodHeights` is
a hypothesis and neither side is established. -/
theorem deficit_iff (G : GoodHeights) : RiemannHypothesis ↔ ∀ n, Nonempty (SList (G n).r (G n).N) :=
  ⟨fun h n => SList.of_online (G n) (gd_online h (G n)), rh_of_full G⟩

/-- `Cx.deficit_iff` in the language of the deficit `D = N − k`: RH iff at every height some list of sign changes
has deficit `0`. -/
theorem deficit_zero_iff (G : GoodHeights) :
    RiemannHypothesis ↔ ∀ n, ∃ (k : Nat) (S : SList (G n).r k), S.deficit (G n) = 0 :=
  ⟨fun h n => ((deficit_iff G).1 h n).elim fun S => ⟨(G n).N, S, Nat.sub_self _⟩,
    fun h => (deficit_iff G).2 fun n => by
      obtain ⟨k, S, hS⟩ := h n
      have e := S.deficit_zero (G n) hS
      subst e
      exact ⟨S⟩⟩

end Cx

end TDLean.Constructive
