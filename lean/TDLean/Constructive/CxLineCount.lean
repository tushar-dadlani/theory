/-
  TDLean.Constructive.CxLineCount -- **Sign samples of a real function on the critical line against a zero count
  of its entire function: `V ≤ N`.**

  The Ξ-specific bridge of W764–W765 (`Cx.SChg`, `Cx.SList`, `Cx.SSample`, `V ≤ N`) is redone here for any real
  function on the line attached to an entire function (`Cx.LineFn F F' f`, W769). The intended instance is `Ξ′`
  with `ξ′`; `Ξ` with `ξ` is another.

  * `Cx.CData E r`: **count data** for the entire function `E : Ent F F'` in the rectangle `r` (coordinates
    `w = s/2`): a lower bound for `|F|` on the boundary and the value `2πi·N` of the winding integral
    `∮ F′/F`. This is a hypothesis; it is the analogue of the count part of `Cx.HData`, with no list of zeros.
  * `Cx.LChg f r`: a sign change of `f` on `[a, b]` inside `r`; `Cx.LChg.γ`: its exact zero (bisection,
    `Cx.LineFn.sgnZero`, which needs a start datum `Cx.LStart f`); `Cx.LChg.zero`: `F(¼ + iγ/2) = 0`.
  * `Cx.LList f r n`: `n` sign changes on pairwise separated intervals.
    **`Cx.LList.le_count`: `n ≤ N`** (`Cx.wind_ge`). `Cx.LList.zeros`: the `n` exact zeros, as a statement.
  * `Cx.FSg`, `Cx.LPt`, `Cx.LOk`, `Cx.LWf`, `Cx.LSample f r`: certified sign samples of `f`, as in
    `Cx.SSample`. `Cx.lvBuild`, `Cx.lvTop`: the recursion from a sample to separated sign changes.
  * **`Cx.LSample.le_count`: `SV.V S.signs ≤ D.N`.**
  * `Cx.lv_gap_pn`, `Cx.lv_gap_np`: two rational points with certified opposite strict signs are at least
    one modulus step apart (uniform continuity; the order of rationals is decidable).

  Scope. The count data `Cx.CData` and the start datum `Cx.LStart` are hypotheses; no instance of `Cx.CData` is
  constructed here. A sample gives a lower bound for the number of zeros of `F` on the line inside the
  rectangle, nothing more. Nothing is said about zeros off the line. This is not progress on the Riemann
  hypothesis.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLineFn
import TDLean.Constructive.CxSignVar
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q
open TDLean.PureReal (Sg SV.V SV.cnt)

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Count data for an entire function -/

/-- **Count data** for an entire function in the rectangle `r` (coordinates `w = s/2`): the rectangle contains
the line `Re w = ¼` with margin, `|F| ≥ 1/(c+1)` on its boundary, and the winding integral `∮ F′/F` is
`2πi·N`. A hypothesis wherever it appears. -/
structure CData {F F' : Cx → Cx} (E : Ent F F') (r : Rct) where
  M : Nat
  hM : r.Bd M
  hM1 : 1 ≤ M
  x0 : Q
  y0 : Q
  K : Nat
  hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))
  B0 : Nat
  hx0 : Q.Le (Q.abs x0) (mq B0)
  hy0 : Q.Le (Q.abs y0) (mq B0)
  hx1 : Q.Le (r.x1 + invSucc 3) 0
  hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2
  c : Nat
  hlow : BdLowF r F c
  N : Nat
  hcount : Eqv (windI (E.holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq N)))

/-! ## Points of the line between two rationals -/

theorem wl_im_lo {a : Q} {γ : R} (h : R.Le (R.ofQ a) γ) : R.Le (R.ofQ (a * invSucc 1)) (wLine γ).im :=
  R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm (ofQ_mulW _ _)) (R.mul_comm _ _))
    (R.mul_le_mul_left' halfw_nonneg h)

theorem wl_im_hi {b : Q} {γ : R} (h : R.Le γ (R.ofQ b)) : R.Le (wLine γ).im (R.ofQ (b * invSucc 1)) :=
  R.le_of_le_of_eqv (R.mul_le_mul_left' halfw_nonneg h) (R.eqv_trans (R.mul_comm _ _) (ofQ_mulW _ _))

/-- The four side gaps of a point `¼ + iγ/2` with `a ≤ γ ≤ b`, in a rectangle that contains the line
`Re w = ¼` with margin. -/
theorem wl_gaps {r : Rct} (hx1 : Q.Le (r.x1 + invSucc 3) 0) (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2)
    {a b : Q} {μ : Nat} {γ : R} (hlo : Q.Le (r.y1 + invSucc μ) (a * invSucc 1))
    (hhi : Q.Le (b * invSucc 1 + invSucc μ) r.y2) (h1 : R.Le (R.ofQ a) γ) (h2 : R.Le γ (R.ofQ b)) :
    R.Le (R.ofQ r.x1 + R.ofQ (invSucc (μ + 3))) (wLine γ).re ∧
      R.Le ((wLine γ).re + R.ofQ (invSucc (μ + 3))) (R.ofQ r.x2) ∧
      R.Le (R.ofQ r.y1 + R.ofQ (invSucc (μ + 3))) (wLine γ).im ∧
      R.Le ((wLine γ).im + R.ofQ (invSucc (μ + 3))) (R.ofQ r.y2) := by
  have q3 : Q.Le (invSucc (μ + 3)) (invSucc 3) := invSucc_anti (Nat.le_add_left _ _)
  have qμ : Q.Le (invSucc (μ + 3)) (invSucc μ) := invSucc_anti (Nat.le_add_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show R.Le (R.ofQ r.x1 + R.ofQ (invSucc (μ + 3))) (R.ofQ (invSucc 3))
    exact R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _) q3)
      (Q.le_trans hx1 (invSucc_nonneg 3))))
  · show R.Le (R.ofQ (invSucc 3) + R.ofQ (invSucc (μ + 3))) (R.ofQ r.x2)
    exact R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_trans (Q.add_le_add (by decide) q3) hx2))
  · exact R.le_trans (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _) qμ) hlo)))
      (wl_im_lo h1)
  · exact R.le_trans (R.add_le_add (wl_im_hi h2) (R.ofQ_le qμ)) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le hhi))

/-! ## Sign changes of `f` as data -/

/-- **A sign change of `f` inside the rectangle `r`** (coordinates `w = s/2`): rationals `a < b` with `f(a)`,
`f(b)` of weakly opposite signs in the direction `dn` (`Cx.FChg`), such that the segment `¼ + i[a/2, b/2]`
keeps the distance `1/(μ+1)` from the horizontal edges of `r`. -/
structure LChg (f : R → R) (r : Rct) where
  a : Q
  b : Q
  dn : Bool
  μ : Nat
  hab : Q.Lt 0 (b + -a)
  hlo : Q.Le (r.y1 + invSucc μ) (a * invSucc 1)
  hhi : Q.Le (b * invSucc 1 + invSucc μ) r.y2
  hsgn : FChg f dn a b

namespace LChg

variable {F F' : Cx → Cx} {f : R → R} {r : Rct} (L : LineFn F F' f) (st : LStart f)

/-- **The zero of a sign change**: the limit of the bisection, a real number computed from the data. -/
def γ (s : LChg f r) : R := L.sgnZero st s.dn s.a s.b s.hab s.hsgn

theorem f0 (s : LChg f r) : R.Eqv (f (s.γ L st)) (R.ofQ 0) := (L.sgnZero_spec st s.dn s.a s.b s.hab s.hsgn).1
theorem lo (s : LChg f r) : R.Le (R.ofQ s.a) (s.γ L st) := (L.sgnZero_spec st s.dn s.a s.b s.hab s.hsgn).2.1
theorem hi (s : LChg f r) : R.Le (s.γ L st) (R.ofQ s.b) := (L.sgnZero_spec st s.dn s.a s.b s.hab s.hsgn).2.2

/-- `F(¼ + iγ/2) = 0`. -/
theorem zero (s : LChg f r) : Eqv (F (wLine (s.γ L st))) (ofR (R.ofQ 0)) :=
  L.sgnZero_F st s.dn s.a s.b s.hab s.hsgn

theorem gaps (hx1 : Q.Le (r.x1 + invSucc 3) 0) (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2)
    (s : LChg f r) :
    R.Le (R.ofQ r.x1 + R.ofQ (invSucc (s.μ + 3))) (wLine (s.γ L st)).re ∧
      R.Le ((wLine (s.γ L st)).re + R.ofQ (invSucc (s.μ + 3))) (R.ofQ r.x2) ∧
      R.Le (R.ofQ r.y1 + R.ofQ (invSucc (s.μ + 3))) (wLine (s.γ L st)).im ∧
      R.Le ((wLine (s.γ L st)).im + R.ofQ (invSucc (s.μ + 3))) (R.ofQ r.y2) :=
  wl_gaps hx1 hx2 s.hlo s.hhi (s.lo L st) (s.hi L st)

/-- **The zero of a sign change as a located point** of the rectangle (`Cx.mod_zpt`): `¼ + iγ/2`. -/
def zpt {M : Nat} (hM : r.Bd M) (hx1 : Q.Le (r.x1 + invSucc 3) 0)
    (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2) (s : LChg f r) : ZPt r M :=
  mod_zpt hM (sc_in_of_gaps (s.gaps L st hx1 hx2)) (s.gaps L st hx1 hx2)

theorem zpt_z {M : Nat} (hM : r.Bd M) (hx1 : Q.Le (r.x1 + invSucc 3) 0)
    (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2) (s : LChg f r) :
    (s.zpt L st hM hx1 hx2).z = wLine (s.γ L st) := rfl

end LChg

/-! ## Lists of sign changes -/

/-- **A list of `n` sign changes of `f` inside `r`**, on pairwise disjoint intervals with a uniform gap
`1/(g+1)`. -/
structure LList (f : R → R) (r : Rct) (n : Nat) where
  s : ∀ i, i < n → LChg f r
  g : Nat
  hgap : ∀ i j (hi : i < n) (hj : j < n), i ≠ j →
    Q.Le ((s i hi).b + invSucc g) (s j hj).a ∨ Q.Le ((s j hj).b + invSucc g) (s i hi).a

namespace LList

variable {F F' : Cx → Cx} {f : R → R} {r : Rct} {M : Nat} {k : Nat} (L : LineFn F F' f) (st : LStart f)

/-- The zeros of the list as located points; beyond the list, the points of a given table `zs0`. -/
def pts (hM : r.Bd M) (hx1 : Q.Le (r.x1 + invSucc 3) 0) (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2)
    (S : LList f r k) (zs0 : Nat → ZPt r M) (i : Nat) : ZPt r M :=
  if h : i < k then (S.s i h).zpt L st hM hx1 hx2 else zs0 i

theorem pts_z (hM : r.Bd M) (hx1 : Q.Le (r.x1 + invSucc 3) 0) (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2)
    (S : LList f r k) (zs0 : Nat → ZPt r M) {i : Nat} (h : i < k) :
    (S.pts L st hM hx1 hx2 zs0 i).z = wLine ((S.s i h).γ L st) := by
  unfold pts; rw [dif_pos h]; rfl

theorem pts_zero (hM : r.Bd M) (hx1 : Q.Le (r.x1 + invSucc 3) 0) (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2)
    (S : LList f r k) (zs0 : Nat → ZPt r M) :
    ∀ i, i < k → Eqv (F (S.pts L st hM hx1 hx2 zs0 i).z) (ofR (R.ofQ 0)) := fun i h => by
  rw [pts_z L st hM hx1 hx2 S zs0 h]; exact (S.s i h).zero L st

/-- The zeros of the list are `1/(2g+2)` apart. -/
theorem pts_apart (hM : r.Bd M) (hx1 : Q.Le (r.x1 + invSucc 3) 0) (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2)
    (S : LList f r k) (zs0 : Nat → ZPt r M) : ∀ i j, i < k → j < k → i ≠ j →
      R.Le (R.ofQ (invSucc (2 * S.g + 1)))
        (norm ((S.pts L st hM hx1 hx2 zs0 i).z + -(S.pts L st hM hx1 hx2 zs0 j).z)) := by
  intro i j hi hj hij
  rw [pts_z L st hM hx1 hx2 S zs0 hi, pts_z L st hM hx1 hx2 S zs0 hj]
  cases S.hgap i j hi hj hij with
  | inl h => exact sc_apart (wl_im_hi ((S.s i hi).hi L st)) (wl_im_lo ((S.s j hj).lo L st)) (sc_half_gap h)
  | inr h =>
    exact R.le_of_le_of_eqv (sc_apart (wl_im_hi ((S.s j hj).hi L st)) (wl_im_lo ((S.s i hi).lo L st))
      (sc_half_gap h)) (norm_sub_comm _ _)

include st in
/-- **Sign changes are at most the zeros.** With count data `D` for `F` in the rectangle (winding number
`2πi·N`), a list of `k` separated sign changes of `f` inside the rectangle has `k ≤ N`: their zeros are `k`
apart zeros of `F` (`Cx.wind_ge`). -/
theorem le_count (D : CData L.E r) : ∀ {k : Nat} (_ : LList f r k), k ≤ D.N
  | 0, _ => Nat.zero_le _
  | k + 1, S => by
    have zs0 : Nat → ZPt r D.M := fun _ => (S.s 0 (Nat.succ_pos k)).zpt L st D.hM D.hx1 D.hx2
    obtain ⟨m, hm, hwind⟩ := wind_ge D.hM D.hM1 D.hin (k + 1) (L.E.holo D.hM)
      (L.E.holo (bigSq_bd D.hx0 D.hy0 _)) (S.pts L st D.hM D.hx1 D.hx2 zs0)
      (S.pts_zero L st D.hM D.hx1 D.hx2 zs0) (S.pts_apart L st D.hM D.hx1 D.hx2 zs0) D.hlow
    have e : Eqv (c2pi * ofR (R.ofQ (ofInt (m : Int)))) (c2pi * ofR (R.ofQ (ofInt (D.N : Int)))) :=
      eqv_trans (eqv_symm hwind) D.hcount
    have hmN : (m : Int) = (D.N : Int) := int_close (R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans
      (add_respects e (eqv_refl _)) (sub_self_zero _)))) (R.ofQ_le (by decide)))
    have : m = D.N := Int.ofNat.inj hmN
    exact this ▸ hm

include L st in
/-- **The zeros of a list of sign changes**, as a statement: `k` reals `γᵢ` with `f(γᵢ) = 0`,
`F(¼ + iγᵢ/2) = 0`, the points `¼ + iγᵢ/2` inside the rectangle and pairwise `1/(2g+2)` apart. -/
theorem zeros (hx1 : Q.Le (r.x1 + invSucc 3) 0) (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2)
    (S : LList f r k) :
    ∃ γ : Nat → R, (∀ i, i < k → R.Eqv (f (γ i)) (R.ofQ 0) ∧ Eqv (F (wLine (γ i))) (ofR (R.ofQ 0)) ∧
        r.In (wLine (γ i))) ∧
      ∀ i j, i < k → j < k → i ≠ j →
        R.Le (R.ofQ (invSucc (2 * S.g + 1))) (norm (wLine (γ i) + -wLine (γ j))) := by
  refine ⟨fun i => if h : i < k then (S.s i h).γ L st else R.ofQ 0, fun i hi => ?_, fun i j hi hj hij => ?_⟩
  · simp only [dif_pos hi]
    exact ⟨(S.s i hi).f0 L st, (S.s i hi).zero L st, sc_in_of_gaps ((S.s i hi).gaps L st hx1 hx2)⟩
  · simp only [dif_pos hi, dif_pos hj]
    cases S.hgap i j hi hj hij with
    | inl h => exact sc_apart (wl_im_hi ((S.s i hi).hi L st)) (wl_im_lo ((S.s j hj).lo L st)) (sc_half_gap h)
    | inr h =>
      exact R.le_of_le_of_eqv (sc_apart (wl_im_hi ((S.s j hj).hi L st)) (wl_im_lo ((S.s i hi).lo L st))
        (sc_half_gap h)) (norm_sub_comm _ _)

end LList

/-! ## Certified signs of `f` -/

/-- **A weak sign of `f`** at the rational `a`: `true` is `f(a) ≥ 0`, `false` is `f(a) ≤ 0`. -/
def FW (f : R → R) : Bool → Q → Prop
  | true, a => R.Le (R.ofQ 0) (f (R.ofQ a))
  | false, a => R.Le (f (R.ofQ a)) (R.ofQ 0)

/-- **The certified strict sign of `f(t)` with margin `1/(m+1)`**; `zero` claims nothing. -/
def FSg (f : R → R) (m : Nat) (t : Q) : Sg → Prop
  | .neg => R.Le (f (R.ofQ t)) (R.ofQ (-invSucc m))
  | .zero => True
  | .pos => R.Le (R.ofQ (invSucc m)) (f (R.ofQ t))

/-- **The step**: `δ = 1/(lvG W m g T + 1)` is below the modulus `W` on `[−T−1, T+1]` at precision `1/(m+1)`
and below half the spacing `1/(g+1)`. -/
def lvG (W : Nat → Nat → Nat) (m g T : Nat) : Nat := W (T + 1) m + (2 * g + 1)

/-- **One step of uniform continuity**: `|f(t + δ) − f(t)| ≤ 1/(m+1)` for `|t| ≤ T`. -/
theorem lv_uc {F F' : Cx → Cx} {f : R → R} (L : LineFn F F' f) (m g : Nat) {T : Nat} {t : Q}
    (h : Q.Le (Q.abs t) (mq T)) :
    R.Le (R.abs (f (R.ofQ (t + invSucc (lvG L.W m g T))) + -f (R.ofQ t))) (R.ofQ (invSucc m)) :=
  L.uc (T + 1) m _ _ (R.abs_ofQ_le (sv_abs_step _ h)) (R.abs_ofQ_le (sv_abs_succ h))
    (sv_shift t (invSucc_nonneg _) (invSucc_anti (Nat.le_add_right _ _)))

/-! ## Opposite certified signs are one modulus step apart -/

theorem q_inv_not_le (K : Nat) (h : Q.Le (invSucc K) 0) : False := by
  unfold Q.Le invSucc at h
  simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h
  push_cast at h; omega

theorem q_sub_nonpos {a b : Q} (h : Q.Le a b) : Q.Le (a + -b) 0 := by
  unfold Q.Le at h ⊢
  simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]
  have e : (-b.num) * (a.den : Int) = -(b.num * (a.den : Int)) := Int.neg_mul _ _
  omega

theorem q_add_of_le_sub {c c' d : Q} (h : Q.Le d (c' + -c)) : Q.Le (c + d) c' :=
  Q.le_trans (Q.add_le_add (Q.le_refl c) h) (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))

/-- `|c′ − c| ≤ e` for rationals `c ≤ c′` with `c′ − c ≤ e`. -/
theorem lv_close {c c' e : Q} (h : Q.Le c c') (hle : Q.Le (c' + -c) e) (he : Q.Le 0 e) :
    R.Le (R.abs (R.ofQ c' + -R.ofQ c)) (R.ofQ e) :=
  R.abs_le_of_both
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const c') (.neg (.const c))) (e2 := .const (c' + -c))
      fun v => Q.eqv_refl _)) (R.ofQ_le hle))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.add (.const c') (.neg (.const c))))
      (e2 := .const (c + -c')) fun v => by qringc)) (R.ofQ_le (Q.le_trans (q_sub_nonpos h) he)))

/-- **A certified positive sign at `c` and a certified negative sign at `c′ ≥ c` are one modulus step apart.**
The order of the two rationals `c′ − c` and `δ` is decided; if `c′ − c ≤ δ`, uniform continuity contradicts the
two certificates. -/
theorem lv_gap_pn {F F' : Cx → Cx} {f : R → R} (L : LineFn F F' f) {T K : Nat} {c c' : Q}
    (hc : Q.Le (Q.abs c) (mq T)) (hc' : Q.Le (Q.abs c') (mq T)) (h : Q.Le c c')
    (s1 : R.Le (R.ofQ (invSucc K)) (f (R.ofQ c))) (s2 : R.Le (f (R.ofQ c')) (R.ofQ (-invSucc K))) :
    Q.Le (c + invSucc (L.W T K)) c' :=
  (q_le_total (c' + -c) (invSucc (L.W T K))).elim
    (fun hle => (q_inv_not_le K (R.ofQ_le_reflect (R.le_trans s1
      ((sv_keep (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) (L.uc T K _ _ (R.abs_ofQ_le hc') (R.abs_ofQ_le hc)
        (lv_close h hle (invSucc_nonneg _))))).2 s2)))).elim)
    q_add_of_le_sub

/-- **The same for a negative sign at `c` and a positive sign at `c′ ≥ c`.** -/
theorem lv_gap_np {F F' : Cx → Cx} {f : R → R} (L : LineFn F F' f) {T K : Nat} {c c' : Q}
    (hc : Q.Le (Q.abs c) (mq T)) (hc' : Q.Le (Q.abs c') (mq T)) (h : Q.Le c c')
    (s1 : R.Le (f (R.ofQ c)) (R.ofQ (-invSucc K))) (s2 : R.Le (R.ofQ (invSucc K)) (f (R.ofQ c'))) :
    Q.Le (c + invSucc (L.W T K)) c' :=
  (q_le_total (c' + -c) (invSucc (L.W T K))).elim
    (fun hle => (q_inv_not_le K (R.ofQ_le_reflect (R.le_trans s2
      ((sv_keep (L.uc T K _ _ (R.abs_ofQ_le hc') (R.abs_ofQ_le hc)
        (lv_close h hle (invSucc_nonneg _)))).2 s1)))).elim)
    q_add_of_le_sub

/-! ## Samples -/

/-- **The conditions on one sample point** `t` with sign `s`: `|t| ≤ T`, the point `¼ + it/2` keeps the distance
`1/(μ+1)` from the horizontal edges of `r`, and the sign is certified with margin `1/(m+1)`. -/
structure LPt (f : R → R) (r : Rct) (m T μ : Nat) (t : Q) (s : Sg) : Prop where
  hT : Q.Le (Q.abs t) (mq T)
  hlo : Q.Le (r.y1 + invSucc μ) (t * invSucc 1)
  hhi : Q.Le (t * invSucc 1 + invSucc μ) r.y2
  hsg : FSg f m t s

/-- **A sample to the right of `u`**: every point satisfies `Cx.LPt`, the first point is `≥ u`, and each further
point is at least `1/(g+1)` to the right of the one before. -/
def LOk (f : R → R) (r : Rct) (m g T μ : Nat) : Q → List (Q × Sg) → Prop
  | _, [] => True
  | u, p :: l => Q.Le u p.1 ∧ LPt f r m T μ p.1 p.2 ∧ LOk f r m g T μ (p.1 + invSucc g) l

/-- **A well-formed sample**: `Cx.LOk` with no bound on the first point. -/
def LWf (f : R → R) (r : Rct) (m g T μ : Nat) : List (Q × Sg) → Prop
  | [] => True
  | p :: l => LOk f r m g T μ p.1 (p :: l)

theorem LOk.wf {f : R → R} {r : Rct} {m g T μ : Nat} {u : Q} :
    ∀ {l : List (Q × Sg)}, LOk f r m g T μ u l → LWf f r m g T μ l
  | [], _ => True.intro
  | _ :: _, h => ⟨Q.le_refl _, h.2⟩

namespace LPt

variable {F F' : Cx → Cx} {f : R → R} {r : Rct} {m T μ : Nat} {t : Q}

theorem wpos (h : LPt f r m T μ t .pos) : FW f true t := R.le_trans (R.ofQ_le (invSucc_nonneg m)) h.hsg

theorem wneg (h : LPt f r m T μ t .neg) : FW f false t :=
  R.le_trans h.hsg (R.ofQ_le (Q.le_trans (Q.neg_le_neg' (invSucc_nonneg m)) (by decide : Q.Le (-0) 0)))

/-- A certified positive sign at `t` is a weak positive sign at `t + δ`. -/
theorem npos (L : LineFn F F' f) (g : Nat) (h : LPt f r m T μ t .pos) :
    FW f true (t + invSucc (lvG L.W m g T)) :=
  (sv_keep (lv_uc L m g h.hT)).1 h.hsg

/-- A certified negative sign at `t` is a weak negative sign at `t + δ`. -/
theorem nneg (L : LineFn F F' f) (g : Nat) (h : LPt f r m T μ t .neg) :
    FW f false (t + invSucc (lvG L.W m g T)) :=
  (sv_keep (lv_uc L m g h.hT)).2 h.hsg

theorem nlo {s : Sg} (G : Nat) (h : LPt f r m T μ t s) :
    Q.Le (r.y1 + invSucc μ) ((t + invSucc G) * invSucc 1) :=
  Q.le_trans h.hlo (sv_half (sv_le_add t G))

end LPt

/-! ## Ordered lists of sign changes -/

/-- **`n` sign changes of `f` inside `r`, in increasing order, to the right of `lo`**: `lo ≤ a₀` and
`bᵢ + 1/(G+1) ≤ aⱼ` for `i < j`. -/
structure LAbove (f : R → R) (r : Rct) (G : Nat) (lo : Q) (n : Nat) where
  s : ∀ i, i < n → LChg f r
  hlo : ∀ i (hi : i < n), Q.Le lo (s i hi).a
  hord : ∀ i j (hi : i < n) (hj : j < n), i < j → Q.Le ((s i hi).b + invSucc G) (s j hj).a

namespace LAbove

variable {f : R → R} {r : Rct} {G : Nat} {lo : Q} {n : Nat}

/-- The empty list. -/
def nil : LAbove f r G lo 0 :=
  ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i),
    fun i _ hi => absurd hi (Nat.not_lt_zero i)⟩

/-- A smaller bound. -/
def mono {lo' : Q} (S : LAbove f r G lo n) (h : Q.Le lo' lo) : LAbove f r G lo' n :=
  ⟨S.s, fun i hi => Q.le_trans h (S.hlo i hi), S.hord⟩

/-- The sign changes of `cons`. -/
def consS (c : LChg f r) (s : ∀ i, i < n → LChg f r) : ∀ i, i < n + 1 → LChg f r
  | 0, _ => c
  | i + 1, hi => s i (Nat.lt_of_succ_lt_succ hi)

/-- **One more sign change on the left**: `c` to the right of `lo`, and a list to the right of
`c.b + 1/(G+1)`. -/
def cons (c : LChg f r) (h : Q.Le lo c.a) (S : LAbove f r G (c.b + invSucc G) n) : LAbove f r G lo (n + 1) where
  s := consS c S.s
  hlo := fun i => match i with
    | 0 => fun _ => h
    | i + 1 => fun hi => Q.le_trans h (Q.le_trans (sv_le_of_pos c.hab) (Q.le_trans (sv_le_add _ G)
        (S.hlo i (Nat.lt_of_succ_lt_succ hi))))
  hord := fun i j => match i, j with
    | _, 0 => fun _ _ hij => absurd hij (Nat.not_lt_zero _)
    | 0, j + 1 => fun _ hj _ => S.hlo j (Nat.lt_of_succ_lt_succ hj)
    | i + 1, j + 1 => fun hi hj hij =>
      S.hord i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

/-- An ordered list is a list of separated sign changes (`Cx.LList`), with gap `1/(G+1)`. -/
def toLList (S : LAbove f r G lo n) : LList f r n :=
  ⟨S.s, G, fun i j hi hj hij => (Nat.lt_or_gt_of_ne hij).elim (fun h => Or.inl (S.hord i j hi hj h))
    (fun h => Or.inr (S.hord j i hj hi h))⟩

end LAbove

/-! ## From a sample to sign changes -/

/-- **The recursion** (`Cx.svBuild` for `f`). State: the last nonzero sign `b` seen, as a weak sign of `f` at
`a₀ = t₀ + δ`; the rest `l` of the sample lies to the right of `u ≥ a₀ + δ`. Result: the `SV.cnt b` sign
changes of the rest, to the right of `a₀`. -/
def lvBuild {F F' : Cx → Cx} {f : R → R} (L : LineFn F F' f) (r : Rct) (m g T μ : Nat) :
    (l : List (Q × Sg)) → (b : Bool) → (a0 u : Q) → FW f b a0 →
    Q.Le (r.y1 + invSucc μ) (a0 * invSucc 1) → Q.Le (a0 + invSucc (lvG L.W m g T)) u → LOk f r m g T μ u l →
    LAbove f r (lvG L.W m g T) a0 (SV.cnt b (l.map Prod.snd))
  | [], _, _, _, _, _, _, _ => LAbove.nil
  | (t, .zero) :: l, true, a0, _, hw, ha, hu, h =>
    lvBuild L r m g T μ l true a0 (t + invSucc g) hw ha (Q.le_trans hu (Q.le_trans h.1 (sv_le_add t g))) h.2.2
  | (t, .zero) :: l, false, a0, _, hw, ha, hu, h =>
    lvBuild L r m g T μ l false a0 (t + invSucc g) hw ha (Q.le_trans hu (Q.le_trans h.1 (sv_le_add t g))) h.2.2
  | (t, .pos) :: l, true, a0, _, _, _, hu, h =>
    (lvBuild L r m g T μ l true (t + invSucc (lvG L.W m g T)) (t + invSucc g) (h.2.1.npos L g) (h.2.1.nlo _)
      (sv_step t (Nat.le_add_left _ _)) h.2.2).mono
      (Q.le_trans (sv_le_add a0 _) (Q.le_trans hu (Q.le_trans h.1 (sv_le_add t _))))
  | (t, .neg) :: l, false, a0, _, _, _, hu, h =>
    (lvBuild L r m g T μ l false (t + invSucc (lvG L.W m g T)) (t + invSucc g) (h.2.1.nneg L g) (h.2.1.nlo _)
      (sv_step t (Nat.le_add_left _ _)) h.2.2).mono
      (Q.le_trans (sv_le_add a0 _) (Q.le_trans hu (Q.le_trans h.1 (sv_le_add t _))))
  | (t, .neg) :: l, true, a0, _, hw, ha, hu, h =>
    LAbove.cons ⟨a0, t, true, μ, sv_pos (Q.le_trans hu h.1), ha, h.2.1.hhi, ⟨hw, h.2.1.wneg⟩⟩ (Q.le_refl a0)
      (lvBuild L r m g T μ l false (t + invSucc (lvG L.W m g T)) (t + invSucc g) (h.2.1.nneg L g) (h.2.1.nlo _)
        (sv_step t (Nat.le_add_left _ _)) h.2.2)
  | (t, .pos) :: l, false, a0, _, hw, ha, hu, h =>
    LAbove.cons ⟨a0, t, false, μ, sv_pos (Q.le_trans hu h.1), ha, h.2.1.hhi, ⟨hw, h.2.1.wpos⟩⟩ (Q.le_refl a0)
      (lvBuild L r m g T μ l true (t + invSucc (lvG L.W m g T)) (t + invSucc g) (h.2.1.npos L g) (h.2.1.nlo _)
        (sv_step t (Nat.le_add_left _ _)) h.2.2)

/-- **The sign changes of a well-formed sample**: the points marked `zero` at the start are skipped, and the
recursion `Cx.lvBuild` starts at the first nonzero point. -/
def lvTop {F F' : Cx → Cx} {f : R → R} (L : LineFn F F' f) (r : Rct) (m g T μ : Nat) :
    (l : List (Q × Sg)) → LWf f r m g T μ l → LList f r (SV.V (l.map Prod.snd))
  | [], _ => (LAbove.nil (G := 0) (lo := 0)).toLList
  | (_, .zero) :: l, h => lvTop L r m g T μ l h.2.2.wf
  | (t, .pos) :: l, h =>
    (lvBuild L r m g T μ l true (t + invSucc (lvG L.W m g T)) (t + invSucc g) (h.2.1.npos L g) (h.2.1.nlo _)
      (sv_step t (Nat.le_add_left _ _)) h.2.2).toLList
  | (t, .neg) :: l, h =>
    (lvBuild L r m g T μ l false (t + invSucc (lvG L.W m g T)) (t + invSucc g) (h.2.1.nneg L g) (h.2.1.nlo _)
      (sv_step t (Nat.le_add_left _ _)) h.2.2).toLList

/-- **A certified sign sample of `f` inside the rectangle `r`** (coordinates `w = s/2`): a list of rational
heights with signs, increasing with spacing at least `1/(g+1)`, with `|t| ≤ T`, each point `¼ + it/2` at distance
at least `1/(μ+1)` from the horizontal edges of `r`, and each nonzero sign certified with margin `1/(m+1)`
(`Cx.FSg`). -/
structure LSample (f : R → R) (r : Rct) where
  pts : List (Q × Sg)
  m : Nat
  g : Nat
  T : Nat
  μ : Nat
  hok : LWf f r m g T μ pts

namespace LSample

variable {F F' : Cx → Cx} {f : R → R} {r : Rct}

/-- The signs of the sample. -/
def signs (S : LSample f r) : List Sg := S.pts.map Prod.snd

/-- **The sign changes of a sample are separated sign changes of `f`**, as data: `SV.V S.signs` of them. -/
def llist (L : LineFn F F' f) (S : LSample f r) : LList f r (SV.V S.signs) :=
  lvTop L r S.m S.g S.T S.μ S.pts S.hok

/-- **A sample of `f` has at most as many sign changes as `F` has zeros in the rectangle**: `V ≤ N`. -/
theorem le_count (L : LineFn F F' f) (st : LStart f) (D : CData L.E r) (S : LSample f r) :
    SV.V S.signs ≤ D.N :=
  LList.le_count L st D (S.llist L)

end LSample

end Cx

end TDLean.Constructive

