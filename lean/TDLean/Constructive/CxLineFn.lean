/-
  TDLean.Constructive.CxLineFn -- **a real function on the critical line that comes from an entire function is
  locally non-vanishing once it is non-zero at one point, and each of its sign changes is an exact zero**.

  The setting (`Cx.LineFn`): an entire function `F` given as data (`Cx.Ent`), and a real function `f` with
  `|f(t)| ≤ ‖F(¼ + it/2)‖ ≤ 2|f(t)|` and a modulus of uniform continuity. The two instances are `Ξ` with `ξ`
  (`Cx.xiLine`) and `Ξ′` with `ξ′` (`Cx.xidLine`). For `Ξ` this was done in `CxXiLocNZ` starting from the Euler
  product at `Re s = 3`; for `Ξ′` there is no such anchor, so the chain starts at a point of the line itself:

  * `Cx.LStart`: **the starting datum**, one rational `p` with `|f(p)| ≥ 1/(K+1)`;
  * `Cx.LineFn.chain`: the chain of `Cx.Ent.chain_inv` along the line from `p` to any rational `t_c`, in steps of
    length at most `1/8`;
  * `Cx.LineFn.final`: a last step in the direction `i/2` lands on the line: an explicit rational within
    `1/(2L+2)` to the right of `t_c` with an explicit lower bound for `|f|`;
  * `Cx.LineFn.locNZ`: **`f` is locally non-vanishing** on every interval (`Cx.LocNZ`, the input of the exact
    intermediate value theorem), for every `a`, `b`;
  * `Cx.LineFn.sgnZero`, `Cx.LineFn.sgnZero_spec`, `Cx.LineFn.sgnZero_F`: **a sign change of `f` on `[a, b]`
    (`Cx.FChg`) gives a real `γ ∈ [a, b]` with `f(γ) = 0` and `F(¼ + iγ/2) = 0`**, computed by bisection.

  Scope. The starting datum is a hypothesis of every statement: nothing here shows that `Ξ′` is non-zero
  somewhere (a certified Rolle sample provides such points). Nothing is said about zeros off the line.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEntStep
import TDLean.Constructive.CxXidLine
import TDLean.Constructive.CxDeficit
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **A real function on the line coming from an entire function**: `|f(t)| ≤ ‖F(¼ + it/2)‖ ≤ 2|f(t)|`, with a
modulus of uniform continuity `W T` on `[−T, T]`. -/
structure LineFn (F F' : Cx → Cx) (f : R → R) where
  E : Ent F F'
  lo : ∀ t, R.Le (R.abs (f t)) (norm (F (wLine t)))
  hi : ∀ t, R.Le (norm (F (wLine t))) (R.ofQ (mq 2) * R.abs (f t))
  W : Nat → Nat → Nat
  uc : ∀ T k x y, R.Le (R.abs x) (R.ofQ (mq T)) → R.Le (R.abs y) (R.ofQ (mq T)) →
    R.Le (R.abs (x + -y)) (R.ofQ (invSucc (W T k))) → R.Le (R.abs (f x + -f y)) (R.ofQ (invSucc k))

/-- **A starting datum**: one rational point where `f` is bounded away from `0`. -/
structure LStart (f : R → R) where
  p : Q
  K : Nat
  hK : R.Le (R.ofQ (invSucc K)) (R.abs (f (R.ofQ p)))

/-! ## Rational points of the line -/

/-- A natural bound for a rational. -/
abbrev qBd (x : Q) : Nat := scB x x

theorem q_abs (x : Q) : R.Le (R.abs (R.ofQ x)) (R.ofQ (mq (qBd x))) :=
  absQ_le' (scB_lo x x) (scB_hi x x) (Q.le_refl x) (Q.le_refl x)

theorem q_ball (x : Q) : Ball (qBd x + 3) (wLine (R.ofQ x)) := w0_ball (q_abs x)

theorem wLine_ofQ {x y : Q} (h : Q.Eqv x y) : Eqv (wLine (R.ofQ x)) (wLine (R.ofQ y)) :=
  ⟨R.eqv_refl _, R.mul_respects (R.eqv_refl _) (R.ofQ_eqv h)⟩

/-- `(¼ + ix/2) − (¼ + iy/2) = (x − y)·i/2`. -/
theorem wLine_sub (x y : Q) : Eqv (wLine (R.ofQ x) + -wLine (R.ofQ y)) (ofR (R.ofQ (x + -y)) * dirU) :=
  ⟨RE.eqv [] (e1 := .add (.const (invSucc 3)) (.neg (.const (invSucc 3))))
      (e2 := .add (.mul (.const (x + -y)) (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))))
        (.neg (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0)))))) fun v => by
        simp only [RE.ev]; generalize x + -y = q; unfold Q.Eqv invSucc
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
        push_cast; iring,
   RE.eqv [] (e1 := .add (.mul (.const (invSucc 1)) (.const x)) (.neg (.mul (.const (invSucc 1)) (.const y))))
      (e2 := .add (.mul (.const (x + -y)) (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0))))
        (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
        push_cast; iring⟩

/-! ## The centres of the chain along the line -/

/-- A bound for `|t_c − p|`. -/
abbrev lM (p tc : Q) : Nat := qBd (tc + -p)
/-- The step `(t_c − p)/(4M+1)`, of absolute value at most `1/4`. -/
abbrev lD (p tc : Q) : Q := invSucc (4 * lM p tc) * (tc + -p)
/-- The times `p + j·d`. -/
abbrev lτ (p tc : Q) (j : Nat) : Q := p + mq j * lD p tc

theorem lD_le (p tc : Q) : Q.Le (lD p tc) (invSucc 3) := by
  have h1 : Q.Le (tc + -p) (mq (lM p tc)) := scB_hi (tc + -p) (tc + -p)
  exact Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg _) h1)
    (Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _)) (frac_leN (by omega)))

theorem lD_ge (p tc : Q) : Q.Le (-(lD p tc)) (invSucc 3) := by
  have h1 : Q.Le (-(tc + -p)) (mq (lM p tc)) :=
    Q.le_trans (Q.neg_le_neg' (scB_lo (tc + -p) (tc + -p))) (Q.le_of_eqv (by unfold Q.Eqv; simp only [neg_num, neg_den]; iring))
  have e : Q.Eqv (-(lD p tc)) (invSucc (4 * lM p tc) * -(tc + -p)) := by
    unfold Q.Eqv; simp only [neg_num, neg_den, mul_num, mul_den]; iring
  exact Q.le_trans (Q.le_of_eqv e) (Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg _) h1)
    (Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _)) (frac_leN (by omega))))

theorem lτ_diff (p d : Q) (j : Nat) : Q.Eqv ((p + mq j * d) + -(p + mq (j + 1) * d)) (-d) := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

theorem lτ_diff' (p d : Q) (j : Nat) : Q.Eqv (-((p + mq j * d) + -(p + mq (j + 1) * d))) d := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

theorem lτ_zero (p d : Q) : Q.Eqv (p + mq 0 * d) p := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

theorem lτ_end (p tc : Q) : Q.Eqv (lτ p tc (4 * lM p tc + 1)) tc := by
  show Q.Eqv (p + mq (4 * lM p tc + 1) * (invSucc (4 * lM p tc) * (tc + -p))) tc
  generalize lM p tc = M
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

/-- Consecutive centres are at distance at most `1/8`. -/
theorem lC_step (p tc : Q) (j : Nat) :
    R.Le (norm (wLine (R.ofQ (lτ p tc j)) + -wLine (R.ofQ (lτ p tc (j + 1))))) (R.ofQ (invSucc 7)) := by
  have hq1 : Q.Le (lτ p tc j + -lτ p tc (j + 1)) (invSucc 3) :=
    Q.le_trans (Q.le_of_eqv (lτ_diff _ _ _)) (lD_ge p tc)
  have hq2 : Q.Le (-(lτ p tc j + -lτ p tc (j + 1))) (invSucc 3) :=
    Q.le_trans (Q.le_of_eqv (lτ_diff' _ _ _)) (lD_le p tc)
  have ha : R.Le (R.abs (R.ofQ (lτ p tc j + -lτ p tc (j + 1)))) (R.ofQ (invSucc 3)) :=
    R.abs_le_of_both (R.ofQ_le hq1) (R.le_of_eqv_of_le (ofQ_neg_eqv _) (R.ofQ_le hq2))
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects (wLine_sub _ _)) (norm_ofR_mul _ _)))
    (R.le_trans (R.mul_le_mul_nonneg ha (norm_nonneg _)) (R.le_trans (R.le_of_eqv (R.eqv_trans
      (R.mul_respects (R.eqv_refl _) norm_dirU) (RE.eqv [] (e1 := .mul (.const (invSucc 3)) (.const (invSucc 1)))
        (e2 := .const (invSucc 3 * invSucc 1)) fun _ => Q.eqv_refl _))) (R.ofQ_le (by decide))))

/-- `1/(l+1) ≤ 2x` gives `1/(2l+2) ≤ x`. -/
theorem half_low {l : Nat} {x : R} (h : R.Le (R.ofQ (invSucc l)) (R.ofQ (mq 2) * x)) :
    R.Le (R.ofQ (invSucc (2 * l + 1))) x :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * l + 1)))
      (e2 := .mul (.const (invSucc 1)) (.const (invSucc l))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h)
      (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv
        simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring)))

namespace LineFn

variable {F F' : Cx → Cx} {f : R → R} (L : LineFn F F' f) (st : LStart f)

/-! ## The chain along the line -/

/-- The chain from the starting point towards `t_c`. -/
def lCh (tc : Q) : Nat → Cx × Nat :=
  L.E.chPt (fun j => wLine (R.ofQ (lτ st.p tc j))) (fun j => qBd (lτ st.p tc j) + 3) (fun _ => q_ball _)
    (wLine (R.ofQ st.p)) st.K

/-- The point reached near `t_c`. -/
abbrev lQ (tc : Q) : Cx := (L.lCh st tc (4 * lM st.p tc + 1)).1
/-- Its level. -/
abbrev lK (tc : Q) : Nat := (L.lCh st tc (4 * lM st.p tc + 1)).2

/-- **The chain along the line**: within `1/4` of `¼ + it_c/2`, `|F|` is bounded below. -/
theorem chain (tc : Q) : R.Le (norm (L.lQ st tc + -wLine (R.ofQ tc))) (R.ofQ (invSucc 3)) ∧
    R.Le (R.ofQ (invSucc (L.lK st tc))) (norm (F (L.lQ st tc))) := by
  have h0 : R.Le (norm (wLine (R.ofQ st.p) + -wLine (R.ofQ (lτ st.p tc 0)))) (R.ofQ (invSucc 3)) :=
    R.le_trans (R.le_of_eqv (norm_respects (eqv_trans (add_respects (eqv_refl _)
      (neg_respects (wLine_ofQ (lτ_zero st.p (lD st.p tc))))) (sub_self_zero _))))
      (R.le_trans norm_zero_le' (R.ofQ_le (invSucc_nonneg 3)))
  obtain ⟨hp0, hK⟩ := L.E.chain_inv (fun j => wLine (R.ofQ (lτ st.p tc j))) (fun j => qBd (lτ st.p tc j) + 3)
    (fun _ => q_ball _) (fun j => lC_step st.p tc j) h0 (R.le_trans st.hK (L.lo _)) (4 * lM st.p tc + 1)
  exact ⟨R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _)
    (neg_respects (wLine_ofQ (Q.eqv_symm (lτ_end st.p tc)))))) hp0, hK⟩

/-! ## The last step lands on the line -/

abbrev fX (tc : Q) (Lh : Nat) : Nat := nD (L.E.B (qBd tc + 3 + 4)) (L.lK st tc) * (2 * Lh + 2)
abbrev fN (tc : Q) : Nat := L.E.sN (qBd tc + 3) (wLine (R.ofQ tc)) (q_ball tc) (L.lK st tc)
abbrev fk (tc : Q) (Lh : Nat) : Nat :=
  L.E.sKx (qBd tc + 3) (wLine (R.ofQ tc)) (q_ball tc) (L.lK st tc) dirU 1 (L.fX st tc Lh)
abbrev fHh (tc : Q) (Lh : Nat) : Nat :=
  nHh (L.E.B (qBd tc + 3 + 4)) (L.lK st tc) (L.fN st tc) (L.fX st tc Lh)

/-- **The point on the line**: `t_c + k/(Hh+1)`. -/
def fPt (tc : Q) (Lh : Nat) : Q := tc + mq (L.fk st tc Lh) * invSucc (L.fHh st tc Lh)

/-- **Its level.** -/
def fLev (tc : Q) (Lh : Nat) : Nat :=
  2 * L.E.sLev (qBd tc + 3) (wLine (R.ofQ tc)) (q_ball tc) (L.lK st tc) 1 (L.fX st tc Lh) + 1

/-- **The last step**: `|f(fPt)| ≥ 1/(fLev + 1)` and `0 ≤ fPt − t_c ≤ 1/(2L+2)`. -/
theorem final (tc : Q) (Lh : Nat) :
    R.Le (R.ofQ (invSucc (L.fLev st tc Lh))) (R.abs (f (R.ofQ (L.fPt st tc Lh)))) ∧
      Q.Le (mq (L.fk st tc Lh) * invSucc (L.fHh st tc Lh)) (invSucc (2 * Lh + 1)) := by
  obtain ⟨hp, hK⟩ := L.chain st tc
  obtain ⟨hk, _, hv⟩ := L.E.step (qBd tc + 3) (wLine (R.ofQ tc)) (q_ball tc) hp hK dirU 1 (L.fX st tc Lh)
    norm_dirU axis_dirU
  refine ⟨?_, frac_leN ?_⟩
  · have e : Eqv (L.E.sPt (qBd tc + 3) (wLine (R.ofQ tc)) (q_ball tc) (L.lK st tc) dirU 1 (L.fX st tc Lh))
        (wLine (R.ofQ (L.fPt st tc Lh))) := wline_step tc _ _
    exact half_low (R.le_trans hv (R.le_trans (R.le_of_eqv (norm_respects (L.E.eF e))) (L.hi _)))
  · have h1 : L.fk st tc Lh * (2 * Lh + 1 + 1) ≤ nD (L.E.B (qBd tc + 3 + 4)) (L.lK st tc) * (2 * Lh + 2) :=
      Nat.mul_le_mul_right _ hk
    exact Nat.le_succ_of_le (Nat.le_trans h1 (nHh_ge_X _ _ _ _))

/-! ## Local non-vanishing -/

/-- **`f` is locally non-vanishing**, with explicit points and levels, on every interval. -/
def locNZ (a b : Q) : LocNZ f a b where
  pt a' b' := L.fPt st (a' + (b' + -a') * invSucc 3) (b' + -a').den
  lev a' b' := L.fLev st (a' + (b' + -a') * invSucc 3) (b' + -a').den
  lo _ _ _ _ _ := le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  hi a' b' _ _ h3 :=
    Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_trans (L.final st _ _).2 (half_le_of (pos_den_le h3))))
      (Q.le_of_eqv (hi_split a' b'))
  apart _ _ _ _ _ := (L.final st _ _).1

/-- The same for `−f`. -/
def locNZ' (a b : Q) : LocNZ (fun t => -f t) a b where
  pt := (L.locNZ st a b).pt
  lev := (L.locNZ st a b).lev
  lo := (L.locNZ st a b).lo
  hi := (L.locNZ st a b).hi
  apart a' b' h1 h2 h3 := R.le_of_le_of_eqv ((L.locNZ st a b).apart a' b' h1 h2 h3) (R.eqv_symm (R.abs_neg_eqv _))

end LineFn

/-! ## Sign changes are exact zeros -/

/-- The two weak sign conditions of a sign change of `f` on `[a, b]`. `dn = false`: `f(a) ≤ 0 ≤ f(b)`;
`dn = true`: `f(a) ≥ 0 ≥ f(b)`. The Boolean records the direction as data. -/
def FChg (f : R → R) (dn : Bool) (a b : Q) : Prop :=
  match dn with
  | false => R.Le (f (R.ofQ a)) (R.ofQ 0) ∧ R.Le (R.ofQ 0) (f (R.ofQ b))
  | true => R.Le (R.ofQ 0) (f (R.ofQ a)) ∧ R.Le (f (R.ofQ b)) (R.ofQ 0)

theorem fc_inv_up {f : R → R} {a b : Q} (hab : Q.Lt 0 (b + -a)) (h : FChg f false a b) : BInv f a b (a, b) :=
  ⟨hab, h.1, h.2, Q.le_refl _, Q.le_refl _⟩

theorem fc_inv_dn {f : R → R} {a b : Q} (hab : Q.Lt 0 (b + -a)) (h : FChg f true a b) :
    BInv (fun t => -f t) a b (a, b) :=
  ⟨hab, R.le_trans (R.neg_le_neg h.1) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)),
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qr2))
      (R.neg_le_neg h.2), Q.le_refl _, Q.le_refl _⟩

namespace LineFn

variable {F F' : Cx → Cx} {f : R → R} (L : LineFn F F' f) (st : LStart f)

/-- **The zero of a sign change**: the bisection limit (`Cx.exactZ` for `f` or `−f`). -/
def sgnZero : (dn : Bool) → (a b : Q) → Q.Lt 0 (b + -a) → FChg f dn a b → R
  | false, a, b, hab, h => exactZ f (L.locNZ st a b) (fc_inv_up hab h) (scB_len a b)
  | true, a, b, hab, h => exactZ (fun t => -f t) (L.locNZ' st a b) (fc_inv_dn hab h) (scB_len a b)

/-- **A sign change of `f` on `[a, b]` gives an exact zero of `f` in `[a, b]`.** -/
theorem sgnZero_spec : ∀ (dn : Bool) (a b : Q) (hab : Q.Lt 0 (b + -a)) (h : FChg f dn a b),
    R.Eqv (f (L.sgnZero st dn a b hab h)) (R.ofQ 0) ∧ R.Le (R.ofQ a) (L.sgnZero st dn a b hab h) ∧
      R.Le (L.sgnZero st dn a b hab h) (R.ofQ b)
  | false, a, b, hab, h =>
    exact_ivt f (L.locNZ st a b) (fc_inv_up hab h) (scB_len a b) (scB_lo a b) (scB_hi a b)
      (L.W (scB a b + 1)) (fun k _ _ hx hy hh => L.uc _ k _ _ hx hy hh)
  | true, a, b, hab, h => by
    have hneg : ∀ u v : R, R.Eqv (R.abs (-u + -(-v))) (R.abs (u + -v)) := fun u v =>
      R.eqv_trans (R.abs_respects (RE.eqv [u, v] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
        (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qringc)) (R.abs_neg_eqv _)
    obtain ⟨h1, h2, h3⟩ := exact_ivt (fun t => -f t) (L.locNZ' st a b) (fc_inv_dn hab h)
      (scB_len a b) (scB_lo a b) (scB_hi a b) (L.W (scB a b + 1))
      (fun k _ _ hx hy hh => R.le_of_eqv_of_le (hneg _ _) (L.uc _ k _ _ hx hy hh))
    exact ⟨eqv0_of_neg h1, h2, h3⟩

/-- A zero of `f` is a zero of `F` on the line. -/
theorem zero_F (L : LineFn F F' f) {t : R} (h : R.Eqv (f t) (R.ofQ 0)) : Eqv (F (wLine t)) (ofR (R.ofQ 0)) :=
  eqv_zero_of_norm (R.le_trans (L.hi t) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.eqv_trans (R.abs_respects h) R.abs_zero_eqv)) (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 0))
      (e2 := .const 0) fun v => by qr2))))

/-- **A sign change of `f` gives an exact zero of `F` on the line.** -/
theorem sgnZero_F (dn : Bool) (a b : Q) (hab : Q.Lt 0 (b + -a)) (h : FChg f dn a b) :
    Eqv (F (wLine (L.sgnZero st dn a b hab h))) (ofR (R.ofQ 0)) :=
  L.zero_F (L.sgnZero_spec st dn a b hab h).1

end LineFn

/-! ## The two instances -/

/-- **`Ξ′` with `ξ′`.** -/
def xidLine : LineFn Xid Xidd RXd where
  E := xidEnt
  lo := RXd_le_norm
  hi := norm_le_RXd
  W T := xdW T
  uc _ k _ _ hx hy hh := RXd_uc k hx hy hh

/-- **`Ξ` with `ξ`.** -/
def xiLine : LineFn Xi Xid RXi where
  E := xiEnt
  lo t := R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_respects (Xi_line t)) (norm_ofR _)))
  hi t := R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_trans (norm_respects (Xi_line t)) (norm_ofR _))
    (RE.eqv [R.abs (RXi t)] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)))
    (R.mul_le_mul_nonneg (R.ofQ_le (by decide)) (R.abs_nonneg _))
  W T := xiω T
  uc _ k _ _ hx hy hh := RXi_uc k hx hy hh

/-- **A sign change of `Ξ′` on `[a, b]` gives a real `γ ∈ [a, b]` with `Ξ′(γ) = 0` and `ξ′(¼ + iγ/2) = 0`**,
given one point where `Ξ′` is non-zero. -/
theorem xid_sgn_zero (st : LStart RXd) (dn : Bool) (a b : Q) (hab : Q.Lt 0 (b + -a)) (h : FChg RXd dn a b) :
    R.Eqv (RXd (xidLine.sgnZero st dn a b hab h)) (R.ofQ 0) ∧
      Eqv (Xid (wLine (xidLine.sgnZero st dn a b hab h))) (ofR (R.ofQ 0)) ∧
      R.Le (R.ofQ a) (xidLine.sgnZero st dn a b hab h) ∧ R.Le (xidLine.sgnZero st dn a b hab h) (R.ofQ b) :=
  ⟨(xidLine.sgnZero_spec st dn a b hab h).1, xidLine.sgnZero_F st dn a b hab h,
    (xidLine.sgnZero_spec st dn a b hab h).2⟩

end Cx

end TDLean.Constructive

