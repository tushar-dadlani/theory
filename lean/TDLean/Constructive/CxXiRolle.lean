/-
  TDLean.Constructive.CxXiRolle -- **Rolle's theorem for sign samples of `Ξ`** (W767).

  First step of the ladder towards Speiser's theorem ("Rolle with deficit"). A finite sign sample of `Ξ` on
  the line (`Cx.SSample`, W765) with `V` sign changes yields a certified sample of the derivative `Ξ′` with
  `V` points of alternating strict sign, hence `V − 1` sign changes, and `V − 1` approximate critical points.

  * **The derivative on the line.** `Cx.RXd t = −½·Im ξ′(¼ + it/2)` is the derivative of `Ξ = Cx.RXi`:
    `|Ξ(y) − Ξ(x) − Ξ′(x)(y − x)| ≤ |y − x|/(k+1)` for `x, y ∈ [−T, T]` within `1/(ω k + 1)`, with the
    explicit modulus `Cx.xdω T` of the complex derivative (`Cx.RXi_deriv`, `Cx.RXi_der`). `Ξ′` is uniformly
    continuous on `[−T, T]` (`Cx.RXd_uc`).
  * **A mean value theorem on a grid, with the witness as data** (`Cx.RolleQ`, for any `F`, `F′` with a
    uniform derivative modulus at rational points, `Cx.RolleQ.Der`). If `F` rises by more than
    `N·(p + 2/(n+1) + 1/(k+1))·h` over `N` steps of length `h ≤ 1/(ω k + 1)`, some grid point has `F′ ≥ p`
    (`Cx.RolleQ.mvt`); the point is the first one passing a decidable test on an approximation
    (`Cx.RolleQ.idx`), so no choice is made. **`Cx.RolleQ.rolle`**: `F(a) ≤ −1/(m+1)` and `F(b) ≥ 1/(m+1)` on
    `[a, b] ⊆ [−T, T]` give a rational `c ∈ [a, b]` with `F′(c) ≥ 1/(K+1)`, `K = 8T(m+1)`.
  * **Rolle for `Ξ`** (`Cx.rolle_up`, `Cx.rolle_dn`): between a certified negative and a certified positive
    value of `Ξ` there is a rational point where `Ξ′` is strictly positive (resp. negative) with an explicit
    margin.
  * **The derivative sample** (`Cx.SSample.dpts`, `Cx.dBuild`): one Rolle point for each flip of the strict
    sign. **`Cx.SSample.rolle`**: it is a certified sample of `Ξ′` (`Cx.DWf`: increasing points in `[−T, T]`,
    strict signs with margin `1/(dK+1)`). **`Cx.SSample.rolle_len`**: it has `V` points.
    **`Cx.SSample.rolle_V`**: its signs alternate, `V(Ξ′ sample) = V(Ξ sample) − 1`.
  * **Approximate critical points** (`Cx.SSample.zpts`, `Cx.SSample.rolle_zeros`,
    `Cx.SSample.rolle_zeros_len`): for every `k`, an increasing list of `V − 1` rationals in `[−T, T]` with
    `|Ξ′| ≤ 1/(k+1)`, one between each two consecutive Rolle points (`Cx.xid_small`, by the grid
    intermediate value theorem). These are approximate zeros of `Ξ′`, not zeros.

  *Scope.* Finite lists only. The statement is a lower bound for the sign changes of `Ξ′` on the line, read
  off a given sample of `Ξ`; nothing here locates sign changes between sample points, counts zeros of `ξ′`,
  or bounds sign changes of `Ξ′` from above. The Rolle points are defined by a finite search that is never
  run here (its success is proved, so their properties hold; their numerical values are not computed).
  Speiser's equivalence (RH ⇔ `ζ′ ≠ 0` for `0 < Re s < ½`) is NOT established, and nothing here is progress
  on the Riemann hypothesis.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSignVar
import TDLean.Constructive.CxHardyGrid
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q
open TDLean.PureReal (Sg SV.V SV.cnt)

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The derivative of `Ξ` along the line -/

/-- **The derivative of `Ξ`**: `Ξ′(t) = −½ · Im ξ′(¼ + it/2)` (the variable is `w = s/2`). -/
def RXd (t : R) : R := -(R.ofQ (invSucc 1) * (Xid (wLine t)).im)

theorem RXd_respects {t t' : R} (h : R.Eqv t t') : R.Eqv (RXd t) (RXd t') :=
  R.neg_respects (R.mul_respects (R.eqv_refl _)
    (Xid_respects (show Eqv (wLine t) (wLine t') from ⟨R.eqv_refl _, R.mul_respects (R.eqv_refl _) h⟩)).2)

/-- `w(x) + (y − x)·(i/2) = w(y)`. -/
theorem wLine_add (x y : R) : Eqv (wLine x + ofR (y + -x) * dirU) (wLine y) :=
  ⟨RE.eqv [x, y] (e1 := .add (.const (invSucc 3)) (.add (.mul (.add (.var 1) (.neg (.var 0)))
      (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))))
      (.neg (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0)))))))
      (e2 := .const (invSucc 3)) fun v => by qrh2,
   RE.eqv [x, y] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.add (.mul (.add (.var 1) (.neg (.var 0)))
      (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0))))
      (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))))))
      (e2 := .mul (.const (invSucc 1)) (.var 1)) fun v => by qrh2⟩

/-- `Re (A · (d · i/2)) = −½ Im A · d`. -/
theorem re_mul_dir (A : Cx) (d : R) :
    R.Eqv (A * (ofR d * dirU)).re (-(R.ofQ (invSucc 1) * A.im) * d) :=
  RE.eqv [A.re, A.im, d] (e1 := .add (.mul (.var 0) (.add (.mul (.var 2)
      (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))))
      (.neg (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0)))))))
      (.neg (.mul (.var 1) (.add (.mul (.var 2)
        (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0))))
        (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))))))))
    (e2 := .mul (.neg (.mul (.const (invSucc 1)) (.var 1))) (.var 2)) fun v => by qrh2

theorem half_mul_abs_le (u : R) : R.Le (R.abs u * R.ofQ (invSucc 1)) (R.abs u) :=
  R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (R.le_abs_self' _)
    (R.le_trans (abs_half_le (R.abs u)) (R.le_of_eqv (R.abs_of_nonneg (R.abs_nonneg u)))))

theorem re_lin_le {A B G h : Cx} {e : R} (H : R.Le (norm (A + -B + -(G * h))) e) :
    R.Le (R.abs (A.re + -B.re + -(G * h).re)) e := R.le_trans (abs_re_le (A + -B + -(G * h))) H

/-- The modulus of differentiability of `Ξ` on `[−T, T]`. -/
abbrev xdω (T : Nat) : Nat → Nat := (Xi_hasDeriv (T + 1)).1

/-- **`Ξ` is differentiable on `[−T, T]` with derivative `Ξ′`**:
`|Ξ(y) − Ξ(x) − Ξ′(x)(y − x)| ≤ |y − x|/(k+1)` for `|y − x| ≤ 1/(xdω T k + 1)`. -/
theorem RXi_deriv {T : Nat} (k : Nat) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq T)))
    (hy : R.Le (R.abs y) (R.ofQ (mq T))) (h : R.Le (R.abs (y + -x)) (R.ofQ (invSucc (xdω T k)))) :
    R.Le (R.abs (RXi y + -RXi x + -(RXd x * (y + -x)))) (R.ofQ (invSucc k) * R.abs (y + -x)) := by
  have E := wLine_add x y
  have hb : Ball (T + 1) (wLine x + ofR (y + -x) * dirU) := Ball_respects (T + 1) (eqv_symm E) (wLine_ball hy)
  have hn : R.Le (norm (ofR (y + -x) * dirU)) (R.abs (y + -x)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) norm_dirU)))
      (half_mul_abs_le _)
  have hD := (Xi_hasDeriv (T + 1)).2 k (wLine x) (ofR (y + -x) * dirU) (wLine_ball hx) hb (R.le_trans hn h)
  have h1 : R.Le (R.abs ((Xi (wLine x + ofR (y + -x) * dirU)).re + -(Xi (wLine x)).re
      + -(Xid (wLine x) * (ofR (y + -x) * dirU)).re)) (R.ofQ (invSucc k) * norm (ofR (y + -x) * dirU)) :=
    re_lin_le hD
  have e1 : R.Eqv (RXi y) (Xi (wLine x + ofR (y + -x) * dirU)).re := R.eqv_symm (Xi_respects E).1
  have e2 : R.Eqv (RXd x * (y + -x)) (Xid (wLine x) * (ofR (y + -x) * dirU)).re :=
    R.eqv_symm (re_mul_dir (Xid (wLine x)) (y + -x))
  have e3 : R.Eqv (RXi y + -RXi x + -(RXd x * (y + -x)))
      ((Xi (wLine x + ofR (y + -x) * dirU)).re + -(Xi (wLine x)).re
        + -(Xid (wLine x) * (ofR (y + -x) * dirU)).re) :=
    R.add_respects (R.add_respects e1 (R.eqv_refl (-RXi x))) (R.neg_respects e2)
  exact R.le_trans (R.le_of_eqv (R.abs_respects e3))
    (R.le_trans h1 (R.mul_le_mul_ofQ (invSucc_nonneg k) hn))

/-! ## A grid mean value theorem with the point as data -/

namespace RolleQ

/-- `F′` is a derivative of `F` at the rational points of `[−T, T]`, for rational forward steps:
`|F(x + h) − F(x) − F′(x)·h| ≤ h/(k+1)` for `0 ≤ h ≤ 1/(ω k + 1)`. -/
def Der (F F' : R → R) (T : Nat) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (x h : Q), Q.Le (Q.abs x) (mq T) → Q.Le (Q.abs (x + h)) (mq T) → Q.Le 0 h →
    Q.Le h (invSucc (ω k)) →
    R.Le (R.abs (F (R.ofQ (x + h)) + -F (R.ofQ x) + -(F' (R.ofQ x) * R.ofQ h))) (R.ofQ (invSucc k * h))

theorem Der.neg {F F' : R → R} {T : Nat} {ω : Nat → Nat} (h : Der F F' T ω) :
    Der (fun t => -F t) (fun t => -F' t) T ω := fun k x d h1 h2 h3 h4 =>
  R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv
    [F (R.ofQ (x + d)), F (R.ofQ x), F' (R.ofQ x), R.ofQ d]
    (e1 := .add (.add (.neg (.var 0)) (.neg (.neg (.var 1)))) (.neg (.mul (.neg (.var 2)) (.var 3))))
    (e2 := .neg (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3))))) fun v => by qring))
    (R.abs_neg_eqv _)) (h k x d h1 h2 h3 h4)

/-- **One step**: if `F′(x) ≤ q` then `F(x + h) ≤ F(x) + (q + 1/(k+1))·h`. -/
theorem Der.step {F F' : R → R} {T : Nat} {ω : Nat → Nat} (hD : Der F F' T ω) (k : Nat) {x h q : Q}
    (h1 : Q.Le (Q.abs x) (mq T)) (h2 : Q.Le (Q.abs (x + h)) (mq T)) (h3 : Q.Le 0 h)
    (h4 : Q.Le h (invSucc (ω k))) (hq : R.Le (F' (R.ofQ x)) (R.ofQ q)) :
    R.Le (F (R.ofQ (x + h))) (F (R.ofQ x) + R.ofQ ((q + invSucc k) * h)) := by
  have A := R.le_trans (R.le_abs_self' _) (hD k x h h1 h2 h3 h4)
  have B : R.Le (F' (R.ofQ x) * R.ofQ h) (R.ofQ q * R.ofQ h) := R.mul_le_mul_nonneg hq (R.ofQ_le h3)
  refine R.le_trans (R.le_of_eqv (RE.eqv [F (R.ofQ (x + h)), F (R.ofQ x), F' (R.ofQ x) * R.ofQ h]
    (e1 := .var 0) (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.add (.var 1) (.var 2)))
    fun v => by qring)) ?_
  refine R.le_trans (R.add_le_add A (R.add_le_add (R.le_refl _) B)) (R.le_of_eqv ?_)
  exact RE.eqv [F (R.ofQ x)] (e1 := .add (.const (invSucc k * h)) (.add (.var 0) (.mul (.const q) (.const h))))
    (e2 := .add (.var 0) (.const ((q + invSucc k) * h))) fun v => by qring

theorem grid_succ (a h : Q) (N : Nat) : Q.Eqv (a + mq (N + 1) * h) (a + mq N * h + h) := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem tele_zero (c : Q) : Q.Eqv 0 (mq 0 * c) := by
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; iring

theorem tele_succ (c : Q) (N : Nat) : Q.Eqv (mq N * c + c) (mq (N + 1) * c) := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- **Telescoping over a grid**: if `F′ ≤ q` at the first `N` grid points, then
`F(a + N·h) ≤ F(a) + N·(q + 1/(k+1))·h`. -/
theorem Der.tele {F F' : R → R} {T : Nat} {ω : Nat → Nat} (hF : ∀ t t', R.Eqv t t' → R.Eqv (F t) (F t'))
    (hD : Der F F' T ω) (k : Nat) {a h q : Q} (h3 : Q.Le 0 h) (h4 : Q.Le h (invSucc (ω k))) (N : Nat) :
    (∀ i, i ≤ N → Q.Le (Q.abs (a + mq i * h)) (mq T)) →
      (∀ i, i < N → R.Le (F' (R.ofQ (a + mq i * h))) (R.ofQ q)) →
      R.Le (F (R.ofQ (a + mq N * h))) (F (R.ofQ (a + mq 0 * h)) + R.ofQ (mq N * ((q + invSucc k) * h))) := by
  induction N with
  | zero =>
    intro _ _
    exact R.le_of_eqv (RE.eqv [F (R.ofQ (a + mq 0 * h))] (e1 := .var 0)
      (e2 := .add (.var 0) (.const (mq 0 * ((q + invSucc k) * h)))) fun v => by
        refine Q.eqv_trans ?_ (Q.add_respects (Q.eqv_refl (v 0)) (tele_zero _))
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; push_cast; iring)
  | succ N ih =>
    intro hT hq
    have ih' := ih (fun i hi => hT i (Nat.le_succ_of_le hi)) (fun i hi => hq i (Nat.lt_succ_of_lt hi))
    have e := grid_succ a h N
    have s := hD.step k (hT N (Nat.le_succ N))
      (Q.le_of_eqv_of_le (Q.abs_respects e) (hT (N + 1) (Nat.le_refl _))) h3 h4
      (hq N (Nat.lt_succ_self N))
    refine R.le_of_eqv_of_le (hF _ _ (R.ofQ_eqv e)) (R.le_trans s ?_)
    refine R.le_trans (R.add_le_add ih' (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [F (R.ofQ (a + mq 0 * h))]
      (e1 := .add (.add (.var 0) (.const (mq N * ((q + invSucc k) * h)))) (.const ((q + invSucc k) * h)))
      (e2 := .add (.var 0) (.const (mq (N + 1) * ((q + invSucc k) * h)))) fun v => by
        refine Q.eqv_trans ?_ (Q.add_respects (Q.eqv_refl (v 0)) (tele_succ _ N))
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den]; push_cast; iring

/-- The test `a + 1/(n+1) < xₙ`: if it holds then `a ≤ x`, and if it fails then `x ≤ a + 2/(n+1)`. -/
def geT (x : R) (a : Q) (n : Nat) : Bool := !decide (Q.Le (x.seq n) (a + invSucc n))

theorem geT_true {x : R} {a : Q} {n : Nat} (h : geT x a n = true) : R.Le (R.ofQ a) x := by
  have hq : ¬ Q.Le (x.seq n) (a + invSucc n) := by simpa [geT] using h
  have hlt : Q.Le (a + invSucc n) (x.seq n) := Q.le_of_lt (Q.lt_of_not_le hq)
  refine R.le_trans ?_ (hi_of_abs (R.abs_sub_seq x n))
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.ofQ_le hlt) (R.le_refl (-R.ofQ (invSucc n))))
  exact RE.eqv [] (e1 := .const a) (e2 := .add (.const (a + invSucc n)) (.neg (.const (invSucc n)))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem geT_false {x : R} {a : Q} {n : Nat} (h : geT x a n = false) :
    R.Le x (R.ofQ (a + invSucc n + invSucc n)) := by
  have hq : Q.Le (x.seq n) (a + invSucc n) := by simpa [geT] using h
  refine R.le_trans (aux_le (lo_of_abs (R.abs_sub_seq x n)))
    (R.le_trans (R.add_le_add (R.ofQ_le hq) (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (a + invSucc n)) (.const (invSucc n)))
    (e2 := .const (a + invSucc n + invSucc n)) fun v => Q.eqv_refl _

/-- **The first index below `N` at which `p` holds** (and `N`-dependent junk if there is none). -/
def fstT (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | N + 1 => if p 0 then 0 else fstT (fun i => p (i + 1)) N + 1

theorem fstT_spec (N : Nat) : ∀ p : Nat → Bool,
    (fstT p N < N ∧ p (fstT p N) = true) ∨ (∀ i, i < N → p i = false) := by
  induction N with
  | zero => exact fun p => Or.inr (fun i hi => absurd hi (Nat.not_lt_zero i))
  | succ N ih =>
    intro p
    cases h : p 0 with
    | true =>
      refine Or.inl ?_
      have e : fstT p (N + 1) = 0 := by simp [fstT, h]
      rw [e]
      exact ⟨Nat.succ_pos N, h⟩
    | false =>
      have e : fstT p (N + 1) = fstT (fun i => p (i + 1)) N + 1 := by simp [fstT, h]
      rcases ih (fun i => p (i + 1)) with ⟨h1, h2⟩ | hall
      · refine Or.inl ?_
        rw [e]
        exact ⟨Nat.succ_lt_succ h1, h2⟩
      · refine Or.inr (fun i hi => ?_)
        cases i with
        | zero => exact h
        | succ i => exact hall i (Nat.lt_of_succ_lt_succ hi)

/-- The index found by the search for `F′ ≥ p` on the grid `a + i·h`, `i < N`. -/
def idx (F' : R → R) (a h p : Q) (n N : Nat) : Nat :=
  fstT (fun i => geT (F' (R.ofQ (a + mq i * h))) p n) N

theorem add_cancel_le {x a b : R} (h : R.Le (x + a) (x + b)) : R.Le a b :=
  R.le_trans (R.le_of_eqv (RE.eqv [x, a] (e1 := .var 1) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0)))
    fun v => by qring))
    (R.le_trans (R.add_le_add h (R.le_refl (-x))) (R.le_of_eqv (RE.eqv [x, b]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qring)))

/-- **A grid mean value theorem, with the point as data.** If `F` rises by `δ` over `N` grid steps and
`N·(p + 2/(n+1) + 1/(k+1))·h < δ`, then the search finds a grid point with `F′ ≥ p`. The search cannot
fail: if `F′ ≤ p + 2/(n+1)` at every grid point, the steps add up to less than `δ`. -/
theorem mvt {F F' : R → R} {T : Nat} {ω : Nat → Nat} (hF : ∀ t t', R.Eqv t t' → R.Eqv (F t) (F t'))
    (hD : Der F F' T ω) (k n N : Nat) {a h p δ : Q} (h3 : Q.Le 0 h) (h4 : Q.Le h (invSucc (ω k)))
    (hT : ∀ i, i ≤ N → Q.Le (Q.abs (a + mq i * h)) (mq T))
    (hδ : R.Le (F (R.ofQ (a + mq 0 * h)) + R.ofQ δ) (F (R.ofQ (a + mq N * h))))
    (hlt : Q.Lt (mq N * ((p + invSucc n + invSucc n + invSucc k) * h)) δ) :
    idx F' a h p n N < N ∧ R.Le (R.ofQ p) (F' (R.ofQ (a + mq (idx F' a h p n N) * h))) := by
  rcases fstT_spec N (fun i => geT (F' (R.ofQ (a + mq i * h))) p n) with ⟨h1, h2⟩ | hall
  · exact ⟨h1, geT_true h2⟩
  · have t := hD.tele hF k h3 h4 N hT (fun i hi => geT_false (hall i hi))
    exact absurd hlt (Q.not_lt_of_le (R.ofQ_le_reflect (add_cancel_le (R.le_trans hδ t))))

/-- The margin index of the derivative sign: `K = 8T(m+1)`. -/
def K (m T : Nat) : Nat := 8 * T * (m + 1)

/-- The number of grid steps, minus one. -/
def M (ω : Nat → Nat) (m T : Nat) : Nat := 2 * T * (ω (K m T) + 1) + ω (K m T)

/-- The grid step. -/
abbrev step (ω : Nat → Nat) (m T : Nat) (a b : Q) : Q := (b + -a) * invSucc (M ω m T)

/-- **The Rolle point**: the first grid point of `[a, b]` at which `F′ ≥ 1/(K+1)` is seen. -/
def pt (F' : R → R) (ω : Nat → Nat) (m T : Nat) (a b : Q) : Q :=
  a + mq (idx F' a (step ω m T a b) (invSucc (K m T)) (K m T) (M ω m T + 1)) * step ω m T a b

theorem mq_two (T : Nat) : Q.Eqv (mq T + mq T) (mq (T + T)) := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring

theorem sum_eqv (a b : Q) (K M : Nat) :
    Q.Eqv (mq (M + 1) * ((invSucc K + invSucc K + invSucc K + invSucc K) * ((b + -a) * invSucc M)))
      (mq 4 * invSucc K * (b + -a)) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
  push_cast; iring

theorem eight_eqv (T K : Nat) : Q.Eqv (mq 4 * invSucc K * mq (T + T)) (mq (8 * T) * invSucc K) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- **Rolle with the point as data.** If `F(a) ≤ −1/(m+1)` and `F(b) ≥ 1/(m+1)` at rationals `a ≤ b` of
`[−T, T]`, the Rolle point `c ∈ [a, b]` has `F′(c) ≥ 1/(K+1)`, `K = 8T(m+1)`. -/
theorem rolle {F F' : R → R} {T : Nat} {ω : Nat → Nat} (hF : ∀ t t', R.Eqv t t' → R.Eqv (F t) (F t'))
    (hD : Der F F' T ω) {m : Nat} {a b : Q} (ha : Q.Le (Q.abs a) (mq T)) (hb : Q.Le (Q.abs b) (mq T))
    (hab : Q.Le a b) (h1 : R.Le (F (R.ofQ a)) (R.ofQ (-invSucc m)))
    (h2 : R.Le (R.ofQ (invSucc m)) (F (R.ofQ b))) :
    Q.Le a (pt F' ω m T a b) ∧ Q.Le (pt F' ω m T a b) b ∧ Q.Le (Q.abs (pt F' ω m T a b)) (mq T) ∧
      R.Le (R.ofQ (invSucc (K m T))) (F' (R.ofQ (pt F' ω m T a b))) := by
  have hba : Q.Le 0 (b + -a) := Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (a + -a) by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; iring))
    (Q.add_le_add hab (Q.le_refl _))
  have hna : Q.Le (-a) (mq T) := Q.le_trans (Q.le_abs_self (-a)) (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg a)) ha)
  have hbT : Q.Le b (mq T) := Q.le_trans (Q.le_abs_self b) hb
  have hL2 : Q.Le (b + -a) (mq (T + T)) := Q.le_of_le_of_eqv (Q.add_le_add hbT hna) (mq_two T)
  have hL : Q.Le (b + -a) (mq (2 * T + 1)) :=
    Q.le_trans hL2 (ofInt_le (Int.ofNat_le.2 (by omega)))
  unfold pt step
  generalize hM : M ω m T = M'
  have hh0 : Q.Le 0 ((b + -a) * invSucc M') := Q.mul_nonneg hba (invSucc_nonneg _)
  have hhw : Q.Le ((b + -a) * invSucc M') (invSucc (ω (K m T))) := by
    rw [← hM]
    exact Q.le_trans (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv
      (Q.mul_le_mul_left' (invSucc_nonneg _) hL) (Q.mul_comm _ _))) (Q.le_of_eqv (gM_eqv (2 * T) _))
  have hin : ∀ i, i ≤ M' + 1 → Q.Le a (a + mq i * ((b + -a) * invSucc M')) ∧
      Q.Le (a + mq i * ((b + -a) * invSucc M')) b := fun i hi => by
    have hmul : Q.Le (mq i * ((b + -a) * invSucc M')) (mq (M' + 1) * ((b + -a) * invSucc M')) :=
      Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv (Q.mul_le_mul_left'
        (Q.mul_nonneg hba (invSucc_nonneg _)) (ofInt_le (Int.ofNat_le.2 hi))) (Q.mul_comm _ _))
    refine ⟨Q.le_trans (Q.le_of_eqv (show Q.Eqv a (a + 0) by unfold Q.Eqv; simp only [add_num, add_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))
      (Q.add_le_add (Q.le_refl _) (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg hba (invSucc_nonneg _)))), ?_⟩
    exact Q.le_trans (Q.add_le_add (Q.le_refl a) hmul) (Q.le_of_eqv (grid_end_eqv a b M'))
  have hT : ∀ i, i ≤ M' + 1 → Q.Le (Q.abs (a + mq i * ((b + -a) * invSucc M'))) (mq T) := fun i hi =>
    Q.abs_le_of_bounds (Q.le_trans (hin i hi).2 hbT) (Q.le_trans (Q.neg_le_of_abs_le ha) (hin i hi).1)
  have hδ : R.Le (F (R.ofQ (a + mq 0 * ((b + -a) * invSucc M'))) + R.ofQ (invSucc m + invSucc m))
      (F (R.ofQ (a + mq (M' + 1) * ((b + -a) * invSucc M')))) := by
    refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (hF _ _ (R.ofQ_eqv (grid_zero_eqv a b M'))) h1)
      (R.le_refl _)) (R.le_trans (R.le_of_eqv ?_) (R.le_of_le_of_eqv h2
        (hF _ _ (R.ofQ_eqv (Q.eqv_symm (grid_end_eqv a b M'))))))
    exact RE.eqv [] (e1 := .add (.const (-invSucc m)) (.const (invSucc m + invSucc m)))
      (e2 := .const (invSucc m)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  have hlt : Q.Lt (mq (M' + 1) * ((invSucc (K m T) + invSucc (K m T) + invSucc (K m T) + invSucc (K m T))
      * ((b + -a) * invSucc M'))) (invSucc m + invSucc m) := by
    refine Q.lt_of_le_of_lt (Q.le_of_eqv_of_le (Q.eqv_symm (sum_eqv a b (K m T) M')) ?_) (Q.lt_add_of_pos (invSucc_pos' m))
    refine Q.le_trans (Q.mul_le_mul_left' (Q.mul_nonneg (ofInt_nonneg 4) (invSucc_nonneg _)) hL2) ?_
    exact Q.le_of_eqv_of_le (Q.eqv_symm (eight_eqv T (K m T))) (frac_leN (Nat.le_succ _))
  obtain ⟨hi, hd⟩ := mvt (F' := F') hF hD (K m T) (K m T) (M' + 1) hh0 hhw hT hδ hlt
  exact ⟨(hin _ (Nat.le_of_lt hi)).1, (hin _ (Nat.le_of_lt hi)).2, hT _ (Nat.le_of_lt hi), hd⟩

end RolleQ

/-! ## Rolle for `Ξ` -/

/-- **`Ξ′` is a derivative of `Ξ` at rational points**, in the form used by the grid search. -/
theorem RXi_der (T : Nat) : RolleQ.Der RXi RXd T (xdω T) := fun k x h h1 h2 h3 h4 => by
  have e : R.Eqv (R.ofQ (x + h) + -R.ofQ x) (R.ofQ h) :=
    RE.eqv [] (e1 := .add (.const (x + h)) (.neg (.const x))) (e2 := .const h) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  have ea : R.Eqv (R.abs (R.ofQ (x + h) + -R.ofQ x)) (R.ofQ h) :=
    R.eqv_trans (R.abs_respects e) (R.abs_of_nonneg (R.ofQ_le h3))
  have D := RXi_deriv (T := T) k (R.abs_ofQ_le h1) (R.abs_ofQ_le h2) (R.le_of_eqv_of_le ea (R.ofQ_le h4))
  have e2 : R.Eqv (R.abs (RXi (R.ofQ (x + h)) + -RXi (R.ofQ x) + -(RXd (R.ofQ x) * R.ofQ h)))
      (R.abs (RXi (R.ofQ (x + h)) + -RXi (R.ofQ x) + -(RXd (R.ofQ x) * (R.ofQ (x + h) + -R.ofQ x)))) :=
    R.abs_respects (R.add_respects (R.eqv_refl _)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm e))))
  have e3 : R.Eqv (R.ofQ (invSucc k) * R.abs (R.ofQ (x + h) + -R.ofQ x)) (R.ofQ (invSucc k * h)) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) ea) (RE.eqv [] (e1 := .mul (.const (invSucc k)) (.const h))
      (e2 := .const (invSucc k * h)) fun v => Q.eqv_refl _)
  exact R.le_of_eqv_of_le e2 (R.le_trans D (R.le_of_eqv e3))

theorem neg_flip1 {x : R} {q : Q} (h : R.Le x (R.ofQ (-q))) : R.Le (R.ofQ q) (-x) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const q) (e2 := .neg (.const (-q))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring) (R.neg_le_neg h)

theorem neg_flip2 {x : R} {q : Q} (h : R.Le (R.ofQ q) x) : R.Le (-x) (R.ofQ (-q)) :=
  R.le_of_le_of_eqv (R.neg_le_neg h) (RE.eqv [] (e1 := .neg (.const q)) (e2 := .const (-q)) fun v =>
    Q.eqv_refl _)

theorem neg_flip3 {x : R} {q : Q} (h : R.Le (R.ofQ q) (-x)) : R.Le x (R.ofQ (-q)) :=
  R.le_of_eqv_of_le (RE.eqv [x] (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qring) (neg_flip2 h)

/-- **The Rolle point of `Ξ`** between rationals `a ≤ b`: `true` searches for `Ξ′ ≥ 1/(K+1)` (for `Ξ`
rising from `a` to `b`), `false` for `Ξ′ ≤ −1/(K+1)` (for `Ξ` falling). -/
def rollePt : Bool → Nat → Nat → Q → Q → Q
  | true, m, T, a, b => RolleQ.pt RXd (xdω T) m T a b
  | false, m, T, a, b => RolleQ.pt (fun t => -RXd t) (xdω T) m T a b

/-- **Rolle, rising.** If `Ξ(a) ≤ −1/(m+1)` and `Ξ(b) ≥ 1/(m+1)` at rationals `a ≤ b` of `[−T, T]`, the
Rolle point `c ∈ [a, b]` has `Ξ′(c) ≥ 1/(K+1)` with `K = 8T(m+1)`. -/
theorem rolle_up {m T : Nat} {a b : Q} (ha : Q.Le (Q.abs a) (mq T)) (hb : Q.Le (Q.abs b) (mq T))
    (hab : Q.Le a b) (h1 : R.Le (RXi (R.ofQ a)) (R.ofQ (-invSucc m)))
    (h2 : R.Le (R.ofQ (invSucc m)) (RXi (R.ofQ b))) :
    Q.Le a (rollePt true m T a b) ∧ Q.Le (rollePt true m T a b) b ∧
      Q.Le (Q.abs (rollePt true m T a b)) (mq T) ∧
      R.Le (R.ofQ (invSucc (RolleQ.K m T))) (RXd (R.ofQ (rollePt true m T a b))) :=
  RolleQ.rolle (fun _ _ h => RXi_respects h) (RXi_der T) ha hb hab h1 h2

/-- **Rolle, falling.** If `Ξ(a) ≥ 1/(m+1)` and `Ξ(b) ≤ −1/(m+1)`, the Rolle point `c ∈ [a, b]` has
`Ξ′(c) ≤ −1/(K+1)`. -/
theorem rolle_dn {m T : Nat} {a b : Q} (ha : Q.Le (Q.abs a) (mq T)) (hb : Q.Le (Q.abs b) (mq T))
    (hab : Q.Le a b) (h1 : R.Le (R.ofQ (invSucc m)) (RXi (R.ofQ a)))
    (h2 : R.Le (RXi (R.ofQ b)) (R.ofQ (-invSucc m))) :
    Q.Le a (rollePt false m T a b) ∧ Q.Le (rollePt false m T a b) b ∧
      Q.Le (Q.abs (rollePt false m T a b)) (mq T) ∧
      R.Le (RXd (R.ofQ (rollePt false m T a b))) (R.ofQ (-invSucc (RolleQ.K m T))) := by
  obtain ⟨c1, c2, c3, c4⟩ := RolleQ.rolle (F := fun t => -RXi t) (F' := fun t => -RXd t)
    (fun _ _ h => R.neg_respects (RXi_respects h)) (RXi_der T).neg ha hb hab (neg_flip2 h1) (neg_flip1 h2)
  exact ⟨c1, c2, c3, neg_flip3 c4⟩

/-! ## Approximate zeros of `Ξ′` -/

/-- The modulus of continuity of `Ξ′` on `[−T, T]`. -/
abbrev xdW (T : Nat) : Nat → Nat := XdW (T + 1)

/-- **`Ξ′` is uniformly continuous on `[−T, T]`.** -/
theorem RXd_uc {T : Nat} (k : Nat) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq T)))
    (hy : R.Le (R.abs y) (R.ofQ (mq T))) (h : R.Le (R.abs (x + -y)) (R.ofQ (invSucc (xdW T k)))) :
    R.Le (R.abs (RXd x + -RXd y)) (R.ofQ (invSucc k)) := by
  have hu := Xid_ucs (T + 1) k (wLine x) (wLine y) (wLine_ball hx) (wLine_ball hy)
    (R.le_trans (wLine_sub_le x y) h)
  have hi : R.Le (R.abs ((Xid (wLine x)).im + -(Xid (wLine y)).im))
      (norm (Xid (wLine x) + -Xid (wLine y))) := abs_im_le (Xid (wLine x) + -Xid (wLine y))
  have e : R.Eqv (R.abs (RXd x + -RXd y))
      (R.abs (R.ofQ (invSucc 1) * ((Xid (wLine x)).im + -(Xid (wLine y)).im))) :=
    R.eqv_trans (R.abs_respects (RE.eqv [(Xid (wLine x)).im, (Xid (wLine y)).im]
      (e1 := .add (.neg (.mul (.const (invSucc 1)) (.var 0))) (.neg (.neg (.mul (.const (invSucc 1)) (.var 1)))))
      (e2 := .neg (.mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 1))))) fun v => by qrh2))
      (R.abs_neg_eqv _)
  exact R.le_of_eqv_of_le e (R.le_trans (abs_half_le _) (R.le_trans hi hu))

/-- The point for `Ξ′(a) ≤ 0 ≤ Ξ′(b)`. -/
def xdPt (T L : Nat) (a b : Q) (k : Nat) : Q := ivtPt RXd a b L (xdW T) k

/-- The point for `Ξ′(a) ≥ 0 ≥ Ξ′(b)`. -/
def xdPt' (T L : Nat) (a b : Q) (k : Nat) : Q := ivtPt (fun t => -RXd t) a b L (xdW T) k

/-- **A sign change of `Ξ′` on `[a, b] ⊆ [−T, T]` gives, for every `k`, an explicit rational `t ∈ [a, b]`
with `|Ξ′(t)| ≤ 1/(k+1)`** (here `Ξ′(a) ≤ 0 ≤ Ξ′(b)`). This is an approximate zero, not a zero. -/
theorem xid_small {T L : Nat} {a b : Q} (hab : Q.Le a b) (hTa : Q.Le (-(mq T)) a) (hTb : Q.Le b (mq T))
    (hL : Q.Le (b + -a) (mq (L + 1))) (ha : R.Le (RXd (R.ofQ a)) (R.ofQ 0))
    (hb : R.Le (R.ofQ 0) (RXd (R.ofQ b))) (k : Nat) :
    Q.Le a (xdPt T L a b k) ∧ Q.Le (xdPt T L a b k) b ∧
      R.Le (R.abs (RXd (R.ofQ (xdPt T L a b k)))) (R.ofQ (invSucc k)) :=
  uc_ivt RXd (fun _ _ h => RXd_respects h) hab hL (xdW T)
    (fun k x y hx1 hx2 hy1 hy2 h => RXd_uc k (absQ_le hTa hTb hx1 hx2) (absQ_le hTa hTb hy1 hy2) h) ha hb k

/-- **The same for `Ξ′(a) ≥ 0 ≥ Ξ′(b)`.** -/
theorem xid_small' {T L : Nat} {a b : Q} (hab : Q.Le a b) (hTa : Q.Le (-(mq T)) a) (hTb : Q.Le b (mq T))
    (hL : Q.Le (b + -a) (mq (L + 1))) (ha : R.Le (R.ofQ 0) (RXd (R.ofQ a)))
    (hb : R.Le (RXd (R.ofQ b)) (R.ofQ 0)) (k : Nat) :
    Q.Le a (xdPt' T L a b k) ∧ Q.Le (xdPt' T L a b k) b ∧
      R.Le (R.abs (RXd (R.ofQ (xdPt' T L a b k)))) (R.ofQ (invSucc k)) := by
  have hneg : ∀ u v : R, R.Eqv (R.abs (-u + -(-v))) (R.abs (u + -v)) := fun u v =>
    R.eqv_trans (R.abs_respects (RE.eqv [u, v] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qring)) (R.abs_neg_eqv _)
  obtain ⟨h1, h2, h3⟩ := uc_ivt (fun t => -RXd t) (fun _ _ h => R.neg_respects (RXd_respects h)) hab hL (xdW T)
    (fun k x y hx1 hx2 hy1 hy2 h => R.le_of_eqv_of_le (hneg _ _)
      (RXd_uc k (absQ_le hTa hTb hx1 hx2) (absQ_le hTa hTb hy1 hy2) h))
    (R.le_of_le_of_eqv (R.neg_le_neg ha) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrh2))
    (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrh2) (R.neg_le_neg hb)) k
  exact ⟨h1, h2, R.le_of_eqv_of_le (R.eqv_symm (R.abs_neg_eqv _)) h3⟩

/-! ## The derivative sample of a sign sample -/

/-- **A strict sign of `Ξ′` at `c`**, with margin `1/(K+1)`. -/
def DgAt (K : Nat) (c : Q) : Sg → Prop
  | .neg => R.Le (RXd (R.ofQ c)) (R.ofQ (-invSucc K))
  | .zero => True
  | .pos => R.Le (R.ofQ (invSucc K)) (RXd (R.ofQ c))

/-- **A certified sample of `Ξ′` to the right of `u`**: the points increase (weakly), lie in `[−T, T]`,
and each carries a certified sign of `Ξ′`. -/
def DOk (K T : Nat) : Q → List (Q × Sg) → Prop
  | _, [] => True
  | u, p :: l => Q.Le u p.1 ∧ Q.Le (Q.abs p.1) (mq T) ∧ DgAt K p.1 p.2 ∧ DOk K T p.1 l

/-- A certified sample of `Ξ′`. -/
def DWf (K T : Nat) : List (Q × Sg) → Prop
  | [] => True
  | p :: l => DOk K T p.1 (p :: l)

theorem DOk.wf {K T : Nat} {u : Q} : ∀ {l : List (Q × Sg)}, DOk K T u l → DWf K T l
  | [], _ => True.intro
  | _ :: _, h => ⟨Q.le_refl _, h.2⟩

/-- The sign of a state: `true` is `+`. -/
def bsg : Bool → Sg
  | true => .pos
  | false => .neg

/-- **The derivative sample**, read off a sample of `Ξ`: the state is the last strict sign `b` and the
point `t0` where it was seen; each time the strict sign flips, the Rolle point between `t0` and the new
point is emitted with the sign of the flip. -/
def dBuild (m T : Nat) : Bool → Q → List (Q × Sg) → List (Q × Sg)
  | _, _, [] => []
  | b, t0, (_, .zero) :: l => dBuild m T b t0 l
  | true, _, (t, .pos) :: l => dBuild m T true t l
  | false, _, (t, .neg) :: l => dBuild m T false t l
  | true, t0, (t, .neg) :: l => (rollePt false m T t0 t, .neg) :: dBuild m T false t l
  | false, t0, (t, .pos) :: l => (rollePt true m T t0 t, .pos) :: dBuild m T true t l

/-- The derivative sample of a list: start at the first strict sign. -/
def dTop (m T : Nat) : List (Q × Sg) → List (Q × Sg)
  | [] => []
  | (_, .zero) :: l => dTop m T l
  | (t, .pos) :: l => dBuild m T true t l
  | (t, .neg) :: l => dBuild m T false t l

theorem dBuild_ok {r : Rct} {m g T μ : Nat} : ∀ (l : List (Q × Sg)) (b : Bool) (t0 u v : Q),
    Q.Le (Q.abs t0) (mq T) → SgAt m t0 (bsg b) → Q.Le t0 u → Q.Le v t0 → SOk r m g T μ u l →
    DOk (RolleQ.K m T) T v (dBuild m T b t0 l)
  | [], b, _, _, _, _, _, _, _, _ => by cases b <;> exact True.intro
  | (t, .zero) :: l, b, t0, u, v, h0, hs, hu, hv, hok => by
    have key := dBuild_ok l b t0 (t + invSucc g) v h0 hs
      (Q.le_trans hu (Q.le_trans hok.1 (sv_le_add t g))) hv hok.2.2
    cases b <;> exact key
  | (t, .pos) :: l, true, t0, u, v, _, _, hu, hv, hok =>
    dBuild_ok l true t (t + invSucc g) v hok.2.1.hT hok.2.1.hsg (sv_le_add t g)
      (Q.le_trans hv (Q.le_trans hu hok.1)) hok.2.2
  | (t, .neg) :: l, false, t0, u, v, _, _, hu, hv, hok =>
    dBuild_ok l false t (t + invSucc g) v hok.2.1.hT hok.2.1.hsg (sv_le_add t g)
      (Q.le_trans hv (Q.le_trans hu hok.1)) hok.2.2
  | (t, .neg) :: l, true, t0, u, v, h0, hs, hu, hv, hok => by
    obtain ⟨c1, c2, c3, c4⟩ := rolle_dn (m := m) h0 hok.2.1.hT (Q.le_trans hu hok.1) hs hok.2.1.hsg
    exact ⟨Q.le_trans hv c1, c3, c4, dBuild_ok l false t (t + invSucc g) _ hok.2.1.hT hok.2.1.hsg
      (sv_le_add t g) c2 hok.2.2⟩
  | (t, .pos) :: l, false, t0, u, v, h0, hs, hu, hv, hok => by
    obtain ⟨c1, c2, c3, c4⟩ := rolle_up (m := m) h0 hok.2.1.hT (Q.le_trans hu hok.1) hs hok.2.1.hsg
    exact ⟨Q.le_trans hv c1, c3, c4, dBuild_ok l true t (t + invSucc g) _ hok.2.1.hT hok.2.1.hsg
      (sv_le_add t g) c2 hok.2.2⟩

theorem dTop_ok {r : Rct} {m g T μ : Nat} : ∀ (l : List (Q × Sg)) (u : Q), SOk r m g T μ u l →
    DWf (RolleQ.K m T) T (dTop m T l)
  | [], _, _ => True.intro
  | (t, .zero) :: l, _, hok => dTop_ok l (t + invSucc g) hok.2.2
  | (t, .pos) :: l, _, hok => DOk.wf (dBuild_ok l true t (t + invSucc g) t hok.2.1.hT hok.2.1.hsg
      (sv_le_add t g) (Q.le_refl t) hok.2.2)
  | (t, .neg) :: l, _, hok => DOk.wf (dBuild_ok l false t (t + invSucc g) t hok.2.1.hT hok.2.1.hsg
      (sv_le_add t g) (Q.le_refl t) hok.2.2)

theorem DOk.all {K T : Nat} : ∀ {l : List (Q × Sg)} {u : Q}, DOk K T u l → ∀ p, p ∈ l →
    Q.Le (Q.abs p.1) (mq T) ∧ DgAt K p.1 p.2
  | [], _, _, _, hp => nomatch hp
  | _ :: _, _, h, p, hp => by
    cases hp with
    | head => exact ⟨h.2.1, h.2.2.1⟩
    | tail _ hp' => exact DOk.all h.2.2.2 p hp'

/-- **Every point of a certified sample of `Ξ′` lies in `[−T, T]` and carries its strict sign.** -/
theorem DWf.all {K T : Nat} : ∀ {l : List (Q × Sg)}, DWf K T l → ∀ p, p ∈ l →
    Q.Le (Q.abs p.1) (mq T) ∧ DgAt K p.1 p.2
  | [], _, _, hp => nomatch hp
  | _ :: _, h, p, hp => DOk.all h p hp

/-! ### Approximate critical points -/

theorem neg_invSucc_le (K : Nat) : Q.Le (-invSucc K) 0 :=
  Q.neg_le_of_abs_le (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg (Q.le_refl 0))) (invSucc_nonneg K))

/-- **The approximate zeros of `Ξ′` read off a sample of `Ξ′`**: one between each two consecutive strict
signs that differ, to accuracy `1/(k+1)`. -/
def zBuild (T k : Nat) : Bool → Q → List (Q × Sg) → List Q
  | _, _, [] => []
  | b, t0, (_, .zero) :: l => zBuild T k b t0 l
  | true, _, (t, .pos) :: l => zBuild T k true t l
  | false, _, (t, .neg) :: l => zBuild T k false t l
  | true, t0, (t, .neg) :: l => xdPt' T (T + T) t0 t k :: zBuild T k false t l
  | false, t0, (t, .pos) :: l => xdPt T (T + T) t0 t k :: zBuild T k true t l

def zTop (T k : Nat) : List (Q × Sg) → List Q
  | [] => []
  | (_, .zero) :: l => zTop T k l
  | (t, .pos) :: l => zBuild T k true t l
  | (t, .neg) :: l => zBuild T k false t l

/-- **A list of approximate zeros of `Ξ′`** to the right of `u`: increasing, in `[−T, T]`, with
`|Ξ′| ≤ 1/(k+1)` at each. -/
def ZOk (T k : Nat) : Q → List Q → Prop
  | _, [] => True
  | u, z :: l => Q.Le u z ∧ Q.Le (Q.abs z) (mq T) ∧ R.Le (R.abs (RXd (R.ofQ z))) (R.ofQ (invSucc k)) ∧
      ZOk T k z l

def ZWf (T k : Nat) : List Q → Prop
  | [] => True
  | z :: l => ZOk T k z (z :: l)

theorem ZOk.wf {T k : Nat} {u : Q} : ∀ {l : List Q}, ZOk T k u l → ZWf T k l
  | [], _ => True.intro
  | _ :: _, h => ⟨Q.le_refl _, h.2⟩

theorem ZOk.mono {T k : Nat} {u v : Q} (hvu : Q.Le v u) : ∀ {l : List Q}, ZOk T k u l → ZOk T k v l
  | [], _ => True.intro
  | _ :: _, h => ⟨Q.le_trans hvu h.1, h.2⟩

theorem zspan {T : Nat} {a b : Q} (ha : Q.Le (Q.abs a) (mq T)) (hb : Q.Le (Q.abs b) (mq T)) :
    Q.Le (b + -a) (mq (T + T + 1)) :=
  Q.le_trans (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_trans (Q.le_abs_self b) hb)
    (Q.le_trans (Q.le_abs_self (-a)) (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg a)) ha))) (RolleQ.mq_two T))
    (ofInt_le (Int.ofNat_le.2 (Nat.le_succ _)))

theorem zBuild_ok {K T k : Nat} : ∀ (l : List (Q × Sg)) (b : Bool) (t0 u v : Q),
    Q.Le (Q.abs t0) (mq T) → DgAt K t0 (bsg b) → Q.Le t0 u → Q.Le v t0 → DOk K T u l →
    ZOk T k v (zBuild T k b t0 l)
  | [], b, _, _, _, _, _, _, _, _ => by cases b <;> exact True.intro
  | (t, .zero) :: l, b, t0, u, v, h0, hs, hu, hv, hok => by
    have key := zBuild_ok (k := k) l b t0 t v h0 hs (Q.le_trans hu hok.1) hv hok.2.2.2
    cases b <;> exact key
  | (t, .pos) :: l, true, t0, u, v, _, _, hu, hv, hok =>
    zBuild_ok l true t t v hok.2.1 hok.2.2.1 (Q.le_refl t) (Q.le_trans hv (Q.le_trans hu hok.1)) hok.2.2.2
  | (t, .neg) :: l, false, t0, u, v, _, _, hu, hv, hok =>
    zBuild_ok l false t t v hok.2.1 hok.2.2.1 (Q.le_refl t) (Q.le_trans hv (Q.le_trans hu hok.1)) hok.2.2.2
  | (t, .neg) :: l, true, t0, u, v, h0, hs, hu, hv, hok => by
    have hab : Q.Le t0 t := Q.le_trans hu hok.1
    have hT : Q.Le (Q.abs t) (mq T) := hok.2.1
    have s0 : R.Le (R.ofQ (invSucc K)) (RXd (R.ofQ t0)) := hs
    have s1 : R.Le (RXd (R.ofQ t)) (R.ofQ (-invSucc K)) := hok.2.2.1
    have p0 : R.Le (R.ofQ 0) (RXd (R.ofQ t0)) := R.le_trans (R.ofQ_le (invSucc_nonneg K)) s0
    have p1 : R.Le (RXd (R.ofQ t)) (R.ofQ 0) := R.le_trans s1 (R.ofQ_le (neg_invSucc_le K))
    obtain ⟨c1, c2, c3⟩ := xid_small' (T := T) (L := T + T) hab (Q.neg_le_of_abs_le h0)
      (Q.le_trans (Q.le_abs_self t) hT) (zspan h0 hT) p0 p1 k
    have hrec := zBuild_ok (k := k) l false t t t hT hok.2.2.1 (Q.le_refl t) (Q.le_refl t) hok.2.2.2
    exact ⟨Q.le_trans hv c1, Q.abs_le_of_bounds (Q.le_trans c2 (Q.le_trans (Q.le_abs_self t) hT))
      (Q.le_trans (Q.neg_le_of_abs_le h0) c1), c3, ZOk.mono c2 hrec⟩
  | (t, .pos) :: l, false, t0, u, v, h0, hs, hu, hv, hok => by
    have hab : Q.Le t0 t := Q.le_trans hu hok.1
    have hT : Q.Le (Q.abs t) (mq T) := hok.2.1
    have s0 : R.Le (RXd (R.ofQ t0)) (R.ofQ (-invSucc K)) := hs
    have s1 : R.Le (R.ofQ (invSucc K)) (RXd (R.ofQ t)) := hok.2.2.1
    have p0 : R.Le (RXd (R.ofQ t0)) (R.ofQ 0) := R.le_trans s0 (R.ofQ_le (neg_invSucc_le K))
    have p1 : R.Le (R.ofQ 0) (RXd (R.ofQ t)) := R.le_trans (R.ofQ_le (invSucc_nonneg K)) s1
    obtain ⟨c1, c2, c3⟩ := xid_small (T := T) (L := T + T) hab (Q.neg_le_of_abs_le h0)
      (Q.le_trans (Q.le_abs_self t) hT) (zspan h0 hT) p0 p1 k
    have hrec := zBuild_ok (k := k) l true t t t hT hok.2.2.1 (Q.le_refl t) (Q.le_refl t) hok.2.2.2
    exact ⟨Q.le_trans hv c1, Q.abs_le_of_bounds (Q.le_trans c2 (Q.le_trans (Q.le_abs_self t) hT))
      (Q.le_trans (Q.neg_le_of_abs_le h0) c1), c3, ZOk.mono c2 hrec⟩

theorem zTop_ok {K T k : Nat} : ∀ (l : List (Q × Sg)) (u : Q), DOk K T u l → ZWf T k (zTop T k l)
  | [], _, _ => True.intro
  | (t, .zero) :: l, _, hok => zTop_ok l t hok.2.2.2
  | (t, .pos) :: l, _, hok => ZOk.wf (zBuild_ok l true t t t hok.2.1 hok.2.2.1 (Q.le_refl t) (Q.le_refl t)
      hok.2.2.2)
  | (t, .neg) :: l, _, hok => ZOk.wf (zBuild_ok l false t t t hok.2.1 hok.2.2.1 (Q.le_refl t) (Q.le_refl t)
      hok.2.2.2)

theorem zBuild_len (T k : Nat) : ∀ (l : List (Q × Sg)) (b : Bool) (t0 : Q),
    (zBuild T k b t0 l).length = SV.cnt b (l.map Prod.snd)
  | [], b, _ => by cases b <;> rfl
  | (_, .zero) :: l, b, t0 => by
    have key := zBuild_len T k l b t0
    cases b <;> exact key
  | (t, .pos) :: l, true, _ => zBuild_len T k l true t
  | (t, .neg) :: l, false, _ => zBuild_len T k l false t
  | (t, .neg) :: l, true, _ => congrArg (· + 1) (zBuild_len T k l false t)
  | (t, .pos) :: l, false, _ => congrArg (· + 1) (zBuild_len T k l true t)

theorem zTop_len (T k : Nat) : ∀ (l : List (Q × Sg)), (zTop T k l).length = SV.V (l.map Prod.snd)
  | [] => rfl
  | (_, .zero) :: l => zTop_len T k l
  | (t, .pos) :: l => zBuild_len T k l true t
  | (t, .neg) :: l => zBuild_len T k l false t

theorem ZOk.all {T k : Nat} : ∀ {l : List Q} {u : Q}, ZOk T k u l → ∀ z, z ∈ l →
    Q.Le (Q.abs z) (mq T) ∧ R.Le (R.abs (RXd (R.ofQ z))) (R.ofQ (invSucc k))
  | [], _, _, _, hp => nomatch hp
  | _ :: _, _, h, z, hp => by
    cases hp with
    | head => exact ⟨h.2.1, h.2.2.1⟩
    | tail _ hp' => exact ZOk.all h.2.2.2 z hp'

theorem ZWf.all {T k : Nat} : ∀ {l : List Q}, ZWf T k l → ∀ z, z ∈ l →
    Q.Le (Q.abs z) (mq T) ∧ R.Le (R.abs (RXd (R.ofQ z))) (R.ofQ (invSucc k))
  | [], _, _, hp => nomatch hp
  | _ :: _, h, z, hp => ZOk.all h z hp

/-! ### The signs of the derivative sample -/

/-- The signs emitted by `dBuild`: one for each flip of the strict sign. -/
def dsg : Bool → List Sg → List Sg
  | _, [] => []
  | b, .zero :: l => dsg b l
  | true, .pos :: l => dsg true l
  | false, .neg :: l => dsg false l
  | true, .neg :: l => .neg :: dsg false l
  | false, .pos :: l => .pos :: dsg true l

/-- The signs emitted by `dTop`. -/
def dsgTop : List Sg → List Sg
  | [] => []
  | .zero :: l => dsgTop l
  | .pos :: l => dsg true l
  | .neg :: l => dsg false l

theorem dBuild_signs (m T : Nat) : ∀ (l : List (Q × Sg)) (b : Bool) (t0 : Q),
    (dBuild m T b t0 l).map Prod.snd = dsg b (l.map Prod.snd)
  | [], b, _ => by cases b <;> rfl
  | (_, .zero) :: l, b, t0 => by
    have key := dBuild_signs m T l b t0
    cases b <;> exact key
  | (t, .pos) :: l, true, _ => dBuild_signs m T l true t
  | (t, .neg) :: l, false, _ => dBuild_signs m T l false t
  | (t, .neg) :: l, true, _ => congrArg (Sg.neg :: ·) (dBuild_signs m T l false t)
  | (t, .pos) :: l, false, _ => congrArg (Sg.pos :: ·) (dBuild_signs m T l true t)

theorem dTop_signs (m T : Nat) : ∀ (l : List (Q × Sg)), (dTop m T l).map Prod.snd = dsgTop (l.map Prod.snd)
  | [] => rfl
  | (_, .zero) :: l => dTop_signs m T l
  | (t, .pos) :: l => dBuild_signs m T l true t
  | (t, .neg) :: l => dBuild_signs m T l false t

/-- The emitted signs have as many sign changes, counted from the state, as the input. -/
theorem dsg_cnt : ∀ (l : List Sg) (b : Bool), SV.cnt b (dsg b l) = SV.cnt b l
  | [], b => by cases b <;> rfl
  | .zero :: l, b => by
    have key := dsg_cnt l b
    cases b <;> exact key
  | .pos :: l, true => dsg_cnt l true
  | .neg :: l, false => dsg_cnt l false
  | .neg :: l, true => congrArg (· + 1) (dsg_cnt l false)
  | .pos :: l, false => congrArg (· + 1) (dsg_cnt l true)

theorem dsg_len : ∀ (l : List Sg) (b : Bool), (dsg b l).length = SV.cnt b l
  | [], b => by cases b <;> rfl
  | .zero :: l, b => by
    have key := dsg_len l b
    cases b <;> exact key
  | .pos :: l, true => dsg_len l true
  | .neg :: l, false => dsg_len l false
  | .neg :: l, true => congrArg (· + 1) (dsg_len l false)
  | .pos :: l, false => congrArg (· + 1) (dsg_len l true)

/-- The emitted signs alternate: their variation is their number minus one. -/
theorem dsg_V : ∀ (l : List Sg) (b : Bool), SV.V (dsg b l) = SV.cnt b l - 1
  | [], b => by cases b <;> rfl
  | .zero :: l, b => by
    have key := dsg_V l b
    cases b <;> exact key
  | .pos :: l, true => dsg_V l true
  | .neg :: l, false => dsg_V l false
  | .neg :: l, true => dsg_cnt l false
  | .pos :: l, false => dsg_cnt l true

theorem dsgTop_len : ∀ (l : List Sg), (dsgTop l).length = SV.V l
  | [] => rfl
  | .zero :: l => dsgTop_len l
  | .pos :: l => dsg_len l true
  | .neg :: l => dsg_len l false

/-- **Discrete Rolle, sharp for the emitted signs**: `V(derivative signs) = V − 1`. -/
theorem dsgTop_V : ∀ (l : List Sg), SV.V (dsgTop l) = SV.V l - 1
  | [] => rfl
  | .zero :: l => dsgTop_V l
  | .pos :: l => dsg_V l true
  | .neg :: l => dsg_V l false

/-! ### Samples -/

/-- **The derivative sample of a sign sample of `Ξ`**: one point for each sign change. -/
def SSample.dpts {r : Rct} (S : SSample r) : List (Q × Sg) := dTop S.m S.T S.pts

/-- Its signs. -/
def SSample.dsigns {r : Rct} (S : SSample r) : List Sg := S.dpts.map Prod.snd

/-- Its margin index: `Ξ′` is at least `1/(dK+1)` in absolute value at the points. -/
def SSample.dK {r : Rct} (S : SSample r) : Nat := RolleQ.K S.m S.T

/-- **Rolle for a sign sample of `Ξ`.** The derivative sample is a certified sample of `Ξ′`: its points
increase, lie in `[−T, T]`, and at each `Ξ′` has the listed strict sign with margin `1/(dK+1)`. -/
theorem SSample.rolle {r : Rct} (S : SSample r) : DWf S.dK S.T S.dpts := by
  obtain ⟨u, hu⟩ := SWf.ok S.hok
  exact dTop_ok S.pts u hu

theorem SSample.dsigns_eq {r : Rct} (S : SSample r) : S.dsigns = dsgTop S.signs := dTop_signs S.m S.T S.pts

/-- **One certified point of `Ξ′` for each sign change of the sample.** -/
theorem SSample.rolle_len {r : Rct} (S : SSample r) : S.dpts.length = SV.V S.signs := by
  have h : S.dsigns.length = S.dpts.length := List.length_map _
  rw [← h, S.dsigns_eq]
  exact dsgTop_len S.signs

/-- **Rolle with counts**: a sample of `Ξ` with `V` sign changes gives a certified sample of `Ξ′` with
`V − 1` sign changes. -/
theorem SSample.rolle_V {r : Rct} (S : SSample r) : SV.V S.dsigns = SV.V S.signs - 1 := by
  rw [S.dsigns_eq]
  exact dsgTop_V S.signs

/-- `V(Ξ sample) ≤ V(Ξ′ sample) + 1`. -/
theorem SSample.V_le_rolle {r : Rct} (S : SSample r) : SV.V S.signs ≤ SV.V S.dsigns + 1 := by
  rw [S.rolle_V]
  omega

/-- **The approximate critical points of `Ξ` given by a sign sample**, to accuracy `1/(k+1)`: one between
each two consecutive points of the derivative sample. -/
def SSample.zpts {r : Rct} (S : SSample r) (k : Nat) : List Q := zTop S.T k S.dpts

/-- **Rolle, approximate zeros.** The list `S.zpts k` is increasing, lies in `[−T, T]`, and `|Ξ′| ≤ 1/(k+1)`
at each of its points. -/
theorem SSample.rolle_zeros {r : Rct} (S : SSample r) (k : Nat) : ZWf S.T k (S.zpts k) := by
  have h := S.rolle
  unfold SSample.zpts
  generalize S.dpts = l at h
  cases l with
  | nil => exact True.intro
  | cons p l => exact zTop_ok (p :: l) p.1 h

/-- **Their number is `V − 1`**: a sample of `Ξ` with `V` sign changes gives `V − 1` approximate critical
points, for every accuracy. -/
theorem SSample.rolle_zeros_len {r : Rct} (S : SSample r) (k : Nat) :
    (S.zpts k).length = SV.V S.signs - 1 := by
  rw [← S.rolle_V]
  exact zTop_len S.T k S.dpts

end Cx

end TDLean.Constructive
