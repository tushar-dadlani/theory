/-
  TDLean.Constructive.CxSignVar -- **A certified sign sample of `Ξ`: `V` sign changes of the sample are `V`
  separated sign changes of `Ξ`, so `V ≤ N`.**

  The bridge between the finite calculus of sign changes (`TDLean.PureReal.SignVar`, lists of three-valued signs)
  and the count of the zeros of `ξ` (`Cx.CxDeficit`, W764). A *sample* is a finite increasing list of rational
  heights `t₀ < t₁ < …` with spacing at least `1/(g+1)`, each with a sign in `{neg, zero, pos}`; a nonzero sign is
  certified with a margin: `Ξ(tᵢ) ≥ 1/(m+1)` or `Ξ(tᵢ) ≤ −1/(m+1)`. A point marked `zero` carries no information
  and is skipped.

  * `Cx.SgAt m t s`: the certified strict sign of `Ξ(t)` with margin `1/(m+1)`; `Cx.WSg b a`: a weak sign.
  * `Cx.SPt`, `Cx.SOk`, `Cx.SWf`: the conditions on a sample, by recursion on the list: `|t| ≤ T`, the two
    rectangle margins of `Cx.SChg`, the sign certificate, and the spacing.
  * `Cx.SSample r`: a certified sign sample of `Ξ` inside the rectangle `r`; `S.signs : List Sg`.
  * `Cx.svG`: the step. With `δ = 1/(svG m g T + 1)`, `Ξ(t + δ)` has the weak sign of the certified sign of `Ξ(t)`
    (uniform continuity of `Ξ` with its explicit modulus, `Cx.RXi_uc`), and `2δ ≤ 1/(g+1)`.
  * `Cx.SAbove`, `Cx.SAbove.cons`, `Cx.SAbove.toSList`: ordered lists of sign changes to the right of a bound.
  * `Cx.svBuild`, `Cx.svTop`: the recursion over the sample. Two consecutive nonzero points `tᵢ < tⱼ` of opposite
    certified signs give the sign change `[tᵢ + δ, tⱼ]`; the next one starts at `tⱼ + δ`.
  * **`Cx.SSample.slist : SList r (SV.V S.signs)`**, as data: the sign changes of the sample are separated sign
    changes of `Ξ`, each carrying an exact zero (`Cx.SChg.γ`).
  * **`Cx.SSample.le_count`: `SV.V S.signs ≤ H.N`** for height data `H`. `Cx.SSample.deficit`,
    `Cx.SSample.deficit_add`, `Cx.SSample.deficit_zero`.
  * `Cx.SSample.online`, `Cx.SSample.halts`, `Cx.SSample.simple`: a sample with `V = N` puts the listed zeros of
    `H` on the line, makes the search of box `n` halt, and its zeros are simple.
  * `Cx.SSample.sub`, `Cx.SSample.sub_V`: dropping sample points gives a sample again, with no more sign changes.

  **What is not formalized.** A sample gives a *lower* bound for the number of zeros of `ξ` on the line inside the
  rectangle. Nothing here finds sign changes between sample points, and nothing here shows that a sample with
  `V = N` exists. Only one direction is proved: a sample with `V = N` puts the zeros of the height data on the
  line and makes them simple. The converse (zeros on the line and simple give such a sample) is the classical
  expectation and is not formalized here. The height data `HData` is a hypothesis, as in W764; it is not supplied
  here. No sample is constructed in
  this module: the sign certificates `Cx.SgAt` are hypotheses of `Cx.SSample`. This is a way to state a certified
  computation, not progress on the Riemann hypothesis.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDeficit
import TDLean.PureReal.SignVar
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q
open TDLean.PureReal (Sg SV.V SV.cnt SV.V_sublist)

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Certified signs -/

/-- **A weak sign of `Ξ`** at the rational `a`: `true` is `Ξ(a) ≥ 0`, `false` is `Ξ(a) ≤ 0`. -/
def WSg : Bool → Q → Prop
  | true, a => R.Le (R.ofQ 0) (RXi (R.ofQ a))
  | false, a => R.Le (RXi (R.ofQ a)) (R.ofQ 0)

/-- **The certified strict sign of `Ξ(t)` with margin `1/(m+1)`**: `pos` is `Ξ(t) ≥ 1/(m+1)`, `neg` is
`Ξ(t) ≤ −1/(m+1)`, and `zero` claims nothing (the point is skipped by `SV.V`). -/
def SgAt (m : Nat) (t : Q) : Sg → Prop
  | .neg => R.Le (RXi (R.ofQ t)) (R.ofQ (-invSucc m))
  | .zero => True
  | .pos => R.Le (R.ofQ (invSucc m)) (RXi (R.ofQ t))

/-- **The step**: `δ = 1/(svG m g T + 1)` is below the modulus of `Ξ` on `[−T−1, T+1]` at precision `1/(m+1)`
and below half the spacing `1/(g+1)`. -/
def svG (m g T : Nat) : Nat := xiω (T + 1) m + (2 * g + 1)

/-! ## Rational arithmetic -/

theorem sv_dbl {g G : Nat} (h : 2 * g + 1 ≤ G) : Q.Le (invSucc G + invSucc G) (invSucc g) :=
  Q.le_trans (Q.add_le_add (invSucc_anti h) (invSucc_anti h)) (Q.le_of_eqv (by
    unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring))

/-- `(t + δ) + δ ≤ t + 1/(g+1)`. -/
theorem sv_step (t : Q) {g G : Nat} (h : 2 * g + 1 ≤ G) :
    Q.Le ((t + invSucc G) + invSucc G) (t + invSucc g) :=
  Q.le_trans (Q.le_of_eqv (Q.add_assoc _ _ _)) (Q.add_le_add (Q.le_refl t) (sv_dbl h))

theorem sv_le_add (t : Q) (G : Nat) : Q.Le t (t + invSucc G) := Q.le_add_of_nonneg_right (invSucc_nonneg G)

theorem sv_pos {a t : Q} {G : Nat} (h : Q.Le (a + invSucc G) t) : Q.Lt 0 (t + -a) :=
  Q.sub_pos (hlt_of h (invSucc_pos' G))

theorem sv_le_of_pos {a b : Q} (h : Q.Lt 0 (b + -a)) : Q.Le a b := by
  unfold Q.Lt at h; unfold Q.Le
  simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl] at h
  have e : (-a.num) * (b.den : Int) = -(a.num * (b.den : Int)) := Int.neg_mul _ _
  omega

theorem sv_half {t t' : Q} (h : Q.Le t t') : Q.Le (t * invSucc 1) (t' * invSucc 1) :=
  Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _)) (Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg 1) h)
    (Q.le_of_eqv (Q.mul_comm _ _)))

theorem sv_abs_step {t : Q} {T : Nat} (G : Nat) (h : Q.Le (Q.abs t) (mq T)) :
    Q.Le (Q.abs (t + invSucc G)) (mq (T + 1)) :=
  Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add h (show Q.Le (Q.abs (invSucc G)) 1 from
    invSucc_le_one G)) (mq_add_one_le T))

theorem sv_abs_succ {t : Q} {T : Nat} (h : Q.Le (Q.abs t) (mq T)) : Q.Le (Q.abs t) (mq (T + 1)) :=
  Q.le_trans h (mq_le_succ T)

/-! ## The sign is kept over one step -/

/-- `|A − B| ≤ e`: if `B ≥ e` then `A ≥ 0`, and if `B ≤ −e` then `A ≤ 0`. -/
theorem sv_keep {A B : R} {e : Q} (h : R.Le (R.abs (A + -B)) (R.ofQ e)) :
    (R.Le (R.ofQ e) B → R.Le (R.ofQ 0) A) ∧ (R.Le B (R.ofQ (-e)) → R.Le A (R.ofQ 0)) := by
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have h1 : R.Le (-(A + -B)) (R.ofQ e) := R.le_trans (R.neg_le_abs _) h
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const e) (.neg (.const e)))
        fun v => by qringc))
      (R.le_trans (R.add_le_add hb (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv [A, B]
        (e1 := .add (.var 1) (.neg (.neg (.add (.var 0) (.neg (.var 1)))))) (e2 := .var 0) fun v => by qringc)))
  · have h2 : R.Le (A + -B) (R.ofQ e) := R.le_trans (R.le_abs_self' _) h
    exact R.le_trans (R.le_of_eqv (RE.eqv [A, B] (e1 := .var 0)
        (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qringc))
      (R.le_trans (R.add_le_add h2 hb) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const e) (.const (-e)))
        (e2 := .const 0) fun v => by qringc)))

/-- `|(t + d) − t| ≤ e` for `0 ≤ d ≤ e`. -/
theorem sv_shift (t : Q) {d e : Q} (hd : Q.Le 0 d) (hde : Q.Le d e) :
    R.Le (R.abs (R.ofQ (t + d) + -R.ofQ t)) (R.ofQ e) :=
  R.abs_le_of_both
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (t + d)) (.neg (.const t))) (e2 := .const d)
      fun v => by qringc)) (R.ofQ_le hde))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.add (.const (t + d)) (.neg (.const t))))
      (e2 := .const (-d)) fun v => by qringc))
      (R.ofQ_le (Q.le_trans (Q.neg_le_neg' hd) (Q.le_trans (by decide : Q.Le (-0) 0) (Q.le_trans hd hde)))))

/-- **One step of uniform continuity**: `|Ξ(t + δ) − Ξ(t)| ≤ 1/(m+1)` for `|t| ≤ T`, `δ = 1/(svG m g T + 1)`. -/
theorem sv_uc (m g : Nat) {T : Nat} {t : Q} (h : Q.Le (Q.abs t) (mq T)) :
    R.Le (R.abs (RXi (R.ofQ (t + invSucc (svG m g T))) + -RXi (R.ofQ t))) (R.ofQ (invSucc m)) :=
  RXi_uc (T := T + 1) m (R.abs_ofQ_le (sv_abs_step _ h)) (R.abs_ofQ_le (sv_abs_succ h))
    (sv_shift t (invSucc_nonneg _) (invSucc_anti (Nat.le_add_right _ _)))

/-! ## Samples -/

/-- **The conditions on one sample point** `t` with sign `s`: `|t| ≤ T`, the point `¼ + it/2` keeps the distance
`1/(μ+1)` from the horizontal edges of `r`, and the sign is certified with margin `1/(m+1)`. -/
structure SPt (r : Rct) (m T μ : Nat) (t : Q) (s : Sg) : Prop where
  hT : Q.Le (Q.abs t) (mq T)
  hlo : Q.Le (r.y1 + invSucc μ) (t * invSucc 1)
  hhi : Q.Le (t * invSucc 1 + invSucc μ) r.y2
  hsg : SgAt m t s

/-- **A sample to the right of `u`**: every point satisfies `Cx.SPt`, the first point is `≥ u`, and each further
point is at least `1/(g+1)` to the right of the one before. -/
def SOk (r : Rct) (m g T μ : Nat) : Q → List (Q × Sg) → Prop
  | _, [] => True
  | u, p :: l => Q.Le u p.1 ∧ SPt r m T μ p.1 p.2 ∧ SOk r m g T μ (p.1 + invSucc g) l

/-- **A well-formed sample**: `Cx.SOk` with no bound on the first point. -/
def SWf (r : Rct) (m g T μ : Nat) : List (Q × Sg) → Prop
  | [] => True
  | p :: l => SOk r m g T μ p.1 (p :: l)

theorem SOk.mono {r : Rct} {m g T μ : Nat} {u u' : Q} (hu : Q.Le u' u) :
    ∀ {l : List (Q × Sg)}, SOk r m g T μ u l → SOk r m g T μ u' l
  | [], _ => True.intro
  | _ :: _, h => ⟨Q.le_trans hu h.1, h.2⟩

theorem SOk.wf {r : Rct} {m g T μ : Nat} {u : Q} : ∀ {l : List (Q × Sg)}, SOk r m g T μ u l → SWf r m g T μ l
  | [], _ => True.intro
  | _ :: _, h => ⟨Q.le_refl _, h.2⟩

theorem SWf.ok {r : Rct} {m g T μ : Nat} : ∀ {l : List (Q × Sg)}, SWf r m g T μ l → ∃ u, SOk r m g T μ u l
  | [], _ => ⟨0, True.intro⟩
  | p :: _, h => ⟨p.1, h⟩

/-- Dropping points of a sample keeps it a sample. -/
theorem SOk.sub {r : Rct} {m g T μ : Nat} {l' l : List (Q × Sg)} (hs : l'.Sublist l) :
    ∀ {u : Q}, SOk r m g T μ u l → SOk r m g T μ u l' := by
  induction hs with
  | slnil => intro u h; exact h
  | cons a _ ih => intro u h; exact (ih h.2.2).mono (Q.le_trans h.1 (sv_le_add _ _))
  | cons₂ a _ ih => intro u h; exact ⟨h.1, h.2.1, ih h.2.2⟩

namespace SPt

variable {r : Rct} {m T μ : Nat} {t : Q}

theorem wpos (h : SPt r m T μ t .pos) : WSg true t := R.le_trans (R.ofQ_le (invSucc_nonneg m)) h.hsg

theorem wneg (h : SPt r m T μ t .neg) : WSg false t :=
  R.le_trans h.hsg (R.ofQ_le (Q.le_trans (Q.neg_le_neg' (invSucc_nonneg m)) (by decide : Q.Le (-0) 0)))

/-- A certified positive sign at `t` is a weak positive sign at `t + δ`. -/
theorem npos (g : Nat) (h : SPt r m T μ t .pos) : WSg true (t + invSucc (svG m g T)) :=
  (sv_keep (sv_uc m g h.hT)).1 h.hsg

/-- A certified negative sign at `t` is a weak negative sign at `t + δ`. -/
theorem nneg (g : Nat) (h : SPt r m T μ t .neg) : WSg false (t + invSucc (svG m g T)) :=
  (sv_keep (sv_uc m g h.hT)).2 h.hsg

theorem nlo {s : Sg} (G : Nat) (h : SPt r m T μ t s) : Q.Le (r.y1 + invSucc μ) ((t + invSucc G) * invSucc 1) :=
  Q.le_trans h.hlo (sv_half (sv_le_add t G))

end SPt

/-! ## Ordered lists of sign changes -/

/-- **`n` sign changes of `Ξ` inside `r`, in increasing order, to the right of `lo`**: `lo ≤ a₀` and
`bᵢ + 1/(G+1) ≤ aⱼ` for `i < j`. -/
structure SAbove (r : Rct) (G : Nat) (lo : Q) (n : Nat) where
  s : ∀ i, i < n → SChg r
  hlo : ∀ i (hi : i < n), Q.Le lo (s i hi).a
  hord : ∀ i j (hi : i < n) (hj : j < n), i < j → Q.Le ((s i hi).b + invSucc G) (s j hj).a

namespace SAbove

variable {r : Rct} {G : Nat} {lo : Q} {n : Nat}

/-- The empty list. -/
def nil : SAbove r G lo 0 :=
  ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i),
    fun i _ hi => absurd hi (Nat.not_lt_zero i)⟩

/-- A smaller bound. -/
def mono {lo' : Q} (S : SAbove r G lo n) (h : Q.Le lo' lo) : SAbove r G lo' n :=
  ⟨S.s, fun i hi => Q.le_trans h (S.hlo i hi), S.hord⟩

/-- The sign changes of `cons`. -/
def consS (c : SChg r) (s : ∀ i, i < n → SChg r) : ∀ i, i < n + 1 → SChg r
  | 0, _ => c
  | i + 1, hi => s i (Nat.lt_of_succ_lt_succ hi)

/-- **One more sign change on the left**: `c` to the right of `lo`, and a list to the right of
`c.b + 1/(G+1)`. -/
def cons (c : SChg r) (h : Q.Le lo c.a) (S : SAbove r G (c.b + invSucc G) n) : SAbove r G lo (n + 1) where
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

/-- An ordered list is a list of separated sign changes (`Cx.SList`), with gap `1/(G+1)`. -/
def toSList (S : SAbove r G lo n) : SList r n :=
  ⟨S.s, G, fun i j hi hj hij => (Nat.lt_or_gt_of_ne hij).elim (fun h => Or.inl (S.hord i j hi hj h))
    (fun h => Or.inr (S.hord j i hj hi h))⟩

end SAbove

/-! ## From a sample to sign changes -/

/-- **The recursion.** State: the last nonzero sign `b` seen, at a point `t₀`, as a weak sign of `Ξ` at
`a₀ = t₀ + δ`; the rest `l` of the sample lies to the right of `u ≥ a₀ + δ`. Result: the `SV.cnt b` sign changes
of the rest, to the right of `a₀`. A point of the opposite sign `t` closes the sign change `[a₀, t]` and the
recursion continues from `t + δ`. -/
def svBuild (r : Rct) (m g T μ : Nat) : (l : List (Q × Sg)) → (b : Bool) → (a0 u : Q) → WSg b a0 →
    Q.Le (r.y1 + invSucc μ) (a0 * invSucc 1) → Q.Le (a0 + invSucc (svG m g T)) u → SOk r m g T μ u l →
    SAbove r (svG m g T) a0 (SV.cnt b (l.map Prod.snd))
  | [], _, _, _, _, _, _, _ => SAbove.nil
  | (t, .zero) :: l, true, a0, _, hw, ha, hu, h =>
    svBuild r m g T μ l true a0 (t + invSucc g) hw ha (Q.le_trans hu (Q.le_trans h.1 (sv_le_add t g))) h.2.2
  | (t, .zero) :: l, false, a0, _, hw, ha, hu, h =>
    svBuild r m g T μ l false a0 (t + invSucc g) hw ha (Q.le_trans hu (Q.le_trans h.1 (sv_le_add t g))) h.2.2
  | (t, .pos) :: l, true, a0, _, _, _, hu, h =>
    (svBuild r m g T μ l true (t + invSucc (svG m g T)) (t + invSucc g) (h.2.1.npos g) (h.2.1.nlo _)
      (sv_step t (Nat.le_add_left _ _)) h.2.2).mono
      (Q.le_trans (sv_le_add a0 _) (Q.le_trans hu (Q.le_trans h.1 (sv_le_add t _))))
  | (t, .neg) :: l, false, a0, _, _, _, hu, h =>
    (svBuild r m g T μ l false (t + invSucc (svG m g T)) (t + invSucc g) (h.2.1.nneg g) (h.2.1.nlo _)
      (sv_step t (Nat.le_add_left _ _)) h.2.2).mono
      (Q.le_trans (sv_le_add a0 _) (Q.le_trans hu (Q.le_trans h.1 (sv_le_add t _))))
  | (t, .neg) :: l, true, a0, _, hw, ha, hu, h =>
    SAbove.cons ⟨a0, t, true, μ, sv_pos (Q.le_trans hu h.1), ha, h.2.1.hhi, ⟨hw, h.2.1.wneg⟩⟩ (Q.le_refl a0)
      (svBuild r m g T μ l false (t + invSucc (svG m g T)) (t + invSucc g) (h.2.1.nneg g) (h.2.1.nlo _)
        (sv_step t (Nat.le_add_left _ _)) h.2.2)
  | (t, .pos) :: l, false, a0, _, hw, ha, hu, h =>
    SAbove.cons ⟨a0, t, false, μ, sv_pos (Q.le_trans hu h.1), ha, h.2.1.hhi, ⟨hw, h.2.1.wpos⟩⟩ (Q.le_refl a0)
      (svBuild r m g T μ l true (t + invSucc (svG m g T)) (t + invSucc g) (h.2.1.npos g) (h.2.1.nlo _)
        (sv_step t (Nat.le_add_left _ _)) h.2.2)

/-- **The sign changes of a well-formed sample**: the points marked `zero` at the start are skipped, and the
recursion `Cx.svBuild` starts at the first nonzero point. -/
def svTop (r : Rct) (m g T μ : Nat) : (l : List (Q × Sg)) → SWf r m g T μ l → SList r (SV.V (l.map Prod.snd))
  | [], _ => (SAbove.nil (G := 0) (lo := 0)).toSList
  | (_, .zero) :: l, h => svTop r m g T μ l h.2.2.wf
  | (t, .pos) :: l, h =>
    (svBuild r m g T μ l true (t + invSucc (svG m g T)) (t + invSucc g) (h.2.1.npos g) (h.2.1.nlo _)
      (sv_step t (Nat.le_add_left _ _)) h.2.2).toSList
  | (t, .neg) :: l, h =>
    (svBuild r m g T μ l false (t + invSucc (svG m g T)) (t + invSucc g) (h.2.1.nneg g) (h.2.1.nlo _)
      (sv_step t (Nat.le_add_left _ _)) h.2.2).toSList

/-- **A certified sign sample of `Ξ` inside the rectangle `r`** (coordinates `w = s/2`): a list of rational
heights with signs, increasing with spacing at least `1/(g+1)`, with `|t| ≤ T`, each point `¼ + it/2` at distance
at least `1/(μ+1)` from the horizontal edges of `r`, and each nonzero sign certified with margin `1/(m+1)`
(`Cx.SgAt`). -/
structure SSample (r : Rct) where
  pts : List (Q × Sg)
  m : Nat
  g : Nat
  T : Nat
  μ : Nat
  hok : SWf r m g T μ pts

namespace SSample

variable {r : Rct}

/-- The signs of the sample. -/
def signs (S : SSample r) : List Sg := S.pts.map Prod.snd

/-- **The sign changes of a sample are separated sign changes of `Ξ`**, as data: `SV.V S.signs` of them, with
gap `1/(svG m g T + 1)`. -/
def slist (S : SSample r) : SList r (SV.V S.signs) := svTop r S.m S.g S.T S.μ S.pts S.hok

/-- **A sample has at most as many sign changes as `ξ` has zeros in the rectangle**: `V ≤ N`. -/
theorem le_count {n : Nat} (H : HData n) (S : SSample H.r) : SV.V S.signs ≤ H.N := S.slist.le_count H

/-- **The deficit of a sample**: the zeros of `ξ` in the rectangle not accounted for by its sign changes. -/
def deficit {n : Nat} (H : HData n) (S : SSample H.r) : Nat := H.N - SV.V S.signs

theorem deficit_add {n : Nat} (H : HData n) (S : SSample H.r) : SV.V S.signs + S.deficit H = H.N :=
  S.slist.deficit_add H

theorem deficit_zero {n : Nat} (H : HData n) (S : SSample H.r) (h : S.deficit H = 0) : SV.V S.signs = H.N :=
  S.slist.deficit_zero H h

end SSample

theorem sv_online {n : Nat} (H : HData n) {k : Nat} (S : SList H.r k) (h : k = H.N) : OnLine H := by
  subst h; exact S.online H

theorem sv_halts {n : Nat} (H : HData n) {k : Nat} (S : SList H.r k) (h : k = H.N) : ∃ j, rhTest n j = true := by
  subst h; exact S.halts H

theorem sv_simple {n : Nat} (H : HData n) {k : Nat} (S : SList H.r k) (h : k = H.N) :
    ∀ j (hj : j < k), ∃ q : Q, Q.Lt 0 q ∧ R.Le (R.ofQ q) (norm (Xid (wLine (S.s j hj).γ))) := by
  subst h; exact S.simple H

namespace SSample

/-- **A sample with `V = N` puts the listed zeros of the height data on the line.** -/
theorem online {n : Nat} (H : HData n) (S : SSample H.r) (h : SV.V S.signs = H.N) : OnLine H :=
  sv_online H S.slist h

/-- **A sample with `V = N` makes the search of box `n` halt.** -/
theorem halts {n : Nat} (H : HData n) (S : SSample H.r) (h : SV.V S.signs = H.N) : ∃ k, rhTest n k = true :=
  sv_halts H S.slist h

/-- **The zeros of a sample with `V = N` are simple.** -/
theorem simple {n : Nat} (H : HData n) (S : SSample H.r) (h : SV.V S.signs = H.N) :
    ∀ j (hj : j < SV.V S.signs),
      ∃ q : Q, Q.Lt 0 q ∧ R.Le (R.ofQ q) (norm (Xid (wLine (S.slist.s j hj).γ))) :=
  sv_simple H S.slist h

/-- **Dropping sample points gives a sample again.** -/
def sub {r : Rct} (S : SSample r) (l : List (Q × Sg)) (h : l.Sublist S.pts) : SSample r :=
  ⟨l, S.m, S.g, S.T, S.μ, S.hok.ok.elim fun _ hu => (hu.sub h).wf⟩

/-- **A coarser sample has no more sign changes** (`SV.V_sublist`). -/
theorem sub_V {r : Rct} (S : SSample r) (l : List (Q × Sg)) (h : l.Sublist S.pts) :
    SV.V (S.sub l h).signs ≤ SV.V S.signs := SV.V_sublist (h.map Prod.snd)

end SSample

end Cx

end TDLean.Constructive
