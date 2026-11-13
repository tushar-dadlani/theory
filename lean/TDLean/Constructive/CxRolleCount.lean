/-
  TDLean.Constructive.CxRolleCount -- **The Rolle sample of `Ξ′` against a zero count of `ξ′`: `V − 1 ≤ N′`, and
  the deficit identity.**

  W767 turned a certified sign sample of `Ξ` with `V` sign changes into certified strict signs of `Ξ′` at `V`
  rational points, with `V − 1` sign changes (`Cx.SSample.dpts`, `Cx.SSample.rolle_V`). Here that list is shown
  to be a certified sign sample of `Ξ′` in the sense of `Cx.LSample` (W770, `CxLineCount`), so it is bounded by
  any zero count of `ξ′` in the rectangle.

  * `Cx.MOk`, `Cx.dBuild_m`, `Cx.dTop_m`: the Rolle points keep the rectangle margins of the sample of `Ξ`
    (each lies between two sample points).
  * `Cx.Alt`, `Cx.dBuild_alt`, `Cx.dTop_alt`: the signs of the Rolle points alternate strictly.
  * `Cx.dg_gap`: two consecutive Rolle points are at least one modulus step of `Ξ′` apart (`Cx.lv_gap_pn`).
  * `Cx.SSample.dsample : LSample RXd r`: the derivative sample as a certified sign sample of `Ξ′`.
  * **`Cx.SSample.rolle_count`: `SV.V S.dsigns ≤ D.N`** for count data `D : CData xidEnt r` of `ξ′`. No start
    datum is assumed: the first Rolle point is one. **`Cx.SSample.V_le_dcount`: `V ≤ N′ + 1`.**
  * **`Cx.SSample.dzeros`: `V − 1` exact zeros of `ξ′` on the critical line**, inside the rectangle and pairwise
    apart, from a sample of `Ξ` with `V` sign changes; no count data is used.
  * `Cx.SSample.ddeficit`, `Cx.SSample.ddeficit_add`: the deficit `D′ = N′ − V′` of the derivative sample.
  * **`Cx.SSample.ddeficit_eq`: `D′ + N = D + 1 + N′`** when `V ≥ 1`; `Cx.SSample.ddeficit_le`:
    `D′ ≤ D + 1 + (N′ − N)`; `Cx.SSample.count_of_deficit_zero`: a sample of `Ξ` with deficit `0` gives
    `N ≤ N′ + 1`.

  Scope. The count data for `ξ′` (`Cx.CData xidEnt r`) and the height data for `ξ` (`Cx.HData`) are hypotheses;
  no count data for `ξ′` is constructed here, and the two counts are not related to each other here. The deficit
  identity is arithmetic: it combines `V′ = V − 1` (W767) with the two bounds `V ≤ N` and `V′ ≤ N′`. `D′` is the
  deficit of the Rolle sample only; a finer sample of `Ξ′` may have more sign changes. Nothing is said about
  zeros of `ξ′` off the line, Speiser's theorem is not proved, and this is not progress on the Riemann
  hypothesis.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLineCount
import TDLean.Constructive.CxXiRolle

namespace TDLean.Constructive

open Q
open TDLean.PureReal (Sg SV.V SV.cnt)

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The Rolle points keep the margins -/

/-- Every point `¼ + it/2` of the list keeps the distance `1/(μ+1)` from the horizontal edges of `r`. -/
def MOk (r : Rct) (μ : Nat) : List (Q × Sg) → Prop
  | [] => True
  | p :: l => (Q.Le (r.y1 + invSucc μ) (p.1 * invSucc 1) ∧ Q.Le (p.1 * invSucc 1 + invSucc μ) r.y2) ∧ MOk r μ l

theorem dBuild_m {r : Rct} {m g T μ : Nat} : ∀ (l : List (Q × Sg)) (b : Bool) (t0 u : Q),
    Q.Le (Q.abs t0) (mq T) → SgAt m t0 (bsg b) → Q.Le (r.y1 + invSucc μ) (t0 * invSucc 1) → Q.Le t0 u →
    SOk r m g T μ u l → MOk r μ (dBuild m T b t0 l)
  | [], b, _, _, _, _, _, _, _ => by cases b <;> exact True.intro
  | (t, .zero) :: l, b, t0, u, h0, hs, hl, hu, hok => by
    have key := dBuild_m l b t0 (t + invSucc g) h0 hs hl
      (Q.le_trans hu (Q.le_trans hok.1 (sv_le_add t g))) hok.2.2
    cases b <;> exact key
  | (t, .pos) :: l, true, _, _, _, _, _, _, hok =>
    dBuild_m l true t (t + invSucc g) hok.2.1.hT hok.2.1.hsg hok.2.1.hlo (sv_le_add t g) hok.2.2
  | (t, .neg) :: l, false, _, _, _, _, _, _, hok =>
    dBuild_m l false t (t + invSucc g) hok.2.1.hT hok.2.1.hsg hok.2.1.hlo (sv_le_add t g) hok.2.2
  | (t, .neg) :: l, true, t0, u, h0, hs, hl, hu, hok => by
    obtain ⟨c1, c2, _, _⟩ := rolle_dn (m := m) h0 hok.2.1.hT (Q.le_trans hu hok.1) hs hok.2.1.hsg
    exact ⟨⟨Q.le_trans hl (sv_half c1), Q.le_trans (Q.add_le_add (sv_half c2) (Q.le_refl _)) hok.2.1.hhi⟩,
      dBuild_m l false t (t + invSucc g) hok.2.1.hT hok.2.1.hsg hok.2.1.hlo (sv_le_add t g) hok.2.2⟩
  | (t, .pos) :: l, false, t0, u, h0, hs, hl, hu, hok => by
    obtain ⟨c1, c2, _, _⟩ := rolle_up (m := m) h0 hok.2.1.hT (Q.le_trans hu hok.1) hs hok.2.1.hsg
    exact ⟨⟨Q.le_trans hl (sv_half c1), Q.le_trans (Q.add_le_add (sv_half c2) (Q.le_refl _)) hok.2.1.hhi⟩,
      dBuild_m l true t (t + invSucc g) hok.2.1.hT hok.2.1.hsg hok.2.1.hlo (sv_le_add t g) hok.2.2⟩

theorem dTop_m {r : Rct} {m g T μ : Nat} : ∀ (l : List (Q × Sg)) (u : Q), SOk r m g T μ u l →
    MOk r μ (dTop m T l)
  | [], _, _ => True.intro
  | (t, .zero) :: l, _, hok => dTop_m l (t + invSucc g) hok.2.2
  | (t, .pos) :: l, _, hok =>
    dBuild_m l true t (t + invSucc g) hok.2.1.hT hok.2.1.hsg hok.2.1.hlo (sv_le_add t g) hok.2.2
  | (t, .neg) :: l, _, hok =>
    dBuild_m l false t (t + invSucc g) hok.2.1.hT hok.2.1.hsg hok.2.1.hlo (sv_le_add t g) hok.2.2

/-! ## The signs of the Rolle points alternate -/

/-- **A strictly alternating list of signs**, starting with the sign opposite to `b`. -/
def Alt : Bool → List (Q × Sg) → Prop
  | _, [] => True
  | b, p :: l => p.2 = bsg (!b) ∧ Alt (!b) l

theorem dBuild_alt (m T : Nat) : ∀ (l : List (Q × Sg)) (b : Bool) (t0 : Q), Alt b (dBuild m T b t0 l)
  | [], b, _ => by cases b <;> exact True.intro
  | (_, .zero) :: l, b, t0 => by
    have key := dBuild_alt m T l b t0
    cases b <;> exact key
  | (t, .pos) :: l, true, _ => dBuild_alt m T l true t
  | (t, .neg) :: l, false, _ => dBuild_alt m T l false t
  | (t, .neg) :: l, true, _ => ⟨rfl, dBuild_alt m T l false t⟩
  | (t, .pos) :: l, false, _ => ⟨rfl, dBuild_alt m T l true t⟩

theorem dTop_alt (m T : Nat) : ∀ (l : List (Q × Sg)), ∃ b, Alt b (dTop m T l)
  | [] => ⟨true, True.intro⟩
  | (_, .zero) :: l => dTop_alt m T l
  | (t, .pos) :: l => ⟨true, dBuild_alt m T l true t⟩
  | (t, .neg) :: l => ⟨false, dBuild_alt m T l false t⟩

/-! ## Alternating certified signs of `Ξ′` form a sample -/

theorem dg_fsg {K : Nat} {c : Q} : ∀ {s : Sg}, DgAt K c s → FSg RXd K c s
  | .neg, h => h
  | .zero, h => h
  | .pos, h => h

/-- A certified strict sign of `Ξ′` is a lower bound for `|Ξ′|`. -/
theorem dg_abs {K : Nat} {c : Q} : ∀ (b : Bool), DgAt K c (bsg b) →
    R.Le (R.ofQ (invSucc K)) (R.abs (RXd (R.ofQ c)))
  | true, h => R.le_trans h (R.le_abs_self' _)
  | false, h => R.le_trans (neg_flip1 h) (R.neg_le_abs _)

/-- **Two consecutive points with opposite certified signs of `Ξ′` are one modulus step apart.** -/
theorem dg_gap {T K : Nat} {c c' : Q} (hc : Q.Le (Q.abs c) (mq T)) (hc' : Q.Le (Q.abs c') (mq T))
    (h : Q.Le c c') : ∀ b : Bool, DgAt K c (bsg b) → DgAt K c' (bsg (!b)) →
      Q.Le (c + invSucc (xdW T K)) c'
  | true, s1, s2 => lv_gap_pn xidLine hc hc' h s1 s2
  | false, s1, s2 => lv_gap_np xidLine hc hc' h s1 s2

theorem alt_ok {r : Rct} {K T μ : Nat} : ∀ (l : List (Q × Sg)) (b : Bool) (c : Q), Q.Le (Q.abs c) (mq T) →
    DgAt K c (bsg b) → DOk K T c l → MOk r μ l → Alt b l →
    LOk RXd r K (xdW T K) T μ (c + invSucc (xdW T K)) l
  | [], _, _, _, _, _, _, _ => True.intro
  | (q, s) :: l, b, c, hc, hs, hd, hm, ha => by
    have e : s = bsg (!b) := ha.1
    subst e
    exact ⟨dg_gap hc hd.2.1 hd.1 b hs hd.2.2.1, ⟨hd.2.1, hm.1.1, hm.1.2, dg_fsg hd.2.2.1⟩,
      alt_ok l (!b) q hd.2.1 hd.2.2.1 hd.2.2.2 hm.2 ha.2⟩

/-- **A certified list of strict signs of `Ξ′` that alternates and keeps the margins is a certified sign sample
of `Ξ′`**, with spacing one modulus step. -/
theorem alt_wf {r : Rct} {K T μ : Nat} : ∀ (l : List (Q × Sg)) (b : Bool), DWf K T l → MOk r μ l → Alt b l →
    LWf RXd r K (xdW T K) T μ l
  | [], _, _, _, _ => True.intro
  | (q, s) :: l, b, hd, hm, ha => by
    have e : s = bsg (!b) := ha.1
    subst e
    exact ⟨Q.le_refl _, ⟨hd.2.1, hm.1.1, hm.1.2, dg_fsg hd.2.2.1⟩,
      alt_ok l (!b) q hd.2.1 hd.2.2.1 hd.2.2.2 hm.2 ha.2⟩

/-! ## The derivative sample against a count of the zeros of `ξ′` -/

namespace SSample

variable {r : Rct}

theorem dpts_m (S : SSample r) : MOk r S.μ S.dpts := by
  obtain ⟨u, hu⟩ := SWf.ok S.hok
  exact dTop_m S.pts u hu

theorem dpts_alt (S : SSample r) : ∃ b, Alt b S.dpts := dTop_alt S.m S.T S.pts

theorem dpts_wf (S : SSample r) : LWf RXd r S.dK (xdW S.T S.dK) S.T S.μ S.dpts := by
  obtain ⟨b, hb⟩ := S.dpts_alt
  exact alt_wf S.dpts b S.rolle S.dpts_m hb

/-- **The derivative sample of a sign sample of `Ξ` is a certified sign sample of `Ξ′`** inside the same
rectangle: margin `1/(dK+1)`, spacing one modulus step of `Ξ′`. -/
def dsample (S : SSample r) : LSample RXd r := ⟨S.dpts, S.dK, xdW S.T S.dK, S.T, S.μ, S.dpts_wf⟩

theorem dsample_signs (S : SSample r) : S.dsample.signs = S.dsigns := rfl

/-- Either the Rolle sample has no sign change, or its first point is a start datum for `Ξ′`. -/
theorem dstart (S : SSample r) {P : Prop} (h0 : SV.V S.dsigns = 0 → P) (h1 : LStart RXd → P) : P := by
  have hw := S.rolle
  obtain ⟨b, hb⟩ := S.dpts_alt
  have hs : S.dsigns = S.dpts.map Prod.snd := rfl
  generalize S.dpts = l at hw hb hs
  cases l with
  | nil => exact h0 (by rw [hs]; rfl)
  | cons p l' =>
    have e : p.2 = bsg (!b) := hb.1
    exact h1 ⟨p.1, S.dK, dg_abs (!b) (e ▸ hw.2.2.1)⟩

/-- **The sign changes of the Rolle sample are at most the zeros of `ξ′` in the rectangle**: `V′ ≤ N′`, for any
count data `D` of `ξ′`. The start datum of the bisection is the first Rolle point; with no Rolle point there is
nothing to prove. -/
theorem rolle_count (D : CData xidEnt r) (S : SSample r) : SV.V S.dsigns ≤ D.N :=
  S.dstart (fun h0 => h0 ▸ Nat.zero_le _) (fun st => S.dsample.le_count xidLine st D)

/-- **Exact zeros of `ξ′` on the critical line from a sign sample of `Ξ`**: a sample of `Ξ` with `V` sign
changes gives `V − 1` reals `γᵢ` with `Ξ′(γᵢ) = 0` and `ξ′(¼ + iγᵢ/2) = 0`, inside the rectangle and pairwise
apart. No count data is used. -/
theorem dzeros (hx1 : Q.Le (r.x1 + invSucc 3) 0) (hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2)
    (S : SSample r) :
    ∃ (γ : Nat → R) (G : Nat), (∀ i, i < SV.V S.dsigns → R.Eqv (RXd (γ i)) (R.ofQ 0) ∧
        Eqv (Xid (wLine (γ i))) (ofR (R.ofQ 0)) ∧ r.In (wLine (γ i))) ∧
      ∀ i j, i < SV.V S.dsigns → j < SV.V S.dsigns → i ≠ j →
        R.Le (R.ofQ (invSucc G)) (norm (wLine (γ i) + -wLine (γ j))) :=
  S.dstart
    (fun h0 => ⟨fun _ => R.ofQ 0, 0, fun i hi => absurd (h0 ▸ hi) (Nat.not_lt_zero i),
      fun i _ hi => absurd (h0 ▸ hi) (Nat.not_lt_zero i)⟩)
    (fun st => by
      obtain ⟨γ, h1, h2⟩ := LList.zeros xidLine st hx1 hx2 (S.dsample.llist xidLine)
      exact ⟨γ, _, h1, h2⟩)

/-- **`V ≤ N′ + 1`**: a sample of `Ξ` with `V` sign changes forces at least `V − 1` zeros of `ξ′` in the
rectangle. -/
theorem V_le_dcount (D : CData xidEnt r) (S : SSample r) : SV.V S.signs ≤ D.N + 1 :=
  Nat.le_trans S.V_le_rolle (Nat.succ_le_succ (S.rolle_count D))

/-- **The deficit of the Rolle sample**: the zeros of `ξ′` in the rectangle not accounted for by its sign
changes. -/
def ddeficit (D : CData xidEnt r) (S : SSample r) : Nat := D.N - SV.V S.dsigns

theorem ddeficit_add (D : CData xidEnt r) (S : SSample r) : SV.V S.dsigns + S.ddeficit D = D.N :=
  Nat.add_sub_cancel' (S.rolle_count D)

/-- **The deficit identity**: `D′ + N = D + 1 + N′` for a sample of `Ξ` with at least one sign change, where
`D = N − V` and `D′ = N′ − (V − 1)`. -/
theorem ddeficit_eq {n : Nat} (H : HData n) (D : CData xidEnt H.r) (S : SSample H.r)
    (h : 1 ≤ SV.V S.signs) : S.ddeficit D + H.N = S.deficit H + 1 + D.N := by
  have h1 := S.rolle_V
  have h2 := S.le_count H
  have h3 := S.rolle_count D
  unfold ddeficit deficit
  omega

/-- **The deficit inequality**: `D′ ≤ D + 1 + (N′ − N)` (truncated subtraction). -/
theorem ddeficit_le {n : Nat} (H : HData n) (D : CData xidEnt H.r) (S : SSample H.r) :
    S.ddeficit D ≤ S.deficit H + 1 + (D.N - H.N) := by
  have h1 := S.rolle_V
  have h2 := S.le_count H
  have h3 := S.rolle_count D
  unfold ddeficit deficit
  omega

/-- **A sample of `Ξ` with deficit `0` gives `N ≤ N′ + 1`**: if the sign changes of the sample account for all
the zeros of `ξ` in the rectangle, `ξ′` has at least `N − 1` zeros there. -/
theorem count_of_deficit_zero {n : Nat} (H : HData n) (D : CData xidEnt H.r) (S : SSample H.r)
    (h : S.deficit H = 0) : H.N ≤ D.N + 1 :=
  S.deficit_zero H h ▸ S.V_le_dcount D

end SSample

end Cx

end TDLean.Constructive

