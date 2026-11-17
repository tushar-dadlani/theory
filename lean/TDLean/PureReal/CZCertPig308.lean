/-
  TDLean.PureReal.CZCertPig308 -- **H365: a good candidate centre for any Hurwitz family, with no axioms at all**
  (from `TDLean.Constructive.CxZCertPig`, W812): candidates `u + k·5/(N+1) + iy` (`C.cand`), the killing relation
  `C.cNear` (each root is near at most one candidate, `C.cn_unique`; a candidate not near a root is `1/(N+1)` away,
  `C.cn_far`), and **`C.hur_cand`**: among `B + 1` candidates one is far from all near roots, so `‖G‖ ≥ 1/(E₀+1)`
  there. The pigeonhole is the structural `C.pg_kill` of `CPigeon308` (no well-founded recursion).

  Guards: `TDLean/Audit/PureRealWave465.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZCert308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- The candidate spacing `5/(N+1)`. -/
abbrev cs (N : Nat) : Q := qn 5 * invSucc N

/-- The `k`-th candidate `u + k·s + iy`. -/
abbrev cand (N : Nat) (u y : Q) (k : Nat) : C := ctr (u + qn k * cs N) y

/-- "Near" (the killing relation): the approximant of `Re a` at level `N` is within `2/(N+1)` of the candidate. -/
abbrev cNear (N : Nat) (u : Q) (a : C) (k : Nat) : Prop :=
  ¬ Q.Le (invSucc N + invSucc N) (Q.abs (u + qn k * cs N + -(a.re.seq N)))

theorem cn_bounds {N : Nat} {u : Q} {a : C} {k : Nat} (h : cNear N u a k) :
    Q.Le (-(invSucc N + invSucc N)) (u + qn k * cs N + -(a.re.seq N)) ∧
      Q.Le (u + qn k * cs N + -(a.re.seq N)) (invSucc N + invSucc N) :=
  qabs_lo (Q.le_of_lt (Q.lt_of_not_le h))

theorem cs_gap (N d : Nat) : Q.Le (cs N) (qn (d + 1) * cs N) := by
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (cs N) (1 * cs N) by unfold cs; generalize invSucc N = I; pring)) ?_
  exact Q.mul_le_mul (by decide) (Q.le_trans (by decide : Q.Le 1 (qn 1)) (mq_le_of (Nat.le_add_left 1 d)))
    (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)) (Q.le_refl _)

theorem cs_big (N : Nat) : ¬ Q.Le (cs N) ((invSucc N + invSucc N) + (invSucc N + invSucc N)) := by
  intro h
  have h2 := Q.le_of_le_of_eqv h (show Q.Eqv ((invSucc N + invSucc N) + (invSucc N + invSucc N)) (qn 4 * invSucc N) by pring)
  have e : Q.Eqv (invSucc N + qn 4 * invSucc N) (cs N) := by unfold cs; generalize invSucc N = I; pring
  have h3 : Q.Le (invSucc N + qn 4 * invSucc N) (0 + qn 4 * invSucc N) :=
    Q.le_of_eqv_of_le (Q.eqv_symm' e) (Q.le_of_le_of_eqv h2 (show Q.Eqv (qn 4 * invSucc N) (0 + qn 4 * invSucc N) by
      generalize qn 4 * invSucc N = A; pring))
  exact Q.not_lt_of_le (Q.le_of_add_le_add_right h3) (Q.invSucc_pos N)

/-- Each root is near at most one candidate. -/
theorem cn_unique (N : Nat) (u : Q) (a : C) (k1 k2 : Nat) (h1 : cNear N u a k1) (h2 : cNear N u a k2) : k1 = k2 := by
  have key : ∀ i j, i < j → cNear N u a i → cNear N u a j → False := fun i j hij hi hj => by
    obtain ⟨d, hd⟩ : ∃ d, j = i + d + 1 := ⟨j - (i + 1), (TDLean.Factor.Pure.add_sub_of_le' hij).symm.trans (by nring)⟩
    subst hd
    have bi := cn_bounds hi
    have bj := cn_bounds hj
    have hsum := Q.add_le_add bj.2 (qneg_mono bi.1)
    have e : Q.Eqv ((u + qn (i + d + 1) * cs N + -(a.re.seq N)) + -(u + qn i * cs N + -(a.re.seq N))) (qn (d + 1) * cs N) := by
      unfold cs; generalize a.re.seq N = A; generalize invSucc N = I; pring
    have e2 : Q.Eqv (-(-(invSucc N + invSucc N))) (invSucc N + invSucc N) := by pring
    exact cs_big N (Q.le_trans (cs_gap N d) (Q.le_of_eqv_of_le e (Q.le_of_le_of_eqv hsum (Q.add_respects (Q.eqv_refl' _) e2))))
  rcases Nat.lt_trichotomy k1 k2 with h | h | h
  · exact (key _ _ h h1 h2).elim
  · exact h
  · exact (key _ _ h h2 h1).elim

/-- A candidate not near a root is `1/(N+1)` away from it. -/
theorem zzp_re2 (v0 : Q) (N : Nat) :
    Q.Eqv (((v0) + (invSucc N)) + (-(invSucc N + invSucc N))) ((v0) + (-(invSucc N))) := by pring

theorem cn_far {N : Nat} {u y : Q} {a : C} {k : Nat} (h : ¬ cNear N u a k) :
    R.Le (R.ofQ (invSucc N)) (n1 (cand N u y k + -a)) := by
  have h' : Q.Le (invSucc N + invSucc N) (Q.abs (u + qn k * cs N + -(a.re.seq N))) := Decidable.of_not_not h
  -- `|p − a| ≥ |p − a_N| − |a_N − a|`
  have hq : R.Eqv (R.abs (R.ofQ (u + qn k * cs N + -(a.re.seq N)))) (R.ofQ (Q.abs (u + qn k * cs N + -(a.re.seq N)))) :=
    R.abs_ofQ_eqv _
  have e : R.Eqv (R.ofQ (u + qn k * cs N + -(a.re.seq N))) ((R.ofQ (u + qn k * cs N) + -a.re) + (a.re + -R.ofQ (a.re.seq N))) :=
    RE.eqv [a.re] (e1 := .const _) (e2 := .add (.add (.const (u + qn k * cs N)) (.neg (.var 0))) (.add (.var 0) (.neg (.const (a.re.seq N)))))
      fun v => by dsimp only [RE.ev]; generalize v 0 = w; generalize u + qn k * cs N = P; generalize a.re.seq N = A; pring
  have t := R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.abs_add_le _ _)
  have hs : R.Le (R.abs (a.re + -R.ofQ (a.re.seq N))) (R.ofQ (invSucc N)) :=
    R.le_of_eqv_of_le (R.abs_sub_comm' _ _) (abs_seq_le a.re N)
  have t2 := R.le_trans (R.ofQ_le h') (R.le_trans (R.le_of_eqv (R.eqv_symm hq)) (R.le_trans t (R.add_le_add (R.le_refl _) hs)))
  have t3 : R.Le (R.ofQ (invSucc N)) (R.abs (R.ofQ (u + qn k * cs N) + -a.re)) := by
    refine R.le_of_sub_nonneg (R.le_trans (R.sub_nonneg t2) (R.le_of_eqv ?_))
    exact RE.eqv [R.abs (R.ofQ (u + qn k * cs N) + -a.re)] (e1 := .add (.add (.var 0) (.const (invSucc N)))
      (.neg (.const (invSucc N + invSucc N)))) (e2 := .add (.var 0) (.neg (.const (invSucc N)))) fun v => zzp_re2 (v 0) N
  exact R.le_trans t3 (abs_re_le (cand N u y k + -a))

/-! ## A good candidate for any Hurwitz family -/

variable {G : C → C}

/-- **Among the `B+1` candidates one is far from all near roots, so `‖G‖ ≥ 1/(E₀+1)` there.** -/
theorem hur_cand (H : HurM G) (u y : Q)
    (hwin : ∀ k, k ≤ H.B → H.W.In (cand (4 * Sc H.S0 0 + 3) u y k)) :
    ∃ k, k ≤ H.B ∧ R.Le (R.ofQ (invSucc (H.E 0))) (n1 (G (cand (4 * Sc H.S0 0 + 3) u y k))) := by
  obtain ⟨k, hkB, hall⟩ := pg_kill (cNear (4 * Sc H.S0 0 + 3) u) (cn_unique _ u) H.B (H.Near 0) (H.nearLen 0)
  refine ⟨k, hkB, ?_⟩
  have hW := hwin k hkB
  have hgd := H.hgood 0 _ hW (fun a ha => cn_far (y := y) (hall a ha))
  have hmd := H.hmod 0 _ hW
  refine R.le_trans ?_ (sub_le_norm hmd)
  refine R.le_trans ?_ (R.add_le_add hgd (R.le_refl _))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (H.E 0)))
    (e2 := .add (.const (qn 2 * invSucc (H.E 0))) (.neg (.const (invSucc (H.E 0))))) fun _ => by dsimp only [RE.ev]; generalize invSucc (H.E 0) = I; pring)

end C

end TDLean.PureReal
