/-
  TDLean.PureReal.CQuadEnc308 -- **H238: certified quadrature, integral enclosures from piecewise bounds, with no axioms
  at all** (the parts of `TDLean.Constructive.CxQuadEnc` the height-308 chain uses): one-sided bounds of an integral
  from bounds at the rational points (`R.integral_le_on`, `R.integral_ge_on`); for a list of pieces `(qⱼ, loⱼ, hiⱼ)`
  (`C.PcOK`), `Σ loⱼ Δⱼ ≤ ∫ₚ^{q_last} f ≤ Σ hiⱼ Δⱼ` (`R.integral_enc`); `log` from certified `exp`
  (`R.log_ge_of_exp`, `R.log_le_of_exp`) and `a/2 ≤ log |g(x)| ≤ b/2` from `e^a ≤ A ≤ |g(x)|² ≤ B ≤ e^b`
  (`C.logAbsU_enc`).

  Guards: `TDLean/Audit/PureRealWave278.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaFarDecay308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem qe_total (N : Nat) (C : Q) (a b : Q) : Q.Eqv (qn (N + 1) * (C * R.step a b N)) (C * (b - a)) := by
  show Q.Eqv (qn (N + 1) * (C * ((b - a) * invSucc N))) (C * (b - a))
  generalize b - a = A; pring

theorem qe_step_nonneg {a b : Q} (hab : Q.Le a b) (N : Nat) : Q.Le 0 (R.step a b N) :=
  Q.mul_nonneg (Q.sub_nonneg' hab) (Q.invSucc_nonneg N)

/-- The Riemann sums under a pointwise upper bound. -/
theorem RS_le_on {f : R → R} {C p q : Q} (hpq : Q.Le p q)
    (hB : ∀ r : Q, Q.Le p r → Q.Le r q → R.Le (f (R.ofQ r)) (R.ofQ C)) (N : Nat) :
    R.Le (R.RS f p q N) (R.ofQ (C * (q - p))) := by
  refine R.le_trans (R.sumR_le (c := fun _ => R.ofQ (C * R.step p q N)) fun i hi => ?_)
    (R.le_of_eqv (R.eqv_trans (R.sumR_const _ N) (R.ofQ_eqv (qe_total N C p q))))
  exact R.le_trans (R.mul_le_mul_right_r (hB _ (R.pt_mem hpq hi).1 (R.pt_mem hpq hi).2)
    (R.ofQ_le (qe_step_nonneg hpq N))) (R.le_of_eqv (R.ofQ_mulE _ _))

/-- The Riemann sums over a pointwise lower bound. -/
theorem RS_ge_on {f : R → R} {C p q : Q} (hpq : Q.Le p q)
    (hB : ∀ r : Q, Q.Le p r → Q.Le r q → R.Le (R.ofQ C) (f (R.ofQ r))) (N : Nat) :
    R.Le (R.ofQ (C * (q - p))) (R.RS f p q N) := by
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.sumR_const _ N) (R.ofQ_eqv (qe_total N C p q)))))
    (R.sumR_le (g := fun _ => R.ofQ (C * R.step p q N)) fun i hi => ?_)
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _))) (R.mul_le_mul_right_r
    (hB _ (R.pt_mem hpq hi).1 (R.pt_mem hpq hi).2) (R.ofQ_le (qe_step_nonneg hpq N)))

theorem mesh_small (p q : Q) (i : Nat) :
    Q.Le (invSucc (Q.ceilQ (Q.abs (q - p)) * (i + 1)) * Q.abs (q - p)) (invSucc i) := by
  have hc : Q.Le (Q.abs (q - p)) (qn (Q.ceilQ (Q.abs (q - p)))) := Q.le_ceil _
  exact Q.le_trans (Q.mul_le_mul_left' (Q.invSucc_nonneg _) hc) (Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _))
    (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))

theorem qe_split (I S : R) : R.Eqv I ((I + -S) + S) :=
  RE.eqv [I, S] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
    show Q.Eqv (v 0) (v 0 + -v 1 + v 1)
    generalize v 0 = a; generalize v 1 = b; pring

theorem R.le_of_le_add_all' {X Y : R} (h : ∀ i, R.Le X (Y + R.ofQ (invSucc i))) : R.Le X Y :=
  R.le_of_le_add_small (c := 1) fun i => R.le_trans (h i) (R.add_le_add (R.le_refl _)
    (R.ofQ_le (Q.le_of_eqv (show Q.Eqv (invSucc i) (qn 1 * invSucc i) by generalize invSucc i = x; pring))))

/-- **`∫ₚ^q f ≤ C (q − p)`** when `f ≤ C` at the rational points of `[p, q]`. -/
theorem R.integral_le_on {f : R → R} {M : Nat} {ω : Nat → Nat} {C : Q} (hf : R.UCOn f M ω)
    {p q : Q} (hpq : Q.Le p q) (hB : ∀ r : Q, Q.Le p r → Q.Le r q → R.Le (f (R.ofQ r)) (R.ofQ C))
    (hp : Q.Le (Q.abs p) (qn M)) (hq : Q.Le (Q.abs q) (qn M)) :
    R.Le (R.integral hf hp hq) (R.ofQ (C * (q - p))) :=
  R.le_of_le_add_all' fun i => by
    have sp := R.integral_spec hf hp hq (Q.ceilQ (Q.abs (q - p)) * (i + 1))
      (Q.ceilQ (Q.abs (q - p)) * (ω (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1)) (mesh_le p q (Nat.le_succ _))
    generalize Q.ceilQ (Q.abs (q - p)) * (ω (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1) = N at sp
    have hRS := RS_le_on hpq hB N
    generalize R.integral hf hp hq = I at sp ⊢
    generalize R.RS f p q N = S at sp hRS
    refine R.le_of_eqv_of_le (qe_split I S) (R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' _) sp) hRS)
      (R.le_trans (R.le_of_eqv R.ofQ_add) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm R.ofQ_add)))))
    exact Q.le_of_le_of_eqv (Q.add_le_add (mesh_small p q i) (Q.le_refl _)) (Q.add_comm _ _)

theorem qe_e1 (K : Q) (I S : R) : R.Eqv (R.ofQ K + -I) ((R.ofQ K + -S) + -(I + -S)) :=
  RE.eqv [I, S] (e1 := .add (.const K) (.neg (.var 0)))
    (e2 := .add (.add (.const K) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by
    show Q.Eqv (K + -v 0) (K + -v 1 + -(v 0 + -v 1))
    generalize v 0 = a; generalize v 1 = b; pring

theorem qe_e2 (E : Q) (S : R) : R.Eqv ((S + -S) + R.ofQ E) (R.ofQ (0 + E)) :=
  RE.eqv [S] (e1 := .add (.add (.var 0) (.neg (.var 0))) (.const E)) (e2 := .const (0 + E)) fun v => by
    show Q.Eqv (v 0 + -v 0 + E) (0 + E)
    generalize v 0 = a; pring

/-- **`C (q − p) ≤ ∫ₚ^q f`** when `C ≤ f` at the rational points of `[p, q]`. -/
theorem R.integral_ge_on {f : R → R} {M : Nat} {ω : Nat → Nat} {C : Q} (hf : R.UCOn f M ω)
    {p q : Q} (hpq : Q.Le p q) (hB : ∀ r : Q, Q.Le p r → Q.Le r q → R.Le (R.ofQ C) (f (R.ofQ r)))
    (hp : Q.Le (Q.abs p) (qn M)) (hq : Q.Le (Q.abs q) (qn M)) :
    R.Le (R.ofQ (C * (q - p))) (R.integral hf hp hq) := by
  have h : R.Le (R.ofQ (C * (q - p)) + -R.integral hf hp hq) (R.ofQ 0) := R.le_of_le_add_all' fun i => by
    have sp := R.integral_spec hf hp hq (Q.ceilQ (Q.abs (q - p)) * (i + 1))
      (Q.ceilQ (Q.abs (q - p)) * (ω (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1)) (mesh_le p q (Nat.le_succ _))
    generalize Q.ceilQ (Q.abs (q - p)) * (ω (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1) = N at sp
    have hRS := RS_ge_on hpq hB N
    generalize R.integral hf hp hq = I at sp ⊢
    generalize R.RS f p q N = S at sp hRS
    generalize C * (q - p) = K at hRS ⊢
    have hEi := mesh_small p q i
    generalize invSucc (Q.ceilQ (Q.abs (q - p)) * (i + 1)) * Q.abs (q - p) = E at sp hEi
    refine R.le_of_eqv_of_le (qe_e1 K I S) (R.le_trans (R.add_le_add (R.add_le_add hRS (R.le_refl _))
      (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) sp)))
      (R.le_trans (R.le_of_eqv (qe_e2 E S)) (R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_refl 0) hEi))
        (R.le_of_eqv (R.eqv_symm R.ofQ_add)))))
  refine R.ge_of_sub_nonneg' (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg h) (R.le_of_eqv ?_)))
  · exact RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => (by decide : Q.Eqv 0 (-0))
  · exact RE.eqv [R.integral hf hp hq] (e1 := .neg (.add (.const (C * (q - p))) (.neg (.var 0))))
      (e2 := .add (.var 0) (.neg (.const (C * (q - p))))) fun v => by
      show Q.Eqv (-(C * (q - p) + -v 0)) (v 0 + -(C * (q - p)))
      generalize v 0 = a; generalize C * (q - p) = K; pring

namespace C

/-! ## Pieces -/

/-- `Σ loⱼ (qⱼ − qⱼ₋₁)` over the pieces `(qⱼ, loⱼ, hiⱼ)` from `p`. -/
def pcLo : Q → List (Q × Q × Q) → Q
  | _, [] => 0
  | p, (q, lo, _) :: L => lo * (q - p) + pcLo q L

/-- `Σ hiⱼ (qⱼ − qⱼ₋₁)`. -/
def pcHi : Q → List (Q × Q × Q) → Q
  | _, [] => 0
  | p, (q, _, hi) :: L => hi * (q - p) + pcHi q L

/-- The last breakpoint. -/
def pcEnd : Q → List (Q × Q × Q) → Q
  | p, [] => p
  | _, (q, _, _) :: L => pcEnd q L

/-- **Piece data for `f`**: increasing breakpoints within `[−M, M]`, `lo ≤ f ≤ hi` at the rationals of each piece. -/
def PcOK (f : R → R) (M : Nat) : Q → List (Q × Q × Q) → Prop
  | _, [] => True
  | p, (q, lo, hi) :: L => Q.Lt p q ∧ Q.Le (Q.abs q) (qn M) ∧
      (∀ r : Q, Q.Le p r → Q.Le r q → R.Le (R.ofQ lo) (f (R.ofQ r)) ∧ R.Le (f (R.ofQ r)) (R.ofQ hi)) ∧ PcOK f M q L

theorem pcEnd_abs {f : R → R} {M : Nat} : ∀ (L : List (Q × Q × Q)) (p : Q), PcOK f M p L →
    Q.Le (Q.abs p) (qn M) → Q.Le (Q.abs (pcEnd p L)) (qn M)
  | [], _, _, hp => hp
  | (_, _, _) :: L, _, h, _ => pcEnd_abs L _ h.2.2.2 h.2.1

theorem pcEnd_ge {f : R → R} {M : Nat} : ∀ (L : List (Q × Q × Q)) (p : Q), PcOK f M p L → Q.Le p (pcEnd p L)
  | [], _, _ => Q.le_refl _
  | (_, _, _) :: L, _, h => Q.le_trans (Q.le_of_lt h.1) (pcEnd_ge L _ h.2.2.2)

theorem pcEnd_gt {f : R → R} {M : Nat} {x : Q × Q × Q} {L : List (Q × Q × Q)} {p : Q} (h : PcOK f M p (x :: L)) :
    Q.Lt p (pcEnd p (x :: L)) := by
  obtain ⟨q, lo, hi⟩ := x
  exact Q.lt_of_lt_of_le h.1 (pcEnd_ge L q h.2.2.2)

theorem qe_add0 (x : Q) : Q.Eqv (x + 0) x := by generalize x = a; pring

/-- **The piecewise enclosure of an integral**: `Σ loⱼ Δⱼ ≤ ∫ₚ^{q_last} f ≤ Σ hiⱼ Δⱼ`. -/
theorem R.integral_enc {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    (hfe : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v)) :
    ∀ (L : List (Q × Q × Q)) (x : Q × Q × Q) (p : Q) (h : PcOK f M p (x :: L)) (hp : Q.Le (Q.abs p) (qn M)),
      R.Le (R.ofQ (pcLo p (x :: L))) (R.integral hf hp (pcEnd_abs (x :: L) p h hp)) ∧
      R.Le (R.integral hf hp (pcEnd_abs (x :: L) p h hp)) (R.ofQ (pcHi p (x :: L)))
  | [], (q, lo, hi), p, h, hp => by
    have hpq : Q.Le p q := Q.le_of_lt h.1
    have b1 := R.integral_ge_on hf hpq (fun r h1 h2 => (h.2.2.1 r h1 h2).1) hp h.2.1
    have b2 := R.integral_le_on hf hpq (fun r h1 h2 => (h.2.2.1 r h1 h2).2) hp h.2.1
    exact ⟨R.le_trans (R.ofQ_le (Q.le_of_eqv (qe_add0 _))) b1,
      R.le_trans b2 (R.ofQ_le (Q.le_of_eqv (Q.eqv_symm' (qe_add0 _))))⟩
  | y :: L, (q, lo, hi), p, h, hp => by
    have hpq : Q.Le p q := Q.le_of_lt h.1
    have ht : PcOK f M q (y :: L) := h.2.2.2
    obtain ⟨i1, i2⟩ := R.integral_enc hf hfe L y q ht h.2.1
    have b1 := R.integral_ge_on hf hpq (fun r h1 h2 => (h.2.2.1 r h1 h2).1) hp h.2.1
    have b2 := R.integral_le_on hf hpq (fun r h1 h2 => (h.2.2.1 r h1 h2).2) hp h.2.1
    have s := R.integral_add hf hfe hp h.2.1 (pcEnd_abs (y :: L) q ht h.2.1) h.1 (pcEnd_gt ht)
    have e1 : R.Eqv (R.ofQ (pcLo p ((q, lo, hi) :: y :: L))) (R.ofQ (lo * (q - p)) + R.ofQ (pcLo q (y :: L))) :=
      R.eqv_symm R.ofQ_add
    have e2 : R.Eqv (R.ofQ (hi * (q - p)) + R.ofQ (pcHi q (y :: L))) (R.ofQ (pcHi p ((q, lo, hi) :: y :: L))) :=
      R.ofQ_add
    exact ⟨R.le_of_eqv_of_le e1 (R.le_trans (R.add_le_add b1 i1) (R.le_of_eqv (R.eqv_symm s))),
      R.le_trans (R.le_of_eqv s) (R.le_trans (R.add_le_add b2 i2) (R.le_of_eqv e2))⟩

/-! ## `log` from certified `exp` -/

/-- **`e^a ≤ Y ⇒ a ≤ log Y`.** -/
theorem R.log_ge_of_exp {Y : R} (hY : R.PosBound Y) {a : Q} (h : R.Le (R.exp (R.ofQ a)) Y) :
    R.Le (R.ofQ a) (R.log Y hY) :=
  R.le_of_exp_le (R.le_trans h (R.le_of_eqv (R.eqv_symm (R.exp_log Y hY))))

/-- **`Y ≤ e^b ⇒ log Y ≤ b`.** -/
theorem R.log_le_of_exp {Y : R} (hY : R.PosBound Y) {b : Q} (h : R.Le Y (R.exp (R.ofQ b))) :
    R.Le (R.log Y hY) (R.ofQ b) :=
  R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.exp_log Y hY)) h)

/-- **`a/2 ≤ log |g(x)| ≤ b/2`** from `e^a ≤ A ≤ |g(x)|² ≤ B ≤ e^b` (`A` above the clamp). -/
theorem logAbsU_enc {g : R → C} {c : Nat} {x : R} {A B a b : Q} (hc : Q.Le (invSucc (c2i c)) A)
    (hA : R.Le (R.ofQ A) (normSq (g x))) (hB : R.Le (normSq (g x)) (R.ofQ B))
    (ha : R.Le (R.exp (R.ofQ a)) (R.ofQ A)) (hb : R.Le (R.ofQ B) (R.exp (R.ofQ b))) :
    R.Le (R.ofQ (invSucc 1 * a)) (logAbsU g c x) ∧ R.Le (logAbsU g c x) (R.ofQ (invSucc 1 * b)) := by
  have hK : R.Le (R.ofQ (invSucc (c2i c))) (normSq (g x)) := R.le_trans (R.ofQ_le hc) hA
  have pbY := R.posBound_of_ge _ hK
  have e : R.Eqv (R.logC (c2i c) (normSq (g x))) (R.log (normSq (g x)) pbY) := R.logC_eqv pbY hK
  have h0 : Q.Le 0 (invSucc 1) := Q.invSucc_nonneg 1
  have lo : R.Le (R.ofQ a) (R.logC (c2i c) (normSq (g x))) :=
    R.le_trans (R.log_ge_of_exp pbY (R.le_trans ha hA)) (R.le_of_eqv (R.eqv_symm e))
  have hi : R.Le (R.logC (c2i c) (normSq (g x))) (R.ofQ b) :=
    R.le_trans (R.le_of_eqv e) (R.log_le_of_exp pbY (R.le_trans hB hb))
  exact ⟨R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _))) (R.mul_le_mul_ofQ h0 lo),
    R.le_trans (R.mul_le_mul_ofQ h0 hi) (R.le_of_eqv (R.ofQ_mulE _ _))⟩

end C

end TDLean.PureReal
