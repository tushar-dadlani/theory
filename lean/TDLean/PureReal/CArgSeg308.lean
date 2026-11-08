/-
  TDLean.PureReal.CArgSeg308 -- **H176: the tools of the argument along a path, with no axioms at all** (the parts of
  `TDLean.Constructive.CxArgSeg`, `CxJensen` and `CxJensenCirc` the height-308 chain uses): an integer chain
  (`C.int_chain`: `Z₀ = 0`, every `Z_{k+1} ∈ 2πiℤ`, neighbours within `1` ⇒ every `Z_k = 0`); the step and
  partition bounds `C.q_step`, `C.pΔ_le_W`, `C.abs_pt_step`, `C.abs_pt_one`, `C.abs_pt_zero`, `C.q_quarter`;
  restricting a derivative along an interval (`C.HasDerivI.sub`); and the norm facts `‖2πi u‖ ≥ 4‖u‖`
  (`C.norm_c2pi`), `‖a u‖ = |a| ‖u‖` for real `a` (`C.norm_ofR_mulE`), `‖u‖ ≥ d ⇒ |u|² ≥ d²/2` (`C.ns_sep`).

  Guards: `TDLean/Audit/PureRealWave216.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRouchePoly308
import TDLean.PureReal.CExpLogD308
import TDLean.PureReal.CWindVal308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def zl2L : CE := .mul (.var 0) (.mul (.var 1) (.var 2))
def zl2R : CE := .mul (.var 1) (.mul (.var 0) (.var 2))

theorem zl2 (E u g : C) : Eqv (E * (u * g)) (u * (E * g)) := by
  have e : Eqv (zl2L.toC [E, u, g]) (zl2R.toC [E, u, g]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def zl3L : CE := .add (.add (.var 0) (.neg (.add (.var 3) (.neg (.var 4)))))
  (.neg (.add (.var 1) (.neg (.add (.var 2) (.neg (.var 4))))))
def zl3R : CE := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 3) (.neg (.var 2))))

theorem zl3 (I1 I0 L1 L1' L0 : C) :
    Eqv ((I1 + -(L1' + -L0)) + -(I0 + -(L1 + -L0))) ((I1 + -I0) + -(L1' + -L1)) := by
  have e : Eqv (zl3L.toC [I1, I0, L1, L1', L0]) (zl3R.toC [I1, I0, L1, L1', L0]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem HasDerivI.sub {γ γ' : R → C} {a b : Q} {ω : Nat → Nat} (h : HasDerivI γ γ' a b ω) {a' b' : Q}
    (h1 : Q.Le a a') (h2 : Q.Le b' b) : HasDerivI γ γ' a' b' ω :=
  fun k t t' hat htt htb hΔ => h k t t' (Q.le_trans h1 hat) htt (Q.le_trans htb h2) hΔ

/-- **An integer chain**: `Z₀ = 0`, each `Z_{k+1}` in `2πiℤ`, neighbours within `1` ⇒ `Z_{N+1} = 0`. -/
theorem int_chain {Zf : Nat → C} (h0 : Eqv (Zf 0) (ofR (R.ofQ 0)))
    {N : Nat} (hint : ∀ k, k ≤ N → ∃ n : Z, Eqv (Zf (k + 1)) (c2pi * ofR (R.ofQ (Q.ofZ n))))
    (hstep : ∀ k, k ≤ N → R.Le (n1 (Zf (k + 1) + -Zf k)) (R.ofQ 1)) :
    ∀ k, k ≤ N + 1 → Eqv (Zf k) (ofR (R.ofQ 0)) := by
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ihk =>
    intro hk
    have hk' : k ≤ N := Nat.le_of_succ_le_succ hk
    have ih := ihk (Nat.le_succ_of_le hk')
    obtain ⟨n, hn⟩ := hint k hk'
    have hz : Eqv (ofR (R.ofQ 0)) (c2pi * ofR (R.ofQ (qn 0))) := c2pi_zero
    have hle : R.Le (n1 (c2pi * ofR (R.ofQ (Q.ofZ n)) + -(c2pi * ofR (R.ofQ (Q.ofZ (Z.ofNat 0)))))) (R.ofQ 1) :=
      R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm hn) (neg_respects (eqv_symm (eqv_trans ih hz)))))
        (hstep k hk')
    have e : Z.Eqv n (Z.ofNat 0) := int_close hle
    have eo : Eqv (c2pi * ofR (R.ofQ (Q.ofZ n))) (c2pi * ofR (R.ofQ (qn 0))) :=
      mul_respects (eqv_refl c2pi) (C.ofR_respects (R.ofQ_eqv (ofZ_eqv e)))
    exact eqv_trans hn (eqv_trans eo (eqv_symm hz))

/-- `2C · 4 = 8C`. -/
theorem two_mul_four : ∀ C : Nat, 2 * C * (3 + 1) = 8 * C
  | 0 => rfl
  | C + 1 => by
    show (2 * C + 2) * (3 + 1) = 8 * C + 8
    rw [nadd_mul, two_mul_four C]

theorem q8 {C W : Nat} (hW : 8 * C + 3 ≤ W) : 2 * C * (3 + 1) ≤ W + 1 :=
  Nat.le_trans (Nat.le_of_eq (two_mul_four C)) (Nat.le_trans (Nat.le_add_right (8 * C) 3) (Nat.le_trans hW (Nat.le_succ W)))

theorem qs_re1 (C : Nat) (X : Q) : Q.Eqv (qn (2 * C) * X) (qn C * X + qn C * X) := by pring

/-- `2C·X ≤ 1/4` for `X ≤ 1/(W+1)`, `W ≥ 8C + 3`. -/
theorem q_step {C W : Nat} {X : Q} (hX0 : Q.Le 0 X) (hX : Q.Le X (invSucc W)) (hW : 8 * C + 3 ≤ W) :
    Q.Le (qn C * X + qn C * X) (invSucc 3) :=
  Q.le_of_eqv_of_le (qs_re1 C X) (Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _) hX0 hX)
    (Q.ofNat_mul_invSucc_le (q8 hW)))

theorem qs_re2 (M : Nat) : Q.Eqv (qn M + qn M) (qn (2 * M)) := by pring

theorem pΔ_le_W {a b : Q} {M : Nat} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M))
    (W : Nat) : Q.Le (pΔ a b (2 * M * (W + 1))) (invSucc W) := by
  have h1 : Q.Le (b + -a) (qn (2 * M)) :=
    Q.le_of_le_of_eqv (Q.add_le_add (Q.le_trans (Q.le_abs_self b) hb)
      (Q.le_trans (Q.le_of_le_of_eqv (Q.le_abs_self (-a)) (Q.abs_neg a)) ha)) (qs_re2 M)
  exact Q.le_trans (Q.mul_le_mul (Q.sub_nonneg' hab) h1 (Q.invSucc_nonneg _) (Q.le_refl _))
    (Q.ofNat_mul_invSucc_le (Nat.le_succ _))

theorem abs_pt_step {a b : Q} (hab : Q.Le a b) {N k : Nat} (hk : k ≤ N) :
    Q.Eqv (Q.abs (ptk a b N (k + 1) + -ptk a b N k)) (pΔ a b N) :=
  Q.eqv_trans' (Q.abs_respects (pt_step hk)) (Q.abs_of_nonneg (pΔ_nonneg hab N))

theorem abs_pt_one {a b : Q} (hab : Q.Le a b) (N : Nat) : Q.Eqv (Q.abs (ptk a b N 1 + -a)) (pΔ a b N) :=
  Q.eqv_trans' (Q.abs_respects (Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (Q.neg_respects (Q.eqv_symm' (pt_zero a b N))))
    (pt_step (Nat.zero_le N)))) (Q.abs_of_nonneg (pΔ_nonneg hab N))

theorem qs_re3 (a : Q) : Q.Eqv (a + -a) 0 := by pring

theorem abs_pt_zero (a b : Q) (N : Nat) : Q.Eqv (Q.abs (ptk a b N 0 + -a)) 0 :=
  Q.eqv_trans' (Q.abs_respects (Q.eqv_trans' (Q.add_respects (pt_zero a b N) (Q.eqv_refl' _)) (qs_re3 a)))
    (Q.abs_of_nonneg (Q.le_refl 0))

theorem q_quarter : Q.Le ((invSucc 3 + invSucc 3) + invSucc 1) 1 := by decide +kernel

/-! ## Norm facts -/

theorem normSq_nn (z : C) : R.Le (R.ofQ 0) (normSq z) := R.add_nn (R.mul_self_nonneg _) (R.mul_self_nonneg _)

theorem four_le_2pi : R.Le (R.ofQ 4) (R.ofQ 2 * R.pi) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 4) (e2 := .mul (.const 2) (.const 2)) (by decide +kernel)))
    (R.mul_le_mul_left' (R.ofQ_le (by decide +kernel)) R.two_le_piM)

theorem norm_ofR_mulE (a : R) (u : C) : R.Eqv (n1 (ofR a * u)) (R.abs a * n1 u) := by
  have er : R.Eqv (ofR a * u).re (a * u.re) :=
    RE.eqvQ [a, u.re, u.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
      (e2 := .mul (.var 0) (.var 1)) (by decide +kernel)
  have ei : R.Eqv (ofR a * u).im (a * u.im) :=
    RE.eqvQ [a, u.re, u.im] (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1)))
      (e2 := .mul (.var 0) (.var 2)) (by decide +kernel)
  refine R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects er) (R.abs_mul_eqv _ _))
    (R.eqv_trans (R.abs_respects ei) (R.abs_mul_eqv _ _))) ?_
  exact RE.eqvQ [R.abs a, R.abs u.re, R.abs u.im] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) (by decide +kernel)

/-- `‖2πi u‖ ≥ 4‖u‖`. -/
theorem norm_c2pi (u : C) : R.Le (R.ofQ 4 * n1 u) (n1 (c2pi * u)) := by
  have er : R.Eqv (c2pi * u).re (-(R.twoPi * u.im)) :=
    RE.eqvQ [R.twoPi, u.re, u.im] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (e2 := .neg (.mul (.var 0) (.var 2))) (by decide +kernel)
  have ei : R.Eqv (c2pi * u).im (R.twoPi * u.re) :=
    RE.eqvQ [R.twoPi, u.re, u.im] (e1 := .add (.mul (.const 0) (.var 2)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.var 0) (.var 1)) (by decide +kernel)
  have hre : R.Eqv (R.abs (c2pi * u).re) (R.twoPi * R.abs u.im) :=
    R.eqv_trans (R.abs_respects er) (R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_mul_eqv _ _)
      (R.mul_respects (R.abs_of_nonneg' two_pi_nonneg) (R.eqv_refl _))))
  have him : R.Eqv (R.abs (c2pi * u).im) (R.twoPi * R.abs u.re) :=
    R.eqv_trans (R.abs_respects ei) (R.eqv_trans (R.abs_mul_eqv _ _)
      (R.mul_respects (R.abs_of_nonneg' two_pi_nonneg) (R.eqv_refl _)))
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [R.abs u.re, R.abs u.im] (e1 := .mul (.const 4) (.add (.var 0) (.var 1)))
    (e2 := .add (.mul (.const 4) (.var 1)) (.mul (.const 4) (.var 0))) (by decide +kernel)))
    (R.le_trans (R.add_le_add (R.mul_le_mul_right_r twoPi_ge_four (R.abs_nonneg _))
      (R.mul_le_mul_right_r twoPi_ge_four (R.abs_nonneg _))) (R.le_of_eqv (R.eqv_symm (R.add_respects hre him))))

theorem ns_re1 (d i : Q) : Q.Eqv (d * d * i) (i * (d * d)) := by pring

theorem ns_sep {u : C} {d : Q} (hd0 : Q.Le 0 d) (h : R.Le (R.ofQ d) (n1 u)) :
    R.Le (R.ofQ (d * d * invSucc 1)) (normSq u) := by
  have h2 := rmul_le2 h h (R.le_trans (R.ofQ_le hd0) h) (R.ofQ_le hd0)
  have h3 := R.le_trans h2 (norm_sq_le_two u)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (d * d * invSucc 1))
    (e2 := .mul (.const (invSucc 1)) (.mul (.const d) (.const d))) fun _ => ns_re1 d _))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.invSucc_nonneg 1)) h3) (R.le_of_eqv ?_))
  exact RE.eqvQ [normSq u] (e1 := .mul (.const (invSucc 1)) (.mul (.const (qn 2)) (.var 0))) (e2 := .var 0)
    (by decide +kernel)

end C

end TDLean.PureReal
