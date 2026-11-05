/-
  TDLean.PureReal.TermCheck -- **D5: the pure term check of a ζ certificate, with no axioms at all.**

  A term datum `TDP` (as in `TDLean.Constructive.Cx.TD`): a bracket `[ℓ₁, ℓ₂]` for `log(n+1)`, the number
  `k` of periods, a bracket `[p₁, p₂]` for the modulus. `TermOK σ₁ σ₂ τ n d b` is a conjunction of rational
  inequalities, decided by the kernel:
  * `exp ℓ₁ ≤ n+1 ≤ exp ℓ₂` through the rational enclosures of D1 (`expUp`, `expDn`: `|q| ≤ 16`, degree `72`),
    or `ℓ₁ ≤ 0` for `n = 0` (`log 1 = 0`; an upper enclosure of `exp 0` exceeds `1`);
  * `p₁ exp(σ₂ℓ₂) ≤ 1 ≤ p₂ exp(σ₁ℓ₁)`;
  * the reduced argument `[y₁, y₂] = [τℓ₁ − k·tpU, τℓ₂ − k·tpL] ⊆ [0, 7]`;
  * the box `tdBoxP` (modulus × trigonometric enclosures of degree `40`, Lipschitz constant `1`) lies in `b`.
  **`term_spec`**: under `TermOK`, for every real `x ∈ [σ₁, σ₂]`, `(n+1)^{−(x + iτ)} ∈ b` — the `n^{−s}` of C8
  (the character of the factor graph of `n + 1`). No rounding: the certificates' boxes were rounded outwards.

  Guards: `TDLean/Audit/PureRealWave24.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Modulus

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace TC

/-! ### Rational exponential enclosures with their degree -/

/-- One bound for every exponential argument: `|q| ≤ 16` (checked), degree `72` (error `16^72/72! < 10^{−17}`).
The pure tower's `ceilQ` is `|num| + 1`, far above `|q|` for a small fraction with a large numerator. -/
def MX : Nat := 16
def KX : Nat := 2 * MX + 40
def expUp (q : Q) : Q := tay q KX + tm (qn MX) KX
def expDn (q : Q) : Q := tay q KX - tm (qn MX) KX

theorem exp_le_up {q : Q} (hq : Q.Le (Q.abs q) (qn MX)) : R.Le (R.exp (R.ofQ q)) (R.ofQ (expUp q)) :=
  R.le_of_encl (R.exp_encl hq (Nat.le_add_right _ _))

theorem dn_le_exp {q : Q} (hq : Q.Le (Q.abs q) (qn MX)) : R.Le (R.ofQ (expDn q)) (R.exp (R.ofQ q)) :=
  R.ge_of_encl (R.exp_encl hq (Nat.le_add_right _ _))

/-! ### The term datum and its box -/

structure TDP where
  l1 : Q
  l2 : Q
  k : Nat
  p1 : Q
  p2 : Q

abbrev PBox := (Q × Q) × (Q × Q)

def InPB (z : C) (b : PBox) : Prop :=
  R.Le (R.ofQ b.1.1) z.re ∧ R.Le z.re (R.ofQ b.1.2) ∧ R.Le (R.ofQ b.2.1) z.im ∧ R.Le z.im (R.ofQ b.2.2)

def KT : Nat := 40

def y1 (τ : Q) (d : TDP) : Q := τ * d.l1 + -(qn d.k * tpU)
def y2 (τ : Q) (d : TDP) : Q := τ * d.l2 + -(qn d.k * tpL)

def cosLo (τ : Q) (d : TDP) : Q := tys cosC (y1 τ d) KT - (tm (qn 7) KT + (y2 τ d - y1 τ d))
def cosHi (τ : Q) (d : TDP) : Q := tys cosC (y1 τ d) KT + (tm (qn 7) KT + (y2 τ d - y1 τ d))
def sinLo (τ : Q) (d : TDP) : Q := tys sinC (y1 τ d) KT - (tm (qn 7) KT + (y2 τ d - y1 τ d))
def sinHi (τ : Q) (d : TDP) : Q := tys sinC (y1 τ d) KT + (tm (qn 7) KT + (y2 τ d - y1 τ d))

/-- The product bounds of `E · C` for `E ∈ [p₁, p₂]`, `p₁ ≥ 0`. -/
def encLo (p1 p2 c : Q) : Q := if Q.Le 0 c then p1 * c else p2 * c
def encHi (p1 p2 c : Q) : Q := if Q.Le 0 c then p2 * c else p1 * c

/-- **The term box**: `(n+1)^{−s} = E (cos θ − i sin θ)`, `E = exp(−σ log(n+1))`, `θ = τ log(n+1)`. -/
def tdBoxP (τ : Q) (d : TDP) : PBox :=
  ((encLo d.p1 d.p2 (cosLo τ d), encHi d.p1 d.p2 (cosHi τ d)),
   (-encHi d.p1 d.p2 (sinHi τ d), -encLo d.p1 d.p2 (sinLo τ d)))

/-- **The pure term check**, decided by the kernel. -/
abbrev TermOK (σ1 σ2 τ : Q) (n : Nat) (d : TDP) (b : PBox) : Prop :=
  Q.Le 0 σ1 ∧ Q.Le σ1 σ2 ∧ Q.Le 0 τ ∧
  Q.Le (Q.abs d.l1) (qn MX) ∧ Q.Le (Q.abs d.l2) (qn MX) ∧ Q.Le (Q.abs (σ2 * d.l2)) (qn MX) ∧
  Q.Le (Q.abs (σ1 * d.l1)) (qn MX) ∧
  ((n = 0 ∧ Q.Le d.l1 0) ∨ Q.Le (expUp d.l1) (qn (n + 1))) ∧ Q.Le (qn (n + 1)) (expDn d.l2) ∧
  Q.Le 0 d.p1 ∧ Q.Le 0 d.p2 ∧ Q.Le (d.p1 * expUp (σ2 * d.l2)) 1 ∧ Q.Le 1 (d.p2 * expDn (σ1 * d.l1)) ∧
  Q.Le 0 (y1 τ d) ∧ Q.Le (y2 τ d) 7 ∧
  Q.Le b.1.1 (tdBoxP τ d).1.1 ∧ Q.Le (tdBoxP τ d).1.2 b.1.2 ∧ Q.Le b.2.1 (tdBoxP τ d).2.1 ∧ Q.Le (tdBoxP τ d).2.2 b.2.2

/-! ### Products with a bracketed modulus -/

theorem enc_lo {E X : R} {p1 p2 c : Q} (hp : Q.Le 0 p1) (h1 : R.Le (R.ofQ p1) E) (h2 : R.Le E (R.ofQ p2))
    (hc : R.Le (R.ofQ c) X) : R.Le (R.ofQ (encLo p1 p2 c)) (E * X) := by
  have hE0 : R.Le (R.ofQ 0) E := R.le_trans (R.ofQ_le hp) h1
  have m := R.mul_le_mul_left hE0 hc
  unfold encLo
  cases Q.decLe 0 c with
  | isTrue h =>
    rw [if_pos h]
    exact R.le_trans (R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_mulE p1 c)) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ h h1 |>
      fun t => R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv t (R.mul_comm _ _))) (R.eqv_refl _))) m
  | isFalse h =>
    rw [if_neg h]
    -- `c < 0`: `c E ≥ c p₂` from `(−c) E ≤ (−c) p₂`
    have hn := neg_nonneg_of_not h
    have t := R.mul_le_mul_ofQ hn h2
    have t' : R.Le (R.ofQ (p2 * c)) (E * R.ofQ c) := by
      have u := R.neg_le_neg t
      refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv u ?_)
      · exact RE.eqv [] (e1 := .const (p2 * c)) (e2 := .neg (.mul (.const (-c)) (.const p2))) fun _ =>
          show Q.Eqv (p2 * c) (-(-c * p2)) by generalize p2 = P; generalize c = C'; pring
      · exact RE.eqv [E] (e1 := .neg (.mul (.const (-c)) (.var 0))) (e2 := .mul (.var 0) (.const c)) fun v =>
          show Q.Eqv (-(-c * v 0)) (v 0 * c) by generalize v 0 = e; generalize c = C'; pring
    exact R.le_trans t' m

theorem enc_hi {E X : R} {p1 p2 c : Q} (hp : Q.Le 0 p1) (h1 : R.Le (R.ofQ p1) E) (h2 : R.Le E (R.ofQ p2))
    (hc : R.Le X (R.ofQ c)) : R.Le (E * X) (R.ofQ (encHi p1 p2 c)) := by
  have hE0 : R.Le (R.ofQ 0) E := R.le_trans (R.ofQ_le hp) h1
  have m := R.mul_le_mul_left hE0 hc
  unfold encHi
  cases Q.decLe 0 c with
  | isTrue h =>
    rw [if_pos h]
    refine R.le_trans m (R.le_of_le_of_eqv (R.le_of_eqv_of_le (R.mul_comm _ _) (R.mul_le_mul_ofQ h h2)) ?_)
    exact R.eqv_trans (R.ofQ_mulE c p2) (R.ofQ_eqv (by generalize c = C'; generalize p2 = P; pring))
  | isFalse h =>
    rw [if_neg h]
    have hn := neg_nonneg_of_not h
    have t := R.mul_le_mul_ofQ hn h1
    have t' : R.Le (E * R.ofQ c) (R.ofQ (p1 * c)) := by
      have u := R.neg_le_neg t
      refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv u ?_)
      · exact RE.eqv [E] (e1 := .mul (.var 0) (.const c)) (e2 := .neg (.mul (.const (-c)) (.var 0))) fun v =>
          show Q.Eqv (v 0 * c) (-(-c * v 0)) by generalize v 0 = e; generalize c = C'; pring
      · exact RE.eqv [] (e1 := .neg (.mul (.const (-c)) (.const p1))) (e2 := .const (p1 * c)) fun _ =>
          show Q.Eqv (-(-c * p1)) (p1 * c) by generalize p1 = P; generalize c = C'; pring
    exact R.le_trans m t'

attribute [irreducible] encLo encHi

/-! ### Soundness -/

theorem pmul_le {p : Q} {X : R} {u : Q} (hp : Q.Le 0 p) (hX : R.Le X (R.ofQ u)) (h : Q.Le (p * u) 1) :
    R.Le (R.ofQ p * X) (R.ofQ 1) :=
  R.le_trans (R.mul_le_mul_ofQ hp hX) (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le h))

theorem one_le_pmul {p : Q} {X : R} {u : Q} (hp : Q.Le 0 p) (hX : R.Le (R.ofQ u) X) (h : Q.Le 1 (p * u)) :
    R.Le (R.ofQ 1) (R.ofQ p * X) :=
  R.le_trans (R.ofQ_le h) (R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _))) (R.mul_le_mul_ofQ hp hX))

/-- **The term in its box**: under `TermOK`, for every real `x ∈ [σ₁, σ₂]`, `(n+1)^{−(x + iτ)} ∈ b`. -/
theorem term_spec {σ1 σ2 τ : Q} {n : Nat} {d : TDP} {b : PBox} (h : TermOK σ1 σ2 τ n d b) {x : R}
    (hx1 : R.Le (R.ofQ σ1) x) (hx2 : R.Le x (R.ofQ σ2)) : InPB (C.cpow ⟨x, R.ofQ τ⟩ (n + 1)) b := by
  obtain ⟨hσ1, _, hτ, ha1, ha2, ha3, ha4, hl1, hl2, hp1, hp2, hm1, hm2, hy1, hy2, hb1, hb2, hb3, hb4⟩ := h
  have hlo : R.Le (R.ofQ d.l1) (R.lnatP n) := by
    cases hl1 with
    | inl h0 => obtain ⟨hn, hl⟩ := h0; subst hn; exact R.le_trans (R.ofQ_le hl) (R.lnatP_nonneg 0)
    | inr h1 => exact R.log_lo (R.le_trans (exp_le_up ha1) (R.ofQ_le h1))
  have hhi := R.log_hi (R.le_trans (R.ofQ_le hl2) (dn_le_exp ha2))
  have hE1 := R.mod_lo hσ1 hx1 hx2 hhi (pmul_le hp1 (exp_le_up ha3) hm1)
  have hE2 := R.mod_hi hσ1 hx1 hlo (one_le_pmul hp2 (dn_le_exp ha4) hm2)
  have hr1 := R.red_lo hτ hlo d.k
  have hr2 := R.red_hi hτ hhi d.k
  have hc := R.cos_box (K := KT) (by decide) hy1 hy2 hr1 hr2
  have hs := R.sin_box (K := KT) (by decide) hy1 hy2 hr1 hr2
  -- the parts of `E · rot(−τL)`
  have cθ : R.Eqv (R.cos (-(R.ofQ τ * R.lnatP n))) (R.cos (R.red τ (R.lnatP n) d.k)) :=
    R.eqv_trans (R.cos_neg _) (R.cos_red _ _ _)
  have sθ : R.Eqv (R.sin (-(R.ofQ τ * R.lnatP n))) (-R.sin (R.red τ (R.lnatP n) d.k)) :=
    R.eqv_trans (R.sin_neg _) (R.neg_respects (R.sin_red _ _ _))
  have re_eq : R.Eqv (C.cpow ⟨x, R.ofQ τ⟩ (n + 1)).re
      (R.exp (-(x * R.lnatP n)) * R.cos (R.red τ (R.lnatP n) d.k)) :=
    R.eqv_trans (RE.eqv [R.exp (-(x * R.lnatP n)), R.cos (-(R.ofQ τ * R.lnatP n)), R.sin (-(R.ofQ τ * R.lnatP n))]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (e2 := .mul (.var 0) (.var 1))
      fun _ => by pring) (R.mul_respects (R.eqv_refl _) cθ)
  have hcp : (C.cpow ⟨x, R.ofQ τ⟩ (n + 1)).im = R.exp (-(x * R.lnatP n)) * R.sin (-(R.ofQ τ * R.lnatP n)) +
      R.ofQ 0 * R.cos (-(R.ofQ τ * R.lnatP n)) := rfl
  have im_eq : R.Eqv (C.cpow ⟨x, R.ofQ τ⟩ (n + 1)).im
      (-(R.exp (-(x * R.lnatP n)) * R.sin (R.red τ (R.lnatP n) d.k))) := by
    rw [hcp]
    have i1 : R.Eqv (R.exp (-(x * R.lnatP n)) * R.sin (-(R.ofQ τ * R.lnatP n)) + R.ofQ 0 * R.cos (-(R.ofQ τ * R.lnatP n)))
        (R.exp (-(x * R.lnatP n)) * R.sin (-(R.ofQ τ * R.lnatP n))) := by
      generalize R.exp (-(x * R.lnatP n)) = A
      generalize R.sin (-(R.ofQ τ * R.lnatP n)) = B
      generalize R.cos (-(R.ofQ τ * R.lnatP n)) = Cc
      exact RE.eqv [A, B, Cc] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.const 0) (.var 2))) (e2 := .mul (.var 0) (.var 1))
        fun _ => by pring
    have i2 : R.Eqv (R.exp (-(x * R.lnatP n)) * -R.sin (R.red τ (R.lnatP n) d.k))
        (-(R.exp (-(x * R.lnatP n)) * R.sin (R.red τ (R.lnatP n) d.k))) := by
      generalize R.exp (-(x * R.lnatP n)) = A
      generalize R.sin (R.red τ (R.lnatP n) d.k) = B
      exact RE.eqv [A, B] (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1))) fun _ => by pring
    exact R.eqv_trans i1 (R.eqv_trans (R.mul_respects (R.eqv_refl _) sθ) i2)
  have negq : ∀ q : Q, R.Eqv (-R.ofQ q) (R.ofQ (-q)) := fun q =>
    RE.eqv [] (e1 := .neg (.const q)) (e2 := .const (-q)) fun _ => Q.eqv_refl' _
  have cL : R.Le (R.ofQ (cosLo τ d)) (R.cos (R.red τ (R.lnatP n) d.k)) := R.ge_of_encl hc
  have cH : R.Le (R.cos (R.red τ (R.lnatP n) d.k)) (R.ofQ (cosHi τ d)) := R.le_of_encl hc
  have sL : R.Le (R.ofQ (sinLo τ d)) (R.sin (R.red τ (R.lnatP n) d.k)) := R.ge_of_encl hs
  have sH : R.Le (R.sin (R.red τ (R.lnatP n) d.k)) (R.ofQ (sinHi τ d)) := R.le_of_encl hs
  have b1 : Q.Le b.1.1 (encLo d.p1 d.p2 (cosLo τ d)) := hb1
  have b2 : Q.Le (encHi d.p1 d.p2 (cosHi τ d)) b.1.2 := hb2
  have b3 : Q.Le b.2.1 (-encHi d.p1 d.p2 (sinHi τ d)) := hb3
  have b4 : Q.Le (-encLo d.p1 d.p2 (sinLo τ d)) b.2.2 := hb4
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact R.le_trans (R.ofQ_le b1) (R.le_of_le_of_eqv (enc_lo hp1 hE1 hE2 cL) (R.eqv_symm re_eq))
  · exact R.le_trans (R.le_of_eqv_of_le re_eq (enc_hi hp1 hE1 hE2 cH)) (R.ofQ_le b2)
  · exact R.le_trans (R.ofQ_le b3) (R.le_of_eqv_of_le (R.eqv_symm (negq _))
      (R.le_of_le_of_eqv (R.neg_le_neg (enc_hi hp1 hE1 hE2 sH)) (R.eqv_symm im_eq)))
  · exact R.le_trans (R.le_of_eqv_of_le im_eq (R.le_of_le_of_eqv (R.neg_le_neg (enc_lo hp1 hE1 hE2 sL))
      (negq _))) (R.ofQ_le b4)

end TC

end TDLean.PureReal
