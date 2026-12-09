import TDLean.Millennium.BSDRVZA3

/-!
# Route T, M1: the dual scale of the class transformation, and `T1aAgg` at the self-dual scale from the per-class
whole-line identities alone, choice-free

* **`scDual sc Q h`**: the `ScaleE` with `ℓ' = log 2Q + log 3Q − ℓ` (needs `ℓ ≤ log 2Q`), `J = 6Q² − 1`, `K = 6Q²`;
* **`ell_le_2Q`**: the self-dual scale of `T1aTarget`, `ℓ = log Q + ½ (log 3 − log 32)`, satisfies `ℓ ≤ log 2Q`;
* **`t1aAgg_of_linesT`**: in the setting of `T1aTarget` (self-dual scale, aggregate theta transformation),
  `T1aAgg` follows from `π ∫_ℝ eᵘ Ψ_{c_{ab}}(u) du = √3 Re 𝓔(z_{ab})` for the classes with `λ(a + bω) ≠ 0`, where the
  whole-line integral is `JlinePE` with the left integrand of the class transformation at `scDual` — no other
  hypothesis.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false

/-- `J = (2Q)(3Q) − 1`. -/
abbrev dualJ (Q : ℕ) : ℕ := (2 * Q - 1 + 1) * (3 * Q - 1 + 1) - 1

theorem scDual_le (sc : ScaleE) (Q : ℕ) :
    R.Le (R.lnat (2 * Q - 1) + R.lnat (3 * Q - 1) + -sc.ℓ) (R.lnat (dualJ Q)) :=
  R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg sc.h0)) (R.le_of_eqv (R.eqv_trans
    (RE.eqv [R.lnat (2 * Q - 1) + R.lnat (3 * Q - 1)] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by qrv) (lnat_add _ _)))

/-- **The dual scale** `ℓ' = log 2Q + log 3Q − ℓ`. -/
def scDual (sc : ScaleE) (Q : ℕ) (h : R.Le sc.ℓ (R.lnat (2 * Q - 1))) : ScaleE where
  ℓ := R.lnat (2 * Q - 1) + R.lnat (3 * Q - 1) + -sc.ℓ
  J := dualJ Q
  K := dualJ Q + 1
  h0 := R.le_of_le_of_eqv (R.add_nonneg' (R.sub_nonneg h) (R.lnat_nonneg (3 * Q - 1)))
    (RE.eqv [R.lnat (2 * Q - 1), R.lnat (3 * Q - 1), sc.ℓ] (e1 := .add (.add (.var 0) (.neg (.var 2))) (.var 1))
      (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) fun v => by qrv)
  hJ := R.le_trans (scDual_le sc Q) (lnat_le_pow _)
  hK := R.le_trans (R.exp_mono (scDual_le sc Q)) (R.le_of_eqv (R.exp_lnat _))

/-- The self-dual scale `ℓ = log Q + ½ (log 3 − log 32)` is at most `log 2Q`. -/
theorem ell_le_2Q {Q : ℕ} {ℓ : R} (hℓ : R.Eqv ℓ (R.lnat (Q - 1) + R.ofQ (invSucc 1) * (R.lnat 2 + -R.lnat 31))) :
    R.Le ℓ (R.lnat (2 * Q - 1)) := by
  have h1 : R.Le (R.ofQ 0) (R.lnat (2 * Q - 1) + -R.lnat (Q - 1)) := R.sub_nonneg (R.lnat_le (by omega))
  have h2 : R.Le (R.ofQ 0) (R.lnat 31 + -R.lnat 2) := R.sub_nonneg (R.lnat_le (by omega))
  have h3 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (invSucc_nonneg 1)
  have h4 : R.Le (R.ofQ 0) ((R.lnat (2 * Q - 1) + -R.lnat (Q - 1)) + R.ofQ (invSucc 1) * (R.lnat 31 + -R.lnat 2)) :=
    R.add_nonneg' h1 (R.mul_nonneg h3 h2)
  have e : R.Eqv ((R.lnat (2 * Q - 1) + -R.lnat (Q - 1)) + R.ofQ (invSucc 1) * (R.lnat 31 + -R.lnat 2))
      (R.lnat (2 * Q - 1) + -(R.lnat (Q - 1) + R.ofQ (invSucc 1) * (R.lnat 2 + -R.lnat 31))) := RE.eqv [R.lnat (Q - 1), R.lnat (2 * Q - 1), R.lnat 2, R.lnat 31]
    (e1 := .add (.add (.var 1) (.neg (.var 0))) (.mul (.const (invSucc 1)) (.add (.var 3) (.neg (.var 2)))))
    (e2 := .add (.var 1) (.neg (.add (.var 0) (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.var 3)))))))
    fun v => by qrv
  exact R.le_of_eqv_of_le hℓ (R.le_of_sub_nonneg (R.le_of_le_of_eqv h4 e))

/-- **`T1aAgg` at the self-dual scale from the per-class whole-line identities**: for `ℓ = log Q + ½ log(3/32)`, `λ`
periodic mod `Q`, `K c = Σ_{Nz} (λ z).re Tr z`, and the aggregate theta transformation, `T1aAgg` follows from
`π ∫_ℝ eᵘ Ψ_{c_{ab}}(u) du = √3 Re 𝓔(z_{ab})` (with `E_{ab} = 𝓔(z_{ab})`) for every class with `λ(a + bω) ≠ 0`. -/
theorem t1aAgg_of_linesT (sc : ScaleE) {Q : ℕ} (hQ : 0 < Q)
    (hℓ : R.Eqv sc.ℓ (R.lnat (Q - 1) + R.ofQ (invSucc 1) * (R.lnat 2 + -R.lnat 31)))
    (lam : ZW → ZW) (hlam : ∀ z : ZW, lam z = lam ⟨z.re % (Q : ℤ), z.im % (Q : ℤ)⟩)
    (K : ℤ) (c : ℕ → ℤ) {B : ℕ} (hc : CBd c B) (hcirc : ∀ m, CS.circ m (fun z => (lam z).re * trW z) = K * c m)
    (hΨ : ThetaFEPE sc 1 c hc) (E : Nat → Nat → Cx)
    (hE : ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal Q a b (E a b))
    (hJ : ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 →
      Eqv (piC * JlinePE sc (clsT Q a b) (clsT_bd hQ a b)
        (clsLeft sc (scDual sc Q (ell_le_2Q hℓ)) hQ a b (R.eqv_refl _))) (ofR s3 * ofR (E a b).re)) :
    T1aAgg sc c hc Q lam K :=
  t1aAgg_of_lines' sc (scDual sc Q (ell_le_2Q hℓ)) c hc K hQ (R.eqv_refl _) lam hlam hcirc hΨ E hE hJ

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.scDual' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scDual

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ell_le_2Q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ell_le_2Q

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1aAgg_of_linesT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1aAgg_of_linesT
