import TDLean.Millennium.BSDRVZH2

/-!
# Route T, generalised: **Hecke's trick at `s = 1` at an arbitrary scale**, and the conductor-`Q²` case, choice-free

`T1aTarget` (`BSDRVZ1`, proved in `BSDRVZH2.t1aTarget_proved`) is tied to the self-dual scale
`ℓ = log Q + ½ log(3/32)` (conductor `N = 3Q²`), and its conclusion carries the factor `√3 = e^κ/(2Q)`.
The proof only uses the scale through

* the dual scale of the class transformation `scDual sc Q h` (needs `ℓ ≤ log 2Q`), and
* the shift `κ = ℓ + log 4 + (3/2) log 2` of the whole-line class integral `J_g = e^κ · jV` (`BSDRVZB2.jl_class`,
  `BSDRVZQ4.jl_class0`), where `jV = (1/2Q)(…)`.

So for **every** scale with `ℓ ≤ log 2Q` the same argument gives the aggregate identity with the factor
`r = e^κ/(2Q)` in place of `√3`:

* **`T1aAggR sc c hc Q λ K r`**: `K π Λ(1) = r Σ_{a,b<Q} (λ(a + bω)).re · Re 𝓔(z_{ab})` (`T1aAgg` is the case `r = √3`);
* **`hecke_hJR`**: the per-class identity `π J_{ab} = r Re 𝓔(z_{ab})` for every class with `λ ≠ 0`;
* **`t1aTargetR`** (generic Hecke trick): for every `Q ≥ 2`, every scale with `ℓ ≤ log 2Q` and
  `e^κ/(2Q) = r`, every weight `λ` periodic mod `Q` with `λ(0) = 0`, every table with
  `K c(m) = Σ_{Nz=m} Re λ(z) Tr z` and the theta transformation with root number `+1` at that scale:
  `T1aAggR sc c hc Q λ K r`;
* `t1aTarget_of_R`: the old `T1aTarget` re-derived as the case `r = √3`;
* **the conductor `Q²`** (`ℓ = log Q − ½ log 32`): `ell_le_2QB`, `jκ_expB` (`e^κ/(2Q) = 1`) and
  **`t1bTarget_proved`**: `K π Λ(1) = Σ_{a,b<Q} (λ(a + bω)).re · Re 𝓔(z_{ab})` (no `√3`).

This is the form needed for `x³ + y³ = p`, `p ≡ 2 (mod 9)` (conductor `9p² = (3p)²`, `Q = 3p`, `BSDCube2Hecke`).
Numerically (`p = 11, 29`, `λ = lamC p`, `K = 3`): `6π Λ_{9p²}(1) = Σ Re λ Re 𝓔` to `10⁻¹⁵`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false

/-! ## 1. The aggregate with a general factor -/

/-- **T1a, aggregate form with factor `r`**: `K π Λ(1) = r Σ_{a, b < Q} (λ(a + bω)).re · Re 𝓔(z_{ab})`. -/
def T1aAggR (sc : ScaleE) (c : ℕ → ℤ) {B : ℕ} (hc : CBd c B) (Q : ℕ) (lam : ZW → ZW) (K : ℤ) (r : R) : Prop :=
  ∃ E : ℕ → ℕ → Cx, (∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal Q a b (E a b)) ∧
    Cx.Eqv (piC * (ofZ K * LamPE sc 1 c hc oneB))
      (ofR r * TDLean.Millennium.BSD.QG.bsum Q (fun (a b : ℕ) => ofZ (lam ⟨(a : ℤ), (b : ℤ)⟩).re * ofR (E a b).re))

/-- `T1aAgg` is `T1aAggR` at `r = √3`. -/
theorem t1aAgg_of_R {sc : ScaleE} {c : ℕ → ℤ} {B : ℕ} {hc : CBd c B} {Q : ℕ} {lam : ZW → ZW} {K : ℤ}
    (h : T1aAggR sc c hc Q lam K s3) : T1aAgg sc c hc Q lam K := h

/-- **`T1aAggR` from the per-class whole-line identities** `π J_{ab} = r Re 𝓔(z_{ab})`. -/
theorem t1aAggR_of_lines (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (K : Int) {Q : Nat} (hQ : 0 < Q)
    (lam : ZW → ZW) (hlam : ∀ z : ZW, lam z = lam ⟨z.re % (Q : ℤ), z.im % (Q : ℤ)⟩)
    (hcirc : ∀ m, CS.circ m (fun z => (lam z).re * trW z) = K * c m) (hΨ : ThetaFEPE sc 1 c hc)
    (L : ∀ a b, ClsLeft sc (clsT Q a b) (clsT_bd hQ a b)) (E : Nat → Nat → Cx) (r : R)
    (hE : ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal Q a b (E a b))
    (hJ : ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 →
      Eqv (piC * JlinePE sc (clsT Q a b) (clsT_bd hQ a b) (L a b)) (ofR r * ofR (E a b).re)) :
    T1aAggR sc c hc Q lam K r := by
  have hsplit := lam_line_split sc c hc K Q (fun a b => (lam ⟨(a : ℤ), (b : ℤ)⟩).re) (fun a b => clsT Q a b)
    (fun _ _ => 24) (fun a b => clsT_bd hQ a b) hΨ (fun m => by
      rw [← hcirc m]
      exact (tcS_cls_decomp hQ (fun z => (lam z).re) (fun z => congrArg (·.re) (hlam z)) m).symm) L
  refine ⟨E, hE, eqv_trans (mul_respects (eqv_refl _) hsplit) ?_⟩
  refine eqv_trans (eqv_symm (esum_smul _ _ Q)) (eqv_trans (esum_respects' fun a ha => ?_) (esum_smul _ _ Q))
  refine eqv_trans (eqv_symm (esum_smul _ _ Q)) (eqv_trans (esum_respects' fun b hb => ?_) (esum_smul _ _ Q))
  show Eqv (piC * (ofZ (lam ⟨(a : ℤ), (b : ℤ)⟩).re * JlinePE sc (clsT Q a b) (clsT_bd hQ a b) (L a b)))
    (ofR r * (ofZ (lam ⟨(a : ℤ), (b : ℤ)⟩).re * ofR (E a b).re))
  by_cases h0 : (lam ⟨(a : ℤ), (b : ℤ)⟩).re = 0
  · rw [h0]
    exact eqv_trans (mul_respects (eqv_refl _) (zero_mul_eqv _)) (eqv_trans (mul_zero_eqv _)
      (eqv_symm (eqv_trans (mul_respects (eqv_refl _) (zero_mul_eqv _)) (mul_zero_eqv _))))
  · have hne : lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 := fun h => h0 (by rw [h]; rfl)
    exact eqv_trans (swap_alg3 _ _ _) (eqv_trans (mul_respects (eqv_refl _) (hJ a b ha hb hne))
      (swap_alg3 _ _ _))

/-! ## 2. The per-class identity at a general scale -/

theorem jl_hJR_alg (P r W : Cx) (X : Cx) (hW : Eqv (P * W) X) : Eqv (P * (r * W)) (r * X) :=
  eqv_trans (CE.eqv [P, r, W] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun _ => by cering) (fun _ => by cering)) (mul_respects (eqv_refl _) hW)

/-- **The per-class identity `π J_{ab} = r Re 𝓔(z_{ab})`** at any scale with `ℓ ≤ log 2Q`, `r = e^κ/(2Q)`, for every
class with `λ(a + bω) ≠ 0` (`λ(0) = 0`), given an `IsEcal` table. -/
theorem hecke_hJR (sc : ScaleE) {Q : ℕ} (hQ : 0 < Q) (h2Q : R.Le sc.ℓ (R.lnat (2 * Q - 1))) {r : R}
    (hr : R.Eqv (R.exp (jκ sc) * R.ofQ (invSucc (jP Q))) r)
    (lam : ZW → ZW) (h0 : lam 0 = 0) (E : Nat → Nat → Cx)
    (hE : ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal Q a b (E a b)) :
    ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 →
      Eqv (piC * JlinePE sc (clsT Q a b) (clsT_bd hQ a b)
        (clsLeft sc (scDual sc Q h2Q) hQ a b (R.eqv_refl _))) (ofR r * ofR (E a b).re) := by
  intro a b ha hb hl
  rcases Nat.eq_zero_or_pos b with hb0 | hb0
  · subst hb0
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · subst ha0
      exact absurd h0 hl
    · refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (jl_class0 sc hQ ha ha0 _) (jl_alg_T _ _ _ _ hr))) ?_
      exact jl_hJR_alg _ _ _ _ (h_value0 ha0 ha (hE a 0 ha hb hl))
  · refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (jl_class sc hQ ha hb0 hb _) (jl_alg_T _ _ _ _ hr))) ?_
    exact jl_hJR_alg _ _ _ _ (ie_value hb0 hb (hE a b ha hb hl))

/-! ## 3. Hecke's trick at an arbitrary scale -/

/-- **Hecke's trick at `s = 1`, at an arbitrary scale**: for `Q ≥ 2`, a scale with `ℓ ≤ log 2Q` and
`e^κ/(2Q) = r` (`κ = ℓ + log 4 + (3/2) log 2`), a weight `λ` periodic mod `Q` with `λ(0) = 0`, a table with
`K c(m) = Σ_{Nz=m} Re λ(z) Tr z` and the theta transformation with root number `+1` at that scale:
`K π Λ(1) = r Σ_{a,b<Q} Re λ(a + bω) · Re 𝓔(z_{ab})`. -/
theorem t1aTargetR (Q : ℕ) (hQ : 2 ≤ Q) (sc : ScaleE) (h2Q : R.Le sc.ℓ (R.lnat (2 * Q - 1))) {r : R}
    (hr : R.Eqv (R.exp (jκ sc) * R.ofQ (invSucc (jP Q))) r)
    (lam : ZW → ZW) (hlam : ∀ z : ZW, lam z = lam ⟨z.re % (Q : ℤ), z.im % (Q : ℤ)⟩) (h0 : lam 0 = 0)
    (K : ℤ) (c : ℕ → ℤ) {B : ℕ} (hc : CBd c B)
    (hcirc : ∀ m, CS.circ m (fun z => (lam z).re * trW z) = K * c m)
    (hΨ : ThetaFEPE sc 1 c hc) : T1aAggR sc c hc Q lam K r := by
  obtain ⟨E, hE⟩ := ie_hE (Q := Q) lam h0
  exact t1aAggR_of_lines sc c hc K (by omega) lam hlam hcirc hΨ
    (fun a b => clsLeft sc (scDual sc Q h2Q) (by omega) a b (R.eqv_refl _)) E r hE
    (hecke_hJR sc (by omega) h2Q hr lam h0 E hE)

/-- **The old target as the case `r = √3`** (self-dual scale `ℓ = log Q + ½ log(3/32)`). -/
theorem t1aTarget_of_R : T1aTarget := fun Q hQ sc hℓ lam hlam h0 K c _ hc hcirc hΨ =>
  t1aTargetR Q hQ sc (ell_le_2Q hℓ) (jκ_exp (by omega) hℓ) lam hlam h0 K c hc hcirc hΨ

/-! ## 4. The conductor `Q²`: `ℓ = log Q − ½ log 32` -/

/-- The scale `ℓ = log Q − ½ log 32` is at most `log 2Q`. -/
theorem ell_le_2QB {Q : ℕ} {ℓ : R} (hℓ : R.Eqv ℓ (R.lnat (Q - 1) + R.ofQ (invSucc 1) * -R.lnat 31)) :
    R.Le ℓ (R.lnat (2 * Q - 1)) := by
  have h1 : R.Le (R.ofQ 0) (R.lnat (2 * Q - 1) + -R.lnat (Q - 1)) := R.sub_nonneg (R.lnat_le (by omega))
  have h2 : R.Le (R.ofQ 0) (R.lnat 31) := R.lnat_nonneg 31
  have h3 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (invSucc_nonneg 1)
  have h4 : R.Le (R.ofQ 0) ((R.lnat (2 * Q - 1) + -R.lnat (Q - 1)) + R.ofQ (invSucc 1) * R.lnat 31) :=
    R.add_nonneg' h1 (R.mul_nonneg h3 h2)
  have e : R.Eqv ((R.lnat (2 * Q - 1) + -R.lnat (Q - 1)) + R.ofQ (invSucc 1) * R.lnat 31)
      (R.lnat (2 * Q - 1) + -(R.lnat (Q - 1) + R.ofQ (invSucc 1) * -R.lnat 31)) :=
    RE.eqv [R.lnat (Q - 1), R.lnat (2 * Q - 1), R.lnat 31]
      (e1 := .add (.add (.var 1) (.neg (.var 0))) (.mul (.const (invSucc 1)) (.var 2)))
      (e2 := .add (.var 1) (.neg (.add (.var 0) (.mul (.const (invSucc 1)) (.neg (.var 2))))))
      fun v => by qrv
  exact R.le_of_eqv_of_le hℓ (R.le_of_sub_nonneg (R.le_of_le_of_eqv h4 e))

/-- **The shift at the conductor `Q²`**: `κ = log Q + log 2`. -/
theorem jκ_B {sc : ScaleE} {Q : ℕ} (hℓ : R.Eqv sc.ℓ (R.lnat (Q - 1) + R.ofQ (invSucc 1) * -R.lnat 31)) :
    R.Eqv (jκ sc) (R.lnat (Q - 1) + R.lnat 1) := by
  have e1 : R.Eqv (jκ sc) ((R.lnat (Q - 1) + R.ofQ (invSucc 1) *
      -(R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 1)) + (R.lnat 1 + R.lnat 1) + jκd) :=
    R.add_respects (R.add_respects (R.eqv_trans hℓ (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
      (R.neg_respects jl_l31)))) jl_l3) (R.eqv_refl _)
  refine R.eqv_trans e1 ?_
  exact RE.eqv [R.lnat (Q - 1), R.lnat 1]
    (e1 := .add (.add (.add (.var 0) (.mul (.const (invSucc 1))
      (.neg (.add (.add (.add (.add (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 1))))) (.add (.var 1) (.var 1)))
      (.add (.mul (.const (mq 5 * invSucc 1)) (.var 1)) (.neg (.var 1))))
    (e2 := .add (.var 0) (.var 1)) fun v => by qrv

/-- **`e^κ / (2Q) = 1`** at the conductor `Q²`. -/
theorem jκ_expB {sc : ScaleE} {Q : ℕ} (hQ : 0 < Q)
    (hℓ : R.Eqv sc.ℓ (R.lnat (Q - 1) + R.ofQ (invSucc 1) * -R.lnat 31)) :
    R.Eqv (R.exp (jκ sc) * R.ofQ (invSucc (jP Q))) (R.ofQ 1) := by
  have e1 : R.Eqv (R.exp (jκ sc)) (R.ofQ (mq (Q - 1 + 1)) * R.ofQ (mq (1 + 1))) :=
    R.eqv_trans (R.exp_respects (jκ_B hℓ)) (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_lnat _)
      (R.exp_lnat 1)))
  refine R.eqv_trans (R.mul_respects e1 (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [] (e1 := .mul (.mul (.const (mq (Q - 1 + 1))) (.const (mq (1 + 1))))
      (.const (invSucc (jP Q)))) (e2 := .const (mq (Q - 1 + 1) * mq 2 * invSucc (Q * 2 * 1 - 1)))
      fun v => by qrv) ?_
  exact R.ofQ_eqv (jl_q1 hQ)

/-- **Hecke's trick at the conductor `Q²`** (`ℓ = log Q − ½ log 32`): for every weight `λ` periodic mod `Q` with
`λ(0) = 0`, every table with `K c(m) = Σ_{Nz=m} Re λ(z) Tr z` and the theta transformation with root number `+1`
at that scale: `K π Λ(1) = Σ_{a,b<Q} Re λ(a + bω) · Re 𝓔(z_{ab})` (factor `1`). -/
theorem t1bTarget_proved (Q : ℕ) (hQ : 2 ≤ Q) (sc : ScaleE)
    (hℓ : R.Eqv sc.ℓ (R.lnat (Q - 1) + R.ofQ (invSucc 1) * -R.lnat 31))
    (lam : ZW → ZW) (hlam : ∀ z : ZW, lam z = lam ⟨z.re % (Q : ℤ), z.im % (Q : ℤ)⟩) (h0 : lam 0 = 0)
    (K : ℤ) (c : ℕ → ℤ) {B : ℕ} (hc : CBd c B)
    (hcirc : ∀ m, CS.circ m (fun z => (lam z).re * trW z) = K * c m)
    (hΨ : ThetaFEPE sc 1 c hc) : T1aAggR sc c hc Q lam K (R.ofQ 1) :=
  t1aTargetR Q hQ sc (ell_le_2QB hℓ) (jκ_expB (by omega) hℓ) lam hlam h0 K c hc hcirc hΨ

end TDLean.Millennium.BSD.RVZ

-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1aAggR_of_lines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1aAggR_of_lines

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hecke_hJR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hecke_hJR

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1aTargetR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1aTargetR

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1aTarget_of_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1aTarget_of_R

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jκ_expB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jκ_expB

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1bTarget_proved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1bTarget_proved
