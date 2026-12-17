/-
  TDLean.Constructive.CxThreeChain -- **W407: the three-circles chain**.

  `Cx.TChain` packages centres `c_i`, logarithms `L_i` with `e^{L_i(z)} = G(z)/G(c_i)` near `c_i`, steps
  `‖c_{i+1} − c_i‖ ≤ 2R₁`, and a three-circles bound `Φ_i` (as `Cx.LogHyp.log_bc2`: `Re L_i ≤ α` on `2R₁` ⇒
  `‖L_i‖ ≤ Φ_i(α)` on `4R₁`). With `α_{i+1} = 2Φ_i(α_i)`:
  * `Cx.TChain.re_bound`: `Re L_i ≤ α_i` on `‖w − c_i‖ ≤ 2R₁` for every `i` (real parts add, `Cx.re_add_logs`);
  * **`Cx.TChain.nsq_bound`**: `|G(z)|² ≤ |G(c₀)|² e^{2S_i}` and `≥ |G(c₀)|² e^{−2S_i}` near `c_i`,
    `S_i = Σ_{j ≤ i} Φ_j(α_j)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogThree
import TDLean.Constructive.CxZetaLogDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The data of a three-circles chain.** -/
structure TChain where
  G : Cx → Cx
  c : Nat → Cx
  L : Nat → Cx → Cx
  kc : Nat
  ap : ∀ i, R.Le (R.ofQ (invSucc kc)) (norm (G (c i)))
  R1 : Q
  Φ : Nat → R → R
  hΦ : ∀ i α, R.Le (R.ofQ 0) α → R.Le (R.ofQ 0) (Φ i α)
  hexp : ∀ i z, R.Le (norm (z + -c i)) (R.ofQ (mq 4 * R1)) → Eqv (exp (L i z)) (G z * inv (G (c i)) ⟨kc, ap i⟩)
  hstep : ∀ i (α : R), R.Le (R.ofQ 0) α → (∀ w, R.Le (norm (w + -c i)) (R.ofQ (mq 2 * R1)) → R.Le (L i w).re α) →
    ∀ x, R.Le (norm (x + -c i)) (R.ofQ (mq 4 * R1)) → R.Le (norm (L i x)) (Φ i α)
  hgeo : ∀ i, R.Le (norm (c (i + 1) + -c i)) (R.ofQ (mq 2 * R1))
  hR1 : Q.Le 0 R1

namespace TChain

variable (T : TChain)

/-- The bounds `α_{i+1} = 2Φ_i(α_i)`. -/
def α (a0 : R) : Nat → R
  | 0 => a0
  | i + 1 => R.ofQ 2 * T.Φ i (α a0 i)

theorem α_nonneg {a0 : R} (h0 : R.Le (R.ofQ 0) a0) : ∀ i, R.Le (R.ofQ 0) (T.α a0 i)
  | 0 => h0
  | i + 1 => R.mul_nonneg (R.ofQ_le (by decide)) (T.hΦ i _ (α_nonneg h0 i))

theorem re_le_norm (z : Cx) : R.Le z.re (norm z) := R.le_trans (R.le_abs_self' _) (abs_re_le z)

theorem q24 (R1 : Q) (h : Q.Le 0 R1) : Q.Le (mq 2 * R1) (mq 4 * R1) :=
  Q.le_of_eqv_of_le (Q.mul_comm R1 (mq 2)) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' h
    (show Q.Le (mq 2) (mq 4) by unfold Q.Le mq ofInt; decide)) (Q.mul_comm R1 (mq 4)))

theorem tri4 {w c c' : Cx} {R1 : Q} (h1 : R.Le (norm (w + -c')) (R.ofQ (mq 2 * R1)))
    (h2 : R.Le (norm (c' + -c)) (R.ofQ (mq 2 * R1))) : R.Le (norm (w + -c)) (R.ofQ (mq 4 * R1)) :=
  R.le_trans (norm_tri3 w c' c) (R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq 2 * R1)) (.const (mq 2 * R1))) (e2 := .const (mq 4 * R1)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring)))

/-- **`Re L_i ≤ α_i` near every centre.** -/
theorem re_bound {a0 : R} (h0 : R.Le (R.ofQ 0) a0)
    (hA0 : ∀ w, R.Le (norm (w + -T.c 0)) (R.ofQ (mq 2 * T.R1)) → R.Le (T.L 0 w).re a0) :
    ∀ i w, R.Le (norm (w + -T.c i)) (R.ofQ (mq 2 * T.R1)) → R.Le (T.L i w).re (T.α a0 i)
  | 0 => hA0
  | i + 1 => fun w hw => by
    have ih := re_bound h0 hA0 i
    have hw4 : R.Le (norm (w + -T.c i)) (R.ofQ (mq 4 * T.R1)) := tri4 hw (T.hgeo i)
    have hc4 : R.Le (norm (T.c (i + 1) + -T.c i)) (R.ofQ (mq 4 * T.R1)) :=
      R.le_trans (T.hgeo i) (R.ofQ_le (q24 _ T.hR1))
    have hw' : R.Le (norm (w + -T.c (i + 1))) (R.ofQ (mq 4 * T.R1)) := R.le_trans hw (R.ofQ_le (q24 _ T.hR1))
    have e := re_add_logs ⟨T.kc, T.ap i⟩ ⟨T.kc, T.ap (i + 1)⟩ (T.hexp i w hw4) (T.hexp i _ hc4) (T.hexp (i + 1) w hw')
    have b1 := T.hstep i _ (T.α_nonneg h0 i) ih w hw4
    have b2 := T.hstep i _ (T.α_nonneg h0 i) ih _ hc4
    -- `Re L_{i+1}(w) = Re L_i(w) − Re L_i(c_{i+1})`
    have hneg : R.Le (-(T.L i (T.c (i + 1))).re) (norm (T.L i (T.c (i + 1)))) :=
      R.le_trans (R.neg_le_abs _) (abs_re_le _)
    refine R.le_trans (R.le_of_eqv (RE.eqv [(T.L (i + 1) w).re, (T.L i (T.c (i + 1))).re]
      (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qr2)) ?_
    refine R.le_trans (R.add_le_add (R.le_of_eqv e) hneg) (R.le_trans (R.add_le_add (R.le_trans (re_le_norm _) b1) b2)
      (R.le_of_eqv ?_))
    exact RE.eqv [T.Φ i (T.α a0 i)] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const 2) (.var 0)) fun v => by qr2

/-- `|G(z)|² = |G(c_i)|² e^{2 Re L_i(z)}`. -/
theorem nsq_eq (i : Nat) (z : Cx) (hz : R.Le (norm (z + -T.c i)) (R.ofQ (mq 4 * T.R1))) :
    R.Eqv (normSq (T.G z)) (normSq (T.G (T.c i)) * R.exp ((T.L i z).re + (T.L i z).re)) := by
  have e := R.eqv_trans (R.eqv_symm (normSq_exp (T.L i z))) (R.eqv_trans (normSq_respects (T.hexp i z hz)) (normSq_mul _ _))
  have h1 := nsq_mul_inv (T.G (T.c i)) ⟨T.kc, T.ap i⟩
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm e))
  refine R.eqv_trans ?_ (RE.eqv [normSq (T.G (T.c i)), normSq (T.G z), normSq (inv (T.G (T.c i)) ⟨T.kc, T.ap i⟩)]
    (e1 := .mul (.var 1) (.mul (.var 0) (.var 2))) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qr2)
  exact R.eqv_trans (RE.eqv [normSq (T.G z)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qr2)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm h1))

/-- The accumulated bound `S_i = Σ_{j ≤ i} Φ_j(α_j)`. -/
def S (a0 : R) : Nat → R
  | 0 => T.Φ 0 (T.α a0 0)
  | i + 1 => S a0 i + T.Φ (i + 1) (T.α a0 (i + 1))

theorem S_nonneg {a0 : R} (h0 : R.Le (R.ofQ 0) a0) : ∀ i, R.Le (R.ofQ 0) (T.S a0 i)
  | 0 => T.hΦ 0 _ (T.α_nonneg h0 0)
  | i + 1 => R.add_nonneg' (S_nonneg h0 i) (T.hΦ (i + 1) _ (T.α_nonneg h0 (i + 1)))

theorem exp_two_le {u p : R} (h : R.Le u p) : R.Le (R.exp (u + u)) (R.exp (p + p)) :=
  R.exp_mono (R.add_le_add h h)

/-- **`|G|²` along the chain**: near `c_i`, `|G(c₀)|² e^{−2S_i} ≤ |G(z)|² ≤ |G(c₀)|² e^{2S_i}`. -/
theorem nsq_bound {a0 : R} (h0 : R.Le (R.ofQ 0) a0)
    (hA0 : ∀ w, R.Le (norm (w + -T.c 0)) (R.ofQ (mq 2 * T.R1)) → R.Le (T.L 0 w).re a0) :
    ∀ i z, R.Le (norm (z + -T.c i)) (R.ofQ (mq 4 * T.R1)) →
      R.Le (normSq (T.G z)) (normSq (T.G (T.c 0)) * R.exp (T.S a0 i + T.S a0 i)) ∧
      R.Le (normSq (T.G (T.c 0))) (normSq (T.G z) * R.exp (T.S a0 i + T.S a0 i)) := by
  have hre := T.re_bound h0 hA0
  -- `|Re L_i(z)| ≤ Φ_i(α_i)`
  have hab : ∀ i z, R.Le (norm (z + -T.c i)) (R.ofQ (mq 4 * T.R1)) →
      R.Le (T.L i z).re (T.Φ i (T.α a0 i)) ∧ R.Le (-(T.L i z).re) (T.Φ i (T.α a0 i)) := fun i z hz => by
    have b := T.hstep i _ (T.α_nonneg h0 i) (hre i) z hz
    exact ⟨R.le_trans (re_le_norm _) b, R.le_trans (R.le_trans (R.neg_le_abs _) (abs_re_le _)) b⟩
  have hns : ∀ w, R.Le (R.ofQ 0) (normSq w) := fun w =>
    R.add_nonneg' (R.mul_self_nonneg _) (R.mul_self_nonneg _)
  -- one disk: `|G(z)|² ≤ |G(c_i)|² e^{2Φ}`, `|G(c_i)|² ≤ |G(z)|² e^{2Φ}`
  have one : ∀ i z, R.Le (norm (z + -T.c i)) (R.ofQ (mq 4 * T.R1)) →
      R.Le (normSq (T.G z)) (normSq (T.G (T.c i)) * R.exp (T.Φ i (T.α a0 i) + T.Φ i (T.α a0 i))) ∧
      R.Le (normSq (T.G (T.c i))) (normSq (T.G z) * R.exp (T.Φ i (T.α a0 i) + T.Φ i (T.α a0 i))) := fun i z hz => by
    have e := T.nsq_eq i z hz
    have ⟨h1, h2⟩ := hab i z hz
    refine ⟨R.le_of_eqv_of_le e (R.mul_le_mul_left' (hns _) (exp_two_le h1)), ?_⟩
    -- `|G(c_i)|² = |G(z)|² e^{−2Re L}`
    have e' : R.Eqv (normSq (T.G (T.c i))) (normSq (T.G z) * R.exp (-(T.L i z).re + -(T.L i z).re)) := by
      refine R.eqv_trans ?_ (R.mul_respects (R.eqv_symm e) (R.eqv_refl _))
      refine R.eqv_trans ?_ (RE.eqv [normSq (T.G (T.c i)), R.exp ((T.L i z).re + (T.L i z).re),
        R.exp (-(T.L i z).re + -(T.L i z).re)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qr2)
      refine R.eqv_trans (RE.eqv [normSq (T.G (T.c i))] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qr2)
        (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans
          (R.exp_respects (RE.eqv [(T.L i z).re] (e1 := .add (.add (.var 0) (.var 0)) (.add (.neg (.var 0)) (.neg (.var 0))))
            (e2 := .const 0) fun v => by qr2)) R.exp_zero))))
    exact R.le_of_eqv_of_le e' (R.mul_le_mul_left' (hns _) (exp_two_le h2))
  intro i
  induction i with
  | zero => intro z hz; exact one 0 z hz
  | succ i ih =>
    intro z hz
    have hc4 : R.Le (norm (T.c (i + 1) + -T.c i)) (R.ofQ (mq 4 * T.R1)) := R.le_trans (T.hgeo i) (R.ofQ_le (q24 _ T.hR1))
    obtain ⟨u1, u2⟩ := ih _ hc4
    obtain ⟨o1, o2⟩ := one (i + 1) z hz
    have hE := fun (a b : R) => R.exp_nonneg (a + b)
    have esum : R.Eqv (R.exp (T.S a0 i + T.S a0 i) * R.exp (T.Φ (i + 1) (T.α a0 (i + 1)) + T.Φ (i + 1) (T.α a0 (i + 1))))
        (R.exp (T.S a0 (i + 1) + T.S a0 (i + 1))) :=
      R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [T.S a0 i, T.Φ (i + 1) (T.α a0 (i + 1))]
        (e1 := .add (.add (.var 0) (.var 0)) (.add (.var 1) (.var 1)))
        (e2 := .add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) fun v => by qr2))
    constructor
    · refine R.le_trans o1 (R.le_trans (R.mul_le_mul_nonneg u1 (hE _ _)) (R.le_of_eqv ?_))
      exact R.eqv_trans (RE.eqv [normSq (T.G (T.c 0)), R.exp (T.S a0 i + T.S a0 i),
        R.exp (T.Φ (i + 1) (T.α a0 (i + 1)) + T.Φ (i + 1) (T.α a0 (i + 1)))]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qr2)
        (R.mul_respects (R.eqv_refl _) esum)
    · refine R.le_trans u2 (R.le_trans (R.mul_le_mul_nonneg o2 (hE _ _)) (R.le_of_eqv ?_))
      exact R.eqv_trans (RE.eqv [normSq (T.G z), R.exp (T.Φ (i + 1) (T.α a0 (i + 1)) + T.Φ (i + 1) (T.α a0 (i + 1))),
        R.exp (T.S a0 i + T.S a0 i)]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 2) (.var 1))) fun v => by qr2)
        (R.mul_respects (R.eqv_refl _) esum)

end TChain

end Cx

end TDLean.Constructive
