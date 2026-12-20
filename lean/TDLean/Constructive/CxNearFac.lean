/-
  TDLean.Constructive.CxNearFac -- **W661a: `Cx.near_int` through a factor** (practical Turing constants, part 10: the Jensen
  route, step 4a).

  The polynomial model approximates `G = (s − 1)ζ(s)`, while the side integral is of `log |ζ|`. If `|G|² ≤ F |g|²` with
  `F ≤ e^{k_F}`, the pointwise bound of `Cx.near_pt` for `G` passes to `g` at the cost `½ k_F`:
  * **`Cx.near_pt_fac`**: `½ log |g|² ≥ Σ_{near} log(|σ − q_a| + ρ') + ½(k − k' − k_F)`;
  * **`Cx.near_int_fac`**: **`∫ₐᵇ log |g| ≥ −2B + ½(k − k' − k_F)(b − a)`**;
  * `R.integral_reM`: the integral does not depend on the uniform-continuity data (`M`, `ω`), so the bound may be proved on
    a wider interval of definition than the caller's;
  * `R.exp_neg_le_pow2`: `e^{−K} ≤ 2^{−K}`, and `R.pow2_le_exp`: `2^K ≤ e^K`, for the explicit constants.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNearInt
import TDLean.Constructive.CxLogScale
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- **The integral does not depend on the uniform-continuity data.** -/
theorem R.integral_reM {f : R → R} {M M' : Nat} {ω ω' : Nat → Nat} (hf : R.UCOn f M ω) (hf' : R.UCOn f M' ω')
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (ha' : Q.Le (Q.abs a) (mq M'))
    (hb' : Q.Le (Q.abs b) (mq M')) : R.Eqv (R.integral hf ha hb) (R.integral hf' ha' hb') :=
  R.integral_unique (R.integral_spec hf ha hb) (R.integral_spec hf' ha' hb')

/-- `2^K ≤ e^K`. -/
theorem R.pow2_le_exp (K : Nat) : R.Le (R.ofQ (mq (2 ^ K))) (R.exp (R.ofQ (mq K))) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_log _ (R.pb2 K)))) (R.exp_mono (R.log_pow2_le K))

/-- `e^{−K} ≤ 2^{−K}`. -/
theorem R.exp_neg_le_pow2 (K : Nat) : R.Le (R.exp (-R.ofQ (mq K))) (R.ofQ (invSucc (2 ^ K - 1))) := by
  have hP : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have he0 := R.exp_nonneg (-R.ofQ (mq K))
  have h1 : R.Le (R.ofQ 1) (R.exp (R.ofQ (mq K)) * R.ofQ (invSucc (2 ^ K - 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const (mq (2 ^ K))) (.const (invSucc (2 ^ K - 1))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
        simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast
        rw [Int.natCast_sub hP]; push_cast; iring))
      (R.mul_le_mul_nonneg (R.pow2_le_exp K) (R.ofQ_le (invSucc_nonneg _)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-R.ofQ (mq K))] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    fun v => by qr2)) (R.le_trans (R.mul_le_mul_left' he0 h1) (R.le_of_eqv ?_))
  refine R.eqv_trans (RE.eqv [R.exp (-R.ofQ (mq K)), R.exp (R.ofQ (mq K))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.const (invSucc (2 ^ K - 1)))))
    (e2 := .mul (.mul (.var 1) (.var 0)) (.const (invSucc (2 ^ K - 1)))) fun v => by qringc)
    (R.eqv_trans (R.mul_respects (R.exp_mul_exp_neg _) (R.eqv_refl _)) ?_)
  exact RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc (2 ^ K - 1)))) (e2 := .const (invSucc (2 ^ K - 1))) fun v => by
    qr2

namespace Cx

/-- `log |G|² ≤ k_F + log |g|²` from `|G|² ≤ F|g|²`, `F ≤ e^{k_F}`. -/
theorem logC_fac {G g : Cx} {cg cg' : Nat} {F kF : R} (hGl : R.Le (R.ofQ (invSucc cg)) (norm G))
    (hgl : R.Le (R.ofQ (invSucc cg')) (norm g)) (hGg : R.Le (normSq G) (F * normSq g)) (hF : R.Le F (R.exp kF)) :
    R.Le (R.logC (c2i cg) (normSq G)) (kF + R.logC (c2i cg') (normSq g)) := by
  have hpG := R.posBound_of_ge _ (normSq_low hGl)
  have hpg := R.posBound_of_ge _ (normSq_low hgl)
  have eG : R.Eqv (R.logC (c2i cg) (normSq G)) (R.log (normSq G) hpG) := R.log_respects _ _ (R.clamp_eqv (normSq_low hGl))
  have eg : R.Eqv (R.logC (c2i cg') (normSq g)) (R.log (normSq g) hpg) := R.log_respects _ _ (R.clamp_eqv (normSq_low hgl))
  have h1 : R.Le (normSq G) (R.exp (kF + R.log (normSq g) hpg)) :=
    R.le_trans hGg (R.le_trans (R.mul_le_mul_nonneg hF (normSq_nn g)) (R.le_of_eqv (R.eqv_symm
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_log _ hpg))))))
  have h2 := R.log_mono (R.expPosBound _) hpG h1
  refine R.le_of_eqv_of_le eG (R.le_trans h2 (R.le_of_eqv (R.eqv_trans (R.log_exp _) (R.add_respects (R.eqv_refl _)
    (R.eqv_symm eg)))))

/-- **`Cx.near_pt` through a factor**: with `|G|² ≤ F|g|²` and `F ≤ e^{k_F}`,
  `½ log |g|² ≥ Σ_{near} log(|σ − q_a| + ρ') + ½(k − k' − k_F)`. -/
theorem near_pt_fac {G g : Cx} {p roots near : List Cx} {κ ε x0 y σ ρ ρ' : Q} {cg cg' c N B : Nat} {W Kc ρB k k' F kF : R}
    (hp : Eqv (peval p (mpt x0 y σ)) (prodLin roots (mpt x0 y σ)))
    (hsub : ∀ a, a ∈ near → a ∈ roots) (hB : near.length ≤ B) (hκ0 : Q.Le 0 κ) (hκ1 : Q.Le κ 1)
    (hG : R.Le (norm (G + -(ofR (R.ofQ κ) * peval p (mpt x0 y σ)))) (R.ofQ ε))
    (hGl : R.Le (R.ofQ (invSucc cg)) (norm G)) (hε1 : R.Le (R.ofQ ε) (R.ofQ (invSucc cg)))
    (hpx : R.Le (normSq (prodLin near (mpt x0 y σ)) * Kc) (ρB * normSq (peval p (mpt x0 y σ))))
    (hKc0 : R.Le (R.ofQ 0) Kc) (hρB0 : R.Le (R.ofQ 0) ρB)
    (hW1 : R.Le (R.ofQ 1) W) (hW : ∀ b, b ∈ roots → R.Le (normSq (mpt x0 y σ + -b)) W)
    (hρ : R.Le (R.ofQ ρ * R.ofQ ρ * R.pw W roots.length)
      (R.ofQ (invSucc 1) * ((R.ofQ (invSucc cg) + -R.ofQ ε) * (R.ofQ (invSucc cg) + -R.ofQ ε))))
    (hρ0 : Q.Le 0 ρ) (hρ'0 : Q.Le 0 ρ') (hN : Q.Le (invSucc N) ρ') (h2 : Q.Le (ρ' + ρ') ρ) (hc : Q.Le (invSucc c) ρ')
    (hk : R.Le (R.exp k) (R.ofQ (κ * κ) * Kc * R.ofQ (invSucc 7) * R.pw (R.ofQ (invSucc 3)) B))
    (hk' : R.Le ρB (R.exp k'))
    (hgl : R.Le (R.ofQ (invSucc cg')) (norm g)) (hGg : R.Le (normSq G) (F * normSq g)) (hF : R.Le F (R.exp kF)) :
    R.Le (sumAbs c ρ' (near.map (qrd x0 N)) (R.ofQ σ) + R.ofQ qhalf * (k + -k' + -kF))
      (R.ofQ qhalf * R.logC (c2i cg') (normSq g)) := by
  have h := near_pt hp hsub hB hκ0 hκ1 hG hGl hε1 hpx hKc0 hρB0 hW1 hW hρ hρ0 hρ'0 hN h2 hc hk hk'
  have hl := logC_fac hGl hgl hGg hF
  have hq : Q.Le 0 qhalf := by unfold qhalf Q.Le; decide
  have h3 := R.add_le_add (R.le_trans h (R.mul_le_mul_left' (R.ofQ_le hq) hl)) (R.le_refl (-(R.ofQ qhalf * kF)))
  generalize sumAbs c ρ' (near.map (qrd x0 N)) (R.ofQ σ) = S at h3 ⊢
  generalize R.logC (c2i cg') (normSq g) = Lg at h3 ⊢
  refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv h3 ?_)
  · exact RE.eqv [S, k, k', kF] (e1 := .add (.var 0) (.mul (.const qhalf) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.var 3)))))
      (e2 := .add (.add (.var 0) (.mul (.const qhalf) (.add (.var 1) (.neg (.var 2))))) (.neg (.mul (.const qhalf) (.var 3))))
      fun v => by qringc
  · exact RE.eqv [kF, Lg] (e1 := .add (.mul (.const qhalf) (.add (.var 0) (.var 1))) (.neg (.mul (.const qhalf) (.var 0))))
      (e2 := .mul (.const qhalf) (.var 1)) fun v => by qringc

/-- **`Cx.near_int` through a factor**: `∫ₐᵇ log |g| ≥ −2B + ½(k − k' − k_F)(b − a)` when the model approximates `G`,
  `|G|² ≤ F|g|²` and `F ≤ e^{k_F}` on the segment. -/
theorem near_int_fac {g G : R → Cx} {cg cg' M : Nat} {ω : Nat → Nat} (hU : R.UCOn (logAbsU g cg') M ω) {a b : Q}
    (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    {p roots near : List Cx} {κ ε x0 y ρ ρ' : Q} {c N B : Nat} {W Kc ρB k k' F kF : R}
    (hp : ∀ x, Eqv (peval p x) (prodLin roots x)) (hsub : ∀ a, a ∈ near → a ∈ roots) (hB : near.length ≤ B)
    (hκ0 : Q.Le 0 κ) (hκ1 : Q.Le κ 1)
    (hG : ∀ σ : Q, Q.Le a σ → Q.Le σ b →
      R.Le (norm (G (R.ofQ σ) + -(ofR (R.ofQ κ) * peval p (mpt x0 y σ)))) (R.ofQ ε))
    (hGl : ∀ σ : Q, Q.Le a σ → Q.Le σ b → R.Le (R.ofQ (invSucc cg)) (norm (G (R.ofQ σ))))
    (hε1 : R.Le (R.ofQ ε) (R.ofQ (invSucc cg)))
    (hpx : ∀ σ : Q, Q.Le a σ → Q.Le σ b →
      R.Le (normSq (prodLin near (mpt x0 y σ)) * Kc) (ρB * normSq (peval p (mpt x0 y σ))))
    (hKc0 : R.Le (R.ofQ 0) Kc) (hρB0 : R.Le (R.ofQ 0) ρB)
    (hW1 : R.Le (R.ofQ 1) W) (hW : ∀ σ : Q, Q.Le a σ → Q.Le σ b → ∀ b', b' ∈ roots → R.Le (normSq (mpt x0 y σ + -b')) W)
    (hρ : R.Le (R.ofQ ρ * R.ofQ ρ * R.pw W roots.length)
      (R.ofQ (invSucc 1) * ((R.ofQ (invSucc cg) + -R.ofQ ε) * (R.ofQ (invSucc cg) + -R.ofQ ε))))
    (hρ0 : Q.Le 0 ρ) (hρ'0 : Q.Le 0 ρ') (hρ'1 : Q.Le ρ' 1) (hN : Q.Le (invSucc N) ρ') (h2 : Q.Le (ρ' + ρ') ρ)
    (hc : Q.Le (invSucc c) ρ') (hqM : ∀ a', a' ∈ near → Q.Le (Q.abs (qrd x0 N a')) (mq M))
    (hk : R.Le (R.exp k) (R.ofQ (κ * κ) * Kc * R.ofQ (invSucc 7) * R.pw (R.ofQ (invSucc 3)) B))
    (hk' : R.Le ρB (R.exp k'))
    (hgl : ∀ σ : Q, Q.Le a σ → Q.Le σ b → R.Le (R.ofQ (invSucc cg')) (norm (g (R.ofQ σ))))
    (hGg : ∀ σ : Q, Q.Le a σ → Q.Le σ b → R.Le (normSq (G (R.ofQ σ))) (F * normSq (g (R.ofQ σ))))
    (hF : R.Le F (R.exp kF)) :
    R.Le (-R.ofQ (mq (2 * B)) + (R.ofQ qhalf * (k + -k' + -kF)) * R.ofQ (b + -a)) (R.integral hU ha hb) := by
  have hqs : ∀ q, q ∈ near.map (qrd x0 N) → Q.Le (Q.abs q) (mq M) := fun q hq => by
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hq; exact hqM a' ha'
  obtain ⟨ωS, hS⟩ := sumAbs_ucOn c M hρ'0 hρ'1 (near.map (qrd x0 N)) hqs
  have hCu := R.ucOn_constR (R.ofQ qhalf * (k + -k' + -kF)) M
  have hF' := R.ucOn_add hS hCu
  have hmono := R.integral_mono' hF' hU ha hb hab fun σ s1 s2 =>
    near_pt_fac (hp _) hsub hB hκ0 hκ1 (hG σ s1 s2) (hGl σ s1 s2) hε1 (hpx σ s1 s2) hKc0 hρB0 hW1 (hW σ s1 s2) hρ hρ0 hρ'0
      hN h2 hc hk hk' (hgl σ s1 s2) (hGg σ s1 s2) hF
  refine R.le_trans ?_ hmono
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.integral_add_fn hS hCu hF' ha hb))
  have hS2 := int_sumAbs_ge hab ha hb hc hρ'1 (near.map (qrd x0 N)) hqs hS
  have hlen : (near.map (qrd x0 N)).length ≤ B := by rw [List.length_map]; exact hB
  refine R.add_le_add (R.le_trans (R.neg_le_neg (R.ofQ_le (mq_le_mq_q (by omega)))) hS2) ?_
  exact R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.integral_constR _ hab ha hb)
    (R.mul_respects (R.eqv_refl _) (qsubR b a))))

end Cx

end TDLean.Constructive
