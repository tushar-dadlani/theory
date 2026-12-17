/-
  TDLean.Constructive.CxNearInt -- **W660: the integral of `log |g|` along a segment, from a polynomial model and its near
  roots** (practical Turing constants, part 9: the Jensen route, step 3).

  Generic: no `ζ` here. If `g` is `ε`-close to `κ p` on a horizontal segment of the model's coordinates, `|g| ≥ c_L` there
  and `ε ≤ c_L/4`, then `log |g| ≥ log |κ p| − O(1)`, `log |p|²` is bounded below by the near roots (`Cx.near_log_ge`, W659),
  and each near root contributes `∫ log(|σ − q| + ρ) ≥ −2` (`Cx.int_lnAbs_ge`, W658), however close it lies to the segment.
  * `Cx.sumAbs`, **`Cx.int_sumAbs_ge`**: `∫ Σ_{q ∈ qs} log(|σ − q| + ρ) ≥ −2|qs|`;
  * **`Cx.prod_sep`**: `|Π_L (u − b)|² ≤ |u − a|² W^{|L|}` for `a ∈ L` when every `|u − b|² ≤ W`, `W ≥ 1` -- so a lower
    bound for `|p(u)|` separates `u` from every root, quantitatively, with no derivative bound.
  * `Cx.kp_bounds`: `|κp|² ≤ 8|g|²` and `½(c_g − ε)² ≤ |κp|²` (`ℓ¹` norm, `‖g − κp‖ ≤ ε ≤ c_g ≤ ‖g‖`);
    `Cx.root_sep_low`: hence `ρ² ≤ |u − a|²` for every root once `ρ² W^n ≤ ½(c_g − ε)²`;
  * `Cx.Ysq_le`: `(|σ − q_a| + ρ')² ≤ 4|u − a|²`, `q_a` the rational reading of `x₀ + Re a`; `Cx.exp_sumAbs_sq`: over the
    near roots, `(exp Σ log(|σ − q_a| + ρ'))² ≤ 4^{|near|} |Π_{near}(u − a)|²`;
  * **`Cx.near_pt`**: pointwise, `½ log |g|² ≥ Σ_{near} log(|σ − q_a| + ρ') + ½(k − k')`;
  * **`Cx.near_int`**: **`∫ₐᵇ log |g| ≥ −2B + ½(k − k')(b − a)`**. The only size that the lower bound `c_g` of `|g|`
    still controls is the clamp `ρ'` (and the precision `ε ≤ c_g`); the constant does not see it.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNearFar
import TDLean.Constructive.CxLogIntBd
import TDLean.Constructive.CxSideLog
import TDLean.Constructive.CxFE1
import TDLean.Constructive.CxZetaBelow
import TDLean.Constructive.CxKnDesc
import TDLean.Constructive.CxFTA
import TDLean.Constructive.CxRDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## A finite sum of log-integrands -/

/-- `Σ_{q ∈ qs} log(|x − q| + ρ)`, clamped. -/
def sumAbs (c : Nat) (ρ : Q) : List Q → R → R
  | [], _ => R.ofQ 0
  | q :: qs, x => lnAbs c q ρ x + sumAbs c ρ qs x

theorem lnAbs_ucOn (c M : Nat) {q ρ : Q} (hq : Q.Le (Q.abs q) (mq M)) (hρ0 : Q.Le 0 ρ) (hρ1 : Q.Le ρ 1) :
    R.UCOn (lnAbs c q ρ) M (fun k => lipC c (2 * M + 1) * (k + 1)) :=
  R.ucOn_logC_comp (K := fun x => R.abs (x + -R.ofQ q) + R.ofQ ρ) c M (2 * M + 1)
    (fun x y => R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [R.abs (x + -R.ofQ q), R.abs (y + -R.ofQ q)]
      (e1 := .add (.add (.var 0) (.const ρ)) (.neg (.add (.var 1) (.const ρ)))) (e2 := .add (.var 0) (.neg (.var 1)))
      fun v => by qringc))) (R.le_trans (R.abs_abs_sub _ _) (lip_subR q x y)))
    (fun x hx => by
      have h0 : R.Le (R.ofQ 0) (R.abs (x + -R.ofQ q) + R.ofQ ρ) :=
        R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by
          simp only [RE.ev]; decide)) (R.add_le_add (R.abs_nonneg _) (R.ofQ_le hρ0))
      refine R.le_of_eqv_of_le (R.abs_of_nonneg h0) (R.le_trans (R.add_le_add (R.le_trans (R.abs_add_le _ _)
        (R.add_le_add hx (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.abs_ofQ_le hq)))) (R.ofQ_le hρ1)) (R.le_of_eqv ?_))
      exact RE.eqv [] (e1 := .add (.add (.const (mq M)) (.const (mq M))) (.const 1)) (e2 := .const (mq (2 * M + 1)))
        fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, q1n, q1d]; push_cast; iring)

theorem sumAbs_ucOn (c M : Nat) {ρ : Q} (hρ0 : Q.Le 0 ρ) (hρ1 : Q.Le ρ 1) :
    ∀ qs : List Q, (∀ q, q ∈ qs → Q.Le (Q.abs q) (mq M)) → ∃ ω, R.UCOn (sumAbs c ρ qs) M ω
  | [], _ => ⟨_, R.ucOn_constR (R.ofQ 0) M⟩
  | q :: qs, h => by
    obtain ⟨ω, hω⟩ := sumAbs_ucOn c M hρ0 hρ1 qs fun q' hq' => h q' (List.mem_cons_of_mem q hq')
    exact ⟨_, R.ucOn_add (lnAbs_ucOn c M (h q (List.mem_cons_self ..)) hρ0 hρ1) hω⟩

/-- **`∫ₐᵇ Σ_{q ∈ qs} log(|σ − q| + ρ) ≥ −2|qs|`.** -/
theorem int_sumAbs_ge {c M : Nat} {ρ a b : Q} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (hρ : Q.Le (invSucc c) ρ) (hρ1 : Q.Le ρ 1) :
    ∀ (qs : List Q), (∀ q, q ∈ qs → Q.Le (Q.abs q) (mq M)) → ∀ {ω : Nat → Nat} (hU : R.UCOn (sumAbs c ρ qs) M ω),
      R.Le (-R.ofQ (mq (2 * qs.length))) (R.integral hU ha hb)
  | [], _, ω, hU => by
    have e := R.integral_unique (R.integral_spec hU ha hb) (R.integral_spec (R.ucOn_constR (R.ofQ 0) M) ha hb)
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.eqv_trans e (R.eqv_trans (R.integral_constR (R.ofQ 0) hab ha hb)
      (RE.eqv [] (e1 := .mul (.const 0) (.add (.const b) (.neg (.const a)))) (e2 := .const 0) fun v => by qringc))))
    exact R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (mq (2 * 0)))) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide)
  | q :: qs, h, ω, hU => by
    have hρ0 : Q.Le 0 ρ := Q.le_trans (invSucc_nonneg c) hρ
    have hq := h q (List.mem_cons_self ..)
    have hqs : ∀ q', q' ∈ qs → Q.Le (Q.abs q') (mq M) := fun q' hq' => h q' (List.mem_cons_of_mem q hq')
    obtain ⟨ω', hω'⟩ := sumAbs_ucOn c M hρ0 hρ1 qs hqs
    have hl := lnAbs_ucOn c M hq hρ0 hρ1
    have e := R.integral_add_fn hl hω' hU ha hb
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm e)
    refine R.le_trans ?_ (R.add_le_add (int_lnAbs_ge hl hab ha hb hq hρ hρ1) (int_sumAbs_ge hab ha hb hρ hρ1 qs hqs hω'))
    refine R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (mq (2 * (qs.length + 1)))))
      (e2 := .add (.const (-2)) (.neg (.const (mq (2 * qs.length))))) fun v => ?_)
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mq, ofInt,
      show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring

/-! ## Separation from the roots by a lower bound -/

theorem prodLin_le {u : Cx} {W : R} (hW : R.Le (R.ofQ 0) W) :
    ∀ L : List Cx, (∀ b, b ∈ L → R.Le (normSq (u + -b)) W) → R.Le (normSq (prodLin L u)) (R.pw W L.length)
  | [], _ => R.le_of_eqv normSq_one
  | b :: L, h => R.le_of_eqv_of_le (normSq_mul _ _) (R.le_of_le_of_eqv
      (rmul_le2 (h b (List.mem_cons_self ..)) (prodLin_le hW L fun b' hb' => h b' (List.mem_cons_of_mem b hb'))
        hW (normSq_nn _)) (R.mul_comm _ _))

theorem pw_le_succ {W : R} (hW1 : R.Le (R.ofQ 1) W) (n : Nat) : R.Le (R.pw W n) (R.pw W n * W) :=
  R.le_trans (R.le_of_eqv (RE.eqv [R.pw W n] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qringc))
    (R.mul_le_mul_left' (R.pw_nonneg (R.le_trans (R.ofQ_le (by decide)) hW1) n) hW1)

/-- **Separation by a lower bound**: `|Π_L (u − b)|² ≤ |u − a|² W^{|L|}` for every `a ∈ L`. -/
theorem prod_sep {u : Cx} {W : R} (hW1 : R.Le (R.ofQ 1) W) :
    ∀ L : List Cx, (∀ b, b ∈ L → R.Le (normSq (u + -b)) W) → ∀ a, a ∈ L →
      R.Le (normSq (prodLin L u)) (normSq (u + -a) * R.pw W L.length)
  | [], _, _, ha => absurd ha List.not_mem_nil
  | b :: L, h, a, ha => by
    have hW : R.Le (R.ofQ 0) W := R.le_trans (R.ofQ_le (by decide)) hW1
    have hL : ∀ b', b' ∈ L → R.Le (normSq (u + -b')) W := fun b' hb' => h b' (List.mem_cons_of_mem b hb')
    refine R.le_of_eqv_of_le (normSq_mul _ _) ?_
    rcases List.mem_cons.1 ha with e | hmem
    · subst e
      exact R.mul_le_mul_left' (normSq_nn _) (R.le_trans (prodLin_le hW L hL) (pw_le_succ hW1 L.length))
    · have ih := prod_sep hW1 L hL a hmem
      refine R.le_trans (rmul_le2 (h b (List.mem_cons_self ..)) ih hW (normSq_nn _)) (R.le_of_eqv ?_)
      exact RE.eqv [W, normSq (u + -a), R.pw W L.length] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.var 1) (.mul (.var 2) (.var 0))) fun v => by qringc

/-! ## `g` against its model `P = κ p` -/

/-- **`|P|² ≤ 8|G|²` and `½(c_g − ε)² ≤ |P|²`** when `‖G − P‖ ≤ ε ≤ c_g ≤ ‖G‖` (`‖·‖` the `ℓ¹` norm). -/
theorem kp_bounds {G P : Cx} {ε cg : R} (hG : R.Le (norm (G + -P)) ε) (hGl : R.Le cg (norm G)) (hε1 : R.Le ε cg) :
    R.Le (normSq P) (R.ofQ (mq 8) * normSq G) ∧
      R.Le (R.ofQ (invSucc 1) * ((cg + -ε) * (cg + -ε))) (normSq P) := by
  have h1 : R.Le (norm P) (norm G + ε) := le_add_sub hG
  have h2 : R.Le (norm G) (norm P + ε) := le_add_sub (R.le_of_eqv_of_le (norm_sub_comm P G) hG)
  have hnG := norm_nonneg G
  have hP2 : R.Le (norm P) (norm G + norm G) := R.le_trans h1 (R.add_le_add (R.le_refl _) (R.le_trans hε1 hGl))
  refine ⟨?_, ?_⟩
  · refine R.le_trans (normSq_le_norm_sq P) (R.le_trans (rmul_le2 hP2 hP2 (R.add_nn hnG hnG) (norm_nonneg P)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm G] (e1 := .mul (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0)))
      (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.var 0))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) (norm_sq_le_two G)) (R.le_of_eqv ?_)
    exact RE.eqv [normSq G] (e1 := .mul (.const (mq 4)) (.mul (.const (mq 2)) (.var 0))) (e2 := .mul (.const (mq 8)) (.var 0))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring
  · have h3 : R.Le (cg + -ε) (norm P) := R.le_trans (R.add_le_add hGl (R.le_refl _)) (R.le_of_le_of_eqv
      (R.add_le_add h2 (R.le_refl _)) (RE.eqv [norm P, ε] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
        (e2 := .var 0) fun v => by qringc))
    have h30 : R.Le (R.ofQ 0) (cg + -ε) := R.le_trans (R.le_of_eqv (RE.eqv [ε] (e1 := .const 0)
      (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qringc)) (R.add_le_add hε1 (R.le_refl _))
    have h4 := R.le_trans (rmul_le2 h3 h3 (norm_nonneg P) h30) (norm_sq_le_two P)
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h4) (R.le_of_eqv ?_)
    exact RE.eqv [normSq P] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .var 0)
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring

/-- **Separation**: a lower bound `m ≤ |p(u)|²` and `|u − b|² ≤ W` for every root give `ρ² ≤ |u − a|²` for every root
  `a`, once `ρ² W^n ≤ m`. -/
theorem root_sep_low {u : Cx} {roots : List Cx} {W : R} {m ρ2 : R} (hW1 : R.Le (R.ofQ 1) W)
    (hW : ∀ b, b ∈ roots → R.Le (normSq (u + -b)) W) (hm : R.Le m (normSq (prodLin roots u)))
    (hρ : R.Le (ρ2 * R.pw W roots.length) m) {a : Cx} (ha : a ∈ roots) : R.Le ρ2 (normSq (u + -a)) := by
  have hW0 : R.Le (R.ofQ 0) W := R.le_trans (R.ofQ_le (by decide)) hW1
  have hP1 : R.Le (R.ofQ (invSucc 0)) (R.pw W roots.length) :=
    R.le_trans (R.ofQ_le (invSucc_le_one 0)) (R.pw_mono_exp hW1 0 roots.length |> fun k => R.le_of_eqv_of_le
      (show R.Eqv (R.ofQ 1) (R.pw W 0) from R.eqv_refl _) (R.le_of_le_of_eqv k (by rw [Nat.zero_add]; exact R.eqv_refl _)))
  have hpb := R.posBound_of_ge 0 hP1
  have k := R.le_trans (R.le_trans hρ hm) (prod_sep hW1 roots hW a ha)
  refine R.le_trans (le_mul_inv hpb k) (R.le_of_eqv ?_)
  exact R.eqv_trans (R.mul_assoc _ _ _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_inv _ hpb))
    (RE.eqv [normSq (u + -a)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc))

/-! ## Each near factor against its log-integrand -/

/-- The model coordinate of the point `σ + i·(T₀ + y)`, centre `x₀ + iT₀`: `u = (σ − x₀) + iy`. -/
abbrev mpt (x0 y σ : Q) : Cx := ⟨R.ofQ σ + -R.ofQ x0, R.ofQ y⟩

/-- The rational reading of the real part `x₀ + Re a` of a root. -/
abbrev qrd (x0 : Q) (N : Nat) (a : Cx) : Q := x0 + a.re.seq N

theorem re_sq_le_ns (u : Cx) : R.Le (u.re * u.re) (normSq u) :=
  R.le_trans (R.le_of_eqv (RE.eqv [u.re * u.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))

theorem abs_seq_le' (x : R) (N : Nat) : R.Le (R.abs (x + -R.ofQ (x.seq N))) (R.ofQ (invSucc N)) :=
  R.abs_le_of_both (R.le_trans (R.add_le_add (R.upper_seq x N) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.add (.const (x.seq N)) (.const (invSucc N))) (.neg (.const (x.seq N)))) (e2 := .const (invSucc N))
    fun v => by qringc)))
    (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const (x.seq N)))))
      (e2 := .add (.add (.const (x.seq N)) (.neg (.var 0))) (.const 0)) fun v => by qringc))
      (R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.lower_seq x N))) (R.le_refl _))
        (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (x.seq N)) (.neg (.add (.const (x.seq N)) (.neg (.const (invSucc N))))))
          (.const 0)) (e2 := .const (invSucc N)) fun v => by qringc))))

/-- `(A + B)² ≤ 2A² + 2B²`. -/
theorem sq_add_le (A B : R) : R.Le ((A + B) * (A + B)) (R.ofQ (mq 2) * (A * A) + R.ofQ (mq 2) * (B * B)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [A, B] (e1 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
    (e2 := .add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.const 0)) fun v => by qringc))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_self_nonneg (A + -B))) (R.le_of_eqv (RE.eqv [A, B]
      (e1 := .add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))))
      (e2 := .add (.mul (.const (mq 2)) (.mul (.var 0) (.var 0))) (.mul (.const (mq 2)) (.mul (.var 1) (.var 1))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt]; push_cast; iring)))

/-- **A near factor dominates its log-integrand**: with `Y = |σ − q_a| + ρ'`, `q_a` the reading of `x₀ + Re a`,
  `Y² ≤ 4|u − a|²` once `ρ² ≤ |u − a|²`, `1/(N+1) ≤ ρ'` and `2ρ' ≤ ρ`. -/
theorem Ysq_le {x0 y σ ρ ρ' : Q} {N : Nat} {a : Cx} (hρ0 : Q.Le 0 ρ) (hρ'0 : Q.Le 0 ρ') (hN : Q.Le (invSucc N) ρ')
    (h2 : Q.Le (ρ' + ρ') ρ) (hρ : R.Le (R.ofQ ρ * R.ofQ ρ) (normSq (mpt x0 y σ + -a))) :
    R.Le ((R.abs (R.ofQ σ + -R.ofQ (qrd x0 N a)) + R.ofQ ρ') * (R.abs (R.ofQ σ + -R.ofQ (qrd x0 N a)) + R.ofQ ρ'))
      (R.ofQ (mq 4) * normSq (mpt x0 y σ + -a)) := by
  have hre : R.Eqv (mpt x0 y σ + -a).re (R.ofQ σ + -R.ofQ x0 + -a.re) := R.eqv_refl _
  let re := (mpt x0 y σ + -a).re
  have e1 : R.Eqv (R.ofQ σ + -R.ofQ (qrd x0 N a)) (re + (a.re + -R.ofQ (a.re.seq N))) :=
    R.eqv_trans (RE.eqv [a.re] (e1 := .add (.const σ) (.neg (.const (x0 + a.re.seq N))))
      (e2 := .add (.add (.add (.const σ) (.neg (.const x0))) (.neg (.var 0))) (.add (.var 0) (.neg (.const (a.re.seq N)))))
      fun v => by qringc) (R.add_respects (R.eqv_symm hre) (R.eqv_refl _))
  have hb : R.Le (R.abs (R.ofQ σ + -R.ofQ (qrd x0 N a)) + R.ofQ ρ') (R.abs re + R.ofQ ρ) := by
    refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_respects e1) (R.le_trans (R.abs_add_le _ _)
      (R.add_le_add (R.le_refl _) (abs_seq_le' a.re N)))) (R.le_refl _)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs re] (e1 := .add (.add (.var 0) (.const (invSucc N))) (.const ρ'))
      (e2 := .add (.var 0) (.add (.const (invSucc N)) (.const ρ'))) fun v => by qringc)) (R.add_le_add (R.le_refl _) ?_)
    exact R.le_trans (R.le_of_eqv (R.ofQ_add)) (R.ofQ_le (Q.le_trans (Q.add_le_add hN (Q.le_refl _)) h2))
  have hY0 : R.Le (R.ofQ 0) (R.abs (R.ofQ σ + -R.ofQ (qrd x0 N a)) + R.ofQ ρ') :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by
      simp only [RE.ev]; decide)) (R.add_le_add (R.abs_nonneg _) (R.ofQ_le hρ'0))
  have hns := re_sq_le_ns (mpt x0 y σ + -a)
  have hre2 : R.Le (R.abs re * R.abs re) (normSq (mpt x0 y σ + -a)) := by
    exact R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv re re)) (R.abs_of_nonneg (R.mul_self_nonneg re))) hns
  refine R.le_trans (rmul_le2 hb hb (R.add_nn (R.abs_nonneg _) (R.ofQ_le hρ0)) hY0) (R.le_trans (sq_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (by decide)) hre2) (R.mul_le_mul_left' (R.ofQ_le (by decide)) hρ))
    (R.le_of_eqv ?_)
  exact RE.eqv [normSq (mpt x0 y σ + -a)] (e1 := .add (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 0)))
    (e2 := .mul (.const (mq 4)) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring

/-! ## The product of the near factors, through `exp` -/

theorem logC_ge_clamp {c : Nat} {ρ' : Q} (hc : Q.Le (invSucc c) ρ') (t : R) :
    R.Le (R.ofQ (invSucc c)) (R.abs t + R.ofQ ρ') :=
  R.le_trans (R.ofQ_le hc) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ρ') (e2 := .add (.const 0) (.const ρ'))
    fun v => by qringc)) (R.add_le_add (R.abs_nonneg _) (R.le_refl _)))

/-- **`(exp Σ log Y_a)² ≤ 4^{|L|} |Π_L (u − a)|²`** from `Y_a² ≤ 4|u − a|²`. -/
theorem exp_sumAbs_sq {x0 y σ ρ' : Q} {N c : Nat} (hc : Q.Le (invSucc c) ρ') : ∀ L : List Cx,
    (∀ a, a ∈ L → R.Le ((R.abs (R.ofQ σ + -R.ofQ (qrd x0 N a)) + R.ofQ ρ') * (R.abs (R.ofQ σ + -R.ofQ (qrd x0 N a)) + R.ofQ ρ'))
      (R.ofQ (mq 4) * normSq (mpt x0 y σ + -a))) →
    R.Le (R.exp (sumAbs c ρ' (L.map (qrd x0 N)) (R.ofQ σ)) * R.exp (sumAbs c ρ' (L.map (qrd x0 N)) (R.ofQ σ)))
      (R.pw (R.ofQ (mq 4)) L.length * normSq (prodLin L (mpt x0 y σ)))
  | [], _ => R.le_of_eqv (R.eqv_trans (R.mul_respects R.exp_zero R.exp_zero) (R.eqv_symm (R.eqv_trans
      (R.mul_respects (R.eqv_refl _) normSq_one) (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .mul (.const 1) (.const 1))
        fun _ => Q.eqv_refl _))))
  | a :: L, h => by
    have ih := exp_sumAbs_sq hc L fun b hb => h b (List.mem_cons_of_mem a hb)
    have hY := h a (List.mem_cons_self ..)
    have eY := exp_logC (logC_ge_clamp hc (R.ofQ σ + -R.ofQ (qrd x0 N a)))
    show R.Le (R.exp (R.logC c (R.abs (R.ofQ σ + -R.ofQ (qrd x0 N a)) + R.ofQ ρ') + sumAbs c ρ' (L.map (qrd x0 N)) (R.ofQ σ)) *
        R.exp (R.logC c (R.abs (R.ofQ σ + -R.ofQ (qrd x0 N a)) + R.ofQ ρ') + sumAbs c ρ' (L.map (qrd x0 N)) (R.ofQ σ)))
      (R.pw (R.ofQ (mq 4)) L.length * R.ofQ (mq 4) * normSq ((mpt x0 y σ + -a) * prodLin L (mpt x0 y σ)))
    generalize sumAbs c ρ' (L.map (qrd x0 N)) (R.ofQ σ) = S at ih ⊢
    generalize R.abs (R.ofQ σ + -R.ofQ (qrd x0 N a)) + R.ofQ ρ' = Y at hY eY ⊢
    have e1 : R.Eqv (R.exp (R.logC c Y + S) * R.exp (R.logC c Y + S)) ((Y * Y) * (R.exp S * R.exp S)) :=
      R.eqv_trans (R.mul_respects (R.exp_add _ _) (R.exp_add _ _)) (R.eqv_trans (RE.eqv [R.exp (R.logC c Y), R.exp S]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        fun v => by qringc) (R.mul_respects (R.mul_respects eY eY) (R.eqv_refl _)))
    refine R.le_of_eqv_of_le e1 (R.le_trans (rmul_le2 hY ih (R.mul_nonneg (R.ofQ_le (by decide)) (normSq_nn _))
      (R.mul_self_nonneg _)) (R.le_of_eqv ?_))
    refine R.eqv_trans (RE.eqv [R.pw (R.ofQ (mq 4)) L.length, normSq (mpt x0 y σ + -a), normSq (prodLin L (mpt x0 y σ))]
      (e1 := .mul (.mul (.const (mq 4)) (.var 1)) (.mul (.var 0) (.var 2)))
      (e2 := .mul (.mul (.var 0) (.const (mq 4))) (.mul (.var 1) (.var 2))) fun v => by qringc)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (normSq_mul _ _)))

theorem pw4_inv : ∀ n : Nat, R.Eqv (R.pw (R.ofQ (mq 4)) n * R.pw (R.ofQ (invSucc 3)) n) (R.ofQ 1)
  | 0 => RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun _ => by simp only [RE.ev]; decide
  | n + 1 => R.eqv_trans (RE.eqv [R.pw (R.ofQ (mq 4)) n, R.pw (R.ofQ (invSucc 3)) n]
      (e1 := .mul (.mul (.var 0) (.const (mq 4))) (.mul (.var 1) (.const (invSucc 3))))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (mq 4)) (.const (invSucc 3)))) fun v => by qringc)
      (R.eqv_trans (R.mul_respects (pw4_inv n) (RE.eqv [] (e1 := .mul (.const (mq 4)) (.const (invSucc 3))) (e2 := .const 1)
        fun _ => by simp only [RE.ev]; decide)) (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1)
          fun _ => by simp only [RE.ev]; decide))

theorem pw4_le {n B : Nat} (h : n ≤ B) : R.Le (R.pw (R.ofQ (mq 4)) n * R.pw (R.ofQ (invSucc 3)) B) (R.ofQ 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, B = n + d := ⟨B - n, by omega⟩
  exact R.le_trans (R.mul_le_mul_left' (R.pw_nonneg (R.ofQ_le (by decide)) n)
    (R.pw_anti (R.ofQ_le (invSucc_nonneg 3)) (R.ofQ_le (invSucc_le_one 3)) n d)) (R.le_of_eqv (pw4_inv n))

/-! ## The pointwise inequality -/

/-- **`½ log |g|² ≥ Σ_{near} log(|σ − q_a| + ρ') + ½(k − k')`** at a point `σ` of the segment, from the model
  `‖g − κp‖ ≤ ε ≤ c_g ≤ ‖g‖`, the near/far bound `|Π_{near}|² K ≤ ρ_B |p|²` (`Cx.poly_pt_exact`), a bound `W` for every
  `|u − b|²` (separation) and `e^k ≤ κ² K/8 · 4^{−B}`, `ρ_B ≤ e^{k'}`. -/
theorem near_pt {G : Cx} {p roots near : List Cx} {κ ε x0 y σ ρ ρ' : Q} {cg c N B : Nat} {W Kc ρB k k' : R}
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
    (hk' : R.Le ρB (R.exp k')) :
    R.Le (sumAbs c ρ' (near.map (qrd x0 N)) (R.ofQ σ) + R.ofQ qhalf * (k + -k'))
      (R.ofQ qhalf * R.logC (c2i cg) (normSq G)) := by
  obtain ⟨ha8, hm⟩ := kp_bounds hG hGl hε1
  have eP := normSq_ofR_mul (R.ofQ κ) (peval p (mpt x0 y σ))
  have hκ2 : R.Le (R.ofQ κ * R.ofQ κ) (R.ofQ 1) := R.le_trans (rmul_le2 (R.ofQ_le hκ1) (R.ofQ_le hκ1) (R.ofQ_le (by decide))
    (R.ofQ_le hκ0)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun _ => by
      simp only [RE.ev]; decide))
  have hmP : R.Le (R.ofQ (invSucc 1) * ((R.ofQ (invSucc cg) + -R.ofQ ε) * (R.ofQ (invSucc cg) + -R.ofQ ε)))
      (normSq (prodLin roots (mpt x0 y σ))) :=
    R.le_trans hm (R.le_of_eqv_of_le eP (R.le_trans (R.mul_le_mul_nonneg hκ2 (normSq_nn _))
      (R.le_of_eqv (R.eqv_trans (RE.eqv [normSq (peval p (mpt x0 y σ))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
        fun v => by qringc) (normSq_respects hp)))))
  have hY : ∀ a, a ∈ near → R.Le ((R.abs (R.ofQ σ + -R.ofQ (qrd x0 N a)) + R.ofQ ρ') *
      (R.abs (R.ofQ σ + -R.ofQ (qrd x0 N a)) + R.ofQ ρ')) (R.ofQ (mq 4) * normSq (mpt x0 y σ + -a)) := fun a ha =>
    Ysq_le hρ0 hρ'0 hN h2 (root_sep_low hW1 hW hmP hρ (hsub a ha))
  have hE := exp_sumAbs_sq (y := y) hc near hY
  generalize sumAbs c ρ' (near.map (qrd x0 N)) (R.ofQ σ) = S at hE ⊢
  have hpbG := R.posBound_of_ge _ (normSq_low hGl)
  -- the chain `e^{2S} e^k ≤ e^{k'} |g|²`
  have hnear0 : R.Le (R.ofQ 0) (R.pw (R.ofQ (mq 4)) near.length * normSq (prodLin near (mpt x0 y σ))) :=
    R.mul_nonneg (R.pw_nonneg (R.ofQ_le (by decide)) _) (normSq_nn _)
  have c1 := rmul_le2 hE hk hnear0 (R.exp_nonneg _)
  have e2 : R.Eqv ((R.pw (R.ofQ (mq 4)) near.length * normSq (prodLin near (mpt x0 y σ))) *
      (R.ofQ (κ * κ) * Kc * R.ofQ (invSucc 7) * R.pw (R.ofQ (invSucc 3)) B))
      ((R.pw (R.ofQ (mq 4)) near.length * R.pw (R.ofQ (invSucc 3)) B) *
        ((normSq (prodLin near (mpt x0 y σ)) * Kc) * (R.ofQ (κ * κ) * R.ofQ (invSucc 7)))) :=
    RE.eqv [R.pw (R.ofQ (mq 4)) near.length, normSq (prodLin near (mpt x0 y σ)), Kc, R.pw (R.ofQ (invSucc 3)) B]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.mul (.const (κ * κ)) (.var 2)) (.const (invSucc 7))) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 3)) (.mul (.mul (.var 1) (.var 2)) (.mul (.const (κ * κ)) (.const (invSucc 7)))))
      fun v => by qringc
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (κ * κ) * R.ofQ (invSucc 7)) :=
    R.mul_nonneg (R.ofQ_le (Q.mul_nonneg hκ0 hκ0)) (R.ofQ_le (invSucc_nonneg 7))
  have c3 := rmul_le2 (pw4_le hB) (R.mul_le_mul_nonneg hpx hc0) (R.ofQ_le (by decide))
    (R.mul_nonneg (R.mul_nonneg (normSq_nn _) hKc0) hc0)
  have e4 : R.Eqv (R.ofQ 1 * ((ρB * normSq (peval p (mpt x0 y σ))) * (R.ofQ (κ * κ) * R.ofQ (invSucc 7))))
      (ρB * ((R.ofQ κ * R.ofQ κ * normSq (peval p (mpt x0 y σ))) * R.ofQ (invSucc 7))) :=
    RE.eqv [ρB, normSq (peval p (mpt x0 y σ))]
      (e1 := .mul (.const 1) (.mul (.mul (.var 0) (.var 1)) (.mul (.const (κ * κ)) (.const (invSucc 7)))))
      (e2 := .mul (.var 0) (.mul (.mul (.mul (.const κ) (.const κ)) (.var 1)) (.const (invSucc 7)))) fun v => by qringc
  have h5 : R.Le (normSq (ofR (R.ofQ κ) * peval p (mpt x0 y σ)) * R.ofQ (invSucc 7)) (normSq G) :=
    R.le_trans (R.mul_le_mul_nonneg ha8 (R.ofQ_le (invSucc_nonneg 7))) (R.le_of_eqv (RE.eqv [normSq G]
      (e1 := .mul (.mul (.const (mq 8)) (.var 0)) (.const (invSucc 7))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring))
  have c4 : R.Le (ρB * ((R.ofQ κ * R.ofQ κ * normSq (peval p (mpt x0 y σ))) * R.ofQ (invSucc 7))) (ρB * normSq G) :=
    R.mul_le_mul_left' hρB0 (R.le_of_eqv_of_le (R.mul_respects (R.eqv_symm eP) (R.eqv_refl _)) h5)
  have c5 : R.Le (ρB * normSq G) (R.exp k' * normSq G) := R.mul_le_mul_nonneg hk' (normSq_nn G)
  have tot : R.Le ((R.exp S * R.exp S) * R.exp k) (R.exp k' * normSq G) :=
    R.le_trans c1 (R.le_of_eqv_of_le e2 (R.le_trans c3 (R.le_of_eqv_of_le e4 (R.le_trans c4 c5))))
  have lg := log_ge_of_exp hpbG (R.le_of_eqv_of_le (R.mul_respects (R.exp_add S S) (R.eqv_refl _)) tot)
  have eL : R.Eqv (R.logC (c2i cg) (normSq G)) (R.log (normSq G) hpbG) := R.log_respects _ _ (R.clamp_eqv (normSq_low hGl))
  refine R.le_of_eqv_of_le (RE.eqv [S, k, k'] (e1 := .add (.var 0) (.mul (.const qhalf) (.add (.var 1) (.neg (.var 2)))))
    (e2 := .mul (.const qhalf) (.add (.add (.add (.var 0) (.var 0)) (.var 1)) (.neg (.var 2)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring)
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold qhalf Q.Le; decide)) lg) (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm eL))))

/-! ## The integral -/

/-- **`∫ₐᵇ log |g| ≥ −2B + ½(k − k')(b − a)`** along a horizontal segment `σ ↦ σ + i(T₀ + y)` of the model's
  coordinates (centre `x₀ + iT₀`), when `g` is `ε`-close to `κ p` there, `‖g‖ ≥ 1/(c_g+1) ≥ ε`, `p = Π_{roots}(u − b)`,
  the near roots (at most `B`) satisfy the near/far bound of `Cx.poly_pt_exact`, every `|u − b|² ≤ W`, and
  `e^k ≤ κ² K/8 · 4^{−B}`, `ρ_B ≤ e^{k'}`. Each near root costs at most `2`, however close it lies to the segment. -/
theorem near_int {g : R → Cx} {cg M : Nat} {ω : Nat → Nat} (hU : R.UCOn (logAbsU g cg) M ω) {a b : Q} (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    {p roots near : List Cx} {κ ε x0 y ρ ρ' : Q} {c N B : Nat} {W Kc ρB k k' : R}
    (hp : ∀ x, Eqv (peval p x) (prodLin roots x)) (hsub : ∀ a, a ∈ near → a ∈ roots) (hB : near.length ≤ B)
    (hκ0 : Q.Le 0 κ) (hκ1 : Q.Le κ 1)
    (hG : ∀ σ : Q, Q.Le a σ → Q.Le σ b →
      R.Le (norm (g (R.ofQ σ) + -(ofR (R.ofQ κ) * peval p (mpt x0 y σ)))) (R.ofQ ε))
    (hGl : ∀ x, R.Le (R.ofQ (invSucc cg)) (norm (g x))) (hε1 : R.Le (R.ofQ ε) (R.ofQ (invSucc cg)))
    (hpx : ∀ σ : Q, Q.Le a σ → Q.Le σ b →
      R.Le (normSq (prodLin near (mpt x0 y σ)) * Kc) (ρB * normSq (peval p (mpt x0 y σ))))
    (hKc0 : R.Le (R.ofQ 0) Kc) (hρB0 : R.Le (R.ofQ 0) ρB)
    (hW1 : R.Le (R.ofQ 1) W) (hW : ∀ σ : Q, Q.Le a σ → Q.Le σ b → ∀ b', b' ∈ roots → R.Le (normSq (mpt x0 y σ + -b')) W)
    (hρ : R.Le (R.ofQ ρ * R.ofQ ρ * R.pw W roots.length)
      (R.ofQ (invSucc 1) * ((R.ofQ (invSucc cg) + -R.ofQ ε) * (R.ofQ (invSucc cg) + -R.ofQ ε))))
    (hρ0 : Q.Le 0 ρ) (hρ'0 : Q.Le 0 ρ') (hρ'1 : Q.Le ρ' 1) (hN : Q.Le (invSucc N) ρ') (h2 : Q.Le (ρ' + ρ') ρ)
    (hc : Q.Le (invSucc c) ρ') (hqM : ∀ a', a' ∈ near → Q.Le (Q.abs (qrd x0 N a')) (mq M))
    (hk : R.Le (R.exp k) (R.ofQ (κ * κ) * Kc * R.ofQ (invSucc 7) * R.pw (R.ofQ (invSucc 3)) B))
    (hk' : R.Le ρB (R.exp k')) :
    R.Le (-R.ofQ (mq (2 * B)) + (R.ofQ qhalf * (k + -k')) * R.ofQ (b + -a)) (R.integral hU ha hb) := by
  have hqs : ∀ q, q ∈ near.map (qrd x0 N) → Q.Le (Q.abs q) (mq M) := fun q hq => by
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hq; exact hqM a' ha'
  obtain ⟨ωS, hS⟩ := sumAbs_ucOn c M hρ'0 hρ'1 (near.map (qrd x0 N)) hqs
  have hCu := R.ucOn_constR (R.ofQ qhalf * (k + -k')) M
  have hF := R.ucOn_add hS hCu
  have hmono := R.integral_mono' hF hU ha hb hab fun σ s1 s2 =>
    near_pt (hp _) hsub hB hκ0 hκ1 (hG σ s1 s2) (hGl _) hε1 (hpx σ s1 s2) hKc0 hρB0 hW1 (hW σ s1 s2) hρ hρ0 hρ'0 hN h2 hc hk hk'
  refine R.le_trans ?_ hmono
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.integral_add_fn hS hCu hF ha hb))
  have hlen : (near.map (qrd x0 N)).length ≤ B := by rw [List.length_map]; exact hB
  have hS2 := int_sumAbs_ge hab ha hb hc hρ'1 (near.map (qrd x0 N)) hqs hS
  refine R.add_le_add (R.le_trans (R.neg_le_neg (R.ofQ_le (mq_le_mq_q (by omega)))) hS2) ?_
  exact R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.integral_constR _ hab ha hb)
    (R.mul_respects (R.eqv_refl _) (qsubR b a))))

end Cx

end TDLean.Constructive
