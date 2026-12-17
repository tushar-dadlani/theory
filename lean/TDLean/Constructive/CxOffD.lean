/-
  TDLean.Constructive.CxOffD -- **D9 (Selberg): one off-diagonal pair**.

  With the shifts `θ_{ab} = 2(log(b+1) − log(a+1))` the frequencies are rational multiples of `π`:
  **`α·(b+1)² = π((n+1)(a+1))²`** (`Cx.alF_ab`), so for `U = (n+1)(a+1)(b′+1)`, `V = (n′+1)(a′+1)(b+1)`,
  `D = (b+1)(b′+1)`: `(α − α′)D² = π(U² − V²)` (`Cx.alF_diff`).  With `|sin y| ≥ ½`:
  `|Im z|·D² ≥ |U − V|(U + V)` (`Cx.imz_ge`), and the integration by parts gives
  **`|∫_{x₁}^{x₂}e^{qx}e^{−zeˣ}| ≤ D²·(8 + 8(x₂−x₁))/(|U−V|(U+V))`** (`Cx.offd_pair`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPairT

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `θ_{ab} = 2(log(b+1) − log(a+1))`. -/
abbrev θab (a b : Nat) : R := R.lnat b + R.lnat b + -(R.lnat a + R.lnat a)

theorem mq_mulR (p q : Nat) : R.Eqv (R.ofQ (mq p) * R.ofQ (mq q)) (R.ofQ (mq (p * q))) :=
  RE.eqv [] (e1 := .mul (.const (mq p)) (.const (mq q))) (e2 := .const (mq (p * q))) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- **`α·(b+1)² = π((n+1)(a+1))²`.** -/
theorem alF_ab (n a b : Nat) :
    R.Eqv (alF n (θab a b) * R.ofQ (mq ((b + 1) * (b + 1)))) (R.pi * R.ofQ (mq ((n + 1) * (a + 1) * ((n + 1) * (a + 1))))) := by
  have eb : R.Eqv (R.ofQ (mq ((b + 1) * (b + 1)))) (R.exp (R.lnat b + R.lnat b)) :=
    R.eqv_trans (R.eqv_symm (mq_mulR _ _)) (R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_lnat b)) (R.eqv_symm (R.exp_lnat b)))
      (R.eqv_symm (R.exp_add _ _)))
  have ea : R.Eqv (R.exp (R.lnat n + R.lnat n + (R.lnat a + R.lnat a))) (R.ofQ (mq ((n + 1) * (a + 1) * ((n + 1) * (a + 1))))) := by
    refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_add _ _) (R.exp_add _ _))
      (R.eqv_trans (R.mul_respects (R.mul_respects (R.exp_lnat n) (R.exp_lnat n)) (R.mul_respects (R.exp_lnat a) (R.exp_lnat a))) ?_))
    exact RE.eqv [] (e1 := .mul (.mul (.const (mq (n + 1))) (.const (mq (n + 1)))) (.mul (.const (mq (a + 1))) (.const (mq (a + 1)))))
      (e2 := .const (mq ((n + 1) * (a + 1) * ((n + 1) * (a + 1))))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) eb) (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) ?_)
  refine R.eqv_trans (R.exp_respects (RE.eqv [R.lpi, R.lnat n, R.lnat a, R.lnat b]
    (e1 := .add (.add (.add (.var 0) (.add (.var 1) (.var 1))) (.neg (.add (.add (.var 3) (.var 3)) (.neg (.add (.var 2) (.var 2))))))
      (.add (.var 3) (.var 3)))
    (e2 := .add (.var 0) (.add (.add (.var 1) (.var 1)) (.add (.var 2) (.var 2)))) fun _ => by simp only [RE.ev]; qeqA))
    (R.eqv_trans (R.exp_add _ _) (R.mul_respects R.exp_lpi ea))

/-- `U = (n+1)(a+1)(b′+1)`. -/
abbrev Uf (n a b' : Nat) : Nat := (n + 1) * (a + 1) * (b' + 1)

theorem mqD_split (b b' : Nat) : R.Eqv (R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))))
    (R.ofQ (mq ((b + 1) * (b + 1))) * R.ofQ (mq ((b' + 1) * (b' + 1)))) := by
  refine R.eqv_trans (R.ofQ_eqv ?_) (R.eqv_symm (mq_mulR _ _))
  rw [show (b + 1) * (b' + 1) * ((b + 1) * (b' + 1)) = (b + 1) * (b + 1) * ((b' + 1) * (b' + 1)) by iring]
  exact Q.eqv_refl _

theorem mqU_eq (n a b' : Nat) : R.Eqv (R.ofQ (mq ((n + 1) * (a + 1) * ((n + 1) * (a + 1)))) * R.ofQ (mq ((b' + 1) * (b' + 1))))
    (R.ofQ (mq (Uf n a b' * Uf n a b'))) := by
  refine R.eqv_trans (mq_mulR _ _) (R.ofQ_eqv ?_)
  rw [show (n + 1) * (a + 1) * ((n + 1) * (a + 1)) * ((b' + 1) * (b' + 1)) = Uf n a b' * Uf n a b' by unfold Uf; iring]
  exact Q.eqv_refl _

theorem alF_U (n a b b' : Nat) : R.Eqv (alF n (θab a b) * (R.ofQ (mq ((b + 1) * (b + 1))) * R.ofQ (mq ((b' + 1) * (b' + 1)))))
    (R.pi * R.ofQ (mq (Uf n a b' * Uf n a b'))) := by
  have h := alF_ab n a b
  have hU := mqU_eq n a b'
  generalize R.pi = P at h ⊢
  generalize alF n (θab a b) = α at h ⊢
  generalize R.ofQ (mq ((b + 1) * (b + 1))) = X at h ⊢
  generalize R.ofQ (mq ((b' + 1) * (b' + 1))) = Y at hU ⊢
  generalize R.ofQ (mq ((n + 1) * (a + 1) * ((n + 1) * (a + 1)))) = Z at h hU
  generalize R.ofQ (mq (Uf n a b' * Uf n a b')) = W at hU ⊢
  have r1 : R.Eqv (α * (X * Y)) (α * X * Y) := RE.eqv [α, X, Y] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun _ => by simp only [RE.ev]; qeqA
  have r2 : R.Eqv (P * Z * Y) (P * (Z * Y)) := RE.eqv [P, Z, Y] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun _ => by simp only [RE.ev]; qeqA
  exact R.eqv_trans r1 (R.eqv_trans (R.mul_respects h (R.eqv_refl Y)) (R.eqv_trans r2 (R.mul_respects (R.eqv_refl P) hU)))

/-- **`(α − α′)D² = π(U² − V²)`**, `D = (b+1)(b′+1)`. -/
theorem alF_diff (n a b n' a' b' : Nat) :
    R.Eqv ((alF n (θab a b) + -alF n' (θab a' b')) * R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))))
      (R.pi * (R.ofQ (mq (Uf n a b' * Uf n a b')) + -R.ofQ (mq (Uf n' a' b * Uf n' a' b)))) := by
  have e1 := alF_U n a b b'
  have e2 := alF_U n' a' b' b
  have hD := mqD_split b b'
  generalize R.pi = P at e1 e2 ⊢
  generalize alF n (θab a b) = α at e1 ⊢
  generalize alF n' (θab a' b') = α' at e2 ⊢
  generalize R.ofQ (mq ((b + 1) * (b + 1))) = X at e1 e2 hD
  generalize R.ofQ (mq ((b' + 1) * (b' + 1))) = Y at e1 e2 hD
  generalize R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))) = D at hD ⊢
  generalize R.ofQ (mq (Uf n a b' * Uf n a b')) = U at e1 ⊢
  generalize R.ofQ (mq (Uf n' a' b * Uf n' a' b)) = V at e2 ⊢
  have r1 : R.Eqv ((α + -α') * (X * Y)) (α * (X * Y) + -(α' * (Y * X))) := RE.eqv [α, α', X, Y]
    (e1 := .mul (.add (.var 0) (.neg (.var 1))) (.mul (.var 2) (.var 3)))
    (e2 := .add (.mul (.var 0) (.mul (.var 2) (.var 3))) (.neg (.mul (.var 1) (.mul (.var 3) (.var 2))))) fun _ => by
      simp only [RE.ev]; qeqA
  have r2 : R.Eqv (P * U + -(P * V)) (P * (U + -V)) := RE.eqv [P, U, V] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
    (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) fun _ => by simp only [RE.ev]; qeqA
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) hD) (R.eqv_trans r1 (R.eqv_trans (R.add_respects e1 (R.neg_respects e2)) r2))

theorem dN_sq (U V : Nat) : dN (U * U) (V * V) = dN U V * (U + V) := by
  by_cases h : U ≤ V
  · have h2 : U * U ≤ V * V := Nat.mul_le_mul h h
    simp only [dN, if_pos h, if_pos h2]
    rw [Nat.mul_self_sub_mul_self_eq V U]; iring
  · have h2 : ¬ U * U ≤ V * V := fun h' => h (Nat.mul_self_le_mul_self_iff.mp h')
    simp only [dN, if_neg h, if_neg h2]
    rw [Nat.mul_self_sub_mul_self_eq U V]; iring

theorem absmq_diff (x y : Nat) : R.Eqv (R.abs (R.ofQ (mq x) + -R.ofQ (mq y))) (R.ofQ (mq (dN x y))) := by
  by_cases h : x ≤ y
  · simp only [dN, if_pos h]
    have e : R.Eqv (R.ofQ (mq x) + -R.ofQ (mq y)) (-R.ofQ (mq (y - x))) := RE.eqv []
      (e1 := .add (.const (mq x)) (.neg (.const (mq y)))) (e2 := .neg (.const (mq (y - x)))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast [Int.natCast_sub h]; iring
    exact R.eqv_trans (R.abs_respects e) (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg (mq_nn _)))
  · simp only [dN, if_neg h]
    have e : R.Eqv (R.ofQ (mq x) + -R.ofQ (mq y)) (R.ofQ (mq (x - y))) := RE.eqv []
      (e1 := .add (.const (mq x)) (.neg (.const (mq y)))) (e2 := .const (mq (x - y))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den]
        push_cast [Int.natCast_sub (show y ≤ x by omega)]; iring
    exact R.eqv_trans (R.abs_respects e) (R.abs_of_nonneg (mq_nn _))

/-- **`|Im z|·D² ≥ |U − V|(U + V)`** for `|sin y| ≥ ½`. -/
theorem imz_ge (n a b n' a' b' : Nat) {y : R} (hs : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin y))) :
    R.Le (R.ofQ (mq (dN (Uf n a b') (Uf n' a' b) * (Uf n a b' + Uf n' a' b))))
      (R.abs (zPr n n' (θab a b) (θab a' b') y).im * R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1))))) := by
  have hd := alF_diff n a b n' a' b'
  have hab := absmq_diff (Uf n a b' * Uf n a b') (Uf n' a' b * Uf n' a' b)
  rw [dN_sq] at hab
  have hD0 := mq_nn ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))
  have hpi := R.two_le_pi
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by decide)) hpi
  show R.Le _ (R.abs ((alF n (θab a b) + -alF n' (θab a' b')) * R.sin y) * _)
  -- `|(α−α′) sin y|·D² = |sin y|·|(α−α′)D²| = |sin y|·π·|U² − V²|`
  have e : R.Eqv (R.abs ((alF n (θab a b) + -alF n' (θab a' b')) * R.sin y) * R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))))
      (R.abs (R.sin y) * (R.pi * R.ofQ (mq (dN (Uf n a b') (Uf n' a' b) * (Uf n a b' + Uf n' a' b))))) := by
    refine R.eqv_trans (R.mul_respects (R.abs_mul_eqv _ _) (R.eqv_symm (R.abs_of_nonneg hD0))) ?_
    refine R.eqv_trans (RE.eqv [R.abs (alF n (θab a b) + -alF n' (θab a' b')), R.abs (R.sin y),
      R.abs (R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))))] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun _ => by simp only [RE.ev]; qeqA) (R.mul_respects (R.eqv_refl _) ?_)
    refine R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.eqv_trans (R.abs_respects hd) (R.eqv_trans (R.abs_mul_eqv _ _)
      (R.mul_respects (R.abs_of_nonneg hpi0) hab)))
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
  have hK := mq_nn (dN (Uf n a b') (Uf n' a' b) * (Uf n a b' + Uf n' a' b))
  generalize R.ofQ (mq (dN (Uf n a b') (Uf n' a' b) * (Uf n a b' + Uf n' a' b))) = K at hK ⊢
  have h2 : R.Le (R.ofQ 2 * K) (R.pi * K) := R.mul_le_mul_nonneg hpi hK
  refine R.le_trans (R.le_of_eqv (RE.eqv [K] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.mul (.const 2) (.var 0))) fun v => by
    simp only [RE.ev]; generalize v 0 = k; unfold Q.Eqv invSucc; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
      show (2 : Q).den = 1 from rfl]; push_cast; iring)) (rmul_le2 hs h2 (R.abs_nonneg _) (R.mul_nonneg (R.ofQ_le (by decide)) hK))

theorem wHk_dN {U V : Nat} (hne : U ≠ V) : wHk U V = R.ofQ (invSucc (dN U V - 1)) := by
  unfold wHk dN
  by_cases h1 : U < V
  · rw [if_pos h1, if_pos (Nat.le_of_lt h1)]
  · rw [if_neg h1, if_pos (show V < U by omega), if_neg (show ¬ U ≤ V by omega)]

theorem dN_pos {U V : Nat} (hne : U ≠ V) : 1 ≤ dN U V := by
  unfold dN; split <;> omega

/-- **One off-diagonal pair**: `|∫_{x₁}^{x₂}e^{qx}e^{−zeˣ}| ≤ D²·(8 + 8(x₂−x₁))/(|U−V|(U+V))`. -/
theorem offd_pair {q : Q} (hq0 : Q.Le 0 q) (hq1 : Q.Le q 1) {y : R} (hc : R.Le (R.ofQ 0) (R.cos y))
    (hs : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin y))) (n a b n' a' b' : Nat) (hne : Uf n a b' ≠ Uf n' a' b)
    {M : Nat} (hM : 1 ≤ M) {x1 x2 : Q} (ha : Q.Le (Q.abs x1) (mq M)) (hb : Q.Le (Q.abs x2) (mq M)) (h0 : Q.Le 0 x1)
    (h12 : Q.Le x1 x2) {ω : Nat → Nat} (h1 : UCI (eE (ofR (R.ofQ q)) (-zPr n n' (θab a b) (θab a' b') y)) M ω) :
    R.Le (norm (intI _ h1 ha hb)) (R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))) *
      (wHk (Uf n a b') (Uf n' a' b) * R.ofQ (invSucc (Uf n a b' + Uf n' a' b - 1))) *
      (R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (x2 - x1)))) := by
  have hzre : R.Le (R.ofQ 0) (zPr n n' (θab a b) (θab a' b') y).re :=
    R.mul_nonneg (R.add_nonneg' (R.exp_nonneg _) (R.exp_nonneg _)) hc
  have hY := ibp_bd_gen hzre hq0 hq1 hM ha hb h0 h12 h1
  have hge := imz_ge n a b n' a' b' hs
  have hdN := dN_pos hne
  have hU1 : 1 ≤ Uf n a b' := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hK1 : 1 ≤ dN (Uf n a b') (Uf n' a' b) * (Uf n a b' + Uf n' a' b) := Nat.mul_pos hdN (by omega)
  have hD1 : 1 ≤ (b + 1) * (b' + 1) * ((b + 1) * (b' + 1)) :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have hr0 : 1 ≤ Uf n a b' + Uf n' a' b := by omega
  have hwi : R.Eqv (wHk (Uf n a b') (Uf n' a' b) * R.ofQ (invSucc (Uf n a b' + Uf n' a' b - 1)))
      (R.ofQ (invSucc (dN (Uf n a b') (Uf n' a' b) * (Uf n a b' + Uf n' a' b) - 1))) := by
    rw [wHk_dN hne]
    refine R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_)
    generalize dN (Uf n a b') (Uf n' a' b) = p at hdN hK1 ⊢
    generalize Uf n a b' + Uf n' a' b = r at hK1 hr0 ⊢
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    clear hK1
    have hpr : (p' + 1) * (r' + 1) - 1 + 1 = (p' + 1) * (r' + 1) := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    unfold Q.Eqv invSucc; simp only [mul_num, mul_den, show p' + 1 - 1 = p' by omega, show r' + 1 - 1 = r' by omega]
    rw [hpr]; push_cast; iring
  generalize intI (eE (ofR (R.ofQ q)) (-zPr n n' (θab a b) (θab a' b') y)) h1 ha hb = I at hY ⊢
  clear h1
  generalize zPr n n' (θab a b) (θab a' b') y = z at hzre hY hge
  generalize dN (Uf n a b') (Uf n' a' b) * (Uf n a b' + Uf n' a' b) = K at hK1 hge hwi
  generalize wHk (Uf n a b') (Uf n' a' b) * R.ofQ (invSucc (Uf n a b' + Uf n' a' b - 1)) = W at hwi ⊢
  generalize (b + 1) * (b' + 1) * ((b + 1) * (b' + 1)) = D at hD1 hge ⊢
  have hDn := mq_nn D
  have hDD1 : 1 ≤ D * D := Nat.mul_pos hD1 hD1
  -- `(Im z)² ≥ 1/D⁴`
  have hw : R.Le (R.ofQ (invSucc (D * D - 1))) (z.im * z.im) := by
    refine R.le_cancel (c := 0) (X := R.ofQ (mq (D * D))) (R.le_trans (R.le_of_eqv (R.ofQ_eqv (by unfold Q.Eqv mq ofInt invSucc; decide)))
      (mqle hDD1)) ?_
    have hX1 : R.Eqv (R.ofQ (mq (D * D)) * R.ofQ (invSucc (D * D - 1))) (R.ofQ 1) := by
      refine R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_)
      generalize D * D = E at hDD1
      obtain ⟨E', rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show E' + 1 - 1 = E' by omega,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
    have hK1R : R.Le (R.ofQ 1) (R.ofQ (mq K)) := R.le_trans (R.le_of_eqv (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; decide))) (mqle hK1)
    have hsq : R.Le (R.ofQ 1) ((R.abs z.im * R.ofQ (mq D)) * (R.abs z.im * R.ofQ (mq D))) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun _ => by
        simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA))
        (rmul_le2 (R.le_trans hK1R hge) (R.le_trans hK1R hge) (R.mul_nonneg (R.abs_nonneg _) hDn) (R.ofQ_le (by decide)))
    refine R.le_trans (R.le_of_eqv hX1) (R.le_trans hsq (R.le_of_eqv ?_))
    refine R.eqv_trans (RE.eqv [R.abs z.im, R.ofQ (mq D)] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))) fun _ => by simp only [RE.ev]; qeqA)
      (R.mul_respects (mq_mulR _ _) (R.eqv_symm (rabs_sq_eqv _)))
  have hIm := im_mul_le (I := I) hw
  have hnI := norm_nonneg I
  have hKI : R.Le (R.ofQ (mq K) * norm I) (R.ofQ (mq D) * (R.ofQ (mq 2) * (R.ofQ (mq 4) + R.ofQ (mq 4) * R.ofQ (Q.abs (x2 - x1))))) := by
    refine R.le_trans (R.mul_le_mul_nonneg hge hnI) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs z.im, R.ofQ (mq D), norm I]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun _ => by
        simp only [RE.ev]; qeqA)) (R.mul_le_mul_left' hDn (R.le_trans hIm (R.mul_le_mul_left' (mq_nn 2) hY))))
  have hKinv : R.Eqv (R.ofQ (invSucc (K - 1)) * R.ofQ (mq K)) (R.ofQ 1) := by
    refine R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_)
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show K' + 1 - 1 = K' by omega,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (K - 1))) := R.ofQ_le (invSucc_nonneg _)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [norm I] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun _ => by
    simp only [RE.ev]; qeqA) (R.eqv_trans (R.mul_respects (R.eqv_symm hKinv) (R.eqv_refl _)) (RE.eqv [R.ofQ (invSucc (K - 1)),
      R.ofQ (mq K), norm I] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun _ => by
        simp only [RE.ev]; qeqA)))) (R.le_trans (R.mul_le_mul_left' hi0 hKI) (R.le_of_eqv ?_))
  refine R.eqv_trans (R.mul_respects (R.eqv_symm hwi) (R.eqv_refl _)) ?_
  exact RE.eqv [W, R.ofQ (mq D), R.ofQ (Q.abs (x2 - x1))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.const (mq 2)) (.add (.const (mq 4)) (.mul (.const (mq 4)) (.var 2))))))
    (e2 := .mul (.mul (.var 1) (.var 0)) (.add (.const (mq 8)) (.mul (.const (mq 8)) (.var 2)))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c
      unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

end Cx

end TDLean.Constructive
