/-
  TDLean.PureReal.CKnData308 -- **H165: the scale data for real weights, with no axioms at all** (the parts of
  `TDLean.Constructive.CxKnData` the height-308 chain uses): for weights `C_j ≥ 0` with `C_n ≥ 1/(e₁+1)` and
  `C_j ≤ B`, rational upper approximations `ĉ_j` (`C.chat`), a top scale `T₀ g^{t*}` by a bounded search (`C.tstar`,
  `C.kj0_spec`), the exact rational values `u s j = ĉ_j (T₀ g^{t*+s})ʲ` with `u (s+d) j · G^{jd} = u s j` and
  `u s j₀ ≥ L` (`C.ku_scale`, `C.ku_low`), and the good scale (`C.ksc`), where the leader `k` satisfies
  `L/2 ≤ C_k τᵏ ≤ 1` and `C_j τʲ (D+1) ≤ C_k τᵏ` (`C.kscale_facts`), with `τ, τᵏ` bounded below (`C.kτ_low`).
  `Nat` subtraction is handled by `C.naddsub`, proved here without `propext`.

  Guards: `TDLean/Audit/PureRealWave205.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CKnDesc308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

/-- Rational powers. -/
def Q.qpw (q : Q) : Nat → Q
  | 0 => 1
  | m + 1 => Q.qpw q m * q

namespace C

theorem naddsub : ∀ {a b : Nat}, a ≤ b → a + (b - a) = b
  | 0, b, _ => by rw [Nat.zero_add, Nat.sub_zero]
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ, Nat.succ_add, naddsub (Nat.le_of_succ_le_succ h)]

theorem ofQ_mul2 (a b : Q) : R.Eqv (R.ofQ (a * b)) (R.ofQ a * R.ofQ b) :=
  RE.eqv [] (e1 := .const (a * b)) (e2 := .mul (.const a) (.const b)) fun _ => Q.eqv_refl' _

theorem pw_ofQ (q : Q) : ∀ m, R.Eqv (R.pw (R.ofQ q) m) (R.ofQ (Q.qpw q m))
  | 0 => R.eqv_refl _
  | m + 1 => R.eqv_trans (R.mul_respects (pw_ofQ q m) (R.eqv_refl _)) (R.eqv_symm (ofQ_mul2 _ _))

theorem R.pw_mul (a b : R) : ∀ m, R.Eqv (R.pw (a * b) m) (R.pw a m * R.pw b m)
  | 0 => RE.eqvQ [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) (by decide +kernel)
  | m + 1 => R.eqv_trans (R.mul_respects (R.pw_mul a b m) (R.eqv_refl _)) (RE.eqvQ [R.pw a m, R.pw b m, a, b]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (by decide +kernel))

theorem R.pw_pw (a : R) (s : Nat) : ∀ j, R.Eqv (R.pw (R.pw a s) j) (R.pw a (s * j))
  | 0 => R.eqv_refl _
  | j + 1 => R.eqv_trans (R.mul_respects (R.pw_pw a s j) (R.eqv_refl _)) (R.eqv_symm (R.pw_add a (s * j) s))

theorem R.pw_le_one {a : R} (h0 : R.Le (R.ofQ 0) a) (h1 : R.Le a (R.ofQ 1)) : ∀ m, R.Le (R.pw a m) (R.ofQ 1)
  | 0 => R.le_refl _
  | m + 1 => R.le_trans (R.mul_le_mul_right_r (R.pw_le_one h0 h1 m) h0) (R.le_trans (R.le_of_eqv (RE.eqvQ [a]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (by decide +kernel))) h1)

/-- `aᵐ⁺ᵈ ≤ aᵐ` for `0 ≤ a ≤ 1`. -/
theorem R.pw_anti {a : R} (h0 : R.Le (R.ofQ 0) a) (h1 : R.Le a (R.ofQ 1)) (m d : Nat) :
    R.Le (R.pw a (m + d)) (R.pw a m) :=
  R.le_trans (R.le_of_eqv (R.pw_add a m d)) (R.le_trans (R.mul_le_mul_left (R.pw_nonneg h0 m) (R.pw_le_one h0 h1 d))
    (R.le_of_eqv (RE.eqvQ [R.pw a m] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel))))

/-- `gᵃ · Gᵃ = 1` for `g = 1/G`. -/
theorem kdt308_re1  (Gm : Nat) :
    Q.Eqv ((1) * (qn 1)) (1) := by pring

theorem kdt308_re2  (Gm : Nat) :
    Q.Eqv ((invSucc Gm) * (qn (Gm + 1))) (1) := by pring

theorem kdt308_re3 (v0 v1 : Q) (Gm : Nat) :
    Q.Eqv (((v0) * (invSucc Gm)) * ((v1) * (qn (Gm + 1)))) (((v0) * (v1)) * ((invSucc Gm) * (qn (Gm + 1)))) := by pring

theorem pw_g_G (Gm : Nat) : ∀ a, R.Eqv (R.pw (R.ofQ (invSucc Gm)) a * R.ofQ (qn ((Gm + 1) ^ a))) (R.ofQ 1)
  | 0 => RE.eqv [] (e1 := .mul (.const 1) (.const (qn ((Gm + 1) ^ 0)))) (e2 := .const 1) fun _ => by show Q.Eqv (1 * qn 1) 1; pring
  | a + 1 => by
    refine R.eqv_trans ?_ (R.eqv_trans (R.mul_respects (pw_g_G Gm a) (RE.eqv [] (e1 := .mul (.const (invSucc Gm))
      (.const (qn (Gm + 1)))) (e2 := .const 1) fun v => kdt308_re2 Gm)) (RE.eqv [] (e1 := .mul (.const 1) (.const 1))
        (e2 := .const 1) fun _ => Q.mul_one 1))
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.ofQ_eqv (by rw [Nat.pow_succ]; exact Q.eqv_refl' _))
      (R.eqv_symm (qn_mul_eqv _ _)))) ?_
    exact RE.eqv [R.pw (R.ofQ (invSucc Gm)) a, R.ofQ (qn ((Gm + 1) ^ a))]
      (e1 := .mul (.mul (.var 0) (.const (invSucc Gm))) (.mul (.var 1) (.const (qn (Gm + 1)))))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (invSucc Gm)) (.const (qn (Gm + 1))))) fun v => kdt308_re3 (v 0) (v 1) Gm

/-- `findIdx` returns the first index. -/
theorem findIdx_min (P : Nat → Prop) [DecidablePred P] : ∀ m t, findIdx P m = some t → ∀ t', t' < t → ¬ P t'
  | 0, t, h, t', ht' => by
    unfold findIdx at h
    by_cases hp : P 0
    · rw [if_pos hp] at h; cases h; exact absurd ht' (Nat.not_lt_zero _)
    · rw [if_neg hp] at h; cases h
  | m + 1, t, h, t', ht' => by
    unfold findIdx at h
    cases hm : findIdx P m with
    | some i =>
      rw [hm] at h; cases h
      exact findIdx_min P m _ hm t' ht'
    | none =>
      rw [hm] at h
      by_cases hp : P (m + 1)
      · rw [if_pos hp] at h; cases h
        exact findIdx_none P m hm t' (Nat.le_of_lt_succ ht')
      · rw [if_neg hp] at h; cases h

/-! ## The scale data for real weights `C_j` -/

section Scale
variable (C : Nat → R) (n e1 Bc Dd : Nat)

/-- The test factor is `D + 1 = 2(Dd + 1)`. -/
abbrev kD : Nat := 2 * Dd + 1
/-- The scale ratio is `G = (D+1)² + 1`, `g = 1/G`. -/
abbrev kGm : Nat := (kD Dd + 1) * (kD Dd + 1)
abbrev kS : Nat := (n + 1) * (n + 1) + 1
/-- The top scale `T₀ = e₁ + 1 ≥ 1/C_n`. -/
abbrev kT0 : Nat := e1 + 1
/-- The precision of the approximations. -/
abbrev kM : Nat := 4 * kT0 e1 ^ n * (kGm Dd + 1) ^ (n * (kS n + 1))

/-- Upper rational approximations `ĉ_j ≥ C_j`. -/
def chat (j : Nat) : Q := (C j).seq (kM n e1 Dd) + invSucc (kM n e1 Dd)

/-- All `ĉ_j (T₀ gᵗ)ʲ ≤ 1`. -/
def topOK (t : Nat) : Prop :=
  ∀ j, j < n + 1 → 1 ≤ j → Q.Le (chat C n e1 Dd j * Q.qpw (qn (kT0 e1) * Q.qpw (invSucc (kGm Dd)) t) j) 1

instance : DecidablePred (topOK C n e1 Dd) := fun t => by unfold topOK; infer_instance

/-- The search bound. -/
abbrev ktmax : Nat := (Bc + 1) * kT0 e1 ^ n

/-- The first top scale `t*`. -/
def tstar : Nat := (findIdx (topOK C n e1 Dd) (ktmax n e1 Bc)).getD 0

end Scale

section ScaleFacts
variable {C : Nat → R} {n e1 Bc Dd : Nat}

theorem chat_ge (j : Nat) : R.Le (C j) (R.ofQ (chat C n e1 Dd j)) :=
  R.le_trans (R.upper_seq _ _) (R.le_of_eqv R.ofQ_add)

theorem chat_le (j : Nat) :
    R.Le (R.ofQ (chat C n e1 Dd j)) (C j + (R.ofQ (invSucc (kM n e1 Dd)) + R.ofQ (invSucc (kM n e1 Dd)))) := by
  have h := R.lower_seq (C j) (kM n e1 Dd)
  refine R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv
    (RE.eqvQ [R.ofQ ((C j).seq (kM n e1 Dd)), R.ofQ (invSucc (kM n e1 Dd))] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (by decide +kernel))) (R.add_le_add h (R.le_refl _)))
    (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqvQ [C j, R.ofQ (invSucc (kM n e1 Dd))] (e1 := .add (.add (.var 0) (.var 1)) (.var 1))
    (e2 := .add (.var 0) (.add (.var 1) (.var 1))) (by decide +kernel)

theorem chat_nonneg (hC0 : ∀ j, R.Le (R.ofQ 0) (C j)) (j : Nat) : Q.Le 0 (chat C n e1 Dd j) :=
  R.le_of_ofQ_le (R.le_trans (hC0 j) (chat_ge j))

theorem kM_pos : 1 ≤ kM n e1 Dd :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _))

theorem two_eps_le {M : Nat} (hM : 1 ≤ M) : R.Le (R.ofQ (invSucc M) + R.ofQ (invSucc M)) (R.ofQ 1) := by
  refine R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.invSucc_anti hM) (Q.invSucc_anti hM))
    (by decide)))

theorem chat_bound (hCb : ∀ j, j ≤ n → R.Le (C j) (R.ofQ (qn Bc))) {j : Nat} (hj : j ≤ n) :
    R.Le (R.ofQ (chat C n e1 Dd j)) (R.ofQ (qn (Bc + 1))) :=
  R.le_trans (chat_le j) (R.le_trans (R.add_le_add (hCb j hj) (two_eps_le kM_pos))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (qn Bc)) (.const 1)) (e2 := .const (qn (Bc + 1))) fun v => by show Q.Eqv ((qn Bc) + (1)) (qn (Bc + 1)); pring)))

end ScaleFacts

theorem R.pw_mono_exp {a : R} (h1 : R.Le (R.ofQ 1) a) (m d : Nat) : R.Le (R.pw a m) (R.pw a (m + d)) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [R.pw a m] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) (by decide +kernel)))
    (R.le_trans (R.mul_le_mul_left (R.pw_nonneg (R.le_trans (R.ofQ_le (by decide)) h1) m)
      (R.pw_ge_one h1 d)) (R.le_of_eqv (R.eqv_symm (R.pw_add a m d))))

theorem g0 (Gm : Nat) : R.Le (R.ofQ 0) (R.ofQ (invSucc Gm)) := R.ofQ_le (Q.invSucc_nonneg _)
theorem g1 (Gm : Nat) : R.Le (R.ofQ (invSucc Gm)) (R.ofQ 1) := R.ofQ_le (Q.invSucc_le_one _)

/-- The value `ĉ_j (T gᵗ)ʲ` as a real. -/
theorem uval (c : Q) (T : Nat) (Gm t j : Nat) :
    R.Eqv (R.ofQ (c * Q.qpw (qn T * Q.qpw (invSucc Gm) t) j))
      (R.ofQ c * (R.pw (R.ofQ (qn T)) j * R.pw (R.ofQ (invSucc Gm)) (t * j))) :=
  R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.eqv_symm (pw_ofQ _ j))
    (R.eqv_trans (R.pw_respects (R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (pw_ofQ _ t)))) j)
      (R.eqv_trans (R.pw_mul _ _ j) (R.mul_respects (R.eqv_refl _) (R.pw_pw _ t j))))))

/-- `K gᴷ ≤ 1` for `G ≥ 2`. -/
theorem K_gK (Gm K : Nat) (hG : 1 ≤ Gm) : R.Le (R.ofQ (qn K) * R.pw (R.ofQ (invSucc Gm)) K) (R.ofQ 1) := by
  have hK : K ≤ (Gm + 1) ^ K := Nat.le_trans (Nat.le_of_lt (n_lt_two_pow K)) (Nat.pow_le_pow_left (Nat.succ_le_succ hG) K)
  refine R.le_trans (R.mul_le_mul_right_r (R.ofQ_le (Q.ofZ_le (Z.ofNat_le hK))) (R.pw_nonneg (g0 Gm) K))
    (R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (pw_g_G Gm K)))

theorem pw_mq (T : Nat) : ∀ m, R.Eqv (R.pw (R.ofQ (qn T)) m) (R.ofQ (qn (T ^ m)))
  | 0 => R.ofQ_eqv (Q.eqv_refl' 1)
  | m + 1 => R.eqv_trans (R.mul_respects (pw_mq T m) (R.eqv_refl _)) (R.eqv_trans (qn_mul_eqv _ _)
      (R.ofQ_eqv (by rw [Nat.pow_succ]; exact Q.eqv_refl' _)))

section ScaleFacts2
variable {C : Nat → R} {n e1 Bc Dd : Nat}

/-- **The search succeeds at its bound.** -/
theorem topOK_max (hCb : ∀ j, j ≤ n → R.Le (C j) (R.ofQ (qn Bc))) (hC0 : ∀ j, R.Le (R.ofQ 0) (C j)) :
    topOK C n e1 Dd (ktmax n e1 Bc) := by
  intro j hj h1
  have hjn : j ≤ n := Nat.le_of_lt_succ hj
  have hT1 : R.Le (R.ofQ 1) (R.ofQ (qn (kT0 e1))) := R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left 1 e1)))
  have hT0 : R.Le (R.ofQ 0) (R.ofQ (qn (kT0 e1))) := R.le_trans (R.ofQ_le (by decide)) hT1
  have hc := chat_bound (C := C) (e1 := e1) (Dd := Dd) hCb hjn
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (chat C n e1 Dd j)) := R.ofQ_le (chat_nonneg hC0 j)
  have hpT : R.Le (R.pw (R.ofQ (qn (kT0 e1))) j) (R.pw (R.ofQ (qn (kT0 e1))) n) := by
    have := R.pw_mono_exp hT1 j (n - j); rwa [naddsub hjn] at this
  have hpg : R.Le (R.pw (R.ofQ (invSucc (kGm Dd))) (ktmax n e1 Bc * j)) (R.pw (R.ofQ (invSucc (kGm Dd))) (ktmax n e1 Bc)) := by
    have e : ktmax n e1 Bc * j = ktmax n e1 Bc + ktmax n e1 Bc * (j - 1) := by
      generalize ktmax n e1 Bc = K
      cases j with
      | zero => exact absurd h1 (Nat.not_succ_le_zero 0)
      | succ i => show K * (i + 1) = K + K * i; rw [Nat.mul_succ, Nat.add_comm]
    rw [e]; exact R.pw_anti (g0 _) (g1 _) _ _
  refine R.le_of_ofQ_le (R.le_trans (R.le_of_eqv (uval _ _ _ _ _)) ?_)
  refine R.le_trans (rmul_le2 hc (rmul_le2 hpT hpg (R.pw_nonneg hT0 _) (R.pw_nonneg (g0 _) _)) (R.ofQ_le (Q.ofNat_nonneg _))
    (R.mul_nonneg (R.pw_nonneg hT0 _) (R.pw_nonneg (g0 _) _))) ?_
  refine R.le_trans (R.le_of_eqv ?_) (K_gK (kGm Dd) (ktmax n e1 Bc) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  refine R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.mul_respects (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (pw_mq _ n)) (qn_mul_eqv _ _)) (R.eqv_refl _))

/-- The top-scale values `ĉ_j (T₀ gᵗ)ʲ`. -/
abbrev kval (C : Nat → R) (n e1 Dd t j : Nat) : Q :=
  chat C n e1 Dd j * Q.qpw (qn (kT0 e1) * Q.qpw (invSucc (kGm Dd)) t) j

theorem tstar_ok (hCb : ∀ j, j ≤ n → R.Le (C j) (R.ofQ (qn Bc))) (hC0 : ∀ j, R.Le (R.ofQ 0) (C j)) :
    topOK C n e1 Dd (tstar C n e1 Bc Dd) := by
  unfold tstar
  cases h : findIdx (topOK C n e1 Dd) (ktmax n e1 Bc) with
  | none => exact absurd (topOK_max hCb hC0) (findIdx_none _ _ h _ (Nat.le_refl _))
  | some t => exact (findIdx_some _ _ _ h).1

theorem tstar_min (hCb : ∀ j, j ≤ n → R.Le (C j) (R.ofQ (qn Bc))) (hC0 : ∀ j, R.Le (R.ofQ 0) (C j)) :
    ∀ t', t' < tstar C n e1 Bc Dd → ¬ topOK C n e1 Dd t' := by
  unfold tstar
  cases h : findIdx (topOK C n e1 Dd) (ktmax n e1 Bc) with
  | none => exact absurd (topOK_max hCb hC0) (findIdx_none _ _ h _ (Nat.le_refl _))
  | some t => exact findIdx_min _ _ _ h

/-- A failing index at scale `t`. -/
def badTop (C : Nat → R) (n e1 Dd t j : Nat) : Prop := 1 ≤ j ∧ j ≤ n ∧ ¬ Q.Le (kval C n e1 Dd t j) 1

instance (t : Nat) : DecidablePred (badTop C n e1 Dd t) := fun j => by unfold badTop; infer_instance

/-- The index carrying the lower bound at the top scale. -/
def kj0 (C : Nat → R) (n e1 Bc Dd : Nat) : Nat :=
  match tstar C n e1 Bc Dd with
  | 0 => n
  | t + 1 => (findIdx (badTop C n e1 Dd t) n).getD n

theorem kval_succ (t j : Nat) :
    R.Eqv (R.ofQ (kval C n e1 Dd (t + 1) j)) (R.ofQ (kval C n e1 Dd t j) * R.pw (R.ofQ (invSucc (kGm Dd))) j) := by
  refine R.eqv_trans (uval _ _ _ _ _) (R.eqv_symm (R.eqv_trans (R.mul_respects (uval _ _ _ _ _) (R.eqv_refl _)) ?_))
  refine R.eqv_trans (R.mul_assoc _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_assoc _ _ _)
    (R.mul_respects (R.eqv_refl _) ?_)))
  rw [Nat.succ_mul]; exact R.eqv_symm (R.pw_add _ _ _)

theorem pw_one_eqv (a : R) : R.Eqv (R.pw a 1) a :=
  RE.eqvQ [a] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (by decide +kernel)

/-- **The lower bound at the top scale**: `ĉ_{j₀} (T₀g^{t*})^{j₀} ≥ gⁿ`. -/
theorem kj0_spec (hn : 1 ≤ n) (hCb : ∀ j, j ≤ n → R.Le (C j) (R.ofQ (qn Bc))) (hC0 : ∀ j, R.Le (R.ofQ 0) (C j))
    (hCn : R.Le (R.ofQ (invSucc e1)) (C n)) :
    1 ≤ kj0 C n e1 Bc Dd ∧ kj0 C n e1 Bc Dd ≤ n ∧
      R.Le (R.pw (R.ofQ (invSucc (kGm Dd))) n) (R.ofQ (kval C n e1 Dd (tstar C n e1 Bc Dd) (kj0 C n e1 Bc Dd))) := by
  have hmin := tstar_min (e1 := e1) (Dd := Dd) hCb hC0
  unfold kj0
  generalize tstar C n e1 Bc Dd = ts at hmin ⊢
  match ts, hmin with
  | 0, _ =>
    refine ⟨hn, Nat.le_refl _, ?_⟩
    have hT1 : R.Le (R.ofQ 1) (R.ofQ (qn (kT0 e1))) := R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left 1 e1)))
    have hT0 : R.Le (R.ofQ 0) (R.ofQ (qn (kT0 e1))) := R.le_trans (R.ofQ_le (by decide)) hT1
    have hpT : R.Le (R.ofQ (qn (kT0 e1))) (R.pw (R.ofQ (qn (kT0 e1))) n) := by
      have := R.pw_mono_exp hT1 1 (n - 1); rw [naddsub hn] at this
      exact R.le_trans (R.le_of_eqv (R.eqv_symm (pw_one_eqv _))) this
    have hval : R.Eqv (R.ofQ (kval C n e1 Dd 0 n)) (R.ofQ (chat C n e1 Dd n) * R.pw (R.ofQ (qn (kT0 e1))) n) := by
      refine R.eqv_trans (uval _ _ _ _ _) (R.mul_respects (R.eqv_refl _) ?_)
      rw [Nat.zero_mul]
      exact RE.eqvQ [R.pw (R.ofQ (qn (kT0 e1))) n] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel)
    have h1 : R.Le (R.ofQ 1) (R.ofQ (chat C n e1 Dd n) * R.pw (R.ofQ (qn (kT0 e1))) n) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const (invSucc e1)) (.const (qn (e1 + 1))))
        fun v => by show Q.Eqv (1) ((invSucc e1) * (qn (e1 + 1))); pring)) (rmul_le2 (R.le_trans hCn (chat_ge n)) hpT (R.ofQ_le (chat_nonneg hC0 n))
          (R.ofQ_le (Q.ofNat_nonneg _)))
    exact R.le_trans (R.pw_le_one (g0 _) (g1 _) n) (R.le_trans h1 (R.le_of_eqv (R.eqv_symm hval)))
  | t + 1, hmin =>
    have hnot : ¬ topOK C n e1 Dd t := hmin t (Nat.lt_succ_self t)
    cases hf : findIdx (badTop C n e1 Dd t) n with
    | none =>
      exfalso; refine hnot fun j hj h1 => Decidable.of_not_not fun hn' =>
        findIdx_none _ _ hf j (Nat.le_of_lt_succ hj) ⟨h1, Nat.le_of_lt_succ hj, hn'⟩
    | some j =>
      obtain ⟨⟨hj1, hjn, hnl⟩, _⟩ := findIdx_some _ _ _ hf
      show 1 ≤ (findIdx (badTop C n e1 Dd t) n).getD n ∧ (findIdx (badTop C n e1 Dd t) n).getD n ≤ n ∧
        R.Le _ (R.ofQ (kval C n e1 Dd (t + 1) ((findIdx (badTop C n e1 Dd t) n).getD n)))
      rw [hf]
      refine ⟨hj1, hjn, ?_⟩
      have h1 : R.Le (R.ofQ 1) (R.ofQ (kval C n e1 Dd t j)) := R.ofQ_le (Q.le_of_lt (Q.lt_of_not_le hnl))
      have hgj : R.Le (R.pw (R.ofQ (invSucc (kGm Dd))) n) (R.pw (R.ofQ (invSucc (kGm Dd))) j) := by
        have := R.pw_anti (g0 (kGm Dd)) (g1 _) j (n - j); rwa [naddsub hjn] at this
      refine R.le_trans hgj (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (kval_succ t j))))
      exact R.le_trans (R.le_of_eqv (RE.eqvQ [R.pw (R.ofQ (invSucc (kGm Dd))) j] (e1 := .var 0)
        (e2 := .mul (.const 1) (.var 0)) (by decide +kernel))) (R.mul_le_mul_right_r h1 (R.pw_nonneg (g0 _) _))

theorem Q_eqv_of_R {a b : Q} (h : R.Eqv (R.ofQ a) (R.ofQ b)) : Q.Eqv a b :=
  Q.le_antisymm (R.le_of_ofQ_le (R.le_of_eqv h)) (R.le_of_ofQ_le (R.le_of_eqv (R.eqv_symm h)))

/-- The values at scale `s` below the top: `u s j = ĉ_j (T₀ g^{t*+s})ʲ`. -/
abbrev ku (C : Nat → R) (n e1 Bc Dd : Nat) (s j : Nat) : Q := kval C n e1 Dd (tstar C n e1 Bc Dd + s) j

theorem ku_nonneg (hC0 : ∀ j, R.Le (R.ofQ 0) (C j)) (s j : Nat) : Q.Le 0 (ku C n e1 Bc Dd s j) := by
  have hT0 : R.Le (R.ofQ 0) (R.ofQ (qn (kT0 e1))) := R.ofQ_le (Q.ofNat_nonneg _)
  exact R.le_of_ofQ_le (R.le_trans (R.mul_nonneg (R.ofQ_le (chat_nonneg hC0 j)) (R.mul_nonneg (R.pw_nonneg hT0 _)
    (R.pw_nonneg (g0 _) _))) (R.le_of_eqv (R.eqv_symm (uval _ _ _ _ _))))

/-- **The scaling law** `u (s+d) j · G^{jd} = u s j`. -/
theorem ku_scale (s d j : Nat) :
    Q.Eqv (ku C n e1 Bc Dd (s + d) j * qn ((kGm Dd + 1) ^ (j * d))) (ku C n e1 Bc Dd s j) := by
  refine Q_eqv_of_R (R.eqv_trans (ofQ_mul2 _ _) (R.eqv_trans (R.mul_respects (uval _ _ _ _ _) (R.eqv_refl _))
    (R.eqv_symm (uval _ _ _ _ _) |> fun h => R.eqv_trans ?_ h)))
  have e : (tstar C n e1 Bc Dd + (s + d)) * j = (tstar C n e1 Bc Dd + s) * j + j * d := by
    rw [← Nat.add_assoc, nadd_mul, Nat.mul_comm d j]
  rw [e]
  refine R.eqv_trans (R.mul_assoc _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_assoc _ _ _)
    (R.mul_respects (R.eqv_refl _) ?_)))
  refine R.eqv_trans (R.mul_respects (R.pw_add _ _ _) (R.eqv_refl _)) (R.eqv_trans (R.mul_assoc _ _ _) ?_)
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (pw_g_G _ _)) (RE.eqvQ [R.pw (R.ofQ (invSucc (kGm Dd))) ((tstar C n e1 Bc Dd + s) * j)]
    (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel))

theorem kval_shift (t s j : Nat) :
    R.Eqv (R.ofQ (kval C n e1 Dd (t + s) j)) (R.ofQ (kval C n e1 Dd t j) * R.pw (R.ofQ (invSucc (kGm Dd))) (s * j)) := by
  refine R.eqv_trans (uval _ _ _ _ _) (R.eqv_symm (R.eqv_trans (R.mul_respects (uval _ _ _ _ _) (R.eqv_refl _)) ?_))
  refine R.eqv_trans (R.mul_assoc _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_assoc _ _ _)
    (R.mul_respects (R.eqv_refl _) ?_)))
  rw [nadd_mul]; exact R.eqv_symm (R.pw_add _ _ _)

theorem qpw_pos {a : Q} (ha : Q.Lt 0 a) : ∀ m, Q.Lt 0 (Q.qpw a m)
  | 0 => (by decide : Q.Lt 0 1)
  | m + 1 => Q.mul_pos (qpw_pos ha m) ha

/-- The uniform lower bound `L = g^{n(S+1)}`. -/
abbrev kLow (n Dd : Nat) : Q := Q.qpw (invSucc (kGm Dd)) (n * (kS n + 1))

theorem kLow_pos : Q.Lt 0 (kLow n Dd) := qpw_pos (Q.invSucc_pos _) _

/-- **`u s j₀ ≥ L`** for every scale `s ≤ S`. -/
theorem ku_low (hn : 1 ≤ n) (hCb : ∀ j, j ≤ n → R.Le (C j) (R.ofQ (qn Bc))) (hC0 : ∀ j, R.Le (R.ofQ 0) (C j))
    (hCn : R.Le (R.ofQ (invSucc e1)) (C n)) (s : Nat) (hs : s ≤ kS n) :
    Q.Le (kLow n Dd) (ku C n e1 Bc Dd s (kj0 C n e1 Bc Dd)) := by
  obtain ⟨_, hjn, hlow⟩ := kj0_spec (Dd := Dd) hn hCb hC0 hCn
  generalize kj0 C n e1 Bc Dd = j0 at hjn hlow ⊢
  have hsj : s * j0 ≤ n * kS n := by rw [Nat.mul_comm n]; exact Nat.mul_le_mul hs hjn
  have hg : R.Le (R.pw (R.ofQ (invSucc (kGm Dd))) (n * kS n)) (R.pw (R.ofQ (invSucc (kGm Dd))) (s * j0)) := by
    have := R.pw_anti (g0 (kGm Dd)) (g1 _) (s * j0) (n * kS n - s * j0); rwa [naddsub hsj] at this
  refine R.le_of_ofQ_le (R.le_trans (R.le_of_eqv (R.eqv_symm (pw_ofQ _ _))) (R.le_trans (R.le_of_eqv ?_)
    (R.le_trans (rmul_le2 hlow hg (R.le_trans (R.pw_nonneg (g0 _) _) hlow) (R.pw_nonneg (g0 _) _))
      (R.le_of_eqv (R.eqv_symm (kval_shift _ _ _))))))
  rw [Nat.mul_succ, Nat.add_comm]; exact R.pw_add _ _ _

/-- The good scale. -/
def ksc (C : Nat → R) (n e1 Bc Dd : Nat) : Nat := (goodScale (ku C n e1 Bc Dd) n (kD Dd + 1)).getD 0

/-- The leader at the good scale. -/
abbrev kk (C : Nat → R) (n e1 Bc Dd : Nat) : Nat := leadS (ku C n e1 Bc Dd) n (ksc C n e1 Bc Dd)

/-- The scale `τ = T₀ g^{t* + s}`. -/
abbrev kτ (C : Nat → R) (n e1 Bc Dd : Nat) : Q :=
  qn (kT0 e1) * Q.qpw (invSucc (kGm Dd)) (tstar C n e1 Bc Dd + ksc C n e1 Bc Dd)

theorem ksc_spec (hn : 1 ≤ n) (hCb : ∀ j, j ≤ n → R.Le (C j) (R.ofQ (qn Bc))) (hC0 : ∀ j, R.Le (R.ofQ 0) (C j))
    (hCn : R.Le (R.ofQ (invSucc e1)) (C n)) :
    1 ≤ ksc C n e1 Bc Dd ∧ ksc C n e1 Bc Dd ≤ kS n ∧
      ∀ j, 1 ≤ j → j ≤ n → j ≠ kk C n e1 Bc Dd →
        Q.Le (ku C n e1 Bc Dd (ksc C n e1 Bc Dd) j * qn (kD Dd + 1)) (ku C n e1 Bc Dd (ksc C n e1 Bc Dd) (kk C n e1 Bc Dd)) := by
  obtain ⟨hj1, hjn, _⟩ := kj0_spec (Dd := Dd) hn hCb hC0 hCn
  unfold kk ksc
  cases h : goodScale (ku C n e1 Bc Dd) n (kD Dd + 1) with
  | none => exact absurd h (goodScale_ne_none (Gn := kGm Dd + 1) hn (ku_nonneg hC0) kLow_pos ⟨hj1, hjn⟩
      (fun s hs => ku_low hn hCb hC0 hCn s hs) ku_scale (Nat.le_refl _))
  | some s => exact goodScale_spec h

theorem tstar_le : tstar C n e1 Bc Dd ≤ ktmax n e1 Bc := by
  unfold tstar
  cases h : findIdx (topOK C n e1 Dd) (ktmax n e1 Bc) with
  | none => exact Nat.zero_le _
  | some t => exact (findIdx_some _ _ _ h).2

/-- `u_j = ĉ_j τʲ` as reals. -/
theorem ku_eq (j : Nat) :
    R.Eqv (R.ofQ (ku C n e1 Bc Dd (ksc C n e1 Bc Dd) j))
      (R.ofQ (chat C n e1 Dd j) * R.pw (R.ofQ (kτ C n e1 Bc Dd)) j) :=
  R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (pw_ofQ _ _)))

theorem kτ_nonneg : R.Le (R.ofQ 0) (R.ofQ (kτ C n e1 Bc Dd)) :=
  R.le_trans (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.pw_nonneg (g0 _) _))
    (R.le_of_eqv (R.eqv_symm (R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (pw_ofQ _ _))))))

theorem kτ_le : R.Le (R.ofQ (kτ C n e1 Bc Dd)) (R.ofQ (qn (kT0 e1))) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (pw_ofQ _ _)))))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.pw_le_one (g0 _) (g1 _) _))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn (kT0 e1))) (.const 1)) (e2 := .const (qn (kT0 e1)))
        fun v => by show Q.Eqv ((qn (kT0 e1)) * (1)) (qn (kT0 e1)); pring)))

/-- `C_j τʲ ≤ u_j`. -/
theorem ku_ge (j : Nat) :
    R.Le (C j * R.pw (R.ofQ (kτ C n e1 Bc Dd)) j) (R.ofQ (ku C n e1 Bc Dd (ksc C n e1 Bc Dd) j)) :=
  R.le_trans (R.mul_le_mul_right_r (chat_ge j) (R.pw_nonneg kτ_nonneg _)) (R.le_of_eqv (R.eqv_symm (ku_eq j)))

/-- `u_j ≤ C_j τʲ + 2ε T₀ⁿ`. -/
theorem ku_le {j : Nat} (hjn : j ≤ n) :
    R.Le (R.ofQ (ku C n e1 Bc Dd (ksc C n e1 Bc Dd) j))
      (C j * R.pw (R.ofQ (kτ C n e1 Bc Dd)) j +
        (R.ofQ (invSucc (kM n e1 Dd)) + R.ofQ (invSucc (kM n e1 Dd))) * R.pw (R.ofQ (qn (kT0 e1))) n) := by
  have hT1 : R.Le (R.ofQ 1) (R.ofQ (qn (kT0 e1))) := R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left 1 e1)))
  have hpj : R.Le (R.pw (R.ofQ (kτ C n e1 Bc Dd)) j) (R.pw (R.ofQ (qn (kT0 e1))) n) := by
    have := R.pw_mono_exp hT1 j (n - j); rw [naddsub hjn] at this
    exact R.le_trans (R.pw_mono kτ_nonneg kτ_le j) this
  have he0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (kM n e1 Dd)) + R.ofQ (invSucc (kM n e1 Dd))) :=
    R.add_nn (R.ofQ_le (Q.invSucc_nonneg _)) (R.ofQ_le (Q.invSucc_nonneg _))
  refine R.le_trans (R.le_of_eqv (ku_eq j)) (R.le_trans (R.mul_le_mul_right_r (chat_le j) (R.pw_nonneg kτ_nonneg _))
    (R.le_trans (R.le_of_eqv (R.add_mul _ _ _)) (R.add_le_add (R.le_refl _) (R.mul_le_mul_left he0 hpj))))

/-- **The approximation error is below `L/2`.** -/
theorem kdt308_re4 (v0 v1 v2 v3 : Q) :
    Q.Eqv ((((v0) + (v0)) * (v1)) * ((v2) * (v3))) (((v0) * (((qn 2) * (v1)) * (v3))) * (v2)) := by pring

theorem kdelta : R.Le ((R.ofQ (invSucc (kM n e1 Dd)) + R.ofQ (invSucc (kM n e1 Dd))) * R.pw (R.ofQ (qn (kT0 e1))) n)
    (R.ofQ (invSucc 1) * R.ofQ (kLow n Dd)) := by
  have hgG := pw_g_G (kGm Dd) (n * (kS n + 1))
  have hA := pw_mq (kT0 e1) n
  have hL := pw_ofQ (invSucc (kGm Dd)) (n * (kS n + 1))
  have hε : R.Eqv (R.ofQ (invSucc (kM n e1 Dd)) * R.ofQ (qn (kM n e1 Dd + 1))) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (invSucc (kM n e1 Dd))) (.const (qn (kM n e1 Dd + 1)))) (e2 := .const 1) fun v => by show Q.Eqv ((invSucc (kM n e1 Dd)) * (qn (kM n e1 Dd + 1))) (1); pring
  have hQ : R.Le (R.ofQ (qn 2) * R.ofQ (qn (kT0 e1 ^ n)) * R.ofQ (qn ((kGm Dd + 1) ^ (n * (kS n + 1)))))
      (R.ofQ (invSucc 1) * R.ofQ (qn (kM n e1 Dd + 1))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (qn_mul_eqv _ _) (R.eqv_refl _)) (qn_mul_eqv _ _)))
      (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (ofQ_mul2 _ _)))
    unfold kM; rw [nmul_assoc 4, nmul_assoc 2]
    generalize kT0 e1 ^ n * (kGm Dd + 1) ^ (n * (kS n + 1)) = X
    exact Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.invSucc_nonneg 1))
      (show Q.Eqv (qn (2 * X) + invSucc 1) (invSucc 1 * qn (4 * X + 1)) by pring)
  have hε0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (kM n e1 Dd))) := R.ofQ_le (Q.invSucc_nonneg _)
  have hg0 := R.pw_nonneg (g0 (kGm Dd)) (n * (kS n + 1))
  generalize R.pw (R.ofQ (invSucc (kGm Dd))) (n * (kS n + 1)) = g' at hgG hL hg0
  generalize R.pw (R.ofQ (qn (kT0 e1))) n = P at hA ⊢
  generalize R.ofQ (invSucc (kM n e1 Dd)) = ε at hε hε0 ⊢
  generalize R.ofQ (qn ((kGm Dd + 1) ^ (n * (kS n + 1)))) = B at hgG hQ
  generalize R.ofQ (qn (kM n e1 Dd + 1)) = K at hε hQ
  -- `(ε+ε)P = ε (2 · P · B) g'` since `g' B = 1`
  have e1 : R.Eqv ((ε + ε) * P) (ε * (R.ofQ (qn 2) * P * B) * g') :=
    R.eqv_trans (RE.eqvQ [(ε + ε) * P] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) (by decide +kernel))
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm hgG)) (RE.eqv [ε, P, g', B]
        (e1 := .mul (.mul (.add (.var 0) (.var 0)) (.var 1)) (.mul (.var 2) (.var 3)))
        (e2 := .mul (.mul (.var 0) (.mul (.mul (.const (qn 2)) (.var 1)) (.var 3))) (.var 2)) fun v => kdt308_re4 (v 0) (v 1) (v 2) (v 3)))
  refine R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_left hε0
    (R.le_trans (R.le_of_eqv (R.mul_respects (R.mul_respects (R.eqv_refl _) hA) (R.eqv_refl _))) hQ)) hg0) (R.le_of_eqv ?_))
  refine R.eqv_trans (RE.eqvQ [ε, K, g'] (e1 := .mul (.mul (.var 0) (.mul (.const (invSucc 1)) (.var 1))) (.var 2))
    (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.var 0) (.var 1)) (.var 2))) (by decide +kernel)) ?_
  refine R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects hε (R.eqv_refl _)) ?_)
  exact R.eqv_trans (RE.eqvQ [g'] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (by decide +kernel)) hL

theorem kval_nonneg (hC0 : ∀ j, R.Le (R.ofQ 0) (C j)) (t j : Nat) : R.Le (R.ofQ 0) (R.ofQ (kval C n e1 Dd t j)) := by
  have hT0 : R.Le (R.ofQ 0) (R.ofQ (qn (kT0 e1))) := R.ofQ_le (Q.ofNat_nonneg _)
  exact R.le_trans (R.mul_nonneg (R.ofQ_le (chat_nonneg hC0 j)) (R.mul_nonneg (R.pw_nonneg hT0 _)
    (R.pw_nonneg (g0 _) _))) (R.le_of_eqv (R.eqv_symm (uval _ _ _ _ _)))

/-- **The scale facts**: at the good scale the leader `k` has `L/2 ≤ C_k τᵏ ≤ 1` and dominates every
  other index by the factor `Dd + 1`. -/
theorem kscale_facts (hn : 1 ≤ n) (hCb : ∀ j, j ≤ n → R.Le (C j) (R.ofQ (qn Bc))) (hC0 : ∀ j, R.Le (R.ofQ 0) (C j))
    (hCn : R.Le (R.ofQ (invSucc e1)) (C n)) :
    (1 ≤ kk C n e1 Bc Dd ∧ kk C n e1 Bc Dd ≤ n) ∧
    R.Le (R.ofQ (invSucc 1) * R.ofQ (kLow n Dd)) (C (kk C n e1 Bc Dd) * R.pw (R.ofQ (kτ C n e1 Bc Dd)) (kk C n e1 Bc Dd)) ∧
    R.Le (C (kk C n e1 Bc Dd) * R.pw (R.ofQ (kτ C n e1 Bc Dd)) (kk C n e1 Bc Dd)) (R.ofQ 1) ∧
    ∀ j, 1 ≤ j → j ≤ n → j ≠ kk C n e1 Bc Dd →
      R.Le (C j * R.pw (R.ofQ (kτ C n e1 Bc Dd)) j * R.ofQ (qn (Dd + 1)))
        (C (kk C n e1 Bc Dd) * R.pw (R.ofQ (kτ C n e1 Bc Dd)) (kk C n e1 Bc Dd)) := by
  have spec := ksc_spec (Dd := Dd) hn hCb hC0 hCn
  have hkr := leadS_range (u := ku C n e1 Bc Dd) hn (ksc C n e1 Bc Dd)
  obtain ⟨hj1, hjn, _⟩ := kj0_spec (Dd := Dd) hn hCb hC0 hCn
  have hlow := ku_low (Dd := Dd) hn hCb hC0 hCn _ spec.2.1
  have huk : R.Le (R.ofQ (kLow n Dd)) (R.ofQ (ku C n e1 Bc Dd (ksc C n e1 Bc Dd) (kk C n e1 Bc Dd))) :=
    R.ofQ_le (Q.le_trans hlow (leadS_max hn _ _ hj1 hjn))
  have hδ := kdelta (n := n) (e1 := e1) (Dd := Dd)
  have hle := ku_le (C := C) (n := n) (e1 := e1) (Bc := Bc) (Dd := Dd) hkr.2
  have hge := ku_ge (C := C) (n := n) (e1 := e1) (Bc := Bc) (Dd := Dd) (kk C n e1 Bc Dd)
  have hok := tstar_ok (e1 := e1) (Dd := Dd) hCb hC0 (kk C n e1 Bc Dd) (Nat.lt_succ_of_le hkr.2) hkr.1
  have hk0 := kval_nonneg (n := n) (e1 := e1) (Dd := Dd) hC0 (tstar C n e1 Bc Dd) (kk C n e1 Bc Dd)
  have hu1 : R.Le (R.ofQ (ku C n e1 Bc Dd (ksc C n e1 Bc Dd) (kk C n e1 Bc Dd))) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (kval_shift _ _ _)) (R.le_trans (R.mul_le_mul_left hk0 (R.pw_le_one (g0 _) (g1 _) _))
      (R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ (kval C n e1 Dd (tstar C n e1 Bc Dd) (kk C n e1 Bc Dd))]
        (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel))) (R.ofQ_le hok)))
  have hdall : ∀ j, 1 ≤ j → j ≤ n → j ≠ kk C n e1 Bc Dd →
      R.Le (R.ofQ (ku C n e1 Bc Dd (ksc C n e1 Bc Dd) j) * R.ofQ (qn (kD Dd + 1)))
        (R.ofQ (ku C n e1 Bc Dd (ksc C n e1 Bc Dd) (kk C n e1 Bc Dd))) := fun j h1 h2 h3 =>
    R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le (spec.2.2 j h1 h2 h3))
  -- the leader's real value
  generalize C (kk C n e1 Bc Dd) * R.pw (R.ofQ (kτ C n e1 Bc Dd)) (kk C n e1 Bc Dd) = V at hle hge ⊢
  generalize R.ofQ (ku C n e1 Bc Dd (ksc C n e1 Bc Dd) (kk C n e1 Bc Dd)) = Uk at huk hle hge hu1 hdall
  generalize (R.ofQ (invSucc (kM n e1 Dd)) + R.ofQ (invSucc (kM n e1 Dd))) * R.pw (R.ofQ (qn (kT0 e1))) n = δ at hδ hle
  have hhalf : R.Le (R.ofQ (invSucc 1) * R.ofQ (kLow n Dd)) V := by
    refine R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ (kLow n Dd)] (e1 := .mul (.const (invSucc 1)) (.var 0))
      (e2 := .add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 0)))) (by decide +kernel))) (R.le_trans
        (R.add_le_add (R.le_trans huk hle) (R.le_refl _)) (R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) hδ)
          (R.le_refl _)) (R.le_of_eqv ?_)))
    exact RE.eqvQ [V, R.ofQ (kLow n Dd)] (e1 := .add (.add (.var 0) (.mul (.const (invSucc 1)) (.var 1)))
      (.neg (.mul (.const (invSucc 1)) (.var 1)))) (e2 := .var 0) (by decide +kernel)
  refine ⟨hkr, hhalf, R.le_trans hge hu1, fun j hj1' hjn' hne => ?_⟩
  have hgj := ku_ge (C := C) (n := n) (e1 := e1) (Bc := Bc) (Dd := Dd) j
  have hdj := hdall j hj1' hjn' hne
  generalize R.ofQ (ku C n e1 Bc Dd (ksc C n e1 Bc Dd) j) = Uj at hgj hdj
  have hU0 : R.Le (R.ofQ 0) (R.ofQ (qn (Dd + 1))) := R.ofQ_le (Q.ofNat_nonneg _)
  refine R.le_trans (R.mul_le_mul_right_r hgj hU0) (R.le_trans (R.le_of_eqv (RE.eqv [Uj]
    (e1 := .mul (.var 0) (.const (qn (Dd + 1)))) (e2 := .mul (.const (invSucc 1)) (.mul (.var 0) (.const (qn (kD Dd + 1)))))
    fun v => by show Q.Eqv ((v 0) * (qn (Dd + 1))) ((invSucc 1) * ((v 0) * (qn (2 * Dd + 1 + 1)))); generalize v 0 = v0; pring)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (R.le_trans hdj
      (R.le_trans hle (R.add_le_add (R.le_refl _) (R.le_trans hδ hhalf))))) (R.le_of_eqv ?_)))
  exact RE.eqvQ [V] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) (by decide +kernel)

theorem invSucc_le_gpow (Gm a : Nat) :
    R.Le (R.ofQ (invSucc ((Gm + 1) ^ a))) (R.pw (R.ofQ (invSucc Gm)) a) := by
  have h := pw_g_G Gm a
  have hP0 := R.pw_nonneg (g0 Gm) a
  have hN : R.Le (R.ofQ (qn ((Gm + 1) ^ a)) * R.ofQ (invSucc ((Gm + 1) ^ a))) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le (by
      generalize (Gm + 1) ^ a = N
      exact Q.le_of_le_of_eqv (Q.ofNat_mul_invSucc_le (by rw [Nat.mul_one]; exact Nat.le_succ N)) (by decide)))
  generalize R.pw (R.ofQ (invSucc Gm)) a = P at h hP0 ⊢
  generalize R.ofQ (qn ((Gm + 1) ^ a)) = B at h hN
  generalize R.ofQ (invSucc ((Gm + 1) ^ a)) = I at hN ⊢
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqvQ [I] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) (by decide +kernel))
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm h)))) (R.le_trans (R.le_of_eqv (RE.eqvQ [I, P, B]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 2) (.var 0))) (by decide +kernel)))
      (R.le_trans (R.mul_le_mul_left hP0 hN) (R.le_of_eqv (RE.eqvQ [P] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
        (by decide +kernel)))))

/-- **Lower bounds on the scale**: `τ ≥ 1/(Gᵃ+1)` and `τᵏ ≥ 1/(G^{an}+1)`, `a = t_max + S`. -/
theorem kτ_low (hCb : ∀ j, j ≤ n → R.Le (C j) (R.ofQ (qn Bc))) (hC0 : ∀ j, R.Le (R.ofQ 0) (C j)) (hn : 1 ≤ n)
    (hCn : R.Le (R.ofQ (invSucc e1)) (C n)) :
    R.Le (R.ofQ (invSucc ((kGm Dd + 1) ^ (ktmax n e1 Bc + kS n)))) (R.ofQ (kτ C n e1 Bc Dd)) ∧
    ∀ k, k ≤ n → R.Le (R.ofQ (invSucc ((kGm Dd + 1) ^ ((ktmax n e1 Bc + kS n) * n)))) (R.pw (R.ofQ (kτ C n e1 Bc Dd)) k) := by
  have hts := tstar_le (C := C) (n := n) (e1 := e1) (Bc := Bc) (Dd := Dd)
  have hs := (ksc_spec (Dd := Dd) hn hCb hC0 hCn).2.1
  have hT1 : R.Le (R.ofQ 1) (R.ofQ (qn (kT0 e1))) := R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left 1 e1)))
  have ha : tstar C n e1 Bc Dd + ksc C n e1 Bc Dd ≤ ktmax n e1 Bc + kS n := Nat.add_le_add hts hs
  have hgle : R.Le (R.pw (R.ofQ (invSucc (kGm Dd))) (ktmax n e1 Bc + kS n))
      (R.pw (R.ofQ (invSucc (kGm Dd))) (tstar C n e1 Bc Dd + ksc C n e1 Bc Dd)) := by
    have := R.pw_anti (g0 (kGm Dd)) (g1 _) (tstar C n e1 Bc Dd + ksc C n e1 Bc Dd)
      (ktmax n e1 Bc + kS n - (tstar C n e1 Bc Dd + ksc C n e1 Bc Dd))
    rwa [naddsub ha] at this
  have hτe : R.Eqv (R.ofQ (kτ C n e1 Bc Dd))
      (R.ofQ (qn (kT0 e1)) * R.pw (R.ofQ (invSucc (kGm Dd))) (tstar C n e1 Bc Dd + ksc C n e1 Bc Dd)) :=
    R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (pw_ofQ _ _)))
  have hτg : R.Le (R.pw (R.ofQ (invSucc (kGm Dd))) (ktmax n e1 Bc + kS n)) (R.ofQ (kτ C n e1 Bc Dd)) := by
    refine R.le_trans hgle (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm hτe)))
    refine R.le_trans (R.le_of_eqv (RE.eqvQ [R.pw (R.ofQ (invSucc (kGm Dd))) (tstar C n e1 Bc Dd + ksc C n e1 Bc Dd)]
      (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) (by decide +kernel))) ?_
    exact R.mul_le_mul_right_r hT1 (R.pw_nonneg (g0 _) _)
  refine ⟨R.le_trans (invSucc_le_gpow _ _) hτg, fun k hk => ?_⟩
  refine R.le_trans (invSucc_le_gpow _ _) (R.le_trans ?_ (R.pw_mono (R.pw_nonneg (g0 _) _) hτg k))
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.pw_pw _ _ k)))
  have := R.pw_anti (g0 (kGm Dd)) (g1 _) ((ktmax n e1 Bc + kS n) * k) ((ktmax n e1 Bc + kS n) * n - (ktmax n e1 Bc + kS n) * k)
  rwa [naddsub (Nat.mul_le_mul_left _ hk)] at this

end ScaleFacts2

end C

end TDLean.PureReal
