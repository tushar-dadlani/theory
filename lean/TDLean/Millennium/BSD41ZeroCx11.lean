/-
  TDLean.Millennium.BSD41ZeroCx11 -- **`I(1) = 0` for `y² = x³ − 1681x` from the cusp values**, choice-free.

  With `P(u) = Σ c41(n) e^{−λₙeᵘ}/λₙ` (`λₙ = 2πn/√53792`, `P(0) = I(1)`, `IvC41_one_PZ41`):
  * `P(−u) + P(u) = 2P(0)` (the theta functional equation, `PZ41_fold41`);
  * `P(u) → 0` as `u → ∞` (`PZ41_small41`);
  * Birch: `τ · (e^{lB}/41) · P(u) = Σ_{a<41} χ₄₁(a) R(t − 4ai/41)`, `t = 4eᵘ/√53792` (`twistZ41`), `τ² = 41`;
  * the cusp limits `R(t − 4ai/41) → κ(4a/41) Φ̂` as `t → 0⁺` (hypothesis `hcusp`, `BSD41ZeroCx9`) and
    `Σ_a χ₄₁(a) κ(4a/41) = S₄₁ = 0` (`K41.S41_eq`) give `P(−u) → 0` as `u → ∞`.
  Hence **`IvC41_one_zero_of_cusp`**: `I(1) = 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx2
import TDLean.Millennium.BSD41ZeroCx3
import TDLean.Millennium.BSD41ZeroCx4
import TDLean.Millennium.BSD41ZeroCx5
import TDLean.Millennium.BSD41ZeroCx10
import TDLean.Millennium.BSD17LTwoCx4

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## Birch's sum `S₄₁ = 0` in the tower -/

theorem legZ41 : ∀ r, r < 41 → K41.leg r 41 = chi41v r := by decide +kernel

theorem gZ41_step (s c : K41.GI) (l : Int) :
    Eqv (gZ41 (s.1 + l * c.1, s.2 + l * c.2)) (gZ41 s + ofZ l * gZ41 c) :=
  ⟨RE.eqv [] (e1 := .const (ofInt (s.1 + l * c.1)))
      (e2 := .add (.const (ofInt s.1)) (.add (.mul (.const (ofInt l)) (.const (ofInt c.1)))
        (.neg (.mul (.const 0) (.const (ofInt c.2)))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; ring,
   RE.eqv [] (e1 := .const (ofInt (s.2 + l * c.2)))
      (e2 := .add (.const (ofInt s.2)) (.add (.mul (.const (ofInt l)) (.const (ofInt c.2)))
        (.mul (.const 0) (.const (ofInt c.1))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num, add_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; ring⟩

/-- The tower sum `Σ_{a<41} χ₄₁(a) κ(4a/41)`. -/
abbrev SgZ41 (n : Nat) : Cx := esum (fun a => ofZ (chi41v a) * gZ41 (K41.kappa a 41)) n

theorem Ssum_esumZ41 : ∀ m, m ≤ 40 → Eqv (gZ41 (K41.Ssum 41 m)) (SgZ41 (m + 1))
  | 0, _ => by
    show Eqv (gZ41 (0, 0)) (ofR (R.ofQ 0) + ofZ (chi41v 0) * gZ41 (K41.kappa 0 41))
    have h0 : chi41v 0 = 0 := by decide
    rw [h0]
    exact ⟨RE.eqv [(gZ41 (K41.kappa 0 41)).re, (gZ41 (K41.kappa 0 41)).im] (e1 := .const (ofInt 0))
        (e2 := .add (.const 0) (.add (.mul (.const (ofInt 0)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
        fun v => by qrc,
      RE.eqv [(gZ41 (K41.kappa 0 41)).re, (gZ41 (K41.kappa 0 41)).im] (e1 := .const (ofInt 0))
        (e2 := .add (.const 0) (.add (.mul (.const (ofInt 0)) (.var 1)) (.mul (.const 0) (.var 0))))
        fun v => by qrc⟩
  | m + 1, hm => by
    have ih := Ssum_esumZ41 m (by omega)
    show Eqv (gZ41 ((K41.Ssum 41 m).1 + K41.leg (m + 1) 41 * (K41.kappa (m + 1) 41).1,
      (K41.Ssum 41 m).2 + K41.leg (m + 1) 41 * (K41.kappa (m + 1) 41).2))
      (SgZ41 (m + 1) + ofZ (chi41v (m + 1)) * gZ41 (K41.kappa (m + 1) 41))
    rw [legZ41 (m + 1) (by omega)]
    exact eqv_trans (gZ41_step _ _ _) (add_respects ih (eqv_refl _))

/-- **`Σ_{a<41} χ₄₁(a) κ(4a/41) = S₄₁ = 0`.** -/
theorem SgZ41_zero : Eqv (SgZ41 41) (ofR (R.ofQ 0)) := by
  have h := Ssum_esumZ41 40 (Nat.le_refl _)
  have hS : K41.Ssum 41 40 = (0, 0) := K41.S41_eq
  rw [hS] at h
  exact eqv_trans (eqv_symm h) ⟨R.eqv_refl _, R.eqv_refl _⟩

/-! ## Finite sums -/

theorem esum_splitZ41 (X R0 G : Nat → Cx) (Φ : Cx) : ∀ n,
    Eqv (esum (fun a => X a * R0 a) n)
      (esum (fun a => X a * (R0 a + -(G a * Φ))) n + esum (fun a => X a * G a) n * Φ)
  | 0 => CE.eqv [Φ] (e1 := .const 0) (e2 := .add (.const 0) (.mul (.const 0) (.var 0)))
      (fun v => by cering) (fun v => by cering)
  | n + 1 => by
    refine eqv_trans (add_respects (esum_splitZ41 X R0 G Φ n) (eqv_refl _)) ?_
    exact CE.eqv [esum (fun a => X a * (R0 a + -(G a * Φ))) n, esum (fun a => X a * G a) n, X n, R0 n, G n, Φ]
      (e1 := .add (.add (.var 0) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 3)))
      (e2 := .add (.add (.var 0) (.mul (.var 2) (.add (.var 3) (.neg (.mul (.var 4) (.var 5))))))
        (.mul (.add (.var 1) (.mul (.var 2) (.var 4))) (.var 5))) (fun v => by cering) (fun v => by cering)

theorem esum_normZ41 (f : Nat → Cx) (ε : R) (hε : ∀ a, a < 41 → R.Le (norm (f a)) ε) :
    ∀ n, n ≤ 41 → R.Le (norm (esum f n)) (R.ofQ (mq n) * ε)
  | 0, _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _))) (R.le_of_eqv (RE.eqv [ε] (e1 := .const 0)
      (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qrc))
  | n + 1, hn => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (esum_normZ41 f ε hε n (by omega))
      (hε n (by omega))) (R.le_of_eqv (RE.eqv [ε] (e1 := .add (.mul (.const (mq n)) (.var 0)) (.var 0))
        (e2 := .mul (.const (mq (n + 1))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num,
            mul_den]; push_cast; ring)))

theorem norm_chiZ41 (a : Nat) : R.Le (norm (ofZ (chi41v a))) (R.ofQ (mq 1)) := by
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_ofQ_eqv _))) (R.ofQ_le ?_)
  have h := chi41_bdZ41d a
  unfold Q.Le Q.abs ofInt mq; simp only
  generalize chi41v a = z at h
  rcases h with ⟨h1, h2⟩
  have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases this with rfl | rfl | rfl <;> decide

/-! ## Small reals -/

theorem eqv_zero_of_smallZ41 {z : Cx} (h : ∀ e, R.Le (norm z) (R.ofQ (invSucc e))) : Eqv z (ofR (R.ofQ 0)) :=
  eqv_zero_of_norm (R.le_of_le_add_small (c := 1) fun n => R.le_trans (h n) (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc n)) (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) * invSucc n))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc ofInt; simp only [add_num, add_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; ring)))

/-- `E·X = 1`, `X ≥ U+1` give `E ≤ 1/(U+1)`. -/
theorem le_inv_ofZ41 {E X : R} {U : Nat} (hE : R.Le (R.ofQ 0) E) (hEX : R.Eqv (E * X) (R.ofQ 1))
    (hX : R.Le (R.ofQ (mq (U + 1))) X) : R.Le E (R.ofQ (invSucc U)) := by
  have h1 : R.Le (R.ofQ 1) (X * R.ofQ (invSucc U)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const (mq (U + 1))) (.const (invSucc U)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring))
      (R.mul_le_mul_nonneg hX (R.ofQ_le (invSucc_nonneg _)))
  refine R.le_trans (le_mul_ge_one hE h1) (R.le_of_eqv ?_)
  refine R.eqv_trans (RE.eqv [E, X] (e1 := .mul (.var 0) (.mul (.var 1) (.const (invSucc U))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.const (invSucc U))) fun v => by qring) (R.eqv_trans
      (R.mul_respects hEX (R.eqv_refl _)) (RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc U)))
        (e2 := .const (invSucc U)) fun v => by simp only [RE.ev]; qeq))

/-- `E·X = 1`, `0 ≤ E`, `X ≤ N+1` give `E ≥ 1/(N+1)`. -/
theorem ge_inv_ofZ41 {E X : R} {N : Nat} (hE : R.Le (R.ofQ 0) E) (hEX : R.Eqv (E * X) (R.ofQ 1))
    (hX : R.Le X (R.ofQ (mq (N + 1)))) : R.Le (R.ofQ (invSucc N)) E := by
  have e1 : R.Eqv (R.ofQ (invSucc N)) (R.ofQ (invSucc N) * (E * X)) :=
    R.eqv_trans (RE.eqv [] (e1 := .const (invSucc N)) (e2 := .mul (.const (invSucc N)) (.const 1)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; ring) (R.mul_respects (R.eqv_refl _) (R.eqv_symm hEX))
  refine R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _))
    (R.mul_le_mul_left' hE hX)) (R.le_of_eqv ?_))
  exact RE.eqv [E] (e1 := .mul (.const (invSucc N)) (.mul (.var 0) (.const (mq (N + 1))))) (e2 := .var 0)
    fun v => by simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
      invSucc]; push_cast; ring

/-! ## Dividing by the Gauss sum -/

theorem expinvZ41 (x : R) : R.Eqv (R.exp x * R.exp (-x)) (R.ofQ 1) := R.exp_mul_exp_neg x

/-- **From `S = τ·(e^{lB}/41)·P` to `‖P‖ ≤ ‖τ‖‖S‖`** (`τ² = 41`). -/
theorem tau_divZ41 {P S : Cx} (h : Eqv S (tauGc 40 chi41v * (ofR (R.exp (lB + -R.lnat 40)) * P))) :
    R.Le (norm P) (norm (tauGc 40 chi41v) * norm S) := by
  have hcd : Eqv (ofR (R.exp (R.lnat 40 + -lB)) * ofR (R.exp (lB + -R.lnat 40))) (ofR (R.ofQ 1)) :=
    eqv_trans (ofR_mulZ41 _ _) (ofR_respects' (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_respects
      (RE.eqv [lB, R.lnat 40] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0))))
        fun v => by qrc))) (R.exp_mul_exp_neg _)))
  have h41 : Eqv (ofR (R.ofQ (invSucc 40)) * ofR (R.ofQ (mq 41))) (ofR (R.ofQ 1)) :=
    eqv_trans (ofR_mulZ41 _ _) (ofR_respects' (RE.eqv [] (e1 := .mul (.const (invSucc 40)) (.const (mq 41)))
      (e2 := .const 1) fun v => by simp only [RE.ev]; decide))
  have eS : Eqv (tauGc 40 chi41v * S) (ofR (R.ofQ (mq 41)) * (ofR (R.exp (lB + -R.lnat 40)) * P)) := by
    refine eqv_trans (mul_respects (eqv_refl _) h) (eqv_trans ?_ (mul_respects tau41_sq (eqv_refl _)))
    exact CE.eqv [tauGc 40 chi41v, ofR (R.exp (lB + -R.lnat 40)) * P]
      (e1 := .mul (.var 0) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1))
      (fun v => by cering) (fun v => by cering)
  have eP : Eqv P ((ofR (R.exp (R.lnat 40 + -lB)) * ofR (R.ofQ (invSucc 40))) * (tauGc 40 chi41v * S)) := by
    refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) eS) ?_)
    refine eqv_trans (CE.eqv [ofR (R.exp (R.lnat 40 + -lB)), ofR (R.ofQ (invSucc 40)), ofR (R.ofQ (mq 41)),
      ofR (R.exp (lB + -R.lnat 40)), P]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 3) (.var 4))))
      (e2 := .mul (.mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))
      (fun v => by cering) (fun v => by cering)) ?_
    refine eqv_trans (mul_respects (mul_respects hcd h41) (eqv_refl _)) ?_
    exact CE.eqv [P] (e1 := .mul (.mul (.const 1) (.const 1)) (.var 0)) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering)
  have hd : R.Le (R.exp (R.lnat 40 + -lB)) (R.ofQ (mq 41)) :=
    R.le_trans (R.exp_mono (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg lB_nonneg))
      (R.le_of_eqv (RE.eqv [R.lnat 40] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc))))
      (R.le_of_eqv (R.exp_lnat 40))
  have hK : R.Le (norm (ofR (R.exp (R.lnat 40 + -lB)) * ofR (R.ofQ (invSucc 40)))) (R.ofQ 1) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _)
      (R.abs_of_nonneg (R.exp_nonneg _)))) hd) (norm_ofRinv 40) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
      (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq 41)) (.const (invSucc 40))) (e2 := .const 1) fun v => by
      simp only [RE.ev]; decide
  refine R.le_trans (R.le_of_eqv (norm_respects eP)) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (R.mul_le_mul_nonneg hK (norm_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv [norm (tauGc 40 chi41v * S)]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq)) (norm_mul_le _ _))))

/-! ## The assembly -/

/-- **The cusp limits** at the forty cusps `4a/41`, as a hypothesis. -/
abbrev CuspZ41 : Prop := ∀ a0 : Nat, 1 ≤ a0 → a0 ≤ 40 → ∀ e : Nat, ∃ T : Nat, ∀ (t : R) (k : Nat),
  R.Le (R.ofQ (invSucc k)) t → R.Le t (R.ofQ (invSucc T)) →
  R.Le (norm (RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a0) * invSucc 40))⟩ +
    -(gZ41 (K41.kappa a0 41) * PhZ41))) (R.ofQ (invSucc e))

/-- One modulus for all forty cusps. -/
theorem cusp_unifZ41 (hcusp : CuspZ41) (e : Nat) : ∀ n, ∃ T : Nat, ∀ a0, 1 ≤ a0 → a0 < n → a0 ≤ 40 →
    ∀ (t : R) (k : Nat), R.Le (R.ofQ (invSucc k)) t → R.Le t (R.ofQ (invSucc T)) →
    R.Le (norm (RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a0) * invSucc 40))⟩ +
      -(gZ41 (K41.kappa a0 41) * PhZ41))) (R.ofQ (invSucc e))
  | 0 => ⟨0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨T1, h1⟩ := cusp_unifZ41 hcusp e n
    by_cases hn : 1 ≤ n ∧ n ≤ 40
    · obtain ⟨T2, h2⟩ := hcusp n hn.1 hn.2 e
      refine ⟨T1 + T2, fun a0 ha1 ha2 ha3 t k hk ht => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha2) with h | h
      · exact h1 a0 ha1 h ha3 t k hk (R.le_trans ht (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
      · subst h; exact h2 t k hk (R.le_trans ht (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
    · refine ⟨T1, fun a0 ha1 ha2 ha3 t k hk ht => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha2) with h | h
      · exact h1 a0 ha1 h ha3 t k hk ht
      · subst h; exact absurd ⟨ha1, ha3⟩ hn

/-- The twisted sum at height `t`. -/
abbrev SigZ41 (k : Nat) (t : R) : Cx :=
  esum (fun a => ofZ (chi41v a) * RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a) * invSucc 40))⟩) 41

/-- **Near the real axis the twisted sum is small**: `Σ_a χ(a)R(t − 4ai/41) = Σ_a χ(a)(R(…) − κₐΦ̂) + S₄₁Φ̂`. -/
theorem sig_smallZ41 {e1 T : Nat} (hT : ∀ a0, 1 ≤ a0 → a0 < 41 → a0 ≤ 40 →
    ∀ (t : R) (k : Nat), R.Le (R.ofQ (invSucc k)) t → R.Le t (R.ofQ (invSucc T)) →
    R.Le (norm (RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a0) * invSucc 40))⟩ +
      -(gZ41 (K41.kappa a0 41) * PhZ41))) (R.ofQ (invSucc e1)))
    {t : R} {k : Nat} (hk : R.Le (R.ofQ (invSucc k)) t) (ht : R.Le t (R.ofQ (invSucc T))) :
    R.Le (norm (SigZ41 k t)) (R.ofQ (mq 41) * R.ofQ (invSucc e1) + R.ofQ 0) := by
  have hsp := esum_splitZ41 (fun a => ofZ (chi41v a))
    (fun a => RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a) * invSucc 40))⟩)
    (fun a => gZ41 (K41.kappa a 41)) PhZ41 41
  have h0 : Eqv (SgZ41 41 * PhZ41) (ofR (R.ofQ 0)) :=
    eqv_trans (mul_respects SgZ41_zero (eqv_refl _)) (zero_mul_eqv _)
  have hb := esum_normZ41 (fun a => ofZ (chi41v a) * (RZ41 (CF.aN CF.W32) aN_W32_bd k
    ⟨t, R.ofQ (-(mq (4 * a) * invSucc 40))⟩ + -(gZ41 (K41.kappa a 41) * PhZ41))) (R.ofQ (invSucc e1))
    (fun a ha => by
      by_cases ha0 : a = 0
      · subst ha0
        have hc0 : chi41v 0 = 0 := by decide
        dsimp only
        rw [hc0]
        exact R.le_trans (R.le_of_eqv (norm_zero_eqv (ofZ_zero_mul _))) (R.ofQ_le (invSucc_nonneg _))
      · refine R.le_trans (norm_mul_le_of (norm_chiZ41 a)) (R.le_trans (R.mul_le_mul_left'
          (R.ofQ_le (ofInt_nonneg _)) (hT a (by omega) ha (by omega) t k hk ht)) (R.le_of_eqv ?_))
        exact RE.eqv [] (e1 := .mul (.const (mq 1)) (.const (invSucc e1))) (e2 := .const (invSucc e1))
          fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; ring)
    41 (Nat.le_refl _)
  exact R.le_trans (R.le_of_eqv (norm_respects hsp)) (R.le_trans (norm_add_le _ _)
    (R.add_le_add hb (R.le_of_eqv (norm_zero_eqv h0))))

theorem qfinZ41 (X e : Nat) :
    Q.Le (mq X * (mq 41 * invSucc (41 * X * (2 * e + 2)))) (invSucc (2 * e + 1)) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  have h : (1 : Int) * (1 * (1 * (41 * (X : Int) * (2 * (e : Int) + 2) + 1))) =
      (X : Int) * (41 * 1) * (2 * (e : Int) + 1 + 1) + 1 := by ring
  rw [h]; exact Int.le_add_of_nonneg_right (by decide)

/-- **`P(0) = 0`** for `y² = x³ − 1681x`, from the cusp limits. -/
theorem P0_zeroZ41 (hcusp : CuspZ41) :
    Eqv (PZ41 c41 c41_bd (R.lnat 40) (R.ofQ 0)) (ofR (R.ofQ 0)) := by
  have h2 : Eqv (PZ41 c41 c41_bd (R.lnat 40) (R.ofQ 0) + PZ41 c41 c41_bd (R.lnat 40) (R.ofQ 0)) (ofR (R.ofQ 0)) := by
    refine eqv_zero_of_smallZ41 fun e => ?_
    obtain ⟨T, hT⟩ := cusp_unifZ41 hcusp (41 * cxM (tauGc 40 chi41v) * (2 * e + 2)) 41
    obtain ⟨N, hN⟩ := PZ41_small41 c41 c41_bd (2 * e + 1)
    have hPu := hN (R.ofQ (mq (T + N))) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_left N T))))
    generalize hu : R.ofQ (mq (T + N)) = u at hPu
    have hc0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * R.lnat 1) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.lnat_nonneg 1)
    -- the height `t = 4e^{−u}/√53792`
    have hup : R.Le (tZ41d (-u)) (R.ofQ (invSucc T)) := by
      have h1 : R.Le (tZ41d (-u)) (R.exp (-u)) :=
        R.exp_mono (R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.lnat_nonneg 40)))
          (R.neg_le_neg hc0)) (R.le_of_eqv (RE.eqv [u] (e1 := .add (.add (.neg (.var 0)) (.neg (.const 0)))
            (.neg (.const 0))) (e2 := .neg (.var 0)) fun v => by qrc)))
      have hX : R.Le (R.ofQ (mq (T + N + 1))) (R.exp u) := by
        refine R.le_trans (R.le_of_eqv ?_) (one_add_le_exp' u)
        rw [← hu]
        exact RE.eqv [] (e1 := .const (mq (T + N + 1))) (e2 := .add (.const 1) (.const (mq (T + N)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; ring
      exact R.le_trans h1 (R.le_trans (le_inv_ofZ41 (R.exp_nonneg _) (exp_neg_inv u) hX)
        (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
    have hlo : R.Le (R.ofQ (invSucc (eB (T + N + 42)))) (tZ41d (-u)) := by
      have hEX : R.Eqv (tZ41d (-u) * R.exp (u + R.lnat 40 + R.ofQ (invSucc 1) * R.lnat 1)) (R.ofQ 1) :=
        R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_respects (RE.eqv [u, R.lnat 40, R.lnat 1]
          (e1 := .add (.add (.var 0) (.var 1)) (.mul (.const (invSucc 1)) (.var 2)))
          (e2 := .neg (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.neg (.mul (.const (invSucc 1)) (.var 2)))))
          fun v => by qrc))) (R.exp_mul_exp_neg _)
      have hX : R.Le (R.exp (u + R.lnat 40 + R.ofQ (invSucc 1) * R.lnat 1)) (R.ofQ (mq (eB (T + N + 42) + 1))) := by
        refine R.le_trans (R.exp_mono ?_) (R.le_mq_up (exp_le_eB (T + N + 42)) (Nat.le_succ _))
        have hl1 : R.Le (R.ofQ (invSucc 1) * R.lnat 1) (R.ofQ (mq 2)) :=
          R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.lnat_le_nat 1)) (R.le_trans
            (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))
        rw [← hu]
        refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.lnat_le_nat 40)) hl1) (R.le_of_eqv ?_)
        exact RE.eqv [] (e1 := .add (.add (.const (mq (T + N))) (.const (mq 40))) (.const (mq 2)))
          (e2 := .const (mq (T + N + 42))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; ring
      exact ge_inv_ofZ41 (R.exp_nonneg _) hEX hX
    have tw := twistZ41 (-u) (eB (T + N + 42)) hlo
    have hS := sig_smallZ41 hT hlo hup
    have hPm := tau_divZ41 tw
    have hfold := PZ41_fold41 u
    refine R.le_trans (R.le_of_eqv (norm_respects (eqv_symm hfold))) (R.le_trans (norm_add_le _ _) ?_)
    refine R.le_trans (R.add_le_add (R.le_trans hPm (rmul_le2 (norm_le_cxM _) hS (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg _))) hPu) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add
        (R.ofQ_le (qfinZ41 (cxM (tauGc 40 chi41v)) e)) (R.le_refl (R.ofQ (invSucc (2 * e + 1))))) (R.le_of_eqv ?_)))
    · exact RE.eqv [] (e1 := .add (.mul (.const (mq (cxM (tauGc 40 chi41v)))) (.add (.mul (.const (mq 41))
          (.const (invSucc (41 * cxM (tauGc 40 chi41v) * (2 * e + 2))))) (.const 0))) (.const (invSucc (2 * e + 1))))
        (e2 := .add (.const (mq (cxM (tauGc 40 chi41v)) * (mq 41 * invSucc (41 * cxM (tauGc 40 chi41v) * (2 * e + 2)))))
          (.const (invSucc (2 * e + 1)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; ring
    · exact RE.eqv [] (e1 := .add (.const (invSucc (2 * e + 1))) (.const (invSucc (2 * e + 1))))
        (e2 := .const (invSucc e)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; ring
  refine eqv_trans (CE.eqv [PZ41 c41 c41_bd (R.lnat 40) (R.ofQ 0)] (e1 := .var 0)
    (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (fun v => by cering) (fun v => by cering)) ?_
  exact eqv_trans (mul_respects (eqv_refl _) h2) (mul_zero_eqv _)

/-- **`I(1) = 0`** for `y² = x³ − 1681x`, from the forty cusp limits. -/
theorem IvC41_one_zero_of_cusp (hcusp : CuspZ41) : Eqv (IvC41 c41 c41_bd oneB) (ofR (R.ofQ 0)) :=
  eqv_trans (IvC41_one_PZ41 c41 c41_bd) (P0_zeroZ41 hcusp)

end TDLean.Millennium.BSD.MCx
