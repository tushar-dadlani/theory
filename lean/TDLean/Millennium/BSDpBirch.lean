/-
  TDLean.Millennium.BSDpBirch -- **Birch's formula for `L(E_p, 1)`, `E_p : y² = x³ − p²x`, uniformly in the odd
  prime `p`**, choice-free.

  For an odd prime `p` with root number `ε_p = rootNP p = 1`, with `τ_p = Σ_{a<p} χ_p(a) e(a/p)` (`τ_p² = χ_p(−1) p`,
  `tauP_sq`), `β/p = e^{lB − log p}` and Birch's Gaussian-integer sum `S_p = Σ_{a<p} (a/p) κ(4a/p)` (`K41.S p`,
  computable):

    **`birchP`**: `τ_p · (β/p) · Λ_p(1) = S_p · Φ̂`,

  where `Λ_p(1) = I(1) + I(2 − 1)` is the completed `L`-function of `E_p` at the centre (`LamP`, `BSDpCx`) and
  `Φ̂ = e^{lB} Λ_{32}(1)` (`PhZ41`) the Fricke constant of `32a2`, with `Re Φ̂ ≥ 1/4`, `Im Φ̂ = 0` (`PhZ41_re`).
  Proof: `Λ_p(1) = 2P(0)` (`IvCP_one_PZ`), `2P(0) = P(−u) + P(u)` (the theta transformation, `PZ_foldP`),
  `P(u) → 0` (`PZ_smallP`), and by Birch's twist (`twistP`) `τ (β/p) P(−u) = Σ_a χ_p(a) R(t − 4ai/p)`, which tends
  to `Σ_a χ_p(a) κ(4a/p) Φ̂ = S_p Φ̂` as `u → ∞` (the cusp limits `cuspP`).

  Consequences (`τ_p` and `β/p` are invertible, `Φ̂` is apart from `0`):
  * **`LamP_one_zero_iff`**: `Λ_p(1) = 0 ↔ S_p = 0`;
  * **`LamP_one_apart`**: `S_p ≠ 0 → Λ_p(1)` is apart from `0` (an explicit lower bound for `‖Λ_p(1)‖`);
  * sanity: `p = 41` (`S₄₁ = 0`, `Λ₄₁(1) = 0`, `LamP_one_zero41`) and `p = 3` (`S₃ = 4i ≠ 0`, `Λ₃(1) ≠ 0`,
    `LamP_one_apart3`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx11
import TDLean.Millennium.BSDLOneCx2
import TDLean.Millennium.BSDpZeroCx2
import TDLean.Millennium.BSDpZeroCx3
import TDLean.Millennium.BSDpZeroCx4
import TDLean.Millennium.BSDpTheta41

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSimpArgs false

/-! ## The Fricke constant `Φ̂` of `32a2` is apart from `0` -/

theorem P32_termP (m : Nat) :
    Eqv (wPZ41 (R.ofQ 0) m * qB (CF.aN CF.W32) (R.ofQ 0 + -R.ofQ 0) m) (rhoT (CF.aN CF.W32) m) := by
  have eX : R.Eqv (R.exp (Lb m) * R.exp (R.ofQ 0 + -R.ofQ 0)) (R.exp (Lb m)) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_respects (RE.eqv []
      (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)) R.exp_zero))
      (RE.eqv [R.exp (Lb m)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc)
  have eE1 : Eqv (exp (-ofR (R.exp (Lb m) * R.exp (R.ofQ 0 + -R.ofQ 0)))) (ofR (R.exp (-R.exp (Lb m)))) :=
    eqv_trans (exp_respects (neg_respects (ofR_respects' eX))) (eqv_trans (exp_respects (neg_ofR' _)) (exp_ofR _))
  have eW : Eqv (wPZ41 (R.ofQ 0) m) (ofR (R.exp (-Lb m))) :=
    ofR_respects' (R.exp_respects (RE.eqv [Lb m] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
      fun v => by qrc))
  refine eqv_trans (mul_respects eW (mul_respects (eqv_refl _) eE1)) ?_
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (ofR_mulB _ _))
  exact CE.eqv [ofZ (CF.aN CF.W32 (m + 1)), ofR (R.exp (-R.exp (Lb m))), ofR (R.exp (-Lb m))]
    (e1 := .mul (.var 2) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

/-- `P_{32}(0) = I_{32}(1)`. -/
theorem P32_eqP : Eqv (PZ41 (CF.aN CF.W32) aN_W32_bd (R.ofQ 0) (R.ofQ 0)) (IvC (CF.aN CF.W32) aN_W32_bd oneB) :=
  eqv_trans (dLim_congr _ _ P32_termP) (eqv_symm I1_W32)

/-- **`Φ̂ = e^{lB} Λ_{32}(1)`**. -/
theorem Ph_LamEP : Eqv PhZ41 (ofR (R.exp lB) * TDLean.Millennium.BSD.MCx.LamE oneB) := by
  unfold PhZ41
  exact mul_respects (eqv_refl _) (eqv_trans (add_respects P32_eqP P32_eqP) (eqv_symm LamE_one))

/-- **`Re Φ̂ ≥ 1/4`** and **`Im Φ̂ = 0`**. -/
theorem PhZ41_re : R.Le (R.ofQ (invSucc 3)) PhZ41.re ∧ R.Eqv PhZ41.im (R.ofQ 0) := by
  have e := Ph_LamEP
  have hge := LamE_one_ge
  have him := LamE_one_im
  generalize TDLean.Millennium.BSD.MCx.LamE oneB = L at e hge him
  have h1 : R.Le (R.ofQ 1) (R.exp lB) := R.one_le_exp lB_nonneg
  have hre : R.Eqv PhZ41.re (R.exp lB * L.re) :=
    R.eqv_trans e.1 (RE.eqv [R.exp lB, L.re, L.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
      (e2 := .mul (.var 0) (.var 1)) fun v => by qrc)
  refine ⟨R.le_trans ?_ (R.le_of_eqv (R.eqv_symm hre)), ?_⟩
  · refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .mul (.const 1) (.const (invSucc 3)))
      fun v => by simp only [RE.ev]; decide)) (rmul_le2 h1 hge (R.exp_nonneg _) (R.ofQ_le (invSucc_nonneg _)))
  · refine R.eqv_trans e.2 (R.eqv_trans (RE.eqv [R.exp lB, L.re, L.im]
      (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))) (e2 := .mul (.var 0) (.var 2)) fun v => by qrc)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) him) (RE.eqv [R.exp lB] (e1 := .mul (.var 0) (.const 0))
        (e2 := .const 0) fun v => by qrc)))

/-! ## Birch's sum `S_p` in the tower -/

theorem legP_eq {q r : Nat} (hr : r < q + 1) : K41.leg r (q + 1) = chiP (q + 1) r := by
  unfold K41.leg chiP
  rw [Nat.mod_eq_of_lt hr]

/-- The tower sum `Σ_{a<n} χ_p(a) κ(4a/p)`. -/
abbrev SgP (q n : Nat) : Cx := esum (fun a => ofZ (chiP (q + 1) a) * gZ41 (K41.kappa a (q + 1))) n

theorem Ssum_esumP (q : Nat) : ∀ m, m ≤ q → Eqv (gZ41 (K41.Ssum (q + 1) m)) (SgP q (m + 1))
  | 0, _ => by
    show Eqv (gZ41 (0, 0)) (ofR (R.ofQ 0) + ofZ (chiP (q + 1) 0) * gZ41 (K41.kappa 0 (q + 1)))
    rw [chiP_zeroP]
    exact ⟨RE.eqv [(gZ41 (K41.kappa 0 (q + 1))).re, (gZ41 (K41.kappa 0 (q + 1))).im] (e1 := .const (ofInt 0))
        (e2 := .add (.const 0) (.add (.mul (.const (ofInt 0)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
        fun v => by qrc,
      RE.eqv [(gZ41 (K41.kappa 0 (q + 1))).re, (gZ41 (K41.kappa 0 (q + 1))).im] (e1 := .const (ofInt 0))
        (e2 := .add (.const 0) (.add (.mul (.const (ofInt 0)) (.var 1)) (.mul (.const 0) (.var 0))))
        fun v => by qrc⟩
  | m + 1, hm => by
    have ih := Ssum_esumP q m (by omega)
    show Eqv (gZ41 ((K41.Ssum (q + 1) m).1 + K41.leg (m + 1) (q + 1) * (K41.kappa (m + 1) (q + 1)).1,
      (K41.Ssum (q + 1) m).2 + K41.leg (m + 1) (q + 1) * (K41.kappa (m + 1) (q + 1)).2))
      (SgP q (m + 1) + ofZ (chiP (q + 1) (m + 1)) * gZ41 (K41.kappa (m + 1) (q + 1)))
    rw [legP_eq (by omega)]
    exact eqv_trans (gZ41_step _ _ _) (add_respects ih (eqv_refl _))

/-- **`S_p = Σ_{a<p} χ_p(a) κ(4a/p)`** in the tower. -/
theorem SgP_S (q : Nat) : Eqv (gZ41 (K41.S (q + 1))) (SgP q (q + 1)) := by
  show Eqv (gZ41 (K41.Ssum (q + 1) (q + 1 - 1))) _
  rw [Nat.add_sub_cancel]
  exact Ssum_esumP q q (Nat.le_refl _)

/-! ## Finite sums and small numbers -/

theorem esum_normP (f : Nat → Cx) (ε : R) (n : Nat) (hε : ∀ a, a < n → R.Le (norm (f a)) ε) :
    ∀ m, m ≤ n → R.Le (norm (esum f m)) (R.ofQ (mq m) * ε)
  | 0, _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _))) (R.le_of_eqv (RE.eqv [ε] (e1 := .const 0)
      (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qrc))
  | m + 1, hm => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (esum_normP f ε n hε m (by omega))
      (hε m (by omega))) (R.le_of_eqv (RE.eqv [ε] (e1 := .add (.mul (.const (mq m)) (.var 0)) (.var 0))
        (e2 := .mul (.const (mq (m + 1))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num,
            mul_den]; push_cast; ring)))

theorem norm_chiP (p a : Nat) : R.Le (norm (ofZ (chiP p a))) (R.ofQ (mq 1)) :=
  ofZ_le1 (chiP_bdZp p a).1 (chiP_bdZp p a).2

theorem qfinP (X e : Nat) : Q.Le (mq X * invSucc (X * (2 * e + 2))) (invSucc (2 * e + 1)) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  have h : (1 : Int) * (1 * ((X : Int) * (2 * (e : Int) + 2) + 1)) = (X : Int) * (2 * (e : Int) + 1 + 1) + 1 := by ring
  have h' : (X : Int) * 1 * (2 * (e : Int) + 1 + 1) = (X : Int) * (2 * (e : Int) + 1 + 1) := by ring
  rw [h, h']; exact Int.le_add_of_nonneg_right (by decide)

/-! ## The Gauss sum is invertible -/

theorem chiP_m1sq {q : Nat} (h3 : 3 ≤ q + 1) : chiP (q + 1) q * chiP (q + 1) q = 1 := by
  have hz : chiP (q + 1) q ≠ 0 := by
    unfold chiP; rw [if_neg (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    split <;> decide
  rcases chiP_valsP (q + 1) q with h | h | h
  · rw [h]; decide
  · exact absurd h hz
  · rw [h]; decide

/-- `(χ(−1)/p) · τ² = 1`. -/
theorem tau_invP {q : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) :
    Eqv ((ofZ (chiP (q + 1) q) * ofR (R.ofQ (invSucc q))) * (tauGc q (chiP (q + 1)) * tauGc q (chiP (q + 1))))
      (ofR (R.ofQ 1)) := by
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (tauP_sq hp h3) (ofZ_mul _ _))) ?_
  have hc := chiP_m1sq h3
  have e1 : Eqv (ofZ (chiP (q + 1) q) * ofZ (chiP (q + 1) q)) (ofR (R.ofQ 1)) := by
    refine eqv_trans (eqv_symm (ofZ_mul _ _)) ?_
    rw [hc]; exact ofZ_one
  have e2 : Eqv (ofR (R.ofQ (invSucc q)) * ofZ ((q + 1 : Nat) : Int)) (ofR (R.ofQ 1)) :=
    eqv_trans (ofR_mulZ41 _ _) (ofR_respects' (RE.eqv [] (e1 := .mul (.const (invSucc q)) (.const (ofInt ((q + 1 : Nat) : Int))))
      (e2 := .const 1) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc ofInt; simp only [mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring))
  refine eqv_trans (CE.eqv [ofZ (chiP (q + 1) q), ofR (R.ofQ (invSucc q)), ofZ ((q + 1 : Nat) : Int)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects e1 e2) ?_
  exact CE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) (fun v => by cering') (fun v => by cering')

/-- `e^{lB − log p} e^{log p − lB} = 1`. -/
theorem cB_invP (q : Nat) : Eqv (ofR (R.exp (R.lnat q + -lB)) * ofR (R.exp (lB + -R.lnat q))) (ofR (R.ofQ 1)) :=
  eqv_trans (ofR_mulZ41 _ _) (ofR_respects' (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_respects
    (RE.eqv [lB, R.lnat q] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0))))
      fun v => by qrc))) (R.exp_mul_exp_neg _)))

/-- Dividing by `τ c`. -/
theorem div_tcP {K τ c' c X Y : Cx} (hK : Eqv (K * (τ * τ)) (ofR (R.ofQ 1))) (hc : Eqv (c' * c) (ofR (R.ofQ 1)))
    (h : Eqv (τ * (c * X)) Y) : Eqv X ((c' * (K * τ)) * Y) := by
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (eqv_symm h)) ?_)
  refine eqv_trans (CE.eqv [K, τ, c', c, X] (e1 := .mul (.mul (.var 2) (.mul (.var 0) (.var 1))) (.mul (.var 1)
    (.mul (.var 3) (.var 4)))) (e2 := .mul (.mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 3)))
      (.var 4)) (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects (mul_respects hK hc) (eqv_refl _)) ?_
  exact CE.eqv [X] (e1 := .mul (.mul (.const 1) (.const 1)) (.var 0)) (e2 := .var 0)
    (fun v => by cering) (fun v => by cering)

/-! ## The limit -/

/-- One modulus for all the cusps `4a/p`, `1 ≤ a ≤ q`. -/
theorem cusp_unifP (q e : Nat) : ∀ n, ∃ T : Nat, ∀ a0, 1 ≤ a0 → a0 < n → a0 ≤ q →
    ∀ (t : R) (k : Nat), R.Le (R.ofQ (invSucc k)) t → R.Le t (R.ofQ (invSucc T)) →
    R.Le (norm (RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a0) * invSucc q))⟩ +
      -(gZ41 (K41.kappa a0 (q + 1)) * PhZ41))) (R.ofQ (invSucc e))
  | 0 => ⟨0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨T1, h1⟩ := cusp_unifP q e n
    obtain ⟨T2, h2⟩ := cuspP q n e
    refine ⟨T1 + T2, fun a0 ha1 ha2 ha3 t k hk ht => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha2) with h | h
    · exact h1 a0 ha1 h ha3 t k hk (R.le_trans ht (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
    · subst h; exact h2 t k hk (R.le_trans ht (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))

/-- The twisted sum at height `t`. -/
abbrev SigP (q k : Nat) (t : R) : Cx :=
  esum (fun a => ofZ (chiP (q + 1) a) * RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a) * invSucc q))⟩) (q + 1)

/-- The twisted sum minus its cusp limit `S_p Φ̂`. -/
abbrev EsP (q k : Nat) (t : R) : Cx :=
  esum (fun a => ofZ (chiP (q + 1) a) * (RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a) * invSucc q))⟩ +
    -(gZ41 (K41.kappa a (q + 1)) * PhZ41))) (q + 1)

theorem es_smallP {q e1 T : Nat} (hT : ∀ a0, 1 ≤ a0 → a0 < q + 1 → a0 ≤ q →
    ∀ (t : R) (k : Nat), R.Le (R.ofQ (invSucc k)) t → R.Le t (R.ofQ (invSucc T)) →
    R.Le (norm (RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a0) * invSucc q))⟩ +
      -(gZ41 (K41.kappa a0 (q + 1)) * PhZ41))) (R.ofQ (invSucc e1)))
    {t : R} {k : Nat} (hk : R.Le (R.ofQ (invSucc k)) t) (ht : R.Le t (R.ofQ (invSucc T))) :
    R.Le (norm (EsP q k t)) (R.ofQ (mq (q + 1)) * R.ofQ (invSucc e1)) := by
  refine esum_normP _ _ (q + 1) (fun a ha => ?_) (q + 1) (Nat.le_refl _)
  by_cases ha0 : a = 0
  · subst ha0
    rw [chiP_zeroP]
    exact R.le_trans (R.le_of_eqv (norm_zero_eqv (ofZ_zero_mul _))) (R.ofQ_le (invSucc_nonneg _))
  · refine R.le_trans (norm_mul_le_of (norm_chiP _ a)) (R.le_trans (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) (hT a (by omega) ha (by omega) t k hk ht)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq 1)) (.const (invSucc e1))) (e2 := .const (invSucc e1))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; ring

/-- The heights `t = 4e^{−u}/√(32p²)` lie in `[1/(eB(T+N+q+2)+1), 1/(T+1)]` for `u = T + N`. -/
theorem heightsP (q T N : Nat) :
    R.Le (tZp q (-R.ofQ (mq (T + N)))) (R.ofQ (invSucc T)) ∧
    R.Le (R.ofQ (invSucc (eB (T + N + q + 2)))) (tZp q (-R.ofQ (mq (T + N)))) := by
  generalize hu : R.ofQ (mq (T + N)) = u
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * R.lnat 1) :=
    R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.lnat_nonneg 1)
  constructor
  · have h1 : R.Le (tZp q (-u)) (R.exp (-u)) :=
      R.exp_mono (R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.lnat_nonneg q)))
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
  · have hEX : R.Eqv (tZp q (-u) * R.exp (u + R.lnat q + R.ofQ (invSucc 1) * R.lnat 1)) (R.ofQ 1) :=
      R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_respects (RE.eqv [u, R.lnat q, R.lnat 1]
        (e1 := .add (.add (.var 0) (.var 1)) (.mul (.const (invSucc 1)) (.var 2)))
        (e2 := .neg (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.neg (.mul (.const (invSucc 1)) (.var 2)))))
        fun v => by qrc))) (R.exp_mul_exp_neg _)
    have hX : R.Le (R.exp (u + R.lnat q + R.ofQ (invSucc 1) * R.lnat 1)) (R.ofQ (mq (eB (T + N + q + 2) + 1))) := by
      refine R.le_trans (R.exp_mono ?_) (R.le_mq_up (exp_le_eB (T + N + q + 2)) (Nat.le_succ _))
      have hl1 : R.Le (R.ofQ (invSucc 1) * R.lnat 1) (R.ofQ (mq 2)) :=
        R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.lnat_le_nat 1)) (R.le_trans
          (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))
      rw [← hu]
      refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.lnat_le_nat q)) hl1) (R.le_of_eqv ?_)
      exact RE.eqv [] (e1 := .add (.add (.const (mq (T + N))) (.const (mq q))) (.const (mq 2)))
        (e2 := .const (mq (T + N + q + 2))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; ring
    exact ge_inv_ofZ41 (R.exp_nonneg _) hEX hX

/-- The algebra of the limit: `τc(P₀ + P₀) − SΦ̂ = (Σ − SgΦ̂) + τcP(u)` from `P(−u) + P(u) = 2P₀`,
  `τcP(−u) = Σ`, `Σ = E + Sg Φ̂`. -/
theorem lim_algP {τ c P0 Pm Pu Sig E Sg Y Φ : Cx} (hf : Eqv (Pm + Pu) (P0 + P0)) (htw : Eqv Sig (τ * (c * Pm)))
    (hsp : Eqv Sig (E + Sg * Φ)) (hY : Eqv Y (Sg * Φ)) :
    Eqv (τ * (c * (P0 + P0)) + -Y) (E + (τ * c) * Pu) := by
  refine eqv_trans (add_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm hf)))
    (neg_respects hY)) ?_
  have h2 : Eqv (τ * (c * Pm)) (E + Sg * Φ) := eqv_trans (eqv_symm htw) hsp
  refine eqv_trans (CE.eqv [τ, c, Pm, Pu, Sg, Φ] (e1 := .add (.mul (.var 0) (.mul (.var 1) (.add (.var 2) (.var 3))))
    (.neg (.mul (.var 4) (.var 5)))) (e2 := .add (.add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.neg (.mul (.var 4) (.var 5))))
      (.mul (.mul (.var 0) (.var 1)) (.var 3))) (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (add_respects (add_respects h2 (eqv_refl _)) (eqv_refl _)) ?_
  exact CE.eqv [E, Sg, Φ, τ * c * Pu] (e1 := .add (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.neg (.mul (.var 1) (.var 2))))
    (.var 3)) (e2 := .add (.var 0) (.var 3)) (fun v => by cering) (fun v => by cering)

/-- **Birch's formula, `p = q + 1`**: `τ_p · (β/p) · 2P(0) = S_p Φ̂`. -/
theorem birchQ {q : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (hε : rootNP (q + 1) = 1) :
    Eqv (tauGc q (chiP (q + 1)) * (ofR (R.exp (lB + -R.lnat q)) *
      (PZ41 (cP (q + 1)) (cP_bd (Nat.succ_pos q)) (R.lnat q) (R.ofQ 0) +
        PZ41 (cP (q + 1)) (cP_bd (Nat.succ_pos q)) (R.lnat q) (R.ofQ 0))))
      (gZ41 (K41.S (q + 1)) * PhZ41) := by
  have hfold := PZ_foldP hp h3 hε
  have hsmall := PZ_smallP (q + 1) (cP (q + 1)) (cP_bd (Nat.succ_pos q))
  rw [Nat.add_sub_cancel] at hfold hsmall
  generalize hτ : tauGc q (chiP (q + 1)) = τ at *
  generalize hc : ofR (R.exp (lB + -R.lnat q)) = c
  suffices h : Eqv (τ * (c * (PZ41 (cP (q + 1)) (cP_bd (Nat.succ_pos q)) (R.lnat q) (R.ofQ 0) +
      PZ41 (cP (q + 1)) (cP_bd (Nat.succ_pos q)) (R.lnat q) (R.ofQ 0))) + -(gZ41 (K41.S (q + 1)) * PhZ41))
      (ofR (R.ofQ 0)) by
    generalize τ * (c * (PZ41 (cP (q + 1)) (cP_bd (Nat.succ_pos q)) (R.lnat q) (R.ofQ 0) +
      PZ41 (cP (q + 1)) (cP_bd (Nat.succ_pos q)) (R.lnat q) (R.ofQ 0))) = X at h
    generalize gZ41 (K41.S (q + 1)) * PhZ41 = Y at h
    refine eqv_trans (CE.eqv [X, Y] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      (fun v => by cering) (fun v => by cering)) ?_
    exact eqv_trans (add_respects h (eqv_refl _)) (zero_add' _)
  refine eqv_zero_of_smallZ41 fun e => ?_
  obtain ⟨T, hT⟩ := cusp_unifP q ((q + 1) * (2 * e + 2)) (q + 1)
  obtain ⟨N, hN⟩ := hsmall (cxM (τ * c) * (2 * e + 2))
  have hPu := hN (R.ofQ (mq (T + N))) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_left N T))))
  obtain ⟨hup, hlo⟩ := heightsP q T N
  have tw := twistP hp h3 (-R.ofQ (mq (T + N))) (eB (T + N + q + 2)) hlo
  rw [hτ, hc] at tw
  have hS := es_smallP hT hlo hup
  have hsp := esum_splitZ41 (fun a => ofZ (chiP (q + 1) a))
    (fun a => RZ41 (CF.aN CF.W32) aN_W32_bd (eB (T + N + q + 2))
      ⟨tZp q (-R.ofQ (mq (T + N))), R.ofQ (-(mq (4 * a) * invSucc q))⟩)
    (fun a => gZ41 (K41.kappa a (q + 1))) PhZ41 (q + 1)
  have hY : Eqv (gZ41 (K41.S (q + 1)) * PhZ41) (SgP q (q + 1) * PhZ41) := mul_respects (SgP_S q) (eqv_refl _)
  have hal := lim_algP (hfold (R.ofQ (mq (T + N)))) tw hsp hY
  refine R.le_trans (R.le_of_eqv (norm_respects hal)) (R.le_trans (norm_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add hS (R.le_trans (norm_mul_le _ _) (rmul_le2 (norm_le_cxM _) hPu
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add
      (R.ofQ_le (qfinP (q + 1) e)) (R.ofQ_le (qfinP (cxM (τ * c)) e))) (R.le_of_eqv ?_)))
  · exact RE.eqv [] (e1 := .add (.mul (.const (mq (q + 1))) (.const (invSucc ((q + 1) * (2 * e + 2)))))
        (.mul (.const (mq (cxM (τ * c)))) (.const (invSucc (cxM (τ * c) * (2 * e + 2))))))
      (e2 := .add (.const (mq (q + 1) * invSucc ((q + 1) * (2 * e + 2))))
        (.const (mq (cxM (τ * c)) * invSucc (cxM (τ * c) * (2 * e + 2))))) fun _ => Q.eqv_refl _
  · exact RE.eqv [] (e1 := .add (.const (invSucc (2 * e + 1))) (.const (invSucc (2 * e + 1))))
      (e2 := .const (invSucc e)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; ring

/-! ## The Gauss sum in the variable `p` -/

/-- **`τ_p² = χ_p(−1)·p`** (`χ_p(−1) = χ_p(p − 1)`), for every odd prime `p`. -/
theorem tauP_sqP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) :
    Eqv (tauGc (p - 1) (chiP p) * tauGc (p - 1) (chiP p)) (ofZ (chiP p (p - 1) * (p : Int))) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact tauP_sq hp h3

/-- **`Σ_{a<p} χ_p(a) e(am/p) = χ_p(m)·τ_p`**, for every odd prime `p` and every `m`. -/
theorem gaussPP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (m : Nat) :
    Eqv (esum (fun a => ofZ (chiP p a) * eQ (p - 1) (m * a)) p) (ofZ (chiP p m) * tauGc (p - 1) (chiP p)) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact gaussP hp h3 m

/-! ## Birch's formula for `Λ_p(1)` -/

/-- `Λ(1) = I(1) + I(1)` for root number `1`. -/
theorem LamP_one_twoP (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B) :
    Eqv (LamP p 1 c hc oneB) (IvCP p c hc oneB + IvCP p c hc oneB) :=
  add_respects (eqv_refl _) (eqv_trans (oneMulP _) (IvCP_respects p c hc two_one_B))

/-- `Λ_p(1) = 2P(0)` (`p = q + 1`, root number `1`). -/
theorem LamP_one_PQ {q : Nat} (hε : rootNP (q + 1) = 1) :
    Eqv (LamP (q + 1) (rootNP (q + 1)) (cP (q + 1)) (cP_bd (Nat.succ_pos q)) oneB)
      (PZ41 (cP (q + 1)) (cP_bd (Nat.succ_pos q)) (R.lnat q) (R.ofQ 0) +
        PZ41 (cP (q + 1)) (cP_bd (Nat.succ_pos q)) (R.lnat q) (R.ofQ 0)) := by
  have h := IvCP_one_PZ (q + 1) (cP (q + 1)) (cP_bd (Nat.succ_pos q))
  rw [Nat.add_sub_cancel] at h
  rw [hε]
  exact eqv_trans (LamP_one_twoP _ _ _) (add_respects h h)

/-- **Birch's formula for `L(E_p, 1)`, uniformly in the odd prime `p`** (root number `ε_p = 1`):
  `τ_p · (β/p) · Λ_p(1) = S_p · Φ̂`, with `τ_p = Σ_{a<p} χ_p(a) e(a/p)`, `β/p = e^{lB − log p}`,
  `S_p = Σ_{a<p} (a/p) κ(4a/p) ∈ ℤ[i]` and `Φ̂ = e^{lB} Λ_{32}(1)` the Fricke constant of `32a2`. -/
theorem birchP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (hε : rootNP p = 1) :
    Eqv (tauGc (p - 1) (chiP p) * (ofR (R.exp (lB + -R.lnat (p - 1))) *
      LamP p (rootNP p) (cP p) (cP_bd (by omega)) oneB))
      (gZ41 (K41.S p) * PhZ41) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (LamP_one_PQ hε))) (birchQ hp h3 hε)

/-- The same with the half-sum: `2 τ_p (β/p) I(1) = S_p Φ̂`. -/
theorem birchP_I {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (hε : rootNP p = 1) :
    Eqv (ofZ 2 * (tauGc (p - 1) (chiP p) * (ofR (R.exp (lB + -R.lnat (p - 1))) *
      IvCP p (cP p) (cP_bd (by omega)) oneB)))
      (gZ41 (K41.S p) * PhZ41) := by
  refine eqv_trans ?_ (birchP hp h3 hε)
  have e : Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) oneB)
      (IvCP p (cP p) (cP_bd (by omega)) oneB + IvCP p (cP p) (cP_bd (by omega)) oneB) := by
    rw [hε]; exact LamP_one_twoP _ _ _
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm e)))
  exact CE.eqv [tauGc (p - 1) (chiP p), ofR (R.exp (lB + -R.lnat (p - 1))), IvCP p (cP p) (cP_bd (by omega)) oneB]
    (e1 := .mul (.const 2) (.mul (.var 0) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.var 2)))) (fun v => by cering) (fun v => by cering)

/-! ## Vanishing and non-vanishing -/

theorem one_le_absP {z : Int} (hz : z ≠ 0) : R.Le (R.ofQ 1) (R.abs (R.ofQ (ofInt z))) := by
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv _)))
  unfold Q.Le Q.abs ofInt
  show (1 : Int) * 1 ≤ ((z.natAbs : Nat) : Int) * 1
  have : 0 < z.natAbs := Int.natAbs_pos.2 hz
  omega

theorem abs_prod_geP {z : Int} (hz : z ≠ 0) {φ : R} (hφ : R.Le (R.ofQ (invSucc 3)) φ) :
    R.Le (R.ofQ (invSucc 3)) (R.abs (R.ofQ (ofInt z) * φ)) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .mul (.const 1) (.const (invSucc 3)))
    fun v => by simp only [RE.ev]; decide)) (R.le_trans (rmul_le2 (one_le_absP hz) (R.le_trans hφ (R.le_abs_self' φ))
      (R.abs_nonneg _) (R.ofQ_le (invSucc_nonneg _))) (R.le_of_eqv (R.eqv_symm (R.abs_mul_eqv _ _))))

/-- `‖S Φ‖ ≥ 1/4` for every nonzero Gaussian integer `S` and `Re Φ ≥ 1/4`, `Im Φ = 0`. -/
theorem normSPhi_geP (S : K41.GI) (hS : S ≠ (0, 0)) {Φ : Cx} (hre : R.Le (R.ofQ (invSucc 3)) Φ.re)
    (him : R.Eqv Φ.im (R.ofQ 0)) : R.Le (R.ofQ (invSucc 3)) (norm (gZ41 S * Φ)) := by
  obtain ⟨a, b⟩ := S
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => hS (by rw [ha, hb])
    refine R.le_trans (abs_prod_geP hb hre) (R.le_trans (R.le_of_eqv (R.abs_respects ?_)) (abs_im_le _))
    refine R.eqv_symm (R.eqv_trans (RE.eqv [R.ofQ (ofInt a), R.ofQ (ofInt b), Φ.re, Φ.im]
      (e1 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) fun _ => Q.eqv_refl _) ?_)
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) him) (R.eqv_refl _)) ?_
    exact RE.eqv [R.ofQ (ofInt a), R.ofQ (ofInt b) * Φ.re] (e1 := .add (.mul (.var 0) (.const 0)) (.var 1))
      (e2 := .var 1) fun v => by qrc
  · refine R.le_trans (abs_prod_geP ha hre) (R.le_trans (R.le_of_eqv (R.abs_respects ?_)) (abs_re_le _))
    refine R.eqv_symm (R.eqv_trans (RE.eqv [R.ofQ (ofInt a), R.ofQ (ofInt b), Φ.re, Φ.im]
      (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) fun _ => Q.eqv_refl _) ?_)
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) him))) ?_
    exact RE.eqv [R.ofQ (ofInt a) * Φ.re, R.ofQ (ofInt b)] (e1 := .add (.var 0) (.neg (.mul (.var 1) (.const 0))))
      (e2 := .var 0) fun v => by qrc

/-- **`‖S Φ̂‖ ≥ 1/4`** for every nonzero Gaussian integer `S`. -/
theorem normSPh_geP (S : K41.GI) (hS : S ≠ (0, 0)) : R.Le (R.ofQ (invSucc 3)) (norm (gZ41 S * PhZ41)) :=
  normSPhi_geP S hS PhZ41_re.1 PhZ41_re.2

theorem lower_of_mulP {x : R} {M : Nat} (hx : R.Le (R.ofQ 0) x) (h : R.Le (R.ofQ (invSucc 3)) (R.ofQ (mq M) * x)) :
    R.Le (R.ofQ (invSucc (4 * M))) x := by
  have hq : Q.Le (mq (4 * M) * invSucc (4 * M)) 1 := by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (4 * M)))
    (e2 := .mul (.const (invSucc (4 * M) * mq 4)) (.const (invSucc 3))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; ring))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (ofInt_nonneg _))) h) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.const (invSucc (4 * M) * mq 4)) (.mul (.const (mq M)) (.var 0)))
    (e2 := .mul (.const (mq (4 * M) * invSucc (4 * M))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
        Int.natCast_mul]; push_cast; ring)) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hq) hx) (R.le_of_eqv ?_))
  exact RE.eqv [x] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc

/-- From `τ c L = Y`, `‖Y‖ ≥ 1/4`, `‖τ c‖ ≤ M`: `‖L‖ ≥ 1/(4M + 1)`. -/
theorem lower_of_birchP {τ c L Y : Cx} {M : Nat} (hM : R.Le (norm (τ * c)) (R.ofQ (mq M)))
    (hB : Eqv (τ * (c * L)) Y) (hY : R.Le (R.ofQ (invSucc 3)) (norm Y)) :
    R.Le (R.ofQ (invSucc (4 * M))) (norm L) := by
  refine lower_of_mulP (norm_nonneg _) (R.le_trans hY (R.le_trans (R.le_of_eqv (norm_respects (eqv_symm hB))) ?_))
  refine R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (mul_assoc τ c L)))) (R.le_trans (norm_mul_le _ _) ?_)
  exact R.mul_le_mul_nonneg hM (norm_nonneg _)

/-- **`S_p ≠ 0` ⇒ `Λ_p(1)` is apart from `0`**, with the explicit rate `‖Λ_p(1)‖ ≥ 1/(4M + 1)`,
  `M ≥ ‖τ_p (β/p)‖`. -/
def LamP_one_apart {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (hε : rootNP p = 1) (hS : K41.S p ≠ (0, 0)) :
    Apart0 (LamP p (rootNP p) (cP p) (cP_bd (by omega)) oneB) := by
  have h := lower_of_birchP (norm_le_cxM (tauGc (p - 1) (chiP p) * ofR (R.exp (lB + -R.lnat (p - 1)))))
    (birchP hp h3 hε) (normSPh_geP _ hS)
  generalize 4 * cxM (tauGc (p - 1) (chiP p) * ofR (R.exp (lB + -R.lnat (p - 1)))) = k at h
  exact ⟨k, h⟩

/-- **`S_p = 0` ⇒ `Λ_p(1) = 0`**. -/
theorem LamP_one_zero_of_S {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (hε : rootNP p = 1) (hS : K41.S p = (0, 0)) :
    Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) oneB) (ofR (R.ofQ 0)) := by
  have hB := birchP hp h3 hε
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hB
  rw [hS] at hB
  have hY : Eqv (gZ41 (0, 0) * PhZ41) (ofR (R.ofQ 0)) :=
    eqv_trans (mul_respects ⟨R.eqv_refl _, R.eqv_refl _⟩ (eqv_refl _)) (zero_mul_eqv _)
  exact eqv_trans (div_tcP (tau_invP hp h3) (cB_invP q) (eqv_trans hB hY)) (mul_zero_eqv _)

/-- **`Λ_p(1) = 0 ↔ S_p = 0`**, uniformly in the odd prime `p` with root number `1`: the central value of
  `L(y² = x³ − p²x, s)` vanishes exactly when Birch's sum `S_p = Σ_{a<p} (a/p) κ(4a/p)` does. -/
theorem LamP_one_zero_iff {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (hε : rootNP p = 1) :
    Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) oneB) (ofR (R.ofQ 0)) ↔ K41.S p = (0, 0) := by
  refine ⟨fun h => ?_, LamP_one_zero_of_S hp h3 hε⟩
  by_cases hS : K41.S p = (0, 0)
  · exact hS
  · exact absurd h fun h' => (LamP_one_apart hp h3 hε hS).not_eqv h'

/-! ## Sanity checks: `p = 41` and `p = 3` -/

theorem isPrime3P : IsPrime 3 := ⟨by decide, fun d hd => by
  have h := Nat.le_of_dvd (by decide) hd
  have h0 : d ≠ 0 := fun h0 => by subst h0; exact absurd (Nat.eq_zero_of_zero_dvd hd) (by decide)
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd hd (by decide)
  · exact Or.inr rfl⟩

theorem rootN3P : rootNP 3 = 1 := by decide
theorem rootN41P : rootNP 41 = 1 := by decide

/-- `S₃ = 4i`. -/
theorem S3_eqP : K41.S 3 = (0, 4) := by decide

/-- **`Λ_{41}(1) = 0`** recovered from the uniform formula (`S₄₁ = 0`). -/
theorem LamP_one_zero41 :
    Eqv (LamP 41 (rootNP 41) (cP 41) (cP_bd (by decide)) oneB) (ofR (R.ofQ 0)) :=
  LamP_one_zero_of_S isPrime41P (by decide) rootN41P K41.S41_eq

/-- **`Λ_3(1)` is apart from `0`** (`S₃ = 4i ≠ 0`): `L(y² = x³ − 9x, 1) ≠ 0`. -/
def LamP_one_apart3 : Apart0 (LamP 3 (rootNP 3) (cP 3) (cP_bd (by decide)) oneB) :=
  LamP_one_apart isPrime3P (by decide) rootN3P (by rw [S3_eqP]; decide)

end TDLean.Millennium.BSD.MCx
