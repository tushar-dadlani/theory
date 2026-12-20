/-
  TDLean.Constructive.CxFirstMom -- **L3c (Selberg): the first moment of a triple Dirichlet polynomial**.

  For real `x, y` and `G(t) = Σ_{n≤N₀} Σ_{a,b≤N} x_n y_a y_b e^{−it(ℓ_n+ℓ_a+ℓ_b)}` (`Cx.G3`): the term `n = a = b = 0` integrates to
  `x₀y₀²(b−a)`, and every other term has `ℓ_n+ℓ_a+ℓ_b ≥ log 2 ≥ ½`, so `|∫ e^{iθt}| ≤ 8` (`Cx.intI_phs_bd`). Hence
  **`|∫ₐᵇ G − x₀y₀²(b−a)| ≤ 8·Σ|x_n|·(Σ|y_a|)²`** (`Cx.fmom_bd`), with no dependence on the length `b − a`.
  Also **`Σ_{n≤N}(n+1)^{−½} ≤ 2√(N+1)`** (`Cx.hsum_le`), by the telescoping `(n+2)^{−½} ≤ 2(√(n+2) − √(n+1))`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaHead
import TDLean.Constructive.CxPhiSq
import TDLean.Constructive.CxRHalf
import TDLean.Constructive.CxLem13B
import TDLean.Constructive.CxLogSieve
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

macro "qfm" : tactic => `(tactic| (simp only [RE.ev] <;> unfold Q.Eqv <;> (try simp only [add_num, add_den, neg_num,
  neg_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
  show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
  show (2 : Q).den = 1 from rfl]) <;> (try push_cast) <;> iring))

namespace Cx

/-! ### `Σ (n+1)^{−½} ≤ 2√(N+1)` -/

theorem rpow_cancel (σ : R) (n : Nat) : R.Eqv (R.rpowNeg σ n * R.rpowNeg (-σ) n) (R.ofQ 1) := by
  unfold R.rpowNeg
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) R.exp_zero)
  exact RE.eqv [σ, R.lnat n] (e1 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.neg (.var 0)) (.var 1))))
    (e2 := .const 0) fun _ => by qringc

/-- **`(N+2)^{−½} ≤ 2(√(N+2) − √(N+1))`.** -/
theorem hsum_step (N : Nat) :
    R.Le (R.rpowNeg (R.ofQ (invSucc 1)) (N + 1))
      (R.ofQ (mq 2) * (R.rpowNeg (-R.ofQ (invSucc 1)) (N + 1) + -R.rpowNeg (-R.ofQ (invSucc 1)) N)) := by
  have hpu := rpow_cancel (R.ofQ (invSucc 1)) (N + 1)
  have huu := rpow_nhalf_sq (N + 1)
  have hvv := rpow_nhalf_sq N
  have hp0 : R.Le (R.ofQ 0) (R.rpowNeg (R.ofQ (invSucc 1)) (N + 1)) := R.exp_nonneg _
  generalize R.rpowNeg (R.ofQ (invSucc 1)) (N + 1) = p at hpu hp0 ⊢
  have hu0 : R.Le (R.ofQ 0) (R.rpowNeg (-R.ofQ (invSucc 1)) (N + 1)) := R.exp_nonneg _
  have hv0 : R.Le (R.ofQ 0) (R.rpowNeg (-R.ofQ (invSucc 1)) N) := R.exp_nonneg _
  generalize R.rpowNeg (-R.ofQ (invSucc 1)) (N + 1) = u at hpu huu hu0 ⊢
  generalize R.rpowNeg (-R.ofQ (invSucc 1)) N = v at hvv hv0 ⊢
  -- `uv ≤ N + 3/2`
  have hq1 : Q.Le (invSucc 0) (mq N + mq 1 + invSucc 1) := by
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast; iring_nf; omega
  have pb : R.PosBound (R.ofQ (mq N + mq 1 + invSucc 1)) := R.posBound_of_ge 0 (R.ofQ_le hq1)
  have huv : R.Le (u * v) (R.ofQ (mq N + mq 1 + invSucc 1)) := by
    refine R.le_of_sq_le_pos pb (R.mul_nonneg hu0 hv0) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [u, v] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun _ => by qringc) (R.mul_respects huu hvv)))
      (R.le_of_eqv_of_le (ofQ_mulE _ _) (R.le_of_le_of_eqv (R.ofQ_le ?_) (R.eqv_symm (ofQ_mulE _ _))))
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring_nf; omega
  -- `2(u − v) − p = p(2u² − 2uv − 1) ≥ 0`
  have hk : R.Le (R.ofQ 0) (R.ofQ (mq 2) * (u * u) + -(R.ofQ (mq 2) * (u * v)) + -R.ofQ 1) := by
    refine R.le_trans ?_ (R.add_le_add (R.add_le_add (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm huu)))
      (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) huv))) (R.le_refl _))
    exact R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.add (.mul (.const (mq 2)) (.const (mq (N + 1 + 1))))
      (.neg (.mul (.const (mq 2)) (.const (mq N + mq 1 + invSucc 1))))) (.neg (.const 1))) fun _ => by qemS)
  have e : R.Eqv (R.ofQ (mq 2) * (u + -v) + -p) (p * (R.ofQ (mq 2) * (u * u) + -(R.ofQ (mq 2) * (u * v)) + -R.ofQ 1)) := by
    refine R.eqv_trans ?_ (R.eqv_symm (RE.eqv [p, u, v, p * u]
      (e1 := .mul (.var 0) (.add (.add (.mul (.const (mq 2)) (.mul (.var 1) (.var 1))) (.neg (.mul (.const (mq 2)) (.mul (.var 1) (.var 2))))) (.neg (.const 1))))
      (e2 := .add (.add (.mul (.const (mq 2)) (.mul (.mul (.var 0) (.var 1)) (.var 1))) (.neg (.mul (.const (mq 2)) (.mul (.mul (.var 0) (.var 1)) (.var 2))))) (.neg (.var 0)))
      fun _ => by qringc))
    refine R.eqv_symm (R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects hpu (R.eqv_refl _)))
      (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects hpu (R.eqv_refl _))))) (R.eqv_refl _)) ?_)
    exact RE.eqv [p, u, v] (e1 := .add (.add (.mul (.const (mq 2)) (.mul (.const 1) (.var 1))) (.neg (.mul (.const (mq 2)) (.mul (.const 1) (.var 2))))) (.neg (.var 0)))
      (e2 := .add (.mul (.const (mq 2)) (.add (.var 1) (.neg (.var 2)))) (.neg (.var 0))) fun _ => by qringc
  have h0 := R.le_trans (R.mul_nonneg hp0 hk) (R.le_of_eqv (R.eqv_symm e))
  refine R.le_trans (R.le_of_eqv (RE.eqv [p] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun _ => by qringc))
    (R.le_trans (R.add_le_add h0 (R.le_refl p)) (R.le_of_eqv ?_))
  exact RE.eqv [p, u, v] (e1 := .add (.add (.mul (.const (mq 2)) (.add (.var 1) (.neg (.var 2)))) (.neg (.var 0))) (.var 0))
    (e2 := .mul (.const (mq 2)) (.add (.var 1) (.neg (.var 2)))) fun _ => by qringc

/-- **`Σ_{n≤N}(n+1)^{−½} ≤ 2√(N+1)`.** -/
theorem hsum_le : ∀ N, R.Le (R.sumR (fun n => R.rpowNeg (R.ofQ (invSucc 1)) n) N)
    (R.ofQ (mq 2) * R.rpowNeg (-R.ofQ (invSucc 1)) N)
  | 0 => by
    show R.Le (R.rpowNeg (R.ofQ (invSucc 1)) 0) _
    refine R.le_trans (R.le_of_eqv (rpow_zero_eqv _)) (R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm (rpow_zero_eqv _)))))
    exact R.le_trans (R.ofQ_le (by decide)) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))
  | N + 1 => by
    show R.Le (R.sumR (fun n => R.rpowNeg (R.ofQ (invSucc 1)) n) N + R.rpowNeg (R.ofQ (invSucc 1)) (N + 1)) _
    refine R.le_trans (R.add_le_add (hsum_le N) (hsum_step N)) (R.le_of_eqv ?_)
    exact RE.eqv [R.rpowNeg (-R.ofQ (invSucc 1)) N, R.rpowNeg (-R.ofQ (invSucc 1)) (N + 1)]
      (e1 := .add (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.add (.var 1) (.neg (.var 0)))))
      (e2 := .mul (.const (mq 2)) (.var 1)) fun _ => by qringc

/-! ### The triple Dirichlet polynomial -/

/-- The phase `−(ℓ_n + ℓ_a + ℓ_b)`. -/
abbrev th3 (n a b : Nat) : R := -(R.lnat n + R.lnat a + R.lnat b)

/-- **`G(t) = Σ_{n≤N₀} Σ_{a,b≤N} x_n y_a y_b e^{−it(ℓ_n+ℓ_a+ℓ_b)}`.** -/
abbrev G3 (x y : Nat → R) (N0 N : Nat) (t : R) : Cx :=
  dsum (fun n => dsum (fun a => dsum (fun b => ofR (x n * (y a * y b)) * phs (th3 n a b) t) N) N) N0

theorem th3_bd (n a b : Nat) : R.Le (R.abs (th3 n a b)) (R.ofQ (mq (n + a + b))) := by
  have h0 := R.add_nonneg' (R.add_nonneg' (R.lnat_nonneg n) (R.lnat_nonneg a)) (R.lnat_nonneg b)
  refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg h0)) ?_
  exact R.le_trans (R.add_le_add (R.add_le_add (R.lnat_le_nat n) (R.lnat_le_nat a)) (R.lnat_le_nat b))
    (R.le_of_eqv (R.eqv_trans (R.add_respects (mq_addR _ _) (R.eqv_refl _)) (mq_addR _ _)))

/-- The modulus of one term. -/
abbrev ωt3 (x y : Nat → R) (n a b : Nat) : Nat → Nat :=
  fun m => (fun k => phsω (n + a + b) 0 + (2 * (n + a + b) + 1) * (k + 1)) (cxM (ofR (x n * (y a * y b))) * (m + 1))

theorem uci_G3 (x y : Nat → R) (N0 N : Nat) {M : Nat} (hM : 1 ≤ M) :
    UCI (G3 x y N0 N) M (ωDS (fun n => ωDS (fun a => ωDS (fun b => ωt3 x y n a b) N) N) N0) :=
  uci_dsum (fun n => uci_dsum (fun a => uci_dsum (fun b => uci_cmul _ (uci_phs (th3_bd n a b) hM)) N) N) N0

theorem dsum_z {f : Nat → Cx} : ∀ N, (∀ i, i ≤ N → Eqv (f i) (ofR (R.ofQ 0))) → Eqv (dsum f N) (ofR (R.ofQ 0))
  | 0, h => h 0 (Nat.le_refl _)
  | N + 1, h => eqv_trans (add_respects (dsum_z N fun i hi => h i (by omega)) (h (N + 1) (Nat.le_refl _)))
      ⟨RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => by qfm,
       RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => by qfm⟩

/-- **Triple sums**: `|Σ_{n,a,b} H| ≤ C·ΣX·(ΣY)²` from `|H_{nab}| ≤ C·X_nY_aY_b`. -/
theorem tri_bd {H : Nat → Nat → Nat → Cx} {X Y : Nat → R} {C : R} (hC : R.Le (R.ofQ 0) C) (hX : ∀ n, R.Le (R.ofQ 0) (X n))
    (hY : ∀ a, R.Le (R.ofQ 0) (Y a)) (h : ∀ n a b, R.Le (norm (H n a b)) (C * (X n * (Y a * Y b)))) (N0 N : Nat) :
    R.Le (norm (dsum (fun n => dsum (fun a => dsum (fun b => H n a b) N) N) N0))
      (C * (R.sumR X N0 * (R.sumR Y N * R.sumR Y N))) := by
  have L1 : ∀ n a, R.Le (norm (dsum (fun b => H n a b) N)) (R.sumR Y N * (C * (X n * Y a))) := fun n a =>
    R.le_trans (norm_dsum_le _ N) (R.le_trans (R.sumR_le (c := fun b => Y b * (C * (X n * Y a))) fun b _ => R.le_trans (h n a b) (R.le_of_eqv
      (RE.eqv [C, X n, Y a, Y b] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
        (e2 := .mul (.var 3) (.mul (.var 0) (.mul (.var 1) (.var 2)))) fun _ => by qfm))) (R.le_of_eqv (sumR_mulR _ _ N)))
  have L2 : ∀ n, R.Le (norm (dsum (fun a => dsum (fun b => H n a b) N) N)) (R.sumR Y N * (R.sumR Y N * (C * X n))) := fun n =>
    R.le_trans (norm_dsum_le _ N) (R.le_trans (R.sumR_le (c := fun a => Y a * (R.sumR Y N * (C * X n))) fun a _ => R.le_trans (L1 n a) (R.le_of_eqv
      (RE.eqv [C, X n, Y a, R.sumR Y N] (e1 := .mul (.var 3) (.mul (.var 0) (.mul (.var 1) (.var 2))))
        (e2 := .mul (.var 2) (.mul (.var 3) (.mul (.var 0) (.var 1)))) fun _ => by qfm))) (R.le_of_eqv (sumR_mulR _ _ N)))
  refine R.le_trans (norm_dsum_le _ N0) (R.le_trans (R.sumR_le (c := fun n => X n * (R.sumR Y N * (R.sumR Y N * C))) fun n _ => R.le_trans (L2 n) (R.le_of_eqv
    (RE.eqv [C, X n, R.sumR Y N] (e1 := .mul (.var 2) (.mul (.var 2) (.mul (.var 0) (.var 1))))
      (e2 := .mul (.var 1) (.mul (.var 2) (.mul (.var 2) (.var 0)))) fun _ => by qfm))) (R.le_trans (R.le_of_eqv (sumR_mulR _ _ N0))
        (R.le_of_eqv ?_)))
  exact RE.eqv [C, R.sumR X N0, R.sumR Y N] (e1 := .mul (.var 1) (.mul (.var 2) (.mul (.var 2) (.var 0))))
    (e2 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 2)))) fun _ => by qfm

/-- `|∫ e^{iθt}| ≤ 8` once `|θ| ≥ ½`. -/
theorem int8_bd {θ : R} {B : Nat} (hθ : R.Le (R.abs θ) (R.ofQ (mq B))) (h2 : R.Le (R.ofQ (invSucc 1)) (R.abs θ)) {M : Nat}
    (hM : 1 ≤ M) {p q : Q} (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M)) :
    R.Le (norm (intI (phs θ) (uci_phs hθ hM) hp hq)) (R.ofQ (mq 8)) := by
  have h := intI_phs_bd hθ hM hp hq
  have h1 := R.le_trans (R.mul_le_mul_nonneg h2 (norm_nonneg _)) h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) h1) (R.le_of_eqv ?_))
  · exact RE.eqv [norm (intI (phs θ) (uci_phs hθ hM) hp hq)] (e1 := .var 0) (e2 := .mul (.const (mq 2)) (.mul (.const (invSucc 1)) (.var 0)))
      fun _ => by qemS
  · exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq 4))) (e2 := .const (mq 8)) fun _ => by qemS

/-- `∫ₚ^q e^{i·0·t} dt = q − p` at `n = a = b = 0`. -/
theorem phs_zero_int {M : Nat} (hM : 1 ≤ M) {p q : Q} (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M)) :
    Eqv (intI (phs (th3 0 0 0)) (uci_phs (th3_bd 0 0 0) hM) hp hq) (ofR (R.ofQ q + -R.ofQ p)) := by
  have one : ∀ t, Eqv (phs (th3 0 0 0) t) (ofR (R.ofQ 1)) := fun t => by
    have e0 : R.Eqv (th3 0 0 0) (R.ofQ 0) := R.eqv_trans (R.neg_respects (R.add_respects (R.add_respects R.lnat_zero R.lnat_zero)
      R.lnat_zero)) (RE.eqv [] (e1 := .neg (.add (.add (.const 0) (.const 0)) (.const 0))) (e2 := .const 0) fun _ => by qfm)
    refine eqv_trans (exp_respects (show Eqv ((⟨R.ofQ 0, th3 0 0 0⟩ : Cx) * ofR t) (ofR (R.ofQ 0)) from ?_))
      (eqv_trans (exp_ofR _) (ofR_respects' R.exp_zero))
    refine ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects e0 (R.eqv_refl _)))) ?_,
      R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects e0 (R.eqv_refl _))) ?_⟩
    · exact RE.eqv [t] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .const 0) fun _ => by qfm
    · exact RE.eqv [t] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.var 0))) (e2 := .const 0) fun _ => by qfm
  refine eqv_trans (intI_congr _ (uciC (ofR (R.ofQ 1)) M) hp hq hp hq one) (eqv_trans (intI_const _ hM hp hq) ?_)
  exact ⟨RE.eqv [R.ofQ q + -R.ofQ p] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .var 0) fun _ => by qfm,
    RE.eqv [R.ofQ q + -R.ofQ p] (e1 := .add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.var 0))) (e2 := .const 0) fun _ => by qfm⟩

theorem dsub3 (V D : Nat → Nat → Nat → Cx) (N0 N : Nat) :
    Eqv (dsum (fun n => dsum (fun a => dsum (fun b => V n a b) N) N) N0 + -dsum (fun n => dsum (fun a => dsum (fun b => D n a b) N) N) N0)
      (dsum (fun n => dsum (fun a => dsum (fun b => V n a b + -D n a b) N) N) N0) := by
  have s1 : ∀ (f g : Nat → Cx) (K : Nat), Eqv (dsum f K + -dsum g K) (dsum (fun n => f n + -g n) K) := fun f g K =>
    eqv_symm (eqv_trans (dsum_add' f (fun n => -g n) K) (add_respects (eqv_refl _) (dsum_neg' g K)))
  refine eqv_trans (s1 _ _ N0) (dsum_congr_le N0 fun n _ => eqv_trans (s1 _ _ N) (dsum_congr_le N fun a _ => s1 _ _ N))

/-- **The first moment**: `|∫ₚ^q G − x₀y₀²(q − p)| ≤ 8·Σ|x_n|·(Σ|y_a|)²`. -/
theorem fmom_bd (x y : Nat → R) (N0 N : Nat) {M : Nat} (hM : 1 ≤ M) {p q : Q} (hp : Q.Le (Q.abs p) (mq M))
    (hq : Q.Le (Q.abs q) (mq M)) :
    R.Le (norm (intI (G3 x y N0 N) (uci_G3 x y N0 N hM) hp hq + -(ofR (x 0 * (y 0 * y 0)) * ofR (R.ofQ q + -R.ofQ p))))
      (R.ofQ (mq 8) * (R.sumR (fun n => R.abs (x n)) N0 * (R.sumR (fun a => R.abs (y a)) N * R.sumR (fun a => R.abs (y a)) N))) := by
  -- the integral termwise
  have eI : Eqv (intI (G3 x y N0 N) (uci_G3 x y N0 N hM) hp hq)
      (dsum (fun n => dsum (fun a => dsum (fun b => ofR (x n * (y a * y b)) *
        intI (phs (th3 n a b)) (uci_phs (th3_bd n a b) hM) hp hq) N) N) N0) := by
    refine eqv_trans (intI_dsum (fun n => uci_dsum (fun a => uci_dsum (fun b => uci_cmul _ (uci_phs (th3_bd n a b) hM)) N) N)
      hp hq N0) (dsum_congr_le N0 fun n _ => ?_)
    refine eqv_trans (intI_dsum (fun a => uci_dsum (fun b => uci_cmul _ (uci_phs (th3_bd n a b) hM)) N) hp hq N)
      (dsum_congr_le N fun a _ => ?_)
    exact eqv_trans (intI_dsum (fun b => uci_cmul _ (uci_phs (th3_bd n a b) hM)) hp hq N)
      (dsum_congr_le N fun b _ => intI_cmul _ (uci_phs (th3_bd n a b) hM) _ hp hq)
  -- the diagonal term as a triple sum
  let D : Nat → Nat → Nat → Cx := fun n a b =>
    if n + a + b = 0 then ofR (x n * (y a * y b)) * ofR (R.ofQ q + -R.ofQ p) else ofR (R.ofQ 0)
  have hD : Eqv (dsum (fun n => dsum (fun a => dsum (fun b => D n a b) N) N) N0)
      (ofR (x 0 * (y 0 * y 0)) * ofR (R.ofQ q + -R.ofQ p)) := by
    refine eqv_trans (dsum_single (q := 0) N0 (Nat.zero_le _) fun n _ hne => dsum_z N fun a _ => dsum_z N fun b _ => ?_) ?_
    · show Eqv (if n + a + b = 0 then _ else _) _
      rw [if_neg (fun h => hne (by omega))]; exact eqv_refl _
    refine eqv_trans (dsum_single (q := 0) N (Nat.zero_le _) fun a _ hne => dsum_z N fun b _ => ?_) ?_
    · show Eqv (if 0 + a + b = 0 then _ else _) _
      rw [if_neg (fun h => hne (by omega))]; exact eqv_refl _
    refine eqv_trans (dsum_single (q := 0) N (Nat.zero_le _) fun b _ hne => ?_) ?_
    · show Eqv (if 0 + 0 + b = 0 then _ else _) _
      rw [if_neg (fun h => hne (by omega))]; exact eqv_refl _
    show Eqv (if 0 + 0 + 0 = 0 then _ else _) _
    rw [if_pos rfl]; exact eqv_refl _
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects eI (neg_respects (eqv_symm hD))) (dsub3 _ _ N0 N))) ?_
  refine tri_bd (R.ofQ_le (ofInt_nonneg 8)) (fun n => R.abs_nonneg _) (fun a => R.abs_nonneg _) (fun n a b => ?_) N0 N
  have hc : R.Eqv (norm (ofR (x n * (y a * y b)))) (R.abs (x n) * (R.abs (y a) * R.abs (y b))) :=
    R.eqv_trans (norm_ofR _) (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _) (R.abs_mul_eqv _ _)))
  have hc0 : R.Le (R.ofQ 0) (R.abs (x n) * (R.abs (y a) * R.abs (y b))) :=
    R.mul_nonneg (R.abs_nonneg _) (R.mul_nonneg (R.abs_nonneg _) (R.abs_nonneg _))
  rcases Nat.eq_zero_or_pos (n + a + b) with h | h
  · have hn : n = 0 := by omega
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst hn ha hb
    have e0 : Eqv (ofR (x 0 * (y 0 * y 0)) * intI (phs (th3 0 0 0)) (uci_phs (th3_bd 0 0 0) hM) hp hq + -D 0 0 0) (ofR (R.ofQ 0)) := by
      show Eqv (_ + -(if 0 + 0 + 0 = 0 then _ else _)) _
      rw [if_pos rfl]
      refine eqv_trans (add_respects (mul_respects (eqv_refl _) (phs_zero_int hM hp hq)) (eqv_refl _)) ?_
      exact ⟨R.sub_self_eqv _, R.sub_self_eqv _⟩
    exact R.le_of_eqv_of_le (norm_zero_eqv e0) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 8)) hc0)
  · have e0 : Eqv (ofR (x n * (y a * y b)) * intI (phs (th3 n a b)) (uci_phs (th3_bd n a b) hM) hp hq + -D n a b)
        (ofR (x n * (y a * y b)) * intI (phs (th3 n a b)) (uci_phs (th3_bd n a b) hM) hp hq) := by
      show Eqv (_ + -(if n + a + b = 0 then _ else _)) _
      rw [if_neg (by omega)]
      exact ⟨RE.eqv [_] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun _ => by qfm,
        RE.eqv [_] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun _ => by qfm⟩
    -- `|θ| ≥ log 2 ≥ ½`
    have hs0 : ∀ k, R.Le (R.ofQ 0) (R.lnat k) := R.lnat_nonneg
    have hsum : R.Le (R.lnat 1) (R.lnat n + R.lnat a + R.lnat b) := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rcases Nat.eq_zero_or_pos a with ha | ha
        · have hb : 1 ≤ b := by omega
          exact R.le_trans (R.lnat_le hb) (R.le_trans (R.le_of_eqv (RE.eqv [R.lnat b] (e1 := .var 0)
            (e2 := .add (.add (.const 0) (.const 0)) (.var 0)) fun _ => by qfm)) (R.add_le_add (R.add_le_add (hs0 n) (hs0 a)) (R.le_refl _)))
        · exact R.le_trans (R.lnat_le ha) (R.le_trans (R.le_of_eqv (RE.eqv [R.lnat a] (e1 := .var 0)
            (e2 := .add (.add (.const 0) (.var 0)) (.const 0)) fun _ => by qfm)) (R.add_le_add (R.add_le_add (hs0 n) (R.le_refl _)) (hs0 b)))
      · exact R.le_trans (R.lnat_le hn) (R.le_trans (R.le_of_eqv (RE.eqv [R.lnat n] (e1 := .var 0)
          (e2 := .add (.add (.var 0) (.const 0)) (.const 0)) fun _ => by qfm)) (R.add_le_add (R.add_le_add (R.le_refl _) (hs0 a)) (hs0 b)))
    have h2 : R.Le (R.ofQ (invSucc 1)) (R.abs (th3 n a b)) :=
      R.le_trans R.lnat_one_ge (R.le_trans hsum (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv _)))))
    have hI := int8_bd (th3_bd n a b) h2 hM hp hq
    refine R.le_of_eqv_of_le (norm_respects e0) (R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_respects hc (R.eqv_refl _)))
      (R.le_trans (R.mul_le_mul_left' hc0 hI) (R.le_of_eqv ?_))))
    exact RE.eqv [R.abs (x n) * (R.abs (y a) * R.abs (y b))] (e1 := .mul (.var 0) (.const (mq 8)))
      (e2 := .mul (.const (mq 8)) (.var 0)) fun _ => by qfm

end Cx

end TDLean.Constructive
