/-
  TDLean.Constructive.CxJgMono0 -- **W1089: two-point log-concavity from `E ≥ 0`** (move 15, P4 (D)).

  Generic in real functions `P`, `P₁`, `P₂` with `P′ = P₁`, `P₁′ = P₂` (Bishop derivatives on every `[−K, K]`),
  bounded on every `[−K, K]`, and `P ≥ 1/(c_K + 1)` on every `[0, K]`:

      **`jc_two_point`**: if `E = P P₁ + t(P₁² − P P₂) ≥ 0` on `[a, b]`, `1/(n+1) ≤ a ≤ b ≤ N` (real `a`, `b`), then
          `b·P₁(a)P(b) − a·P(a)P₁(b) ≥ 0`.

  Proof: `q = −P₁/(tP)` has `q′ = E/(t²P²)`. To have a derivative on a whole interval `[−M, M]` (as
  `R.HasDerivOnR`), reparametrise `t = eˢ`: `G(s) = −P₁(eˢ)·(1/(eˢP(eˢ)))` with the clamped reciprocal `R.invC`
  (`eˢP(eˢ)` is bounded below on `[−2M, 2M]`), whose derivative on the positives is proved here (`jc_invC_der`:
  `1/(x+h) − 1/x + h/x² = h²/(x²(x+h))`). Then `G′(s) = eˢ·E(eˢ)/(eˢP(eˢ))² ≥ 0` for `eˢ ∈ [a, b]`, `G(log a) ≤ G(log b)`,
  and multiplying by `aP(a)·bP(b)` gives the claim.

  The Turán inequalities for the Taylor coefficients of `Ξ` (to which this is a step) are an unconditional family in
  the literature (Csordas–Norfolk–Varga 1986); they do not bear on RH, which is open.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgEDef

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The clamped reciprocal -/

theorem jc_invC_resp (c : Nat) {y y' : R} (h : R.Eqv y y') : R.Eqv (R.invC c y) (R.invC c y') := by
  unfold R.invC; exact R.inv_resp _ _ (R.clampLo_respects h)

theorem jc_exp_logC (c : Nat) {y : R} (h : R.Le (R.ofQ (invSucc c)) y) : R.Eqv (R.exp (R.logC c y)) y := by
  unfold R.logC; exact R.eqv_trans (R.exp_log _ _) (R.clamp_eqv h)

theorem jc_inv_alg (A B x h : R) :
    R.Eqv (B + -A + -((-(A * A)) * h))
      ((A * A * B) * (h * h) + (-((x * A + -R.ofQ 1) * B) + A * ((x + h) * B + -R.ofQ 1) +
        A * h * ((x * A + -R.ofQ 1) * B + -(A * ((x + h) * B + -R.ofQ 1))))) :=
  RE.eqv [A, B, x, h]
    (e1 := .add (.add (.var 1) (.neg (.var 0))) (.neg (.mul (.neg (.mul (.var 0) (.var 0))) (.var 3))))
    (e2 := .add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.var 3) (.var 3)))
      (.add (.add (.neg (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.const 1))) (.var 1)))
          (.mul (.var 0) (.add (.mul (.add (.var 2) (.var 3)) (.var 1)) (.neg (.const 1)))))
        (.mul (.mul (.var 0) (.var 3)) (.add (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.const 1))) (.var 1))
          (.neg (.mul (.var 0) (.add (.mul (.add (.var 2) (.var 3)) (.var 1)) (.neg (.const 1))))))))) fun v => by qr2

theorem jc_z1 {u : R} (h : R.Eqv u (R.ofQ 1)) : R.Eqv (u + -R.ofQ 1) (R.ofQ 0) :=
  R.eqv_trans (R.add_respects h (R.eqv_refl _))
    (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun v => by qr2)

theorem jc_sub0 (Z A B h : R) {U W : R} (hU : R.Eqv U (R.ofQ 0)) (hW : R.Eqv W (R.ofQ 0)) :
    R.Eqv (Z + (-(U * B) + A * W + A * h * (U * B + -(A * W)))) Z := by
  refine R.eqv_trans (R.add_respects (R.eqv_refl Z) (R.add_respects (R.add_respects
    (R.neg_respects (R.mul_respects hU (R.eqv_refl B))) (R.mul_respects (R.eqv_refl A) hW))
    (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects hU (R.eqv_refl B))
      (R.neg_respects (R.mul_respects (R.eqv_refl A) hW)))))) ?_
  exact RE.eqv [Z, A, B, h]
    (e1 := .add (.var 0) (.add (.add (.neg (.mul (.const 0) (.var 2))) (.mul (.var 1) (.const 0)))
      (.mul (.mul (.var 1) (.var 3)) (.add (.mul (.const 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))))
    (e2 := .var 0) fun v => by qr2

/-- **`1/x` (clamped) has the derivative `−1/x²` on `x ≥ 1/(c+1)`.** -/
theorem jc_invC_der (c M : Nat) :
    R.HasDerivOnPos (R.invC c) (fun y => -(R.invC c y * R.invC c y)) c M
      (fun k => (c + 1) * (c + 1) * (c + 1) * (k + 1)) := by
  intro k x h hxlo hxhlo _ _ hsm
  try dsimp only at hsm ⊢
  have uA := R.mul_invC hxlo
  have uB := R.mul_invC hxhlo
  have bA := R.invC_bound c x
  have bB := R.invC_bound c (x + h)
  generalize R.invC c x = A at uA bA ⊢
  generalize R.invC c (x + h) = B at uB bB ⊢
  have e : R.Eqv (B + -A + -((-(A * A)) * h)) ((A * A * B) * (h * h)) :=
    R.eqv_trans (jc_inv_alg A B x h) (jc_sub0 _ A B h (jc_z1 uA) (jc_z1 uB))
  have hAAB := R.abs_mul_mq (R.abs_mul_mq bA bA) bB
  have hS := ofInt_nonneg ((c + 1) * (c + 1) * (c + 1))
  have hhh : R.Le (R.abs (h * h)) (R.ofQ (invSucc ((c + 1) * (c + 1) * (c + 1) * (k + 1))) * R.abs h) :=
    R.abs_mul_le_of (invSucc_nonneg _) hsm
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of hS hAAB)
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hS) hhh) ?_))
  refine R.le_of_eqv_of_le (RE.eqv [R.abs h]
    (e1 := .mul (.const (mq ((c + 1) * (c + 1) * (c + 1))))
      (.mul (.const (invSucc ((c + 1) * (c + 1) * (c + 1) * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (mq ((c + 1) * (c + 1) * (c + 1)) * invSucc ((c + 1) * (c + 1) * (c + 1) * (k + 1))))
      (.var 0)) fun v => by qring) ?_
  exact R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) (R.abs_nonneg h)

/-! ## Monotonicity and the algebra -/

/-- `F′ ≥ 0` on `[x, y]` gives `F x ≤ F y` (as `R.far_mono_of_deriv`, from `R.anti_of_deriv_nonpos2`). -/
theorem jc_mono {F F' : R → R} {M : Nat} {ω : Nat → Nat} (hF : R.HasDerivOnR F F' M ω)
    (hFr : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) (hM : 1 ≤ M) {x y : R}
    (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hy : R.Le (R.abs y) (R.ofQ (mq M))) (hxy : R.Le x y)
    (hpos : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le x t → R.Le t y → R.Le (R.ofQ 0) (F' t)) :
    R.Le (F x) (F y) := by
  have h : R.Le (-F y) (-F x) :=
    R.anti_of_deriv_nonpos2 (R.HasDerivOnR.neg hF) (fun e => R.neg_respects (hFr e)) hM hx hy hxy
      (fun t ht hxt hty => R.le_of_le_of_eqv (R.neg_le_neg (hpos t ht hxt hty))
        (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))
  exact R.le_of_eqv_of_le (R.eqv_symm (R.neg_neg_eqv _)) (R.le_of_le_of_eqv (R.neg_le_neg h) (R.neg_neg_eqv _))

theorem jc_D_ring (I e p p1 p2 : R) :
    R.Eqv ((-(p2 * e)) * I + (-p1) * ((-(I * I)) * (e * p + e * (p1 * e))))
      ((I * I * e) * (p * p1 + e * (p1 * p1 + -(p * p2))) + (-(p2 * e) * I) * (R.ofQ 1 + -((e * p) * I))) :=
  RE.eqv [I, e, p, p1, p2]
    (e1 := .add (.mul (.neg (.mul (.var 4) (.var 1))) (.var 0))
      (.mul (.neg (.var 3)) (.mul (.neg (.mul (.var 0) (.var 0)))
        (.add (.mul (.var 1) (.var 2)) (.mul (.var 1) (.mul (.var 3) (.var 1)))))))
    (e2 := .add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1))
        (.add (.mul (.var 2) (.var 3)) (.mul (.var 1) (.add (.mul (.var 3) (.var 3)) (.neg (.mul (.var 2) (.var 4)))))))
      (.mul (.mul (.neg (.mul (.var 4) (.var 1))) (.var 0))
        (.add (.const 1) (.neg (.mul (.mul (.var 1) (.var 2)) (.var 0)))))) fun v => by qr2

theorem jc_zero_tail (Z X : R) {Y : R} (h : R.Eqv Y (R.ofQ 1)) : R.Eqv (Z + X * (R.ofQ 1 + -Y)) Z := by
  refine R.eqv_trans (R.add_respects (R.eqv_refl Z) (R.mul_respects (R.eqv_refl X)
    (R.add_respects (R.eqv_refl _) (R.neg_respects h)))) ?_
  exact RE.eqv [Z, X] (e1 := .add (.var 0) (.mul (.var 1) (.add (.const 1) (.neg (.const 1))))) (e2 := .var 0)
    fun v => by qr2

/-- **The derivative of `G` is `I²·t·E`** where `I·(tP) = 1`. -/
theorem jc_D_alg (I e p p1 p2 : R) (h : R.Eqv ((e * p) * I) (R.ofQ 1)) :
    R.Eqv ((-(p2 * e)) * I + (-p1) * ((-(I * I)) * (e * p + e * (p1 * e))))
      ((I * I * e) * (p * p1 + e * (p1 * p1 + -(p * p2)))) :=
  R.eqv_trans (jc_D_ring I e p p1 p2) (jc_zero_tail _ _ h)

theorem jc_fin_ring (a b Pa Pb P1a P1b Ia Ib : R) :
    R.Eqv ((-P1b * Ib + -(-P1a * Ia)) * ((a * Pa) * (b * Pb)))
      ((b * (P1a * Pb) + -(a * (Pa * P1b))) + ((-(P1b * (a * Pa))) * ((b * Pb) * Ib + -R.ofQ 1) +
        (P1a * (b * Pb)) * ((a * Pa) * Ia + -R.ofQ 1))) :=
  RE.eqv [a, b, Pa, Pb, P1a, P1b, Ia, Ib]
    (e1 := .mul (.add (.mul (.neg (.var 5)) (.var 7)) (.neg (.mul (.neg (.var 4)) (.var 6))))
      (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
    (e2 := .add (.add (.mul (.var 1) (.mul (.var 4) (.var 3))) (.neg (.mul (.var 0) (.mul (.var 2) (.var 5)))))
      (.add (.mul (.neg (.mul (.var 5) (.mul (.var 0) (.var 2))))
          (.add (.mul (.mul (.var 1) (.var 3)) (.var 7)) (.neg (.const 1))))
        (.mul (.mul (.var 4) (.mul (.var 1) (.var 3)))
          (.add (.mul (.mul (.var 0) (.var 2)) (.var 6)) (.neg (.const 1)))))) fun v => by qr2

theorem jc_zero2 (Z X Y : R) {U W : R} (hU : R.Eqv U (R.ofQ 0)) (hW : R.Eqv W (R.ofQ 0)) :
    R.Eqv (Z + (X * U + Y * W)) Z := by
  refine R.eqv_trans (R.add_respects (R.eqv_refl Z) (R.add_respects (R.mul_respects (R.eqv_refl X) hU)
    (R.mul_respects (R.eqv_refl Y) hW))) ?_
  exact RE.eqv [Z, X, Y] (e1 := .add (.var 0) (.add (.mul (.var 1) (.const 0)) (.mul (.var 2) (.const 0))))
    (e2 := .var 0) fun v => by qr2

/-- **The final multiplication by `aP(a)·bP(b)`.** -/
theorem jc_fin_alg {a b Pa Pb P1a P1b Ia Ib : R} (ua : R.Eqv ((a * Pa) * Ia) (R.ofQ 1))
    (ub : R.Eqv ((b * Pb) * Ib) (R.ofQ 1)) (ha : R.Le (R.ofQ 0) (a * Pa)) (hb : R.Le (R.ofQ 0) (b * Pb))
    (h : R.Le (-P1a * Ia) (-P1b * Ib)) : R.Le (R.ofQ 0) (b * (P1a * Pb) + -(a * (Pa * P1b))) :=
  R.le_of_le_of_eqv (R.mul_nonneg (R.sub_nonneg h) (R.mul_nonneg ha hb))
    (R.eqv_trans (jc_fin_ring a b Pa Pb P1a P1b Ia Ib) (jc_zero2 _ _ _ (jc_z1 ub) (jc_z1 ua)))

/-! ## Bounds on `exp` -/

theorem jc_exp_lo {L : Nat} {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq L))) :
    R.Le (R.ofQ (invSucc (Cbd (L + 2)))) (R.exp y) := by
  have hn : R.Le (R.abs (-y)) (R.ofQ (mq L)) := R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv y) hy
  have h1 : R.Le (R.exp (-y)) (R.ofQ (mq (Cbd (L + 2)))) :=
    R.le_trans (R.le_abs_self' _) (R.exp_bounded L (-y) hn)
  exact R.inv_low_of (R.le_of_eqv_of_le (R.eqv_symm (R.exp_mul_exp_neg y))
    (R.mul_le_mul_left' (R.exp_nonneg y) h1))

theorem jc_le_add3 (x y z : Nat) : x ≤ x + y + z ∧ y ≤ x + y + z ∧ z ≤ x + y + z :=
  ⟨Nat.le_trans (Nat.le_add_right x y) (Nat.le_add_right _ _),
    Nat.le_trans (Nat.le_add_left y x) (Nat.le_add_right _ _), Nat.le_add_left _ _⟩

theorem jc_le_add4 (x y z w : Nat) :
    x ≤ x + y + z + w ∧ y ≤ x + y + z + w ∧ z ≤ x + y + z + w ∧ w ≤ x + y + z + w :=
  ⟨Nat.le_trans (jc_le_add3 x y z).1 (Nat.le_add_right _ _),
    Nat.le_trans (jc_le_add3 x y z).2.1 (Nat.le_add_right _ _),
    Nat.le_trans (jc_le_add3 x y z).2.2 (Nat.le_add_right _ _), Nat.le_add_left _ _⟩

theorem jc_abs_negmul {X : R} {B : Nat} (h : R.Le (R.abs X) (R.ofQ (mq B))) : R.Le (R.abs (-X)) (R.ofQ (mq B)) :=
  R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv X) h

/-! ## The two-point inequality -/

/-- **Two-point log-concavity from `E ≥ 0`**: `b·P₁(a)P(b) − a·P(a)P₁(b) ≥ 0` for `1/(n+1) ≤ a ≤ b ≤ N`. -/
theorem jc_two_point {P P1 P2 : R → R}
    (hd0 : ∀ K : Nat, ∃ ω, R.HasDerivOnR P P1 K ω) (hd1 : ∀ K : Nat, ∃ ω, R.HasDerivOnR P1 P2 K ω)
    (hr0 : ∀ {x y : R}, R.Eqv x y → R.Eqv (P x) (P y)) (hr1 : ∀ {x y : R}, R.Eqv x y → R.Eqv (P1 x) (P1 y))
    (hb0 : ∀ K : Nat, ∃ B : Nat, ∀ t, R.Le (R.abs t) (R.ofQ (mq K)) → R.Le (R.abs (P t)) (R.ofQ (mq B)))
    (hb1 : ∀ K : Nat, ∃ B : Nat, ∀ t, R.Le (R.abs t) (R.ofQ (mq K)) → R.Le (R.abs (P1 t)) (R.ofQ (mq B)))
    (hb2 : ∀ K : Nat, ∃ B : Nat, ∀ t, R.Le (R.abs t) (R.ofQ (mq K)) → R.Le (R.abs (P2 t)) (R.ofQ (mq B)))
    (hpos : ∀ K : Nat, ∃ c : Nat, ∀ t, R.Le (R.ofQ 0) t → R.Le t (R.ofQ (mq K)) → R.Le (R.ofQ (invSucc c)) (P t))
    {a b : R} {n N : Nat} (ha : R.Le (R.ofQ (invSucc n)) a) (hab : R.Le a b) (hb : R.Le b (R.ofQ (mq N)))
    (hE : ∀ t, R.Le a t → R.Le t b → R.Le (R.ofQ 0) (P t * P1 t + t * (P1 t * P1 t + -(P t * P2 t)))) :
    R.Le (R.ofQ 0) (b * (P1 a * P b) + -(a * (P a * P1 b))) := by
  have ha0 : R.Le (R.ofQ 0) a := R.le_trans (R.ofQ_le (invSucc_nonneg n)) ha
  have hb' : R.Le (R.ofQ (invSucc n)) b := R.le_trans ha hab
  have haN : R.Le (R.abs a) (R.ofQ (mq N)) := R.le_of_eqv_of_le (R.abs_of_nonneg ha0) (R.le_trans hab hb)
  have hbN : R.Le (R.abs b) (R.ofQ (mq N)) := R.le_of_eqv_of_le (R.abs_of_nonneg (R.le_trans ha0 hab)) hb
  -- the parameter range `[−M, M]`
  have hsa : R.Le (R.abs (R.logC n a)) (R.ofQ (mq (lgA (N + 5) n + 1))) :=
    R.le_mq_up (R.logC_bound n N haN) (Nat.le_succ _)
  have hsb : R.Le (R.abs (R.logC n b)) (R.ofQ (mq (lgA (N + 5) n + 1))) :=
    R.le_mq_up (R.logC_bound n N hbN) (Nat.le_succ _)
  have hea := jc_exp_logC n ha
  have heb := jc_exp_logC n hb'
  generalize R.logC n a = sa at hsa hea
  generalize R.logC n b = sb at hsb heb
  generalize lgA (N + 5) n + 1 = M at hsa hsb
  have hM1 : 1 ≤ M + 1 := Nat.le_add_left 1 M
  have hsab : R.Le sa sb := R.le_of_exp_le (R.le_of_eqv_of_le hea (R.le_of_le_of_eqv hab (R.eqv_symm heb)))
  -- work on `[−(M+1), M+1]` so that `1 ≤ M + 1`
  have hsa' : R.Le (R.abs sa) (R.ofQ (mq (M + 1))) := R.le_mq_up hsa (Nat.le_succ _)
  have hsb' : R.Le (R.abs sb) (R.ofQ (mq (M + 1))) := R.le_mq_up hsb (Nat.le_succ _)
  clear hsa hsb
  generalize M + 1 = M' at hM1 hsa' hsb'
  -- `exp` on `[−2M', 2M']`
  have hM2 : ∀ {x : R}, R.Le (R.abs x) (R.ofQ (mq M')) → R.Le (R.abs x) (R.ofQ (mq (2 * M'))) := fun hx =>
    R.le_mq_up hx (by omega)
  have hMM : ∀ {x h : R}, R.Le (R.abs x) (R.ofQ (mq M')) → R.Le (R.abs h) (R.ofQ (mq M')) →
      R.Le (R.abs (x + h)) (R.ofQ (mq (2 * M'))) := fun hx hh => R.le_mq_up (R.abs_add_mq hx hh) (by omega)
  have hexp2 : ∀ y, R.Le (R.abs y) (R.ofQ (mq (2 * M'))) → R.Le (R.abs (R.exp y)) (R.ofQ (mq (Cbd (2 * M' + 2) + 1))) :=
    fun y hy => R.le_mq_up (R.exp_bounded (2 * M') y hy) (Nat.le_succ _)
  have hexplo : ∀ y, R.Le (R.abs y) (R.ofQ (mq (2 * M'))) → R.Le (R.ofQ (invSucc (Cbd (2 * M' + 2) + 1))) (R.exp y) :=
    fun y hy => R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_succ _))) (jc_exp_lo hy)
  generalize Cbd (2 * M' + 2) + 1 = Kx at hexp2 hexplo
  have hKb : ∀ x, R.Le (R.abs x) (R.ofQ (mq M')) → R.Le (R.abs (R.exp x)) (R.ofQ (mq Kx)) :=
    fun x hx => hexp2 x (hM2 hx)
  have hKx1 : 1 ≤ Kx + 1 := Nat.le_add_left 1 Kx
  -- the data at `K = Kx + 1`
  obtain ⟨ω0, d0⟩ := hd0 (Kx + 1)
  obtain ⟨ω1, d1⟩ := hd1 (Kx + 1)
  obtain ⟨B0, b0⟩ := hb0 (Kx + 1)
  obtain ⟨B1, b1⟩ := hb1 (Kx + 1)
  obtain ⟨B2, b2⟩ := hb2 (Kx + 1)
  obtain ⟨c, hc⟩ := hpos (Kx + 1)
  have hKb1 : ∀ x, R.Le (R.abs x) (R.ofQ (mq M')) → R.Le (R.abs (R.exp x)) (R.ofQ (mq (Kx + 1))) :=
    fun x hx => R.le_mq_up (hKb x hx) (Nat.le_succ _)
  -- `t P(t) ≥ 1/(c'+1)` for `t = eˢ`, `|s| ≤ 2M'`
  have hT : ∀ y, R.Le (R.abs y) (R.ofQ (mq (2 * M'))) →
      R.Le (R.ofQ (invSucc (Kx * c + Kx + c))) (R.exp y * P (R.exp y)) := fun y hy => by
    have e0 := R.exp_nonneg y
    have hP := hc (R.exp y) e0 (R.le_trans (R.le_abs_self' _) (R.le_mq_up (hexp2 y hy) (Nat.le_succ _)))
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm (invSucc_mul_eqv Kx c)))
      (RE.eqv [] (e1 := .const (invSucc Kx * invSucc c)) (e2 := .mul (.const (invSucc Kx)) (.const (invSucc c)))
        fun _ => Q.eqv_refl _))) ?_
    exact rmul_le2 (hexplo y hy) hP e0 (R.ofQ_le (invSucc_nonneg c))
  generalize Kx * c + Kx + c = c' at hT
  -- derivatives
  have dE := R.exp_hasDerivR M'
  have dPE := R.HasDerivOnR.comp (B := B1 + (Kx + 1)) d0 dE (fun _ _ e => hr0 e) hKb1
    (fun y hy => R.le_mq_up (b1 y hy) (Nat.le_add_right _ _))
    (fun x hx => R.le_mq_up (hKb1 x hx) (Nat.le_add_left _ _)) hKx1
  have dP1E := R.HasDerivOnR.comp (B := B2 + (Kx + 1)) d1 dE (fun _ _ e => hr1 e) hKb1
    (fun y hy => R.le_mq_up (b2 y hy) (Nat.le_add_right _ _))
    (fun x hx => R.le_mq_up (hKb1 x hx) (Nat.le_add_left _ _)) hKx1
  have hP0 : ∀ x, R.Le (R.abs x) (R.ofQ (mq M')) → R.Le (R.abs (P (R.exp x))) (R.ofQ (mq B0)) :=
    fun x hx => b0 _ (hKb1 x hx)
  have hP1 : ∀ x, R.Le (R.abs x) (R.ofQ (mq M')) → R.Le (R.abs (P1 (R.exp x))) (R.ofQ (mq B1)) :=
    fun x hx => b1 _ (hKb1 x hx)
  have hP2 : ∀ x, R.Le (R.abs x) (R.ofQ (mq M')) → R.Le (R.abs (P2 (R.exp x))) (R.ofQ (mq B2)) :=
    fun x hx => b2 _ (hKb1 x hx)
  have dT := R.HasDerivOnR.mul (B := Kx + B0 + B1 * Kx) dE dPE
    (fun x h hx hh => R.le_mq_up (hexp2 _ (hMM hx hh)) (jc_le_add3 Kx B0 (B1 * Kx)).1)
    (fun x hx => R.le_mq_up (hP0 x hx) (jc_le_add3 Kx B0 (B1 * Kx)).2.1)
    (fun x hx => R.le_mq_up (hKb x hx) (jc_le_add3 Kx B0 (B1 * Kx)).1)
    (fun x hx => R.le_mq_up (R.abs_mul_mq (hP1 x hx) (hKb x hx)) (jc_le_add3 Kx B0 (B1 * Kx)).2.2)
  have hTd : ∀ x, R.Le (R.abs x) (R.ofQ (mq M')) →
      R.Le (R.abs (R.exp x * P (R.exp x) + R.exp x * (P1 (R.exp x) * R.exp x)))
        (R.ofQ (mq (Kx * B0 + Kx * (B1 * Kx)))) := fun x hx =>
    R.abs_add_mq (R.abs_mul_mq (hKb x hx) (hP0 x hx)) (R.abs_mul_mq (hKb x hx) (R.abs_mul_mq (hP1 x hx) (hKb x hx)))
  generalize Kx * B0 + Kx * (B1 * Kx) = BT at hTd
  have hTb : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq M')) →
      R.Le (R.abs (R.exp t * P (R.exp t))) (R.ofQ (mq (Kx * B0 + 1))) := fun x hx =>
    R.le_mq_up (R.abs_mul_mq (hKb x hx) (hP0 x hx)) (Nat.le_succ _)
  have hII : ∀ y, R.Le (R.abs (R.invC c' y * R.invC c' y)) (R.ofQ (mq ((c' + 1) * (c' + 1)))) := fun y =>
    R.abs_mul_mq (R.invC_bound c' y) (R.invC_bound c' y)
  have dI := R.HasDerivOnPos.comp_pos (B := (c' + 1) * (c' + 1) + BT) (jc_invC_der c' (Kx * B0 + 1)) dT
    (fun _ _ e => jc_invC_resp c' e) hT hTb
    (fun y _ => R.le_mq_up (jc_abs_negmul (hII y)) (Nat.le_add_right _ _))
    (fun x hx => R.le_mq_up (hTd x hx) (Nat.le_add_left _ _)) (Nat.le_add_left 1 _)
  have dG := R.HasDerivOnR.mul (B := B1 + (c' + 1) + B2 * Kx + (c' + 1) * (c' + 1) * BT) (R.HasDerivOnR.neg dP1E) dI
    (fun x h hx hh => R.le_mq_up (jc_abs_negmul (b1 _ (R.le_mq_up (hexp2 _ (hMM hx hh)) (Nat.le_succ _))))
      (jc_le_add4 B1 (c' + 1) (B2 * Kx) ((c' + 1) * (c' + 1) * BT)).1)
    (fun x _ => R.le_mq_up (R.invC_bound c' _) (jc_le_add4 B1 (c' + 1) (B2 * Kx) ((c' + 1) * (c' + 1) * BT)).2.1)
    (fun x hx => R.le_mq_up (jc_abs_negmul (R.abs_mul_mq (hP2 x hx) (hKb x hx)))
      (jc_le_add4 B1 (c' + 1) (B2 * Kx) ((c' + 1) * (c' + 1) * BT)).2.2.1)
    (fun x hx => R.le_mq_up (R.abs_mul_mq (jc_abs_negmul (hII _)) (hTd x hx))
      (jc_le_add4 B1 (c' + 1) (B2 * Kx) ((c' + 1) * (c' + 1) * BT)).2.2.2)
  -- monotonicity of `G`
  have mono := jc_mono dG
    (fun e => R.mul_respects (R.neg_respects (hr1 (R.exp_respects e)))
      (jc_invC_resp c' (R.mul_respects (R.exp_respects e) (hr0 (R.exp_respects e))))) hM1 hsa' hsb' hsab
    (fun t ht hst hts => by
      have u := R.mul_invC (hT t (hM2 ht))
      have hEt := hE (R.exp t) (R.le_of_eqv_of_le (R.eqv_symm hea) (R.exp_mono hst))
        (R.le_of_le_of_eqv (R.exp_mono hts) heb)
      exact R.le_of_le_of_eqv (R.mul_nonneg (R.mul_nonneg (R.mul_self_nonneg _) (R.exp_nonneg t)) hEt)
        (R.eqv_symm (jc_D_alg _ _ _ _ _ u)))
  -- back to `a`, `b`
  have eTa : R.Eqv (R.exp sa * P (R.exp sa)) (a * P a) := R.mul_respects hea (hr0 hea)
  have eTb : R.Eqv (R.exp sb * P (R.exp sb)) (b * P b) := R.mul_respects heb (hr0 heb)
  have lTa := R.le_of_le_of_eqv (hT sa (hM2 hsa')) eTa
  have lTb := R.le_of_le_of_eqv (hT sb (hM2 hsb')) eTb
  have mono' : R.Le (-P1 a * R.invC c' (a * P a)) (-P1 b * R.invC c' (b * P b)) :=
    R.le_of_eqv_of_le (R.mul_respects (R.neg_respects (hr1 (R.eqv_symm hea))) (jc_invC_resp c' (R.eqv_symm eTa)))
      (R.le_of_le_of_eqv mono (R.mul_respects (R.neg_respects (hr1 heb)) (jc_invC_resp c' eTb)))
  exact jc_fin_alg (R.mul_invC lTa) (R.mul_invC lTb) (R.le_trans (R.ofQ_le (invSucc_nonneg _)) lTa)
    (R.le_trans (R.ofQ_le (invSucc_nonneg _)) lTb) mono'

end Cx

end TDLean.Constructive
