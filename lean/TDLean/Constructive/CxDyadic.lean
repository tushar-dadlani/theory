/-
  TDLean.Constructive.CxDyadic -- **W399: `∫ dt/|t|` is a logarithm, by dyadic pieces**.

  * `Cx.uci_clampQ2`, `Cx.intI_piece`: a bound for `h` on `[a, b]` alone bounds `∫ₐᵇ h` (the integrand clamped to
    `[a, b]` has the same integral, `intI_congr_on`);
  * **`Cx.dyad_pos`**: if `‖h(t)‖ ≤ B/2^k` for `t ≥ 2^k`, then `‖∫₁ᵇ h‖ ≤ 4KB` for `1 ≤ b ≤ 2^K` — the piece
    `[2^k, 2^{k+1}]` contributes at most `2B`, so the integral grows like `log b`, not like `b` (the decay is needed
    only up to an upper limit `U ≥ b`).

  This is what keeps the left side of the Perron contour at `x^{σ₁} log T` instead of `x^{σ₁} T`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPerron1Psi
import TDLean.Constructive.CxLogBC
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable {h : R → Cx} {M : Nat} {ω : Nat → Nat} (hh : UCI h M ω)

include hh in
theorem uci_clampQ2 {a b : Q} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    UCI (fun t => h (R.clampQ a b t)) M ω := fun k x y _ _ hxy =>
  hh k _ _ (clamp_abs_le ha hb hab x) (clamp_abs_le ha hb hab y) (R.le_trans (R.clampQ_lip a b x y) hxy)

include hh in
/-- **A bound on `[a, b]` alone bounds `∫ₐᵇ h`.** -/
theorem intI_piece (hhe : ∀ x y, R.Eqv x y → Eqv (h x) (h y)) {a b : Q} (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) {C : R} (hC : R.Le (R.ofQ 0) C)
    (hB : ∀ t, R.Le (R.ofQ a) t → R.Le t (R.ofQ b) → R.Le (norm (h t)) C) :
    R.Le (norm (intI h hh ha hb)) (C * R.ofQ (Q.abs (b - a)) + C * R.ofQ (Q.abs (b - a))) := by
  have hc := uci_clampQ2 hh hab ha hb
  have e := intI_congr_on hh hc ha hb ha hb hab fun q h1 h2 =>
    hhe _ _ (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2)))
  exact R.le_of_eqv_of_le (norm_respects e) (intI_bound_R hc ha hb hC fun y _ =>
    hB _ (R.clampQ_lo a b y) (R.clampQ_hi hab y))

end

/-! ### Dyadic pieces -/

theorem q_one_le_p2 (k : Nat) : Q.Le 1 (mq (2 ^ k)) := by
  unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  have h2 : ((1 : Nat) : Int) ≤ ((2 ^ k : Nat) : Int) := Int.ofNat_le.mpr Nat.one_le_two_pow
  omega

theorem q_p2_lt (K : Nat) (hK : 1 ≤ K) : Q.Lt 1 (mq (2 ^ K)) := by
  unfold Q.Lt mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  have h : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (show 0 < 2 by decide) hK
  have h2 : ((2 ^ 1 : Nat) : Int) ≤ ((2 ^ K : Nat) : Int) := Int.ofNat_le.mpr h
  omega

/-- `(b − a)/(Q+1) ≤ 1` when `Q+1 ≤ a ≤ b ≤ 2(Q+1)`. -/
theorem q_piece (Q0 : Nat) {a b : Q} (ha : Q.Le (mq (Q0 + 1)) a) (hab : Q.Le a b) (hb : Q.Le b (mq (2 * (Q0 + 1)))) :
    Q.Le (invSucc Q0 * Q.abs (b - a)) 1 := by
  have hd : Q.Le 0 (b - a) := Q.le_trans (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; iring)) (Q.add_le_add hab (Q.le_refl (-a)))
  have hba : Q.Le (b - a) (mq (Q0 + 1)) :=
    Q.le_trans (Q.add_le_add hb (Q.neg_le_neg' ha)) (Q.le_of_eqv (by
      unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
  refine Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg _) (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg hd))
    hba)) (Q.le_of_eqv ?_)
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- `2^k = (2^k − 1) + 1`. -/
theorem p2_pred (k : Nat) : 2 ^ k - 1 + 1 = 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega

section
variable {h : R → Cx} {M : Nat} {ω : Nat → Nat} (hh : UCI h M ω) (hhe : ∀ x y, R.Eqv x y → Eqv (h x) (h y))
  {B : R} (hB0 : R.Le (R.ofQ 0) B) {U : Q}
  (hdec : ∀ (k : Nat) (t : R), R.Le (R.ofQ (mq (2 ^ k))) t → R.Le t (R.ofQ U) →
    R.Le (norm (h t)) (B * R.ofQ (invSucc (2 ^ k - 1))))
  (h1 : Q.Le (Q.abs 1) (mq M))

include hh hhe hB0 hdec in
/-- One dyadic piece `[a, b] ⊆ [2^k, 2^{k+1}]` contributes at most `2B`. -/
theorem dyad_piece (k : Nat) {a b : Q} (ha2 : Q.Le (mq (2 ^ k)) a) (hab : Q.Le a b) (hb2 : Q.Le b (mq (2 ^ (k + 1))))
    (hbU : Q.Le b U) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    R.Le (norm (intI h hh ha hb)) (B * R.ofQ (mq 2)) := by
  have hC := R.mul_nonneg hB0 (R.ofQ_le (invSucc_nonneg (2 ^ k - 1)))
  have p := intI_piece hh hhe hab ha hb hC fun t ht ht' => hdec k t (R.le_trans (R.ofQ_le ha2) ht)
    (R.le_trans ht' (R.ofQ_le hbU))
  have hq : Q.Le (invSucc (2 ^ k - 1) * Q.abs (b - a)) 1 := by
    have e := p2_pred k
    refine q_piece (2 ^ k - 1) (by rw [e]; exact ha2) hab ?_
    rw [e, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm]]; exact hb2
  refine R.le_trans p (R.le_trans (R.le_of_eqv (RE.eqv [B] (e1 := .add
      (.mul (.mul (.var 0) (.const (invSucc (2 ^ k - 1)))) (.const (Q.abs (b - a))))
      (.mul (.mul (.var 0) (.const (invSucc (2 ^ k - 1)))) (.const (Q.abs (b - a)))))
    (e2 := .mul (.var 0) (.add (.const (invSucc (2 ^ k - 1) * Q.abs (b - a))) (.const (invSucc (2 ^ k - 1) * Q.abs (b - a)))))
    fun v => by qrp)) (R.mul_le_mul_left' hB0 (R.ofQ_le (Q.le_trans (Q.add_le_add hq hq) ?_))))
  unfold Q.Le mq ofInt; decide

theorem q_lt_or_le (a b : Q) : Q.Lt a b ∨ Q.Le b a := by
  unfold Q.Lt Q.Le; exact Int.lt_or_le _ _

theorem q_abs_mid {c b : Q} {M : Nat} (h0 : Q.Le 0 c) (hcb : Q.Le c b) (hb : Q.Le (Q.abs b) (mq M)) :
    Q.Le (Q.abs c) (mq M) :=
  Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg h0)) (Q.le_trans hcb (Q.le_trans (Q.le_abs_self b) hb))

include hh hhe hB0 hdec in
/-- **`‖∫₁ᵇ h‖ ≤ (4K+2)B`** for `1 ≤ b ≤ 2^K`. -/
theorem dyad_pos (K : Nat) : ∀ {b : Q} (hb1 : Q.Le 1 b) (hbK : Q.Le b (mq (2 ^ K))) (hbU : Q.Le b U)
    (hb : Q.Le (Q.abs b) (mq M)),
    R.Le (norm (intI h hh h1 hb)) (B * R.ofQ (mq (4 * K + 2))) := by
  have hmono : ∀ a c : Nat, a ≤ c → R.Le (B * R.ofQ (mq a)) (B * R.ofQ (mq c)) := fun a c h =>
    R.mul_le_mul_left' hB0 (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr h)))
  induction K with
  | zero =>
    intro b hb1 hbK hbU hb
    exact dyad_piece hh hhe hB0 hdec 0 (Q.le_refl _) hb1 (Q.le_trans hbK (by unfold Q.Le mq ofInt; decide)) hbU h1 hb
  | succ K ih =>
    intro b hb1 hbK hbU hb
    rcases q_lt_or_le (mq (2 ^ K)) b with hlt | hle
    · rcases Nat.eq_zero_or_pos K with hK | hK
      · subst hK
        exact R.le_trans (dyad_piece hh hhe hB0 hdec 0 (Q.le_refl _) hb1 hbK hbU h1 hb) (hmono _ _ (by omega))
      · have hc0 : Q.Le 0 (mq (2 ^ K)) := ofInt_nonneg _
        have hcM := q_abs_mid hc0 (Q.le_of_lt hlt) hb
        have e := intI_split hh hhe h1 hcM hb (q_p2_lt K hK) hlt
        have i1 := ih (q_one_le_p2 _) (Q.le_refl _) (Q.le_trans (Q.le_of_lt hlt) hbU) hcM
        have i2 := dyad_piece hh hhe hB0 hdec K (Q.le_refl _) (Q.le_of_lt hlt) hbK hbU hcM hb
        refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add i1 i2) ?_))
        refine R.le_trans (R.le_of_eqv (RE.eqv [B] (e1 := .add (.mul (.var 0) (.const (mq (4 * K + 2))))
          (.mul (.var 0) (.const (mq 2)))) (e2 := .mul (.var 0) (.const (mq (4 * K + 2 + 2)))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring))
          (hmono _ _ (by omega))
    · exact R.le_trans (ih hb1 hle hbU hb) (hmono _ _ (by omega))

/-- **The mirror image**: `‖∫_{−b}^{−1} h‖ ≤ (4K+2)B` if `‖h(t)‖ ≤ B/2^k` for `t ≤ −2^k`. -/
theorem dyad_neg {h : R → Cx} {M : Nat} {ω : Nat → Nat} (hh : UCI h M ω) (hhe : ∀ x y, R.Eqv x y → Eqv (h x) (h y))
    {B : R} (hB0 : R.Le (R.ofQ 0) B)
    {U : Q} (hdec : ∀ (k : Nat) (t : R), R.Le t (-R.ofQ (mq (2 ^ k))) → R.Le (-R.ofQ U) t →
      R.Le (norm (h t)) (B * R.ofQ (invSucc (2 ^ k - 1))))
    (h1 : Q.Le (Q.abs 1) (mq M)) (K : Nat) {b : Q} (hb1 : Q.Le 1 b) (hbK : Q.Le b (mq (2 ^ K))) (hbU : Q.Le b U)
    (hb : Q.Le (Q.abs b) (mq M)) (hnb : Q.Le (Q.abs (-b)) (mq M)) (hn1 : Q.Le (Q.abs (-1)) (mq M)) :
    R.Le (norm (intI h hh hnb hn1)) (B * R.ofQ (mq (4 * K + 2))) := by
  have eneg : ∀ x : R, R.Eqv (R.abs (R.ofQ 0 + -x)) (R.abs x) := fun x =>
    R.eqv_trans (R.abs_respects (RE.eqv [x] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
      fun v => by qr2)) (R.abs_neg_eqv x)
  have hh' : UCI (fun x => h (R.ofQ 0 + -x)) M ω := fun k x y hx hy hxy =>
    hh k _ _ (R.le_of_eqv_of_le (eneg x) hx) (R.le_of_eqv_of_le (eneg y) hy)
      (R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [x, y]
        (e1 := .add (.add (.const 0) (.neg (.var 0))) (.neg (.add (.const 0) (.neg (.var 1)))))
        (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qr2)) (R.abs_neg_eqv _)) hxy)
  have hhe' : ∀ x y, R.Eqv x y → Eqv (h (R.ofQ 0 + -x)) (h (R.ofQ 0 + -y)) := fun x y e =>
    hhe _ _ (R.add_respects (R.eqv_refl _) (R.neg_respects e))
  have hdec' : ∀ (k : Nat) (t : R), R.Le (R.ofQ (mq (2 ^ k))) t → R.Le t (R.ofQ U) →
      R.Le (norm (h (R.ofQ 0 + -t))) (B * R.ofQ (invSucc (2 ^ k - 1))) := fun k t ht htU =>
    hdec k _ (R.le_trans (R.le_of_eqv (RE.eqv [t] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
      fun v => by qr2)) (R.neg_le_neg ht)) (R.le_trans (R.neg_le_neg htU) (R.le_of_eqv (RE.eqv [t]
        (e1 := .neg (.var 0)) (e2 := .add (.const 0) (.neg (.var 0))) fun v => by qr2)))
  have d := dyad_pos hh' hhe' hB0 hdec' h1 K hb1 hbK hbU hb
  have ha' : Q.Le (Q.abs (0 - b)) (mq M) := Q.le_of_eqv_of_le (Q.abs_respects (by
    unfold Q.Eqv; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; iring_nf)) hnb
  have hb' : Q.Le (Q.abs (0 - 1)) (mq M) := Q.le_trans (by unfold Q.Le Q.abs; decide) hn1
  have r := intI_refl 0 hh hh' hhe hb1 h1 hb ha' hb'
  have en := intI_endpoints hh hh hhe (a := 0 - b) (b := 0 - 1) (a' := -b) (b' := -1) (by
    unfold Q.Eqv; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; iring_nf) (by unfold Q.Eqv; decide) ha' hb' hnb hn1
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans r en))) d

end

end Cx

end TDLean.Constructive
