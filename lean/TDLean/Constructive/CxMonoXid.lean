/-
  TDLean.Constructive.CxMonoXid -- **from the rate form of monotonicity to a strict sign of `Re (ξ′ · conj ξ)` with an
  explicit rate, and to the zeros of `ξ′`** (implications between reformulation-side statements; RH stays open).

  In `w`-coordinates (`Cx.Xi w = ξ(2w)`, critical line `Re w = 1/4`, derivative `Cx.Xid`), `Cx.XiMonoS`
  (`TDLean.Constructive.CxMonoSDef`) is the monotonicity of `|ξ|` to the right of the line with an exponential rate:
  `exp(2κ (Re w − 1/4 − γ/2)) · |ξ(w − γ)|² ≤ |ξ(w)|²` for `1/4 + γ/2 ≤ Re w ≤ X`, when `X ≥ 4 + γ` and
  `2κ (X − 1/4 − γ/2) ≤ γ/5`.

  Tools:
  * `Cx.ms_kappa`: the rate `κ = γ·c` is admissible in `XiMonoS` when `c ≥ 0` and `2c (X − 1/4) ≤ 1/5`.
  * `Cx.ms_lin`: `exp(2γc (t + γ − 1/4 − γ/2)) · P ≤ Q` with `t ≥ 1/4`, `P ≥ 0` gives
    `P + γ · (2c (t − 1/4) · P) ≤ Q` (from `1 + u ≤ exp u`; the term `γ²c · P ≥ 0` is dropped).
  * `Cx.ms_fwd`: the forward step of `XiMonoS` from `t + iy` to `t + γ + iy`, `γ = 1/(n+1)`, in this linear form.

  Statements, all under the hypothesis `XiMonoS`:
  * **`Cx.monoS_sign`**: for a rational `X ≥ 5`, a rational `c ≥ 0` with `2c (X − 1/4) ≤ 1/5` (for instance
    `c = 1/(10 (X − 1/4))`), and `1/4 ≤ Re w ≤ X − 1`:
    `c · (Re w − 1/4) · |ξ(w)|² ≤ Re (ξ′(w) · conj ξ(w))`. No division is used. (`N(t) = |ξ(t + iy)|²` has the
    derivative `2 Re (ξ′ · conj ξ)`, `Cx.far_normSq_deriv`; the forward steps give
    `N(t) + γ · (2c (t − 1/4) N(t)) ≤ N(t + γ)`, and `R.ms_deriv_ge` bounds the derivative from below.)
  * `Cx.monoS_sign_bd`: the same at every `w` with `Re w ≥ 1/4`, with the explicit constant
    `c = 2/(20 b + 95)`, `b = R.bound (Re w)` a natural number bound for `Re w` (this is `1/(10 (X − 1/4))` at
    `X = b + 5`).
  * `Cx.monoS_sign_gap`: for `Re w ≥ 1/4 + 1/(m+1)`: `(2/(20 b + 95)) · (1/(m+1)) · |ξ(w)|² ≤ Re (ξ′(w) · conj ξ(w))`.
  * **`Cx.monoS_xid_nozero`**, **`Cx.monoS_xid_nozero_left`**: `ξ′` has no exact zero with
    `Re w ≥ 1/4 + 1/(m+1)`, and none with `Re w ≤ 1/4 − 1/(m+1)`. (At such a zero the sign statement gives
    `|ξ(w)|² ≤ 0`, so `ξ(w) = 0`, which `Cx.mono_xi_nozero` excludes; the left side by `ξ′(1/2 − w) = −ξ′(w)`.)
  * **`Cx.monoS_xid_online`**: every exact zero of `ξ′` has `Re w = 1/4` (an equality of real numbers obtained from
    two negative statements; no comparison of real numbers is decided).

  `XiMonoS` is not proved here or elsewhere. Its plain form `XiMono` implies the Riemann hypothesis (`Cx.mono_rh`),
  so every statement of this module is an implication from a statement at least as strong as RH. That the zeros of
  `ξ′` lie on the critical line is a known consequence of RH; no converse is claimed. RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMonoSign
import TDLean.Constructive.CxMonoConvIdent

namespace TDLean.Constructive
open Q
set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qeqN" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; iring))


/-! ## The linearised forward step -/

/-- The rate `κ = γ·c` is admissible in `XiMonoS` when `c ≥ 0` and `2c (X − 1/4) ≤ 1/5`. -/
theorem ms_kappa {γ X c : Q} (hγ : Q.Le 0 γ) (hc : Q.Le 0 c)
    (hcX : Q.Le ((c + c) * (X + -invSucc 3)) (invSucc 4)) :
    Q.Le ((γ * c + γ * c) * (X + -(invSucc 3 + γ * invSucc 1))) (invSucc 4 * γ) := by
  have e : Q.Eqv (γ * ((c + c) * (X + -invSucc 3)) + -(γ * γ * c))
      ((γ * c + γ * c) * (X + -(invSucc 3 + γ * invSucc 1))) := by qeq
  have h1 : Q.Le (γ * ((c + c) * (X + -invSucc 3))) (γ * invSucc 4) := Q.mul_le_mul_left' hγ hcX
  have h2 : Q.Le (-(γ * γ * c)) 0 := Q.neg_nonpos (Q.mul_nonneg (Q.mul_nonneg hγ hγ) hc)
  have h3 : Q.Le (γ * ((c + c) * (X + -invSucc 3)) + -(γ * γ * c)) (γ * invSucc 4 + 0) := Q.add_le_add h1 h2
  have e' : Q.Eqv (γ * invSucc 4 + 0) (invSucc 4 * γ) := by qeq
  exact Q.le_of_eqv_of_le e (Q.le_of_le_of_eqv h3 e')

/-- `exp(2γc (t + γ − 1/4 − γ/2)) · P ≤ Q` with `t ≥ 1/4`, `P ≥ 0`, `γ, c ≥ 0` gives
  `P + γ · (2c (t − 1/4) · P) ≤ Q`. -/
theorem ms_lin {γ c : Q} (hγ : Q.Le 0 γ) (hc : Q.Le 0 c) {t P Q' : R} (ht : R.Le (R.ofQ (invSucc 3)) t)
    (hP : R.Le (R.ofQ 0) P)
    (h : R.Le (R.exp (R.ofQ (γ * c + γ * c) * (t + R.ofQ γ + -R.ofQ (invSucc 3 + γ * invSucc 1))) * P) Q') :
    R.Le (P + R.ofQ γ * (R.ofQ (c + c) * (t + -R.ofQ (invSucc 3)) * P)) Q' := by
  have hu : R.Le (R.ofQ 0) (R.ofQ (γ * c + γ * c) * (t + R.ofQ γ + -R.ofQ (invSucc 3 + γ * invSucc 1))) :=
    R.mul_nonneg (R.ofQ_le (Q.add_nonneg (Q.mul_nonneg hγ hc) (Q.mul_nonneg hγ hc)))
      (R.sub_nonneg (ms_half_step hγ ht))
  have h3 : R.Le (P + R.ofQ (γ * c + γ * c) * (t + R.ofQ γ + -R.ofQ (invSucc 3 + γ * invSucc 1)) * P) Q' :=
    R.ms_exp_lin hu hP h
  have hp : R.Le (R.ofQ 0) (R.ofQ (γ * γ * c) * P) :=
    R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg hγ hγ) hc)) hP
  have e : R.Eqv (R.ofQ γ * (R.ofQ (c + c) * (t + -R.ofQ (invSucc 3)) * P) + R.ofQ (γ * γ * c) * P)
      (R.ofQ (γ * c + γ * c) * (t + R.ofQ γ + -R.ofQ (invSucc 3 + γ * invSucc 1)) * P) :=
    RE.eqv [t, P]
      (e1 := .add (.mul (.const γ) (.mul (.mul (.const (c + c)) (.add (.var 0) (.neg (.const (invSucc 3)))))
        (.var 1))) (.mul (.const (γ * γ * c)) (.var 1)))
      (e2 := .mul (.mul (.const (γ * c + γ * c))
        (.add (.add (.var 0) (.const γ)) (.neg (.const (invSucc 3 + γ * invSucc 1))))) (.var 1))
      fun v => by qrh2
  have e0 : R.Eqv (R.ofQ γ * (R.ofQ (c + c) * (t + -R.ofQ (invSucc 3)) * P))
      (R.ofQ γ * (R.ofQ (c + c) * (t + -R.ofQ (invSucc 3)) * P) + R.ofQ 0) :=
    RE.eqv [R.ofQ γ * (R.ofQ (c + c) * (t + -R.ofQ (invSucc 3)) * P)]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc
  have h4 : R.Le (R.ofQ γ * (R.ofQ (c + c) * (t + -R.ofQ (invSucc 3)) * P))
      (R.ofQ (γ * c + γ * c) * (t + R.ofQ γ + -R.ofQ (invSucc 3 + γ * invSucc 1)) * P) :=
    R.le_of_eqv_of_le e0 (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) hp) e)
  exact R.le_trans (R.add_le_add (R.le_refl P) h4) h3

/-- **The forward step of `XiMonoS` in linear form**: for `X ≥ 5`, `c ≥ 0` with `2c (X − 1/4) ≤ 1/5`, and
  `1/4 ≤ t ≤ X − 1`: `N(t) + γ · (2c (t − 1/4) · N(t)) ≤ N(t + γ)` for `γ = 1/(n+1)`, `N(t) = |Xi (t + iy)|²`. -/
theorem ms_fwd (hS : XiMonoS) {X c : Q} (hX : Q.Le (mq 5) X) (hc : Q.Le 0 c)
    (hcX : Q.Le ((c + c) * (X + -invSucc 3)) (invSucc 4)) {t y : R}
    (ht : R.Le (R.ofQ (invSucc 3)) t) (htX : R.Le t (R.ofQ (X + -1))) (n : Nat) :
    R.Le (normSq (Xi ⟨t, y⟩) +
        R.ofQ (invSucc n) * (R.ofQ (c + c) * (t + -R.ofQ (invSucc 3)) * normSq (Xi ⟨t, y⟩)))
      (normSq (Xi ⟨t + R.ofQ (invSucc n), y⟩)) := by
  have hX4 : Q.Le (mq 4 + invSucc n) X :=
    Q.le_trans (Q.add_le_add (Q.le_refl (mq 4)) (invSucc_le_one n)) (Q.le_trans (by decide) hX)
  have h1 : R.Le (t + R.ofQ (invSucc n)) (R.ofQ (X + -1) + R.ofQ 1) :=
    R.add_le_add htX (R.ofQ_le (invSucc_le_one n))
  have htop : R.Le (t + R.ofQ (invSucc n)) (R.ofQ X) :=
    R.le_of_le_of_eqv h1 (RE.eqv [] (e1 := .add (.const (X + -1)) (.const 1)) (e2 := .const X)
      fun v => by qringc)
  have h : R.Le (R.exp (R.ofQ (invSucc n * c + invSucc n * c) *
        (t + R.ofQ (invSucc n) + -R.ofQ (invSucc 3 + invSucc n * invSucc 1))) *
      normSq (Xi ((⟨t + R.ofQ (invSucc n), y⟩ : Cx) + -ofR (R.ofQ (invSucc n)))))
      (normSq (Xi ⟨t + R.ofQ (invSucc n), y⟩)) :=
    hS (invSucc n) X (invSucc n * c) (ms_invSucc_pos n) hX4 (ms_kappa (invSucc_nonneg n) hc hcX)
      ⟨t + R.ofQ (invSucc n), y⟩ (ms_half_step (invSucc_nonneg n) ht) htop
  have h2 : R.Le (R.exp (R.ofQ (invSucc n * c + invSucc n * c) *
        (t + R.ofQ (invSucc n) + -R.ofQ (invSucc 3 + invSucc n * invSucc 1))) * normSq (Xi ⟨t, y⟩))
      (normSq (Xi ⟨t + R.ofQ (invSucc n), y⟩)) :=
    R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm (normSq_respects (Xi_respects (ms_step t y (invSucc n)))))) h
  exact ms_lin (invSucc_nonneg n) hc ht (normSq_nonneg _) h2

/-! ## The strict sign with an explicit rate -/

/-- **Under the rate form, a strict sign of `Re (ξ′ · conj ξ)` with an explicit rate**: for a rational `X ≥ 5`, a
  rational `c ≥ 0` with `2c (X − 1/4) ≤ 1/5` (for instance `c = 1/(10 (X − 1/4))`), and `1/4 ≤ Re w ≤ X − 1`:
  `c · (Re w − 1/4) · |Xi w|² ≤ Re (Xid w · conj (Xi w))`. -/
theorem monoS_sign (hS : XiMonoS) {X c : Q} (hX : Q.Le (mq 5) X) (hc : Q.Le 0 c)
    (hcX : Q.Le ((c + c) * (X + -invSucc 3)) (invSucc 4)) {w : Cx}
    (hre : R.Le (R.ofQ (invSucc 3)) w.re) (hreX : R.Le w.re (R.ofQ (X + -1))) :
    R.Le (R.ofQ c * (w.re + -R.ofQ (invSucc 3)) * normSq (Xi w)) (Xid w * conj (Xi w)).re := by
  obtain ⟨ω, hN⟩ := far_normSq_deriv (F := Xi) (G := Xid)
    (S := (R.bound w.re + 1) + (R.bound w.re + 1) + R.bound w.im) (Xi_hasDeriv _).2 (fun e => Xi_respects e)
    (fun hw => Xi_bd hw) (fun hw => Xid_bd hw) w.im (M := R.bound w.re + 1) (Nat.le_refl _)
  have hinc : ∀ n : Nat,
      R.Le (normSq (Xi ⟨w.re, w.im⟩) +
          R.ofQ (invSucc n) * (R.ofQ (c + c) * (w.re + -R.ofQ (invSucc 3)) * normSq (Xi ⟨w.re, w.im⟩)))
        (normSq (Xi ⟨w.re + R.ofQ (invSucc n), w.im⟩)) := fun n => ms_fwd hS hX hc hcX hre hreX n
  have h2 : R.Le (R.ofQ (c + c) * (w.re + -R.ofQ (invSucc 3)) * normSq (Xi ⟨w.re, w.im⟩))
      (R.ofQ (mq 2) * (Xid ⟨w.re, w.im⟩ * conj (Xi ⟨w.re, w.im⟩)).re) :=
    R.ms_deriv_ge hN (Nat.succ_le_succ (Nat.zero_le _)) (R.abs_le_bound1 w.re) hinc
  exact R.ms_half h2

/-- **The strict sign at every point right of the line, with an explicit constant**: for `Re w ≥ 1/4`,
  `(2/(20 b + 95)) · (Re w − 1/4) · |Xi w|² ≤ Re (Xid w · conj (Xi w))`, `b = R.bound (Re w)`. -/
theorem monoS_sign_bd (hS : XiMonoS) (w : Cx) (hre : R.Le (R.ofQ (invSucc 3)) w.re) :
    R.Le (R.ofQ (mq 2 * invSucc (20 * R.bound w.re + 94)) * (w.re + -R.ofQ (invSucc 3)) * normSq (Xi w))
      (Xid w * conj (Xi w)).re := by
  have hX : Q.Le (mq 5) (mq (R.bound w.re + 5)) := ofInt_le (Int.ofNat_le.mpr (Nat.le_add_left 5 _))
  have hc : Q.Le 0 (mq 2 * invSucc (20 * R.bound w.re + 94)) := Q.mul_nonneg (by decide) (invSucc_nonneg _)
  have e : Q.Eqv ((mq 2 * invSucc (20 * R.bound w.re + 94) + mq 2 * invSucc (20 * R.bound w.re + 94)) *
      (mq (R.bound w.re + 5) + -invSucc 3)) (invSucc 4) := by qeqN
  have e' : Q.Eqv (mq (R.bound w.re + 4)) (mq (R.bound w.re + 5) + -1) := by qeq
  have hb : Q.Le (mq (R.bound w.re)) (mq (R.bound w.re + 4)) := ofInt_le (Int.ofNat_le.mpr (Nat.le_add_right _ 4))
  have hreX : R.Le w.re (R.ofQ (mq (R.bound w.re + 5) + -1)) :=
    R.le_trans (le_bound_mq w.re) (R.ofQ_le (Q.le_of_le_of_eqv hb e'))
  exact monoS_sign hS hX hc (Q.le_of_eqv e) hre hreX

/-- The strict sign at distance `1/(m+1)` right of the line: for `Re w ≥ 1/4 + 1/(m+1)`,
  `(2/(20 b + 95)) · (1/(m+1)) · |Xi w|² ≤ Re (Xid w · conj (Xi w))`, `b = R.bound (Re w)`. -/
theorem monoS_sign_gap (hS : XiMonoS) (w : Cx) (m : Nat) (hre : R.Le (R.ofQ (invSucc 3 + invSucc m)) w.re) :
    R.Le (R.ofQ (mq 2 * invSucc (20 * R.bound w.re + 94)) * R.ofQ (invSucc m) * normSq (Xi w))
      (Xid w * conj (Xi w)).re := by
  have hre0 : R.Le (R.ofQ (invSucc 3)) w.re :=
    R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right (invSucc_nonneg m))) hre
  have hc : Q.Le 0 (mq 2 * invSucc (20 * R.bound w.re + 94)) := Q.mul_nonneg (by decide) (invSucc_nonneg _)
  have h1 : R.Le (R.ofQ (invSucc 3 + invSucc m) + -R.ofQ (invSucc 3)) (w.re + -R.ofQ (invSucc 3)) :=
    R.add_le_add hre (R.le_refl _)
  have hg : R.Le (R.ofQ (invSucc m)) (w.re + -R.ofQ (invSucc 3)) :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc m))
      (e2 := .add (.const (invSucc 3 + invSucc m)) (.neg (.const (invSucc 3)))) fun v => by qring) h1
  have h2 : R.Le (R.ofQ (mq 2 * invSucc (20 * R.bound w.re + 94)) * R.ofQ (invSucc m) * normSq (Xi w))
      (R.ofQ (mq 2 * invSucc (20 * R.bound w.re + 94)) * (w.re + -R.ofQ (invSucc 3)) * normSq (Xi w)) :=
    R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le hc) hg) (normSq_nonneg _)
  exact R.le_trans h2 (monoS_sign_bd hS w hre0)

/-! ## The zeros of `ξ′` -/

/-- **Under the rate form, `ξ′` has no exact zero with `Re w ≥ 1/4 + 1/(m+1)`** (in `s = 2w`:
  `Re s ≥ 1/2 + 2/(m+1)`). -/
theorem monoS_xid_nozero (hS : XiMonoS) (w : Cx) (m : Nat) (hre : R.Le (R.ofQ (invSucc 3 + invSucc m)) w.re) :
    Eqv (Xid w) (ofR (R.ofQ 0)) → False := by
  intro h0
  have ez : R.Eqv (Xid w * conj (Xi w)).re (R.ofQ 0) :=
    (eqv_trans (mul_respects h0 (eqv_refl (conj (Xi w)))) (zero_mul_eqv _)).1
  have h1 : R.Le (R.ofQ (mq 2 * invSucc (20 * R.bound w.re + 94)) * R.ofQ (invSucc m) * normSq (Xi w)) (R.ofQ 0) :=
    R.le_of_le_of_eqv (monoS_sign_gap hS w m hre) ez
  have h3 : R.Le (normSq (Xi w)) (R.ofQ 0) := R.ms_nonpos h1
  exact mono_xi_nozero (monoS_mono hS) w m hre (eqv_zero_of_normSq (R.le_antisymm h3 (normSq_nonneg _)))

/-- **Under the rate form, `ξ′` has no exact zero with `Re w ≤ 1/4 − 1/(m+1)`** (by `ξ′(1/2 − w) = −ξ′(w)`). -/
theorem monoS_xid_nozero_left (hS : XiMonoS) (w : Cx) (m : Nat)
    (hre : R.Le w.re (R.ofQ (invSucc 3 + -invSucc m))) : Eqv (Xid w) (ofR (R.ofQ 0)) → False := by
  intro h0
  have h1 : R.Le (R.ofQ (invSucc 1) + -R.ofQ (invSucc 3 + -invSucc m)) (R.ofQ (invSucc 1) + -w.re) :=
    R.add_le_add (R.le_refl _) (R.neg_le_neg hre)
  have hre' : R.Le (R.ofQ (invSucc 3 + invSucc m)) (hf + -w).re :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 3 + invSucc m))
      (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3 + -invSucc m)))) fun v => by qrh2) h1
  have h0' : Eqv (Xid (hf + -w)) (ofR (R.ofQ 0)) :=
    eqv_trans (Xid_symm w) (eqv_trans (neg_respects h0) neg_zero_eqv)
  exact monoS_xid_nozero hS (hf + -w) m hre' h0'

/-- **Under the rate form, every exact zero of `ξ′` is on the critical line**: `Re w = 1/4` (in `s = 2w`:
  `Re s = 1/2`). -/
theorem monoS_xid_online (hS : XiMonoS) {w : Cx} (h0 : Eqv (Xid w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) :=
  R.le_antisymm
    (R.le_of_not_lt fun h => monoS_xid_nozero hS w _ (gd_gap h) h0)
    (R.le_of_not_lt fun h => monoS_xid_nozero_left hS w _ (gd_gap2 h) h0)

end Cx
end TDLean.Constructive
