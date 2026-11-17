/-
  TDLean.Constructive.CxQuasiLadder -- **W834: the quasi-RH ladder `Q(σ)`, closed at every rational `σ ∈ [½, 1)`**
  (move 8 of `docs/rh_status.md`). A map between approaches: it does not move `σ`; `Θ < 1` stays open.

  Conventions. `σ` is a level in `s`; `Cx.ZCut` and `Cx.zcertChk` are stated in `w = s/2`, so the level there is
  `q = σ/2` (written `σ * invSucc 1`). The rungs at `σ`:
  * `ZeroFreeHalfPlaneU σ` (uniform rates) and `ZeroFreeHalfPlane σ` (pointwise rates) -- the zero language;
  * `Cx.NoZeroQ σ` -- no exact zero of `(s−1)ζ(s)` with `Re s > σ` (negative form);
  * `Cx.ThetaLe σ` -- `Θ ≤ σ`: no rational `q > σ/2` in `Cx.ZCut`;
  * **`Cx.CertRung σ`** -- every certificate `d` of `Cx.zcertChk` at every `q > σ/2` is rejected (a Π⁰₁ form, via
    `Cx.zcut_sigma01`);
  * **`Cx.MertensRung σ`** -- `M(x) = O(x^θ)` for every rational `θ > σ` (Möbius language);
  * **`Cx.PSRung σ`** -- `ψ(x) = x + O(x^θ)` for every rational `θ > σ` (prime language);
  * `Cx.MonoFrom σ` -- `|ξ|` non-decreasing to the right on `Re s ≥ σ` (one direction only: it implies the rest).

  Bridges (all at every rational `σ` with `½ ≤ σ < 1`, no `Classical.choice`):
  `zfhpU → zfhp → ThetaLe → NoZeroQ → zfhpU` (`Cx.zfh_thetaLe`, `Cx.thetaLe_nozero`, `Cx.nzQ_zfhpU`);
  `ThetaLe ↔ CertRung` (`Cx.thetaLe_iff_cert`); `zfhpU → MertensRung → zfhpU` (`Cx.zfhpU_mertensRung`,
  `Cx.mertensRung_zfhpU`); `zfhpU → PSRung → zfhpU` (`Cx.zfhpU_psRung`, `Cx.psRung_zfhpU`); `MonoFrom → ThetaLe`
  (`Cx.mono_thetaLe`). **`Cx.QLadder σ`** bundles the rungs; `Cx.qladder_of_*` builds it from any one of them
  (`Cx.qladder_iff_*`); at `σ = ½` the Θ rung is `Cx.RiemannHypothesis` (`Cx.thetaLe_half_iff_rh`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQuasiNZ
import TDLean.Constructive.CxZCertComp
import TDLean.Constructive.CxPSZFH
import TDLean.Constructive.CxRHMertensHalf
import TDLean.Constructive.CxZFHPS

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## The rungs -/

/-- **The certificate rung**: `zcertChk q d = false` for every certificate `d` and every `q > σ/2`. -/
def CertRung (σ : Q) : Prop := ∀ (q : Q) (d : ZData), Q.Lt (σ * invSucc 1) q → zcertChk q d = false

/-- **The Möbius rung**: `M(n+1) = O((n+1)^θ)` for every rational `θ > σ`. -/
def MertensRung (σ : Q) : Prop := ∀ θ : Q, Q.Lt σ θ → ∃ C : Nat, MertensBound (R.ofQ θ) C

/-- **The prime rung**: `ψ(n) = n + O(n^θ)` for every rational `θ > σ`. -/
def PSRung (σ : Q) : Prop := ∀ θ : Q, Q.Lt σ θ → PNTPowerSaving (R.ofQ θ)

/-- **The quasi-RH ladder at `σ`**: all rungs at once. -/
structure QLadder (σ : Q) : Prop where
  zfhU : ZeroFreeHalfPlaneU (R.ofQ σ)
  zfh : ZeroFreeHalfPlane (R.ofQ σ)
  nozero : NoZeroQ σ
  theta : ThetaLe σ
  cert : CertRung σ
  mertens : MertensRung σ
  ps : PSRung σ

/-! ## Small rational facts -/

theorem q_le_of_not_lt {a b : Q} (h : ¬ Q.Lt a b) : Q.Le b a := by
  unfold Q.Lt at h; unfold Q.Le; omega

/-- A rational strictly between `σ` and `1`. -/
theorem q_mid {σ : Q} (h : Q.Lt σ 1) :
    Q.Lt σ (σ + invSucc (2 * (1 + -σ).den + 1)) ∧ Q.Lt (σ + invSucc (2 * (1 + -σ).den + 1)) 1 := by
  have hE := q_inv_den_le _ (q_sub_pos h)
  generalize (1 + -σ).den = E at hE
  refine ⟨zc_lt σ _, q_lt_of_add (2 * E + 1) (Q.le_trans (Q.le_of_eqv (zc_half σ E)) ?_)⟩
  exact Q.le_trans (Q.add_le_add (Q.le_refl σ) hE) (Q.le_of_eqv (by qeq))

/-- A property of exponents that is monotone and holds on `(σ, 1)` holds on `(σ, ∞)`. -/
theorem beyond_one {σ : Q} {P : Q → Prop} (hσ1 : Q.Lt σ 1) (hmono : ∀ a b, P a → Q.Le a b → P b)
    (h : ∀ θ, Q.Lt σ θ → Q.Lt θ 1 → P θ) : ∀ θ, Q.Lt σ θ → P θ := fun θ hθ =>
  if hθ1 : Q.Lt θ 1 then h θ hθ hθ1 else
    hmono _ θ (h _ (q_mid hσ1).1 (q_mid hσ1).2) (Q.le_of_lt (Q.lt_of_lt_of_le (q_mid hσ1).2 (q_le_of_not_lt hθ1)))

theorem q_half_lt_rat {σ : Q} (m : Nat) : Q.Lt σ (σ + invSucc (2 * m + 1)) := zc_lt σ _

/-! ## The certificate rung -/

/-- **`Θ ≤ σ` ⇔ every certificate above `σ/2` is rejected.** -/
theorem thetaLe_iff_cert {σ : Q} : ThetaLe σ ↔ CertRung σ := by
  constructor
  · intro hT q d hq
    cases hc : zcertChk q d with
    | false => rfl
    | true => exact absurd (zcut_sigma01.2 ⟨d, hc⟩) (hT q hq)
  · intro hC q hq hz
    obtain ⟨d, hd⟩ := zcut_sigma01.1 hz
    rw [hC q d hq] at hd
    exact Bool.false_ne_true hd

/-! ## The Möbius and prime rungs -/

theorem rung_margin (σ : Q) (m : Nat) :
    R.Le (R.ofQ (σ + invSucc (2 * m + 1)) + R.ofQ (invSucc (2 * m + 1))) (R.ofQ σ + R.ofQ (invSucc m)) :=
  R.le_of_eqv (R.eqv_trans R.ofQ_add (R.eqv_trans (R.ofQ_eqv (zc_half σ m)) (R.eqv_symm R.ofQ_add)))

/-- **Möbius ⇒ zero-free**, at every `σ ≥ 0`. -/
theorem mertensRung_zfhpU {σ : Q} (hσ : Q.Le 0 σ) (h : MertensRung σ) : ZeroFreeHalfPlaneU (R.ofQ σ) := fun m S => by
  obtain ⟨C, hC⟩ := h _ (q_half_lt_rat m)
  have h0 : R.Le (R.ofQ 0) (R.ofQ (σ + invSucc (2 * m + 1))) :=
    R.ofQ_le (Q.add_nonneg hσ (invSucc_nonneg _))
  obtain ⟨k, hk⟩ := mertens_zfhp hC h0 (2 * m + 1) S
  exact ⟨k, fun j S' s hs hS' hS hre => hk j S' s hs hS' hS (R.le_trans (rung_margin σ m) hre)⟩

/-- **Primes ⇒ zero-free**, at every `σ ≥ 0`. -/
theorem psRung_zfhpU {σ : Q} (hσ : Q.Le 0 σ) (h : PSRung σ) : ZeroFreeHalfPlaneU (R.ofQ σ) := fun m S => by
  obtain ⟨k, hk⟩ := ps_zfhp (Q.add_nonneg hσ (invSucc_nonneg _)) (h _ (q_half_lt_rat m)) (2 * m + 1) S
  exact ⟨k, fun j S' s hs hS' hS hre => hk j S' s hs hS' hS (R.le_trans (rung_margin σ m) hre)⟩

/-- **Zero-free ⇒ Möbius**, at every `½ ≤ σ < 1`. -/
theorem zfhpU_mertensRung {σ : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ)) (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) :
    MertensRung σ :=
  beyond_one (P := fun θ => ∃ C : Nat, MertensBound (R.ofQ θ) C) hσ1
    (fun _ _ ⟨C, hC⟩ hab => ⟨C, mb_mono hC hab⟩) (fun _ hθ hθ1 => zfh_mertens hz hσ hθ hθ1)

/-- **Zero-free ⇒ primes**, at every `½ ≤ σ < 1`. -/
theorem zfhpU_psRung {σ : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ)) (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) :
    PSRung σ :=
  beyond_one (P := fun θ => PNTPowerSaving (R.ofQ θ)) hσ1
    (fun _ _ h hab => pns_mono h hab) (fun _ hθ hθ1 => zfh_power_saving hz hσ hθ hθ1)

/-! ## The ladder -/

/-- **The ladder from the uniform zero-free half-plane.** -/
theorem qladder_of_zfhpU {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) (hz : ZeroFreeHalfPlaneU (R.ofQ σ)) :
    QLadder σ :=
  have hp := zfhpU_zfhp hz
  have hT := zfh_thetaLe hp hσ
  ⟨hz, hp, thetaLe_nozero hT hσ, hT, thetaLe_iff_cert.1 hT, zfhpU_mertensRung hz hσ hσ1, zfhpU_psRung hz hσ hσ1⟩

/-- From the pointwise zero-free half-plane. -/
theorem qladder_of_zfhp {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) (h : ZeroFreeHalfPlane (R.ofQ σ)) :
    QLadder σ := qladder_of_zfhpU hσ hσ1 (zfhp_zfhpU h hσ hσ1)

/-- From the absence of exact zeros. -/
theorem qladder_of_nozero {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) (h : NoZeroQ σ) : QLadder σ :=
  qladder_of_zfhpU hσ hσ1 (nzQ_zfhpU h hσ hσ1)

/-- From `Θ ≤ σ`. -/
theorem qladder_of_theta {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) (h : ThetaLe σ) : QLadder σ :=
  qladder_of_nozero hσ hσ1 (thetaLe_nozero h hσ)

/-- From the certificate rung. -/
theorem qladder_of_cert {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) (h : CertRung σ) : QLadder σ :=
  qladder_of_theta hσ hσ1 (thetaLe_iff_cert.2 h)

/-- From the Möbius rung. -/
theorem qladder_of_mertens {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) (h : MertensRung σ) : QLadder σ :=
  qladder_of_zfhpU hσ hσ1 (mertensRung_zfhpU (Q.le_trans (invSucc_nonneg 1) hσ) h)

/-- From the prime rung. -/
theorem qladder_of_ps {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) (h : PSRung σ) : QLadder σ :=
  qladder_of_zfhpU hσ hσ1 (psRung_zfhpU (Q.le_trans (invSucc_nonneg 1) hσ) h)

/-- From the monotonicity rung (one direction). -/
theorem qladder_of_mono {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) (h : MonoFrom σ) : QLadder σ :=
  qladder_of_theta hσ hσ1 (mono_thetaLe h (Q.le_trans (invSucc_nonneg 1) hσ))

/-! ## The equivalences, one per rung -/

theorem qladder_iff_zfhpU {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) :
    QLadder σ ↔ ZeroFreeHalfPlaneU (R.ofQ σ) := ⟨fun h => h.zfhU, qladder_of_zfhpU hσ hσ1⟩
theorem qladder_iff_zfhp {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) :
    QLadder σ ↔ ZeroFreeHalfPlane (R.ofQ σ) := ⟨fun h => h.zfh, qladder_of_zfhp hσ hσ1⟩
theorem qladder_iff_nozero {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) :
    QLadder σ ↔ NoZeroQ σ := ⟨fun h => h.nozero, qladder_of_nozero hσ hσ1⟩
theorem qladder_iff_theta {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) :
    QLadder σ ↔ ThetaLe σ := ⟨fun h => h.theta, qladder_of_theta hσ hσ1⟩
theorem qladder_iff_cert {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) :
    QLadder σ ↔ CertRung σ := ⟨fun h => h.cert, qladder_of_cert hσ hσ1⟩
theorem qladder_iff_mertens {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) :
    QLadder σ ↔ MertensRung σ := ⟨fun h => h.mertens, qladder_of_mertens hσ hσ1⟩
theorem qladder_iff_ps {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) :
    QLadder σ ↔ PSRung σ := ⟨fun h => h.ps, qladder_of_ps hσ hσ1⟩

/-- The ladder moves up: `Q(σ) → Q(σ')` for `σ ≤ σ'` (both in `[½, 1)`). -/
theorem qladder_mono {σ σ' : Q} (h : QLadder σ) (hle : Q.Le σ σ') (hσ' : Q.Le (invSucc 1) σ') (hσ1' : Q.Lt σ' 1) :
    QLadder σ' := qladder_of_zfhpU hσ' hσ1' (zfhpU_mono h.zfhU hle)

/-! ## The bottom rung is RH -/

/-- **At `σ = ½` the Θ rung is the Riemann hypothesis** (`Cx.rh_iff_zcut`). -/
theorem thetaLe_half_iff_rh : ThetaLe (invSucc 1) ↔ RiemannHypothesis :=
  ⟨fun h => rh_iff_zcut.2 fun q hq => h q hq, fun h q hq => rh_iff_zcut.1 h q hq⟩

/-- **`Q(½)` is the Riemann hypothesis.** -/
theorem qladder_half_iff_rh : QLadder (invSucc 1) ↔ RiemannHypothesis :=
  (qladder_iff_theta (Q.le_refl _) (by decide)).trans thetaLe_half_iff_rh

end Cx

end TDLean.Constructive
