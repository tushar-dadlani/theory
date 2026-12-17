/-
  TDLean.Constructive.CxThreeZeta -- **W408: the three-circles chain on a chain of disks**.

  On a `Cx.ChainHyp` (`G` apart from `0` on the strip piece), centres `x_i = x_s − 2iR₁`, `R₁ = 1/(256(m_T+1))`, carry
  the disk logarithms of `Cx.ChainHyp.mkH`; with a lower bound `|G| ≥ 1/(k+1)` at the centres, they form a
  `Cx.TChain` (`Cx.ChainHyp.mkTChain`) whose bound is `Cx.LogHyp.log_bc2`:
  `Φ_i(α) = 4(α+ε)4^{n₀(i)} + 8(λ+ε)8^{−n₀(i)} + ε`, `λ = log(2(k+1)A)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThreeChain
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The three-circles bound** `Φ(α) = 4(α+ε)4^{n₀} + 8(λ+ε)8^{−n₀} + ε`. -/
abbrev phiZ (ε : Q) (lam : R) (n0 : Nat) (α : R) : R :=
  R.ofQ (mq 4) * (α + R.ofQ ε) * R.pw (R.ofQ 4) n0 +
    R.ofQ 2 * (R.ofQ (mq 4) * (lam + R.ofQ ε) * R.pw (R.ofQ (invSucc 7)) n0) + R.ofQ ε

namespace ChainHyp

variable (C : ChainHyp)

/-- The Lipschitz constant of every disk logarithm of the chain. -/
abbrev LamC : Nat := (C.Nst + 1) * (lgK 1 2 * (6 * (C.K + 1) * C.B))
/-- The Taylor truncation. -/
abbrev KtC : Nat := 2304 * (C.LamC * 4) * (C.mT + 1)
/-- The Taylor error `ε`. -/
abbrev εC : Q := (cR C.mT (C.LamC * 4) (C.KtC + 1) + cR C.mT (C.LamC * 4) (C.KtC + 1)) +
  (cR C.mT (C.LamC * 4) (C.KtC + 1) + cR C.mT (C.LamC * 4) (C.KtC + 1))
/-- The inner radius `R₁ = 1/(256(m_T+1))`. -/
abbrev R1C : Q := invSucc (256 * C.mT + 255)

theorem εC_nonneg : Q.Le 0 C.εC :=
  Q.add_nonneg (Q.add_nonneg (cR_nonneg _ _ _) (cR_nonneg _ _ _)) (Q.add_nonneg (cR_nonneg _ _ _) (cR_nonneg _ _ _))

theorem q_R3 (mT : Nat) : Q.Le (mq 2 * (32 * invSucc (256 * mT + 255))) (invSucc (4 * mT + 3)) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (32 : Q).num = 32 from rfl,
    show (32 : Q).den = 1 from rfl]; push_cast; iring_nf; omega

/-- The centre `x_i = x_s − 2iR₁`, frozen after `J`. -/
abbrev xT (xs : Q) (J i : Nat) : Q := xs + -(mq (min i J) * (mq 2 * C.R1C))

section
variable (xs : Q) (J : Nat)
  (hrange : ∀ i, i ≤ J → Q.Le (C.σL + mq 4 * rho C.m) (xs + -(mq i * (mq 2 * C.R1C))) ∧
    Q.Le ((xs + -(mq i * (mq 2 * C.R1C))) + mq 4 * rho C.m) 3)
  (kc : Nat) (hk : ∀ i, i ≤ J → R.Le (R.ofQ (invSucc kc)) (norm (C.G (ctr (xs + -(mq i * (mq 2 * C.R1C))) C.y0))))
  (n0 : Nat → Nat)

include hrange in
theorem xT_lo (i : Nat) : Q.Le (C.σL + mq 4 * rho C.m) (C.xT xs J i) := (hrange (min i J) (Nat.min_le_right i J)).1
include hrange in
theorem xT_hi (i : Nat) : Q.Le (C.xT xs J i + mq 4 * rho C.m) 3 := (hrange (min i J) (Nat.min_le_right i J)).2

theorem q_R1_DB (m : Nat) : Q.Le (mq 4 * invSucc (256 * (2 * m + 1) + 255)) (mq 4 * rho m) := by
  unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem q_R1_aS (m : Nat) : Q.Le (mq 4 * invSucc (256 * (2 * m + 1) + 255)) (mq 2 * rho m) := by
  unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

include hrange hk in
theorem hexp_mk (i : Nat) (z : Cx) (hz : R.Le (norm (z + -ctr (C.xT xs J i) C.y0)) (R.ofQ (mq 4 * C.R1C))) :
    Eqv (exp ((C.mkH (C.xT xs J i) (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)).lgT
        (C.hD_mk (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)) z))
      (C.G z * inv (C.G (ctr (C.xT xs J i) C.y0)) ⟨kc, hk (min i J) (Nat.min_le_right i J)⟩) := by
  have hDB : DB (C.mkH (C.xT xs J i) (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)).c0
      (C.mkH (C.xT xs J i) (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)).m z :=
    R.le_trans hz (R.ofQ_le (q_R1_DB C.m))
  have hsq : R.Le (norm (z + -ctr (C.xT xs J i) C.y0)) (R.ofQ C.aS) := R.le_trans hz (R.ofQ_le (q_R1_aS C.m))
  have e1 := (C.mkH (C.xT xs J i) (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)).lgT_eq
    (C.hD_mk (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)) rfl C.aS_nonneg hDB hsq
  have e2 := (C.mkH (C.xT xs J i) (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)).exp_lgS hDB
    (C.mkH (C.xT xs J i) (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)).c0_D
  exact eqv_trans (exp_respects e1) (eqv_trans e2 (mul_respects (eqv_refl _) (inv_respects (eqv_refl _) _ _)))

theorem q4R1 (R1 : Q) : R.Eqv (R.ofQ (mq 4 * R1)) (R.ofQ 4 * R.ofQ R1) :=
  RE.eqv [] (e1 := .const (mq 4 * R1)) (e2 := .mul (.const 4) (.const R1)) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (4 : Q).num = 4 from rfl,
      show (4 : Q).den = 1 from rfl]; push_cast; iring

include hrange hk in
theorem hstep_mk (i : Nat) (α : R) (hα : R.Le (R.ofQ 0) α)
    (hreA : ∀ w, R.Le (norm (w + -ctr (C.xT xs J i) C.y0)) (R.ofQ (mq 2 * C.R1C)) →
      R.Le ((C.mkH (C.xT xs J i) (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)).lgT
        (C.hD_mk (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)) w).re α)
    (x : Cx) (hx : R.Le (norm (x + -ctr (C.xT xs J i) C.y0)) (R.ofQ (mq 4 * C.R1C))) :
    R.Le (norm ((C.mkH (C.xT xs J i) (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)).lgT
        (C.hD_mk (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)) x))
      (phiZ C.εC (R.lnat (C.A * (2 * (kc + 1)) - 1)) (n0 i) α) :=
  (C.mkH (C.xT xs J i) (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)).log_bc2
    (C.hD_mk (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)) rfl C.aS_nonneg (mT := C.mT) (mB := 2 * C.KtC + 1)
    (Kt := C.KtC) (A := C.A) (BG := C.BG) (k0 := kc) (C.hin_mk (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i))
    C.G' C.hG'e (C.hder_mk (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i))
    (fun w hw => C.g'bd w (C.disk_reg (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i) hw)) C.hA1
    (fun w hw => C.abd w (C.disk_reg (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i) hw))
    (hk (min i J) (Nat.min_le_right i J)) (R1 := C.R1C) (invSucc_nonneg _) (q_R3 C.mT) (two_lt_pow _) hα hreA (n0 i)
    (R.le_trans hx (R.le_of_eqv (q4R1 _)))

theorem hgeo_mk (i : Nat) :
    R.Le (norm (ctr (C.xT xs J (i + 1)) C.y0 + -ctr (C.xT xs J i) C.y0)) (R.ofQ (mq 2 * C.R1C)) := by
  have h2 : Q.Le 0 (mq 2 * C.R1C) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  rcases Nat.lt_or_ge i J with h | h
  · show R.Le (norm (ctr (xs + -(mq (min (i + 1) J) * (mq 2 * C.R1C))) C.y0 +
      -ctr (xs + -(mq (min i J) * (mq 2 * C.R1C))) C.y0)) _
    rw [Nat.min_eq_left (show i + 1 ≤ J by omega), Nat.min_eq_left (show i ≤ J by omega)]
    exact R.le_of_eqv_of_le (norm_respects (add_respects (ctr_eqv _ (q_jst _ _ _)) (eqv_refl _)))
      (ctr_step_norm _ _ _ h2)
  · show R.Le (norm (ctr (xs + -(mq (min (i + 1) J) * (mq 2 * C.R1C))) C.y0 +
      -ctr (xs + -(mq (min i J) * (mq 2 * C.R1C))) C.y0)) _
    rw [Nat.min_eq_right (show J ≤ i + 1 by omega), Nat.min_eq_right h]
    exact R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le h2)

/-- **The three-circles chain of a chain of disks.** -/
def mkTChain : TChain where
  G := C.G
  c := fun i => ctr (C.xT xs J i) C.y0
  L := fun i z => (C.mkH (C.xT xs J i) (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)).lgT
    (C.hD_mk (C.xT_lo xs J hrange i) (C.xT_hi xs J hrange i)) z
  kc := kc
  ap := fun i => hk (min i J) (Nat.min_le_right i J)
  R1 := C.R1C
  Φ := fun i α => phiZ C.εC (R.lnat (C.A * (2 * (kc + 1)) - 1)) (n0 i) α
  hΦ := fun i α hα => by
    have hε := R.ofQ_le C.εC_nonneg
    exact R.add_nonneg' (R.add_nonneg' (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.add_nonneg' hα hε))
      (R.pw_nonneg (R.ofQ_le (by decide)) _)) (R.mul_nonneg (R.ofQ_le (by decide)) (R.mul_nonneg (R.mul_nonneg
        (R.ofQ_le (ofInt_nonneg _)) (R.add_nonneg' (R.lnat_nonneg _) hε)) (R.pw_nonneg (R.ofQ_le (invSucc_nonneg 7)) _)))) hε
  hexp := fun i z hz => C.hexp_mk xs J hrange kc hk i z hz
  hstep := fun i α hα hreA x hx => C.hstep_mk xs J hrange kc hk n0 i α hα hreA x hx
  hgeo := fun i => C.hgeo_mk xs J i
  hR1 := invSucc_nonneg _

include hrange hk in
/-- **`|G|` cannot drop by more than `e^{S_J}` along the chain**: `|G(c₀)|² ≤ |G(z)|² e^{2S_J}` near the last centre. -/
theorem three_low {a0 : R} (h0 : R.Le (R.ofQ 0) a0)
    (hA0 : ∀ w, R.Le (norm (w + -ctr (C.xT xs J 0) C.y0)) (R.ofQ (mq 2 * C.R1C)) →
      R.Le ((C.mkH (C.xT xs J 0) (C.xT_lo xs J hrange 0) (C.xT_hi xs J hrange 0)).lgT
        (C.hD_mk (C.xT_lo xs J hrange 0) (C.xT_hi xs J hrange 0)) w).re a0)
    (z : Cx) (hz : R.Le (norm (z + -ctr (C.xT xs J J) C.y0)) (R.ofQ (mq 4 * C.R1C))) :
    R.Le (normSq (C.G (ctr (C.xT xs J 0) C.y0)))
      (normSq (C.G z) * R.exp ((C.mkTChain xs J hrange kc hk n0).S a0 J + (C.mkTChain xs J hrange kc hk n0).S a0 J)) :=
  ((C.mkTChain xs J hrange kc hk n0).nsq_bound h0 hA0 J z hz).2

end

end ChainHyp

end Cx

end TDLean.Constructive
