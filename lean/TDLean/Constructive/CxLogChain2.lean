/-
  TDLean.Constructive.CxLogChain2 -- **W388: the chain of disks: `|G| ≥ 1/(k_J + 1)` far to the left of a known value**.

  `Cx.ChainHyp` bundles `G` on the strip piece `Reg = {σ_L ≤ Re w ≤ 3, |Im w − y₀| ≤ 1}`: apart from `0` with an
  (uncontrolled) rate `K`, `B`-Lipschitz, bounded by `A`, with derivative `G′ ≤ B_G`. Disks of radius `4ρ_m` centred at
  `x + iy₀` (`Cx.ChainHyp.mkH`) carry the segment logarithm with `N + 1 = 16B(K+1) + 1` steps; the inner radius is
  `θR₀ = 1/(16m_T + 16)`, `m_T = 2m + 1`, and the truncation `K_t = 2304·4Λ·(m_T+1)` makes `ε` small.
  * `Cx.ChainHyp.chain_step`: `|G(x + iy₀)| ≥ 1/(k+1)` gives `|G| ≥ 1/(stepK k A 1 + 1)` within `θR₀` of it;
  * **`Cx.ChainHyp.chain_low`**: starting from `|G(x_s + iy₀)| ≥ 1/(k₀+1)` and stepping left by `θR₀`,
    **`|G(x_s − jθR₀ + iy₀)| ≥ 1/(iterK k₀ A j + 1)`** as long as the disks stay in the strip;
    `iterK` iterates `stepK`, so the bound is polynomial in `A` and `k₀` with an exponent depending only on the number
    of steps — never on `K`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogChain
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The strip piece** `σ_L ≤ Re w ≤ 3`, `|Im w − y₀| ≤ 1`. -/
abbrev Reg (σL y0 : Q) (w : Cx) : Prop :=
  R.Le (R.ofQ σL) w.re ∧ R.Le w.re (R.ofQ 3) ∧ R.Le (R.abs (w.im + -R.ofQ y0)) (R.ofQ 1)

/-- **The data of a chain.** -/
structure ChainHyp where
  G : Cx → Cx
  G' : Cx → Cx
  σL : Q
  y0 : Q
  m : Nat
  K : Nat
  B : Nat
  BG : Nat
  A : Nat
  ωG : Nat → Nat
  hGe : ∀ {a b : Cx}, Eqv a b → Eqv (G a) (G b)
  hG'e : ∀ {a b : Cx}, Eqv a b → Eqv (G' a) (G' b)
  hm : Q.Le (mq 4 * rho m) 1
  hA1 : 1 ≤ A
  low : ∀ w, Reg σL y0 w → R.Le (R.ofQ (invSucc K)) (norm (G w))
  lip : ∀ w w', Reg σL y0 w → Reg σL y0 w' → R.Le (norm (G w + -G w')) (R.ofQ (mq B) * norm (w + -w'))
  abd : ∀ w, Reg σL y0 w → R.Le (norm (G w)) (R.ofQ (mq A))
  g'bd : ∀ w, Reg σL y0 w → R.Le (norm (G' w)) (R.ofQ (mq BG))
  der : HasDerivOnD (Reg σL y0) (fun z _ => G z) (fun z _ => G' z) ωG

/-- Iterated steps. -/
def iterK (k A : Nat) : Nat → Nat
  | 0 => k
  | j + 1 => stepK (iterK k A j) A 1

namespace ChainHyp

variable (C : ChainHyp)

/-! ### The disks -/

theorem abs_le_lo {d : R} {r : Q} (h : R.Le (R.abs d) (R.ofQ r)) : R.Le (R.ofQ (-r)) d :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-r)) (e2 := .neg (.const r)) fun _ => Q.eqv_refl _))
    (R.le_trans (R.neg_le_neg h) (R.le_trans (R.neg_le_neg (R.le_trans (R.le_abs_self' (-d)) (R.le_of_eqv (R.abs_neg_eqv d))))
      (R.le_of_eqv (RE.eqv [d] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qr2))))

theorem q_sub (a b : Q) : Q.Eqv a ((a + b) + -b) := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring)

theorem q_aa (m : Nat) : Q.Eqv (mq 2 * rho m + mq 2 * rho m) (mq 4 * rho m) := by
  unfold Q.Eqv mq ofInt rho invSucc; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

/-- A disk of radius `4ρ` centred at `x + iy₀` with `σ_L + 4ρ ≤ x ≤ 3 − 4ρ` lies in the strip piece. -/
theorem disk_reg {x : Q} (hlo : Q.Le (C.σL + mq 4 * rho C.m) x) (hhi : Q.Le (x + mq 4 * rho C.m) 3)
    {w : Cx} (hw : DB (ctr x C.y0) C.m w) : Reg C.σL C.y0 w := by
  have hre : R.Le (R.abs (w.re + -R.ofQ x)) (R.ofQ (mq 4 * rho C.m)) := R.le_trans (abs_re_le (w + -ctr x C.y0)) hw
  have him : R.Le (R.abs (w.im + -R.ofQ C.y0)) (R.ofQ (mq 4 * rho C.m)) := R.le_trans (abs_im_le (w + -ctr x C.y0)) hw
  refine ⟨?_, ?_, R.le_trans him (R.ofQ_le C.hm)⟩
  · refine R.le_trans (R.ofQ_le (Q.le_trans (Q.le_of_eqv (q_sub C.σL (mq 4 * rho C.m))) (Q.add_le_add hlo (Q.le_refl _)))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (x + -(mq 4 * rho C.m))) (e2 := .add (.const x) (.const (-(mq 4 * rho C.m))))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.add_le_add (R.le_refl _) (abs_le_lo hre)) (R.le_of_eqv (RE.eqv [w.re]
        (e1 := .add (.const x) (.add (.var 0) (.neg (.const x)))) (e2 := .var 0) fun v => by qr2)))
  · refine R.le_trans (R.le_of_eqv (RE.eqv [w.re] (e1 := .var 0) (e2 := .add (.const x) (.add (.var 0) (.neg (.const x))))
      fun v => by qr2)) (R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) hre)) (R.le_trans (R.le_of_eqv
        (RE.eqv [] (e1 := .add (.const x) (.const (mq 4 * rho C.m))) (e2 := .const (x + mq 4 * rho C.m)) fun _ => Q.eqv_refl _))
        (R.ofQ_le hhi)))

/-- The number of steps of the segment logarithm. -/
abbrev Nst : Nat := 16 * C.B * (C.K + 1)

theorem q_step (B K m : Nat) : Q.Le (mq B * (invSucc (16 * B * (K + 1)) * (mq 4 * rho m)) * mq (2 * (K + 1))) (invSucc 1) := by
  unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den]; push_cast
  have hP : (0 : Int) ≤ (B : Int) * ((K : Int) + 1) := Int.mul_nonneg (Int.natCast_nonneg B) (by omega)
  have hm : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
  have h2 := Int.mul_nonneg (show (0 : Int) ≤ 16 * ((B : Int) * ((K : Int) + 1)) + 1 by omega) hm
  iring_nf; iring_nf at hP h2; omega

/-- **The logarithm data of the disk at `x + iy₀`.** -/
def mkH (x : Q) (hlo : Q.Le (C.σL + mq 4 * rho C.m) x) (hhi : Q.Le (x + mq 4 * rho C.m) 3) : LogHyp :=
  ⟨C.G, ctr x C.y0, C.m, C.K, C.B, C.Nst, C.hGe, fun w hw => C.low w (C.disk_reg hlo hhi hw),
    fun w w' hw hw' => C.lip w w' (C.disk_reg hlo hhi hw) (C.disk_reg hlo hhi hw'), q_step _ _ _⟩

/-! ### The geometry of one step -/

/-- Half the side of the square. -/
abbrev aS : Q := mq 2 * rho C.m
/-- The inner disk index. -/
abbrev mT : Nat := 2 * C.m + 1
/-- The Taylor radius. -/
abbrev R0 : Q := invSucc (8 * C.mT + 7)
/-- **The step** `θR₀`, `θ = 1/2`. -/
abbrev st : Q := invSucc 1 * C.R0

theorem aS_nonneg : Q.Le 0 C.aS := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)

theorem hD_mk {x : Q} (hlo : Q.Le (C.σL + mq 4 * rho C.m) x) (hhi : Q.Le (x + mq 4 * rho C.m) 3) (w : Cx) :
    DB (C.mkH x hlo hhi).c0 (C.mkH x hlo hhi).m (sqP x C.y0 C.aS w) :=
  R.le_trans (sqP_near x C.y0 C.aS C.aS_nonneg w) (R.ofQ_le (Q.le_of_eqv (q_aa C.m)))

theorem q_in (m : Nat) : Q.Le (mq 4 * rho (2 * m + 1)) (mq 2 * rho m) := by
  unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem q_in2 (m : Nat) : Q.Le (mq 2 * rho m) (mq 4 * rho m) := by
  unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem hin_mk {x : Q} (hlo : Q.Le (C.σL + mq 4 * rho C.m) x) (hhi : Q.Le (x + mq 4 * rho C.m) 3) (w : Cx)
    (hw : DB (C.mkH x hlo hhi).c0 C.mT w) :
    DB (C.mkH x hlo hhi).c0 (C.mkH x hlo hhi).m w ∧ R.Le (norm (w + -ctr x C.y0)) (R.ofQ C.aS) :=
  ⟨R.le_trans hw (R.ofQ_le (Q.le_trans (q_in _) (q_in2 _))), R.le_trans hw (R.ofQ_le (q_in _))⟩

theorem hder_mk {x : Q} (hlo : Q.Le (C.σL + mq 4 * rho C.m) x) (hhi : Q.Le (x + mq 4 * rho C.m) 3) :
    HasDerivOnD (DB (C.mkH x hlo hhi).c0 (C.mkH x hlo hhi).m) (fun z _ => (C.mkH x hlo hhi).F z) (fun z _ => C.G' z) C.ωG :=
  fun k z h hz hzh hh => C.der k z h (C.disk_reg hlo hhi hz) (C.disk_reg hlo hhi hzh) hh

theorem q_R0 (mT : Nat) : Q.Le (mq 2 * invSucc (8 * mT + 7)) (invSucc (4 * mT + 3)) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem hθ_half : R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc 1)) (R.ofQ 1) :=
  R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.const (invSucc 1))) (e2 := .const 1) fun v => by
    simp only [RE.ev]; unfold Q.Eqv invSucc; decide)

/-- The truncation of the Taylor expansion. -/
abbrev Kt (x : Q) (hlo : Q.Le (C.σL + mq 4 * rho C.m) x) (hhi : Q.Le (x + mq 4 * rho C.m) 3) : Nat :=
  2304 * ((C.mkH x hlo hhi).LamL * 4) * (C.mT + 1)

theorem q_eps_eq (BS mT : Nat) (p : Q) :
    Q.Eqv (((mq BS * (p * mq (2 * (2 * mT + 1 + 1))) * mq (16 * 1) + mq BS * (p * mq (2 * (2 * mT + 1 + 1))) * mq (16 * 1)) +
      (mq BS * (p * mq (2 * (2 * mT + 1 + 1))) * mq (16 * 1) + mq BS * (p * mq (2 * (2 * mT + 1 + 1))) * mq (16 * 1))) *
        mq (4 * (1 + 1) + 1)) (mq (2304 * BS * (mT + 1)) * p) := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

theorem q_eps (BS mT : Nat) :
    Q.Le (((cR mT BS (2304 * BS * (mT + 1) + 1) + cR mT BS (2304 * BS * (mT + 1) + 1)) +
      (cR mT BS (2304 * BS * (mT + 1) + 1) + cR mT BS (2304 * BS * (mT + 1) + 1))) * mq (4 * (1 + 1) + 1)) 1 := by
  have h := qpw_half_le (2304 * BS * (mT + 1) + 1)
  unfold cR
  refine Q.le_trans (Q.le_of_eqv (q_eps_eq BS mT _)) (Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) h) ?_)
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; omega

theorem q_st_le (m : Nat) : Q.Le (invSucc 1 * invSucc (8 * (2 * m + 1) + 7)) (mq 2 * rho m) := by
  unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem st_eqv : R.Eqv (R.ofQ C.st) (R.ofQ (invSucc 1) * R.ofQ C.R0) :=
  RE.eqv [] (e1 := .const C.st) (e2 := .mul (.const (invSucc 1)) (.const C.R0)) fun _ => Q.eqv_refl _

theorem two_lt_pow (K : Nat) : 2 * K < 2 ^ (2 * K + 1) := Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self

/-- **One step of the chain.** -/
theorem chain_step (x : Q) (hlo : Q.Le (C.σL + mq 4 * rho C.m) x) (hhi : Q.Le (x + mq 4 * rho C.m) 3) {k : Nat}
    (hk : R.Le (R.ofQ (invSucc k)) (norm (C.G (ctr x C.y0)))) {w : Cx}
    (hw : R.Le (norm (w + -ctr x C.y0)) (R.ofQ C.st)) :
    R.Le (R.ofQ (invSucc (stepK k C.A 1))) (norm (C.G w)) := by
  have hsa : R.Le (norm (w + -ctr x C.y0)) (R.ofQ C.aS) := R.le_trans hw (R.ofQ_le (q_st_le C.m))
  exact (C.mkH x hlo hhi).disk_step (C.hD_mk hlo hhi) rfl C.aS_nonneg (mT := C.mT) (mB := 2 * C.Kt x hlo hhi + 1)
    (Kt := C.Kt x hlo hhi) (n := 1) (A := C.A) (BG := C.BG) (k0 := k) (C.hin_mk hlo hhi) C.G' C.hG'e (C.hder_mk hlo hhi)
    (fun w hw => C.g'bd w (C.disk_reg hlo hhi hw)) C.hA1 (fun w hw => C.abd w (C.disk_reg hlo hhi hw)) hk
    (invSucc_nonneg _) (q_R0 _) (invSucc_nonneg _) hθ_half (by unfold Q.Le invSucc; decide) (two_lt_pow _)
    (q_eps _ _) (R.le_trans hw (R.le_of_eqv C.st_eqv)) (R.le_trans hsa (R.ofQ_le (q_in2 _))) hsa

theorem ctr_step_norm (u t y : Q) (ht : Q.Le 0 t) : R.Le (norm (ctr (u + -t) y + -ctr u y)) (R.ofQ t) := by
  show R.Le (R.abs (R.ofQ (u + -t) + -R.ofQ u) + R.abs (R.ofQ y + -R.ofQ y)) _
  have e1 : R.Eqv (R.ofQ (u + -t) + -R.ofQ u) (-R.ofQ t) :=
    RE.eqv [] (e1 := .add (.const (u + -t)) (.neg (.const u))) (e2 := .neg (.const t)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring)
  have e2 : R.Eqv (R.ofQ y + -R.ofQ y) (R.ofQ 0) := RE.eqv [] (e1 := .add (.const y) (.neg (.const y))) (e2 := .const 0)
    fun v => by qr2
  refine R.le_of_eqv_of_le (R.add_respects (R.eqv_trans (R.abs_respects e1) (R.eqv_trans (R.abs_neg_eqv _)
    (R.abs_of_nonneg (R.ofQ_le ht)))) (R.eqv_trans (R.abs_respects e2) (R.abs_of_nonneg (R.le_refl _)))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.const t) (.const 0)) (e2 := .const t) fun v => by qr2

theorem q_jst (xs st : Q) (j : Nat) : Q.Eqv (xs + -(mq (j + 1) * st)) ((xs + -(mq j * st)) + -st) := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)

theorem q_j0 (xs st : Q) : Q.Eqv (xs + -(mq 0 * st)) xs := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)

theorem ctr_eqv {a b : Q} (y : Q) (h : Q.Eqv a b) : Eqv (ctr a y) (ctr b y) := ⟨R.ofQ_eqv h, R.eqv_refl _⟩

/-- **The chain**: from `|G(x_s + iy₀)| ≥ 1/(k₀+1)`, `|G(x_s − jθR₀ + iy₀)| ≥ 1/(iterK k₀ A j + 1)` for `j ≤ J + 1`, when the
  disks of the centres `j ≤ J` stay in the strip piece. -/
theorem chain_low (xs : Q) {k0 : Nat} (hk0 : R.Le (R.ofQ (invSucc k0)) (norm (C.G (ctr xs C.y0)))) (J : Nat)
    (hrange : ∀ j, j ≤ J → Q.Le (C.σL + mq 4 * rho C.m) (xs + -(mq j * C.st)) ∧
      Q.Le ((xs + -(mq j * C.st)) + mq 4 * rho C.m) 3) :
    ∀ j, j ≤ J + 1 → R.Le (R.ofQ (invSucc (iterK k0 C.A j))) (norm (C.G (ctr (xs + -(mq j * C.st)) C.y0)))
  | 0, _ => R.le_trans hk0 (R.le_of_eqv (norm_respects (C.hGe (ctr_eqv _ (Q.eqv_symm (q_j0 _ _))))))
  | j + 1, hj => by
    have ih := chain_low xs hk0 J hrange j (by omega)
    obtain ⟨hlo, hhi⟩ := hrange j (by omega)
    refine C.chain_step _ hlo hhi ih ?_
    refine R.le_of_eqv_of_le (norm_respects (add_respects (ctr_eqv _ (q_jst _ _ _)) (eqv_refl _)))
      (ctr_step_norm _ _ _ (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))

end ChainHyp

end Cx

end TDLean.Constructive
