/-
  TDLean.PureReal.ZCert -- **F9: a kernel certificate for `Re ζ_E(σ + iτ)` over a σ-interval, with no axioms at all.**

  * the coefficients `S_k` of `F` as reflected expressions (`C.emSCE`, `C.emSCE_toC`) and their **boxes** by box
    evaluation (F8) over the box of `s` (`C.n1_emS_box`): the cancellation between the five terms is kept, the loss
    is about `k · width · |s|`;
  * **the box of `1/(s−1)`** from `|s−1|² ∈ [n₁, n₂]` and rationals `ι₁ ≤ 1/n₂`, `1/n₁ ≤ ι₂` (`C.inPB_inv`);
  * **scaling** `tm(c h) (k+3) · h₀³ ≤ h³ · tm(c h₀) (k+3)` for `0 ≤ h ≤ h₀` (`Q.tm_scale`), so the per-term bound
    `(n+1) · (Σ S̄_k hᵏ/k! + remainders)` at `h = 1/(n+1)` is at most `h² · (N₀+2)³ ·` the same at `h₀ = 1/(N₀+2)`
    (`C.T5B_scale`, `C.rem_scale`), hence **every term of the tail** `n1 e_n ≤ K_q/(n+1)²` (`C.emterm_sharp`);
  * **the certificate** `C.ZOK` (one kernel call: the term boxes summed, the boxes of the three corrections, the tail
    `K_q/(N₀+1)`, against a claimed lower bound `c`) and **its soundness** `C.zcert`: with the per-term checks of D5,
    `c ≤ Re ζ_E(x + iτ)` for every real `x ∈ [σ₁, σ₂]` and every apartness datum of `s − 1`.

  Guards: `TDLean/Audit/PureRealWave36.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.BoxArith

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ### The coefficients `S_k` as expressions -/

def powCE (b : CE) : Nat → CE
  | 0 => .ofQ 1
  | k + 1 => .mul (powCE b k) b

theorem powCE_toC (l : List C) (b : CE) : ∀ k, (powCE b k).toC l = powC (b.toC l) k
  | 0 => rfl
  | k + 1 => congrArg (· * b.toC l) (powCE_toC l b k)

def eAE : CE := .mul (.add (.var 0) (.neg (.ofQ 1))) (.ofQ (invSucc 1))
def eBE : CE := .mul (.mul (.var 0) (.add (.var 0) (.neg (.ofQ 1)))) (.ofQ (invSucc 11))

/-- `S_k = Σᵢ cᵢ βᵢᵏ` with `s` the variable `0`. -/
def emSCE (k : Nat) : CE :=
  .add (.add (.add (.add (.mul (.add eAE (.add eBE eBE)) (powCE (.ofQ 1) k)) (.mul (.neg eBE) (powCE (.ofQ 2) k)))
    (.mul (.add (.add eAE eBE) (.ofQ 1)) (powCE (.add (.ofQ 1) (.neg (.var 0))) k)))
    (.mul (.add (.neg eAE) (.neg (.add eBE eBE))) (powCE (.neg (.var 0)) k)))
    (.mul eBE (powCE (.neg (.add (.var 0) (.ofQ 1))) k))

theorem emSCE_toC (s : C) (k : Nat) : (emSCE k).toC [s] = emS s k := by
  unfold emSCE emS
  simp only [CE.toC, powCE_toC]
  rfl

/-- **The box of `S_k`** over a box of `s`. -/
theorem n1_emS_box {s : C} {sb : TC.PBox} (hs : TC.InPB s sb) (k : Nat) :
    R.Le (n1 (emS s k)) (R.ofQ (pbN1 (CE.box [sb] (emSCE k)))) := by
  have h := CE.box_sound [s] [sb] (CE.in1 hs) (emSCE k)
  rw [emSCE_toC] at h
  exact n1_of_box h

/-! ### The box of `1/(s−1)` -/

/-- `1/q` (and `0` if `q ≤ 0`). -/
def qinv (q : Q) : Q :=
  match Z.decLt 0 q.num with
  | isTrue h => Q.inv q h
  | isFalse _ => 0

theorem Q.inv_nonneg (a : Q) (h : Z.Lt 0 a.num) : Q.Le 0 (Q.inv a h) := Q.le_of_num_nonneg a.dnn

theorem R.inv_nonneg {x : R} (hx : R.PosBound x) : R.Le (R.ofQ 0) (R.inv x hx) := fun n =>
  Q.le_trans (Q.inv_nonneg _ _) (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

/-- **Bounds of a real inverse** from bounds of the real and rational inverses of the bounds. -/
theorem R.inv_bounds {x : R} (hx : R.PosBound x) {n1 n2 i1 i2 : Q} (h1 : R.Le (R.ofQ n1) x) (h2 : R.Le x (R.ofQ n2))
    (hi1 : Q.Le 0 i1) (hi2 : Q.Le 0 i2) (c1 : Q.Le (n2 * i1) 1) (c2 : Q.Le 1 (n1 * i2)) :
    R.Le (R.ofQ i1) (R.inv x hx) ∧ R.Le (R.inv x hx) (R.ofQ i2) := by
  have hI := R.inv_nonneg hx
  have hm := R.mul_inv x hx
  constructor
  · -- `i₁ = i₁ (x ι) ≤ i₁ (n₂ ι) = (i₁ n₂) ι ≤ ι`
    have a : R.Le (R.ofQ i1 * (x * R.inv x hx)) (R.ofQ i1 * (R.ofQ n2 * R.inv x hx)) :=
      R.mul_le_mul_ofQ hi1 (R.le_of_le_of_eqv (R.mul_le_mul_left hI h2 |> fun t =>
        R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv t (R.mul_comm _ _))) (R.eqv_refl _))
    have b : R.Le (R.ofQ (n2 * i1) * R.inv x hx) (R.ofQ 1 * R.inv x hx) :=
      R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left hI (R.ofQ_le c1)) (R.mul_comm _ _))
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [] (e1 := .const i1) (e2 := .mul (.const i1) (.const 1)) fun _ =>
      show Q.Eqv i1 (i1 * 1) by generalize i1 = a; pring) (R.mul_respects (R.eqv_refl _) (R.eqv_symm hm)))) ?_
    refine R.le_trans a (R.le_trans (R.le_of_eqv ?_) (R.le_trans b (R.le_of_eqv ?_)))
    · exact RE.eqv [R.inv x hx] (e1 := .mul (.const i1) (.mul (.const n2) (.var 0))) (e2 := .mul (.const (n2 * i1)) (.var 0))
        fun v => show Q.Eqv (i1 * (n2 * v 0)) (n2 * i1 * v 0) by generalize v 0 = c; generalize i1 = a; generalize n2 = b; pring
    · exact RE.eqv [R.inv x hx] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v =>
        show Q.Eqv (1 * v 0) (v 0) by generalize v 0 = c; pring
  · -- `ι = ι · 1 ≤ ι (n₁ i₂) = (n₁ ι) i₂ ≤ (x ι) i₂ = i₂`
    have a : R.Le (R.inv x hx * R.ofQ 1) (R.inv x hx * R.ofQ (n1 * i2)) := R.mul_le_mul_left hI (R.ofQ_le c2)
    have b : R.Le (R.ofQ n1 * R.inv x hx) (x * R.inv x hx) :=
      R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left hI h1) (R.mul_comm _ _))
    have b' : R.Le ((R.ofQ n1 * R.inv x hx) * R.ofQ i2) ((x * R.inv x hx) * R.ofQ i2) :=
      R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ hi2 b) (R.mul_comm _ _))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.inv x hx] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v =>
      show Q.Eqv (v 0) (v 0 * 1) by generalize v 0 = c; pring)) (R.le_trans a (R.le_trans (R.le_of_eqv ?_) (R.le_trans b' ?_)))
    · exact RE.eqv [R.inv x hx] (e1 := .mul (.var 0) (.const (n1 * i2))) (e2 := .mul (.mul (.const n1) (.var 0)) (.const i2))
        fun v => show Q.Eqv (v 0 * (n1 * i2)) (n1 * v 0 * i2) by generalize v 0 = c; generalize n1 = a; generalize i2 = b; pring
    · exact R.le_of_eqv (R.eqv_trans (R.mul_respects hm (R.eqv_refl _)) (RE.eqv [] (e1 := .mul (.const 1) (.const i2))
        (e2 := .const i2) fun _ => show Q.Eqv (1 * i2) i2 by generalize i2 = a; pring))

/-- The box of `z`, of `|z|²` and of `1/z`. -/
def nsLo (zb : TC.PBox) : Q := mulLo zb.1.1 zb.1.2 zb.1.1 zb.1.2 + mulLo zb.2.1 zb.2.2 zb.2.1 zb.2.2
def nsHi (zb : TC.PBox) : Q := mulHi zb.1.1 zb.1.2 zb.1.1 zb.1.2 + mulHi zb.2.1 zb.2.2 zb.2.1 zb.2.2
def invBox (zb : TC.PBox) : TC.PBox := pbMul (pbConj zb) ((qinv (nsHi zb), qinv (nsLo zb)), (0, 0))

/-- The checks of the inverse box (decided by the kernel). -/
abbrev InvOK (zb : TC.PBox) : Prop :=
  Q.Le 0 (qinv (nsHi zb)) ∧ Q.Le 0 (qinv (nsLo zb)) ∧ Q.Le (nsHi zb * qinv (nsHi zb)) 1 ∧ Q.Le 1 (nsLo zb * qinv (nsLo zb))

/-- **The box of `1/z`.** -/
theorem inPB_inv {z : C} {zb : TC.PBox} (hz : TC.InPB z zb) (a : CApart z) (h : InvOK zb) :
    TC.InPB (inv z a) (invBox zb) := by
  have n1' : R.Le (R.ofQ (nsLo zb)) (normSq z) :=
    ofQ_add_le (R.mul_lo hz.1 hz.2.1 hz.1 hz.2.1) (R.mul_lo hz.2.2.1 hz.2.2.2 hz.2.2.1 hz.2.2.2)
  have n2' : R.Le (normSq z) (R.ofQ (nsHi zb)) :=
    add_ofQ_le (R.mul_hi hz.1 hz.2.1 hz.1 hz.2.1) (R.mul_hi hz.2.2.1 hz.2.2.2 hz.2.2.1 hz.2.2.2)
  have b := R.inv_bounds a n1' n2' h.1 h.2.1 h.2.2.1 h.2.2.2
  exact inPB_mul (inPB_conj hz) ⟨b.1, b.2, R.le_refl _, R.le_refl _⟩

/-! ### Scaling `h ↦ h₀` -/

theorem Q.tm_scale {c h h0 : Q} (hc : Q.Le 0 c) (hh : Q.Le 0 h) (hh0 : Q.Le h h0) :
    ∀ k, Q.Le (tm (c * h) (k + 3) * (h0 * h0 * h0)) ((h * h * h) * tm (c * h0) (k + 3))
  | 0 => Q.le_of_eqv (show Q.Eqv (((1 * (c * h) * invSucc 0) * (c * h) * invSucc 1) * (c * h) * invSucc 2 * (h0 * h0 * h0))
      ((h * h * h) * (((1 * (c * h0) * invSucc 0) * (c * h0) * invSucc 1) * (c * h0) * invSucc 2)) by
        generalize c = x; generalize h = y; generalize h0 = z; pring)
  | k + 1 => by
    have ih := Q.tm_scale hc hh hh0 k
    have hT0 : Q.Le 0 (tm (c * h0) (k + 3)) := tm_nonneg_of (Q.mul_nonneg hc (Q.le_trans hh hh0)) _
    have hci : Q.Le 0 (c * h * invSucc (k + 3)) := Q.mul_nonneg (Q.mul_nonneg hc hh) (Q.invSucc_nonneg _)
    show Q.Le (tm (c * h) (k + 3) * (c * h) * invSucc (k + 3) * (h0 * h0 * h0))
      ((h * h * h) * (tm (c * h0) (k + 3) * (c * h0) * invSucc (k + 3)))
    have e1 : Q.Eqv (tm (c * h) (k + 3) * (c * h) * invSucc (k + 3) * (h0 * h0 * h0))
        ((tm (c * h) (k + 3) * (h0 * h0 * h0)) * (c * h * invSucc (k + 3))) := by
      generalize tm (c * h) (k + 3) = T; generalize c * h = u; generalize invSucc (k + 3) = i; generalize h0 = z; pring
    have e2 : Q.Eqv (((h * h * h) * tm (c * h0) (k + 3)) * (c * h0 * invSucc (k + 3)))
        ((h * h * h) * (tm (c * h0) (k + 3) * (c * h0) * invSucc (k + 3))) := by
      generalize tm (c * h0) (k + 3) = T; generalize c * h0 = u; generalize invSucc (k + 3) = i; generalize h * h * h = y; pring
    refine Q.le_of_eqv_of_le (Q.eqv_symm' e1) (Q.le_of_le_of_eqv ?_ e2)
    refine Q.le_trans (Q.mul_le_mul (Q.mul_nonneg (tm_nonneg_of (Q.mul_nonneg hc hh) _)
      (Q.mul_nonneg (Q.mul_nonneg (Q.le_trans hh hh0) (Q.le_trans hh hh0)) (Q.le_trans hh hh0))) ih hci (Q.le_refl _)) ?_
    exact Q.mul_le_mul (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg hh hh) hh) hT0) (Q.le_refl _) hci
      (Q.mul_le_mul (Q.mul_nonneg hc hh) (Q.mul_le_mul hc (Q.le_refl _) hh hh0) (Q.invSucc_nonneg _) (Q.le_refl _))

/-- `X · A ≤ h² · Y³ · B` from `A h₀³ ≤ h³ B`, `X h = 1`, `Y h₀ = 1`. -/
theorem Q.unscale {A B h h0 X Y : Q} (hA : Q.Le (A * (h0 * h0 * h0)) ((h * h * h) * B)) (hA0 : Q.Le 0 A) (hz : Q.Le 0 h0)
    (hX0 : Q.Le 0 X) (hY0 : Q.Le 0 Y)
    (hX : Q.Eqv (h * X) 1) (hY : Q.Eqv (h0 * Y) 1) : Q.Le (X * A) ((h * h) * (Y * Y * Y * B)) := by
  have hY3 : Q.Eqv ((h0 * Y) * (h0 * Y) * (h0 * Y)) 1 :=
    Q.eqv_trans' (Q.mul_respects (Q.mul_respects hY hY) hY) (by decide)
  have e1 : Q.Eqv (X * A) ((X * (Y * Y * Y)) * (A * (h0 * h0 * h0))) :=
    Q.eqv_trans' (show Q.Eqv (X * A) (X * A * 1) by generalize X * A = t; pring)
      (Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.eqv_symm' hY3)) (by
        generalize X = x; generalize A = a; generalize Y = y; generalize h0 = z; pring))
  have e2 : Q.Eqv ((X * (Y * Y * Y)) * ((h * h * h) * B)) ((h * h) * (Y * Y * Y * B) * (h * X)) := by
    generalize X = x; generalize B = b; generalize Y = y; generalize h = z; pring
  refine Q.le_of_eqv_of_le (Q.eqv_symm' e1) (Q.le_trans (Q.mul_le_mul (Q.mul_nonneg hX0 (Q.mul_nonneg (Q.mul_nonneg hY0 hY0) hY0))
    (Q.le_refl _) (Q.mul_nonneg hA0 (Q.mul_nonneg (Q.mul_nonneg hz hz) hz)) hA) ?_)
  exact Q.le_of_eqv (Q.eqv_trans' e2 (Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) hX) (by generalize (h * h) * (Y * Y * Y * B) = t; pring)))

theorem Q.tm_scale1 {h h0 : Q} (hh : Q.Le 0 h) (hh0 : Q.Le h h0) (k : Nat) :
    Q.Le (tm h (k + 3) * (h0 * h0 * h0)) ((h * h * h) * tm h0 (k + 3)) :=
  Q.le_of_eqv_of_le (Q.mul_respects (tm_respects (show Q.Eqv (1 * h) h by generalize h = x; pring) _) (Q.eqv_refl' _))
    (Q.le_of_le_of_eqv (Q.tm_scale (c := 1) (by decide) hh hh0 k)
      (Q.mul_respects (Q.eqv_refl' _) (tm_respects (show Q.Eqv (1 * h0) h0 by generalize h0 = x; pring) _)))

section Scale
variable {h h0 X Y : Q} (hh : Q.Le 0 h) (hh0 : Q.Le h h0) (hX0 : Q.Le 0 X) (hY0 : Q.Le 0 Y)
  (hX : Q.Eqv (h * X) 1) (hY : Q.Eqv (h0 * Y) 1)
include hh hh0 hX0 hY0 hX hY

/-- **The polynomial part, scaled.** -/
theorem T5B_scale {Sb : Nat → Q} (hSb : ∀ k, Q.Le 0 (Sb k)) :
    ∀ J, Q.Le (X * T5B Sb h J) ((h * h) * (Y * Y * Y * T5B Sb h0 J))
  | 0 => Q.le_of_eqv (show Q.Eqv (X * 0) ((h * h) * (Y * Y * Y * 0)) by generalize X = x; generalize h = a; generalize Y = y; pring)
  | J + 1 => by
    have ih := T5B_scale hSb J
    have at1 := Q.unscale (Q.tm_scale1 hh hh0 (J + 2)) (tm_nonneg_of hh _) (Q.le_trans hh hh0) hX0 hY0 hX hY
    show Q.Le (X * (T5B Sb h J + Sb (J + 5) * tm h (J + 5))) ((h * h) * (Y * Y * Y * (T5B Sb h0 J + Sb (J + 5) * tm h0 (J + 5))))
    have e1 : Q.Eqv (X * (T5B Sb h J + Sb (J + 5) * tm h (J + 5))) (X * T5B Sb h J + Sb (J + 5) * (X * tm h (J + 5))) := by
      generalize T5B Sb h J = t; generalize Sb (J + 5) = b; generalize tm h (J + 5) = m; generalize X = x; pring
    have e2 : Q.Eqv ((h * h) * (Y * Y * Y * T5B Sb h0 J) + Sb (J + 5) * ((h * h) * (Y * Y * Y * tm h0 (J + 5))))
        ((h * h) * (Y * Y * Y * (T5B Sb h0 J + Sb (J + 5) * tm h0 (J + 5)))) := by
      generalize T5B Sb h0 J = t; generalize Sb (J + 5) = b; generalize tm h0 (J + 5) = m; generalize h * h = a
      generalize Y * Y * Y = y; pring
    exact Q.le_of_eqv_of_le (Q.eqv_symm' e1) (Q.le_of_le_of_eqv (Q.add_le_add ih (Q.mul_le_mul (hSb _) (Q.le_refl _)
      (Q.mul_nonneg hX0 (tm_nonneg_of hh _)) at1)) e2)

/-- **The remainder, scaled**: `ρ = c h`. -/
theorem rem_scale {c : Q} (hc : Q.Le 0 c) (k : Nat) :
    Q.Le (X * ((c * h) * tm (c * h) (k + 3))) ((h * h) * (Y * Y * Y * ((c * h0) * tm (c * h0) (k + 3)))) := by
  have hT := Q.tm_scale hc hh hh0 k
  have hT0 : Q.Le 0 (tm (c * h0) (k + 3)) := tm_nonneg_of (Q.mul_nonneg hc (Q.le_trans hh hh0)) _
  have A : Q.Le (((c * h) * tm (c * h) (k + 3)) * (h0 * h0 * h0)) ((h * h * h) * ((c * h0) * tm (c * h0) (k + 3))) := by
    have e1 : Q.Eqv (((c * h) * tm (c * h) (k + 3)) * (h0 * h0 * h0)) ((c * h) * (tm (c * h) (k + 3) * (h0 * h0 * h0))) := by
      generalize c * h = u; generalize tm (c * h) (k + 3) = t; generalize h0 = z; pring
    have e2 : Q.Eqv ((c * h0) * ((h * h * h) * tm (c * h0) (k + 3))) ((h * h * h) * ((c * h0) * tm (c * h0) (k + 3))) := by
      generalize c * h0 = u; generalize tm (c * h0) (k + 3) = t; generalize h * h * h = y; pring
    refine Q.le_of_eqv_of_le (Q.eqv_symm' e1) (Q.le_of_le_of_eqv (Q.le_trans (Q.mul_le_mul (Q.mul_nonneg hc hh) (Q.le_refl _)
      (Q.mul_nonneg (tm_nonneg_of (Q.mul_nonneg hc hh) _) (Q.mul_nonneg (Q.mul_nonneg (Q.le_trans hh hh0) (Q.le_trans hh hh0))
        (Q.le_trans hh hh0))) hT) (Q.mul_le_mul (Q.mul_nonneg hc hh) (Q.mul_le_mul hc (Q.le_refl _) hh hh0)
          (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg hh hh) hh) hT0) (Q.le_refl _))) e2)
  exact Q.unscale A (Q.mul_nonneg (Q.mul_nonneg hc hh) (tm_nonneg_of (Q.mul_nonneg hc hh) _)) (Q.le_trans hh hh0) hX0 hY0 hX hY

end Scale

/-! ### One term of the tail, sharply -/

theorem T5B_nonneg {Sb : Nat → Q} (hSb : ∀ k, Q.Le 0 (Sb k)) {h : Q} (hh : Q.Le 0 h) : ∀ J, Q.Le 0 (T5B Sb h J)
  | 0 => Q.le_refl 0
  | J + 1 => Q.add_nonneg (T5B_nonneg hSb hh J) (Q.mul_nonneg (hSb _) (tm_nonneg_of hh _))

/-- The constant of the remainder, `5 · c̄ · 6 · 12`. -/
def RemC (σS : Q) : Q := cB σS * ((3 * 2) * ((3 * 2) + (3 * 2))) * 5

theorem rem_eqv (σS g : Q) :
    Q.Eqv (let r := cB σS * ((3 * 2) * (g * (3 * 2) + g * (3 * 2))); (((r + r) + r) + r) + r) (RemC σS * g) := by
  show Q.Eqv (cB σS * ((3 * 2) * (g * (3 * 2) + g * (3 * 2))) + cB σS * ((3 * 2) * (g * (3 * 2) + g * (3 * 2)))
    + cB σS * ((3 * 2) * (g * (3 * 2) + g * (3 * 2))) + cB σS * ((3 * 2) * (g * (3 * 2) + g * (3 * 2)))
    + cB σS * ((3 * 2) * (g * (3 * 2) + g * (3 * 2)))) (cB σS * ((3 * 2) * ((3 * 2) + (3 * 2))) * 5 * g)
  generalize cB σS = b; generalize g = y; pring

theorem lnatP_mono {n n' : Nat} (h : n ≤ n') : R.Le (R.lnatP n) (R.lnatP n') :=
  R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_lnatP n) (R.le_of_le_of_eqv (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.succ_le_succ h))))
    (R.eqv_symm (R.exp_lnatP n'))))

/-- The modulus bound of a checked term. -/
theorem TC.mod_of_ok {σ1 σ2 τ : Q} {n : Nat} {d : TC.TDP} {b : TC.PBox} (h : TC.TermOK σ1 σ2 τ n d b) {x : R}
    (hx1 : R.Le (R.ofQ σ1) x) : R.Le (R.exp (-(x * R.lnatP n))) (R.ofQ d.p2) := by
  obtain ⟨hσ1, _, _, ha1, _, _, ha4, hl1, _, _, hp2, _, hm2, _⟩ := h
  have hlo : R.Le (R.ofQ d.l1) (R.lnatP n) := by
    cases hl1 with
    | inl h0 => obtain ⟨hn, hl⟩ := h0; subst hn; exact R.le_trans (R.ofQ_le hl) (R.lnatP_nonneg 0)
    | inr h1 => exact R.log_lo (R.le_trans (TC.exp_le_up ha1) (R.ofQ_le h1))
  exact R.mod_hi hσ1 hx1 hlo (TC.one_le_pmul hp2 (TC.dn_le_exp ha4) hm2)

/-- Farther terms are smaller: `e^{−x log(n'+1)} ≤ e^{−x log(n+1)}` for `x ≥ 0`, `n ≤ n'`. -/
theorem exp_mono_n {x : R} (hx : R.Le (R.ofQ 0) x) {n n' : Nat} (h : n ≤ n') :
    R.Le (R.exp (-(x * R.lnatP n'))) (R.exp (-(x * R.lnatP n))) :=
  R.exp_le_exp (R.neg_le_neg (R.mul_le_mul_left hx (lnatP_mono h)))

/-- **A term of the tail**: `n1 e_n ≤ K_q / (n+1)²` with `K_q` evaluated at the cut. -/
theorem emterm_sharp {s : C} {σS : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS)) (a : CApart (s + -one)) {ι p : Q}
    (hι : R.Le (n1 (inv (s + -one) a)) (R.ofQ ι)) {Sb : Nat → Q} (hSb : ∀ k, R.Le (n1 (emS s k)) (R.ofQ (Sb k)))
    (J N0 : Nat) (hρ : Q.Le ((σS + 2) * invSucc (N0 + 1)) 1) {n : Nat} (hn : N0 + 1 ≤ n)
    (hp : R.Le (R.exp (-(s.re * R.lnatP n))) (R.ofQ p)) :
    R.Le (n1 (emterm s a n)) (R.ofQ ((ι * (p * 2 * (qn (N0 + 2) * qn (N0 + 2) * qn (N0 + 2) *
      (T5B Sb (invSucc (N0 + 1)) J + RemC σS * (((σS + 2) * invSucc (N0 + 1)) * tm ((σS + 2) * invSucc (N0 + 1)) (J + 4))))))
      * (invSucc n * invSucc n))) := by
  have hh : Q.Le 0 (invSucc n) := Q.invSucc_nonneg n
  have hh0 : Q.Le (invSucc n) (invSucc (N0 + 1)) := Q.invSucc_anti hn
  have hc : Q.Le 0 (σS + 2) := Q.le_trans (by decide) (two_le_S2 h0 hS)
  have hρn : Q.Le ((σS + 2) * invSucc n) 1 := Q.le_trans (Q.mul_le_mul hc (Q.le_refl _) hh hh0) hρ
  have hSb0 : ∀ k, Q.Le 0 (Sb k) := fun k => nn_of_n1 (hSb k)
  have hu : R.Le (n1 (ofR (gapL n))) (R.ofQ (invSucc n)) :=
    R.le_of_eqv_of_le (n1_ofR _) (R.abs_le_of_two (R.le_trans (R.ofQ_le (Q.neg_nonpos_of hh)) (gapL_nonneg n)) (gapL_le n))
  have hT := n1_T5 hSb hu J
  have hR := n1_emRem h0 hS (gapL_nonneg n) (gapL_le n) (Q.le_refl _) hρn (J + 4)
  have hg : Q.Eqv (((σS + 2) * invSucc n) * (1 * tm ((σS + 2) * invSucc n) (J + 4)))
      (((σS + 2) * invSucc n) * tm ((σS + 2) * invSucc n) (J + 4)) := by
    generalize (σS + 2) * invSucc n = u; generalize tm u (J + 4) = t; pring
  have hR2 : R.Le (n1 (emRem s (gapL n) (J + 4))) (R.ofQ (RemC σS * (((σS + 2) * invSucc n) * tm ((σS + 2) * invSucc n) (J + 4)))) :=
    R.le_trans hR (R.ofQ_le (Q.le_of_eqv (Q.eqv_trans' (rem_eqv σS _) (Q.mul_respects (Q.eqv_refl' _) hg))))
  have main := n1_emterm a n J hι (n1_zt_le hp) hT hR2
  refine R.le_trans main (R.ofQ_le ?_)
  have hι0 : Q.Le 0 ι := nn_of_n1 hι
  have hp0 : Q.Le 0 p := R.le_of_ofQ_le (R.le_trans (R.exp_nonneg _) hp)
  have hX : Q.Eqv (invSucc n * qn (n + 1)) 1 := by pring
  have hY : Q.Eqv (invSucc (N0 + 1) * qn (N0 + 2)) 1 := by pring
  have sT : Q.Le (qn (n + 1) * T5B Sb (invSucc n) J)
      ((invSucc n * invSucc n) * (qn (N0 + 2) * qn (N0 + 2) * qn (N0 + 2) * T5B Sb (invSucc (N0 + 1)) J)) :=
    T5B_scale hh hh0 (Q.ofNat_nonneg _) (Q.ofNat_nonneg _) hX hY hSb0 J
  have sR : Q.Le (qn (n + 1) * (((σS + 2) * invSucc n) * tm ((σS + 2) * invSucc n) (J + 4)))
      ((invSucc n * invSucc n) * (qn (N0 + 2) * qn (N0 + 2) * qn (N0 + 2) *
        (((σS + 2) * invSucc (N0 + 1)) * tm ((σS + 2) * invSucc (N0 + 1)) (J + 4)))) :=
    rem_scale hh hh0 (Q.ofNat_nonneg _) (Q.ofNat_nonneg _) hX hY hc (J + 1)
  have hg0 : Q.Le 0 (((σS + 2) * invSucc n) * tm ((σS + 2) * invSucc n) (J + 4)) :=
    Q.mul_nonneg (Q.mul_nonneg hc hh) (tm_nonneg_of (Q.mul_nonneg hc hh) _)
  have hB : Q.Le 0 (RemC σS) := Q.mul_nonneg (Q.mul_nonneg (Q.le_trans (aB_nn h0 hS) (le_cB_A h0 hS)) (by decide)) (by decide)
  have hTn : Q.Le 0 (T5B Sb (invSucc n) J) := T5B_nonneg hSb0 hh J
  generalize T5B Sb (invSucc n) J = T at sT hTn ⊢
  generalize T5B Sb (invSucc (N0 + 1)) J = T0 at sT ⊢
  generalize ((σS + 2) * invSucc n) * tm ((σS + 2) * invSucc n) (J + 4) = g at sR hg0 ⊢
  generalize ((σS + 2) * invSucc (N0 + 1)) * tm ((σS + 2) * invSucc (N0 + 1)) (J + 4) = g0 at sR ⊢
  generalize RemC σS = Rc at hB ⊢
  have hXn : Q.Le 0 (qn (n + 1)) := Q.ofNat_nonneg _
  generalize qn (n + 1) = X at sT sR hXn ⊢
  generalize qn (N0 + 2) * qn (N0 + 2) * qn (N0 + 2) = Y3 at sT sR ⊢
  generalize invSucc n * invSucc n = hh2 at sT sR ⊢
  have step : Q.Le (X * (T + Rc * g)) (hh2 * (Y3 * (T0 + Rc * g0))) := by
    have e1 : Q.Eqv (X * (T + Rc * g)) (X * T + Rc * (X * g)) := by
      generalize X = x; generalize T = t; generalize Rc = r; generalize g = y; pring
    have e2 : Q.Eqv (hh2 * (Y3 * T0) + Rc * (hh2 * (Y3 * g0))) (hh2 * (Y3 * (T0 + Rc * g0))) := by
      generalize hh2 = a; generalize Y3 = y; generalize T0 = t; generalize Rc = r; generalize g0 = z; pring
    exact Q.le_of_eqv_of_le (Q.eqv_symm' e1) (Q.le_of_le_of_eqv (Q.add_le_add sT (Q.mul_le_mul hB (Q.le_refl _)
      (Q.mul_nonneg hXn hg0) sR)) e2)
  have hp2 : Q.Le 0 (p * 2) := Q.mul_nonneg hp0 (by decide)
  refine Q.le_trans (Q.mul_le_mul hι0 (Q.le_refl _) (Q.mul_nonneg hp2 (Q.mul_nonneg hXn (Q.add_nonneg hTn (Q.mul_nonneg hB hg0))))
    (Q.mul_le_mul hp2 (Q.le_refl _) (Q.mul_nonneg hXn (Q.add_nonneg hTn (Q.mul_nonneg hB hg0))) step)) (Q.le_of_eqv ?_)
  generalize T0 + Rc * g0 = Z; generalize ι = i; generalize p * 2 = q; generalize hh2 = a; generalize Y3 = y; pring

/-! ### The certificate -/

def sBox (σ1 σ2 τ : Q) : TC.PBox := ((σ1, σ2), (τ, τ))
def zBox (σ1 σ2 τ : Q) : TC.PBox := pbAdd (sBox σ1 σ2 τ) (pbNeg (pbQ 1))
/-- The bound of `|S_k|` over the box of `s`. -/
def SbOf (sb : TC.PBox) (k : Nat) : Q := pbN1 (CE.box [sb] (emSCE k))

/-- **The tail constant** `K_q`. -/
def KqOf (σ1 σ2 τ p2 : Q) (N0 J : Nat) : Q :=
  pbN1 (invBox (zBox σ1 σ2 τ)) * (p2 * 2 * (qn (N0 + 2) * qn (N0 + 2) * qn (N0 + 2) *
    (T5B (SbOf (sBox σ1 σ2 τ)) (invSucc (N0 + 1)) J + RemC (σ2 + τ) * (((σ2 + τ + 2) * invSucc (N0 + 1)) *
      tm ((σ2 + τ + 2) * invSucc (N0 + 1)) (J + 4)))))

/-- The box of the corrections at `N₀ + 1`, from the box `b` of `(N₀+2)^{−s}`. -/
def corrBox (σ1 σ2 τ : Q) (N0 : Nat) (b : TC.PBox) : TC.PBox :=
  pbAdd (pbAdd (pbMul (pbMul b (pbQ (qn (N0 + 1 + 1)))) (invBox (zBox σ1 σ2 τ))) (pbMul (pbQ (invSucc 1)) b))
    (pbMul (pbMul (sBox σ1 σ2 τ) (pbQ (invSucc 11))) (pbMul b (pbQ (invSucc (N0 + 1)))))

/-- **The lower bound of `Re ζ_E`**: the term boxes summed, the corrections, the tail. -/
def zLow (σ1 σ2 τ p2 : Q) (N0 J : Nat) (bs : Nat → TC.PBox) : Q :=
  (pbAdd (sumB bs (N0 + 1)) (corrBox σ1 σ2 τ N0 (bs (N0 + 1)))).1.1 + -(KqOf σ1 σ2 τ p2 N0 J * invSucc N0)

/-- **The global checks** (one kernel call). -/
abbrev ZOK (σ1 σ2 τ p2 : Q) (N0 J : Nat) (bs : Nat → TC.PBox) (c : Q) : Prop :=
  Q.Le 0 σ1 ∧ Q.Le σ1 σ2 ∧ Q.Le 0 τ ∧ Q.Le (σ2 + τ + 2) (qn (N0 + 2)) ∧ Q.Le ((σ2 + τ + 2) * invSucc (N0 + 1)) 1 ∧
  InvOK (zBox σ1 σ2 τ) ∧ Q.Le c (zLow σ1 σ2 τ p2 N0 J bs)

section Cert
variable {σ1 σ2 τ p2 c : Q} {N0 J : Nat} {bs : Nat → TC.PBox} (hok : ZOK σ1 σ2 τ p2 N0 J bs c)
include hok

theorem zok_h0 : Q.Le 0 (σ2 + τ) := Q.add_nonneg (Q.le_trans hok.1 hok.2.1) hok.2.2.1

theorem zok_hS {x : R} (hx1 : R.Le (R.ofQ σ1) x) (hx2 : R.Le x (R.ofQ σ2)) :
    R.Le (n1 (⟨x, R.ofQ τ⟩ : C)) (R.ofQ (σ2 + τ)) :=
  R.le_of_le_of_eqv (R.add_le_add (R.abs_le_of_two (R.le_trans (R.ofQ_le (Q.le_trans (Q.neg_nonpos_of
    (Q.le_trans hok.1 hok.2.1)) hok.1)) hx1) hx2) (R.le_of_eqv (R.eqv_trans (R.abs_ofQ_eqv τ) (R.ofQ_eqv (Q.abs_of_nonneg hok.2.2.1)))))
    (RE.eqv [] (e1 := .add (.const σ2) (.const τ)) (e2 := .const (σ2 + τ)) fun _ => Q.eqv_refl' _)

theorem zok_hσ {x : R} (hx1 : R.Le (R.ofQ σ1) x) : R.Le (R.ofQ 0) (⟨x, R.ofQ τ⟩ : C).re := R.le_trans (R.ofQ_le hok.1) hx1

theorem zok_hN : Q.Le (σ2 + τ + 2) (qn (N0 + 2)) := hok.2.2.2.1

end Cert

theorem qmaxAbs_nonneg (a b : Q) : Q.Le 0 (qmaxAbs a b) := by
  unfold qmaxAbs; cases Q.decLe (Q.abs a) (Q.abs b) with
  | isTrue h => rw [if_pos h]; exact Q.abs_nonneg _
  | isFalse h => rw [if_neg h]; exact Q.abs_nonneg _

theorem pbN1_nonneg (b : TC.PBox) : Q.Le 0 (pbN1 b) := Q.add_nonneg (qmaxAbs_nonneg _ _) (qmaxAbs_nonneg _ _)

theorem inPB_eqv {z w : C} {b : TC.PBox} (e : Eqv z w) (h : TC.InPB w b) : TC.InPB z b :=
  ⟨R.le_of_le_of_eqv h.1 (R.eqv_symm e.1), R.le_of_eqv_of_le e.1 h.2.1,
   R.le_of_le_of_eqv h.2.2.1 (R.eqv_symm e.2), R.le_of_eqv_of_le e.2 h.2.2.2⟩

theorem neg_le_of_abs {y : R} {q : Q} (h : R.Le (R.abs y) (R.ofQ q)) : R.Le (R.ofQ (-q)) y :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (-q)) (e2 := .neg (.const q)) fun _ => Q.eqv_refl' _) (R.neg_le_neg h))
    (RE.le [y] (e1 := .neg (.abs (.var 0))) (e2 := .var 0) fun v => by
      show Q.Le (-Q.abs (v 0)) (v 0)
      exact Q.le_of_le_of_eqv (Q.neg_le_neg' (Q.le_of_le_of_eqv (Q.le_abs_self (-v 0)) (Q.abs_neg _)))
        (show Q.Eqv (-(-v 0)) (v 0) by generalize v 0 = a; pring))

/-- **The certificate is sound**: for every real `x ∈ [σ₁, σ₂]` and any apartness datum,
`c ≤ Re ζ_E(x + iτ)` with the cut `N₀`. -/
theorem zcert {σ1 σ2 τ p2 c : Q} {N0 J : Nat} {bs : Nat → TC.PBox} {ds : Nat → TC.TDP}
    (hterms : ∀ n, n ≤ N0 + 1 → TC.TermOK σ1 σ2 τ n (ds n) (bs n)) (hp2 : (ds (N0 + 1)).p2 = p2)
    (hok : ZOK σ1 σ2 τ p2 N0 J bs c) {x : R} (hx1 : R.Le (R.ofQ σ1) x) (hx2 : R.Le x (R.ofQ σ2))
    (a : CApart ((⟨x, R.ofQ τ⟩ : C) + -one)) :
    R.Le (R.ofQ c) (zetaE ⟨x, R.ofQ τ⟩ (zok_h0 hok) (zok_hS hok hx1 hx2) (zok_hσ hok hx1) a N0 (zok_hN hok)).re := by
  obtain ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩ := hok
  have hs : TC.InPB (⟨x, R.ofQ τ⟩ : C) (sBox σ1 σ2 τ) := ⟨hx1, hx2, R.le_refl _, R.le_refl _⟩
  have hz : TC.InPB ((⟨x, R.ofQ τ⟩ : C) + -one) (zBox σ1 σ2 τ) := inPB_add hs (inPB_neg (inPB_q 1))
  have hiv := inPB_inv hz a hinv
  have hι := n1_of_box hiv
  have hSb : ∀ k, R.Le (n1 (emS ⟨x, R.ofQ τ⟩ k)) (R.ofQ (SbOf (sBox σ1 σ2 τ) k)) := fun k => n1_emS_box hs k
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le h1) hx1
  have hpN : R.Le (R.exp (-(x * R.lnatP (N0 + 1)))) (R.ofQ p2) := hp2 ▸ TC.mod_of_ok (hterms (N0 + 1) (Nat.le_refl _)) hx1
  have hS := zok_hS ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩ hx1 hx2
  -- the tail
  have hb : ∀ m, R.Le (n1 (emterm ⟨x, R.ofQ τ⟩ a (N0 + 1 + m)))
      (R.ofQ (KqOf σ1 σ2 τ p2 N0 J * (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m)))) := fun m =>
    emterm_sharp (zok_h0 ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩) hS a hι hSb J N0 hρ (Nat.le_add_right _ m)
      (R.le_trans (exp_mono_n hx0 (Nat.le_add_right (N0 + 1) m)) hpN)
  have hp20 : Q.Le 0 p2 := hp2 ▸ (hterms (N0 + 1) (Nat.le_refl _)).2.2.2.2.2.2.2.2.2.2.1
  have hKq : Q.Le 0 (KqOf σ1 σ2 τ p2 N0 J) := by
    unfold KqOf
    refine Q.mul_nonneg (pbN1_nonneg _) (Q.mul_nonneg (Q.mul_nonneg hp20 (by decide)) (Q.mul_nonneg (Q.mul_nonneg
      (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _)) (Q.ofNat_nonneg _)) (Q.add_nonneg (T5B_nonneg (fun _ => pbN1_nonneg _)
        (Q.invSucc_nonneg _) J) ?_)))
    have hc2 : Q.Le 0 (σ2 + τ + 2) := Q.add_nonneg (zok_h0 ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩) (by decide)
    have hr0 : Q.Le 0 ((σ2 + τ + 2) * invSucc (N0 + 1)) := Q.mul_nonneg hc2 (Q.invSucc_nonneg _)
    exact Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.le_trans (aB_nn (zok_h0 ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩) hS)
      (le_cB_A (zok_h0 ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩) hS)) (by decide)) (by decide)) (Q.mul_nonneg hr0 (tm_nonneg_of hr0 _))
  have ht := (tailC_bound (emtail_hu (zok_h0 ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩) hS (zok_hσ ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩ hx1) a
    (zok_hN ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩)) hKq hb).1
  -- the head
  have hterm : ∀ n, n < N0 + 1 → TC.InPB (zt ⟨x, R.ofQ τ⟩ n) (bs n) := fun n hn =>
    TC.term_spec (hterms n (Nat.le_trans (Nat.le_of_lt hn) (Nat.le_refl _))) hx1 hx2
  have hzp := zp_box (s := ⟨x, R.ofQ τ⟩) (f := bs) (N0 + 1) hterm
  have hbN : TC.InPB (zt ⟨x, R.ofQ τ⟩ (N0 + 1)) (bs (N0 + 1)) := TC.term_spec (hterms (N0 + 1) (Nat.le_refl _)) hx1 hx2
  have hcorr : TC.InPB (corrE ⟨x, R.ofQ τ⟩ a N0) (corrBox σ1 σ2 τ N0 (bs (N0 + 1))) :=
    inPB_add (inPB_add (inPB_mul (inPB_eqv (zt_sub1 _ (N0 + 1)) (inPB_mul hbN (inPB_q _))) hiv)
      (inPB_mul (inPB_q _) hbN)) (inPB_mul (inPB_mul hs (inPB_q _)) (inPB_eqv (zt_add1 _ (N0 + 1)) (inPB_mul hbN (inPB_q _))))
  have hhead := inPB_add hzp hcorr
  refine R.le_trans (R.ofQ_le hc) ?_
  exact ofQ_add_le hhead.1 (neg_le_of_abs ht)

end C

end TDLean.PureReal
