/-
  TDLean.Constructive.CxEllApart2 -- **C3-7, part 2: inverses of `θ₁` at all rational points off the lattice**
  (docs/c3_scoping.md §4), choice-free.

  * **`Cx.CInv z`**: an inverse of `z` as data (`v` with `z·v = 1`); closed under products, negation, `Eqv`,
    and cancellation of an invertible factor; `e^z`, `e^{t}` (real), `i` and the theta multipliers are invertible.
  * **Lattice shifts** (`Cx.th1_shZ`): `θ₁(π(z + m + ni))` is invertible as soon as `θ₁(πz)` is
    (`θ₁(x + π) = −θ₁(x)`, `θ₁(x + πτ) = −q^{−1}e^{−2ix}θ₁(x)`, by recursion on `|m|`, `|n|`).
  * **Reduction to the box** (`Cx.apRed`): `A = A' + q(N+1)` with `2|A'| ≤ N + 1` (`Cx.apRed_bd`).
  * **`Cx.ap_th1_inv`**: for all integers `A, B` with `¬(N+1 ∣ A ∧ N+1 ∣ B)` (`Cx.ap_red_pos`), an inverse of
    `θ₁(π(A + Bi)/(N+1))`, from the explicit apartness `Cx.ap_th1_apart` at the reduced point.
  * **`Cx.ap_XD_inv`**: hence an inverse of `XD((A + Bi)/(N+1)) = θ₁(π·)²`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllApart
import TDLean.Constructive.CxEllDist
import TDLean.Constructive.CxEllDup
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

local notation "c0" => ofR (R.ofQ 0)
local notation "c1" => ofR (R.ofQ 1)

/-! ## Inverses as data -/

/-- **An inverse of `z`, as data.** -/
structure CInv (z : Cx) where
  v : Cx
  spec : Eqv (z * v) c1

namespace CInv

def ofApart {z : Cx} (a : Apart0 z) : CInv z := ⟨inv z a, mul_inv z a⟩

def congr {z z' : Cx} (a : CInv z) (h : Eqv z z') : CInv z' :=
  ⟨a.v, eqv_trans (mul_respects (eqv_symm h) (eqv_refl _)) a.spec⟩

def mul {z w : Cx} (a : CInv z) (b : CInv w) : CInv (z * w) :=
  ⟨a.v * b.v, eqv_trans (CE.eqv [z, w, a.v, b.v] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering))
    (eqv_trans (mul_respects a.spec b.spec) (one_mul_eqv _))⟩

def neg {z : Cx} (a : CInv z) : CInv (-z) :=
  ⟨-a.v, eqv_trans (CE.eqv [z, a.v] (e1 := .mul (.neg (.var 0)) (.neg (.var 1))) (e2 := .mul (.var 0) (.var 1))
    (fun v => by cering) (fun v => by cering)) a.spec⟩

/-- Cancel a factor on the left: `zw` invertible gives `w` invertible. -/
def right {z w : Cx} (a : CInv (z * w)) : CInv w :=
  ⟨z * a.v, eqv_trans (CE.eqv [z, w, a.v] (e1 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by cering) (fun v => by cering)) a.spec⟩

/-- Cancel a factor on the right: `zw` invertible gives `z` invertible. -/
def left {z w : Cx} (a : CInv (z * w)) : CInv z :=
  ⟨w * a.v, eqv_trans (CE.eqv [z, w, a.v] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by cering) (fun v => by cering)) a.spec⟩

def ofExp (z : Cx) : CInv (exp z) := ⟨exp (-z), eqv_trans (mul_comm _ _) (exp_neg_mul z)⟩

def ofRexp (t : R) : CInv (ofR (R.exp t)) :=
  ⟨ofR (R.exp (-t)), ⟨R.eqv_trans (RE.eqv [R.exp t, R.exp (-t)]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .mul (.var 0) (.var 1))
      fun v => by qrell) (R.exp_mul_exp_neg t),
    RE.eqv [R.exp t, R.exp (-t)] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (e2 := .const 0)
      fun v => by qrell⟩⟩

def ofI : CInv cI :=
  ⟨-cI, CE.eqv [] (e1 := .mul .ci (.neg .ci)) (e2 := .const 1) (fun v => by cering0) (fun v => by cering0)⟩

end CInv

theorem ap_negneg (z : Cx) : Eqv (-(-z)) z :=
  CE.eqv [z] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

/-- The multiplier `E(x) = q^{−1/4}e^{−ix}` is invertible. -/
def CInv.ellE (x : Cx) : CInv (ellE x) := (CInv.ofRexp _).mul (CInv.ofExp _)

/-- The `τ`-multiplier `q^{−1}e^{−2ix}` is invertible. -/
def CInv.elxM (x : Cx) : CInv (elxM x) := ⟨elxM' x, elxM_inv x⟩

/-! ## Shifting `θ₁` by periods -/

def th1_addR {x : Cx} (a : CInv (ellTh1 x)) : CInv (ellTh1 (x + ofR R.pi)) :=
  a.neg.congr (eqv_symm (ellTh1_pR x))

def th1_subR {x : Cx} (a : CInv (ellTh1 (x + ofR R.pi))) : CInv (ellTh1 x) :=
  ((a.congr (ellTh1_pR x)).neg).congr (ap_negneg _)

def th1_addI {x : Cx} (a : CInv (ellTh1 x)) : CInv (ellTh1 (x + cI * ofR R.pi)) :=
  ((CInv.elxM x).mul a).neg.congr (eqv_symm (ellTh1_pI x))

def th1_subI {x : Cx} (a : CInv (ellTh1 (x + cI * ofR R.pi))) : CInv (ellTh1 x) :=
  (((a.congr (ellTh1_pI x)).neg).congr (ap_negneg _)).right (z := elxM x)

theorem ap_apz_idx {A A' B B' : Int} (N : Nat) (hA : A = A') (hB : B = B') :
    Eqv (ofR R.pi * apz A B N) (ofR R.pi * apz A' B' N) := by
  subst hA; subst hB; exact eqv_refl _

theorem ap_z_addR (A B : Int) (N : Nat) :
    Eqv (ofR R.pi * apz (A + ((N : Int) + 1)) B N) (ofR R.pi * apz A B N + ofR R.pi) :=
  CE.eqv [ofR R.pi] (e1 := .mul (.var 0) (.add (.const (apq (A + ((N : Int) + 1)) N)) (.mul .ci (.const (apq B N)))))
    (e2 := .add (.mul (.var 0) (.add (.const (apq A N)) (.mul .ci (.const (apq B N))))) (.var 0))
    (fun v => by cering) (fun v => by cering)

theorem ap_z_addI (A B : Int) (N : Nat) :
    Eqv (ofR R.pi * apz A (B + ((N : Int) + 1)) N) (ofR R.pi * apz A B N + cI * ofR R.pi) :=
  CE.eqv [ofR R.pi] (e1 := .mul (.var 0) (.add (.const (apq A N)) (.mul .ci (.const (apq (B + ((N : Int) + 1)) N)))))
    (e2 := .add (.mul (.var 0) (.add (.const (apq A N)) (.mul .ci (.const (apq B N))))) (.mul .ci (.var 0)))
    (fun v => by cering) (fun v => by cering)

/-- One step `A ↦ A + (N+1)`. -/
def th1_stR (N : Nat) (B : Int) (k : Nat) (A : Int) (a : CInv (ellTh1 (ofR R.pi * apz (A + (k : Int) * ((N : Int) + 1)) B N))) :
    CInv (ellTh1 (ofR R.pi * apz (A + ((k + 1 : Nat) : Int) * ((N : Int) + 1)) B N)) :=
  (th1_addR a).congr (ellTh1_congr (eqv_trans (eqv_symm (ap_z_addR _ B N)) (ap_apz_idx N (by push_cast; iring) rfl)))

def th1_stL (N : Nat) (B : Int) (k : Nat) (A : Int) (a : CInv (ellTh1 (ofR R.pi * apz (A - (k : Int) * ((N : Int) + 1)) B N))) :
    CInv (ellTh1 (ofR R.pi * apz (A - ((k + 1 : Nat) : Int) * ((N : Int) + 1)) B N)) :=
  th1_subR (a.congr (ellTh1_congr (eqv_trans
    (ap_apz_idx N (show A - (k : Int) * ((N : Int) + 1) = (A - ((k + 1 : Nat) : Int) * ((N : Int) + 1)) + ((N : Int) + 1) by
      push_cast; iring) rfl) (ap_z_addR _ B N))))

def th1_stRI (N : Nat) (A : Int) (k : Nat) (B : Int) (a : CInv (ellTh1 (ofR R.pi * apz A (B + (k : Int) * ((N : Int) + 1)) N))) :
    CInv (ellTh1 (ofR R.pi * apz A (B + ((k + 1 : Nat) : Int) * ((N : Int) + 1)) N)) :=
  (th1_addI a).congr (ellTh1_congr (eqv_trans (eqv_symm (ap_z_addI A _ N)) (ap_apz_idx N rfl (by push_cast; iring))))

def th1_stLI (N : Nat) (A : Int) (k : Nat) (B : Int) (a : CInv (ellTh1 (ofR R.pi * apz A (B - (k : Int) * ((N : Int) + 1)) N))) :
    CInv (ellTh1 (ofR R.pi * apz A (B - ((k + 1 : Nat) : Int) * ((N : Int) + 1)) N)) :=
  th1_subI (a.congr (ellTh1_congr (eqv_trans
    (ap_apz_idx N rfl (show B - (k : Int) * ((N : Int) + 1) = (B - ((k + 1 : Nat) : Int) * ((N : Int) + 1)) + ((N : Int) + 1) by
      push_cast; iring)) (ap_z_addI A _ N))))

def th1_st0 (N : Nat) (A B A' B' : Int) (hA : A = A') (hB : B = B') (a : CInv (ellTh1 (ofR R.pi * apz A B N))) :
    CInv (ellTh1 (ofR R.pi * apz A' B' N)) :=
  a.congr (ellTh1_congr (ap_apz_idx N hA hB))

/-- Shift the real coordinate by `+k(N+1)`. -/
def th1_shR (N : Nat) (B : Int) (A : Int) (a : CInv (ellTh1 (ofR R.pi * apz A B N))) : (k : Nat) →
    CInv (ellTh1 (ofR R.pi * apz (A + (k : Int) * ((N : Int) + 1)) B N))
  | 0 => th1_st0 N A B _ B (by push_cast; iring) rfl a
  | k + 1 => th1_stR N B k A (th1_shR N B A a k)

/-- Shift the real coordinate by `−k(N+1)`. -/
def th1_shL (N : Nat) (B : Int) (A : Int) (a : CInv (ellTh1 (ofR R.pi * apz A B N))) : (k : Nat) →
    CInv (ellTh1 (ofR R.pi * apz (A - (k : Int) * ((N : Int) + 1)) B N))
  | 0 => th1_st0 N A B _ B (by push_cast; iring) rfl a
  | k + 1 => th1_stL N B k A (th1_shL N B A a k)

/-- Shift the imaginary coordinate by `+k(N+1)`. -/
def th1_shRI (N : Nat) (A : Int) (B : Int) (a : CInv (ellTh1 (ofR R.pi * apz A B N))) : (k : Nat) →
    CInv (ellTh1 (ofR R.pi * apz A (B + (k : Int) * ((N : Int) + 1)) N))
  | 0 => th1_st0 N A B A _ rfl (by push_cast; iring) a
  | k + 1 => th1_stRI N A k B (th1_shRI N A B a k)

/-- Shift the imaginary coordinate by `−k(N+1)`. -/
def th1_shLI (N : Nat) (A : Int) (B : Int) (a : CInv (ellTh1 (ofR R.pi * apz A B N))) : (k : Nat) →
    CInv (ellTh1 (ofR R.pi * apz A (B - (k : Int) * ((N : Int) + 1)) N))
  | 0 => th1_st0 N A B A _ rfl (by push_cast; iring) a
  | k + 1 => th1_stLI N A k B (th1_shLI N A B a k)

/-- Shift the real coordinate by `m(N+1)`, `m ∈ ℤ`. -/
def th1_shZR (N : Nat) (B : Int) (A : Int) (a : CInv (ellTh1 (ofR R.pi * apz A B N))) :
    (m : Int) → CInv (ellTh1 (ofR R.pi * apz (A + m * ((N : Int) + 1)) B N))
  | Int.ofNat k => th1_shR N B A a k
  | Int.negSucc k => th1_st0 N _ B _ B (by rw [Int.negSucc_eq]; push_cast; iring) rfl (th1_shL N B A a (k + 1))

/-- Shift the imaginary coordinate by `n(N+1)`, `n ∈ ℤ`. -/
def th1_shZI (N : Nat) (A : Int) (B : Int) (a : CInv (ellTh1 (ofR R.pi * apz A B N))) :
    (n : Int) → CInv (ellTh1 (ofR R.pi * apz A (B + n * ((N : Int) + 1)) N))
  | Int.ofNat k => th1_shRI N A B a k
  | Int.negSucc k => th1_st0 N A _ A _ rfl (by rw [Int.negSucc_eq]; push_cast; iring) (th1_shLI N A B a (k + 1))

/-- **Lattice shifts**: an inverse of `θ₁(πz)` gives one of `θ₁(π(z + m + ni))`. -/
def th1_shZ (A B : Int) (N : Nat) (m n : Int) (a : CInv (ellTh1 (ofR R.pi * apz A B N))) :
    CInv (ellTh1 (ofR R.pi * apz (A + m * ((N : Int) + 1)) (B + n * ((N : Int) + 1)) N)) :=
  th1_shZI N _ B (th1_shZR N B A a m) n

/-! ## Reduction to the box -/

/-- The quotient `⌊(2A + N + 1)/(2(N+1))⌋`. -/
abbrev apQt (A : Int) (N : Nat) : Int := (2 * A + ((N : Int) + 1)) / (2 * ((N : Int) + 1))

/-- The symmetric residue `A − (N+1)·apQt A N`, with `2|·| ≤ N + 1`. -/
abbrev apRed (A : Int) (N : Nat) : Int := A - apQt A N * ((N : Int) + 1)

theorem apRed_bd2 (A : Int) (N : Nat) : -((N : Int) + 1) ≤ 2 * apRed A N ∧ 2 * apRed A N ≤ (N : Int) + 1 := by
  have hD : (0 : Int) < 2 * ((N : Int) + 1) := by omega
  have h1 := Int.mul_ediv_add_emod (2 * A + ((N : Int) + 1)) (2 * ((N : Int) + 1))
  have h2 := Int.emod_nonneg (2 * A + ((N : Int) + 1)) (Int.ne_of_gt hD)
  have h3 := Int.emod_lt_of_pos (2 * A + ((N : Int) + 1)) hD
  unfold apRed apQt
  generalize (2 * A + ((N : Int) + 1)) / (2 * ((N : Int) + 1)) = q at h1 ⊢
  generalize (2 * A + ((N : Int) + 1)) % (2 * ((N : Int) + 1)) = r at h1 h2 h3
  rw [show 2 * ((N : Int) + 1) * q = 2 * (q * ((N : Int) + 1)) by iring] at h1
  generalize q * ((N : Int) + 1) = X at h1 ⊢
  constructor <;> omega

theorem ap_natAbs_le {z : Int} {M : Nat} (h1 : -(M : Int) ≤ z) (h2 : z ≤ (M : Int)) : z.natAbs ≤ M := by
  rcases Int.natAbs_eq z with h | h
  · have : ((z.natAbs : Nat) : Int) ≤ (M : Int) := by omega
    exact Int.ofNat_le.mp this
  · have : ((z.natAbs : Nat) : Int) ≤ (M : Int) := by omega
    exact Int.ofNat_le.mp this

theorem apRed_bd (A : Int) (N : Nat) : 2 * (apRed A N).natAbs ≤ N + 1 := by
  have h := apRed_bd2 A N
  have h' : (apRed A N).natAbs ≤ (N + 1) / 2 := by
    refine ap_natAbs_le ?_ ?_
    · have : (((N + 1) / 2 : Nat) : Int) = ((N : Int) + 1) / 2 := by omega
      rw [this]; omega
    · have : (((N + 1) / 2 : Nat) : Int) = ((N : Int) + 1) / 2 := by omega
      rw [this]; omega
  omega

theorem apRed_eq (A : Int) (N : Nat) : apRed A N + apQt A N * ((N : Int) + 1) = A := by
  unfold apRed; iring

theorem ap_red_zero {A : Int} {N : Nat} (h : (apRed A N).natAbs = 0) : ((N : Int) + 1) ∣ A :=
  ⟨apQt A N, by
    have e := apRed_eq A N
    have h0 : apRed A N = 0 := Int.natAbs_eq_zero.mp h
    rw [h0] at e
    calc A = 0 + apQt A N * ((N : Int) + 1) := e.symm
      _ = ((N : Int) + 1) * apQt A N := by iring⟩

/-- Off the lattice the reduced point is not `0`. -/
theorem ap_red_pos {A B : Int} {N : Nat} (h : ¬ (((N : Int) + 1) ∣ A ∧ ((N : Int) + 1) ∣ B)) :
    1 ≤ (apRed A N).natAbs + (apRed B N).natAbs :=
  Nat.pos_of_ne_zero fun h0 => h ⟨ap_red_zero (Nat.eq_zero_of_add_eq_zero_right h0),
    ap_red_zero (Nat.eq_zero_of_add_eq_zero_left h0)⟩

/-- **An inverse of `θ₁(π(A + Bi)/(N+1))`** off the lattice. -/
def ap_th1_inv (A B : Int) (N : Nat) (h : 1 ≤ (apRed A N).natAbs + (apRed B N).natAbs) :
    CInv (ellTh1 (ofR R.pi * apz A B N)) :=
  (th1_shZ (apRed A N) (apRed B N) N (apQt A N) (apQt B N)
    (CInv.ofApart (ap_th1_apart _ _ N (apRed_bd A N) (apRed_bd B N) h))).congr
    (ellTh1_congr (ap_apz_idx N (apRed_eq A N) (apRed_eq B N)))

/-- **An inverse of `XD((A + Bi)/(N+1))`** off the lattice. -/
def ap_XD_inv (A B : Int) (N : Nat) (h : 1 ≤ (apRed A N).natAbs + (apRed B N).natAbs) :
    CInv (ellXD (apz A B N)) :=
  (ap_th1_inv A B N h).mul (ap_th1_inv A B N h)

end Cx

end TDLean.Constructive
