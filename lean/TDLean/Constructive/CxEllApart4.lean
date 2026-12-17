/-
  TDLean.Constructive.CxEllApart4 -- **C3-7 remainder, part 2: inverses of `X ∓ i` and of `x² + 1` at
  `p`-torsion points** (docs/c3_scoping.md §4, "Factorisations"), choice-free.

  This file lives in the ID4 world (`CxEllID4b`, via `CxEllHInv`); when it was written `CxEllApart2/3` could not be imported here
  (`CxEllDup` and `CxEllWr` both declared `Cx.ellHD`, since renamed `Cx.ellHDr`), so the lattice shifts and the box reduction of
  `CxEllApart2` are repeated for the inverse-as-data structure `Cx.Inv4` (`Cx.a4_th1_inv`, `Cx.a4_XD_inv`).
  * **The base points**: inverses of `XD(v₀)`, `XD(½)`, `XD(z₂)` from the box bound `ap_th1_apart`, hence with
    `h⁻¹` (`CxEllHInv`) **`X(z₂) = i` unconditionally** (`Cx.ellX_z2`, from `ell_ID0`) and `X(iz₂) = −i`
    (`Cx.ellX_iz2`, ID2).
  * **`X − i`** (`Cx.a4_XNmiD_inv`): T1 at `b = πz₂` gives `θ₃(0)²θ₁(π(w+z₂))θ₁(π(w−z₂)) = −XD(z₂)(XN(w) − iXD(w))`;
    **`X + i`** (`Cx.a4_XNpiD_inv`): T1 at `b = πiz₂`. The four points `w ± z₂`, `w ± iz₂` are
    `(odd + ·i)/(4p)`, never lattice points.
  * **Values** (`Cx.apXv4`): `x = XN(w)·XD(w)⁻¹`, `XN(w) = x·XD(w)` (`Cx.apXv4_spec`), and **`Cx.apXp_inv`**:
    an inverse of `x² + 1 = (XN − iXD)(XN + iXD)·XD⁻²`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllHInv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.style.show false

namespace Cx

local notation "c0" => ofR (R.ofQ 0)
local notation "c1" => ofR (R.ofQ 1)
local notation "c4" => ofR (R.ofQ 4)

theorem a4_negneg (z : Cx) : Eqv (-(-z)) z :=
  CE.eqv [z] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) (fun v => by ceringE) (fun v => by ceringE)

/-! ## Lattice shifts and the reduction to the box (as in `CxEllApart2`) -/

/-- The multiplier `E(x) = q^{−1/4}e^{−ix}` is invertible. -/
def Inv4.ellE (x : Cx) : Inv4 (ellE x) := (Inv4.ofRexp _).mul (Inv4.ofExp _)

/-- The `τ`-multiplier `q^{−1}e^{−2ix}` is invertible. -/
def Inv4.elxM (x : Cx) : Inv4 (elxM x) := ⟨elxM' x, elxM_inv x⟩

/-! ## Shifting `θ₁` by periods -/

def a4_th1_addR {x : Cx} (a : Inv4 (ellTh1 x)) : Inv4 (ellTh1 (x + ofR R.pi)) :=
  a.neg.congr (eqv_symm (ellTh1_pR x))

def a4_th1_subR {x : Cx} (a : Inv4 (ellTh1 (x + ofR R.pi))) : Inv4 (ellTh1 x) :=
  ((a.congr (ellTh1_pR x)).neg).congr (a4_negneg _)

def a4_th1_addI {x : Cx} (a : Inv4 (ellTh1 x)) : Inv4 (ellTh1 (x + cI * ofR R.pi)) :=
  ((Inv4.elxM x).mul a).neg.congr (eqv_symm (ellTh1_pI x))

def a4_th1_subI {x : Cx} (a : Inv4 (ellTh1 (x + cI * ofR R.pi))) : Inv4 (ellTh1 x) :=
  (((a.congr (ellTh1_pI x)).neg).congr (a4_negneg _)).right (z := elxM x)

theorem a4_apz_idx {A A' B B' : Int} (N : Nat) (hA : A = A') (hB : B = B') :
    Eqv (ofR R.pi * apz A B N) (ofR R.pi * apz A' B' N) := by
  subst hA; subst hB; exact eqv_refl _

theorem a4_z_addR (A B : Int) (N : Nat) :
    Eqv (ofR R.pi * apz (A + ((N : Int) + 1)) B N) (ofR R.pi * apz A B N + ofR R.pi) :=
  CE.eqv [ofR R.pi] (e1 := .mul (.var 0) (.add (.const (apq (A + ((N : Int) + 1)) N)) (.mul .ci (.const (apq B N)))))
    (e2 := .add (.mul (.var 0) (.add (.const (apq A N)) (.mul .ci (.const (apq B N))))) (.var 0))
    (fun v => by ceringE) (fun v => by ceringE)

theorem a4_z_addI (A B : Int) (N : Nat) :
    Eqv (ofR R.pi * apz A (B + ((N : Int) + 1)) N) (ofR R.pi * apz A B N + cI * ofR R.pi) :=
  CE.eqv [ofR R.pi] (e1 := .mul (.var 0) (.add (.const (apq A N)) (.mul .ci (.const (apq (B + ((N : Int) + 1)) N)))))
    (e2 := .add (.mul (.var 0) (.add (.const (apq A N)) (.mul .ci (.const (apq B N))))) (.mul .ci (.var 0)))
    (fun v => by ceringE) (fun v => by ceringE)

/-- One step `A ↦ A + (N+1)`. -/
def a4_th1_stR (N : Nat) (B : Int) (k : Nat) (A : Int) (a : Inv4 (ellTh1 (ofR R.pi * apz (A + (k : Int) * ((N : Int) + 1)) B N))) :
    Inv4 (ellTh1 (ofR R.pi * apz (A + ((k + 1 : Nat) : Int) * ((N : Int) + 1)) B N)) :=
  (a4_th1_addR a).congr (ellTh1_congr (eqv_trans (eqv_symm (a4_z_addR _ B N)) (a4_apz_idx N (by push_cast; iring) rfl)))

def a4_th1_stL (N : Nat) (B : Int) (k : Nat) (A : Int) (a : Inv4 (ellTh1 (ofR R.pi * apz (A - (k : Int) * ((N : Int) + 1)) B N))) :
    Inv4 (ellTh1 (ofR R.pi * apz (A - ((k + 1 : Nat) : Int) * ((N : Int) + 1)) B N)) :=
  a4_th1_subR (a.congr (ellTh1_congr (eqv_trans
    (a4_apz_idx N (show A - (k : Int) * ((N : Int) + 1) = (A - ((k + 1 : Nat) : Int) * ((N : Int) + 1)) + ((N : Int) + 1) by
      push_cast; iring) rfl) (a4_z_addR _ B N))))

def a4_th1_stRI (N : Nat) (A : Int) (k : Nat) (B : Int) (a : Inv4 (ellTh1 (ofR R.pi * apz A (B + (k : Int) * ((N : Int) + 1)) N))) :
    Inv4 (ellTh1 (ofR R.pi * apz A (B + ((k + 1 : Nat) : Int) * ((N : Int) + 1)) N)) :=
  (a4_th1_addI a).congr (ellTh1_congr (eqv_trans (eqv_symm (a4_z_addI A _ N)) (a4_apz_idx N rfl (by push_cast; iring))))

def a4_th1_stLI (N : Nat) (A : Int) (k : Nat) (B : Int) (a : Inv4 (ellTh1 (ofR R.pi * apz A (B - (k : Int) * ((N : Int) + 1)) N))) :
    Inv4 (ellTh1 (ofR R.pi * apz A (B - ((k + 1 : Nat) : Int) * ((N : Int) + 1)) N)) :=
  a4_th1_subI (a.congr (ellTh1_congr (eqv_trans
    (a4_apz_idx N rfl (show B - (k : Int) * ((N : Int) + 1) = (B - ((k + 1 : Nat) : Int) * ((N : Int) + 1)) + ((N : Int) + 1) by
      push_cast; iring)) (a4_z_addI A _ N))))

def a4_th1_st0 (N : Nat) (A B A' B' : Int) (hA : A = A') (hB : B = B') (a : Inv4 (ellTh1 (ofR R.pi * apz A B N))) :
    Inv4 (ellTh1 (ofR R.pi * apz A' B' N)) :=
  a.congr (ellTh1_congr (a4_apz_idx N hA hB))

/-- Shift the real coordinate by `+k(N+1)`. -/
def a4_th1_shR (N : Nat) (B : Int) (A : Int) (a : Inv4 (ellTh1 (ofR R.pi * apz A B N))) : (k : Nat) →
    Inv4 (ellTh1 (ofR R.pi * apz (A + (k : Int) * ((N : Int) + 1)) B N))
  | 0 => a4_th1_st0 N A B _ B (by push_cast; iring) rfl a
  | k + 1 => a4_th1_stR N B k A (a4_th1_shR N B A a k)

/-- Shift the real coordinate by `−k(N+1)`. -/
def a4_th1_shL (N : Nat) (B : Int) (A : Int) (a : Inv4 (ellTh1 (ofR R.pi * apz A B N))) : (k : Nat) →
    Inv4 (ellTh1 (ofR R.pi * apz (A - (k : Int) * ((N : Int) + 1)) B N))
  | 0 => a4_th1_st0 N A B _ B (by push_cast; iring) rfl a
  | k + 1 => a4_th1_stL N B k A (a4_th1_shL N B A a k)

/-- Shift the imaginary coordinate by `+k(N+1)`. -/
def a4_th1_shRI (N : Nat) (A : Int) (B : Int) (a : Inv4 (ellTh1 (ofR R.pi * apz A B N))) : (k : Nat) →
    Inv4 (ellTh1 (ofR R.pi * apz A (B + (k : Int) * ((N : Int) + 1)) N))
  | 0 => a4_th1_st0 N A B A _ rfl (by push_cast; iring) a
  | k + 1 => a4_th1_stRI N A k B (a4_th1_shRI N A B a k)

/-- Shift the imaginary coordinate by `−k(N+1)`. -/
def a4_th1_shLI (N : Nat) (A : Int) (B : Int) (a : Inv4 (ellTh1 (ofR R.pi * apz A B N))) : (k : Nat) →
    Inv4 (ellTh1 (ofR R.pi * apz A (B - (k : Int) * ((N : Int) + 1)) N))
  | 0 => a4_th1_st0 N A B A _ rfl (by push_cast; iring) a
  | k + 1 => a4_th1_stLI N A k B (a4_th1_shLI N A B a k)

/-- Shift the real coordinate by `m(N+1)`, `m ∈ ℤ`. -/
def a4_th1_shZR (N : Nat) (B : Int) (A : Int) (a : Inv4 (ellTh1 (ofR R.pi * apz A B N))) :
    (m : Int) → Inv4 (ellTh1 (ofR R.pi * apz (A + m * ((N : Int) + 1)) B N))
  | Int.ofNat k => a4_th1_shR N B A a k
  | Int.negSucc k => a4_th1_st0 N _ B _ B (by rw [Int.negSucc_eq]; push_cast; iring) rfl (a4_th1_shL N B A a (k + 1))

/-- Shift the imaginary coordinate by `n(N+1)`, `n ∈ ℤ`. -/
def a4_th1_shZI (N : Nat) (A : Int) (B : Int) (a : Inv4 (ellTh1 (ofR R.pi * apz A B N))) :
    (n : Int) → Inv4 (ellTh1 (ofR R.pi * apz A (B + n * ((N : Int) + 1)) N))
  | Int.ofNat k => a4_th1_shRI N A B a k
  | Int.negSucc k => a4_th1_st0 N A _ A _ rfl (by rw [Int.negSucc_eq]; push_cast; iring) (a4_th1_shLI N A B a (k + 1))

/-- **Lattice shifts**: an inverse of `θ₁(πz)` gives one of `θ₁(π(z + m + ni))`. -/
def a4_th1_shZ (A B : Int) (N : Nat) (m n : Int) (a : Inv4 (ellTh1 (ofR R.pi * apz A B N))) :
    Inv4 (ellTh1 (ofR R.pi * apz (A + m * ((N : Int) + 1)) (B + n * ((N : Int) + 1)) N)) :=
  a4_th1_shZI N _ B (a4_th1_shZR N B A a m) n

/-! ## Reduction to the box -/

/-- The quotient `⌊(2A + N + 1)/(2(N+1))⌋`. -/
abbrev a4_apQt (A : Int) (N : Nat) : Int := (2 * A + ((N : Int) + 1)) / (2 * ((N : Int) + 1))

/-- The symmetric residue `A − (N+1)·a4_apQt A N`, with `2|·| ≤ N + 1`. -/
abbrev a4_apRed (A : Int) (N : Nat) : Int := A - a4_apQt A N * ((N : Int) + 1)

theorem a4_apRed_bd2 (A : Int) (N : Nat) : -((N : Int) + 1) ≤ 2 * a4_apRed A N ∧ 2 * a4_apRed A N ≤ (N : Int) + 1 := by
  have hD : (0 : Int) < 2 * ((N : Int) + 1) := by omega
  have h1 := Int.mul_ediv_add_emod (2 * A + ((N : Int) + 1)) (2 * ((N : Int) + 1))
  have h2 := Int.emod_nonneg (2 * A + ((N : Int) + 1)) (Int.ne_of_gt hD)
  have h3 := Int.emod_lt_of_pos (2 * A + ((N : Int) + 1)) hD
  unfold a4_apRed a4_apQt
  generalize (2 * A + ((N : Int) + 1)) / (2 * ((N : Int) + 1)) = q at h1 ⊢
  generalize (2 * A + ((N : Int) + 1)) % (2 * ((N : Int) + 1)) = r at h1 h2 h3
  rw [show 2 * ((N : Int) + 1) * q = 2 * (q * ((N : Int) + 1)) by iring] at h1
  generalize q * ((N : Int) + 1) = X at h1 ⊢
  constructor <;> omega

theorem a4_natAbs_le {z : Int} {M : Nat} (h1 : -(M : Int) ≤ z) (h2 : z ≤ (M : Int)) : z.natAbs ≤ M := by
  rcases Int.natAbs_eq z with h | h
  · have : ((z.natAbs : Nat) : Int) ≤ (M : Int) := by omega
    exact Int.ofNat_le.mp this
  · have : ((z.natAbs : Nat) : Int) ≤ (M : Int) := by omega
    exact Int.ofNat_le.mp this

theorem a4_apRed_bd (A : Int) (N : Nat) : 2 * (a4_apRed A N).natAbs ≤ N + 1 := by
  have h := a4_apRed_bd2 A N
  have h' : (a4_apRed A N).natAbs ≤ (N + 1) / 2 := by
    refine a4_natAbs_le ?_ ?_
    · have : (((N + 1) / 2 : Nat) : Int) = ((N : Int) + 1) / 2 := by omega
      rw [this]; omega
    · have : (((N + 1) / 2 : Nat) : Int) = ((N : Int) + 1) / 2 := by omega
      rw [this]; omega
  omega

theorem a4_apRed_eq (A : Int) (N : Nat) : a4_apRed A N + a4_apQt A N * ((N : Int) + 1) = A := by
  unfold a4_apRed; iring

theorem a4_red_zero {A : Int} {N : Nat} (h : (a4_apRed A N).natAbs = 0) : ((N : Int) + 1) ∣ A :=
  ⟨a4_apQt A N, by
    have e := a4_apRed_eq A N
    have h0 : a4_apRed A N = 0 := Int.natAbs_eq_zero.mp h
    rw [h0] at e
    calc A = 0 + a4_apQt A N * ((N : Int) + 1) := e.symm
      _ = ((N : Int) + 1) * a4_apQt A N := by iring⟩

/-- Off the lattice the reduced point is not `0`. -/
theorem a4_red_pos {A B : Int} {N : Nat} (h : ¬ (((N : Int) + 1) ∣ A ∧ ((N : Int) + 1) ∣ B)) :
    1 ≤ (a4_apRed A N).natAbs + (a4_apRed B N).natAbs :=
  Nat.pos_of_ne_zero fun h0 => h ⟨a4_red_zero (Nat.eq_zero_of_add_eq_zero_right h0),
    a4_red_zero (Nat.eq_zero_of_add_eq_zero_left h0)⟩

/-- **An inverse of `θ₁(π(A + Bi)/(N+1))`** off the lattice. -/
def a4_th1_inv (A B : Int) (N : Nat) (h : 1 ≤ (a4_apRed A N).natAbs + (a4_apRed B N).natAbs) :
    Inv4 (ellTh1 (ofR R.pi * apz A B N)) :=
  (a4_th1_shZ (a4_apRed A N) (a4_apRed B N) N (a4_apQt A N) (a4_apQt B N)
    (Inv4.ofApart (ap_th1_apart _ _ N (a4_apRed_bd A N) (a4_apRed_bd B N) h))).congr
    (ellTh1_congr (a4_apz_idx N (a4_apRed_eq A N) (a4_apRed_eq B N)))

/-- **An inverse of `XD((A + Bi)/(N+1))`** off the lattice. -/
def a4_XD_inv (A B : Int) (N : Nat) (h : 1 ≤ (a4_apRed A N).natAbs + (a4_apRed B N).natAbs) :
    Inv4 (ellXD (apz A B N)) :=
  (a4_th1_inv A B N h).mul (a4_th1_inv A B N h)


/-! ## The base points `v₀`, `½`, `z₂` -/

def Inv4.th30 : Inv4 (ellTh3 c0) := Inv4.ofApart dth3_ap

/-- An inverse of `XD(u)` at a box point `u = (A + Bi)/(N+1)`. -/
def a4_XD_box (A B : Int) (N : Nat) (hA : 2 * A.natAbs ≤ N + 1) (hB : 2 * B.natAbs ≤ N + 1)
    (h : 1 ≤ A.natAbs + B.natAbs) {u : Cx} (e : Eqv (apz A B N) u) : Inv4 (ellXD u) :=
  let t := (Inv4.ofApart (ap_th1_apart A B N hA hB h)).congr (ellTh1_congr (mul_respects (eqv_refl _) e))
  t.mul t

theorem a4_v0 : Eqv (apz 1 1 1) ellV0 := by
  unfold ellV0
  exact CE.eqv [] (e1 := .add (.const (apq 1 1)) (.mul .ci (.const (apq 1 1))))
    (e2 := .add (.const (invSucc 1)) (.mul .ci (.const (invSucc 1)))) (fun v => by cez) (fun v => by cez)

theorem a4_half : Eqv (apz 1 0 1) ellHalf := by
  unfold ellHalf
  exact CE.eqv [] (e1 := .add (.const (apq 1 1)) (.mul .ci (.const (apq 0 1))))
    (e2 := .const (invSucc 1)) (fun v => by cez) (fun v => by cez)

theorem a4_z2 : Eqv (apz 1 (-1) 3) ellZ2 := by
  unfold ellZ2
  exact CE.eqv [] (e1 := .add (.const (apq 1 3)) (.mul .ci (.const (apq (-1) 3))))
    (e2 := .add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3))))) (fun v => by cez) (fun v => by cez)

/-- **An inverse of `XD(v₀)`.** -/
def a4_XDv0 : Inv4 (ellXD ellV0) := a4_XD_box 1 1 1 (by decide) (by decide) (by decide) a4_v0

/-- **An inverse of `XD(½)`.** -/
def a4_XDh : Inv4 (ellXD ellHalf) := a4_XD_box 1 0 1 (by decide) (by decide) (by decide) a4_half

/-- **An inverse of `XD(z₂)`.** -/
def a4_XDz2 : Inv4 (ellXD ellZ2) := a4_XD_box 1 (-1) 3 (by decide) (by decide) (by decide) a4_z2

/-- **ID0 and `X′(z₂) = −4ih`, unconditionally** (all four inverses of `ell_ID0` discharged). -/
theorem ell_ID0_uncond : Eqv (ellXN ellZ2) (cI * ellXD ellZ2) ∧
    Eqv (id4D ellZ2) ((-(c4 * (cI * id4h))) * (ellXD ellZ2 * ellXD ellZ2)) :=
  ell_ID0 a4_XDv0.spec a4_XDh.spec id4h_inv.spec a4_XDz2.spec

/-- **`X(z₂) = i`** (`XN(z₂) = i·XD(z₂)`), unconditionally. -/
theorem ellX_z2 : Eqv (ellXN ellZ2) (cI * ellXD ellZ2) := ell_ID0_uncond.1

/-- **`X(iz₂) = −i`** (ID2). -/
theorem ellX_iz2 : Eqv (ellXN (cI * ellZ2)) (-(cI * ellXD (cI * ellZ2))) := by
  obtain ⟨G, hN, hD⟩ := ellX_ID2_uncond ellZ2
  refine eqv_trans hN (eqv_trans (mul_respects (eqv_refl _) ellX_z2) ?_)
  refine eqv_trans ?_ (neg_respects (mul_respects (eqv_refl _) (eqv_symm hD)))
  exact CE.eqv [G, ellXD ellZ2] (e1 := .mul (.var 0) (.mul .ci (.var 1)))
    (e2 := .neg (.mul .ci (.neg (.mul (.var 0) (.var 1))))) (fun v => by ceringE) (fun v => by ceringE)

/-! ## Points with an odd real coordinate over `4p` -/

theorem a4_odd_ndvd {X : Int} (P : Nat) (hX : X % 2 = 1) (h : (((8 * P + 3 : Nat) : Int) + 1) ∣ X) : False := by
  obtain ⟨k, hk⟩ := h
  have e : X = 2 * ((4 * (P : Int) + 2) * k) := by rw [hk]; push_cast; iring
  generalize (4 * (P : Int) + 2) * k = Y at e
  omega

/-- A point of `(1/4p)ℤ[i]` with an odd real coordinate is off the lattice. -/
theorem a4_oddA_pos {X : Int} (Y : Int) (P : Nat) (hX : X % 2 = 1) :
    1 ≤ (a4_apRed X (8 * P + 3)).natAbs + (a4_apRed Y (8 * P + 3)).natAbs :=
  a4_red_pos fun h => a4_odd_ndvd P hX h.1

theorem a4_pt_zp (A B : Int) (P : Nat) : Eqv (ofR R.pi * apz A B (2 * P) + ofR R.pi * ellZ2)
    (ofR R.pi * apz (4 * A + (2 * (P : Int) + 1)) (4 * B - (2 * (P : Int) + 1)) (8 * P + 3)) := by
  unfold ellZ2
  exact CE.eqv [ofR R.pi]
    (e1 := .add (.mul (.var 0) (.add (.const (apq A (2 * P))) (.mul .ci (.const (apq B (2 * P))))))
      (.mul (.var 0) (.add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3)))))))
    (e2 := .mul (.var 0) (.add (.const (apq (4 * A + (2 * (P : Int) + 1)) (8 * P + 3)))
      (.mul .ci (.const (apq (4 * B - (2 * (P : Int) + 1)) (8 * P + 3))))))
    (fun v => by ceringE) (fun v => by ceringE)

theorem a4_pt_zm (A B : Int) (P : Nat) : Eqv (ofR R.pi * apz A B (2 * P) + -(ofR R.pi * ellZ2))
    (ofR R.pi * apz (4 * A - (2 * (P : Int) + 1)) (4 * B + (2 * (P : Int) + 1)) (8 * P + 3)) := by
  unfold ellZ2
  exact CE.eqv [ofR R.pi]
    (e1 := .add (.mul (.var 0) (.add (.const (apq A (2 * P))) (.mul .ci (.const (apq B (2 * P))))))
      (.neg (.mul (.var 0) (.add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3))))))))
    (e2 := .mul (.var 0) (.add (.const (apq (4 * A - (2 * (P : Int) + 1)) (8 * P + 3)))
      (.mul .ci (.const (apq (4 * B + (2 * (P : Int) + 1)) (8 * P + 3))))))
    (fun v => by ceringE) (fun v => by ceringE)

theorem a4_pt_izp (A B : Int) (P : Nat) : Eqv (ofR R.pi * apz A B (2 * P) + ofR R.pi * (cI * ellZ2))
    (ofR R.pi * apz (4 * A + (2 * (P : Int) + 1)) (4 * B + (2 * (P : Int) + 1)) (8 * P + 3)) := by
  unfold ellZ2
  exact CE.eqv [ofR R.pi]
    (e1 := .add (.mul (.var 0) (.add (.const (apq A (2 * P))) (.mul .ci (.const (apq B (2 * P))))))
      (.mul (.var 0) (.mul .ci (.add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3))))))))
    (e2 := .mul (.var 0) (.add (.const (apq (4 * A + (2 * (P : Int) + 1)) (8 * P + 3)))
      (.mul .ci (.const (apq (4 * B + (2 * (P : Int) + 1)) (8 * P + 3))))))
    (fun v => by ceringE) (fun v => by ceringE)

theorem a4_pt_izm (A B : Int) (P : Nat) : Eqv (ofR R.pi * apz A B (2 * P) + -(ofR R.pi * (cI * ellZ2)))
    (ofR R.pi * apz (4 * A - (2 * (P : Int) + 1)) (4 * B - (2 * (P : Int) + 1)) (8 * P + 3)) := by
  unfold ellZ2
  exact CE.eqv [ofR R.pi]
    (e1 := .add (.mul (.var 0) (.add (.const (apq A (2 * P))) (.mul .ci (.const (apq B (2 * P))))))
      (.neg (.mul (.var 0) (.mul .ci (.add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3)))))))))
    (e2 := .mul (.var 0) (.add (.const (apq (4 * A - (2 * (P : Int) + 1)) (8 * P + 3)))
      (.mul .ci (.const (apq (4 * B - (2 * (P : Int) + 1)) (8 * P + 3))))))
    (fun v => by ceringE) (fun v => by ceringE)

/-! ## `X − i` and `X + i` -/

theorem a4_T1m_alg (Dw Nw DZ NZ : Cx) (h : Eqv NZ (cI * DZ)) :
    Eqv (Dw * NZ + -(Nw * DZ)) (-(DZ * (Nw + -(cI * Dw)))) :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) h) (eqv_refl _))
    (CE.eqv [Dw, Nw, DZ] (e1 := .add (.mul (.var 0) (.mul .ci (.var 2))) (.neg (.mul (.var 1) (.var 2))))
      (e2 := .neg (.mul (.var 2) (.add (.var 1) (.neg (.mul .ci (.var 0)))))) (fun v => by ceringE) (fun v => by ceringE))

theorem a4_T1p_alg (Dw Nw DZ NZ : Cx) (h : Eqv NZ (-(cI * DZ))) :
    Eqv (Dw * NZ + -(Nw * DZ)) (-(DZ * (Nw + cI * Dw))) :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) h) (eqv_refl _))
    (CE.eqv [Dw, Nw, DZ] (e1 := .add (.mul (.var 0) (.neg (.mul .ci (.var 2)))) (.neg (.mul (.var 1) (.var 2))))
      (e2 := .neg (.mul (.var 2) (.add (.var 1) (.mul .ci (.var 0))))) (fun v => by ceringE) (fun v => by ceringE))

/-- **An inverse of `XN − i·XD`** at `(A + Bi)/p` (`X ≠ i`). -/
def a4_XNmiD_inv (A B : Int) (P : Nat) : Inv4 (ellXN (apz A B (2 * P)) + -(cI * ellXD (apz A B (2 * P)))) :=
  let a := ofR R.pi * apz A B (2 * P)
  let b := ofR R.pi * ellZ2
  have hT : Eqv (ellTh3 c0 * ellTh3 c0 * (ellTh1 (a + b) * ellTh1 (a + -b)))
      (-(ellXD ellZ2 * (ellXN (apz A B (2 * P)) + -(cI * ellXD (apz A B (2 * P)))))) :=
    eqv_trans (ell_T1 a b) (a4_T1m_alg _ _ _ _ ellX_z2)
  let i1 : Inv4 (ellTh1 (a + b)) := (a4_th1_inv _ _ (8 * P + 3) (a4_oddA_pos _ P (by omega))).congr
    (ellTh1_congr (eqv_symm (a4_pt_zp A B P)))
  let i2 : Inv4 (ellTh1 (a + -b)) := (a4_th1_inv _ _ (8 * P + 3) (a4_oddA_pos _ P (by omega))).congr
    (ellTh1_congr (eqv_symm (a4_pt_zm A B P)))
  ((((Inv4.th30.mul Inv4.th30).mul (i1.mul i2)).congr hT).neg.congr (a4_negneg _)).right

/-- **An inverse of `XN + i·XD`** at `(A + Bi)/p` (`X ≠ −i`). -/
def a4_XNpiD_inv (A B : Int) (P : Nat) : Inv4 (ellXN (apz A B (2 * P)) + cI * ellXD (apz A B (2 * P))) :=
  let a := ofR R.pi * apz A B (2 * P)
  let b := ofR R.pi * (cI * ellZ2)
  have hT : Eqv (ellTh3 c0 * ellTh3 c0 * (ellTh1 (a + b) * ellTh1 (a + -b)))
      (-(ellXD (cI * ellZ2) * (ellXN (apz A B (2 * P)) + cI * ellXD (apz A B (2 * P))))) :=
    eqv_trans (ell_T1 a b) (a4_T1p_alg _ _ _ _ ellX_iz2)
  let i1 : Inv4 (ellTh1 (a + b)) := (a4_th1_inv _ _ (8 * P + 3) (a4_oddA_pos _ P (by omega))).congr
    (ellTh1_congr (eqv_symm (a4_pt_izp A B P)))
  let i2 : Inv4 (ellTh1 (a + -b)) := (a4_th1_inv _ _ (8 * P + 3) (a4_oddA_pos _ P (by omega))).congr
    (ellTh1_congr (eqv_symm (a4_pt_izm A B P)))
  ((((Inv4.th30.mul Inv4.th30).mul (i1.mul i2)).congr hT).neg.congr (a4_negneg _)).right

/-! ## The value `x = X(w)` and the inverse of `x² + 1` -/

/-- **`x = X((A + Bi)/p) = XN·XD⁻¹`**, for `¬(p ∣ A ∧ p ∣ B)` (in the reduced form of `a4_red_pos`). -/
def apXv4 (A B : Int) (P : Nat) (h : 1 ≤ (a4_apRed A (2 * P)).natAbs + (a4_apRed B (2 * P)).natAbs) : Cx :=
  ellXN (apz A B (2 * P)) * (a4_XD_inv A B (2 * P) h).v

theorem a4_val_of_inv {N D d : Cx} (hd : Eqv (D * d) c1) : Eqv N ((N * d) * D) :=
  eqv_trans (eqv_symm (eqv_trans (mul_respects (eqv_refl _) hd) (CE.eqv [N] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
    (fun v => by ceringE) (fun v => by ceringE)))) (CE.eqv [N, D, d] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) (fun v => by ceringE) (fun v => by ceringE))

/-- `XN(w) = x·XD(w)`. -/
theorem apXv4_spec (A B : Int) (P : Nat) (h : 1 ≤ (a4_apRed A (2 * P)).natAbs + (a4_apRed B (2 * P)).natAbs) :
    Eqv (ellXN (apz A B (2 * P))) (apXv4 A B P h * ellXD (apz A B (2 * P))) :=
  a4_val_of_inv (a4_XD_inv A B (2 * P) h).spec

theorem a4_xp_alg {N D d : Cx} (hd : Eqv (D * d) c1) :
    Eqv ((N * d) * (N * d) + c1) ((N + -(cI * D)) * (N + cI * D) * (d * d)) := by
  have h1 : Eqv c1 ((D * d) * (D * d)) := eqv_symm (eqv_trans (mul_respects hd hd) (one_mul_eqv _))
  refine eqv_trans (add_respects (eqv_refl _) h1) ?_
  exact CE.eqv [N, D, d] (e1 := .add (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2)))
      (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.mul (.add (.var 0) (.neg (.mul .ci (.var 1)))) (.add (.var 0) (.mul .ci (.var 1)))) (.mul (.var 2) (.var 2)))
    (fun v => by ceringE) (fun v => by ceringE)

/-- **An inverse of `x² + 1`** at `w = (A + Bi)/p`, `p` odd, `¬(p ∣ A ∧ p ∣ B)`. -/
def apXp_inv (A B : Int) (P : Nat) (h : 1 ≤ (a4_apRed A (2 * P)).natAbs + (a4_apRed B (2 * P)).natAbs) :
    Inv4 (apXv4 A B P h * apXv4 A B P h + c1) :=
  ((((a4_XNmiD_inv A B P).mul (a4_XNpiD_inv A B P)).mul ((a4_XD_inv A B (2 * P) h).flip.mul
    (a4_XD_inv A B (2 * P) h).flip))).congr (eqv_symm (a4_xp_alg (a4_XD_inv A B (2 * P) h).spec))

end Cx

end TDLean.Constructive
