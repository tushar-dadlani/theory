/-
  TDLean.Constructive.CxEllApart3 -- **C3-7, part 3: inverses of `XN`, `X − 1`, `X + 1` at `p`-torsion points,
  and the values `x = X(w)`, `1/x`, `1/(x² − 1)`** (docs/c3_scoping.md §4), choice-free.

  Throughout `p = 2P + 1` is odd and `w = (A + Bi)/p` (`Cx.apz A B (2P)`); the shifted points live in
  `(1/2p)ℤ[i]` (`Cx.apz · · (4P+1)`) and have an **odd** coordinate, so they are never lattice points.
  * **`θ₃` via `θ₁`** (`Cx.ap_th3_inv`): `πw = π(w − v₀) + iπ/2 + π/2` and `θ₃(x + π(1+τ)/2) = iE(x)θ₁(x)`; with
    `w − v₀ = ((2A − p) + (2B − p)i)/(2p)`, an inverse of `θ₃(πw)`, hence of `XN(w)` (`Cx.ap_XN_inv`), for
    every `A, B` (no hypothesis).
  * **`X − 1`** (`Cx.ap_XNmD_inv`): T1 at `b = π/2` with `X(½) = 1` gives
    `θ₃(0)²θ₁(π(w + ½))θ₁(π(w − ½)) = −XD(½)(XN(w) − XD(w))`; so `XN − XD` is invertible.
  * **`X + 1`** (`Cx.ap_XNpD_inv`): T1 at `b = iπ/2` with `X(i/2) = −1` (ID2) gives
    `θ₃(0)²θ₁(π(w + i/2))θ₁(π(w − i/2)) = −XD(i/2)(XN(w) + XD(w))`.
  * **Values** (`Cx.apXv`): for `¬(p ∣ A ∧ p ∣ B)`, `x = XN(w)·XD(w)⁻¹` with `XN(w) = x·XD(w)`
    (`Cx.apXv_spec`), an inverse of `x` (`Cx.apXv_inv`) and of `x² − 1` (`Cx.apXm_inv`).
  * **Symmetries of the values**: `X(iw) = −X(w)` (`Cx.apXv_mulI`, from the unconditional ID2) and
    `L`-periodicity `X(w + m + ni) = X(w)` (`Cx.apXv_lat`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllApart2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

local notation "c0" => ofR (R.ofQ 0)
local notation "c1" => ofR (R.ofQ 1)

/-! ## Points with an odd coordinate over `2p` -/

theorem ap_odd_ndvd {A : Int} (P : Nat) (hA : A % 2 = 1) (h : (((4 * P + 1 : Nat) : Int) + 1) ∣ A) : False := by
  obtain ⟨k, hk⟩ := h
  have e : A = 2 * ((2 * (P : Int) + 1) * k) := by rw [hk]; push_cast; iring
  generalize (2 * (P : Int) + 1) * k = X at e
  omega

/-- A point of `(1/2p)ℤ[i]` with an odd real coordinate is off the lattice. -/
theorem ap_oddA_pos {A : Int} (B : Int) (P : Nat) (hA : A % 2 = 1) :
    1 ≤ (apRed A (4 * P + 1)).natAbs + (apRed B (4 * P + 1)).natAbs :=
  ap_red_pos fun h => ap_odd_ndvd P hA h.1

/-- A point of `(1/2p)ℤ[i]` with an odd imaginary coordinate is off the lattice. -/
theorem ap_oddB_pos (A : Int) {B : Int} (P : Nat) (hB : B % 2 = 1) :
    1 ≤ (apRed A (4 * P + 1)).natAbs + (apRed B (4 * P + 1)).natAbs :=
  ap_red_pos fun h => ap_odd_ndvd P hB h.2

/-! ## `θ₃` and `XN` -/

/-- `πw = π(w − v₀) + iπ/2 + π/2`. -/
theorem ap_pt_v0 (A B : Int) (P : Nat) : Eqv (ofR R.pi * apz A B (2 * P))
    ((ofR R.pi * apz (2 * A - (2 * (P : Int) + 1)) (2 * B - (2 * (P : Int) + 1)) (4 * P + 1) + ellHI) + ellHR) := by
  refine eqv_trans (mul_respects elx2_pi (eqv_refl _)) (eqv_trans ?_ (add_respects (add_respects
    (mul_respects (eqv_symm elx2_pi) (eqv_refl _)) (eqv_refl _)) (eqv_refl _)))
  exact CE.eqv [ofR R.piHalf]
    (e1 := .mul (.add (.var 0) (.var 0)) (.add (.const (apq A (2 * P))) (.mul .ci (.const (apq B (2 * P))))))
    (e2 := .add (.add (.mul (.add (.var 0) (.var 0)) (.add (.const (apq (2 * A - (2 * (P : Int) + 1)) (4 * P + 1)))
      (.mul .ci (.const (apq (2 * B - (2 * (P : Int) + 1)) (4 * P + 1)))))) (.mul .ci (.var 0))) (.var 0))
    (fun v => by ceringE) (fun v => by ceringE)

/-- **An inverse of `θ₃(π(A + Bi)/p)`**, `p` odd. -/
def ap_th3_inv (A B : Int) (P : Nat) : CInv (ellTh3 (ofR R.pi * apz A B (2 * P))) :=
  ((CInv.ofI.mul ((CInv.ellE _).mul (ap_th1_inv _ _ (4 * P + 1) (ap_oddA_pos _ P (by omega))))).congr
    (eqv_symm (ellTh3_hRI _))).congr (ellTh3_congr (eqv_symm (ap_pt_v0 A B P)))

/-- **An inverse of `XN((A + Bi)/p)`**, `p` odd. -/
def ap_XN_inv (A B : Int) (P : Nat) : CInv (ellXN (apz A B (2 * P))) :=
  (ap_th3_inv A B P).mul (ap_th3_inv A B P)

/-! ## `X − 1` and `X + 1` -/

theorem ap_pt_hp (A B : Int) (P : Nat) : Eqv (ofR R.pi * apz A B (2 * P) + ofR R.pi * ellHalf)
    (ofR R.pi * apz (2 * A + (2 * (P : Int) + 1)) (2 * B) (4 * P + 1)) := by
  unfold ellHalf
  exact CE.eqv [ofR R.pi]
    (e1 := .add (.mul (.var 0) (.add (.const (apq A (2 * P))) (.mul .ci (.const (apq B (2 * P)))))) (.mul (.var 0) (.const (invSucc 1))))
    (e2 := .mul (.var 0) (.add (.const (apq (2 * A + (2 * (P : Int) + 1)) (4 * P + 1))) (.mul .ci (.const (apq (2 * B) (4 * P + 1))))))
    (fun v => by ceringE) (fun v => by ceringE)

theorem ap_pt_hm (A B : Int) (P : Nat) : Eqv (ofR R.pi * apz A B (2 * P) + -(ofR R.pi * ellHalf))
    (ofR R.pi * apz (2 * A - (2 * (P : Int) + 1)) (2 * B) (4 * P + 1)) := by
  unfold ellHalf
  exact CE.eqv [ofR R.pi]
    (e1 := .add (.mul (.var 0) (.add (.const (apq A (2 * P))) (.mul .ci (.const (apq B (2 * P)))))) (.neg (.mul (.var 0) (.const (invSucc 1)))))
    (e2 := .mul (.var 0) (.add (.const (apq (2 * A - (2 * (P : Int) + 1)) (4 * P + 1))) (.mul .ci (.const (apq (2 * B) (4 * P + 1))))))
    (fun v => by ceringE) (fun v => by ceringE)

theorem ap_pt_ip (A B : Int) (P : Nat) : Eqv (ofR R.pi * apz A B (2 * P) + ofR R.pi * (cI * ellHalf))
    (ofR R.pi * apz (2 * A) (2 * B + (2 * (P : Int) + 1)) (4 * P + 1)) := by
  unfold ellHalf
  exact CE.eqv [ofR R.pi]
    (e1 := .add (.mul (.var 0) (.add (.const (apq A (2 * P))) (.mul .ci (.const (apq B (2 * P)))))) (.mul (.var 0) (.mul .ci (.const (invSucc 1)))))
    (e2 := .mul (.var 0) (.add (.const (apq (2 * A) (4 * P + 1))) (.mul .ci (.const (apq (2 * B + (2 * (P : Int) + 1)) (4 * P + 1))))))
    (fun v => by ceringE) (fun v => by ceringE)

theorem ap_pt_im (A B : Int) (P : Nat) : Eqv (ofR R.pi * apz A B (2 * P) + -(ofR R.pi * (cI * ellHalf)))
    (ofR R.pi * apz (2 * A) (2 * B - (2 * (P : Int) + 1)) (4 * P + 1)) := by
  unfold ellHalf
  exact CE.eqv [ofR R.pi]
    (e1 := .add (.mul (.var 0) (.add (.const (apq A (2 * P))) (.mul .ci (.const (apq B (2 * P)))))) (.neg (.mul (.var 0) (.mul .ci (.const (invSucc 1))))))
    (e2 := .mul (.var 0) (.add (.const (apq (2 * A) (4 * P + 1))) (.mul .ci (.const (apq (2 * B - (2 * (P : Int) + 1)) (4 * P + 1))))))
    (fun v => by ceringE) (fun v => by ceringE)

/-- `θ₃(0)` is invertible. -/
def CInv.th30 : CInv (ellTh3 c0) := CInv.ofApart dth3_ap

theorem ap_T1_alg (D N d n : Cx) (h : Eqv n (-d)) :
    Eqv (D * n + -(N * d)) (-(d * (N + D))) :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) h) (eqv_refl _))
    (CE.eqv [D, N, d] (e1 := .add (.mul (.var 0) (.neg (.var 2))) (.neg (.mul (.var 1) (.var 2))))
      (e2 := .neg (.mul (.var 2) (.add (.var 1) (.var 0)))) (fun v => by ceringE) (fun v => by ceringE))

theorem ap_T1_alg' (D N d n : Cx) (h : Eqv n d) :
    Eqv (D * n + -(N * d)) (-(d * (N + -D))) :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) h) (eqv_refl _))
    (CE.eqv [D, N, d] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
      (e2 := .neg (.mul (.var 2) (.add (.var 1) (.neg (.var 0))))) (fun v => by ceringE) (fun v => by ceringE))

/-- **An inverse of `XN − XD`** at `(A + Bi)/p` (`X ≠ 1`). -/
def ap_XNmD_inv (A B : Int) (P : Nat) : CInv (ellXN (apz A B (2 * P)) + -ellXD (apz A B (2 * P))) :=
  let a := ofR R.pi * apz A B (2 * P)
  let b := ofR R.pi * ellHalf
  have hT : Eqv (ellTh3 c0 * ellTh3 c0 * (ellTh1 (a + b) * ellTh1 (a + -b)))
      (-(ellXD ellHalf * (ellXN (apz A B (2 * P)) + -ellXD (apz A B (2 * P))))) :=
    eqv_trans (ell_T1 a b) (ap_T1_alg' _ _ _ _ ellX_half)
  let i1 : CInv (ellTh1 (a + b)) := (ap_th1_inv _ _ (4 * P + 1) (ap_oddA_pos _ P (by omega))).congr
    (ellTh1_congr (eqv_symm (ap_pt_hp A B P)))
  let i2 : CInv (ellTh1 (a + -b)) := (ap_th1_inv _ _ (4 * P + 1) (ap_oddA_pos _ P (by omega))).congr
    (ellTh1_congr (eqv_symm (ap_pt_hm A B P)))
  ((((CInv.th30.mul CInv.th30).mul (i1.mul i2)).congr hT).neg.congr (ap_negneg _)).right

theorem ap_ihalf_val : Eqv (ellXN (cI * ellHalf)) (-ellXD (cI * ellHalf)) := by
  obtain ⟨G, hN, hD⟩ := ellX_ID2_uncond ellHalf
  refine eqv_trans hN (eqv_trans (mul_respects (eqv_refl _) ellX_half) ?_)
  refine eqv_trans ?_ (neg_respects (eqv_symm hD))
  exact CE.eqv [G, ellXD ellHalf] (e1 := .mul (.var 0) (.var 1)) (e2 := .neg (.neg (.mul (.var 0) (.var 1))))
    (fun v => by ceringE) (fun v => by ceringE)

/-- **An inverse of `XN + XD`** at `(A + Bi)/p` (`X ≠ −1`). -/
def ap_XNpD_inv (A B : Int) (P : Nat) : CInv (ellXN (apz A B (2 * P)) + ellXD (apz A B (2 * P))) :=
  let a := ofR R.pi * apz A B (2 * P)
  let b := ofR R.pi * (cI * ellHalf)
  have hT : Eqv (ellTh3 c0 * ellTh3 c0 * (ellTh1 (a + b) * ellTh1 (a + -b)))
      (-(ellXD (cI * ellHalf) * (ellXN (apz A B (2 * P)) + ellXD (apz A B (2 * P))))) :=
    eqv_trans (ell_T1 a b) (ap_T1_alg _ _ _ _ ap_ihalf_val)
  let i1 : CInv (ellTh1 (a + b)) := (ap_th1_inv _ _ (4 * P + 1) (ap_oddB_pos _ P (by omega))).congr
    (ellTh1_congr (eqv_symm (ap_pt_ip A B P)))
  let i2 : CInv (ellTh1 (a + -b)) := (ap_th1_inv _ _ (4 * P + 1) (ap_oddB_pos _ P (by omega))).congr
    (ellTh1_congr (eqv_symm (ap_pt_im A B P)))
  ((((CInv.th30.mul CInv.th30).mul (i1.mul i2)).congr hT).neg.congr (ap_negneg _)).right

/-! ## The values `x = X(w)`, `1/x`, `1/(x² − 1)` -/

/-- **`x = X((A + Bi)/p) = XN·XD⁻¹`**, for `¬(p ∣ A ∧ p ∣ B)`. -/
def apXv (A B : Int) (P : Nat) (h : 1 ≤ (apRed A (2 * P)).natAbs + (apRed B (2 * P)).natAbs) : Cx :=
  ellXN (apz A B (2 * P)) * (ap_XD_inv A B (2 * P) h).v

theorem ap_val_of_inv {N D d : Cx} (hd : Eqv (D * d) c1) : Eqv N ((N * d) * D) :=
  eqv_trans (eqv_symm (eqv_trans (mul_respects (eqv_refl _) hd) (CE.eqv [N] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
    (fun v => by ceringE) (fun v => by ceringE)))) (CE.eqv [N, D, d] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) (fun v => by ceringE) (fun v => by ceringE))

/-- `XN(w) = x·XD(w)`. -/
theorem apXv_spec (A B : Int) (P : Nat) (h : 1 ≤ (apRed A (2 * P)).natAbs + (apRed B (2 * P)).natAbs) :
    Eqv (ellXN (apz A B (2 * P))) (apXv A B P h * ellXD (apz A B (2 * P))) :=
  ap_val_of_inv (ap_XD_inv A B (2 * P) h).spec

/-- The inverse of an inverse. -/
def CInv.flip {z : Cx} (a : CInv z) : CInv a.v := ⟨z, eqv_trans (mul_comm _ _) a.spec⟩

/-- **An inverse of `x`.** -/
def apXv_inv (A B : Int) (P : Nat) (h : 1 ≤ (apRed A (2 * P)).natAbs + (apRed B (2 * P)).natAbs) :
    CInv (apXv A B P h) :=
  (ap_XN_inv A B P).mul (ap_XD_inv A B (2 * P) h).flip

theorem ap_xm_alg {N D d : Cx} (hd : Eqv (D * d) c1) :
    Eqv ((N * d) * (N * d) + -c1) ((N + -D) * (N + D) * (d * d)) := by
  have h1 : Eqv c1 ((D * d) * (D * d)) := eqv_symm (eqv_trans (mul_respects hd hd) (one_mul_eqv _))
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects h1)) ?_
  exact CE.eqv [N, D, d] (e1 := .add (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2)))
      (.neg (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2)))))
    (e2 := .mul (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.var 1))) (.mul (.var 2) (.var 2)))
    (fun v => by ceringE) (fun v => by ceringE)

/-- **An inverse of `x² − 1`.** -/
def apXm_inv (A B : Int) (P : Nat) (h : 1 ≤ (apRed A (2 * P)).natAbs + (apRed B (2 * P)).natAbs) :
    CInv (apXv A B P h * apXv A B P h + -c1) :=
  ((((ap_XNmD_inv A B P).mul (ap_XNpD_inv A B P)).mul ((ap_XD_inv A B (2 * P) h).flip.mul
    (ap_XD_inv A B (2 * P) h).flip))).congr (eqv_symm (ap_xm_alg (ap_XD_inv A B (2 * P) h).spec))

/-! ## Symmetries of the values -/

/-- Values are determined by projective equality. -/
theorem ap_val_eq {z w x y d : Cx} (hX : ellXEq z w) (hy : Eqv (ellXN w) (y * ellXD w))
    (hx : Eqv (ellXN z) (x * ellXD z)) (hd : Eqv (ellXD z * d) c1) : Eqv x y := by
  obtain ⟨μ, ν, _, hN, hD⟩ := hX
  refine elxd_canc ?_ hd
  exact eqv_trans (eqv_symm hx) (eqv_trans hN (eqv_trans (mul_respects (eqv_refl _) hy)
    (eqv_trans (elxd_p1 _ _ _) (mul_respects (eqv_refl _) (eqv_symm hD)))))

theorem ap_z_lat (A B : Int) (N : Nat) (m n : Int) :
    Eqv (apz (A + m * ((N : Int) + 1)) (B + n * ((N : Int) + 1)) N) (apz A B N + (ofZ m + cI * ofZ n)) :=
  CE.eqv [] (e1 := .add (.const (apq (A + m * ((N : Int) + 1)) N)) (.mul .ci (.const (apq (B + n * ((N : Int) + 1)) N))))
    (e2 := .add (.add (.const (apq A N)) (.mul .ci (.const (apq B N)))) (.add (.const (ofInt m)) (.mul .ci (.const (ofInt n)))))
    (fun v => by cering0) (fun v => by cering0)

theorem ap_z_mulI (A B : Int) (N : Nat) : Eqv (cI * apz A B N) (apz (-B) A N) :=
  CE.eqv [] (e1 := .mul .ci (.add (.const (apq A N)) (.mul .ci (.const (apq B N)))))
    (e2 := .add (.const (apq (-B) N)) (.mul .ci (.const (apq A N))))
    (fun v => by cering0) (fun v => by cering0)

/-- **`L`-periodicity of the values**: `X(w + m + ni) = X(w)`. -/
theorem apXv_lat (A B : Int) (P : Nat) (m n : Int)
    (h : 1 ≤ (apRed A (2 * P)).natAbs + (apRed B (2 * P)).natAbs)
    (h' : 1 ≤ (apRed (A + m * (((2 * P : Nat) : Int) + 1)) (2 * P)).natAbs +
      (apRed (B + n * (((2 * P : Nat) : Int) + 1)) (2 * P)).natAbs) :
    Eqv (apXv (A + m * (((2 * P : Nat) : Int) + 1)) (B + n * (((2 * P : Nat) : Int) + 1)) P h') (apXv A B P h) :=
  ap_val_eq (ellXEq_trans (ellXEq_of_eqv (ap_z_lat A B (2 * P) m n)) (ellXEq_lat _ m n)) (apXv_spec A B P h)
    (apXv_spec _ _ P h') (ap_XD_inv _ _ (2 * P) h').spec

/-- **`X(iw) = −X(w)`** for the values (ID2). -/
theorem apXv_mulI (A B : Int) (P : Nat)
    (h : 1 ≤ (apRed A (2 * P)).natAbs + (apRed B (2 * P)).natAbs)
    (h' : 1 ≤ (apRed (-B) (2 * P)).natAbs + (apRed A (2 * P)).natAbs) :
    Eqv (apXv (-B) A P h') (-apXv A B P h) := by
  have e := ap_z_mulI A B (2 * P)
  refine ellX_ID2v_uncond (apXv_spec A B P h) ?_ (d := (ap_XD_inv _ _ (2 * P) h').v) ?_
  · exact eqv_trans (ellXN_congr e) (eqv_trans (apXv_spec _ _ P h') (mul_respects (eqv_refl _) (ellXD_congr (eqv_symm e))))
  · exact eqv_trans (mul_respects (ellXD_congr e) (eqv_refl _)) (ap_XD_inv _ _ (2 * P) h').spec

end Cx

end TDLean.Constructive
