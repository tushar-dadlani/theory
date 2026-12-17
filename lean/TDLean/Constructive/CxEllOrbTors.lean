/-
  TDLean.Constructive.CxEllOrbTors -- **C3-7 remainder, part 3: C5's (ORB) at `p`-torsion points with every
  apartness hypothesis discharged** (docs/c3_scoping.md §3–§4), choice-free.

  For `p = 2P + 1` and `w = (A + Bi)/p` with `¬(p ∣ A ∧ p ∣ B)`:
  * **Lattice rates** (`Cx.la_zp`, `Cx.la_zm`, `Cx.la_zpi`, `Cx.la_zmi`): `z₂ ± w`, `z₂ ± iw` have imaginary
    parts `(odd)/(4p)`, so they keep distance `≥ 1/(4p)` from `ℤ[i]` (`Cx.a4_strip`, the strip criterion
    `la_strip` of `CxEllLinkF` at a single height).
  * **`Cx.ell_ORB_tors`**: `ell_ORB` (`CxEllID4b`) with `x = X(w)` (`apXv4`), the inverses of `XD(v₀)`,
    `XD(½)`, `h`, `XD(z₂)`, `XD(w)`, `XD(iw)` and of `x² + 1` all supplied (`CxEllHInv`, `CxEllApart4`):
      `ORB·(1+i)h⁻¹/2 = 2·((1+i)(x² − 1)·(x² + 1)⁻¹)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllApart4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.style.show false

namespace Cx

local notation "c0" => ofR (R.ofQ 0)
local notation "c1" => ofR (R.ofQ 1)
local notation "c2" => ofR (R.ofQ 2)

/-! ## A single height `c/(N+1)`, `c` odd, `N + 1` even, avoids the lattice -/

theorem a4_strip_l {c b : Int} {N : Nat} (hX : 1 ≤ c + b * ((N : Int) + 1)) :
    Q.Le (invSucc N) (apq c N + ofInt b) := by
  show (1 : Int) * (((N + 1) * 1 : Nat) : Int) ≤ (c * ((1 : Nat) : Int) + b * ((N + 1 : Nat) : Int)) * ((N + 1 : Nat) : Int)
  have e : (c * ((1 : Nat) : Int) + b * ((N + 1 : Nat) : Int)) * ((N + 1 : Nat) : Int) - (1 : Int) * (((N + 1) * 1 : Nat) : Int)
      = (c + b * ((N : Int) + 1) - 1) * ((N : Int) + 1) := by push_cast; iring
  exact Int.sub_nonneg.mp (by rw [e]; exact Int.mul_nonneg (by omega) (by omega))

theorem a4_strip_r {c b : Int} {N : Nat} (hX : c + b * ((N : Int) + 1) ≤ -1) :
    Q.Le (apq c N + ofInt b) (-invSucc N) := by
  show (c * ((1 : Nat) : Int) + b * ((N + 1 : Nat) : Int)) * ((N + 1 : Nat) : Int) ≤ (-1 : Int) * (((N + 1) * 1 : Nat) : Int)
  have e : (-1 : Int) * (((N + 1) * 1 : Nat) : Int) - (c * ((1 : Nat) : Int) + b * ((N + 1 : Nat) : Int)) * ((N + 1 : Nat) : Int)
      = (-1 - (c + b * ((N : Int) + 1))) * ((N : Int) + 1) := by push_cast; iring
  exact Int.sub_nonneg.mp (by rw [e]; exact Int.mul_nonneg (by omega) (by omega))

theorem a4_odd_ne {c b : Int} {M : Nat} (hc : c % 2 = 1) (h : ¬ 1 ≤ c + b * (2 * (M : Int))) :
    c + b * (2 * (M : Int)) ≤ -1 := by
  have e : b * (2 * (M : Int)) = 2 * (b * (M : Int)) := by iring
  rw [e] at h ⊢
  generalize b * (M : Int) = Y at h ⊢
  omega

/-- **The height `c/(N+1)` avoids the lattice with rate `N`** when `c` is odd and `N + 1 = 2M`. -/
theorem a4_strip (c : Int) (N M : Nat) (hN : (N : Int) + 1 = 2 * (M : Int)) (hc : c % 2 = 1) :
    StripOK N (apq c N) (apq c N) := fun b =>
  if h : 1 ≤ c + b * ((N : Int) + 1) then Or.inl (a4_strip_l h)
  else Or.inr (a4_strip_r (by rw [hN] at h ⊢; exact a4_odd_ne hc h))

theorem a4_la {z : Cx} (c : Int) (N M : Nat) (hN : (N : Int) + 1 = 2 * (M : Int)) (hc : c % 2 = 1)
    (e : R.Eqv z.im (R.ofQ (apq c N))) : LA N z :=
  la_strip (a4_strip c N M hN hc) (R.le_of_eqv (R.eqv_symm e)) (R.le_of_eqv e)

theorem a4_hN (P : Nat) : ((8 * P + 3 : Nat) : Int) + 1 = 2 * ((4 * P + 2 : Nat) : Int) := by push_cast; iring

/-! ## The four lattice rates -/

theorem a4_im_zp (A B : Int) (P : Nat) :
    R.Eqv (ellZ2 + apz A B (2 * P)).im (R.ofQ (apq (4 * B - (2 * (P : Int) + 1)) (8 * P + 3))) := by
  unfold ellZ2
  exact RE.eqv [] (e1 := .add (.add (.const 0) (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const (invSucc 3))))))
      (.add (.const 0) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const (apq B (2 * P)))))))
    (e2 := .const (apq (4 * B - (2 * (P : Int) + 1)) (8 * P + 3))) fun v => by qrell

theorem a4_im_zm (A B : Int) (P : Nat) :
    R.Eqv (ellZ2 + -apz A B (2 * P)).im (R.ofQ (apq (-4 * B - (2 * (P : Int) + 1)) (8 * P + 3))) := by
  unfold ellZ2
  exact RE.eqv [] (e1 := .add (.add (.const 0) (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const (invSucc 3))))))
      (.neg (.add (.const 0) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const (apq B (2 * P))))))))
    (e2 := .const (apq (-4 * B - (2 * (P : Int) + 1)) (8 * P + 3))) fun v => by qrell

/-- `z₂ + w` is off the lattice, with rate `8P + 3` (distance `≥ 1/(4p)`). -/
theorem la_zp (A B : Int) (P : Nat) : LA (8 * P + 3) (ellZ2 + apz A B (2 * P)) :=
  a4_la _ _ _ (a4_hN P) (by omega) (a4_im_zp A B P)

/-- `z₂ − w` is off the lattice. -/
theorem la_zm (A B : Int) (P : Nat) : LA (8 * P + 3) (ellZ2 + -apz A B (2 * P)) :=
  a4_la _ _ _ (a4_hN P) (by omega) (a4_im_zm A B P)

theorem a4_z_mulI (A B : Int) (N : Nat) : Eqv (apz (-B) A N) (cI * apz A B N) :=
  CE.eqv [] (e1 := .add (.const (apq (-B) N)) (.mul .ci (.const (apq A N))))
    (e2 := .mul .ci (.add (.const (apq A N)) (.mul .ci (.const (apq B N)))))
    (fun v => by cering0) (fun v => by cering0)

/-- `z₂ + iw` is off the lattice. -/
theorem la_zpi (A B : Int) (P : Nat) : LA (8 * P + 3) (ellZ2 + cI * apz A B (2 * P)) :=
  la_resp (la_zp (-B) A P) (add_respects (eqv_refl _) (a4_z_mulI A B (2 * P)))

/-- `z₂ − iw` is off the lattice. -/
theorem la_zmi (A B : Int) (P : Nat) : LA (8 * P + 3) (ellZ2 + -(cI * apz A B (2 * P))) :=
  la_resp (la_zm (-B) A P) (add_respects (eqv_refl _) (neg_respects (a4_z_mulI A B (2 * P))))

/-! ## (ORB) at torsion points -/

theorem a4_hab_mulI {P : Nat} {A B : Int} (hab : ¬ ((((2 * P : Nat) : Int) + 1) ∣ A ∧ (((2 * P : Nat) : Int) + 1) ∣ B)) :
    ¬ ((((2 * P : Nat) : Int) + 1) ∣ -B ∧ (((2 * P : Nat) : Int) + 1) ∣ A) :=
  fun h => hab ⟨h.2, Int.dvd_neg.mp h.1⟩

/-- An inverse of `XD(iw)`. -/
def a4_XDi_inv (A B : Int) (P : Nat) (hab : ¬ ((((2 * P : Nat) : Int) + 1) ∣ A ∧ (((2 * P : Nat) : Int) + 1) ∣ B)) :
    Inv4 (ellXD (cI * apz A B (2 * P))) :=
  (a4_XD_inv (-B) A (2 * P) (a4_red_pos (a4_hab_mulI hab))).congr (ellXD_congr (a4_z_mulI A B (2 * P)))

/-- **C5's (ORB) at a `p`-torsion point, unconditionally**: for `p = 2P + 1`, `w = (A + Bi)/p`,
`¬(p ∣ A ∧ p ∣ B)`, `x = X(w)`, with `ϖ⁻¹ = (1+i)h⁻¹/2` and `s = (x² + 1)⁻¹` constructed,
`(H(z₂+w) + H(z₂−w) + H(z₂+iw) + H(z₂−iw))·ϖ⁻¹ = 2·((1+i)(x² − 1)·s)`. -/
theorem ell_ORB_tors (A B : Int) (P : Nat)
    (hab : ¬ ((((2 * P : Nat) : Int) + 1) ∣ A ∧ (((2 * P : Nat) : Int) + 1) ∣ B)) :
    Eqv ((Hs (8 * P + 3) (ellZ2 + apz A B (2 * P)) (la_zp A B P) + Hs (8 * P + 3) (ellZ2 + -apz A B (2 * P)) (la_zm A B P) +
        (Hs (8 * P + 3) (ellZ2 + cI * apz A B (2 * P)) (la_zpi A B P) +
          Hs (8 * P + 3) (ellZ2 + -(cI * apz A B (2 * P))) (la_zmi A B P))) *
        ((c1 + cI) * id4h_inv.v * ofR (R.ofQ (invSucc 1))))
      (c2 * ((c1 + cI) * (apXv4 A B P (a4_red_pos hab) * apXv4 A B P (a4_red_pos hab) + -c1) *
        (apXp_inv A B P (a4_red_pos hab)).v)) :=
  ell_ORB (apz A B (2 * P)) (la_zp A B P) (la_zm A B P) (la_zpi A B P) (la_zmi A B P)
    (apXv4_spec A B P (a4_red_pos hab)) a4_XDv0.spec a4_XDh.spec id4h_inv.spec a4_XDz2.spec
    (a4_XD_inv A B (2 * P) (a4_red_pos hab)).spec (a4_XDi_inv A B P hab).spec (apXp_inv A B P (a4_red_pos hab)).spec

/-- **ID4 at a `p`-torsion point, unconditionally**: `ORB·(x² + 1) = 4h·(x² − 1)`. -/
theorem ell_ID4_tors (A B : Int) (P : Nat)
    (hab : ¬ ((((2 * P : Nat) : Int) + 1) ∣ A ∧ (((2 * P : Nat) : Int) + 1) ∣ B)) :
    Eqv ((Hs (8 * P + 3) (ellZ2 + apz A B (2 * P)) (la_zp A B P) + Hs (8 * P + 3) (ellZ2 + -apz A B (2 * P)) (la_zm A B P) +
        (Hs (8 * P + 3) (ellZ2 + cI * apz A B (2 * P)) (la_zpi A B P) +
          Hs (8 * P + 3) (ellZ2 + -(cI * apz A B (2 * P))) (la_zmi A B P))) *
        (apXv4 A B P (a4_red_pos hab) * apXv4 A B P (a4_red_pos hab) + c1))
      (ofR (R.ofQ 4) * id4h * (apXv4 A B P (a4_red_pos hab) * apXv4 A B P (a4_red_pos hab) + -c1)) :=
  ell_ID4 (apz A B (2 * P)) (la_zp A B P) (la_zm A B P) (la_zpi A B P) (la_zmi A B P)
    (apXv4_spec A B P (a4_red_pos hab)) a4_XDv0.spec a4_XDh.spec id4h_inv.spec a4_XDz2.spec
    (a4_XD_inv A B (2 * P) (a4_red_pos hab)).spec (a4_XDi_inv A B P hab).spec

end Cx

end TDLean.Constructive
