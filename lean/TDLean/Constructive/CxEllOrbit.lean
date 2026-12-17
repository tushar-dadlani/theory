/-
  TDLean.Constructive.CxEllOrbit -- **C3-7, part 4: the doubling orbit of `X` at a `p`-torsion point with all
  its inverses** (the Cx-level `InvOrbit`, docs/c3_scoping.md §3–§4), choice-free.

  `p = 2P + 1` odd, `w = (a + bi)/p` with `¬(p ∣ a ∧ p ∣ b)`, and `k ≥ 1` with `2^k = ±1 + pt`.
  * **`Cx.CxInvOrbit`**: the fields of `InvOrbit` (`LemniscateIntegralMu4`) over `Cx`, with `Eqv` for `=`:
    `xs`, `k ≥ 1`, `step` (`x_{j+1}·4x_j(x_j² − 1) = (x_j² + 1)²`), `per` (`x_k = x_0`), and inverses
    `xinv`, `minv` of `x_j`, `x_j² − 1`.
  * **`Cx.apOrbit`**: `x_j = X(2^j w)` (`Cx.apXv` at `(2^j a + 2^j b i)/p`; `p ∤ (2^j a, 2^j b)` as `p` is odd,
    `Cx.ap_dvd_pow`), `step` from the strong duplication law (`Cx.ellX_step_v`), `per` from projective
    `L`-periodicity and evenness (`2^k w = ±w + t(a + bi)`), the inverses from `CxEllApart3`.
  * **`Cx.apOrbit_xs0`**: `x_0 = X(w)`; **`Cx.apOrbit_mulI`**: the orbit of `iw = (−b + ai)/p` starts at
    `−x_0` (ID2), the Cx form of `hXσ` for the CM action by `i`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllApart3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

local notation "c1" => ofR (R.ofQ 1)

/-- **The Cx-level `InvOrbit`**: the data of `TDLean.Millennium.InvOrbit` over `Cx`, with `Eqv` for `=`. -/
structure CxInvOrbit where
  xs : Nat → Cx
  k : Nat
  hk : 1 ≤ k
  step : ∀ j, Eqv (xs (j + 1) * (ofZ 4 * xs j * (xs j * xs j + -c1))) ((xs j * xs j + c1) * (xs j * xs j + c1))
  per : Eqv (xs k) (xs 0)
  xinv : Nat → Cx
  minv : Nat → Cx
  hx : ∀ j, Eqv (xs j * xinv j) c1
  hm : ∀ j, Eqv ((xs j * xs j + -c1) * minv j) c1

/-! ## `p ∤ 2^j(a, b)` -/

theorem ap_dvd_two {P : Nat} {c : Int} (h : (((2 * P : Nat) : Int) + 1) ∣ 2 * c) : (((2 * P : Nat) : Int) + 1) ∣ c := by
  obtain ⟨k, hk⟩ := h
  refine ⟨c - (P : Int) * k, ?_⟩
  push_cast at hk ⊢
  ilinear_combination (-(P : Int)) * hk

theorem ap_dvd_pow {P : Nat} : ∀ (j : Nat) (c : Int), (((2 * P : Nat) : Int) + 1) ∣ 2 ^ j * c →
    (((2 * P : Nat) : Int) + 1) ∣ c
  | 0, c, h => by rw [pow_zero, Int.one_mul] at h; exact h
  | j + 1, c, h => ap_dvd_two (ap_dvd_pow j (2 * c) (by rw [show (2 : Int) ^ j * (2 * c) = 2 ^ (j + 1) * c by iring]; exact h))

theorem ap_orb_pos {P : Nat} {a b : Int} (hab : ¬ ((((2 * P : Nat) : Int) + 1) ∣ a ∧ (((2 * P : Nat) : Int) + 1) ∣ b))
    (j : Nat) : 1 ≤ (apRed (2 ^ j * a) (2 * P)).natAbs + (apRed (2 ^ j * b) (2 * P)).natAbs :=
  ap_red_pos fun h => hab ⟨ap_dvd_pow j a h.1, ap_dvd_pow j b h.2⟩

/-! ## Point identities -/

theorem ap_z_dbl (A B : Int) (N : Nat) : Eqv (apz A B N + apz A B N) (apz (2 * A) (2 * B) N) :=
  CE.eqv [] (e1 := .add (.add (.const (apq A N)) (.mul .ci (.const (apq B N)))) (.add (.const (apq A N)) (.mul .ci (.const (apq B N)))))
    (e2 := .add (.const (apq (2 * A) N)) (.mul .ci (.const (apq (2 * B) N)))) (fun v => by cering0) (fun v => by cering0)

theorem ap_z_neg (A B : Int) (N : Nat) : Eqv (apz (-A) (-B) N) (-apz A B N) :=
  CE.eqv [] (e1 := .add (.const (apq (-A) N)) (.mul .ci (.const (apq (-B) N))))
    (e2 := .neg (.add (.const (apq A N)) (.mul .ci (.const (apq B N))))) (fun v => by cering0) (fun v => by cering0)

theorem ap_z_idx {A A' B B' : Int} (N : Nat) (hA : A = A') (hB : B = B') : Eqv (apz A B N) (apz A' B' N) := by
  subst hA; subst hB; exact eqv_refl _

/-- **Orbit closure** `X(2^k w) = X(w)` projectively, from `2^k = ±1 + pt`. -/
theorem ap_orb_close {P : Nat} (a b : Int) (k : Nat) (t : Int)
    (h2k : (2 : Int) ^ k = 1 + (((2 * P : Nat) : Int) + 1) * t ∨ (2 : Int) ^ k = -1 + (((2 * P : Nat) : Int) + 1) * t) :
    ellXEq (apz (2 ^ k * a) (2 ^ k * b) (2 * P)) (apz a b (2 * P)) := by
  rcases h2k with h | h
  · refine ellXEq_trans (ellXEq_of_eqv (eqv_trans (ap_z_idx (2 * P) (A' := a + (t * a) * (((2 * P : Nat) : Int) + 1))
      (B' := b + (t * b) * (((2 * P : Nat) : Int) + 1)) (by rw [h]; iring) (by rw [h]; iring)) (ap_z_lat a b (2 * P) _ _)))
      (ellXEq_lat _ _ _)
  · refine ellXEq_trans (ellXEq_of_eqv (eqv_trans (ap_z_idx (2 * P) (A' := -a + (t * a) * (((2 * P : Nat) : Int) + 1))
      (B' := -b + (t * b) * (((2 * P : Nat) : Int) + 1)) (by rw [h]; iring) (by rw [h]; iring)) (ap_z_lat (-a) (-b) (2 * P) _ _)))
      (ellXEq_trans (ellXEq_lat _ _ _) (ellXEq_trans (ellXEq_of_eqv (ap_z_neg a b (2 * P))) (ellXEq_neg _)))

/-! ## The orbit -/

/-- `x_j = X(2^j w)`. -/
abbrev apOx (P : Nat) (a b : Int) (hab : ¬ ((((2 * P : Nat) : Int) + 1) ∣ a ∧ (((2 * P : Nat) : Int) + 1) ∣ b))
    (j : Nat) : Cx :=
  apXv (2 ^ j * a) (2 ^ j * b) P (ap_orb_pos hab j)

theorem apOx_step (P : Nat) (a b : Int) (hab : ¬ ((((2 * P : Nat) : Int) + 1) ∣ a ∧ (((2 * P : Nat) : Int) + 1) ∣ b))
    (j : Nat) :
    Eqv (apOx P a b hab (j + 1) * (ofZ 4 * apOx P a b hab j * (apOx P a b hab j * apOx P a b hab j + -c1)))
      ((apOx P a b hab j * apOx P a b hab j + c1) * (apOx P a b hab j * apOx P a b hab j + c1)) := by
  have e : Eqv (apz (2 ^ j * a) (2 ^ j * b) (2 * P) + apz (2 ^ j * a) (2 ^ j * b) (2 * P))
      (apz (2 ^ (j + 1) * a) (2 ^ (j + 1) * b) (2 * P)) :=
    eqv_trans (ap_z_dbl _ _ _) (ap_z_idx _ (by iring) (by iring))
  refine ellX_step_v (apXv_spec _ _ P _) ?_ (ap_XD_inv _ _ (2 * P) (ap_orb_pos hab j)).spec
  exact eqv_trans (ellXN_congr e) (eqv_trans (apXv_spec _ _ P _) (mul_respects (eqv_refl _) (ellXD_congr (eqv_symm e))))

/-- **The doubling orbit at `w = (a + bi)/p`**, with all inverses. -/
def apOrbit (P : Nat) (a b : Int) (hab : ¬ ((((2 * P : Nat) : Int) + 1) ∣ a ∧ (((2 * P : Nat) : Int) + 1) ∣ b))
    (k : Nat) (hk : 1 ≤ k) (t : Int)
    (h2k : (2 : Int) ^ k = 1 + (((2 * P : Nat) : Int) + 1) * t ∨ (2 : Int) ^ k = -1 + (((2 * P : Nat) : Int) + 1) * t) :
    CxInvOrbit where
  xs := apOx P a b hab
  k := k
  hk := hk
  step := apOx_step P a b hab
  per := by
    have h0 := apXv_spec (2 ^ 0 * a) (2 ^ 0 * b) P (ap_orb_pos hab 0)
    have e0 : Eqv (apz (2 ^ 0 * a) (2 ^ 0 * b) (2 * P)) (apz a b (2 * P)) := ap_z_idx _ (by iring) (by iring)
    exact ap_val_eq (ellXEq_trans (ap_orb_close a b k t h2k) (ellXEq_of_eqv (eqv_symm e0))) h0
      (apXv_spec _ _ P _) (ap_XD_inv _ _ (2 * P) (ap_orb_pos hab k)).spec
  xinv := fun j => (apXv_inv (2 ^ j * a) (2 ^ j * b) P (ap_orb_pos hab j)).v
  minv := fun j => (apXm_inv (2 ^ j * a) (2 ^ j * b) P (ap_orb_pos hab j)).v
  hx := fun j => (apXv_inv (2 ^ j * a) (2 ^ j * b) P (ap_orb_pos hab j)).spec
  hm := fun j => (apXm_inv (2 ^ j * a) (2 ^ j * b) P (ap_orb_pos hab j)).spec

theorem ap_pos_of {P : Nat} {a b : Int} (hab : ¬ ((((2 * P : Nat) : Int) + 1) ∣ a ∧ (((2 * P : Nat) : Int) + 1) ∣ b)) :
    1 ≤ (apRed a (2 * P)).natAbs + (apRed b (2 * P)).natAbs := ap_red_pos hab

/-- **`x_0 = X(w)`.** -/
theorem apOrbit_xs0 (P : Nat) (a b : Int) (hab : ¬ ((((2 * P : Nat) : Int) + 1) ∣ a ∧ (((2 * P : Nat) : Int) + 1) ∣ b))
    (k : Nat) (hk : 1 ≤ k) (t : Int)
    (h2k : (2 : Int) ^ k = 1 + (((2 * P : Nat) : Int) + 1) * t ∨ (2 : Int) ^ k = -1 + (((2 * P : Nat) : Int) + 1) * t) :
    Eqv ((apOrbit P a b hab k hk t h2k).xs 0) (apXv a b P (ap_pos_of hab)) :=
  ap_val_eq (ellXEq_of_eqv (ap_z_idx (2 * P) (by iring) (by iring))) (apXv_spec a b P _) (apXv_spec _ _ P _)
    (ap_XD_inv _ _ (2 * P) (ap_orb_pos hab 0)).spec

theorem ap_hab_mulI {P : Nat} {a b : Int} (hab : ¬ ((((2 * P : Nat) : Int) + 1) ∣ a ∧ (((2 * P : Nat) : Int) + 1) ∣ b)) :
    ¬ ((((2 * P : Nat) : Int) + 1) ∣ -b ∧ (((2 * P : Nat) : Int) + 1) ∣ a) :=
  fun h => hab ⟨h.2, (Int.dvd_neg).mp h.1⟩

/-- **The CM action on orbits**: the orbit of `iw = (−b + ai)/p` starts at `−X(w)` (Cx form of `hXσ`). -/
theorem apOrbit_mulI (P : Nat) (a b : Int) (hab : ¬ ((((2 * P : Nat) : Int) + 1) ∣ a ∧ (((2 * P : Nat) : Int) + 1) ∣ b))
    (k : Nat) (hk : 1 ≤ k) (t : Int)
    (h2k : (2 : Int) ^ k = 1 + (((2 * P : Nat) : Int) + 1) * t ∨ (2 : Int) ^ k = -1 + (((2 * P : Nat) : Int) + 1) * t) :
    Eqv ((apOrbit P (-b) a (ap_hab_mulI hab) k hk t h2k).xs 0) (-(apOrbit P a b hab k hk t h2k).xs 0) :=
  eqv_trans (apOrbit_xs0 P (-b) a _ k hk t h2k) (eqv_trans (apXv_mulI a b P (ap_pos_of hab) (ap_pos_of (ap_hab_mulI hab)))
    (neg_respects (eqv_symm (apOrbit_xs0 P a b hab k hk t h2k))))

end Cx

end TDLean.Constructive
