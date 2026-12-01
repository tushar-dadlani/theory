/-
  TDLean.Millennium.BSDpMod8 -- **Birch's sum `S_p` is `≡ 4i (mod 8)` for every prime `p ≡ 3 (mod 8)`**; hence
  `S_p ≠ 0` and `L(y² = x³ − p²x, 1) ≠ 0` (with an explicit lower bound for `‖Λ_p(1)‖`), uniformly in `p`.
  Choice-free.

  Write `κ_a = κ(4a/p) = u_a + i v_a` and `ε_a = (a/p)`, so `S_p = Σ_{0<a<p} ε_a κ_a`. Three facts:
  * `κ_{p−a} = conj κ_a` (`kappa_conj`) and `ε_{p−a} = −ε_a` (`p ≡ 3 mod 4`): reversing the sum gives
    `Re S_p = −Re S_p`, i.e. **`Re S_p = 0`**, and `Σ_a v_a = 0`;
  * `κ_a ≡ 3 + 2i (mod 4)` (`kappa_mod4_p3`), so `v_a = 2 + 4w_a`;
  * `Σ_a ε_a = 0` (`CF.sum_leg`).
  Termwise `ε_a v_a − v_a − 2ε_a + 2 = (ε_a − 1)(v_a − 2) ≡ 0 (mod 8)` (`ε_a = ±1`), hence
  `Im S_p ≡ Σ v_a + 2 Σ ε_a − 2(p − 1) = −2(p − 1) ≡ 4 (mod 8)`: **`Im S_p ≡ 4 (mod 8)`**.

  No Hecke relation is needed: the only global input is the reflection `a ↦ p − a`.

  Consequences: **`S_p_ne`** (`S_p ≠ 0`), **`LamP_one_apart_p3`** (`Λ_p(1)` apart from `0`, explicit rate) and
  **`LamP_one_ne_p3`** (`¬ Λ_p(1) = 0`), for every prime `p ≡ 3 (mod 8)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDpKappaMod4
import TDLean.Millennium.BSDpBirch
import TDLean.Millennium.BSDpRoot

namespace TDLean.Millennium.BSD.KM8

open TDLean.Millennium.BSD.K41
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## Sums -/

theorem Ssum_eq (n : Nat) : ∀ m, Ssum n m =
    (CF.sumZ (fun j => leg (j + 1) n * (kappa (j + 1) n).1) m,
     CF.sumZ (fun j => leg (j + 1) n * (kappa (j + 1) n).2) m)
  | 0 => rfl
  | m + 1 => by
    show (_, _) = (_, _)
    rw [Ssum_eq n m]
    rfl

theorem sumZ_rev (g : Nat → Int) (n : Nat) : CF.sumZ (fun j => g (n - 1 - j)) n = CF.sumZ g n :=
  CF.sumZ_perm n g (fun j => n - 1 - j) (fun j => n - 1 - j) (fun y h => by show n - 1 - y < n; omega)
    (fun y h => by show n - 1 - y < n; omega)
    (fun y z hy hz => by
      show n - 1 - y = z ↔ y = n - 1 - z
      exact ⟨fun h => by omega, fun h => by omega⟩)

theorem sumZ_shift (g : Nat → Int) : ∀ m, CF.sumZ g (m + 1) = g 0 + CF.sumZ (fun j => g (j + 1)) m
  | 0 => by rw [CF.sumZ_succ]; show 0 + g 0 = g 0 + 0; rw [Int.zero_add, Int.add_zero]
  | m + 1 => by rw [CF.sumZ_succ, sumZ_shift g m, CF.sumZ_succ, Int.add_assoc]

theorem sumZ_neg (g : Nat → Int) : ∀ m, CF.sumZ (fun j => -g j) m = -CF.sumZ g m
  | 0 => rfl
  | m + 1 => by rw [CF.sumZ_succ, CF.sumZ_succ, sumZ_neg g m, Int.neg_add]

theorem sumZ_comb (f g h : Nat → Int) : ∀ m,
    CF.sumZ (fun j => f j - g j - 2 * h j + 2) m = CF.sumZ f m - CF.sumZ g m - 2 * CF.sumZ h m + 2 * (m : Int)
  | 0 => rfl
  | m + 1 => by
    rw [CF.sumZ_succ, CF.sumZ_succ, CF.sumZ_succ, CF.sumZ_succ, sumZ_comb f g h m,
      show ((m + 1 : Nat) : Int) = (m : Int) + 1 from rfl]
    ring

theorem sumZ_dvd8 (f : Nat → Int) : ∀ m, (∀ j, j < m → (8 : Int) ∣ f j) → (8 : Int) ∣ CF.sumZ f m
  | 0, _ => ⟨0, rfl⟩
  | m + 1, h => by
    rw [CF.sumZ_succ]
    exact Int.dvd_add (sumZ_dvd8 f m fun j hj => h j (by omega)) (h m (by omega))

/-! ## The Legendre symbol -/

theorem leg_eq_CF {q a : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (ha : a < q + 1) :
    leg a (q + 1) = CF.leg (q + 1) (a : Int) := by
  rw [TDLean.Millennium.BSD.MCx.legP_eq ha, TDLean.Constructive.Cx.chiP_legP hp h3]

theorem leg_unit' {q a : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (ha0 : 0 < a) (ha : a < q + 1) :
    leg a (q + 1) = 1 ∨ leg a (q + 1) = -1 := by
  rw [leg_eq_CF hp h3 ha]
  exact CF.leg_unit hp h3 _ (CF.not_dvd_of_lt ha0 ha)

theorem CFleg_neg_one {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (h4 : p % 4 = 3) : CF.leg p (-1) = -1 := by
  have e := TDLean.Millennium.BSD.MCx.chiP_neg_one hp h3
  rw [TDLean.Constructive.Cx.chiP_legP hp h3] at e
  have e2 : CF.leg p ((p - 1 : Nat) : Int) = CF.leg p (-1) :=
    CF.leg_congr p ⟨1, by omega⟩
  rw [← e2, e]
  unfold TDLean.Constructive.Cx.sgnP
  rw [if_neg (by omega)]

theorem leg_refl {q a : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (h4 : (q + 1) % 4 = 3) (ha0 : 0 < a)
    (ha : a < q + 1) : leg (q + 1 - a) (q + 1) = -leg a (q + 1) := by
  rw [leg_eq_CF hp h3 ha, leg_eq_CF (a := q + 1 - a) hp h3 (by omega)]
  have e : CF.leg (q + 1) ((q + 1 - a : Nat) : Int) = CF.leg (q + 1) (-1 * (a : Int)) :=
    CF.leg_congr (q + 1) ⟨1, by omega⟩
  rw [e, CF.leg_mul hp h3, CFleg_neg_one hp h3 h4]
  ring

theorem sum_leg' {q : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) :
    CF.sumZ (fun j => leg (j + 1) (q + 1)) q = 0 := by
  have h := CF.sum_leg hp
  rw [sumZ_shift, CF.leg_dvd hp (show (((q + 1 : Nat)) : Int) ∣ ((0 : Nat) : Int) from ⟨0, rfl⟩),
    Int.zero_add] at h
  rw [← h]
  refine CF.sumZ_congr q fun j hj => ?_
  rw [leg_eq_CF hp h3 (by omega)]

/-! ## Birch's sum modulo 8 -/

theorem S_eq (q : Nat) : S (q + 1) =
    (CF.sumZ (fun j => leg (j + 1) (q + 1) * (kappa (j + 1) (q + 1)).1) q,
     CF.sumZ (fun j => leg (j + 1) (q + 1) * (kappa (j + 1) (q + 1)).2) q) := by
  unfold S
  rw [Nat.add_sub_cancel]
  exact Ssum_eq (q + 1) q

theorem three_le8 {p : Nat} (h8 : p % 8 = 3) : 3 ≤ p := by omega

theorem mod4_of8 {p : Nat} (h8 : p % 8 = 3) : p % 4 = 3 := by omega

/-- The reflection `a ↦ p − a` on the summation index `j = a − 1 < q = p − 1`. -/
theorem refl_idx {q j : Nat} (hj : j < q) : q - 1 - j + 1 = q + 1 - (j + 1) := by omega

/-- **`Re S_p = 0` and `Im S_p ≡ 4 (mod 8)`** for every prime `p ≡ 3 (mod 8)`. -/
theorem S_p_mod8 (p : Nat) (hp : IsPrime p) (h8 : p % 8 = 3) : (S p).1 = 0 ∧ (S p).2 % 8 = 4 := by
  have h3 := three_le8 h8
  have h4 := mod4_of8 h8
  cases p with
  | zero => exact absurd h8 (by decide)
  | succ q =>
    rw [S_eq q]
    -- the reflection
    have hrefl : ∀ j, j < q → leg (q - 1 - j + 1) (q + 1) = -leg (j + 1) (q + 1) ∧
        kappa (q - 1 - j + 1) (q + 1) = gconj (kappa (j + 1) (q + 1)) := fun j hj => by
      rw [refl_idx hj]
      exact ⟨leg_refl hp h3 h4 (by omega) (by omega), kappa_conj (by omega)⟩
    constructor
    · -- the real part
      have h := sumZ_rev (fun j => leg (j + 1) (q + 1) * (kappa (j + 1) (q + 1)).1) q
      rw [CF.sumZ_congr q (h := fun j => -(leg (j + 1) (q + 1) * (kappa (j + 1) (q + 1)).1))
        fun j hj => by
          dsimp only
          rw [(hrefl j hj).1, (hrefl j hj).2]
          unfold gconj
          ring, sumZ_neg] at h
      generalize CF.sumZ (fun j => leg (j + 1) (q + 1) * (kappa (j + 1) (q + 1)).1) q = A at h ⊢
      omega
    · -- the imaginary part
      have hV : CF.sumZ (fun j => (kappa (j + 1) (q + 1)).2) q = 0 := by
        have h := sumZ_rev (fun j => (kappa (j + 1) (q + 1)).2) q
        rw [CF.sumZ_congr q (h := fun j => -((kappa (j + 1) (q + 1)).2)) fun j hj => by
          dsimp only
          rw [(hrefl j hj).2]
          rfl, sumZ_neg] at h
        generalize CF.sumZ (fun j => (kappa (j + 1) (q + 1)).2) q = V at h ⊢
        omega
      have hE := sum_leg' hp h3
      have hD := sumZ_dvd8 (fun j => leg (j + 1) (q + 1) * (kappa (j + 1) (q + 1)).2
          - (kappa (j + 1) (q + 1)).2 - 2 * leg (j + 1) (q + 1) + 2) q fun j hj => by
        obtain ⟨_, ⟨y, hy⟩⟩ := kappa_mod4_p3 (a := j + 1) hp h8 (by omega) (by omega)
        have hy' : (kappa (j + 1) (q + 1)).2 - 2 = 4 * y := hy
        dsimp only
        rcases leg_unit' hp h3 (a := j + 1) (by omega) (by omega) with he | he
        · rw [he]; exact ⟨0, by ring⟩
        · rw [he]; exact ⟨-y, by linear_combination (-2) * hy'⟩
      rw [sumZ_comb, hV, hE] at hD
      generalize CF.sumZ (fun j => leg (j + 1) (q + 1) * (kappa (j + 1) (q + 1)).2) q = B at hD ⊢
      obtain ⟨d, hd⟩ := hD
      omega

/-- **`S_p ≠ 0`** for every prime `p ≡ 3 (mod 8)`. -/
theorem S_p_ne (p : Nat) (hp : IsPrime p) (h8 : p % 8 = 3) : S p ≠ (0, 0) := by
  intro h
  have h2 := (S_p_mod8 p hp h8).2
  rw [h] at h2
  exact absurd h2 (by decide)

theorem rootNP_p3 {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 3) : TDLean.Millennium.BSD.MCx.rootNP p = 1 := by
  rw [TDLean.Millennium.BSD.MCx.rootNP_mod8 hp (three_le8 h8), if_pos (Or.inr h8)]

open TDLean.Constructive TDLean.Constructive.Cx TDLean.Millennium.BSD.MCx in
/-- **`L(y² = x³ − p²x, 1) ≠ 0` for every prime `p ≡ 3 (mod 8)`**, constructively: `Λ_p(1)` is apart from `0`,
with the explicit rate of `LamP_one_apart`. -/
def LamP_one_apart_p3 {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 3) :
    Apart0 (LamP p (rootNP p) (cP p) (cP_bd (by omega)) oneB) :=
  LamP_one_apart hp (three_le8 h8) (rootNP_p3 hp h8) (S_p_ne p hp h8)

open TDLean.Constructive TDLean.Constructive.Cx TDLean.Millennium.BSD.MCx in
/-- **`Λ_p(1) ≠ 0`** (as `¬ Λ_p(1) = 0`) for every prime `p ≡ 3 (mod 8)`. -/
theorem LamP_one_ne_p3 {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 3) :
    ¬ Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) oneB) (ofR (R.ofQ 0)) := fun h =>
  S_p_ne p hp h8 ((LamP_one_zero_iff hp (three_le8 h8) (rootNP_p3 hp h8)).1 h)

end TDLean.Millennium.BSD.KM8
