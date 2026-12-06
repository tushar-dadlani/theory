import TDLean.Millennium.HeckeC3PseudoDiv
import TDLean.Millennium.HeckeC5NT
import Mathlib.Data.ZMod.Basic

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# PairCong consolidation L3.0: the group `G = (𝒪/p)^×/μ₄`, choice-free

`docs/paircong_consolidation.md` §8 (L3.0).

§1 (generic) **`Enum G`**: an enumeration of a finite commutative group, `en : ℕ → G`, `ix : G → ℕ`
mutually inverse on `[0, n)`, `en 0 = 1`; the list `glE E m` of all `g ≠ 1` (`mem_glE`), in the shape
`HeckeC3Unram.TorAct.gl` asks for.

§2 `K P = ZMod (2P+1)`: choice-free field facts for `p = 2P+1` prime (`K_dom`, `K_inj`, `rho_sq : r² = −1`).

§3 **`G P r hr`**: `(𝒪/p)^× = 𝔽_p^× × 𝔽_p^×` in CRT coordinates (`i ↦ (r, −r)`), modulo
`μ₄ = ⟨(r, −r)⟩`, as a `Quotient`; `DecidableEq` (via the 4-case relation `Rel4`), `CommGroup`,
the conjugation `bar` (coordinate swap; `bar_bar`, `bar_mul`), simple transitivity of the regular action.

§4 **`enumG : Enum (G P r hr)`** with `n = P²` (`= (p−1)²/4`): `k ↦ (enT (k / 2P), k % 2P + 1)`, where
`enT` enumerates the transversal `T` of `⟨r⟩ = {±1, ±r}` in `𝔽_p^×` (least element of each orbit);
`4|T| = p − 1` (`cnt_two`) by summing `χ_T` over the four reindexings `x ↦ cx mod p`, `c ∈ {1, r, −1, −r}`.
`en_surj`, `en_inj`. `phi = [1 + i] = [(1 + r, 1 − r)]`, `phi_pow : phi ^ (4P) = 1`.
-/

namespace TDLean.Millennium.HeckeC3GroupG

open TDLean.Millennium.HeckeC3PseudoDiv (idx)

/-! ## 1. Enumerated finite groups -/

/-- **an enumeration of a finite commutative group**: `en` and `ix` are mutually inverse on `[0, n)`,
and `en 0 = 1`. -/
structure Enum (G : Type) [CommGroup G] where
  n : ℕ
  en : ℕ → G
  ix : G → ℕ
  ix_lt : ∀ g, ix g < n
  en_ix : ∀ g, en (ix g) = g
  ix_en : ∀ k, k < n → ix (en k) = k
  en_zero : en 0 = 1

theorem mem_idx : ∀ n k, k < n → List.Mem k (idx n)
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · exact List.Mem.tail _ (mem_idx n k h)
    · rw [h]; exact List.Mem.head _

theorem mem_map_of {α β : Type} (h : α → β) {a : α} : ∀ {L : List α}, List.Mem a L → List.Mem (h a) (L.map h)
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: _, List.Mem.tail _ hm => List.Mem.tail _ (mem_map_of h hm)

section generic

variable {G : Type} [CommGroup G]

/-- the list `en m, …, en 1` of the non-identity elements (when `n = m + 1`) -/
def glE (E : Enum G) (m : ℕ) : List G := (idx m).map (fun k => E.en (k + 1))

/-- every `g ≠ 1` is in `glE` -/
theorem mem_glE (E : Enum G) {m : ℕ} (hm : E.n = m + 1) (g : G) (hg : g ≠ 1) : List.Mem g (glE E m) := by
  have hlt := E.ix_lt g
  rw [hm] at hlt
  have h0 : E.ix g ≠ 0 := fun h => hg (by rw [← E.en_ix g, h, E.en_zero])
  obtain ⟨k, hk⟩ : ∃ k, E.ix g = k + 1 := ⟨E.ix g - 1, by omega⟩
  have hkm : k < m := by omega
  have e : E.en (k + 1) = g := by rw [← hk, E.en_ix]
  rw [← e]
  exact mem_map_of (fun k => E.en (k + 1)) (mem_idx m k hkm)

end generic

/-! ## 2. The field `𝔽_p = ZMod (2P + 1)` (ring structure only, no field lemmas) -/

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF (zdvd_mul invp invp_mul flt_unit not_dvd_of_lt)

section field

variable (P : ℕ)

/-- `𝔽_p`, `p = 2P + 1` -/
abbrev K := ZMod (2 * P + 1)

theorem K_p : ((2 * P + 1 : ℕ) : K P) = 0 := ZMod.natCast_self _

theorem K_p' : 2 * (P : K P) + 1 = 0 := by
  have h := K_p P
  push_cast at h
  exact h

theorem K_inj {a b : ℕ} (ha : a < 2 * P + 1) (hb : b < 2 * P + 1) (h : (a : K P) = (b : K P)) : a = b := by
  have h1 := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1

theorem K_mod (x : ℕ) : ((x % (2 * P + 1) : ℕ) : K P) = (x : K P) := ZMod.natCast_mod x _

theorem K_val (a : K P) : ((a.val : ℕ) : K P) = a := ZMod.natCast_zmod_val a

theorem K_dvd {n : ℕ} (h : (n : K P) = 0) : ((2 * P + 1 : ℕ) : ℤ) ∣ (n : ℤ) := by
  have h1 := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero] at h1
  have h2 := Nat.div_add_mod n (2 * P + 1)
  rw [h1, Nat.add_zero] at h2
  exact ⟨((n / (2 * P + 1) : ℕ) : ℤ), by rw [← Nat.cast_mul, h2]⟩

theorem K_of_dvd {a : ℤ} (h : ((2 * P + 1 : ℕ) : ℤ) ∣ a) : ((a : ℤ) : K P) = 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [Int.cast_mul, Int.cast_natCast, K_p, zero_mul]

theorem mod_ne_of {x : ℕ} (hx0 : 0 < x) (hx : x < 2 * P + 1) : x % (2 * P + 1) ≠ 0 := by
  rw [Nat.mod_eq_of_lt hx]; exact Nat.pos_iff_ne_zero.mp hx0

theorem ndvd_of_mod {x : ℕ} (h : x % (2 * P + 1) ≠ 0) : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ (x : ℤ) := fun hd => by
  apply h
  have h0 : ((x : ℕ) : K P) = 0 := by
    have := K_of_dvd P hd
    rwa [Int.cast_natCast] at this
  have h1 := congrArg ZMod.val h0
  rwa [ZMod.val_natCast, ZMod.val_zero] at h1

/-- `𝔽_p` has no zero divisors -/
theorem K_dom (hp : IsPrime (2 * P + 1)) {a b : K P} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hn : ((a.val * b.val : ℕ) : K P) = 0 := by
    rw [Nat.cast_mul, K_val, K_val]; exact h
  have hd := K_dvd P hn
  rw [Nat.cast_mul] at hd
  rcases zdvd_mul hp _ _ hd with h1 | h1
  · left
    rcases Nat.eq_zero_or_pos a.val with h0 | h0
    · rw [← K_val P a, h0, Nat.cast_zero]
    · exact absurd h1 (not_dvd_of_lt h0 (ZMod.val_lt a))
  · right
    rcases Nat.eq_zero_or_pos b.val with h0 | h0
    · rw [← K_val P b, h0, Nat.cast_zero]
    · exact absurd h1 (not_dvd_of_lt h0 (ZMod.val_lt b))

theorem K_ne_zero {x : ℕ} (hx0 : 0 < x) (hx : x < 2 * P + 1) : (x : K P) ≠ 0 := fun h => by
  have e : ((x : ℕ) : K P) = ((0 : ℕ) : K P) := by rw [Nat.cast_zero]; exact h
  have := K_inj P hx (by omega) e
  rw [this] at hx0
  exact Nat.lt_irrefl 0 hx0

theorem K_one_ne (hP : 1 ≤ P) : (1 : K P) ≠ 0 := by
  have := K_ne_zero P (x := 1) (by decide) (by omega)
  rwa [Nat.cast_one] at this

theorem K_two_ne (hP : 1 ≤ P) : (2 : K P) ≠ 0 := by
  have := K_ne_zero P (x := 2) (by decide) (by omega)
  rwa [Nat.cast_ofNat] at this

/-- `ρ = r mod p` with `ρ² = −1` -/
theorem rho_sq {r : ℕ} (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) : (r : K P) * (r : K P) = -1 := by
  have h := K_of_dvd P hr
  push_cast at h
  linear_combination h

end field

theorem mod4_cases (j : ℕ) : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by
  have h := Nat.mod_lt j (show 0 < 4 by decide)
  generalize j % 4 = s at h ⊢
  match s, h with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))
  | s + 4, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 4 s))

theorem pow_mod4 {R : Type} [CommRing R] (x : R) (h4 : x ^ 4 = 1) (j : ℕ) : x ^ j = x ^ (j % 4) := by
  conv_lhs => rw [← Nat.mod_add_div j 4, pow_add, pow_mul, h4, one_pow, mul_one]

/-! ## 3. `G = (𝒪/p)^×/μ₄` in CRT coordinates -/

section group

variable {P : ℕ}

/-- a unit of `𝒪/p = 𝔽_p × 𝔽_p` (CRT coordinates), with chosen inverses -/
structure Un (P : ℕ) where
  a : K P
  a' : K P
  b : K P
  b' : K P
  ha : a * a' = 1
  hb : b * b' = 1

variable (ρ : K P)

/-- `u ~ v` iff `v = i^k·u`, `i ↦ (ρ, −ρ)` in CRT coordinates -/
def Rel (u v : Un P) : Prop := ∃ k : ℕ, v.a = ρ ^ k * u.a ∧ v.b = (-ρ) ^ k * u.b

variable {ρ} (hρ : ρ * ρ = -1)

include hρ in
theorem pow4 : ρ ^ 4 = 1 := by linear_combination (ρ * ρ - 1) * hρ

include hρ in
theorem npow4 : (-ρ) ^ 4 = 1 := by linear_combination (ρ * ρ - 1) * hρ

include hρ in
theorem pow4k (k : ℕ) : (ρ ^ k) ^ 4 = 1 := by
  rw [← pow_mul, Nat.mul_comm k 4, pow_mul, pow4 hρ, one_pow]

include hρ in
theorem npow4k (k : ℕ) : ((-ρ) ^ k) ^ 4 = 1 := by
  rw [← pow_mul, Nat.mul_comm k 4, pow_mul, npow4 hρ, one_pow]

theorem rel_refl (u : Un P) : Rel ρ u u := ⟨0, by rw [pow_zero, one_mul], by rw [pow_zero, one_mul]⟩

include hρ in
theorem rel_symm {u v : Un P} (h : Rel ρ u v) : Rel ρ v u := by
  obtain ⟨k, h1, h2⟩ := h
  refine ⟨k * 3, ?_, ?_⟩
  · rw [pow_mul]; linear_combination (-(ρ ^ k) ^ 3) * h1 - u.a * pow4k hρ k
  · rw [pow_mul]; linear_combination (-((-ρ) ^ k) ^ 3) * h2 - u.b * npow4k hρ k

theorem rel_trans {u v w : Un P} (h : Rel ρ u v) (h' : Rel ρ v w) : Rel ρ u w := by
  obtain ⟨k, h1, h2⟩ := h
  obtain ⟨l, h3, h4⟩ := h'
  refine ⟨k + l, ?_, ?_⟩
  · rw [pow_add]; linear_combination h3 + ρ ^ l * h1
  · rw [pow_add]; linear_combination h4 + (-ρ) ^ l * h2

/-- the `μ₄`-relation -/
def setoid : Setoid (Un P) := ⟨Rel ρ, ⟨rel_refl, rel_symm hρ, rel_trans⟩⟩

/-- the bounded form of the relation (`k < 4`) -/
def Rel4 (ρ : K P) (u v : Un P) : Prop :=
  (v.a = u.a ∧ v.b = u.b) ∨ (v.a = ρ * u.a ∧ v.b = -ρ * u.b) ∨ (v.a = -u.a ∧ v.b = -u.b) ∨
    (v.a = -ρ * u.a ∧ v.b = ρ * u.b)

instance (ρ : K P) (u v : Un P) : Decidable (Rel4 ρ u v) := by unfold Rel4; infer_instance

include hρ in
theorem rel_iff4 (u v : Un P) : Rel ρ u v ↔ Rel4 ρ u v := by
  constructor
  · rintro ⟨k, h1, h2⟩
    rw [pow_mod4 ρ (pow4 hρ) k] at h1
    rw [pow_mod4 (-ρ) (npow4 hρ) k] at h2
    rcases mod4_cases k with h | h | h | h <;> rw [h] at h1 h2
    · exact Or.inl ⟨by rw [h1]; ring, by rw [h2]; ring⟩
    · exact Or.inr (Or.inl ⟨by rw [h1]; ring, by rw [h2]; ring⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [h1]; linear_combination u.a * hρ,
        by rw [h2]; linear_combination u.b * hρ⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by rw [h1]; linear_combination (ρ * u.a) * hρ,
        by rw [h2]; linear_combination (-ρ * u.b) * hρ⟩))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, by rw [h1]; ring, by rw [h2]; ring⟩
    · exact ⟨1, by rw [h1]; ring, by rw [h2]; ring⟩
    · exact ⟨2, by rw [h1]; linear_combination (-u.a) * hρ, by rw [h2]; linear_combination (-u.b) * hρ⟩
    · exact ⟨3, by rw [h1]; linear_combination (-ρ * u.a) * hρ, by rw [h2]; linear_combination (ρ * u.b) * hρ⟩

/-- product -/
def umul (u v : Un P) : Un P :=
  ⟨u.a * v.a, u.a' * v.a', u.b * v.b, u.b' * v.b', by linear_combination (v.a * v.a') * u.ha + v.ha,
    by linear_combination (v.b * v.b') * u.hb + v.hb⟩

/-- inverse -/
def uinv (u : Un P) : Un P := ⟨u.a', u.a, u.b', u.b, by linear_combination u.ha, by linear_combination u.hb⟩

/-- one -/
def uone : Un P := ⟨1, 1, 1, 1, mul_one 1, mul_one 1⟩

/-- conjugation `β ↦ β̄`: swap the CRT coordinates -/
def ubar (u : Un P) : Un P := ⟨u.b, u.b', u.a, u.a', u.hb, u.ha⟩

theorem mul_resp {u u' v v' : Un P} (h : Rel ρ u u') (h' : Rel ρ v v') : Rel ρ (umul u v) (umul u' v') := by
  obtain ⟨k, h1, h2⟩ := h
  obtain ⟨l, h3, h4⟩ := h'
  refine ⟨k + l, ?_, ?_⟩
  · change u'.a * v'.a = ρ ^ (k + l) * (u.a * v.a)
    rw [h1, h3, pow_add]; ring
  · change u'.b * v'.b = (-ρ) ^ (k + l) * (u.b * v.b)
    rw [h2, h4, pow_add]; ring

include hρ in
theorem inv_resp {u u' : Un P} (h : Rel ρ u u') : Rel ρ (uinv u) (uinv u') := by
  obtain ⟨k, h1, h2⟩ := h
  refine ⟨k * 3, ?_, ?_⟩
  · change u'.a' = ρ ^ (k * 3) * u.a'
    rw [pow_mul]
    linear_combination (ρ ^ k) ^ 3 * u.a' * u'.ha - (ρ ^ k) ^ 3 * u.a' * u'.a' * h1
      - (ρ ^ k) ^ 4 * u'.a' * u.ha - u'.a' * pow4k hρ k
  · change u'.b' = (-ρ) ^ (k * 3) * u.b'
    rw [pow_mul]
    linear_combination ((-ρ) ^ k) ^ 3 * u.b' * u'.hb - ((-ρ) ^ k) ^ 3 * u.b' * u'.b' * h2
      - ((-ρ) ^ k) ^ 4 * u'.b' * u.hb - u'.b' * npow4k hρ k

include hρ in
theorem bar_resp {u u' : Un P} (h : Rel ρ u u') : Rel ρ (ubar u) (ubar u') := by
  obtain ⟨k, h1, h2⟩ := h
  refine ⟨k * 3, ?_, ?_⟩
  · change u'.b = ρ ^ (k * 3) * u.b
    rw [pow_mul', show ρ ^ 3 = -ρ by linear_combination ρ * hρ, h2]
  · change u'.a = (-ρ) ^ (k * 3) * u.a
    rw [pow_mul', show (-ρ) ^ 3 = ρ by linear_combination (-ρ) * hρ, h1]

theorem rel0 {u v : Un P} (h1 : v.a = u.a) (h2 : v.b = u.b) : Rel ρ u v :=
  ⟨0, by rw [pow_zero, one_mul]; exact h1, by rw [pow_zero, one_mul]; exact h2⟩

end group

/-- **`G = (𝒪/p)^×/μ₄`**: CRT units modulo `i ↦ (r, −r)` -/
def G (P r : ℕ) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) : Type :=
  @Quotient (Un P) (setoid (rho_sq P hr))

namespace G

variable {P r : ℕ} {hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1}

/-- the class of a unit -/
def mk (u : Un P) : G P r hr := @Quotient.mk _ (setoid (rho_sq P hr)) u

theorem sound {u v : Un P} (h : Rel (r : K P) u v) : (mk u : G P r hr) = mk v :=
  @Quotient.sound _ (setoid (rho_sq P hr)) _ _ h

theorem exact {u v : Un P} (h : (mk u : G P r hr) = mk v) : Rel (r : K P) u v :=
  @Quotient.exact _ (setoid (rho_sq P hr)) _ _ h

theorem ind {p : G P r hr → Prop} (h : ∀ u, p (mk u)) : ∀ x, p x := @Quotient.ind _ (setoid (rho_sq P hr)) _ h

theorem exists_mk (x : G P r hr) : ∃ u, mk u = x := @Quotient.exists_rep _ (setoid (rho_sq P hr)) x

instance instDecEq : DecidableEq (G P r hr) := fun x y =>
  @Quotient.recOnSubsingleton₂ _ _ (setoid (rho_sq P hr)) (setoid (rho_sq P hr))
    (fun x y => Decidable (x = y)) _ x y fun u v =>
      decidable_of_iff (Rel4 (r : K P) u v) (by
        rw [← rel_iff4 (rho_sq P hr)]
        exact ⟨fun h => sound (hr := hr) h, fun h => exact (hr := hr) h⟩)

instance : Mul (G P r hr) := letI := setoid (rho_sq P hr)
  ⟨Quotient.map₂ umul fun _ _ h1 _ _ h2 => mul_resp h1 h2⟩
instance : One (G P r hr) := ⟨mk uone⟩
instance : Inv (G P r hr) := letI := setoid (rho_sq P hr)
  ⟨Quotient.map uinv fun _ _ h => inv_resp (rho_sq P hr) h⟩

theorem mk_mul (u v : Un P) : (mk u : G P r hr) * mk v = mk (umul u v) := rfl
theorem one_def : (1 : G P r hr) = mk uone := rfl
theorem mk_inv (u : Un P) : (mk u : G P r hr)⁻¹ = mk (uinv u) := rfl

/-- **`G` is a commutative group** -/
instance instCommGroup : CommGroup (G P r hr) where
  mul_assoc := by
    refine ind fun a => ind fun b => ind fun c => ?_
    exact sound (rel0 (by change a.a * (b.a * c.a) = a.a * b.a * c.a; ring)
      (by change a.b * (b.b * c.b) = a.b * b.b * c.b; ring))
  one_mul := by
    refine ind fun a => ?_
    exact sound (rel0 (by change a.a = 1 * a.a; ring) (by change a.b = 1 * a.b; ring))
  mul_one := by
    refine ind fun a => ?_
    exact sound (rel0 (by change a.a = a.a * 1; ring) (by change a.b = a.b * 1; ring))
  inv_mul_cancel := by
    refine ind fun a => ?_
    exact sound (rel0 (by change (1 : K P) = a.a' * a.a; linear_combination -a.ha)
      (by change (1 : K P) = a.b' * a.b; linear_combination -a.hb))
  mul_comm := by
    refine ind fun a => ind fun b => ?_
    exact sound (rel0 (by change b.a * a.a = a.a * b.a; ring) (by change b.b * a.b = a.b * b.b; ring))

/-- powers -/
def upow (u : Un P) : ℕ → Un P
  | 0 => uone
  | k + 1 => umul (upow u k) u

theorem upow_a (u : Un P) : ∀ k, (upow u k).a = u.a ^ k
  | 0 => rfl
  | k + 1 => by change (upow u k).a * u.a = _; rw [upow_a u k, pow_succ]

theorem upow_b (u : Un P) : ∀ k, (upow u k).b = u.b ^ k
  | 0 => rfl
  | k + 1 => by change (upow u k).b * u.b = _; rw [upow_b u k, pow_succ]

theorem mk_pow (u : Un P) : ∀ k, (mk u : G P r hr) ^ k = mk (upow u k)
  | 0 => by rw [pow_zero]; rfl
  | k + 1 => by rw [pow_succ, mk_pow u k]; rfl

/-! ### Conjugation `bar` -/

/-- `β ↦ β̄`, i.e. `(g₁, g₂) ↦ (g₂, g₁)` -/
def bar : G P r hr → G P r hr :=
  letI := setoid (rho_sq P hr)
  Quotient.map ubar fun _ _ h => bar_resp (rho_sq P hr) h

theorem bar_mk (u : Un P) : bar (mk u : G P r hr) = mk (ubar u) := rfl

theorem bar_bar : ∀ g : G P r hr, bar (bar g) = g :=
  ind fun _ => rfl

theorem bar_mul : ∀ g h : G P r hr, bar (g * h) = bar g * bar h :=
  ind fun _ => ind fun _ => rfl

/-- **the action on (off-axis labels mod `μ₄`) `= G` is simply transitive** -/
theorem act_simply_transitive (O O' : G P r hr) : ∃ g, g * O = O' ∧ ∀ h, h * O = O' → h = g :=
  ⟨O' * O⁻¹, by rw [inv_mul_cancel_right], fun h hh => by rw [← hh, mul_inv_cancel_right]⟩

end G

/-! ## 4. The enumeration, `|G| = P²` -/

section enum

open TDLean.Millennium.HeckeC4 (rsum rsum_succ rsum_congr rsum_add)
open TDLean.Millennium.HeckeC5Split (rsum_mulc)

/-- `[a ≤ b]` -/
def ind (a b : ℕ) : ℕ := if a ≤ b then 1 else 0

/-- `[a = b]` -/
def eqi (a b : ℕ) : ℕ := if a = b then 1 else 0

theorem ind_pos {a b : ℕ} (h : a ≤ b) : ind a b = 1 := if_pos h

theorem ind_le (a b : ℕ) : ind a b ≤ 1 := by unfold ind; split_ifs <;> omega

theorem eqi_le (a b : ℕ) : eqi a b ≤ 1 := by unfold eqi; split_ifs <;> omega

/-- the least element of the orbit `{x, rx, −x, −rx}` (residues in `[0, p)`) -/
def mn (P r x : ℕ) : ℕ :=
  min (min x (r * x % (2 * P + 1))) (min (2 * P + 1 - x) (2 * P + 1 - r * x % (2 * P + 1)))

/-- `[x ∈ [1, p)` and `x` is the least element of its `⟨r⟩`-orbit`]` -/
def chi (P r x : ℕ) : ℕ := ind 1 x * ind (x + 1) (2 * P + 1) * eqi x (mn P r x)

/-- the transversal `T` of `⟨r⟩ = {±1, ±r}` in `𝔽_p^×` -/
def IsT (P r x : ℕ) : Prop := chi P r x = 1

instance (P r x : ℕ) : Decidable (IsT P r x) := by unfold IsT; infer_instance

theorem chi_le (P r x : ℕ) : chi P r x ≤ 1 := by
  unfold chi
  have h1 := ind_le 1 x
  have h2 := ind_le (x + 1) (2 * P + 1)
  have h3 := eqi_le x (mn P r x)
  generalize ind 1 x = a at h1 ⊢
  generalize ind (x + 1) (2 * P + 1) = b at h2 ⊢
  generalize eqi x (mn P r x) = c at h3 ⊢
  match a, b, c, h1, h2, h3 with
  | 0, _, _, _, _, _ => simp only [Nat.zero_mul, Nat.zero_le]
  | 1, 0, _, _, _, _ => simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_le]
  | 1, 1, 0, _, _, _ => simp only [Nat.mul_zero, Nat.zero_le]
  | 1, 1, 1, _, _, _ => simp only [Nat.mul_one, Nat.le_refl]
  | a + 2, _, _, h, _, _ => exact absurd h (by omega)
  | _, b + 2, _, _, h, _ => exact absurd h (by omega)
  | _, _, c + 2, _, _, h => exact absurd h (by omega)

theorem isT_bounds {P r x : ℕ} (h : IsT P r x) : 1 ≤ x ∧ x < 2 * P + 1 ∧ x = mn P r x := by
  unfold IsT chi at h
  unfold ind eqi at h
  by_cases h1 : 1 ≤ x
  · by_cases h2 : x + 1 ≤ 2 * P + 1
    · by_cases h3 : x = mn P r x
      · exact ⟨h1, h2, h3⟩
      · rw [if_pos h1, if_pos h2, if_neg h3, Nat.mul_zero] at h; exact absurd h (by decide)
    · rw [if_pos h1, if_neg h2, Nat.mul_zero, Nat.zero_mul] at h; exact absurd h (by decide)
  · rw [if_neg h1, Nat.zero_mul, Nat.zero_mul] at h; exact absurd h (by decide)

theorem isT_of {P r x : ℕ} (h1 : 1 ≤ x) (h2 : x < 2 * P + 1) (h3 : x = mn P r x) : IsT P r x := by
  unfold IsT chi ind eqi
  rw [if_pos h1, if_pos (show x + 1 ≤ 2 * P + 1 from h2), if_pos h3]

/-- `cnt x = #{y < x : y ∈ T}` -/
def cnt (P r : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => cnt P r x + chi P r x

theorem cnt_le (P r x : ℕ) : ∀ d, cnt P r x ≤ cnt P r (x + d)
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (cnt_le P r x d) (Nat.le_add_right _ _)

theorem cnt_mono (P r : ℕ) {x y : ℕ} (h : x ≤ y) : cnt P r x ≤ cnt P r y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact cnt_le P r x d

theorem cnt_succ_T {P r x : ℕ} (h : IsT P r x) : cnt P r (x + 1) = cnt P r x + 1 := by
  show cnt P r x + chi P r x = _
  rw [h]

theorem T_uniq {P r a b : ℕ} (ha : IsT P r a) (hb : IsT P r b) (h : cnt P r a = cnt P r b) : a = b := by
  rcases Nat.lt_trichotomy a b with h1 | h1 | h1
  · have := cnt_mono P r (Nat.succ_le_of_lt h1)
    rw [cnt_succ_T ha] at this; omega
  · exact h1
  · have := cnt_mono P r (Nat.succ_le_of_lt h1)
    rw [cnt_succ_T hb] at this; omega

theorem T_exists (P r : ℕ) : ∀ x k, k < cnt P r x → ∃ a, a < x ∧ IsT P r a ∧ cnt P r a = k
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | x + 1, k, h => by
    change k < cnt P r x + chi P r x at h
    by_cases hk : k < cnt P r x
    · obtain ⟨a, ha, hT, hc⟩ := T_exists P r x k hk
      exact ⟨a, Nat.lt_succ_of_lt ha, hT, hc⟩
    · have hc1 := chi_le P r x
      have hc : chi P r x = 1 := by omega
      exact ⟨x, Nat.lt_succ_self x, hc, by omega⟩

/-- search for the element of `T` with index `k` below `N` -/
def findT (P r k : ℕ) : ℕ → ℕ
  | 0 => 0
  | N + 1 => if IsT P r N ∧ cnt P r N = k then N else findT P r k N

theorem findT_spec (P r k : ℕ) : ∀ N, (∃ a, a < N ∧ IsT P r a ∧ cnt P r a = k) →
    findT P r k N < N ∧ IsT P r (findT P r k N) ∧ cnt P r (findT P r k N) = k
  | 0, ⟨a, ha, _⟩ => absurd ha (Nat.not_lt_zero a)
  | N + 1, ⟨a, ha, hT, hc⟩ => by
    by_cases h : IsT P r N ∧ cnt P r N = k
    · rw [findT, if_pos h]; exact ⟨Nat.lt_succ_self N, h.1, h.2⟩
    · rw [findT, if_neg h]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h' | h'
      · obtain ⟨b1, b2, b3⟩ := findT_spec P r k N ⟨a, h', hT, hc⟩
        exact ⟨Nat.lt_succ_of_lt b1, b2, b3⟩
      · exact absurd ⟨h' ▸ hT, h' ▸ hc⟩ h

/-- the `k`-th element of `T` -/
def enT (P r k : ℕ) : ℕ := findT P r k (2 * P + 1)

theorem enT_spec {P r k : ℕ} (hk : k < cnt P r (2 * P + 1)) :
    enT P r k < 2 * P + 1 ∧ IsT P r (enT P r k) ∧ cnt P r (enT P r k) = k := by
  obtain ⟨a, ha, hT, hc⟩ := T_exists P r _ k hk
  exact findT_spec P r k _ ⟨a, ha, hT, hc⟩

theorem enT_of {P r a : ℕ} (ha : IsT P r a) (hk : cnt P r a < cnt P r (2 * P + 1)) :
    enT P r (cnt P r a) = a := by
  obtain ⟨-, h2, h3⟩ := enT_spec hk
  exact T_uniq h2 ha h3

/-! ### Orbits -/

variable {P r : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
  (hrp : r < 2 * P + 1)

theorem K_rx (x : ℕ) : ((r * x % (2 * P + 1) : ℕ) : K P) = (r : K P) * x := by rw [K_mod, Nat.cast_mul]

theorem K_sub {x : ℕ} (hx : x ≤ 2 * P + 1) : ((2 * P + 1 - x : ℕ) : K P) = -(x : K P) := by
  rw [Nat.cast_sub hx, K_p, zero_sub]

include hP hr in
theorem rho_ne_one : (r : K P) - 1 ≠ 0 := fun h =>
  K_two_ne P hP (by linear_combination (-((r : K P) + 1)) * h + rho_sq P hr)

include hP hr in
theorem rho_ne_neg : (r : K P) + 1 ≠ 0 := fun h =>
  K_two_ne P hP (by linear_combination (1 - (r : K P)) * h + rho_sq P hr)

include hP hr in
theorem r_pos : 0 < r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · exfalso
    have hρ := rho_sq P hr
    rw [h, Nat.cast_zero] at hρ
    exact K_one_ne P hP (by linear_combination hρ)
  · exact h

include hp hP hr in
/-- **the orbit of `x`**: `x ↦ rx ↦ −x ↦ −rx ↦ x`, four distinct elements of `[1, p)` -/
theorem orbit {x : ℕ} (hx0 : 0 < x) (hx : x < 2 * P + 1) :
    0 < r * x % (2 * P + 1) ∧ r * x % (2 * P + 1) < 2 * P + 1 ∧
    r * (r * x % (2 * P + 1)) % (2 * P + 1) = 2 * P + 1 - x ∧
    r * (2 * P + 1 - x) % (2 * P + 1) = 2 * P + 1 - r * x % (2 * P + 1) ∧
    r * (2 * P + 1 - r * x % (2 * P + 1)) % (2 * P + 1) = x ∧
    x ≠ r * x % (2 * P + 1) ∧ x ≠ 2 * P + 1 - r * x % (2 * P + 1) := by
  have hρ := rho_sq P hr
  have hp0 : 0 < 2 * P + 1 := by omega
  have hlt : r * x % (2 * P + 1) < 2 * P + 1 := Nat.mod_lt _ hp0
  have hxK := K_ne_zero P hx0 hx
  have hpos : 0 < r * x % (2 * P + 1) := by
    rcases Nat.eq_zero_or_pos (r * x % (2 * P + 1)) with h | h
    · exfalso
      have e := K_rx (P := P) (r := r) x
      rw [h, Nat.cast_zero] at e
      rcases K_dom P hp e.symm with h1 | h1
      · rw [h1] at hρ; exact K_one_ne P hP (by linear_combination hρ)
      · exact hxK h1
    · exact h
  refine ⟨hpos, hlt, ?_, ?_, ?_, ?_, ?_⟩
  · apply K_inj P (Nat.mod_lt _ hp0) (by omega)
    rw [K_rx, K_rx, K_sub (Nat.le_of_lt hx)]
    linear_combination (x : K P) * hρ
  · apply K_inj P (Nat.mod_lt _ hp0) (by omega)
    rw [K_rx, K_sub (Nat.le_of_lt hx), K_sub (Nat.le_of_lt hlt), K_rx]
    ring
  · apply K_inj P (Nat.mod_lt _ hp0) hx
    rw [K_rx, K_sub (Nat.le_of_lt hlt), K_rx]
    linear_combination (-(x : K P)) * hρ
  · intro h
    have e : ((x : ℕ) : K P) = ((r * x % (2 * P + 1) : ℕ) : K P) := congrArg Nat.cast h
    rw [K_rx] at e
    rcases K_dom P hp (show ((r : K P) - 1) * x = 0 by linear_combination -e) with h1 | h1
    · exact rho_ne_one hP hr h1
    · exact hxK h1
  · intro h
    have e : ((x : ℕ) : K P) = ((2 * P + 1 - r * x % (2 * P + 1) : ℕ) : K P) := congrArg Nat.cast h
    rw [K_sub (Nat.le_of_lt hlt), K_rx] at e
    rcases K_dom P hp (show ((r : K P) + 1) * x = 0 by linear_combination e) with h1 | h1
    · exact rho_ne_neg hP hr h1
    · exact hxK h1

/-- exactly one of four distinct elements `a, b, p − a, p − b` equals their minimum -/
theorem eqi_four {p a b : ℕ} (ha0 : 0 < a) (ha : a < p) (hb0 : 0 < b) (hb : b < p) (hab : a ≠ b)
    (had : a ≠ p - b) :
    eqi a (min (min a b) (min (p - a) (p - b))) + eqi b (min (min b (p - a)) (min (p - b) (p - (p - a))))
      + eqi (p - a) (min (min (p - a) (p - b)) (min (p - (p - a)) (p - (p - b))))
      + eqi (p - b) (min (min (p - b) a) (min (p - (p - b)) (p - a))) = 1 := by
  have e1 : p - (p - a) = a := by omega
  have e2 : p - (p - b) = b := by omega
  rw [e1, e2]
  generalize hM : min (min a b) (min (p - a) (p - b)) = M
  have m2 : min (min b (p - a)) (min (p - b) a) = M := by omega
  have m3 : min (min (p - a) (p - b)) (min a b) = M := by omega
  have m4 : min (min (p - b) a) (min b (p - a)) = M := by omega
  rw [m2, m3, m4]
  unfold eqi
  split_ifs <;> omega

include hp hP hr in
/-- **exactly one element of each orbit lies in `T`** -/
theorem chi_orbit {x : ℕ} (hx0 : 0 < x) (hx : x < 2 * P + 1) :
    chi P r x + chi P r (r * x % (2 * P + 1)) + chi P r (2 * P + 1 - x)
      + chi P r (2 * P + 1 - r * x % (2 * P + 1)) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := orbit hp hP hr hx0 hx
  unfold chi mn
  rw [h3, h4, h5]
  rw [ind_pos (show 1 ≤ x by omega), ind_pos (show x + 1 ≤ 2 * P + 1 by omega),
    ind_pos (show 1 ≤ r * x % (2 * P + 1) by omega),
    ind_pos (show r * x % (2 * P + 1) + 1 ≤ 2 * P + 1 by omega),
    ind_pos (show 1 ≤ 2 * P + 1 - x by omega), ind_pos (show 2 * P + 1 - x + 1 ≤ 2 * P + 1 by omega),
    ind_pos (show 1 ≤ 2 * P + 1 - r * x % (2 * P + 1) by omega),
    ind_pos (show 2 * P + 1 - r * x % (2 * P + 1) + 1 ≤ 2 * P + 1 by omega)]
  simp only [Nat.one_mul]
  exact eqi_four hx0 hx h1 h2 h6 h7

theorem chi_zero (P r : ℕ) : chi P r 0 = 0 := by
  unfold chi ind; rw [if_neg (by decide)]; rfl

/-! ### Counting: `4·|T| = p − 1` -/

theorem rsum_chi (P r : ℕ) : ∀ n, rsum (fun x => ((chi P r x : ℕ) : ℤ)) n = ((cnt P r n : ℕ) : ℤ)
  | 0 => rfl
  | n + 1 => by rw [rsum_succ, rsum_chi P r n]; change _ = (((cnt P r n + chi P r n : ℕ)) : ℤ); push_cast; ring

theorem rsum_ind : ∀ n, rsum (fun x => ((ind 1 x : ℕ) : ℤ)) (n + 1) = (n : ℤ)
  | 0 => by
    change rsum (fun x => ((ind 1 x : ℕ) : ℤ)) 0 + ((ind 1 0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ)
    unfold ind; rw [if_neg (by decide)]; rfl
  | n + 1 => by
    rw [rsum_succ, rsum_ind n, ind_pos (by omega)]; push_cast; ring

include hp hP hr hrp in
/-- `|T| · 2 = P`, i.e. `4|T| = p − 1` -/
theorem cnt_two : cnt P r (2 * P + 1) * 2 = P := by
  have hr0 := r_pos hP hr
  have hp0 : 0 < 2 * P + 1 := by omega
  have hcr : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) := not_dvd_of_lt hr0 hrp
  have hc2 : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ ((2 * P : ℕ) : ℤ) := not_dvd_of_lt (by omega) (by omega)
  have hc3 : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ ((2 * P + 1 - r : ℕ) : ℤ) := not_dvd_of_lt (by omega) (by omega)
  have e1 := rsum_mulc hp hcr (fun x => ((chi P r x : ℕ) : ℤ))
  have e2 := rsum_mulc hp hc2 (fun x => ((chi P r x : ℕ) : ℤ))
  have e3 := rsum_mulc hp hc3 (fun x => ((chi P r x : ℕ) : ℤ))
  have e4 : rsum (fun x => ((chi P r x : ℕ) : ℤ) + ((chi P r (r * x % (2 * P + 1)) : ℕ) : ℤ)
      + ((chi P r (2 * P * x % (2 * P + 1)) : ℕ) : ℤ)
      + ((chi P r ((2 * P + 1 - r) * x % (2 * P + 1)) : ℕ) : ℤ)) (2 * P + 1)
      = rsum (fun x => ((ind 1 x : ℕ) : ℤ)) (2 * P + 1) := by
    refine rsum_congr _ fun x hx => ?_
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · rw [h0, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero, Nat.zero_mod, chi_zero]
      unfold ind; rw [if_neg (by decide)]; rfl
    · have hm1 : 2 * P * x % (2 * P + 1) = 2 * P + 1 - x := by
        apply K_inj P (Nat.mod_lt _ hp0) (by omega)
        rw [K_mod, K_sub (Nat.le_of_lt hx), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        linear_combination (x : K P) * K_p' P
      have hlt : r * x % (2 * P + 1) < 2 * P + 1 := Nat.mod_lt _ hp0
      obtain ⟨o0, -, -, -, -, -, -⟩ := orbit hp hP hr h0 hx
      have hm2 : (2 * P + 1 - r) * x % (2 * P + 1) = 2 * P + 1 - r * x % (2 * P + 1) := by
        apply K_inj P (Nat.mod_lt _ hp0) (by omega)
        rw [K_mod, K_sub (Nat.le_of_lt hlt), Nat.cast_mul, K_sub (Nat.le_of_lt hrp), K_rx]
        ring
      rw [hm1, hm2, ind_pos (show 1 ≤ x by omega)]
      have := chi_orbit hp hP hr h0 hx
      have e : ((chi P r x + chi P r (r * x % (2 * P + 1)) + chi P r (2 * P + 1 - x)
          + chi P r (2 * P + 1 - r * x % (2 * P + 1)) : ℕ) : ℤ) = ((1 : ℕ) : ℤ) := by rw [this]
      push_cast at e
      exact e
  rw [rsum_add, rsum_add, rsum_add, e1, e2, e3, rsum_ind, rsum_chi] at e4
  omega

/-! ### The unit `(x, y)` and the enumeration -/

theorem unitK (hp : IsPrime (2 * P + 1)) {x : ℕ} (h : x % (2 * P + 1) ≠ 0) :
    (x : K P) * (invp (2 * P + 1) x : K P) = 1 := by
  have e := K_of_dvd P (invp_mul hp x (ndvd_of_mod P h))
  push_cast at e
  linear_combination e

/-- the unit `(x, y)` of `𝔽_p × 𝔽_p` (inverses `x^{p−2}`, `y^{p−2}`), or `1` if `p ∣ xy` -/
def mkU (P : ℕ) (hp : IsPrime (2 * P + 1)) (x y : ℕ) : Un P :=
  if h : x % (2 * P + 1) ≠ 0 ∧ y % (2 * P + 1) ≠ 0 then
    ⟨x, invp (2 * P + 1) x, y, invp (2 * P + 1) y, unitK hp h.1, unitK hp h.2⟩
  else uone

theorem mkU_ab {x y : ℕ} (h1 : 0 < x) (h2 : x < 2 * P + 1) (h3 : 0 < y) (h4 : y < 2 * P + 1) :
    (mkU P hp x y).a = x ∧ (mkU P hp x y).b = y := by
  unfold mkU
  rw [dif_pos ⟨mod_ne_of P h1 h2, mod_ne_of P h3 h4⟩]
  exact ⟨rfl, rfl⟩

/-- **the enumeration of `G`**: `k ↦ (enT (k / 2P), k % 2P + 1)` -/
def en (P r : ℕ) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (hp : IsPrime (2 * P + 1)) (k : ℕ) :
    G P r hr :=
  G.mk (mkU P hp (enT P r (k / (2 * P))) (k % (2 * P) + 1))

theorem unit_ne {a a' : K P} (h : a * a' = 1) (hP : 1 ≤ P) : a ≠ 0 := fun h0 =>
  K_one_ne P hP (by rw [← h, h0, zero_mul])

theorem val_pos {a a' : K P} (h : a * a' = 1) (hP : 1 ≤ P) : 0 < a.val := by
  rcases Nat.eq_zero_or_pos a.val with h0 | h0
  · exfalso; apply unit_ne h hP; rw [← K_val P a, h0, Nat.cast_zero]
  · exact h0

include hp hP hr hrp in
theorem en_hit {u : Un P} {a j : ℕ} (ha : IsT P r a) (hcast : (a : K P) = (r : K P) ^ j * u.a) :
    ∃ k, k < P * P ∧ en P r hr hp k = G.mk u := by
  have hρ := rho_sq P hr
  obtain ⟨ha1, ha2, -⟩ := isT_bounds ha
  have hc2 := cnt_two hp hP hr hrp
  -- the second coordinate
  have hw : ((-(r : K P)) ^ j * u.b) * (((-(r : K P)) ^ j) ^ 3 * u.b') = 1 := by
    linear_combination ((-(r : K P)) ^ j) ^ 4 * u.hb + npow4k hρ j
  have hy0 := val_pos hw hP
  have hy1 : ((-(r : K P)) ^ j * u.b).val < 2 * P + 1 := ZMod.val_lt _
  generalize hy : ((-(r : K P)) ^ j * u.b).val = y at hy0 hy1
  have hyK : (y : K P) = (-(r : K P)) ^ j * u.b := by rw [← hy, K_val]
  -- the index
  have hq : cnt P r a < cnt P r (2 * P + 1) := by
    have := cnt_mono P r (show a + 1 ≤ 2 * P + 1 by omega)
    rw [cnt_succ_T ha] at this; omega
  refine ⟨2 * P * cnt P r a + (y - 1), ?_, ?_⟩
  · have h1 : 2 * P * cnt P r a + (y - 1) < 2 * P * (cnt P r a + 1) := by
      rw [Nat.mul_succ]; omega
    have h2 : 2 * P * (cnt P r a + 1) ≤ 2 * P * cnt P r (2 * P + 1) := Nat.mul_le_mul_left _ hq
    have h3 : 2 * P * cnt P r (2 * P + 1) = P * P := by
      generalize cnt P r (2 * P + 1) = c at hc2 ⊢; rw [← hc2]; ring
    omega
  · have hd : (2 * P * cnt P r a + (y - 1)) / (2 * P) = cnt P r a := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hm : (2 * P * cnt P r a + (y - 1)) % (2 * P) + 1 = y := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
    unfold en
    rw [hd, hm, enT_of ha hq]
    obtain ⟨e1, e2⟩ := mkU_ab hp (P := P) (x := a) (y := y) (by omega) ha2 hy0 hy1
    symm
    exact G.sound ⟨j, by rw [e1, hcast], by rw [e2, hyK]⟩

include hp hP hr hrp in
/-- **surjectivity** -/
theorem en_surj (g : G P r hr) : ∃ k, k < P * P ∧ en P r hr hp k = g := by
  obtain ⟨u, rfl⟩ := G.exists_mk g
  have hρ := rho_sq P hr
  have hx0 := val_pos u.ha hP
  have hx1 : u.a.val < 2 * P + 1 := ZMod.val_lt _
  have hxK : ((u.a.val : ℕ) : K P) = u.a := K_val P u.a
  generalize u.a.val = x at hx0 hx1 hxK
  obtain ⟨o0, o1, -, -, -, -, -⟩ := orbit hp hP hr hx0 hx1
  have hsum := chi_orbit hp hP hr hx0 hx1
  have l1 := chi_le P r x
  have l2 := chi_le P r (r * x % (2 * P + 1))
  have l3 := chi_le P r (2 * P + 1 - x)
  have l4 := chi_le P r (2 * P + 1 - r * x % (2 * P + 1))
  by_cases c1 : chi P r x = 1
  · exact en_hit hp hP hr hrp (j := 0) c1 (by rw [hxK, pow_zero, one_mul])
  · by_cases c2 : chi P r (r * x % (2 * P + 1)) = 1
    · exact en_hit hp hP hr hrp (j := 1) c2 (by rw [K_rx, hxK, pow_one])
    · by_cases c3 : chi P r (2 * P + 1 - x) = 1
      · exact en_hit hp hP hr hrp (j := 2) c3
          (by rw [K_sub (Nat.le_of_lt hx1), hxK]; linear_combination (-u.a) * hρ)
      · have c4 : chi P r (2 * P + 1 - r * x % (2 * P + 1)) = 1 := by omega
        exact en_hit hp hP hr hrp (j := 3) c4
          (by rw [K_sub (Nat.le_of_lt o1), K_rx, hxK]; linear_combination (-((r : K P) * u.a)) * hρ)

include hp hP hr hrp in
/-- two elements of `T` in the same `⟨r⟩`-orbit are equal -/
theorem T_orbit {a a' j : ℕ} (ha : IsT P r a) (ha' : IsT P r a') (h : (a' : K P) = (r : K P) ^ j * a) :
    a' = a := by
  have hρ := rho_sq P hr
  obtain ⟨ha1, ha2, -⟩ := isT_bounds ha
  obtain ⟨hb1, hb2, -⟩ := isT_bounds ha'
  obtain ⟨o0, o1, -, -, -, -, -⟩ := orbit hp hP hr ha1 ha2
  have hsum := chi_orbit hp hP hr ha1 ha2
  rw [ha] at hsum
  rw [pow_mod4 _ (pow4 hρ) j] at h
  rcases mod4_cases j with hj | hj | hj | hj <;> rw [hj] at h
  · exact K_inj P hb2 ha2 (by rw [h, pow_zero, one_mul])
  · have e : a' = r * a % (2 * P + 1) := K_inj P hb2 o1 (by rw [h, K_rx, pow_one])
    rw [← e, ha'] at hsum; omega
  · have e : a' = 2 * P + 1 - a := K_inj P hb2 (by omega)
      (by rw [h, K_sub (Nat.le_of_lt ha2)]; linear_combination (a : K P) * hρ)
    rw [← e, ha'] at hsum; omega
  · have e : a' = 2 * P + 1 - r * a % (2 * P + 1) := K_inj P hb2 (by omega)
      (by rw [h, K_sub (Nat.le_of_lt o1), K_rx]; linear_combination ((r : K P) * a) * hρ)
    rw [← e, ha'] at hsum; omega

include hp hP hr in
/-- `ρ^j = 1` forces `(−ρ)^j = 1` (`ρ` has order `4`) -/
theorem npow_of_pow {j : ℕ} (h : (r : K P) ^ j = 1) : (-(r : K P)) ^ j = 1 := by
  have hρ := rho_sq P hr
  rw [pow_mod4 _ (pow4 hρ) j] at h
  rw [pow_mod4 _ (npow4 hρ) j]
  rcases mod4_cases j with hj | hj | hj | hj <;> rw [hj] at h ⊢
  · rw [pow_zero]
  · exact absurd (by rw [pow_one] at h; rw [h, sub_self]) (rho_ne_one hP hr)
  · exact absurd (by linear_combination hρ - h) (K_two_ne P hP)
  · exact absurd (by linear_combination (-1 : K P) * h + (r : K P) * hρ) (rho_ne_neg hP hr)

include hp hP hr hrp in
/-- **injectivity on `[0, P²)`** -/
theorem en_inj {k k' : ℕ} (hk : k < P * P) (hk' : k' < P * P) (h : en P r hr hp k = en P r hr hp k') :
    k = k' := by
  have hc2 := cnt_two hp hP hr hrp
  have h2P : 0 < 2 * P := by omega
  have hN : P * P = cnt P r (2 * P + 1) * (2 * P) := by
    generalize cnt P r (2 * P + 1) = c at hc2 ⊢; rw [← hc2]; ring
  have hq : k / (2 * P) < cnt P r (2 * P + 1) := (Nat.div_lt_iff_lt_mul h2P).2 (by omega)
  have hq' : k' / (2 * P) < cnt P r (2 * P + 1) := (Nat.div_lt_iff_lt_mul h2P).2 (by omega)
  obtain ⟨t1, t2, t3⟩ := enT_spec hq
  obtain ⟨s1, s2, s3⟩ := enT_spec hq'
  obtain ⟨b1, -, -⟩ := isT_bounds t2
  obtain ⟨c1, -, -⟩ := isT_bounds s2
  have hy : k % (2 * P) < 2 * P := Nat.mod_lt _ h2P
  have hy' : k' % (2 * P) < 2 * P := Nat.mod_lt _ h2P
  obtain ⟨e1, e2⟩ := mkU_ab hp (x := enT P r (k / (2 * P))) (y := k % (2 * P) + 1) b1 t1 (by omega) (by omega)
  obtain ⟨f1, f2⟩ := mkU_ab hp (x := enT P r (k' / (2 * P))) (y := k' % (2 * P) + 1) c1 s1 (by omega)
    (by omega)
  obtain ⟨j, hj1, hj2⟩ := G.exact h
  rw [e1, f1] at hj1
  rw [e2, f2] at hj2
  have hT := T_orbit hp hP hr hrp t2 s2 hj1
  rw [hT] at hj1
  have hρj : (r : K P) ^ j = 1 := by
    have hz := K_ne_zero P b1 t1
    rcases K_dom P hp (show ((r : K P) ^ j - 1) * (enT P r (k / (2 * P)) : K P) = 0 by
      linear_combination -hj1) with h0 | h0
    · linear_combination h0
    · exact absurd h0 hz
  rw [npow_of_pow hp hP hr hρj, one_mul] at hj2
  have hyy : k' % (2 * P) + 1 = k % (2 * P) + 1 := K_inj P (by omega) (by omega) hj2
  have hqq : k' / (2 * P) = k / (2 * P) := by rw [← s3, ← t3, hT]
  rw [← Nat.div_add_mod k (2 * P), ← Nat.div_add_mod k' (2 * P), hqq]
  omega

/-- linear search -/
def srch (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | N + 1 => if f N = true then N else srch f N

theorem srch_spec (f : ℕ → Bool) : ∀ N, (∃ k, k < N ∧ f k = true) → srch f N < N ∧ f (srch f N) = true
  | 0, ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero k)
  | N + 1, ⟨k, hk, hf⟩ => by
    by_cases h : f N = true
    · rw [srch, if_pos h]; exact ⟨Nat.lt_succ_self N, h⟩
    · rw [srch, if_neg h]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | h'
      · obtain ⟨b1, b2⟩ := srch_spec f N ⟨k, h', hf⟩
        exact ⟨Nat.lt_succ_of_lt b1, b2⟩
      · exact absurd (h' ▸ hf) h

include hP hr hrp in
theorem one_isT : IsT P r 1 := by
  have hr0 := r_pos hP hr
  have hlt : r * 1 % (2 * P + 1) < 2 * P + 1 := Nat.mod_lt _ (by omega)
  have hpos : 1 ≤ r * 1 % (2 * P + 1) := by rw [Nat.mul_one, Nat.mod_eq_of_lt hrp]; omega
  refine isT_of (le_refl 1) (by omega) ?_
  unfold mn
  omega

include hp hP hr hrp in
theorem enT_zero : enT P r 0 = 1 := by
  have h1 := one_isT hP hr hrp
  have hc : cnt P r 1 = 0 := by show 0 + chi P r 0 = 0; rw [chi_zero]
  have hlt : cnt P r 1 < cnt P r (2 * P + 1) := by
    have := cnt_mono P r (show 1 + 1 ≤ 2 * P + 1 by omega)
    rw [cnt_succ_T h1] at this; omega
  have := enT_of h1 hlt
  rwa [hc] at this

/-! ### `1 + i` and its order -/

theorem phi_unit (P r : ℕ) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (s : K P) (hs : s * s = 1) :
    (1 + s * (r : K P)) * ((1 - s * (r : K P)) * ((P : K P) + 1)) = 1 := by
  linear_combination (-((P : K P) + 1)) * (s * s) * rho_sq P hr + K_p' P + ((P : K P) + 1) * hs

/-- `1 + i ↦ (1 + r, 1 − r)` in CRT coordinates -/
def phiU (P r : ℕ) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) : Un P :=
  ⟨1 + r, (1 - r) * ((P : K P) + 1), 1 - r, (1 + r) * ((P : K P) + 1),
    by have := phi_unit P r hr 1 (mul_one 1); simp only [one_mul] at this; exact this,
    by have := phi_unit P r hr (-1) (by ring); linear_combination this⟩

/-- the class of `1 + i` -/
def phi (P r : ℕ) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) : G P r hr := G.mk (phiU P r hr)

include hp hP hr hrp in
/-- **`(1 + i)^{2(p−1)} = 1` in `G`** (Fermat: `(1 ± r)⁴ = (2r)²`, `(2r)^{p−1} = 1`) -/
theorem phi_pow : phi P r hr ^ (4 * P) = 1 := by
  have hρ := rho_sq P hr
  have hr0 := r_pos hP hr
  have hnd : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ (2 * r : ℤ) := by
    intro hd
    rcases zdvd_mul hp 2 r hd with h | h
    · exact not_dvd_of_lt (p := 2 * P + 1) (x := 2) (by decide) (by omega) h
    · exact not_dvd_of_lt hr0 hrp h
  have hf := K_of_dvd P (flt_unit hp (2 * r : ℤ) hnd)
  have hpm : 2 * P + 1 - 1 = 2 * P := by omega
  rw [hpm] at hf
  push_cast at hf
  have h2 : (2 * (r : K P)) ^ (2 * P) = 1 := by linear_combination hf
  have hA : (1 + (r : K P)) ^ (4 * P) = 1 := by
    rw [show 4 * P = 2 * (2 * P) by ring, pow_mul,
      show (1 + (r : K P)) ^ 2 = 2 * (r : K P) by linear_combination hρ, h2]
  have hB : (1 - (r : K P)) ^ (4 * P) = 1 := by
    rw [show 4 * P = 2 * (2 * P) by ring, pow_mul,
      show (1 - (r : K P)) ^ 2 = -(2 * (r : K P)) by linear_combination hρ, pow_mul,
      neg_sq, ← pow_mul, h2]
  unfold phi
  rw [G.mk_pow, G.one_def]
  exact G.sound (rel0 (by rw [G.upow_a]; exact hA.symm) (by rw [G.upow_b]; exact hB.symm))

end enum

/-- **the enumeration of `G = (𝒪/p)^×/μ₄`**, `n = P² = (p − 1)²/4` -/
def enumG (P r : ℕ) (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (hrp : r < 2 * P + 1) : Enum (G P r hr) where
  n := P * P
  en := en P r hr hp
  ix g := srch (fun k => decide (en P r hr hp k = g)) (P * P)
  ix_lt g := by
    obtain ⟨k, hk, he⟩ := en_surj hp hP hr hrp g
    exact (srch_spec (fun k => decide (en P r hr hp k = g)) _ ⟨k, hk, decide_eq_true he⟩).1
  en_ix g := by
    obtain ⟨k, hk, he⟩ := en_surj hp hP hr hrp g
    exact of_decide_eq_true (srch_spec (fun k => decide (en P r hr hp k = g)) _ ⟨k, hk, decide_eq_true he⟩).2
  ix_en k hk := by
    obtain ⟨b1, b2⟩ := srch_spec (fun k' => decide (en P r hr hp k' = en P r hr hp k)) (P * P)
      ⟨k, hk, decide_eq_true rfl⟩
    exact en_inj hp hP hr hrp b1 hk (of_decide_eq_true b2)
  en_zero := by
    change G.mk (mkU P hp (enT P r (0 / (2 * P))) (0 % (2 * P) + 1)) = G.mk uone
    rw [Nat.zero_div, Nat.zero_mod, enT_zero hp hP hr hrp]
    obtain ⟨e1, e2⟩ := mkU_ab hp (P := P) (x := 1) (y := 1) (by decide) (by omega) (by decide) (by omega)
    exact G.sound (rel0 (by rw [e1, Nat.cast_one]; rfl) (by rw [e2, Nat.cast_one]; rfl))


end TDLean.Millennium.HeckeC3GroupG

/-! ## Axiom guards -/
open TDLean.Millennium.HeckeC3GroupG

/-- info: 'TDLean.Millennium.HeckeC3GroupG.mem_glE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_glE

/-- info: 'TDLean.Millennium.HeckeC3GroupG.K_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms K_dom

/-- info: 'TDLean.Millennium.HeckeC3GroupG.G.instDecEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms G.instDecEq

/-- info: 'TDLean.Millennium.HeckeC3GroupG.G.instCommGroup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms G.instCommGroup

/-- info: 'TDLean.Millennium.HeckeC3GroupG.G.bar_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms G.bar_mul

/-- info: 'TDLean.Millennium.HeckeC3GroupG.G.act_simply_transitive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms G.act_simply_transitive

/-- info: 'TDLean.Millennium.HeckeC3GroupG.cnt_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cnt_two

/-- info: 'TDLean.Millennium.HeckeC3GroupG.en_surj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms en_surj

/-- info: 'TDLean.Millennium.HeckeC3GroupG.en_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms en_inj

/-- info: 'TDLean.Millennium.HeckeC3GroupG.enumG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms enumG

/-- info: 'TDLean.Millennium.HeckeC3GroupG.phi_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phi_pow
