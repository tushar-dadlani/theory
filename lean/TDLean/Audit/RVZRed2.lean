/-
  TDLean.Audit.RVZRed2 -- **route T, (H) ⇒ (R) ⇒ (T), piece 2: reindexing finite sums over `(ℤ/N)²`**
  (Classical, Audit only).

  `sq2 N h = Σ_{a, b < N} h a b` for `h : ℤ → ℤ → ℂ`.

  * `sq2_lin`: for `h` periodic mod `N` (`Per2`) and an affine map `x ↦ Mx + t` with an integer matrix `M`
    that has a left inverse mod `N`, `Σ h(Mx + t) = Σ h(x)`;
  * `sq2_mulW`: the case `M` = multiplication by `c ∈ ℤ[ω]` (`ZW`) with `c' c ≡ 1 (mod N)`, `t ∈ ℤ[ω]`;
  * `sum_range_mod3`: `Σ_{a < 3p} [a ≡ r (3)] F a = Σ_{c < p} F (3c + r)`;
  * `sq2_prim`: the classes `x ≡ 1 (mod 3)` of `(ℤ/3p)²` are `x = p + 3y`, `y ∈ (ℤ/p)²`:
    `Σ_{a, b < 3p} [a ≡ 1, b ≡ 0 (3)] G a b = Σ_{c, d < p} G (p + 3c) (3d)` for `G` periodic mod `3p`,
    `p ≡ 1 (mod 3)`.
-/
import TDLean.Audit.RVZRed1
import TDLean.Millennium.BSDSRing

open ComplexConjugate Finset

noncomputable section

namespace RVZRed

open TDLean.Millennium.BSD.SX

set_option linter.unusedSectionVars false

/-- `Σ_{a, b < N} h a b`. -/
def sq2 (N : ℕ) (h : ℤ → ℤ → ℂ) : ℂ := ∑ a ∈ range N, ∑ b ∈ range N, h a b

/-- `h` is periodic mod `N` in both arguments. -/
def Per2 (N : ℕ) (h : ℤ → ℤ → ℂ) : Prop := ∀ a b : ℤ, h a b = h (a % N) (b % N)

theorem sq2_eq_zmod (n : ℕ) (h : ℤ → ℤ → ℂ) :
    sq2 (n + 1) h = ∑ x : ZMod (n + 1) × ZMod (n + 1), h (x.1.val : ℤ) (x.2.val : ℤ) := by
  rw [Fintype.sum_prod_type]
  unfold sq2
  rw [Finset.sum_range]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [Finset.sum_range]
  rfl

theorem zmod_val_cast (n : ℕ) (z : ℤ) : (((z : ZMod (n + 1)).val : ℕ) : ℤ) = z % ((n + 1 : ℕ) : ℤ) :=
  ZMod.val_intCast z

/-- **Affine reindexing** of `Σ_{(ℤ/N)²}`. -/
theorem sq2_lin (n : ℕ) (h : ℤ → ℤ → ℂ) (hper : Per2 (n + 1) h) (α β γ δ t₁ t₂ α' β' γ' δ' : ℤ)
    (h11 : ((α' * α + β' * γ : ℤ) : ZMod (n + 1)) = 1) (h12 : ((α' * β + β' * δ : ℤ) : ZMod (n + 1)) = 0)
    (h21 : ((γ' * α + δ' * γ : ℤ) : ZMod (n + 1)) = 0) (h22 : ((γ' * β + δ' * δ : ℤ) : ZMod (n + 1)) = 1) :
    sq2 (n + 1) (fun a b => h (α * a + β * b + t₁) (γ * a + δ * b + t₂)) = sq2 (n + 1) h := by
  set f : ZMod (n + 1) × ZMod (n + 1) → ZMod (n + 1) × ZMod (n + 1) :=
    fun x => ((α : ZMod (n + 1)) * x.1 + β * x.2 + t₁, (γ : ZMod (n + 1)) * x.1 + δ * x.2 + t₂) with hf
  have hinj : Function.Injective f := by
    intro x y hxy
    simp only [hf, Prod.mk.injEq] at hxy
    obtain ⟨e1, e2⟩ := hxy
    push_cast at h11 h12 h21 h22
    have k1 : x.1 = (α' * α + β' * γ) * x.1 + (α' * β + β' * δ) * x.2 := by rw [h11, h12]; ring
    have k2 : y.1 = (α' * α + β' * γ) * y.1 + (α' * β + β' * δ) * y.2 := by rw [h11, h12]; ring
    have k3 : x.2 = (γ' * α + δ' * γ) * x.1 + (γ' * β + δ' * δ) * x.2 := by rw [h21, h22]; ring
    have k4 : y.2 = (γ' * α + δ' * γ) * y.1 + (γ' * β + δ' * δ) * y.2 := by rw [h21, h22]; ring
    refine Prod.ext ?_ ?_
    · rw [k1, k2]; linear_combination (α' : ZMod (n + 1)) * e1 + (β' : ZMod (n + 1)) * e2
    · rw [k3, k4]; linear_combination (γ' : ZMod (n + 1)) * e1 + (δ' : ZMod (n + 1)) * e2
  have hbij : Function.Bijective f := hinj.bijective_of_finite
  set H : ZMod (n + 1) × ZMod (n + 1) → ℂ := fun x => h (x.1.val : ℤ) (x.2.val : ℤ) with hH
  have key := Equiv.sum_comp (Equiv.ofBijective f hbij) H
  rw [sq2_eq_zmod, sq2_eq_zmod, ← key]
  refine Fintype.sum_congr _ _ fun x => ?_
  simp only [Equiv.ofBijective_apply, hH, hf]
  have c1 : (α : ZMod (n + 1)) * x.1 + β * x.2 + t₁ =
      ((α * (x.1.val : ℤ) + β * (x.2.val : ℤ) + t₁ : ℤ) : ZMod (n + 1)) := by
    push_cast; simp [ZMod.natCast_zmod_val]
  have c2 : (γ : ZMod (n + 1)) * x.1 + δ * x.2 + t₂ =
      ((γ * (x.1.val : ℤ) + δ * (x.2.val : ℤ) + t₂ : ℤ) : ZMod (n + 1)) := by
    push_cast; simp [ZMod.natCast_zmod_val]
  rw [c1, c2, zmod_val_cast, zmod_val_cast, ← hper]

/-- **Reindexing by multiplication** `x ↦ c x + t` in `ℤ[ω]/N`, `c' c ≡ 1 (mod N)`. -/
theorem sq2_mulW (n : ℕ) (h : ℤ → ℤ → ℂ) (hper : Per2 (n + 1) h) (c c' t : ZW)
    (hre : (((c' * c).re : ℤ) : ZMod (n + 1)) = 1) (him : (((c' * c).im : ℤ) : ZMod (n + 1)) = 0) :
    sq2 (n + 1) (fun a b => h (c * ⟨a, b⟩ + t).re (c * ⟨a, b⟩ + t).im) = sq2 (n + 1) h := by
  rw [ZW.re_mul] at hre
  rw [ZW.im_mul] at him
  have := sq2_lin n h hper c.re (-c.im) c.im (c.re - c.im) t.re t.im c'.re (-c'.im) c'.im (c'.re - c'.im)
    (by rw [← hre]; congr 1; ring) (by rw [show (0 : ZMod (n + 1)) = -0 by simp, ← him]; push_cast; ring)
    (by rw [← him]; congr 1; ring)
    (by rw [show (1 : ZMod (n + 1)) = 1 - 0 by simp, ← hre, ← him]; push_cast; ring)
  refine Eq.trans ?_ this
  unfold sq2
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [ZW.re_add, ZW.im_add, ZW.re_mul, ZW.im_mul]
  congr 1 <;> ring

/-- `Σ_{a < 3p} [a ≡ r (3)] F a = Σ_{c < p} F (3c + r)`. -/
theorem sum_range_mod3 (F : ℕ → ℂ) {r : ℕ} (hr : r < 3) :
    ∀ p : ℕ, ∑ a ∈ range (p * 3), (if a % 3 = r then F a else 0) = ∑ c ∈ range p, F (3 * c + r)
  | 0 => by simp
  | p + 1 => by
    rw [show (p + 1) * 3 = p * 3 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_mod3 F hr p, sum_range_succ]
    have e0 : (p * 3) % 3 = 0 := by omega
    have e1 : (p * 3 + 1) % 3 = 1 := by omega
    have e2 : (p * 3 + 1 + 1) % 3 = 2 := by omega
    rw [e0, e1, e2]
    interval_cases r
    · simp only [if_true, show ¬ (1 = 0) by omega, show ¬ (2 = 0) by omega, if_false, add_zero]
      rw [show p * 3 = 3 * p by ring]
    · simp only [show ¬ (0 = 1) by omega, show ¬ (2 = 1) by omega, if_true, if_false, add_zero, zero_add]
      rw [show p * 3 + 1 = 3 * p + 1 by ring]
    · simp only [show ¬ (0 = 2) by omega, show ¬ (1 = 2) by omega, if_true, if_false, add_zero, zero_add]
      rw [show p * 3 + 1 + 1 = 3 * p + 2 by ring]

/-- **The classes `x ≡ 1 (mod 3)` of `(ℤ/3p)²`.** -/
theorem sq2_prim_aux (p : ℕ) (G : ℤ → ℤ → ℂ) :
    sq2 (p * 3) (fun a b => if a % 3 = 1 ∧ b % 3 = 0 then G a b else 0) =
      sq2 p (fun c d => G (3 * c + 1) (3 * d)) := by
  unfold sq2
  have inner : ∀ a : ℕ, ∑ b ∈ range (p * 3), (if (a : ℤ) % 3 = 1 ∧ (b : ℤ) % 3 = 0 then G a b else 0) =
      if a % 3 = 1 then ∑ d ∈ range p, G a (3 * d) else 0 := fun a => by
    by_cases ha : a % 3 = 1
    · have ha' : (a : ℤ) % 3 = 1 := by omega
      rw [if_pos ha]
      have := sum_range_mod3 (fun b => G a b) (r := 0) (by omega) p
      simp only [add_zero] at this
      push_cast at this
      rw [← this]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b % 3 = 0
      · rw [if_pos ⟨ha', by omega⟩, if_pos hb]
      · rw [if_neg (fun h => hb (by omega)), if_neg hb]
    · rw [if_neg ha]
      exact Finset.sum_eq_zero fun b _ => if_neg (fun h => ha (by omega))
  rw [Finset.sum_congr rfl fun a _ => inner a]
  have := sum_range_mod3 (fun a => ∑ d ∈ range p, G a (3 * d)) (r := 1) (by omega) p
  rw [this]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  push_cast; rfl

theorem sq2_prim (p : ℕ) (hp : p % 3 = 1) (G : ℤ → ℤ → ℂ) (hG : Per2 (p * 3) G) :
    sq2 (p * 3) (fun a b => if a % 3 = 1 ∧ b % 3 = 0 then G a b else 0) =
      sq2 p (fun c d => G (p + 3 * c) (3 * d)) := by
  rw [sq2_prim_aux]
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have hper : Per2 (n + 1) (fun c d => G (3 * c + 1) (3 * d)) := fun c d => by
    show G (3 * c + 1) (3 * d) = G (3 * (c % ((n + 1 : ℕ) : ℤ)) + 1) (3 * (d % ((n + 1 : ℕ) : ℤ)))
    have e : ∀ x : ℤ, 3 * (x % ((n + 1 : ℕ) : ℤ)) =
        3 * x + (((n + 1) * 3 : ℕ) : ℤ) * (-(x / ((n + 1 : ℕ) : ℤ))) := fun x => by
      rw [Int.emod_def]; push_cast; ring
    rw [e c, e d, add_right_comm, hG (3 * c + 1 + _) (3 * d + _), Int.add_mul_emod_self_left,
      Int.add_mul_emod_self_left]
    exact hG _ _
  have := sq2_lin n _ hper 1 0 0 1 (((n + 1 : ℕ) : ℤ) / 3) 0 1 0 0 1 (by simp) (by simp) (by simp) (by simp)
  rw [← this]
  unfold sq2
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  refine congrArg₂ G ?_ ?_
  · push_cast; omega
  · ring

end RVZRed
