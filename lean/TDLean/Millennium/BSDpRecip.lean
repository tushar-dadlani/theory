import TDLean.Millennium.BSD41Recip
import TDLean.Constructive.CxBSDpDefs

/-!
# Quadratic reciprocity `(q/p) = (p/q)` for `q ≡ 1 (mod 4)`, symbolic in `p` and `q`, choice-free

For distinct odd primes `p, q` with `q ≡ 1 (mod 4)`: **`legP_recip`**: `leg p q = leg q p`. No tables:
everything is a function of the parameters.

Proof by the quadratic Gauss sum in the group ring `ℤ[C_q]` (`GRP q`: functions `ℤ/q → ℤ` with
cyclic convolution, a mathlib `CommRing`, choice-free; sums `zsP` via the generic `gs41`):
`G = Σ_t (t/q) e_t` has `G² = q e₀ − N` (`N = Σ_t e_t`), because the coefficient of `e_m` is the
Jacobi sum `Σ_s (s(m − s)/q) = (−1/q) Σ_s (s(s − m)/q)`, which is `q − 1` at `m = 0` (`sum_leg_sq`)
and `−1` otherwise (`sum_leg_shift`), with `(−1/q) = 1` (`leg_neg_one`); and `N G = 0` (`sum_leg`).
So `G^{2m+1} = q^m G`. Reducing mod `p` (`crPP q p`), the axiom-free Frobenius `CR.frob` gives
`G^p ≡ Σ_t (t/q) e_{pt}`, whose coefficient of `e₁` is `(p⁻¹/q) = (p/q)`. Comparing the
coefficients of `e₁`, `q^{(p−1)/2} ≡ (p/q) (mod p)`, and Euler's criterion (`euler_leg`) gives
`(q/p) ≡ (p/q) (mod p)`; both lie in `{−1, 0, 1}`, so they are equal.

Also **`leg_chiP`**: `leg p r = Cx.chiP p (r % p)` (the constructive Euler-criterion symbol of
`CxBSDpDefs`), for every odd prime `p`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.PureReal (CR)

/-! ## 1. Sums over `ℤ/q` -/

theorem gs41_sumZ (f : ℕ → ℤ) : ∀ n, gs41 f n = sumZ f n
  | 0 => rfl
  | n + 1 => by
    show gs41 f n + f n = sumZ f n + f n
    rw [gs41_sumZ f n]

/-- `Σ_{t ∈ ℤ/q} f t`. -/
def zsP {M : Type*} [AddCommMonoid M] (q : ℕ) (f : ZMod q → M) : M :=
  gs41 (fun i => f (i : ZMod q)) q

section ZSum

variable {M : Type*} [AddCommMonoid M] {q : ℕ}

theorem zsP_congr {f g : ZMod q → M} (h : ∀ t, f t = g t) : zsP q f = zsP q g :=
  gs41_congr q fun _ _ => h _

theorem zsP_add (f g : ZMod q → M) : zsP q (fun t => f t + g t) = zsP q f + zsP q g :=
  gs41_add _ _ q

theorem zsP_zero' : zsP q (fun _ : ZMod q => (0 : M)) = 0 := gs41_zero q fun _ _ => rfl

variable [NeZero q]

theorem castP_eq_iff {i : ℕ} (hi : i < q) (t : ZMod q) : (i : ZMod q) = t ↔ i = t.val := by
  constructor
  · intro h; rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  · intro h; rw [h, ZMod.natCast_zmod_val]

/-- `Σ_t [t = t₀] f t = f t₀`. -/
theorem zsP_single (f : ZMod q → M) (t0 : ZMod q) :
    zsP q (fun t => if t = t0 then f t else 0) = f t0 := by
  unfold zsP
  rw [gs41_one (i0 := t0.val) q (ZMod.val_lt t0) fun i hi hne => by
    dsimp only; rw [if_neg (fun h => hne ((castP_eq_iff hi t0).mp h))]]
  dsimp only
  rw [ZMod.natCast_zmod_val, if_pos rfl]

theorem zsP_single' (f : ZMod q → M) (t0 : ZMod q) :
    zsP q (fun t => if t0 = t then f t else 0) = f t0 := by
  rw [← zsP_single f t0]
  exact zsP_congr fun t => by
    by_cases h : t = t0
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

theorem zsP_swap (F : ZMod q → ZMod q → M) :
    zsP q (fun s => zsP q (fun t => F s t)) = zsP q (fun t => zsP q (fun s => F s t)) :=
  gs41_swap (fun i j => F (i : ZMod q) (j : ZMod q)) q q

/-- **A sum over `ℤ/q` is invariant under a bijection.** -/
theorem zsP_perm (f : ZMod q → M) (e e' : ZMod q → ZMod q) (h1 : ∀ t, e' (e t) = t)
    (h2 : ∀ u, e (e' u) = u) : zsP q (fun t => f (e t)) = zsP q f := by
  calc zsP q (fun t => f (e t))
      = zsP q (fun t => zsP q (fun u => if u = e t then f u else 0)) :=
        zsP_congr fun t => (zsP_single f (e t)).symm
    _ = zsP q (fun u => zsP q (fun t => if u = e t then f u else 0)) := zsP_swap _
    _ = zsP q (fun u => zsP q (fun t => if t = e' u then f u else 0)) := by
        refine zsP_congr fun u => zsP_congr fun t => ?_
        by_cases h : t = e' u
        · rw [if_pos h, if_pos (by rw [h, h2])]
        · rw [if_neg h, if_neg (fun h' => h (by rw [h', h1]))]
    _ = zsP q f := zsP_congr fun u => zsP_single (fun _ => f u) (e' u)

end ZSum

theorem zsP_mul_left {q : ℕ} (c : ℤ) (f : ZMod q → ℤ) : zsP q (fun t => c * f t) = c * zsP q f :=
  gs41_mul_left c _ q

theorem zsP_mul_right {q : ℕ} (c : ℤ) (f : ZMod q → ℤ) : zsP q (fun t => f t * c) = zsP q f * c := by
  rw [mul_comm, ← zsP_mul_left]; exact zsP_congr fun t => mul_comm _ _

/-! ## 2. The group ring `ℤ[C_q] = ℤ[ℤ/q]` -/

/-- Elements of `ℤ[ℤ/q]`, as coefficient functions. -/
@[ext] structure GRP (q : ℕ) where
  c : ZMod q → ℤ

namespace GRP

variable {q : ℕ}

instance : Zero (GRP q) := ⟨⟨fun _ => 0⟩⟩
instance : One (GRP q) := ⟨⟨fun t => if t = 0 then 1 else 0⟩⟩
instance : Add (GRP q) := ⟨fun x y => ⟨fun t => x.c t + y.c t⟩⟩
instance : Neg (GRP q) := ⟨fun x => ⟨fun t => -x.c t⟩⟩
/-- Cyclic convolution. -/
instance : Mul (GRP q) := ⟨fun x y => ⟨fun s => zsP q (fun t => x.c t * y.c (s - t))⟩⟩

theorem ext' {x y : GRP q} (h : ∀ s, x.c s = y.c s) : x = y := GRP.ext (funext h)

theorem zero_c (t : ZMod q) : (0 : GRP q).c t = 0 := rfl
theorem one_c (t : ZMod q) : (1 : GRP q).c t = if t = 0 then 1 else 0 := rfl
theorem add_c (x y : GRP q) (t : ZMod q) : (x + y).c t = x.c t + y.c t := rfl
theorem neg_c (x : GRP q) (t : ZMod q) : (-x).c t = -x.c t := rfl
theorem mul_c (x y : GRP q) (s : ZMod q) :
    (x * y).c s = zsP q (fun t => x.c t * y.c (s - t)) := rfl

variable [NeZero q]

theorem mul_comm' (x y : GRP q) : x * y = y * x := by
  refine ext' fun s => ?_
  rw [mul_c, mul_c, ← zsP_perm (fun t => y.c t * x.c (s - t)) (fun t => s - t) (fun t => s - t)
    (fun t => by ring) (fun t => by ring)]
  exact zsP_congr fun t => by rw [show s - (s - t) = t by ring]; ring

theorem mul_assoc' (x y z : GRP q) : x * y * z = x * (y * z) := by
  refine ext' fun s => ?_
  rw [mul_c, mul_c]
  calc zsP q (fun t => (x * y).c t * z.c (s - t))
      = zsP q (fun t => zsP q (fun u => x.c u * y.c (t - u) * z.c (s - t))) :=
        zsP_congr fun t => by rw [mul_c, ← zsP_mul_right]
    _ = zsP q (fun u => zsP q (fun t => x.c u * y.c (t - u) * z.c (s - t))) := zsP_swap _
    _ = zsP q (fun u => x.c u * (y * z).c (s - u)) := by
        refine zsP_congr fun u => ?_
        rw [mul_c, ← zsP_mul_left]
        rw [← zsP_perm (fun t => x.c u * y.c (t - u) * z.c (s - t)) (fun v => v + u)
          (fun t => t - u) (fun t => by ring) (fun t => by ring)]
        exact zsP_congr fun v => by
          rw [show v + u - u = v by ring, show s - (v + u) = s - u - v by ring]; ring

theorem one_mul' (x : GRP q) : 1 * x = x := by
  refine ext' fun s => ?_
  rw [mul_c]
  rw [zsP_congr (g := fun t => if t = 0 then x.c (s - t) else 0) fun t => by
    rw [one_c, GR41.ite_mul41, one_mul]]
  rw [zsP_single (fun t => x.c (s - t)) 0, sub_zero]

theorem left_distrib' (x y z : GRP q) : x * (y + z) = x * y + x * z := by
  refine ext' fun s => ?_
  rw [mul_c, add_c, mul_c, mul_c, ← zsP_add]
  exact zsP_congr fun t => by rw [add_c]; ring

theorem zero_mul' (x : GRP q) : 0 * x = 0 := by
  refine ext' fun s => ?_
  rw [mul_c, zsP_congr (g := fun _ => 0) fun t => by rw [zero_c, zero_mul], zsP_zero']
  rfl

instance commRing : CommRing (GRP q) where
  add_assoc x y z := by refine ext' fun t => ?_; exact add_assoc _ _ _
  zero_add x := by refine ext' fun t => ?_; exact zero_add _
  add_zero x := by refine ext' fun t => ?_; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by refine ext' fun t => ?_; exact neg_add_cancel _
  add_comm x y := by refine ext' fun t => ?_; exact add_comm _ _
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one x := by rw [mul_comm', one_mul']
  left_distrib := left_distrib'
  right_distrib x y z := by rw [mul_comm', left_distrib', mul_comm' z, mul_comm' z]
  zero_mul := zero_mul'
  mul_zero x := by rw [mul_comm', zero_mul']
  mul_comm := mul_comm'

theorem sub_c (x y : GRP q) (t : ZMod q) : (x - y).c t = x.c t - y.c t := by
  rw [sub_eq_add_neg, add_c, neg_c, ← sub_eq_add_neg]

/-- The monomial `c · e_t`. -/
def mono (c : ℤ) (t : ZMod q) : GRP q := ⟨fun s => if s = t then c else 0⟩

theorem mono_c (c : ℤ) (t s : ZMod q) : (mono c t).c s = if s = t then c else 0 := rfl

theorem mono_mul (c d : ℤ) (s t : ZMod q) : mono c s * mono d t = mono (c * d) (s + t) := by
  refine ext' fun r => ?_
  rw [mul_c]
  rw [zsP_congr (g := fun u => if u = s then c * (mono d t).c (r - u) else 0) fun u => by
    rw [mono_c, GR41.ite_mul41]]
  rw [zsP_single (fun u => c * (mono d t).c (r - u)) s, mono_c, mono_c]
  by_cases h : r = s + t
  · rw [if_pos h, if_pos (by rw [h]; ring)]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h']; ring)), mul_zero]

theorem mono_add (c d : ℤ) (t : ZMod q) : mono c t + mono d t = mono (c + d) t := by
  refine ext' fun s => ?_; rw [add_c, mono_c, mono_c, mono_c, GR41.ite_add41]

theorem mono_one : (mono 1 0 : GRP q) = 1 := rfl

theorem mono_zero (t : ZMod q) : (mono 0 t : GRP q) = 0 := by
  refine ext' fun s => ?_; rw [mono_c, ite_self]; rfl

theorem mono_pow (c : ℤ) (t : ZMod q) :
    ∀ n : ℕ, mono c t ^ n = mono (c ^ n) ((n : ZMod q) * t)
  | 0 => by rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul]; rfl
  | n + 1 => by
    rw [pow_succ, mono_pow c t n, mono_mul, pow_succ]
    congr 1; rw [Nat.cast_succ]; ring

theorem natCast_eq_mono : ∀ n : ℕ, ((n : ℕ) : GRP q) = mono (n : ℤ) 0
  | 0 => by rw [Nat.cast_zero, Nat.cast_zero, mono_zero]
  | n + 1 => by rw [Nat.cast_succ, natCast_eq_mono n, ← mono_one, mono_add, Nat.cast_succ]

/-- `(c e₀ · x)_s = c x_s`. -/
theorem mono_zero_mul_c (c : ℤ) (x : GRP q) (s : ZMod q) :
    (mono c 0 * x).c s = c * x.c s := by
  rw [mul_c]
  rw [zsP_congr (g := fun u => if u = 0 then c * x.c (s - u) else 0) fun u => by
    rw [mono_c, GR41.ite_mul41]]
  rw [zsP_single (fun u => c * x.c (s - u)) 0, sub_zero]

theorem natCast_mul_c (n : ℕ) (x : GRP q) (s : ZMod q) : ((n : GRP q) * x).c s = n * x.c s := by
  rw [natCast_eq_mono, mono_zero_mul_c]

/-- Coefficients of a finite sum. -/
theorem gs_c (f : ℕ → GRP q) (s : ZMod q) :
    ∀ n, (gs41 f n).c s = gs41 (fun i => (f i).c s) n
  | 0 => rfl
  | n + 1 => by
    show (gs41 f n + f n).c s = gs41 _ n + (f n).c s
    rw [add_c, gs_c f s n]

theorem zsP_c (f : ZMod q → GRP q) (s : ZMod q) : (zsP q f).c s = zsP q (fun t => (f t).c s) :=
  gs_c _ s q

/-- Every element is `Σ_t x_t e_t`. -/
theorem eq_sum (x : GRP q) : x = zsP q (fun t => mono (x.c t) t) := by
  refine ext' fun s => ?_
  rw [zsP_c]
  exact (zsP_single' (fun t => x.c t) s).symm

end GRP

/-! ## 3. Residues and the Legendre symbol -/

/-- `(m − i).val ≡ m.val − i (mod q)`. -/
theorem valP_sub {q : ℕ} [NeZero q] (m : ZMod q) {i : ℕ} (hi : i < q) :
    Cg q ((m - (i : ZMod q)).val : ℤ) ((m.val : ℤ) - i) := by
  have e : m.val = ((m - (i : ZMod q)).val + i) % q := by
    have h := ZMod.val_add (m - (i : ZMod q)) (i : ZMod q)
    rw [sub_add_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt hi] at h
    exact h
  obtain ⟨k, hk⟩ := cast_nat_mod ((m - (i : ZMod q)).val + i) q
  rw [← e] at hk
  push_cast at hk
  exact ⟨k, by linear_combination -hk⟩

theorem oneP_val {q : ℕ} (h2 : 2 ≤ q) : (1 : ZMod q).val = 1 := by
  rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- `r i = 1` in `ℤ/q` iff `q ∣ r i − 1`. -/
theorem mulP_one_iff {q : ℕ} [NeZero q] (h2 : 2 ≤ q) (r i : ℕ) :
    (1 : ZMod q) = (r : ZMod q) * (i : ZMod q) ↔ (q : ℤ) ∣ (r : ℤ) * i - 1 := by
  rw [← Nat.cast_mul]
  obtain ⟨k, hk⟩ := cast_nat_mod (r * i) q
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [oneP_val h2, ZMod.val_natCast] at hv
    rw [← hv] at hk
    push_cast at hk
    exact ⟨k, by linear_combination -hk⟩
  · intro ⟨l, hl⟩
    have h1 : r * i % q = 1 := eq_of_dvd_lt (Nat.mod_lt _ (by omega)) (by omega)
      ⟨l - k, by push_cast at hk ⊢; linear_combination hk + hl⟩
    apply ZMod.val_injective q
    rw [oneP_val h2, ZMod.val_natCast, h1]

/-- `ζ ∈ {−1, 0, 1} ⇒ ζ^{2k+1} = ζ`. -/
theorem pow_odd_small {z : ℤ} (h1 : -1 ≤ z) (h2 : z ≤ 1) (k : ℕ) : z ^ (2 * k + 1) = z := by
  by_cases h0 : z = 0
  · rw [h0, zero_pow (Nat.succ_ne_zero _)]
  by_cases hz : z = 1
  · rw [hz, one_pow]
  have hm : z = -1 := by omega
  rw [hm, neg_one_pow_odd]

/-! ## 4. The Gauss sum `G = Σ_t (t/q) e_t` -/

section Gauss

variable {q : ℕ} [NeZero q]

open GRP

/-- The quadratic Gauss sum of `ℤ/q`. -/
def GP (q : ℕ) : GRP q := ⟨fun t => leg q (t.val : ℤ)⟩

/-- `N = Σ_t e_t`. -/
def NP (q : ℕ) : GRP q := ⟨fun _ => 1⟩

theorem GP_c (t : ZMod q) : (GP q).c t = leg q (t.val : ℤ) := rfl

/-- `Σ_t (t/q) = 0`. -/
theorem zsP_leg (hq : IsPrime q) : zsP q (fun t : ZMod q => leg q (t.val : ℤ)) = 0 := by
  unfold zsP
  rw [gs41_sumZ]
  refine Eq.trans (sumZ_congr q fun i hi => ?_) (sum_leg hq)
  dsimp only
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]

/-- **`N G = 0`**. -/
theorem NG (hq : IsPrime q) : NP q * GP q = 0 := by
  refine ext' fun s => ?_
  rw [mul_c, zero_c]
  rw [zsP_congr (g := fun t => (fun u : ZMod q => leg q (u.val : ℤ)) (s - t)) fun t => by
    show 1 * _ = _; rw [one_mul]; rfl]
  rw [zsP_perm (fun u : ZMod q => leg q (u.val : ℤ)) (fun t => s - t) (fun t => s - t)
    (fun t => by ring) (fun t => by ring)]
  exact zsP_leg hq

/-- The Jacobi sum: `Σ_s (s/q)((m − s)/q) = q[m = 0] − 1` for `q ≡ 1 (mod 4)`. -/
theorem jacP (hq : IsPrime q) (h1 : q % 4 = 1) (m : ZMod q) :
    zsP q (fun t => leg q (t.val : ℤ) * leg q ((m - t).val : ℤ)) =
      (if m = 0 then (q : ℤ) else 0) - 1 := by
  have h3 : 3 ≤ q := by have := hq.1; omega
  have hmv := ZMod.val_lt m
  unfold zsP
  rw [gs41_sumZ]
  have e : ∀ i, i < q → leg q (((i : ZMod q)).val : ℤ) * leg q ((m - (i : ZMod q)).val : ℤ)
      = leg q ((i : ℤ) * ((i : ℤ) + -(m.val : ℤ))) := fun i hi => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, ← leg_mul hq h3]
    rw [show (i : ℤ) * ((i : ℤ) + -(m.val : ℤ)) = (-1) * ((i : ℤ) * ((m.val : ℤ) - i)) by ring,
      leg_mul hq h3 (-1), leg_neg_one hq h1, one_mul]
    exact leg_congr q (cg_mul (cg_refl q _) (valP_sub m hi))
  rw [sumZ_congr q e]
  by_cases hm : m = 0
  · rw [if_pos hm]
    have hv : m.val = 0 := by rw [hm, ZMod.val_zero]
    rw [hv]
    have := sum_leg_sq hq h3 0
    refine Eq.trans (sumZ_congr q fun i _ => ?_) this
    congr 1
  · rw [if_neg hm, zero_sub]
    refine sum_leg_shift hq h3 _ ?_
    intro hd
    have h0 : 0 < m.val := by
      rcases Nat.eq_zero_or_pos m.val with h | h
      · exact absurd ((ZMod.val_eq_zero m).mp h) hm
      · exact h
    obtain ⟨k, hk⟩ := hd
    exact not_dvd_of_lt h0 hmv ⟨-k, by linear_combination -hk⟩

/-- **`G² = q e₀ − N`**. -/
theorem GG (hq : IsPrime q) (h1 : q % 4 = 1) : GP q * GP q = mono (q : ℤ) 0 - NP q := by
  refine ext' fun s => ?_
  rw [mul_c, sub_c, mono_c]
  exact jacP hq h1 s

/-- **`G³ = q G`** (as `(q e₀ − N) G = q G`). -/
theorem CG (hq : IsPrime q) : (mono (q : ℤ) 0 - NP q) * GP q = mono (q : ℤ) 0 * GP q := by
  rw [sub_mul, NG hq, sub_zero]

/-- **`G^{2m+1} = q^m G`** in `ℤ[C_q]`, exactly. -/
theorem pow_GP (hq : IsPrime q) (h1 : q % 4 = 1) :
    ∀ m : ℕ, GP q ^ (2 * m + 1) = mono ((q : ℤ) ^ m) 0 * GP q
  | 0 => by rw [pow_one, pow_zero, mono_one, one_mul]
  | m + 1 => by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add, pow_GP hq h1 m, pow_two,
      GG hq h1, mul_assoc, mul_comm (GP q) _, CG hq, ← mul_assoc, mono_mul, zero_add, pow_succ]

/-- `G(Xʳ) = Σ_t (t/q) e_{rt}`. -/
def GmP (q : ℕ) [NeZero q] (r : ZMod q) : GRP q := gs41 (fun i => mono (leg q (i : ℤ)) (r * (i : ZMod q))) q

/-- **The coefficient of `e₁` in `G(Xʳ)` is `(r/q)`**, for `q ∤ r`. -/
theorem GmP_one (hq : IsPrime q) (h3 : 3 ≤ q) {r : ℕ} (hr : ¬ (q : ℤ) ∣ (r : ℤ)) :
    (GmP q (r : ZMod q)).c 1 = leg q (r : ℤ) := by
  have hq0 : 0 < q := by omega
  have hinv := invp_mul hq r hr
  unfold GmP
  rw [gs_c]
  simp only [mono_c]
  rw [gs41_one (i0 := invp q r) q (invp_lt hq0 r) fun i hi hne => by
    rw [if_neg]
    intro h
    obtain ⟨a, ha⟩ := (mulP_one_iff (by omega) r i).mp h
    obtain ⟨b, hb⟩ := hinv
    have hd : (q : ℤ) ∣ (r : ℤ) * ((i : ℤ) - (invp q r : ℤ)) := ⟨a - b, by linear_combination ha - hb⟩
    rcases zdvd_mul hq _ _ hd with h' | h'
    · exact hr h'
    · exact hne (eq_of_dvd_lt hi (invp_lt hq0 r) h')]
  rw [if_pos ((mulP_one_iff (by omega) r _).mpr hinv)]
  rw [← leg_sq_mul hq h3 (r : ℤ) _ hr]
  obtain ⟨b, hb⟩ := hinv
  exact leg_congr q ⟨(r : ℤ) * b, by linear_combination (r : ℤ) * hb⟩

end Gauss

/-! ## 5. Reduction mod `p` and Frobenius -/

namespace GRP

variable {q : ℕ} [NeZero q]

/-- **`ℤ[C_q] / p`**: congruence `x ≡ y ⇔ ∃ z, x − y = p z`. -/
def crPP (q p : ℕ) [NeZero q] : CR (GRP q) where
  eqv x y := ∃ z, x - y = (p : GRP q) * z
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  refl x := ⟨0, by ring⟩
  symm := fun ⟨z, h⟩ => ⟨-z, by linear_combination -h⟩
  trans := fun ⟨z, h⟩ ⟨w, h'⟩ => ⟨z + w, by linear_combination h + h'⟩
  add_resp := fun ⟨z, h⟩ ⟨w, h'⟩ => ⟨z + w, by linear_combination h + h'⟩
  mul_resp := fun {a a' b b'} ⟨z, h⟩ ⟨w, h'⟩ => ⟨z * b + a' * w, by linear_combination b * h + a' * h'⟩
  neg_resp := fun ⟨z, h⟩ => ⟨-z, by linear_combination -h⟩
  add_assoc a b c := ⟨0, by ring⟩
  add_comm a b := ⟨0, by ring⟩
  zero_add a := ⟨0, by ring⟩
  add_neg a := ⟨0, by ring⟩
  mul_assoc a b c := ⟨0, by ring⟩
  mul_comm a b := ⟨0, by ring⟩
  one_mul a := ⟨0, by ring⟩
  mul_add a b c := ⟨0, by ring⟩

theorem ncP (p : ℕ) : ∀ k : ℕ, (crPP q p).nc k = (k : GRP q)
  | 0 => by rw [Nat.cast_zero]; rfl
  | 1 => by rw [Nat.cast_one]; rfl
  | k + 2 => by
    show (crPP q p).nc (k + 1) + 1 = ((k + 2 : ℕ) : GRP q)
    rw [ncP p (k + 1), Nat.cast_succ (k + 1)]

theorem charP' (p : ℕ) : (crPP q p).eqv ((crPP q p).nc p) (crPP q p).zero := by
  rw [ncP]; exact ⟨1, by show (p : GRP q) - 0 = p * 1; ring⟩

theorem pwP (p : ℕ) (x : GRP q) : ∀ n, (crPP q p).pw x n = x ^ n
  | 0 => (pow_zero x).symm
  | n + 1 => by
    show (crPP q p).pw x n * x = x ^ (n + 1)
    rw [pwP p x n, pow_succ]

/-- **Frobenius on finite sums**: `(Σ fᵢ)^p ≡ Σ fᵢ^p (mod p)`. -/
theorem frob_gsP {p : ℕ} (hp : IsPrime p) (f : ℕ → GRP q) : ∀ n,
    (crPP q p).eqv (gs41 f n ^ p) (gs41 (fun i => f i ^ p) n)
  | 0 => by
    obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.1; omega⟩
    have h0 := CR.pw_zero_succ (crPP q p) k
    rw [pwP, ← hk] at h0
    exact h0
  | n + 1 => by
    have h := CR.frob (crPP q p) hp (charP' p) (gs41 f n) (f n)
    rw [pwP, pwP, pwP] at h
    exact (crPP q p).trans h ((crPP q p).add_resp (frob_gsP hp f n) ((crPP q p).refl _))

/-- **Frobenius on the Gauss sum**: `G^p ≡ G(X^p) (mod p)` for an odd prime `p`. -/
theorem frob_GP (hq : IsPrime q) (h3 : 3 ≤ q) {p : ℕ} (hp : IsPrime p) (hodd : p % 2 = 1) :
    (crPP q p).eqv (GP q ^ p) (GmP q (p : ZMod q)) := by
  have e : GP q = gs41 (fun i => mono (leg q (i : ℤ)) (i : ZMod q)) q := by
    rw [eq_sum (GP q)]
    exact gs41_congr q fun i hi => by
      show mono ((GP q).c _) _ = _
      rw [GP_c, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  rw [e]
  refine (crPP q p).trans (frob_gsP hp _ q) ⟨0, ?_⟩
  rw [mul_zero, sub_eq_zero]
  refine gs41_congr q fun i _ => ?_
  rw [mono_pow]
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  have hb := leg_le hq h3 (i : ℤ)
  rw [hk, pow_odd_small hb.1 hb.2]

end GRP

open GRP in
/-- **`q^{(p−1)/2} ≡ (p/q) (mod p)`** for distinct odd primes `p, q`, `q ≡ 1 (mod 4)`. -/
theorem powP_leg {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (h1 : q % 4 = 1) (hodd : p % 2 = 1)
    (hpq : ¬ (q : ℤ) ∣ (p : ℤ)) :
    Cg p ((q : ℤ) ^ ((p - 1) / 2)) (leg q (p : ℤ)) := by
  have h3 : 3 ≤ q := by have := hq.1; omega
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨z, hz⟩ := frob_GP hq h3 hp hodd
  rw [show p = 2 * ((p - 1) / 2) + 1 by omega, pow_GP hq h1, ← show p = 2 * ((p - 1) / 2) + 1 by omega]
    at hz
  have h1' := congrArg (fun x : GRP q => x.c 1) hz
  simp only [sub_c, natCast_mul_c, mono_zero_mul_c, GP_c, GmP_one hq h3 hpq] at h1'
  rw [oneP_val (by omega), Nat.cast_one, leg_one hq h3, Int.mul_one] at h1'
  exact ⟨z.c 1, h1'⟩

/-- A prime dividing a prime is that prime. -/
theorem eq_of_dvd_primeP {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (h : (q : ℤ) ∣ (p : ℤ)) :
    q = p := by
  rcases hp.2 q (Int.ofNat_dvd.mp h) with h' | h'
  · exact absurd h' (by have := hq.1; omega)
  · exact h'

/-- **Quadratic reciprocity, `q ≡ 1 (mod 4)` half**: `(q/p) = (p/q)` for distinct odd primes
`p, q` with `q ≡ 1 (mod 4)`. -/
theorem legP_recip {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 ≤ p) (h1 : q % 4 = 1)
    (hpq : p ≠ q) : leg p (q : ℤ) = leg q (p : ℤ) := by
  have hodd := prime_odd hp hp3
  have hq3 : 3 ≤ q := by have := hq.1; omega
  have a := powP_leg hp hq h1 hodd (fun h => hpq (eq_of_dvd_primeP hp hq h).symm)
  have b := euler_leg hp hp3 (q : ℤ)
  have hd : (p : ℤ) ∣ leg p (q : ℤ) - leg q (p : ℤ) := by
    obtain ⟨x, hx⟩ := a; obtain ⟨y, hy⟩ := b
    exact ⟨x - y, by linear_combination hx - hy⟩
  have l1 := leg_le hp hp3 (q : ℤ)
  have l2 := leg_le hq hq3 (p : ℤ)
  have := small_zero hp3 (by omega) (by omega) hd
  omega

/-! ## 6. The constructive symbol `Cx.chiP` -/

/-- **`leg p r = χ_p(r mod p)`**, the Euler-criterion symbol `Cx.chiP` of `CxBSDpDefs`, for every
odd prime `p`. -/
theorem leg_chiP {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (r : ℕ) :
    leg p (r : ℤ) = TDLean.Constructive.Cx.chiP p (r % p) := by
  have hp0 : 0 < p := by omega
  unfold TDLean.Constructive.Cx.chiP
  rw [Nat.mod_mod]
  obtain ⟨k0, hk0⟩ := cast_nat_mod r p
  by_cases h0 : r % p = 0
  · rw [if_pos h0]
    rw [h0] at hk0
    exact leg_dvd hp ⟨k0, by push_cast at hk0; linear_combination -hk0⟩
  rw [if_neg h0]
  have hu : ¬ (p : ℤ) ∣ (r : ℤ) := fun ⟨c, hc⟩ =>
    not_dvd_of_lt (Nat.pos_of_ne_zero h0) (Nat.mod_lt r hp0) ⟨c - k0, by linear_combination hk0 + hc⟩
  have hl := leg_unit hp h3 (r : ℤ) hu
  -- `x = (r mod p)^k mod p ≡ r^k ≡ leg r`
  have hx : Cg p (((r % p) ^ ((p - 1) / 2) % p : ℕ) : ℤ) (leg p (r : ℤ)) := by
    obtain ⟨k1, hk1⟩ := cast_nat_mod ((r % p) ^ ((p - 1) / 2)) p
    obtain ⟨k2, hk2⟩ := euler_leg hp h3 (r : ℤ)
    obtain ⟨k3, hk3⟩ := cg_pow (show Cg p ((r % p : ℕ) : ℤ) (r : ℤ) from ⟨-k0, by linear_combination hk0⟩)
      ((p - 1) / 2)
    push_cast at hk1 hk3 ⊢
    exact ⟨k3 + k2 - k1, by linear_combination hk1 + hk3 + hk2⟩
  have hlt := Nat.mod_lt ((r % p) ^ ((p - 1) / 2)) hp0
  generalize (r % p) ^ ((p - 1) / 2) % p = x at hx hlt ⊢
  by_cases hx1 : x = 1
  · rw [if_pos hx1]
    rw [hx1] at hx
    rcases hl with h | h
    · exact h
    · rw [h] at hx
      obtain ⟨c, hc⟩ := hx
      exact absurd (not_dvd_small h3 (n := 2) (by decide) (by decide)) (fun hn => hn ⟨c, by
        push_cast at hc; linear_combination hc⟩)
  · rw [if_neg hx1]
    rcases hl with h | h
    · rw [h] at hx
      exact absurd (eq_of_dvd_lt hlt (by omega) (by push_cast; exact hx)) hx1
    · exact h

end TDLean.Millennium.BSD.CF
