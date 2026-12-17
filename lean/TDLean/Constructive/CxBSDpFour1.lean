/-
  TDLean.Constructive.CxBSDpFour1 -- **BSD for `E_p : y² = x³ − p²x`: the fibre sums of `χ_p(v² + w²)` along the
  lines `av + bw ≡ t (mod p)`, uniform in the odd prime `p`**, choice-free.

  With `χ = (·/p)` (the Legendre symbol `leg` of `Millennium/BSDGaussLeg`, which agrees with the Euler-criterion
  symbol `Cx.chiP` of `CxBSDpDefs`, `Cx.chiP_legP`) and `A = a² + b²`:
  * **`Cx.sum_leg_sqP`**: `Σ_{y<p} χ(y² + c) = −1` for `p ∤ c` (count the square roots, `#{y : y² ≡ n} = 1 + χ(n)`,
    then `Σ_n χ(n(n + c)) = −1`);
  * **`Cx.fibP_val`**: the fibre sum `fibP p a b t = Σ_{v,w<p, av + bw ≡ t} χ(v² + w²)` is `(p − 1)χ(A)` for
    `t ≡ 0` and `−χ(A)` otherwise. For `p ∤ b` solve for `w`, which leaves `Σ_v χ(Av² − 2atv + t²)`; complete the
    square (`A·(Av² − 2atv + t²) = (Av − at)² + b²t²`) when `p ∤ A`, it is linear in `v` when `p ∣ A`. The case
    `p ∣ b`, `p ∤ a` is the transposed one, and `p ∣ a, b` is `Σ_{v,w} χ(v² + w²) = 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDpDefs
import TDLean.Millennium.BSDGaussLeg
import TDLean.Core.Ring

namespace TDLean.Constructive

namespace Cx

open TDLean.Millennium.BSD.CF
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## The Euler-criterion symbol is the Legendre symbol -/

theorem natmod_castP (x p : Nat) : (((x % p : Nat)) : Int) = (x : Int) % (p : Int) := by
  push_cast; rfl

theorem dvd_natP {p r : Nat} (h : r % p = 0) : (p : Int) ∣ (r : Int) := by
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h
  exact ⟨m, by rw [hm]; push_cast; rfl⟩

theorem not_dvd_natP {p r : Nat} (h : r % p ≠ 0) : ¬ (p : Int) ∣ (r : Int) := by
  intro hd
  have e := Int.emod_eq_zero_of_dvd hd
  rw [← natmod_castP] at e
  omega

/-- **`chiP p r = (r/p)`** for an odd prime `p`. -/
theorem chiP_legP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (r : Nat) : chiP p r = leg p (r : Int) := by
  unfold chiP
  by_cases h0 : r % p = 0
  · rw [if_pos h0, leg_dvd hp (dvd_natP h0)]
  · rw [if_neg h0]
    have hu := not_dvd_natP h0
    have he := euler_leg hp h3 (r : Int)
    have hpow : (((r % p) ^ ((p - 1) / 2) % p : Nat) : Int) = (r : Int) ^ ((p - 1) / 2) % p := by
      rw [← Nat.pow_mod, natmod_castP]; push_cast; rfl
    have hl := leg_unit hp h3 _ hu
    generalize (r % p) ^ ((p - 1) / 2) % p = X at hpow ⊢
    generalize (r : Int) ^ ((p - 1) / 2) = Y at hpow he
    rcases hl with h | h
    · rw [h] at he ⊢
      have h1 := (emod_eq_iff p Y 1 (by decide) (by omega)).mpr he
      generalize Y % (p : Int) = Z at hpow h1
      rw [if_pos (by omega)]
    · rw [h] at he ⊢
      rw [if_neg (fun h1 => ?_)]
      have h2 : Y % (p : Int) = 1 := by rw [← hpow, h1]; rfl
      obtain ⟨c1, hc1⟩ := (emod_eq_iff p Y 1 (by decide) (by omega)).mp h2
      obtain ⟨c2, hc2⟩ := he
      exact not_dvd_small h3 (n := 2) (by decide) (by decide) ⟨c2 - c1, by ilinear_combination hc2 - hc1⟩

/-! ## Counting square roots -/

theorem indZ_eqP (b : Bool) : ((TDLean.Millennium.BSD.CF.ind b : Nat) : Int) = if b then 1 else 0 := by
  cases b <;> rfl

/-- `Σ_{y<p} G(y²) = Σ_{n<p} #{y : y² ≡ n}·G(n)` for `p`-periodic `G`. -/
theorem sum_sq_fibP {p : Nat} (hp0 : 0 < p) (G : Int → Int) (hG : ∀ z, G z = G (z % p)) :
    sumZ (fun y => G ((y : Int) ^ 2)) p = sumZ (fun n => (sqc p (n : Int) : Int) * G n) p := by
  have inner : ∀ y, y < p → G ((y : Int) ^ 2) =
      sumZ (fun n => (if zmodz p ((y : Int) ^ 2 - (n : Nat)) then 1 else 0) * G n) p := by
    intro y _
    have hc := cast_toNat_emod hp0 ((y : Int) ^ 2)
    have hlt := toNat_emod_lt hp0 ((y : Int) ^ 2)
    rw [sumZ_congr p (h := fun n => if n = (((y : Int) ^ 2) % p).toNat then G n else 0) fun n hn => ?_]
    · refine Eq.trans ?_ (sumZ_single (fun n => G n) _ p hlt).symm
      show G _ = G _
      rw [hc]; exact hG _
    · have key : zmodz p ((y : Int) ^ 2 - (n : Nat)) = true ↔ n = (((y : Int) ^ 2) % p).toNat := by
        rw [zmodz_iff]
        constructor
        · intro h
          have := (emod_eq_iff p ((y : Int) ^ 2) (n : Int) (by omega) (by omega)).mpr h
          omega
        · intro h
          have e : ((n : Nat) : Int) = ((y : Int) ^ 2) % p := by rw [h, hc]
          rw [e]; exact dvd_sub_emod p _
      beta_reduce
      by_cases h : n = (((y : Int) ^ 2) % p).toNat
      · rw [if_pos (key.mpr h), if_pos h, Int.one_mul]
      · rw [if_neg (fun h' => h (key.mp h')), if_neg h, Int.zero_mul]
  rw [sumZ_congr p inner,
    sumZ_swap (fun y n => (if zmodz p ((y : Int) ^ 2 - ((n : Nat) : Int)) then 1 else 0) * G n)]
  refine sumZ_congr p fun n _ => ?_
  unfold sqc
  rw [← sumZ_cast, ← sumZ_mul_right]
  exact sumZ_congr p fun y _ => by rw [indZ_eqP]

/-- `Σ_{n<p} χ(n + c) = 0`. -/
theorem sum_leg_addP {p : Nat} (hp : IsPrime p) (c : Int) : sumZ (fun n => leg p ((n : Int) + c)) p = 0 := by
  have hp0 : 0 < p := by have := hp.1; omega
  have e := sumZ_affine p hp0 (leg p) (leg_periodic p) 1 1 c (neg_inv' hp)
  exact (sumZ_congr p fun n _ => by rw [Int.one_mul]).trans (e.trans (sum_leg hp))

/-- **`Σ_{y<p} χ(y² + c) = −1` for `p ∤ c`.** -/
theorem sum_leg_sqP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (c : Int) (hc : ¬ (p : Int) ∣ c) :
    sumZ (fun y => leg p ((y : Int) ^ 2 + c)) p = -1 := by
  have hp0 : 0 < p := by omega
  have hG : ∀ z, leg p (z + c) = leg p (z % p + c) := fun z =>
    leg_congr p (cg_add (cg_emod p z) (cg_refl p c))
  rw [sum_sq_fibP hp0 (fun z => leg p (z + c)) hG]
  have e : ∀ n, n < p → (sqc p (n : Int) : Int) * leg p ((n : Int) + c) =
      leg p ((n : Int) * ((n : Int) + c)) + leg p ((n : Int) + c) := by
    intro n _
    rw [leg_mul hp h3]
    unfold leg
    iring
  rw [sumZ_congr p e, sumZ_add, sum_leg_addP hp c, Int.add_zero]
  exact sum_leg_shift hp h3 c hc

/-- `Σ_{v<p} χ(v²) = p − 1`. -/
theorem sum_leg_sq0P {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) :
    sumZ (fun v => leg p ((v : Int) ^ 2)) p = p - 1 := by
  rw [← sum_leg_sq hp h3 0]
  exact sumZ_congr p fun v _ => by congr 1; iring

/-! ## The fibre sums -/

/-- **The fibre sum** `Σ_{v,w<p, av + bw ≡ t} χ(v² + w²)`. -/
def fibP (p : Nat) (a b t : Int) : Int :=
  sumZ (fun v => sumZ (fun w => if zmodz p (a * v + b * w - t) then leg p ((v : Int) ^ 2 + (w : Int) ^ 2) else 0) p) p

/-- Solving `av + bw ≡ t` for `w` (`b` invertible, `bb' ≡ 1`). -/
theorem solve_wP {p : Nat} (hp1 : 1 < p) {b b' : Int} (hb : (b * b') % p = 1) (a t : Int) (v : Nat) (g : Nat → Int) :
    sumZ (fun w => if zmodz p (a * v + b * w - t) then g w else 0) p = g ((b' * (t - a * v)) % p).toNat := by
  have hp0 : 0 < p := by omega
  have hc := cast_toNat_emod hp0 (b' * (t - a * v))
  have hlt := toNat_emod_lt hp0 (b' * (t - a * v))
  obtain ⟨k, hk⟩ : (p : Int) ∣ b * b' - 1 := (emod_eq_iff p _ 1 (by decide) (by omega)).mp hb
  rw [sumZ_congr p (h := fun w => if w = ((b' * (t - a * v)) % p).toNat then g w else 0) fun w hw => ?_]
  · exact sumZ_single g _ p hlt
  · have key : zmodz p (a * v + b * w - t) = true ↔ w = ((b' * (t - a * v)) % p).toNat := by
      rw [zmodz_iff]
      constructor
      · intro ⟨m, hm⟩
        have := (emod_eq_iff p (b' * (t - a * v)) (w : Int) (by omega) (by omega)).mpr
          ⟨k * w - b' * m, by ilinear_combination (-b') * hm + (w : Int) * hk⟩
        omega
      · intro h
        have e : ((w : Nat) : Int) = (b' * (t - a * v)) % p := by rw [h, hc]
        obtain ⟨m, hm⟩ := dvd_sub_emod p (b' * (t - a * v))
        rw [e]
        exact ⟨-(b * m) + k * (t - a * v), by ilinear_combination (-b) * hm + (t - a * v) * hk⟩
    beta_reduce
    by_cases h : w = ((b' * (t - a * v)) % p).toNat
    · rw [if_pos (key.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (key.mp h')), if_neg h]

theorem unit_of_invP {p : Nat} (h3 : 3 ≤ p) {b b' : Int} (hb : (b * b') % p = 1) : ¬ (p : Int) ∣ b' := by
  intro ⟨m, hm⟩
  obtain ⟨k, hk⟩ := (emod_eq_iff p _ 1 (by decide) (by omega)).mp hb
  exact not_dvd_small h3 (n := 1) (by decide) (by decide) ⟨b * m - k, by ilinear_combination (-1 : Int) * hk + b * hm⟩

theorem mul_unitP {p : Nat} (hp : IsPrime p) {a b : Int} (ha : ¬ (p : Int) ∣ a) (hb : ¬ (p : Int) ∣ b) :
    ¬ (p : Int) ∣ a * b := fun h => (zdvd_mul hp a b h).elim ha hb

/-- `Σ_v χ(Av² − 2atv + t²)`, `A = a² + b²`, `p ∤ b`. -/
theorem quad_sumP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (a b t : Int) (hb : ¬ (p : Int) ∣ b) :
    sumZ (fun v => leg p ((a ^ 2 + b ^ 2) * (v : Int) ^ 2 - 2 * a * t * v + t ^ 2)) p =
      if zmodz p t then (p - 1) * leg p (a ^ 2 + b ^ 2) else -leg p (a ^ 2 + b ^ 2) := by
  have hp0 : 0 < p := by omega
  cases hz : zmodz p t
  · -- `p ∤ t`
    have ht : ¬ (p : Int) ∣ t := fun h => by rw [(zmodz_iff p t).mpr h] at hz; exact absurd hz (by decide)
    rw [if_neg (by decide)]
    by_cases hA : (p : Int) ∣ a ^ 2 + b ^ 2
    · rw [leg_dvd hp hA]
      have ha : ¬ (p : Int) ∣ a := by
        intro ha
        apply hb
        obtain ⟨x, hx⟩ := ha
        obtain ⟨y, hy⟩ := hA
        rcases zdvd_mul hp b b ⟨y - p * x * x, by ilinear_combination hy - (a + p * x) * hx⟩ with h | h <;> exact h
      have h2 : ¬ (p : Int) ∣ 2 := not_dvd_small h3 (by decide) (by decide)
      have hu : ¬ (p : Int) ∣ -2 * a * t := by
        intro h
        apply mul_unitP hp (mul_unitP hp h2 ha) ht
        obtain ⟨m, hm⟩ := h
        exact ⟨-m, by ilinear_combination -hm⟩
      obtain ⟨c', hc'⟩ := exists_inv' hp _ hu
      have e := sumZ_affine p hp0 (leg p) (leg_periodic p) (-2 * a * t) c' (t ^ 2) hc'
      rw [sum_leg hp] at e
      rw [Int.neg_zero]
      refine Eq.trans (sumZ_congr p fun v _ => leg_congr p ?_) e
      obtain ⟨y, hy⟩ := hA
      exact ⟨y * (v : Int) ^ 2, by ilinear_combination (v : Int) ^ 2 * hy⟩
    · obtain ⟨A', hA'⟩ := exists_inv' hp _ hA
      have hl := leg_unit hp h3 _ hA
      have e1 : ∀ v, v < p → leg p ((a ^ 2 + b ^ 2) * (v : Int) ^ 2 - 2 * a * t * v + t ^ 2) =
          leg p (a ^ 2 + b ^ 2) * leg p ((((a ^ 2 + b ^ 2) * (v : Int) - a * t)) ^ 2 + (b * t) ^ 2) := by
        intro v _
        rw [← leg_mul hp h3]
        have e2 : (a ^ 2 + b ^ 2) * ((((a ^ 2 + b ^ 2) * (v : Int) - a * t)) ^ 2 + (b * t) ^ 2) =
            (a ^ 2 + b ^ 2) ^ 2 * ((a ^ 2 + b ^ 2) * (v : Int) ^ 2 - 2 * a * t * v + t ^ 2) := by iring
        rw [e2, leg_sq_mul hp h3 _ _ hA]
      rw [sumZ_congr p e1, sumZ_mul_left]
      have hG : ∀ z, leg p (z ^ 2 + (b * t) ^ 2) = leg p ((z % p) ^ 2 + (b * t) ^ 2) := fun z =>
        leg_congr p (cg_add (cg_pow (cg_emod p z) 2) (cg_refl p _))
      have e3 := sumZ_affine p hp0 (fun z => leg p (z ^ 2 + (b * t) ^ 2)) hG (a ^ 2 + b ^ 2) A' (-(a * t)) hA'
      have e4 : sumZ (fun v => leg p ((((a ^ 2 + b ^ 2) * (v : Int) - a * t)) ^ 2 + (b * t) ^ 2)) p =
          sumZ (fun v => leg p ((v : Int) ^ 2 + (b * t) ^ 2)) p := by
        refine Eq.trans (sumZ_congr p fun v _ => ?_) e3
        show _ = leg p (_ ^ 2 + _)
        rw [Int.sub_eq_add_neg]
      have hbt : ¬ (p : Int) ∣ (b * t) ^ 2 := by
        rw [show (b * t) ^ 2 = (b * t) * (b * t) by iring]
        exact mul_unitP hp (mul_unitP hp hb ht) (mul_unitP hp hb ht)
      rw [e4, sum_leg_sqP hp h3 _ hbt]
      iring
  · -- `p ∣ t`
    have ht : (p : Int) ∣ t := (zmodz_iff p t).mp hz
    rw [if_pos rfl]
    have e1 : ∀ v, v < p → leg p ((a ^ 2 + b ^ 2) * (v : Int) ^ 2 - 2 * a * t * v + t ^ 2) =
        leg p (a ^ 2 + b ^ 2) * leg p ((v : Int) ^ 2) := by
      intro v _
      rw [← leg_mul hp h3]
      obtain ⟨m, hm⟩ := ht
      exact leg_congr p ⟨-(2 * a * m * v) + m * t, by rw [hm]; iring⟩
    rw [sumZ_congr p e1, sumZ_mul_left, sum_leg_sq0P hp h3]
    iring

/-- The fibre sums for `p ∤ b`. -/
theorem fibP_unitb {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (a b t : Int) (hb : ¬ (p : Int) ∣ b) :
    fibP p a b t = if zmodz p t then (p - 1) * leg p (a ^ 2 + b ^ 2) else -leg p (a ^ 2 + b ^ 2) := by
  have hp0 : 0 < p := by omega
  obtain ⟨b', hb'⟩ := exists_inv' hp b hb
  have hb'u := unit_of_invP h3 hb'
  obtain ⟨k, hk⟩ : (p : Int) ∣ b * b' - 1 := (emod_eq_iff p _ 1 (by decide) (by omega)).mp hb'
  unfold fibP
  rw [sumZ_congr p (h := fun v => leg p ((v : Int) ^ 2 + (((b' * (t - a * v)) % p).toNat : Int) ^ 2))
    fun v _ => solve_wP (by omega) hb' a t v (fun w => leg p ((v : Int) ^ 2 + (w : Int) ^ 2))]
  rw [← quad_sumP hp h3 a b t hb]
  refine sumZ_congr p fun v _ => ?_
  beta_reduce
  rw [cast_toNat_emod hp0, ← leg_sq_mul hp h3 b' ((a ^ 2 + b ^ 2) * (v : Int) ^ 2 - 2 * a * t * v + t ^ 2) hb'u]
  refine leg_congr p ?_
  obtain ⟨m, hm⟩ := dvd_sub_emod p (b' * (t - a * v))
  generalize (b' * (t - a * v)) % p = R at hm ⊢
  exact ⟨-(k * (b * b' + 1) * (v : Int) ^ 2) - m * (R + b' * (t - a * v)), by
    ilinear_combination (-(b * b' + 1) * (v : Int) ^ 2) * hk - (R + b' * (t - a * v)) * hm⟩

/-- Transposition. -/
theorem fibP_swap (p : Nat) (a b t : Int) : fibP p a b t = fibP p b a t := by
  unfold fibP
  rw [sumZ_swap (fun v w => if zmodz p (a * v + b * w - t) then leg p ((v : Int) ^ 2 + (w : Int) ^ 2) else 0)]
  refine sumZ_congr p fun v _ => sumZ_congr p fun w _ => ?_
  beta_reduce
  rw [Int.add_comm (a * w), Int.add_comm ((w : Int) ^ 2)]

/-- `Σ_{v,w<p} χ(v² + w²) = 0`. -/
theorem sum_leg_twoP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) :
    sumZ (fun v => sumZ (fun w => leg p ((v : Int) ^ 2 + (w : Int) ^ 2)) p) p = 0 := by
  have e : ∀ v, v < p → sumZ (fun w => leg p ((v : Int) ^ 2 + (w : Int) ^ 2)) p =
      (if v = 0 then (p : Int) else 0) + -1 := by
    intro v hv
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h
      rw [if_pos rfl]
      calc sumZ (fun w => leg p (((0 : Nat) : Int) ^ 2 + (w : Int) ^ 2)) p
          = sumZ (fun w => leg p ((w : Int) ^ 2)) p := sumZ_congr p fun w _ => by congr 1; push_cast; iring
        _ = p - 1 := sum_leg_sq0P hp h3
        _ = p + -1 := by iring
    · rw [if_neg (by omega), Int.zero_add, ← sum_leg_sqP hp h3 ((v : Int) ^ 2) (fun hd => by
        rcases zdvd_mul hp _ _ (show (p : Int) ∣ (v : Int) * v by rw [show (v : Int) * v = (v : Int) ^ 2 by iring]; exact hd) with h' | h' <;>
          exact TDLean.Millennium.BSD.CF.not_dvd_of_lt h hv h')]
      exact sumZ_congr p fun w _ => by rw [Int.add_comm]
  rw [sumZ_congr p e, sumZ_add, sumZ_single (fun _ => (p : Int)) 0 p (by omega), sumZ_const]
  iring

/-- The fibre sums for `p ∣ a`, `p ∣ b`. -/
theorem fibP_zz {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (a b t : Int) (ha : (p : Int) ∣ a) (hb : (p : Int) ∣ b) :
    fibP p a b t = 0 := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have hz : ∀ v w : Nat, zmodz p (a * v + b * w - t) = zmodz p t := by
    intro v w
    cases h1 : zmodz p t
    · cases h2 : zmodz p (a * v + b * w - t)
      · rfl
      · exfalso
        obtain ⟨m, hm⟩ := (zmodz_iff p _).mp h2
        have : zmodz p t = true := (zmodz_iff p t).mpr ⟨x * v + y * w - m, by rw [hx, hy] at hm; ilinear_combination -hm⟩
        rw [h1] at this; exact absurd this (by decide)
    · obtain ⟨m, hm⟩ := (zmodz_iff p _).mp h1
      exact (zmodz_iff p _).mpr ⟨x * v + y * w - m, by rw [hx, hy, hm]; iring⟩
  unfold fibP
  cases h1 : zmodz p t
  · refine Eq.trans (sumZ_congr p fun v _ => ?_) (sumZ_zero p)
    exact (sumZ_congr p fun w _ => by rw [hz, h1, if_neg (by decide)]).trans (sumZ_zero p)
  · refine Eq.trans (sumZ_congr p fun v _ => sumZ_congr p fun w _ => ?_) (sum_leg_twoP hp h3)
    beta_reduce; rw [hz, h1, if_pos rfl]

/-- **The fibre sums**: `(p − 1)χ(a² + b²)` on the line through `0`, `−χ(a² + b²)` on the others. -/
theorem fibP_val {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (a b t : Int) :
    fibP p a b t = if zmodz p t then (p - 1) * leg p (a ^ 2 + b ^ 2) else -leg p (a ^ 2 + b ^ 2) := by
  by_cases hb : (p : Int) ∣ b
  · by_cases ha : (p : Int) ∣ a
    · rw [fibP_zz hp h3 a b t ha hb]
      have hA : (p : Int) ∣ a ^ 2 + b ^ 2 := by
        obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
        exact ⟨p * x * x + p * y * y, by rw [hx, hy]; iring⟩
      rw [leg_dvd hp hA]
      cases zmodz p t
      · rw [if_neg (by decide)]; rfl
      · rw [if_pos rfl, Int.mul_zero]
    · rw [fibP_swap, fibP_unitb hp h3 b a t ha, Int.add_comm (b ^ 2)]
  · exact fibP_unitb hp h3 a b t hb

end Cx

end TDLean.Constructive
