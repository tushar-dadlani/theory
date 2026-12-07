import TDLean.Millennium.BSDSJac

/-!
# Sextic twists: `a_p(y² = x³ + D) ≡ Tr ψ_D(π) (mod p)` for every `D`, choice-free

For every integer `D`, `E_D : y² = x³ + D` (`ED D`), a prime `p = 6n + 1`, `p ∤ D`, the primary
`π = a + bω` (`a ≡ 2`, `b ≡ 0 mod 3`) with `N π = p`, and `w` with `p ∣ w² + w + 1`, `p ∣ a + bw`
(so `(t/π)₆ = chi6 p w t`):

* `ap_ED_leg`: `a_p = −Σ_x ((x³ + D)/p)`;
* **`ap_ED_cong`**: `a_p ≡ C(3n, 2n) D^n (mod p)` (Euler's criterion and power sums);
* **`Jq_eq`**: `J(χ̄, (·/p)) = χ̄(4) J̄` and **`Jq_rho`**: `ρ_w(J(χ̄, (·/p))) ≡ −C(3n, 2n)`, so
  `C(3n, 2n) ≡ −4^{4n} ρ_w(π̄) (mod p)` (`J = π`, `BSDSJac.J_eq_pi`);
* **`ap_ED_congT`**: `a_p ≡ Tr ψ_D(π) (mod p)` with **`ψ_D(π) = −conj((4D/π)₆) π`**;
* `trW_sq_le`: `(Tr ψ_D(π))² ≤ 4p`; with Hasse (`hasseZ`) the congruence is an equality for
  `p ≥ 17` (**`ap_ED_big`**).

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.SX

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW GRR

set_option linter.unusedSectionVars false
set_option linter.style.show false

/-- **The sextic twist `y² = x³ + D`.** -/
def ED (D : ℤ) : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, D⟩

theorem ED_disc (D : ℤ) : (ED D).Δ = -432 * D ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, ED]
  ring

theorem cntY_ED (D : ℤ) (p : ℕ) (x : ℤ) : cntY (ED D) p x = sqc p (x ^ 3 + D) :=
  sumN_congr p fun Y _ => by
    congr 2; simp only [eqnZ, ED]; ring

/-- `a_p = −Σ_x ((x³ + D)/p)`. -/
theorem ap_ED_leg (D : ℤ) (p : ℕ) : apZ (ED D) p = -sumZ (fun x => leg p ((x : ℤ) ^ 3 + D)) p := by
  have hc : (cntW (ED D) p : ℤ) = sumZ (fun x => (sqc p ((x : ℤ) ^ 3 + D) : ℤ)) p := by
    rw [sumZ_cast (fun x => sqc p ((x : ℤ) ^ 3 + D))]
    exact congrArg _ (sumN_congr p fun x _ => cntY_ED D p x)
  have e : sumZ (fun x => (sqc p ((x : ℤ) ^ 3 + D) : ℤ)) p
      = sumZ (fun _ => (1 : ℤ)) p + sumZ (fun x => leg p ((x : ℤ) ^ 3 + D)) p := by
    rw [← sumZ_add]
    refine sumZ_congr p fun x _ => ?_
    unfold leg; ring
  unfold apZ
  rw [hc, e, sumZ_const, Int.mul_one]
  ring

/-! ## 1. Power sums -/

/-- `Σ_{x<p} x^e ≡ −[e = p − 1] (mod p)` for `1 ≤ e ≤ 2p − 3`. -/
theorem psum_e {p : ℕ} (hp : IsPrime p) (e : ℕ) (he1 : 1 ≤ e) (he2 : e + 3 ≤ 2 * p) :
    (p : ℤ) ∣ sumZ (fun x => (x : ℤ) ^ e) p + (if e = p - 1 then 1 else 0) := by
  have hp2 := hp.1
  rcases Nat.lt_or_ge (e + 1) p with h | h
  · rw [if_neg (by omega), Int.add_zero]; exact powsum17 hp e (by omega)
  rcases Nat.eq_or_lt_of_le h with h' | h'
  · rw [if_pos (by omega)]
    have e2 : sumZ (fun x => (x : ℤ) ^ e) p = sumZ (fun x => (x : ℤ) ^ (p - 1)) p :=
      sumZ_congr p fun x _ => by rw [show e = p - 1 by omega]
    rw [e2]; exact fsum17 hp
  · rw [if_neg (by omega), Int.add_zero]
    have hd : (p : ℤ) ∣ sumZ (fun x => (x : ℤ) ^ e) p - sumZ (fun x => (x : ℤ) ^ (1 + (e - p))) p := by
      refine sumZ_dvd_sub17 _ _ p fun x _ => ?_
      have := flt_shift17 hp (x : ℤ) (e - p)
      rwa [show p + (e - p) = e by omega] at this
    obtain ⟨u, hu⟩ := hd
    obtain ⟨v, hv⟩ := powsum17 hp (1 + (e - p)) (by omega)
    exact ⟨u + v, by linear_combination hu + hv⟩

/-- A weighted sum of terms `≡ −[j = j*]` is `≡ −c_{j*}`. -/
theorem sum_cong {d : ℤ} (cf T : ℕ → ℤ) (m js : ℕ) (hjs : js < m)
    (h : ∀ j, j < m → d ∣ T j + (if j = js then 1 else 0)) :
    d ∣ sumZ (fun j => cf j * T j) m + cf js := by
  have hD : d ∣ sumZ (fun j => cf j * (T j + (if j = js then 1 else 0))) m :=
    sumZ_dvd17 _ _ fun j hj => Int.dvd_trans (h j hj) (Int.dvd_mul_left _ _)
  have hS : sumZ (fun j => cf j * (T j + (if j = js then 1 else 0))) m
      = sumZ (fun j => cf j * T j) m + cf js := by
    rw [← sumZ_single cf js m hjs, ← sumZ_add]
    refine sumZ_congr _ fun j _ => ?_
    by_cases hj : j = js
    · rw [if_pos hj, if_pos hj]; ring
    · rw [if_neg hj, if_neg hj]; ring
  rwa [hS] at hD

/-! ## 2. `a_p ≡ C(3n, 2n) D^n` -/

/-- **`a_p(E_D) ≡ C(3n, 2n) D^n (mod p)`** for `p = 6n + 1` prime. -/
theorem ap_ED_cong (D : ℤ) {p n : ℕ} (hp : IsPrime p) (hn : p = 6 * n + 1) :
    (p : ℤ) ∣ apZ (ED D) p - (((3 * n).choose (2 * n) : ℕ) : ℤ) * D ^ n := by
  have hp2 := hp.1
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; omega
    · exact h
  have h3 : 3 ≤ p := by omega
  have hhalf : (p - 1) / 2 = 3 * n := by omega
  have hA : (p : ℤ) ∣ sumZ (fun x => leg p ((x : ℤ) ^ 3 + D)) p
      - sumZ (fun x => ((x : ℤ) ^ 3 + D) ^ (3 * n)) p := by
    refine sumZ_dvd_sub17 _ _ p fun x _ => ?_
    obtain ⟨u, hu⟩ := euler_leg hp h3 ((x : ℤ) ^ 3 + D)
    rw [hhalf] at hu
    exact ⟨-u, by linear_combination -hu⟩
  let T : ℕ → ℤ := fun j => sumZ (fun x => (x : ℤ) ^ (3 * j)) p
  have hB : sumZ (fun x => ((x : ℤ) ^ 3 + D) ^ (3 * n)) p
      = sumZ (fun j => ((((3 * n).choose j : ℕ) : ℤ) * D ^ (3 * n - j)) * T j) (3 * n + 1) := by
    have hx : ∀ x : ℕ, ((x : ℤ) ^ 3 + D) ^ (3 * n) = sumZ (fun j =>
        ((((3 * n).choose j : ℕ) : ℤ) * D ^ (3 * n - j)) * (x : ℤ) ^ (3 * j)) (3 * n + 1) := by
      intro x
      rw [binom17]
      refine sumZ_congr _ fun j _ => ?_
      rw [← pow_mul]; push_cast; ring
    rw [sumZ_congr p (fun x _ => hx x), sumZ_swap]
    exact sumZ_congr _ fun j _ => sumZ_mul_left _ _ p
  have hT : ∀ j, j < 3 * n + 1 → (p : ℤ) ∣ T j + (if j = 2 * n then 1 else 0) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      rw [if_neg (by omega), Int.add_zero]
      have e : T 0 = sumZ (fun _ => (1 : ℤ)) p := sumZ_congr p fun x _ => by
        show (x : ℤ) ^ (3 * 0) = 1; rw [Nat.mul_zero, pow_zero]
      rw [e, sumZ_const, Int.mul_one]
    · have := psum_e hp (3 * j) (by omega) (by omega)
      have e : (3 * j = p - 1) = (j = 2 * n) := propext ⟨fun h => by omega, fun h => by omega⟩
      simp only [e] at this
      exact this
  have hC := sum_cong (d := (p : ℤ)) (fun j => (((3 * n).choose j : ℕ) : ℤ) * D ^ (3 * n - j)) T
    (3 * n + 1) (2 * n) (by omega) hT
  dsimp only at hC
  rw [show 3 * n - 2 * n = n by omega, ← hB] at hC
  rw [ap_ED_leg]
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ := hC
  exact ⟨-u - v, by linear_combination -hu - hv⟩

/-! ## 3. `J(χ̄, (·/p)) = χ̄(4) J̄` -/

theorem gs17_natCastW (g : ℕ → ℕ) : ∀ n, gs17 (fun i => ((g i : ℕ) : ZW)) n = ((sumN g n : ℕ) : ZW)
  | 0 => rfl
  | n + 1 => by
    show gs17 _ n + _ = (((sumN g n + g n : ℕ)) : ZW)
    rw [gs17_natCastW g n, Nat.cast_add]

section Jq

variable {p : ℕ} [NeZero p] {w : ℤ} (hp : IsPrime p) (h1 : p % 3 = 1) (hw : (p : ℤ) ∣ w ^ 2 + w + 1)
include hp h1 hw

/-- `#{b : b² = c} = 1 + (c/p)`. -/
theorem sq_count (c : ZMod p) :
    zs17 (fun b : ZMod p => if c = b * b then (1 : ZW) else 0) = 1 + zlegW p c := by
  unfold zs17
  rw [gs17_congr (g := fun i => (((ind (zmodz p ((i : ℤ) ^ 2 - (c.val : ℤ)))) : ℕ) : ZW)) p
    fun i _ => ?_]
  · rw [gs17_natCastW]
    unfold zlegW leg sqc
    push_cast; ring
  · by_cases h : c = (i : ZMod p) * (i : ZMod p)
    · dsimp only
      rw [if_pos h, (zmodz_iff p _).mpr ((zmod_sq_iff hp h1 hw c i).mp h)]; rfl
    · have hz : zmodz p ((i : ℤ) ^ 2 - (c.val : ℤ)) = false := by
        cases hb : zmodz p ((i : ℤ) ^ 2 - (c.val : ℤ)) with
        | false => rfl
        | true => exact absurd ((zmod_sq_iff hp h1 hw c i).mpr ((zmodz_iff p _).mp hb)) h
      dsimp only
      rw [if_neg h, hz]; rfl

theorem chib_one : chib p w 1 = 1 := by unfold chib; rw [zc6_one hp h1 hw]; ring

/-- **`J(χ̄, (·/p)) = χ̄(4) J(χ̄, χ̄)`.** -/
theorem Jq_eq : jJq p w = chib p w 4 * jJb p w := by
  have h7 := p7_of hp h1
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := natCast_ne_zero hp h1 hw (k := 2) (by decide) (by omega)
    rwa [Nat.cast_ofNat] at this
  obtain ⟨h, hh⟩ := exists_inv hp h1 hw h2
  have step1 : jJb p w = zs17 (fun b => chib p w ((1 + b) * h) * chib p w (1 - (1 + b) * h)) :=
    (zs17_perm (fun a => chib p w a * chib p w (1 - a)) (fun b => (1 + b) * h) (fun a => 2 * a - 1)
      (fun b => by linear_combination (1 + b) * hh) (fun a => by linear_combination a * hh)).symm
  have step2 : ∀ b : ZMod p, chib p w ((1 + b) * h) * chib p w (1 - (1 + b) * h) =
      chib p w (h * h) * chib p w (1 - b * b) := fun b => by
    rw [← chib_mul hp h1 hw, ← chib_mul hp h1 hw]
    congr 1; linear_combination (-(1 + b) * h) * hh
  have step4 : zs17 (fun b : ZMod p => chib p w (1 - b * b)) =
      zs17 (fun c => chib p w (1 - c) * (1 + zlegW p c)) := by
    calc zs17 (fun b : ZMod p => chib p w (1 - b * b))
        = zs17 (fun b => zs17 (fun c => if c = b * b then chib p w (1 - c) else 0)) :=
          zs17_congr fun b => (zs17_single (fun c => chib p w (1 - c)) (b * b)).symm
      _ = zs17 (fun c => zs17 (fun b => if c = b * b then chib p w (1 - c) else 0)) := zs17_swap _
      _ = zs17 (fun c => chib p w (1 - c) * zs17 (fun b : ZMod p => if c = b * b then (1 : ZW) else 0)) :=
          zs17_congr fun c => by
            rw [← zs17_mul_left]
            exact zs17_congr fun b => by
              by_cases hb : c = b * b
              · rw [if_pos hb, if_pos hb, mul_one]
              · rw [if_neg hb, if_neg hb, mul_zero]
      _ = _ := zs17_congr fun c => by rw [sq_count hp h1 hw]
  have step5 : zs17 (fun c => chib p w (1 - c) * (1 + zlegW p c)) = jJq p w := by
    rw [zs17_congr (g := fun c => chib p w (1 - c) + chib p w (1 - c) * zlegW p c)
      fun c => by ring, zs17_add]
    have e1 : zs17 (fun c => chib p w (1 - c)) = 0 := by
      rw [zs17_perm (chib p w) (fun c => 1 - c) (fun c => 1 - c) (fun c => by ring) (fun c => by ring)]
      exact sum_chib hp h1 hw
    have e2 : zs17 (fun c => chib p w (1 - c) * zlegW p c) = jJq p w := by
      unfold jJq
      rw [← zs17_perm (fun c => chib p w c * zlegW p (1 - c)) (fun c => 1 - c) (fun c => 1 - c)
        (fun c => by ring) (fun c => by ring)]
      exact zs17_congr fun c => by rw [show (1 : ZMod p) - (1 - c) = c by ring]
    rw [e1, e2, zero_add]
  have hJb : jJb p w = chib p w (h * h) * jJq p w := by
    rw [step1, zs17_congr step2, zs17_mul_left, step4, step5]
  rw [hJb, ← mul_assoc, ← chib_mul hp h1 hw,
    show (4 : ZMod p) * (h * h) = (2 * h) * (2 * h) by ring, hh, mul_one, chib_one hp h1 hw, one_mul]

/-- `ρ_w(J(χ̄, (·/p))) ≡ −C(3n, 2n) (mod p)`. -/
theorem Jq_rho : (p : ℤ) ∣ rhoW w (jJq p w) + (((3 * (p / 6)).choose (2 * (p / 6)) : ℕ) : ℤ) := by
  have h7 := p7_of hp h1
  have h3 : 3 ≤ p := by omega
  set n := p / 6 with hn
  have hp6 : p = 6 * n + 1 := by omega
  have hn1 : 1 ≤ n := by omega
  have hhalf : (p - 1) / 2 = 3 * n := by omega
  rw [jJq, rhoW_zs hp h1 hw]
  -- termwise: `ρ(χ̄(i) ((1 − i)/p)) ≡ i^{4n} (1 − i)^{3n}`
  have hterm := sumZ_dvd_sub17 (d := (p : ℤ))
    (fun i => rhoW w (chib p w (((i : ℤ)) : ZMod p) * zlegW p (1 - (((i : ℤ)) : ZMod p))))
    (fun x => (x : ℤ) ^ (4 * n) * (1 - (x : ℤ)) ^ (3 * n)) p fun i _ => by
      have e1 : (1 : ZMod p) - (((i : ℤ)) : ZMod p) = ((1 - (i : ℤ) : ℤ) : ZMod p) := by push_cast; rfl
      dsimp only
      rw [e1]
      have hl : zlegW p ((1 - (i : ℤ) : ℤ) : ZMod p) = ((leg p (1 - (i : ℤ)) : ℤ) : ZW) := by
        unfold zlegW; rw [leg_congr p (zval_cong17 _)]
      rw [hl]
      obtain ⟨a, ha⟩ := rhoW_mul hw (chib p w (((i : ℤ)) : ZMod p)) ((leg p (1 - (i : ℤ)) : ℤ) : ZW)
      rw [rhoW_intCast] at ha
      obtain ⟨b, hb⟩ := chib_rho hp h1 hw (i : ℤ)
      obtain ⟨c, hc⟩ := euler_leg hp h3 (1 - (i : ℤ))
      rw [hhalf] at hc
      exact ⟨a + b * leg p (1 - (i : ℤ)) - (i : ℤ) ^ (4 * n) * c, by
        linear_combination ha + leg p (1 - (i : ℤ)) * hb - (i : ℤ) ^ (4 * n) * hc⟩
  -- the power sums
  let T : ℕ → ℤ := fun j => sumZ (fun x => (x : ℤ) ^ (4 * n + j)) p
  have hB : sumZ (fun x => (x : ℤ) ^ (4 * n) * (1 - (x : ℤ)) ^ (3 * n)) p
      = sumZ (fun j => ((((3 * n).choose j : ℕ) : ℤ) * (-1) ^ j) * T j) (3 * n + 1) := by
    have hx : ∀ x : ℕ, (x : ℤ) ^ (4 * n) * (1 - (x : ℤ)) ^ (3 * n)
        = sumZ (fun j => ((((3 * n).choose j : ℕ) : ℤ) * (-1) ^ j) * (x : ℤ) ^ (4 * n + j))
          (3 * n + 1) := by
      intro x
      rw [show (1 - (x : ℤ)) = -(x : ℤ) + 1 by ring, binom17, ← sumZ_mul_left]
      refine sumZ_congr _ fun j _ => ?_
      rw [one_pow, neg_pow, pow_add]; push_cast; ring
    rw [sumZ_congr p (fun x _ => hx x), sumZ_swap]
    exact sumZ_congr _ fun j _ => sumZ_mul_left _ _ p
  have hT : ∀ j, j < 3 * n + 1 → (p : ℤ) ∣ T j + (if j = 2 * n then 1 else 0) := by
    intro j hj
    have := psum_e hp (4 * n + j) (by omega) (by omega)
    have e : (4 * n + j = p - 1) = (j = 2 * n) := propext ⟨fun h => by omega, fun h => by omega⟩
    simp only [e] at this
    exact this
  have hC := sum_cong (d := (p : ℤ)) (fun j => (((3 * n).choose j : ℕ) : ℤ) * (-1) ^ j) T
    (3 * n + 1) (2 * n) (by omega) hT
  dsimp only at hC
  rw [← hB, show ((-1 : ℤ)) ^ (2 * n) = 1 by rw [pow_mul]; norm_num] at hC
  obtain ⟨u, hu⟩ := hterm
  obtain ⟨v, hv⟩ := hC
  exact ⟨u + v, by linear_combination hu + hv⟩

end Jq

/-! ## 4. The congruence `a_p ≡ Tr ψ_D(π)` -/

/-- The trace `Tr(a + bω) = 2a − b`. -/
def trW (z : ZW) : ℤ := 2 * z.re - z.im

/-- `ψ_D(π) = −conj((4D/π)₆) π`. -/
def psiD (p : ℕ) (w D : ℤ) (z : ZW) : ZW := -(cjW (chi6 p w (4 * D)) * z)

theorem trW_eq (z : ZW) : (trW z : ZW) = z + cjW z :=
  ZW.ext (by rw [re_intCast, re_add]; unfold trW cjW; ring) (by rw [im_intCast, im_add]; unfold cjW; ring)

theorem trW_rho (w : ℤ) (z : ZW) : trW z = rhoW w z + rhoW w (cjW z) := by
  rw [← rhoW_add, ← trW_eq, rhoW_intCast]

/-- `(Tr z)² ≤ 4 N z`. -/
theorem trW_sq_le (z : ZW) : trW z * trW z ≤ 4 * nW z := by
  rw [four_nW]; unfold trW
  have := sq_nonneg' z.im
  omega

section Cong

variable {p : ℕ} [NeZero p] {w : ℤ} (hp : IsPrime p) (h1 : p % 3 = 1) (hw : (p : ℤ) ∣ w ^ 2 + w + 1)
include hp h1 hw

/-- **`a_p(E_D) ≡ Tr ψ_D(π) (mod p)`.** -/
theorem ap_ED_congT (D : ℤ) (hD : ¬ (p : ℤ) ∣ D) {a b : ℤ} (hN : nW ⟨a, b⟩ = p) (ha : a % 3 = 2)
    (hb : b % 3 = 0) (hπ : (p : ℤ) ∣ a + b * w) :
    (p : ℤ) ∣ apZ (ED D) p - trW (psiD p w D ⟨a, b⟩) := by
  have h7 := p7_of hp h1
  set n := p / 6 with hn
  have hp6 : p = 6 * n + 1 := by omega
  set π : ZW := ⟨a, b⟩ with hπdef
  have hπr : (p : ℤ) ∣ rhoW w π := hπ
  -- `C ≡ −4^{4n} ρ(π̄)`
  have hJ := J_eq_pi hp h1 hw hN ha hb hπ
  have hq := Jq_rho hp h1 hw
  rw [Jq_eq hp h1 hw, jJb_eq hp h1 hw, hJ] at hq
  obtain ⟨c1, hc1⟩ := rhoW_mul hw (chib p w 4) (cjW π)
  have h4 : chib p w 4 = chib p w ((4 : ℤ) : ZMod p) := by rw [Int.cast_ofNat]
  obtain ⟨c2, hc2⟩ := chib_rho hp h1 hw 4
  rw [← h4] at hc2
  -- `a_p ≡ C D^n`
  obtain ⟨c3, hc3⟩ := ap_ED_cong D hp hp6
  -- `T ≡ −(4D)^n ρ(π̄)`
  set c := chi6 p w (4 * D) with hc
  have hT : trW (psiD p w D π) = rhoW w (-(cjW c * π)) + rhoW w (-(c * cjW π)) := by
    rw [trW_rho w]; unfold psiD
    rw [cjW_neg, cjW_mul, cjW_cjW]
  obtain ⟨c4, hc4⟩ := rhoW_mul hw (cjW c) π
  obtain ⟨c5, hc5⟩ := rhoW_mul hw c (cjW π)
  obtain ⟨c6, hc6⟩ := chi6_rho hp h1 hw (4 * D)
  obtain ⟨c7, hc7⟩ := hπr
  have hneg : ∀ z : ZW, rhoW w (-z) = -rhoW w z := fun z => by unfold rhoW; rw [re_neg, im_neg]; ring
  rw [hneg, hneg] at hT
  -- `4^{4n} ≡ 4^n`
  have hf : (p : ℤ) ∣ (2 : ℤ) ^ (p - 1) - 1 :=
    flt_unit hp 2 (not_dvd_of_lt (x := 2) (by decide) (by omega))
  obtain ⟨c8, hc8⟩ := hf
  have e44 : (4 : ℤ) ^ (4 * n) = 4 ^ n * 2 ^ (p - 1) := by
    rw [show p - 1 = 6 * n by omega, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul,
      ← pow_add]; congr 1; ring
  rw [hT]
  obtain ⟨c9, hc9⟩ := hq
  set R := rhoW w (cjW π) with hR
  refine ⟨c3 + D ^ n * c9 - D ^ n * c1 - D ^ n * R * c2 - 4 ^ n * D ^ n * R * c8 + c4
    + rhoW w (cjW c) * c7 + c5 + R * c6, ?_⟩
  linear_combination hc3 + D ^ n * hc9 - D ^ n * hc1 - D ^ n * R * hc2 - D ^ n * R * e44
    - 4 ^ n * D ^ n * R * hc8 + hc4 + rhoW w (cjW c) * hc7 + hc5 + R * hc6

end Cong

/-! ## 5. Pinning: Hasse for `p ≥ 17`, a finite check for `p = 7, 13` -/

theorem ED_good {D : ℤ} {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (hD : ¬ (p : ℤ) ∣ D) :
    ¬ (p : ℤ) ∣ (ED D).Δ := by
  rw [ED_disc]
  intro h
  rw [show (-432 : ℤ) * D ^ 2 = -(2 ^ 4 * 3 ^ 3) * (D * D) by ring] at h
  rcases zdvd_mul hp _ _ h with h | h
  · exact not_dvd_smooth hp h5 4 3 (Int.dvd_neg.mp h)
  · exact (zdvd_mul hp _ _ h).elim hD hD

theorem nW_neg (z : ZW) : nW (-z) = nW z := by unfold nW; rw [re_neg, im_neg]; ring

section Pin

variable {p : ℕ} [NeZero p] {w : ℤ} (hp : IsPrime p) (h1 : p % 3 = 1) (hw : (p : ℤ) ∣ w ^ 2 + w + 1)
include hp h1 hw

theorem nW_psiD (D : ℤ) (hD : ¬ (p : ℤ) ∣ D) (z : ZW) : nW (psiD p w D z) = nW z := by
  have h7 := p7_of hp h1
  have h4D : ¬ (p : ℤ) ∣ 4 * D := fun h => (zdvd_mul hp _ _ h).elim
    (fun h4 => not_dvd_of_lt (x := 4) (by decide) (by omega) h4) hD
  unfold psiD
  rw [nW_neg, nW_mul, nW_cjW]
  unfold chi6
  rw [uW_norm _ (chi6_unit hp h1 hw h4D), one_mul]

/-- **`a_p(E_D) = Tr ψ_D(π)` for `p ≥ 17`.** -/
theorem ap_ED_big (D : ℤ) (hD : ¬ (p : ℤ) ∣ D) {a b : ℤ} (hN : nW ⟨a, b⟩ = p) (ha : a % 3 = 2)
    (hb : b % 3 = 0) (hπ : (p : ℤ) ∣ a + b * w) (h17 : 17 ≤ p) :
    apZ (ED D) p = trW (psiD p w D ⟨a, b⟩) := by
  have hc := ap_ED_congT hp h1 hw D hD hN ha hb hπ
  have hH := hasseZ (ED D) hp (ED_good hp (by omega) hD)
  have hT := trW_sq_le (psiD p w D ⟨a, b⟩)
  rw [nW_psiD hp h1 hw D hD, hN] at hT
  generalize apZ (ED D) p = A at *
  generalize trW (psiD p w D ⟨a, b⟩) = T at *
  by_cases h0 : A - T = 0
  · omega
  exfalso
  have hsq : (A - T) * (A - T) ≤ 2 * (A * A + T * T) := by
    have := sq_nonneg' (A + T)
    have e : 2 * (A * A + T * T) = (A - T) * (A - T) + (A + T) * (A + T) := by ring
    omega
  have hA : A * A ≤ 4 * p := by rw [← sq]; exact hH
  have hpp : 16 * (p : ℤ) < (p : ℤ) * p := by
    have := Int.mul_le_mul_of_nonneg_right (show (17 : ℤ) ≤ p by omega) (Int.natCast_nonneg p)
    omega
  exact ndvd_small17 h0 (by omega) hc

end Pin

/-- `p ∣ D − D' ⇒ a_p(E_D) = a_p(E_{D'})`. -/
theorem apZ_ED_congr {p : ℕ} {D D' : ℤ} (h : (p : ℤ) ∣ D - D') : apZ (ED D) p = apZ (ED D') p := by
  unfold apZ cntW
  congr 2
  exact sumN_congr p fun x _ => by
    rw [cntY_ED, cntY_ED]
    exact sqc_congr p (by obtain ⟨k, hk⟩ := h; exact ⟨k, by linear_combination hk⟩)

theorem zz_congr {p w w' : ℤ} (h : p ∣ w - w') : ∀ k, p ∣ zz w k - zz w' k
  | 0 => ⟨0, by show (1 : ℤ) - 1 = _; ring⟩
  | 1 => by obtain ⟨c, hc⟩ := h; exact ⟨c, by show (1 + w) - (1 + w') = _; linear_combination hc⟩
  | 2 => h
  | 3 => ⟨0, by show (-1 : ℤ) - -1 = _; ring⟩
  | 4 => by obtain ⟨c, hc⟩ := h; exact ⟨-c, by show (-1 - w) - (-1 - w') = _; linear_combination -hc⟩
  | 5 => by obtain ⟨c, hc⟩ := h; exact ⟨-c, by show (-w) - (-w') = _; linear_combination -hc⟩
  | k + 6 => ⟨0, by show (0 : ℤ) - 0 = _; ring⟩

/-- The symbol depends on `w` only mod `p`. -/
theorem chi6_congr_w {p : ℕ} {w w' : ℤ} (hp : IsPrime p) (h1 : p % 3 = 1)
    (hw : (p : ℤ) ∣ w ^ 2 + w + 1) (hw' : (p : ℤ) ∣ w' ^ 2 + w' + 1) (hww : (p : ℤ) ∣ w - w')
    (t : ℤ) : chi6 p w t = chi6 p w' t := by
  unfold chi6
  by_cases ht : (p : ℤ) ∣ t
  · rw [chiK6_dvd ht, chiK6_dvd ht]
  obtain ⟨hk, hd⟩ := chiK6_spec hp h1 hw ht
  rw [chiK6_of hp h1 hw' ht hk (by
    obtain ⟨a, ha⟩ := hd; obtain ⟨c, hc⟩ := zz_congr hww (chiK6 p w t)
    exact ⟨a + c, by linear_combination ha + hc⟩)]

/-- `∀ i < n, f i`, as a boolean. -/
def allB (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allB f n && f n

theorem allB_spec (f : ℕ → Bool) : ∀ n, allB f n = true → ∀ i, i < n → f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    have h' : allB f n = true ∧ f n = true := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_or_ge i n with hl | hl
    · exact allB_spec f n h'.1 i hl
    · rw [show i = n by omega]; exact h'.2

theorem imp_of_chk {P Q : Prop} [Decidable P] [Decidable Q] (h : (!(decide P) || decide Q) = true)
    (hP : P) : Q := by
  rw [decide_eq_true hP] at h; exact of_decide_eq_true h

/-- The finite check at a small prime `p`: `a ∈ [−5, 5]`, `b ∈ [−4, 4]`, `w, D ∈ [0, p)`. -/
def chkS (p : ℕ) : Bool :=
  allB (fun i => allB (fun j => allB (fun u => allB (fun d =>
    !(decide (((i : ℤ) - 5) ^ 2 - ((i : ℤ) - 5) * ((j : ℤ) - 4) + ((j : ℤ) - 4) ^ 2 = p ∧
      ((i : ℤ) - 5) % 3 = 2 ∧ ((j : ℤ) - 4) % 3 = 0 ∧ ((u : ℤ) ^ 2 + u + 1) % p = 0 ∧
      (((i : ℤ) - 5) + ((j : ℤ) - 4) * u) % p = 0 ∧ ¬ (d : ℤ) % p = 0)) ||
    decide (apZ (ED d) p = trW (psiD p u d ⟨(i : ℤ) - 5, (j : ℤ) - 4⟩))) p) p) 9) 11

theorem chkS7 : chkS 7 = true := by decide +kernel
theorem chkS13 : chkS 13 = true := by decide +kernel

/-- The finite check gives the formula at `p = 7, 13`. -/
theorem ap_ED_small (D : ℤ) {p : ℕ} (hp : IsPrime p) (h1 : p % 3 = 1) (hchk : chkS p = true)
    (hp13 : p ≤ 13) (hD : ¬ (p : ℤ) ∣ D) {a b : ℤ} (hN : nW ⟨a, b⟩ = p) (ha : a % 3 = 2)
    (hb : b % 3 = 0) {w : ℤ} (hw : (p : ℤ) ∣ w ^ 2 + w + 1) (hπ : (p : ℤ) ∣ a + b * w) :
    apZ (ED D) p = trW (psiD p w D ⟨a, b⟩) := by
  have h7 := p7_of hp h1
  have hp0 : (0 : ℤ) < p := by omega
  -- bounds on `a, b`
  have h4 := four_nW (⟨a, b⟩ : ZW)
  rw [hN] at h4
  change 4 * (p : ℤ) = (2 * a - b) * (2 * a - b) + 3 * (b * b) at h4
  have s1 := sq_nonneg' (2 * a - b)
  have s2 := sq_nonneg' b
  have hbb := small_of_sq (k := 4) (by decide) (show b * b < (4 + 1) * (4 + 1) by omega)
  have hcc := small_of_sq (k := 7) (by decide)
    (show (2 * a - b) * (2 * a - b) < (7 + 1) * (7 + 1) by omega)
  -- residues
  set i := (a + 5).toNat with hi
  set j := (b + 4).toNat with hj
  set u := (w % p).toNat with hu
  set d := (D % p).toNat with hd
  have ei : (i : ℤ) - 5 = a := by rw [hi, Int.toNat_of_nonneg (by omega)]; ring
  have ej : (j : ℤ) - 4 = b := by rw [hj, Int.toNat_of_nonneg (by omega)]; ring
  have eu : (u : ℤ) = w % p := by rw [hu, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have ed : (d : ℤ) = D % p := by rw [hd, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have hii : i < 11 := by omega
  have hjj : j < 9 := by omega
  have huu : u < p := by have := Int.emod_lt_of_pos w hp0; omega
  have hdd : d < p := by have := Int.emod_lt_of_pos D hp0; omega
  have cu : (p : ℤ) ∣ w - u := by rw [eu]; exact dvd_sub_emod p w
  have cd : (p : ℤ) ∣ D - d := by rw [ed]; exact dvd_sub_emod p D
  have hwu : (p : ℤ) ∣ (u : ℤ) ^ 2 + u + 1 := by
    obtain ⟨c, hc⟩ := cu; obtain ⟨e, he⟩ := hw
    exact ⟨e - c * (w + u + 1), by linear_combination he - (w + u + 1) * hc⟩
  have hf := allB_spec _ _ (allB_spec _ _ (allB_spec _ _ (allB_spec _ _ hchk i hii) j hjj) u huu) d hdd
  have hQ := imp_of_chk hf (by
    rw [ei, ej]
    refine ⟨hN, ha, hb, Int.emod_eq_zero_of_dvd hwu, Int.emod_eq_zero_of_dvd ?_, ?_⟩
    · obtain ⟨c, hc⟩ := cu; obtain ⟨e, he⟩ := hπ
      exact ⟨e - b * c, by linear_combination he - b * hc⟩
    · intro h0
      obtain ⟨c, hc⟩ := cd
      obtain ⟨e, he⟩ := Int.dvd_of_emod_eq_zero h0
      exact hD ⟨c + e, by linear_combination hc + he⟩)
  rw [ei, ej] at hQ
  rw [apZ_ED_congr cd, hQ]
  unfold psiD
  rw [chi6_congr_w hp h1 hw hwu cu, chi6_congr hp h1 hwu (t := 4 * D) (t' := 4 * (d : ℤ))
    (by obtain ⟨c, hc⟩ := cd; exact ⟨4 * c, by linear_combination 4 * hc⟩)]

/-- **The `a_p` formula for every sextic twist**: at a prime `p ≡ 1 (mod 3)`, `p ∤ D`, with
`π = a + bω` primary (`a ≡ 2`, `b ≡ 0 mod 3`), `N π = p`, and `w` with `p ∣ w² + w + 1`,
`p ∣ a + bw`: **`a_p(y² = x³ + D) = Tr(−conj((4D/π)₆) π)`**, `(t/π)₆ = chi6 p w t`. -/
theorem ap_ED (D : ℤ) {p : ℕ} (hp : IsPrime p) (h1 : p % 3 = 1) (hD : ¬ (p : ℤ) ∣ D)
    {a b : ℤ} (hN : nW ⟨a, b⟩ = p) (ha : a % 3 = 2) (hb : b % 3 = 0)
    {w : ℤ} (hw : (p : ℤ) ∣ w ^ 2 + w + 1) (hπ : (p : ℤ) ∣ a + b * w) :
    apZ (ED D) p = trW (psiD p w D ⟨a, b⟩) := by
  have h7 := p7_of hp h1
  haveI : NeZero p := ⟨by omega⟩
  rcases Nat.lt_or_ge p 17 with hs | hs
  · rcases Nat.lt_or_ge p 8 with h8 | h8
    · have e : p = 7 := by omega
      subst e
      exact ap_ED_small D hp h1 chkS7 (by decide) hD hN ha hb hw hπ
    · have e : p = 13 := by omega
      subst e
      exact ap_ED_small D hp h1 chkS13 (by decide) hD hN ha hb hw hπ
  · exact ap_ED_big hp h1 hw D hD hN ha hb hπ hs

/-- info: 'TDLean.Millennium.BSD.SX.ap_ED_cong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ap_ED_cong

/-- info: 'TDLean.Millennium.BSD.SX.Jq_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Jq_eq

/-- info: 'TDLean.Millennium.BSD.SX.Jq_rho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Jq_rho

/-- info: 'TDLean.Millennium.BSD.SX.ap_ED_congT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ap_ED_congT

/-- info: 'TDLean.Millennium.BSD.SX.ap_ED' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ap_ED

end TDLean.Millennium.BSD.SX
