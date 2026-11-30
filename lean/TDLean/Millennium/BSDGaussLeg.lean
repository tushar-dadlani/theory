import TDLean.Millennium.BSDGaussSum

/-!
# BSD-3: the Legendre symbol, choice-free

For an odd prime `p`, `leg p u = #{Y < p : Y² ≡ u} − 1 ∈ {−1, 0, 1}`.

* `euler_sq`: Euler's criterion, square direction, over `ℤ`, from PureReal's axiom-free
  `Euler.euler` (a polynomial of degree `(p−1)/2` has at most `(p−1)/2` roots).
* **`euler_leg`**: `u^{(p−1)/2} ≡ leg u (mod p)`; **`leg_mul`**: `leg (uv) = leg u · leg v`.
* `sum_leg`: `Σ_{u<p} leg u = 0`; `leg_neg_one`: `leg (−1) = 1` for `p ≡ 1 (mod 4)`.
* **`sum_leg_quad`**: `Σ_{a<p} leg((a + α)(a + β)) = −1` for `α ≢ β`, and `p − 1` for `α ≡ β`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. Euler's criterion -/

theorem dvd_of_fe {q a b : ℕ} (h : TDLean.PureReal.Fp.FE q a b) :
    ((q + 1 : ℕ) : ℤ) ∣ (a : ℤ) - b := by
  obtain ⟨k, l, h⟩ := h
  have h' := congrArg (fun n : ℕ => (n : ℤ)) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h'
  exact ⟨(l : ℤ) - k, by push_cast; linear_combination h'⟩

theorem fe_of_dvd {q a b p : ℕ} (hq : q + 1 = p) (h : (p : ℤ) ∣ (a : ℤ) - b) :
    TDLean.PureReal.Fp.FE q a b := by
  obtain ⟨m, hm⟩ := h
  rw [← hq] at hm
  rcases Int.le_total 0 m with h0 | h0
  · refine ⟨0, m.toNat, Int.ofNat_inj.mp ?_⟩
    have e : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg h0
    simp only [Nat.cast_add, Nat.cast_mul, e]
    push_cast at hm ⊢
    linear_combination hm
  · refine ⟨(-m).toNat, 0, Int.ofNat_inj.mp ?_⟩
    have e : (((-m).toNat : ℕ) : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    simp only [Nat.cast_add, Nat.cast_mul, e]
    push_cast at hm ⊢
    linear_combination hm

theorem prime_odd {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) : p % 2 = 1 := by
  by_cases h : p % 2 = 0
  · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  · omega

/-- **Euler's criterion** (square direction): `w^{(p−1)/2} ≡ 1 ⇒ w` is a square mod `p`. -/
theorem euler_sq {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (w : ℤ)
    (h : (p : ℤ) ∣ w ^ ((p - 1) / 2) - 1) : ∃ y : ℤ, (p : ℤ) ∣ y ^ 2 - w := by
  have hodd := prime_odd hp h3
  obtain ⟨k, hk⟩ : ∃ k, p = k + k + 1 + 2 := ⟨(p - 3) / 2, by omega⟩
  have hh : (p - 1) / 2 = k + 1 := by omega
  rw [hh] at h
  have hp' : IsPrime ((k + k + 1) + 2) := hk ▸ hp
  have hp0 : 0 < p := by omega
  have er : (((w % p).toNat : ℕ) : ℤ) = w % p := cast_toNat_emod hp0 w
  have h1 : (p : ℤ) ∣ (((w % p).toNat : ℕ) : ℤ) ^ (k + 1) - ((1 : ℕ) : ℤ) := by
    obtain ⟨a, ha⟩ := cg_pow (cg_emod p w) (k + 1)
    obtain ⟨b, hb⟩ := h
    rw [er]
    exact ⟨b - a, by push_cast; linear_combination hb - ha⟩
  have hfe : TDLean.PureReal.Fp.FE (k + k + 1 + 1)
      ((TDLean.PureReal.Fp.fpDF (k + k + 1) hp').R.pw (w % p).toNat (k + 1)) 1 := by
    change TDLean.PureReal.Fp.FE _ ((TDLean.PureReal.Fp.fpCR (k + k + 1 + 1)).pw _ (k + 1)) 1
    rw [pw_eq_pow]
    exact fe_of_dvd (p := p) (by omega) (by push_cast; push_cast at h1; exact h1)
  obtain ⟨y, _, hy⟩ := TDLean.PureReal.Euler.euler (k + k + 1) hp' (k := k) rfl hfe
  refine ⟨y, ?_⟩
  have h2 := dvd_of_fe hy
  rw [show k + k + 1 + 1 + 1 = p by omega] at h2
  obtain ⟨c, hc⟩ := h2
  obtain ⟨d, hd⟩ := cg_emod p w
  rw [er] at hc
  push_cast at hc
  exact ⟨c - d, by linear_combination hc - hd⟩

theorem neg_inv' {p : ℕ} (hp : IsPrime p) : ((1 : ℤ) * 1) % p = 1 := by
  have := hp.1
  exact Int.emod_eq_of_lt (by decide) (by omega)

/-! ## 2. The Legendre symbol -/

/-- `leg p u = #{Y < p : Y² ≡ u} − 1`. -/
def leg (p : ℕ) (u : ℤ) : ℤ := (sqc p u : ℤ) - 1

theorem leg_congr (p : ℕ) {u v : ℤ} (h : (p : ℤ) ∣ u - v) : leg p u = leg p v := by
  unfold leg; rw [sqc_congr p h]

theorem leg_dvd {p : ℕ} (hp : IsPrime p) {u : ℤ} (h : (p : ℤ) ∣ u) : leg p u = 0 := by
  unfold leg
  rw [sqc_congr p (v := 0) (by rw [Int.sub_zero]; exact h), sqc_zero hp]; rfl

theorem sumN_ind_pos (P : ℕ → Bool) : ∀ m a, a < m → P a = true →
    1 ≤ sumN (fun y => ind (P y)) m
  | 0, _, ha, _ => absurd ha (Nat.not_lt_zero _)
  | m + 1, a, ha, hP => by
    change 1 ≤ sumN (fun y => ind (P y)) m + ind (P m)
    by_cases h : a = m
    · subst h; rw [hP]; change 1 ≤ _ + 1; omega
    · have := sumN_ind_pos P m a (by omega) hP; omega

theorem sumN_ind_two (P : ℕ → Bool) : ∀ m a b, a < m → b < m → a ≠ b → P a = true →
    P b = true → 2 ≤ sumN (fun y => ind (P y)) m
  | 0, _, _, ha, _, _, _, _ => absurd ha (Nat.not_lt_zero _)
  | m + 1, a, b, ha, hb, hab, hPa, hPb => by
    change 2 ≤ sumN (fun y => ind (P y)) m + ind (P m)
    by_cases h1 : a = m
    · subst h1
      have := sumN_ind_pos P a b (by omega) hPb
      rw [hPa]; change 2 ≤ _ + 1; omega
    · by_cases h2 : b = m
      · subst h2
        have := sumN_ind_pos P b a (by omega) hPa
        rw [hPb]; change 2 ≤ _ + 1; omega
      · have := sumN_ind_two P m a b (by omega) (by omega) hab hPa hPb; omega

theorem sqc_pos_of {p : ℕ} (hp0 : 0 < p) {u y : ℤ} (h : (p : ℤ) ∣ y ^ 2 - u) : 1 ≤ sqc p u := by
  apply sumN_ind_pos _ p (y % p).toNat (toNat_emod_lt hp0 y)
  apply (zmodz_iff p _).mpr
  rw [cast_toNat_emod hp0]
  obtain ⟨a, ha⟩ := cg_pow (cg_emod p y) 2
  obtain ⟨b, hb⟩ := h
  exact ⟨b - a, by linear_combination hb - ha⟩

/-- A unit has `0` or `2` square roots. -/
theorem sqc_unit {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) :
    sqc p u = 0 ∨ sqc p u = 2 := by
  have hodd := prime_odd hp h3
  by_cases h0 : sqc p u = 0
  · exact Or.inl h0
  right
  obtain ⟨Y, hY, hYu⟩ := sumN_witness _ p h0
  have hdvd := (zmodz_iff p _).mp hYu
  have hY0 : 0 < Y := by
    rcases Nat.eq_zero_or_pos Y with h | h
    · subst h; exfalso; apply hu
      obtain ⟨c, hc⟩ := hdvd; exact ⟨-c, by push_cast at hc; linear_combination -hc⟩
    · exact h
  have h2 : 2 ≤ sqc p u := by
    apply sumN_ind_two _ p Y (p - Y) hY (by omega) (by omega) hYu
    apply (zmodz_iff p _).mpr
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c + p - 2 * Y, ?_⟩
    rw [Nat.cast_sub (by omega)]
    linear_combination hc
  have := sqc_le_two hp u
  omega

theorem leg_unit {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) :
    leg p u = 1 ∨ leg p u = -1 := by
  unfold leg
  rcases sqc_unit hp h3 u hu with h | h <;> rw [h]
  · right; rfl
  · left; rfl

theorem leg_le {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (u : ℤ) : -1 ≤ leg p u ∧ leg p u ≤ 1 := by
  by_cases hu : (p : ℤ) ∣ u
  · rw [leg_dvd hp hu]; constructor <;> decide
  · rcases leg_unit hp h3 u hu with h | h <;> rw [h] <;> constructor <;> decide

theorem pow_dvd_of {p : ℕ} {u : ℤ} (h : (p : ℤ) ∣ u) (n : ℕ) : (p : ℤ) ∣ u ^ (n + 1) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c * u ^ n, by rw [hc]; ring⟩

/-- **Euler's criterion**: `u^{(p−1)/2} ≡ leg u (mod p)`. -/
theorem euler_leg {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (u : ℤ) :
    (p : ℤ) ∣ u ^ ((p - 1) / 2) - leg p u := by
  have hodd := prime_odd hp h3
  have hp0 : 0 < p := by omega
  obtain ⟨k, hk⟩ : ∃ k, (p - 1) / 2 = k + 1 := ⟨(p - 1) / 2 - 1, by omega⟩
  have hpk : p - 1 = 2 * (k + 1) := by omega
  by_cases hu : (p : ℤ) ∣ u
  · rw [leg_dvd hp hu, hk, Int.sub_zero]; exact pow_dvd_of hu k
  rcases sqc_unit hp h3 u hu with h | h
  · -- not a square: `leg = −1`
    have hl : leg p u = -1 := by unfold leg; rw [h]; rfl
    rw [hl]
    have hf := flt_unit hp u hu
    rw [hpk] at hf
    have e : u ^ (2 * (k + 1)) - 1 = (u ^ (k + 1) - 1) * (u ^ (k + 1) + 1) := by ring
    rw [e] at hf
    rcases zdvd_mul hp _ _ hf with h1 | h1
    · exfalso
      rw [← hk] at h1
      obtain ⟨y, hy⟩ := euler_sq hp h3 u h1
      have := sqc_pos_of hp0 hy
      omega
    · rw [hk]
      obtain ⟨c, hc⟩ := h1
      exact ⟨c, by linear_combination hc⟩
  · -- a square: `leg = 1`
    have hl : leg p u = 1 := by unfold leg; rw [h]; rfl
    rw [hl]
    obtain ⟨Y, _, hYu⟩ := sumN_witness _ p (by omega : sqc p u ≠ 0)
    obtain ⟨c, hc⟩ := (zmodz_iff p _).mp hYu
    have hY : ¬ (p : ℤ) ∣ (Y : ℤ) := by
      intro ⟨e, he⟩; apply hu
      exact ⟨p * e * e - c, by rw [he] at hc; linear_combination -hc⟩
    obtain ⟨d, hd⟩ := flt_unit hp (Y : ℤ) hY
    rw [hpk] at hd
    obtain ⟨a, ha⟩ := cg_pow (show Cg p u ((Y : ℤ) ^ 2) from ⟨-c, by linear_combination -hc⟩)
      (k + 1)
    rw [hk]
    exact ⟨a + d, by rw [← pow_mul] at ha; linear_combination ha + hd⟩

theorem small_zero {p : ℕ} (h3 : 3 ≤ p) {d : ℤ} (h1 : -2 ≤ d) (h2 : d ≤ 2)
    (h : (p : ℤ) ∣ d) : d = 0 := by
  rcases Int.lt_trichotomy d 0 with hd | hd | hd
  · exfalso
    exact not_dvd_small (p := p) (n := -d) h3 (by omega) (by omega)
      (by obtain ⟨c, hc⟩ := h; exact ⟨-c, by rw [hc]; ring⟩)
  · exact hd
  · exact absurd h (not_dvd_small h3 hd (by omega))

/-- **The Legendre symbol is multiplicative.** -/
theorem leg_mul {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (u v : ℤ) :
    leg p (u * v) = leg p u * leg p v := by
  obtain ⟨a, ha⟩ := euler_leg hp h3 (u * v)
  obtain ⟨b, hb⟩ := euler_leg hp h3 u
  obtain ⟨c, hc⟩ := euler_leg hp h3 v
  have hd : (p : ℤ) ∣ leg p (u * v) - leg p u * leg p v := by
    rw [mul_pow] at ha
    exact ⟨b * v ^ ((p - 1) / 2) + c * leg p u - a,
      by linear_combination v ^ ((p - 1) / 2) * hb + leg p u * hc - ha⟩
  have l1 := leg_le hp h3 (u * v)
  have l2 := leg_le hp h3 u
  have l3 := leg_le hp h3 v
  have hprod : -1 ≤ leg p u * leg p v ∧ leg p u * leg p v ≤ 1 := by
    rcases Int.le_total 0 (leg p u) with h | h
    · constructor
      · have := Int.mul_le_mul_of_nonneg_left l3.1 h; omega
      · have := Int.mul_le_mul_of_nonneg_left l3.2 h; omega
    · constructor
      · have := Int.mul_le_mul_of_nonpos_left h l3.2; omega
      · have := Int.mul_le_mul_of_nonpos_left h l3.1; omega
  have := small_zero h3 (by omega) (by omega) hd
  omega

theorem leg_sq {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (t : ℤ) (ht : ¬ (p : ℤ) ∣ t) :
    leg p (t ^ 2) = 1 := by
  rw [show t ^ 2 = t * t by ring, leg_mul hp h3]
  rcases leg_unit hp h3 t ht with h | h <;> rw [h] <;> rfl

theorem leg_sq_mul {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (t u : ℤ) (ht : ¬ (p : ℤ) ∣ t) :
    leg p (t ^ 2 * u) = leg p u := by
  rw [leg_mul hp h3, leg_sq hp h3 t ht, Int.one_mul]

theorem leg_one {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) : leg p 1 = 1 := by
  have h := leg_sq hp h3 1 (not_dvd_small h3 (by decide) (by decide))
  rwa [show (1 : ℤ) ^ 2 = 1 by decide] at h

theorem leg_periodic (p : ℕ) (z : ℤ) : leg p z = leg p (z % p) :=
  leg_congr p (dvd_sub_emod p z)

/-- `Σ_{u<p} leg u = 0`. -/
theorem sum_leg {p : ℕ} (hp : IsPrime p) : sumZ (fun u => leg p (u : ℤ)) p = 0 := by
  have hp0 : 0 < p := by have := hp.1; omega
  unfold leg
  rw [sumZ_sub, sumZ_cast (fun u => sqc p (u : ℤ)), sqc_sum hp0, sumZ_const, Int.mul_one,
    Int.sub_self]

/-- `leg (−1) = 1` for `p ≡ 1 (mod 4)`. -/
theorem leg_neg_one {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1) : leg p (-1) = 1 := by
  have h3 : 3 ≤ p := by have := hp.1; omega
  obtain ⟨k, hk⟩ : ∃ k, (p - 1) / 2 = 2 * k := ⟨(p - 1) / 4, by omega⟩
  obtain ⟨c, hc⟩ := euler_leg hp h3 (-1)
  rw [hk, pow_mul, show ((-1 : ℤ)) ^ 2 = 1 by decide, Int.one_pow] at hc
  have l := leg_le hp h3 (-1)
  have := small_zero h3 (d := 1 - leg p (-1)) (by omega) (by omega) ⟨c, hc⟩
  omega

/-- `−1` is a square mod `p ≡ 1 (mod 4)`: some `i < p` has `i² ≡ −1`. -/
theorem exists_sqrt_neg_one {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1) :
    ∃ i : ℕ, i < p ∧ (p : ℤ) ∣ (i : ℤ) ^ 2 + 1 := by
  have hl := leg_neg_one hp h1
  have hs : sqc p (-1) ≠ 0 := by
    intro h; unfold leg at hl; rw [h] at hl; exact absurd hl (by decide)
  obtain ⟨i, hi, hz⟩ := sumN_witness _ p hs
  obtain ⟨c, hc⟩ := (zmodz_iff p _).mp hz
  exact ⟨i, hi, ⟨c, by linear_combination hc⟩⟩

/-! ## 3. The quadratic character sum -/

/-- `Σ_{a<p} leg (a (a + γ)) = −1` for `γ ≢ 0`. -/
theorem sum_leg_shift {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (γ : ℤ) (hγ : ¬ (p : ℤ) ∣ γ) :
    sumZ (fun a => leg p ((a : ℤ) * (a + γ))) p = -1 := by
  have hp0 : 0 < p := by omega
  let F : ℕ → ℤ := fun b => if b = 0 then 0 else leg p (1 + γ * b)
  have step1 : ∀ a, a < p → leg p ((a : ℤ) * (a + γ)) = F (invp p a) := by
    intro a ha
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      change _ = if invp p 0 = 0 then 0 else _
      rw [invp_zero h3, if_pos rfl]
      exact leg_dvd hp ⟨0, by push_cast; ring⟩
    · have hi := invp_pos hp h3 h0 ha
      change _ = if invp p a = 0 then 0 else _
      rw [if_neg (by omega)]
      obtain ⟨c, hc⟩ := invp_mul hp a (not_dvd_of_lt h0 ha)
      rw [← leg_sq_mul hp h3 (a : ℤ) (1 + γ * (invp p a : ℤ)) (not_dvd_of_lt h0 ha)]
      exact leg_congr p ⟨-(γ * a * c), by linear_combination (-(γ * (a : ℤ))) * hc⟩
  rw [sumZ_congr p step1]
  rw [sumZ_perm p F (invp p) (invp p) (fun y _ => invp_lt hp0 y) (fun z _ => invp_lt hp0 z)
    (fun y z hy hz => by
      constructor
      · intro h; rw [← h, invp_invp hp h3 hy]
      · intro h; rw [h, invp_invp hp h3 hz])]
  rw [sumZ_remove F 0 p hp0]
  change sumZ (fun y => if y = 0 then 0 else F y) p + (if (0 : ℕ) = 0 then 0 else _) = -1
  rw [if_pos rfl, Int.add_zero]
  have e : sumZ (fun y => if y = 0 then 0 else F y) p
      = sumZ (fun y => if y = 0 then 0 else leg p (γ * y + 1)) p :=
    sumZ_congr p fun y _ => by
      by_cases h : y = 0
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
        change (if y = 0 then 0 else leg p (1 + γ * y)) = _
        rw [if_neg h, Int.add_comm]
  rw [e]
  have h2 := sumZ_remove (fun y => leg p (γ * y + 1)) 0 p hp0
  obtain ⟨c', hc'⟩ := exists_inv' hp γ hγ
  have h4 : sumZ (fun y => leg p (γ * y + 1)) p = 0 := by
    rw [sumZ_affine p hp0 (leg p) (leg_periodic p) γ c' 1 hc']
    exact sum_leg hp
  rw [h4] at h2
  change (0 : ℤ) = _ + leg p (γ * ((0 : ℕ) : ℤ) + 1) at h2
  rw [show γ * ((0 : ℕ) : ℤ) + 1 = 1 by push_cast; ring, leg_one hp h3] at h2
  beta_reduce at h2
  omega

/-- **`Σ_{a<p} leg((a + α)(a + β)) = −1` for `α ≢ β`.** -/
theorem sum_leg_quad {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (α β : ℤ)
    (h : ¬ (p : ℤ) ∣ α - β) :
    sumZ (fun a => leg p (((a : ℤ) + α) * ((a : ℤ) + β))) p = -1 := by
  have hp0 : 0 < p := by omega
  let G : ℤ → ℤ := fun z => leg p (z * (z + (α - β)))
  have hG : ∀ z, G z = G (z % p) := fun z =>
    leg_congr p (cg_mul (cg_emod p z) (cg_add (cg_emod p z) (cg_refl p _)))
  have e := sumZ_affine p hp0 G hG 1 1 β (neg_inv' hp)
  rw [← sum_leg_shift hp h3 (α - β) h]
  calc sumZ (fun a => leg p (((a : ℤ) + α) * ((a : ℤ) + β))) p
      = sumZ (fun y => G (1 * y + β)) p := sumZ_congr p fun a _ => by
        change _ = leg p _; congr 1; ring
    _ = sumZ (fun y => G y) p := e
    _ = _ := rfl

/-- `Σ_{a<p} leg((a + α)²) = p − 1`. -/
theorem sum_leg_sq {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (α : ℤ) :
    sumZ (fun a => leg p (((a : ℤ) + α) * ((a : ℤ) + α))) p = p - 1 := by
  have hp0 : 0 < p := by omega
  let G : ℤ → ℤ := fun z => leg p (z * z)
  have hG : ∀ z, G z = G (z % p) := fun z =>
    leg_congr p (cg_mul (cg_emod p z) (cg_emod p z))
  have e := sumZ_affine p hp0 G hG 1 1 α (neg_inv' hp)
  have e2 : sumZ (fun a => leg p (((a : ℤ) + α) * ((a : ℤ) + α))) p
      = sumZ (fun y => G (1 * y + α)) p := sumZ_congr p fun a _ => by
        change _ = leg p _; congr 1; ring
  rw [e2, e, sumZ_remove _ 0 p hp0]
  have e3 : sumZ (fun y => if y = 0 then 0 else G (y : ℤ)) p = sumZ (fun y => if y = 0 then 0 else 1) p :=
    sumZ_congr p fun y hy => by
      by_cases h : y = 0
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
        change leg p ((y : ℤ) * y) = 1
        rw [show (y : ℤ) * y = (y : ℤ) ^ 2 by ring]
        exact leg_sq hp h3 _ (not_dvd_of_lt (by omega) hy)
  rw [e3]
  have e4 := sumZ_remove (fun _ => (1 : ℤ)) 0 p hp0
  rw [sumZ_const, Int.mul_one] at e4
  beta_reduce at e4
  have g0 : G ((0 : ℕ) : ℤ) = 0 := leg_dvd hp ⟨0, by push_cast; ring⟩
  rw [g0]
  omega

end TDLean.Millennium.BSD.CF
