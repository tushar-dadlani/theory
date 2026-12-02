import TDLean.Millennium.BSDHecke1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSimpArgs false

/-! ## 1. Elementary properties of the recursion `κ` -/

theorem rnd_perH (p q c : Int) (hq : 0 < q) : K41.rnd (p + 4 * q * c) q = K41.rnd p q + 4 * c := by
  unfold K41.rnd
  rw [show 2 * (p + 4 * q * c) + q = (2 * p + q) + (2 * q) * (4 * c) by ring]
  exact Int.add_mul_ediv_left _ _ (by omega)

theorem ipow_perH (k c : Int) : K41.ipow (k + 4 * c) = K41.ipow k := by
  unfold K41.ipow
  rw [Int.add_mul_emod_self_left]

/-- **Periodicity** `κ(x + 4c) = κ(x)`. -/
theorem kapO_perH (q c : Int) (hq : 0 < q) : ∀ f p, K41.kapO f (p + 4 * q * c) q = K41.kapO f p q
  | 0, _ => rfl
  | f + 1, p => by
    have hr : p + 4 * q * c - (K41.rnd p q + 4 * c) * q = p - K41.rnd p q * q := by ring
    simp only [K41.kapO, rnd_perH p q c hq, hr, ipow_perH]

/-- More fuel does not change a terminated value. -/
theorem kapO_fuelH : ∀ f p q v, K41.kapO f p q = some v → K41.kapO (f + 1) p q = some v
  | 0, _, _, _, h => by simp only [K41.kapO] at h; exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
  | f + 1, p, q, v, h => by
    rw [K41.kapO.eq_2] at h
    rw [K41.kapO.eq_2]
    generalize K41.rnd p q = k at h ⊢
    generalize p - k * q = r at h ⊢
    by_cases h0 : r = 0
    · simp only [h0, ↓reduceIte] at h ⊢; exact h
    · simp only [h0, ↓reduceIte] at h ⊢
      by_cases hp : 0 < r
      · simp only [hp, ↓reduceIte] at h ⊢
        cases hz : K41.kapO f (-q) (2 * r) with
        | none => rw [hz] at h; exact absurd h (by simp only [Option.map_none, reduceCtorEq, not_false_eq_true])
        | some w => rw [kapO_fuelH f _ _ w hz]; rw [hz] at h; exact h
      · simp only [hp, ↓reduceIte] at h ⊢
        cases hz : K41.kapO f q (-2 * r) with
        | none => rw [hz] at h; exact absurd h (by simp only [Option.map_none, reduceCtorEq, not_false_eq_true])
        | some w => rw [kapO_fuelH f _ _ w hz]; rw [hz] at h; exact h

theorem kapO_fuel_addH (f p q v) (h : K41.kapO f p q = some v) : ∀ d, K41.kapO (f + d) p q = some v
  | 0 => h
  | d + 1 => kapO_fuelH _ _ _ _ (kapO_fuel_addH f p q v h d)

/-- **Scaling** `κ(mp/mq) = κ(p/q)`. -/
theorem kapO_scH (m : Int) (hm : 0 < m) : ∀ f p q, 0 < q → K41.kapO f (m * p) (m * q) = K41.kapO f p q
  | 0, _, _, _ => rfl
  | f + 1, p, q, hq => by
    have hk : K41.rnd (m * p) (m * q) = K41.rnd p q := by
      unfold K41.rnd
      rw [show 2 * (m * p) + m * q = m * (2 * p + q) by ring, show 2 * (m * q) = m * (2 * q) by ring]
      exact Int.mul_ediv_mul_of_pos _ _ hm
    rw [K41.kapO.eq_2, K41.kapO.eq_2, hk]
    have hr : m * p - K41.rnd p q * (m * q) = m * (p - K41.rnd p q * q) := by ring
    rw [hr]
    generalize K41.rnd p q = k
    generalize p - k * q = r
    by_cases h0 : r = 0
    · subst h0
      simp only [Int.mul_zero, ↓reduceIte]
    · have h0' : ¬ m * r = 0 := Int.mul_ne_zero (by omega) h0
      simp only [h0, h0', ↓reduceIte]
      by_cases hp : 0 < r
      · have hp' : 0 < m * r := Int.mul_pos hm hp
        simp only [hp, hp', ↓reduceIte]
        rw [show -(m * q) = m * (-q) by ring, show 2 * (m * r) = m * (2 * r) by ring,
          kapO_scH m hm f (-q) (2 * r) (by omega)]
      · have hle : m * r ≤ m * 0 := Int.mul_le_mul_of_nonneg_left (show r ≤ 0 by omega) (Int.le_of_lt hm)
        rw [Int.mul_zero] at hle
        have hp' : ¬ 0 < m * r := by omega
        simp only [hp, hp', ↓reduceIte]
        rw [show -2 * (m * r) = m * (-2 * r) by ring, kapO_scH m hm f q (-2 * r) (by omega)]

theorem kappa_eqH (a N F : Nat) (hF : N + 3 ≤ F) :
    K41.kapO F (4 * (a : Int)) ((N + 1 : Nat) : Int) = some (K41.kappa a (N + 1)) := by
  have h := kapO_fuel_addH _ _ _ _ (kappa_specP a N) (F - (N + 3))
  rw [show N + 1 + 2 + (F - (N + 3)) = F by omega] at h
  rw [show ((N + 1 : Nat) : Int) = (N : Int) + 1 by push_cast; rfl, show 4 * (a : Int) = ((4 * a : Nat) : Int) by
    push_cast; rfl]
  exact h

/-- `κ(4(a + nc)/n) = κ(4a/n)`. -/
theorem kappa_perH (a n c : Nat) (hn : 0 < n) : K41.kappa (a + n * c) n = K41.kappa a n := by
  unfold K41.kappa
  rw [show 4 * ((a + n * c : Nat) : Int) = 4 * (a : Int) + 4 * (n : Int) * (c : Int) by push_cast; ring,
    kapO_perH _ _ (by omega)]

/-- `κ(4ma/(mn)) = κ(4a/n)`. -/
theorem kappa_scH (m a n : Nat) (hm : 0 < m) (hn : 0 < n) : K41.kappa (m * a) (m * n) = K41.kappa a n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hle : N + 1 ≤ m * (N + 1) := Nat.le_mul_of_pos_left _ hm
  unfold K41.kappa
  rw [show 4 * ((m * a : Nat) : Int) = (m : Int) * (4 * (a : Int)) by push_cast; ring,
    show ((m * (N + 1) : Nat) : Int) = (m : Int) * ((N + 1 : Nat) : Int) by push_cast; ring,
    kapO_scH _ (by omega) _ _ _ (by omega), kappa_eqH a N _ (by omega)]
  rfl

theorem kappa_zeroH (n : Nat) (hn : 0 < n) : K41.kappa 0 n = (1, 0) := by
  unfold K41.kappa
  obtain ⟨f, hf⟩ : ∃ f, n + 2 = f + 1 := ⟨n + 1, rfl⟩
  rw [hf, K41.kapO.eq_2, show 4 * ((0 : Nat) : Int) = 0 by rfl]
  have hk : K41.rnd 0 (n : Int) = 0 := by
    unfold K41.rnd
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp only [hk, Int.zero_mul, Int.sub_zero, ↓reduceIte]
  rfl


/-! ## 2. Finite integer sums -/

theorem tcS_appH (f : Nat → Int) (n : Nat) :
    ∀ m, CF.tcS f (n + m) = CF.tcS f n + CF.tcS (fun i => f (n + i)) m
  | 0 => by show CF.tcS f n = CF.tcS f n + 0; rw [Int.add_zero]
  | m + 1 => by
    show CF.tcS f (n + m) + f (n + m) = CF.tcS f n + (CF.tcS (fun i => f (n + i)) m + f (n + m))
    rw [tcS_appH f n m, Int.add_assoc]

/-- Blocks: `Σ_{a < mn} F a = Σ_{c<n} Σ_{r<m} F(mc + r)`. -/
theorem tcS_blkH (F : Nat → Int) (m : Nat) :
    ∀ n, CF.tcS F (m * n) = CF.tcS (fun c => CF.tcS (fun r => F (m * c + r)) m) n
  | 0 => by rw [Nat.mul_zero]; rfl
  | n + 1 => by rw [Nat.mul_succ, tcS_appH, tcS_blkH F m n]; rfl

theorem tcS_blk2H (F : Nat → Int) (m n : Nat) :
    CF.tcS F (n * m) = CF.tcS (fun c => CF.tcS (fun r => F (m * c + r)) m) n := by
  rw [Nat.mul_comm n m]; exact tcS_blkH F m n

theorem tcS_succLH (f : Nat → Int) : ∀ n, CF.tcS f (n + 1) = f 0 + CF.tcS (fun i => f (i + 1)) n
  | 0 => by show (0 : Int) + f 0 = f 0 + 0; rw [Int.zero_add, Int.add_zero]
  | n + 1 => by
    show CF.tcS f (n + 1) + f (n + 1) = f 0 + (CF.tcS (fun i => f (i + 1)) n + f (n + 1))
    rw [tcS_succLH f n, Int.add_assoc]

theorem tcS_subH (f g : Nat → Int) : ∀ n, CF.tcS (fun i => f i - g i) n = CF.tcS f n - CF.tcS g n
  | 0 => by show (0 : Int) = 0 - 0; rfl
  | n + 1 => by
    show CF.tcS _ n + (f n - g n) = (CF.tcS f n + f n) - (CF.tcS g n + g n)
    rw [tcS_subH f g n]; omega

theorem tcS_negH (f : Nat → Int) : ∀ n, CF.tcS (fun i => -f i) n = -CF.tcS f n
  | 0 => by show (0 : Int) = -0; rfl
  | n + 1 => by
    show CF.tcS _ n + -f n = -(CF.tcS f n + f n)
    rw [tcS_negH f n]; omega

theorem gsH_tcS (f : Nat → K41.GI) :
    ∀ n, gsH f n = (CF.tcS (fun i => (f i).1) n, CF.tcS (fun i => (f i).2) n)
  | 0 => rfl
  | n + 1 => by
    show gaddH (gsH f n) (f n) = _
    rw [gsH_tcS f n]; rfl

theorem ofZ_tcSH (f : Nat → Int) : ∀ n, Eqv (ofZ (CF.tcS f n)) (esum (fun a => ofZ (f a)) n)
  | 0 => ⟨R.eqv_refl _, R.eqv_refl _⟩
  | n + 1 => eqv_trans (eqv_symm (ofZ_add _ _)) (add_respects (ofZ_tcSH f n) (eqv_refl _))

theorem ofZ_injH {x y : Int} (h : Eqv (ofZ x) (ofZ y)) : x = y := by
  have h1 := R.ofQ_le_reflect (R.le_of_eqv h.1)
  have h2 := R.ofQ_le_reflect (R.le_of_eqv (R.eqv_symm h.1))
  have e1 : x * 1 ≤ y * 1 := h1
  have e2 : y * 1 ≤ x * 1 := h2
  omega

/-- **Permutation** `a ↦ ca mod p` of `ℤ/p`, `p ∤ c`, for integer sums. -/
theorem permH {p : Nat} (hp : IsPrime p) (f : Nat → Int) (c : Nat) (hc : c % p ≠ 0) :
    CF.tcS (fun a => f ((c * a) % p)) p = CF.tcS f p := by
  apply ofZ_injH
  refine eqv_trans (ofZ_tcSH _ p) (eqv_trans ?_ (eqv_symm (ofZ_tcSH f p)))
  refine eqv_trans (esum_respects' fun a _ => ?_) (perm_modN hp (fun r => ofZ (f r)) c 0 (ndvd_intH hc))
  rw [Nat.add_zero]; exact eqv_refl _

/-! ## 3. Generic combinatorics from the Hecke relation -/

/-- `[p ∤ a]`. -/
def uH (p a : Nat) : Int := if a % p = 0 then 0 else 1

/-- `[q ∣ a]`. -/
def vH (q a : Nat) : Int := if a % q = 0 then 1 else 0

theorem uH_vH (q a : Nat) : uH q a = 1 - vH q a := by
  unfold uH vH; by_cases h : a % q = 0
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

theorem uH_mod (p a : Nat) : uH p (a % p) = uH p a := by unfold uH; rw [Nat.mod_mod]

theorem uH_chi (p a : Nat) : uH p a = chiP p a * chiP p a := by
  unfold uH
  by_cases h : a % p = 0
  · rw [if_pos h, ← chiP_modP p a, h, chiP_zeroP]; rfl
  · rw [if_neg h, chiP_sqN (ndvd_intH h)]

/-- `χ_p(qa) χ_p(q) = χ_p(a)` and `[p ∤ qa] = [p ∤ a]` for `p ∤ q`. -/
theorem chi_qaH {p q : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (hq : q % p ≠ 0) (a : Nat) :
    chiP p q * chiP p ((q * a) % p) = chiP p a := by
  rw [chiP_modP, chiP_mulP hp h3, ← Int.mul_assoc, chiP_sqN (ndvd_intH hq), Int.one_mul]

theorem u_qaH {p q : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (hq : q % p ≠ 0) (a : Nat) :
    uH p ((q * a) % p) = uH p a := by
  rw [uH_chi, uH_chi p a, chiP_modP, chiP_mulP hp h3]
  have h := chiP_sqN (ndvd_intH hq)
  generalize chiP p q = x at h
  generalize chiP p a = y
  rw [show x * y * (x * y) = (x * x) * (y * y) by ring, h, Int.one_mul]

/-- The Hecke relation at `ℓ`, for an integer function `k(a, n)` (a component of `κ(4a/n)`). -/
abbrev HkH (k : Nat → Nat → Int) (l : Nat) : Prop :=
  ∀ N a, CF.tcS (fun b => k (a + (N + 1) * b) ((N + 1) * l)) l = -k (l * a) (N + 1)

theorem sum1H (k : Nat → Nat → Int) (P : Nat) (hH : HkH k (P + 1)) (c0 : Int) (hz : k 0 (P + 1) = c0)
    (hz1 : k 0 1 = c0) : CF.tcS (fun i => k (i + 1) (P + 1)) P = -2 * c0 := by
  have h := hH 0 0
  rw [Nat.mul_zero, hz1] at h
  have e : CF.tcS (fun b => k (0 + (0 + 1) * b) ((0 + 1) * (P + 1))) (P + 1) = CF.tcS (fun b => k b (P + 1)) (P + 1) :=
    CF.tcS_congr _ fun b _ => by rw [Nat.zero_add, Nat.one_mul, Nat.one_mul]
  rw [e, tcS_succLH, hz] at h
  omega

theorem sum1uH (k : Nat → Nat → Int) (P : Nat) (hH : HkH k (P + 1)) (c0 : Int) (hz : k 0 (P + 1) = c0)
    (hz1 : k 0 1 = c0) : CF.tcS (fun r => uH (P + 1) r * k r (P + 1)) (P + 1) = -2 * c0 := by
  rw [tcS_succLH]
  have e0 : uH (P + 1) 0 = 0 := rfl
  have e : CF.tcS (fun i => uH (P + 1) (i + 1) * k (i + 1) (P + 1)) P = CF.tcS (fun i => k (i + 1) (P + 1)) P :=
    CF.tcS_congr _ fun i hi => by
      have : uH (P + 1) (i + 1) = 1 := by unfold uH; rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega)]
      rw [this, Int.one_mul]
  rw [e0, Int.zero_mul, Int.zero_add, e, sum1H k P hH c0 hz hz1]

theorem sumAH (k : Nat → Nat → Int) (P q : Nat) (hH : HkH k q) (w : Nat → Int) :
    CF.tcS (fun a => w (a % (P + 1)) * k a ((P + 1) * q)) ((P + 1) * q) =
      -CF.tcS (fun a => w a * k (q * a) (P + 1)) (P + 1) := by
  refine (tcS_blkH _ (P + 1) q).trans ((CF.tcS_swap (fun c r => w (((P + 1) * c + r) % (P + 1)) *
    k ((P + 1) * c + r) ((P + 1) * q)) (P + 1) q).trans ?_)
  rw [← tcS_negH]
  refine CF.tcS_congr _ fun a ha => ?_
  have e : CF.tcS (fun c => w (((P + 1) * c + a) % (P + 1)) * k ((P + 1) * c + a) ((P + 1) * q)) q =
      CF.tcS (fun c => w a * k (a + (P + 1) * c) ((P + 1) * q)) q :=
    CF.tcS_congr _ fun c _ => by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  rw [e, CF.tcS_mul, hH P a, Int.mul_neg]

theorem sumBH (k : Nat → Nat → Int) (P Q : Nat)
    (hsc : ∀ c, k ((Q + 1) * c) ((P + 1) * (Q + 1)) = k c (P + 1)) (w : Nat → Int) :
    CF.tcS (fun a => w (a % (P + 1)) * vH (Q + 1) a * k a ((P + 1) * (Q + 1))) ((P + 1) * (Q + 1)) =
      CF.tcS (fun c => w (((Q + 1) * c) % (P + 1)) * k c (P + 1)) (P + 1) := by
  refine (tcS_blk2H _ (Q + 1) (P + 1)).trans (CF.tcS_congr _ fun c _ => ?_)
  rw [tcS_succLH]
  have ez : CF.tcS (fun i => w (((Q + 1) * c + (i + 1)) % (P + 1)) * vH (Q + 1) ((Q + 1) * c + (i + 1)) *
      k ((Q + 1) * c + (i + 1)) ((P + 1) * (Q + 1))) Q = 0 :=
    CF.tcS_zero _ fun i hi => by
      have : vH (Q + 1) ((Q + 1) * c + (i + 1)) = 0 := by
        unfold vH
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), if_neg (by omega)]
      rw [this, Int.mul_zero, Int.zero_mul]
  have e1 : vH (Q + 1) ((Q + 1) * c + 0) = 1 := by
    unfold vH; rw [Nat.add_zero, Nat.mul_mod_right, if_pos rfl]
  rw [ez, Int.add_zero, e1, Int.mul_one, Nat.add_zero, hsc]

/-- **`Σ_{(a,pq)=1} κ = 4κ(0)`** (generic form). -/
theorem sumPQ0H (k : Nat → Nat → Int) (P Q : Nat) (hp : IsPrime (P + 1)) (h3 : 3 ≤ P + 1)
    (hqp : (Q + 1) % (P + 1) ≠ 0) (hHp : HkH k (P + 1)) (hHq : HkH k (Q + 1))
    (hper : ∀ a c, k (a + (P + 1) * c) (P + 1) = k a (P + 1))
    (hsc : ∀ c, k ((Q + 1) * c) ((P + 1) * (Q + 1)) = k c (P + 1)) (c0 : Int) (hz : k 0 (P + 1) = c0)
    (hz1 : k 0 1 = c0) :
    CF.tcS (fun a => uH (P + 1) a * uH (Q + 1) a * k a ((P + 1) * (Q + 1))) ((P + 1) * (Q + 1)) = 4 * c0 := by
  have e : CF.tcS (fun a => uH (P + 1) a * uH (Q + 1) a * k a ((P + 1) * (Q + 1))) ((P + 1) * (Q + 1)) =
      CF.tcS (fun a => uH (P + 1) (a % (P + 1)) * k a ((P + 1) * (Q + 1)) -
        uH (P + 1) (a % (P + 1)) * vH (Q + 1) a * k a ((P + 1) * (Q + 1))) ((P + 1) * (Q + 1)) :=
    CF.tcS_congr _ fun a _ => by rw [uH_mod, uH_vH (Q + 1) a]; ring
  rw [e, tcS_subH, sumAH k P (Q + 1) hHq, sumBH k P Q hsc]
  have hk : ∀ a, k ((Q + 1) * a) (P + 1) = k (((Q + 1) * a) % (P + 1)) (P + 1) := fun a => by
    conv_lhs => rw [← Nat.mod_add_div ((Q + 1) * a) (P + 1)]
    exact hper _ _
  have eA : CF.tcS (fun a => uH (P + 1) a * k ((Q + 1) * a) (P + 1)) (P + 1) =
      CF.tcS (fun a => uH (P + 1) a * k a (P + 1)) (P + 1) := by
    rw [← permH hp (fun a => uH (P + 1) a * k a (P + 1)) (Q + 1) hqp]
    exact CF.tcS_congr _ fun a _ => by rw [hk, u_qaH hp h3 hqp]
  have eB : CF.tcS (fun c => uH (P + 1) (((Q + 1) * c) % (P + 1)) * k c (P + 1)) (P + 1) =
      CF.tcS (fun a => uH (P + 1) a * k a (P + 1)) (P + 1) :=
    CF.tcS_congr _ fun a _ => by rw [u_qaH hp h3 hqp]
  rw [eA, eB, sum1uH k P hHp c0 hz hz1]
  omega

/-- **`Σ_{(a,pq)=1} χ_p(a) κ = −2 χ_p(q) S_p`** (generic form). -/
theorem sumPQ1H (k : Nat → Nat → Int) (P Q : Nat) (hp : IsPrime (P + 1)) (h3 : 3 ≤ P + 1)
    (hqp : (Q + 1) % (P + 1) ≠ 0) (hHq : HkH k (Q + 1))
    (hper : ∀ a c, k (a + (P + 1) * c) (P + 1) = k a (P + 1))
    (hsc : ∀ c, k ((Q + 1) * c) ((P + 1) * (Q + 1)) = k c (P + 1)) :
    CF.tcS (fun a => chiP (P + 1) a * uH (Q + 1) a * k a ((P + 1) * (Q + 1))) ((P + 1) * (Q + 1)) =
      -2 * chiP (P + 1) (Q + 1) * CF.tcS (fun r => chiP (P + 1) r * k r (P + 1)) (P + 1) := by
  have e : CF.tcS (fun a => chiP (P + 1) a * uH (Q + 1) a * k a ((P + 1) * (Q + 1))) ((P + 1) * (Q + 1)) =
      CF.tcS (fun a => chiP (P + 1) (a % (P + 1)) * k a ((P + 1) * (Q + 1)) -
        chiP (P + 1) (a % (P + 1)) * vH (Q + 1) a * k a ((P + 1) * (Q + 1))) ((P + 1) * (Q + 1)) :=
    CF.tcS_congr _ fun a _ => by rw [chiP_modP, uH_vH]; ring
  rw [e, tcS_subH, sumAH k P (Q + 1) hHq, sumBH k P Q hsc]
  have hk : ∀ a, k ((Q + 1) * a) (P + 1) = k (((Q + 1) * a) % (P + 1)) (P + 1) := fun a => by
    conv_lhs => rw [← Nat.mod_add_div ((Q + 1) * a) (P + 1)]
    exact hper _ _
  have eA : CF.tcS (fun a => chiP (P + 1) a * k ((Q + 1) * a) (P + 1)) (P + 1) =
      chiP (P + 1) (Q + 1) * CF.tcS (fun r => chiP (P + 1) r * k r (P + 1)) (P + 1) := by
    rw [← CF.tcS_mul, ← permH hp (fun r => chiP (P + 1) (Q + 1) * (chiP (P + 1) r * k r (P + 1))) (Q + 1) hqp]
    exact CF.tcS_congr _ fun a _ => by rw [hk, ← chi_qaH hp h3 hqp a]; ring
  have eB : CF.tcS (fun c => chiP (P + 1) (((Q + 1) * c) % (P + 1)) * k c (P + 1)) (P + 1) =
      chiP (P + 1) (Q + 1) * CF.tcS (fun r => chiP (P + 1) r * k r (P + 1)) (P + 1) := by
    rw [← CF.tcS_mul]
    refine CF.tcS_congr _ fun a _ => ?_
    have := chi_qaH hp h3 hqp a
    rw [chiP_modP, chiP_mulP hp h3]
    rw [chiP_modP, chiP_mulP hp h3] at this
    have h2 := chiP_sqN (ndvd_intH hqp)
    generalize chiP (P + 1) (Q + 1) = x at this h2 ⊢
    generalize chiP (P + 1) a = y at this ⊢
    rw [show x * y * k a (P + 1) = x * (y * k a (P + 1)) by ring]
  rw [eA, eB]
  ring


/-! ## 4. The lifting identities for the cusp values `κ` -/

/-- `c · z` for `c ∈ ℤ`, `z ∈ ℤ[i]`. -/
def smulH (c : Int) (z : K41.GI) : K41.GI := (c * z.1, c * z.2)

theorem hk1H {L : Nat} (hl : IsPrime (L + 1)) (h3 : (L + 1) % 4 = 3) :
    HkH (fun a n => (K41.kappa a n).1) (L + 1) := fun N a => by
  have h := congrArg Prod.fst (heckeK hl h3 N a)
  rw [gsH_tcS] at h; exact h

theorem hk2H {L : Nat} (hl : IsPrime (L + 1)) (h3 : (L + 1) % 4 = 3) :
    HkH (fun a n => (K41.kappa a n).2) (L + 1) := fun N a => by
  have h := congrArg Prod.snd (heckeK hl h3 N a)
  rw [gsH_tcS] at h; exact h

theorem kper1H (P a c : Nat) : (K41.kappa (a + (P + 1) * c) (P + 1)).1 = (K41.kappa a (P + 1)).1 := by
  rw [kappa_perH _ _ _ (Nat.succ_pos P)]

theorem kper2H (P a c : Nat) : (K41.kappa (a + (P + 1) * c) (P + 1)).2 = (K41.kappa a (P + 1)).2 := by
  rw [kappa_perH _ _ _ (Nat.succ_pos P)]

theorem ksc1H (P Q c : Nat) : (K41.kappa ((Q + 1) * c) ((P + 1) * (Q + 1))).1 = (K41.kappa c (P + 1)).1 := by
  rw [Nat.mul_comm (P + 1) (Q + 1), kappa_scH _ _ _ (Nat.succ_pos Q) (Nat.succ_pos P)]

theorem ksc2H (P Q c : Nat) : (K41.kappa ((Q + 1) * c) ((P + 1) * (Q + 1))).2 = (K41.kappa c (P + 1)).2 := by
  rw [Nat.mul_comm (P + 1) (Q + 1), kappa_scH _ _ _ (Nat.succ_pos Q) (Nat.succ_pos P)]

theorem ndvd_primeH {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≠ q) : q % p ≠ 0 := fun h => by
  rcases hq.2 p (Nat.dvd_of_mod_eq_zero h) with h1 | h1
  · have := hp.1; omega
  · exact hpq h1

/-- Birch's sum as an integer sum: `S_p = Σ_{r<p} χ_p(r) κ(4r/p)`. -/
theorem Ssum_tcSH (P : Nat) : ∀ m, m ≤ P → K41.Ssum (P + 1) m =
    (CF.tcS (fun r => chiP (P + 1) r * (K41.kappa r (P + 1)).1) (m + 1),
     CF.tcS (fun r => chiP (P + 1) r * (K41.kappa r (P + 1)).2) (m + 1))
  | 0, _ => by
    show ((0 : Int), (0 : Int)) = ((0 : Int) + chiP (P + 1) 0 * _, (0 : Int) + chiP (P + 1) 0 * _)
    rw [chiP_zeroP, Int.zero_mul, Int.zero_mul]; rfl
  | m + 1, hm => by
    show ((K41.Ssum (P + 1) m).1 + K41.leg (m + 1) (P + 1) * (K41.kappa (m + 1) (P + 1)).1,
      (K41.Ssum (P + 1) m).2 + K41.leg (m + 1) (P + 1) * (K41.kappa (m + 1) (P + 1)).2) = _
    rw [Ssum_tcSH P m (by omega), legP_eq (by omega)]; rfl

theorem S_tcSH (P : Nat) : K41.S (P + 1) =
    (CF.tcS (fun r => chiP (P + 1) r * (K41.kappa r (P + 1)).1) (P + 1),
     CF.tcS (fun r => chiP (P + 1) r * (K41.kappa r (P + 1)).2) (P + 1)) :=
  Ssum_tcSH P P (Nat.le_refl P)

/-- **Lifting identity, `k = 1`**: `Σ_{0<a<p} κ(4a/p) = −2` for every prime `p ≡ 3 (mod 4)`. -/
theorem lift_p {p : Nat} (hp : IsPrime p) (h3 : p % 4 = 3) :
    gsH (fun a => K41.kappa (a + 1) p) (p - 1) = (-2, 0) := by
  obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by have := hp.1; omega⟩
  rw [Nat.add_sub_cancel, gsH_tcS]
  have e1 := sum1H _ P (hk1H hp h3) 1 (congrArg Prod.fst (kappa_zeroH _ (Nat.succ_pos P))) (congrArg Prod.fst (kappa_zeroH _ Nat.one_pos))
  have e2 := sum1H _ P (hk2H hp h3) 0 (congrArg Prod.snd (kappa_zeroH _ (Nat.succ_pos P))) (congrArg Prod.snd (kappa_zeroH _ Nat.one_pos))
  rw [e1, e2]; rfl

/-- **Lifting identity for `pq`, trivial character**: `Σ_{(a,pq)=1} κ(4a/pq) = 4`, `p ≠ q` primes `≡ 3 (mod 4)`. -/
theorem lift_pq {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3p : p % 4 = 3) (h3q : q % 4 = 3) (hpq : p ≠ q) :
    gsH (fun a => smulH (uH p a * uH q a) (K41.kappa a (p * q))) (p * q) = (4, 0) := by
  have hqp := ndvd_primeH hp hq hpq
  obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by have := hp.1; omega⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by have := hq.1; omega⟩
  rw [gsH_tcS]
  have e1 := sumPQ0H (fun a n => (K41.kappa a n).1) P Q hp (by omega) hqp (hk1H hp h3p) (hk1H hq h3q)
    (kper1H P) (ksc1H P Q) 1 (congrArg Prod.fst (kappa_zeroH _ (Nat.succ_pos P))) (congrArg Prod.fst (kappa_zeroH _ Nat.one_pos))
  have e2 := sumPQ0H (fun a n => (K41.kappa a n).2) P Q hp (by omega) hqp (hk2H hp h3p) (hk2H hq h3q)
    (kper2H P) (ksc2H P Q) 0 (congrArg Prod.snd (kappa_zeroH _ (Nat.succ_pos P))) (congrArg Prod.snd (kappa_zeroH _ Nat.one_pos))
  exact Prod.ext (e1.trans rfl) (e2.trans rfl)

/-- **Lifting identity for `pq`, character `χ_p`**: `Σ_{(a,pq)=1} (a/p) κ(4a/pq) = −2 (q/p) S_p`. -/
theorem lift_pq_p {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3p : p % 4 = 3) (h3q : q % 4 = 3)
    (hpq : p ≠ q) :
    gsH (fun a => smulH (chiP p a * uH q a) (K41.kappa a (p * q))) (p * q) = smulH (-2 * chiP p q) (K41.S p) := by
  have hqp := ndvd_primeH hp hq hpq
  obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by have := hp.1; omega⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by have := hq.1; omega⟩
  rw [gsH_tcS, S_tcSH]
  have e1 := sumPQ1H (fun a n => (K41.kappa a n).1) P Q hp (by omega) hqp (hk1H hq h3q) (kper1H P) (ksc1H P Q)
  have e2 := sumPQ1H (fun a n => (K41.kappa a n).2) P Q hp (by omega) hqp (hk2H hq h3q) (kper2H P) (ksc2H P Q)
  exact Prod.ext e1 e2

/-- **Lifting identity for `pq`, character `χ_q`**: `Σ_{(a,pq)=1} (a/q) κ(4a/pq) = −2 (p/q) S_q`. -/
theorem lift_pq_q {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3p : p % 4 = 3) (h3q : q % 4 = 3)
    (hpq : p ≠ q) :
    gsH (fun a => smulH (chiP q a * uH p a) (K41.kappa a (p * q))) (p * q) = smulH (-2 * chiP q p) (K41.S q) := by
  have h := lift_pq_p hq hp h3q h3p (Ne.symm hpq)
  rw [Nat.mul_comm q p] at h
  exact h


/-! ## 5. The sum over squares: `S_p = Q_p + 2` -/

theorem tcS_mulR (f : Nat → Int) (c : Int) (n : Nat) : CF.tcS (fun i => f i * c) n = CF.tcS f n * c := by
  rw [show (fun i => f i * c) = (fun i => c * f i) from funext fun i => Int.mul_comm _ _, CF.tcS_mul, Int.mul_comm]

/-- Fibres: `Σ_{b<n} G(σ b) = Σ_{a<m} #{b < n : σ b = a} G(a)` when `σ` maps `[0, n)` into `[0, m)`. -/
theorem fibH (σ : Nat → Nat) (G : Nat → Int) (m n : Nat) (hσ : ∀ b, b < n → σ b < m) :
    CF.tcS (fun b => G (σ b)) n =
      CF.tcS (fun a => CF.tcS (fun b => if σ b = a then 1 else 0) n * G a) m := by
  have e : CF.tcS (fun b => G (σ b)) n =
      CF.tcS (fun b => CF.tcS (fun a => (if σ b = a then 1 else 0) * G a) m) n :=
    CF.tcS_congr _ fun b hb => by
      exact (show G (σ b) = (if σ b = σ b then (1 : Int) else 0) * G (σ b) by rw [if_pos rfl, Int.one_mul]).trans
        (CF.tcS_one (f := fun a => (if σ b = a then 1 else 0) * G a) (i0 := σ b) m (hσ b hb)
          fun i _ hne => by
            show (if σ b = i then (1 : Int) else 0) * G i = 0
            rw [if_neg (fun h => hne h.symm), Int.zero_mul]).symm
  rw [e, CF.tcS_swap (fun b a => (if σ b = a then (1 : Int) else 0) * G a) m n]
  refine CF.tcS_congr _ fun a _ => ?_
  rw [← tcS_mulR]

theorem sumN_tcSH (g : Nat → Nat) : ∀ n, ((CF.sumN g n : Nat) : Int) = CF.tcS (fun i => (g i : Int)) n
  | 0 => rfl
  | n + 1 => by
    show ((CF.sumN g n + g n : Nat) : Int) = CF.tcS (fun i => (g i : Int)) n + (g n : Int)
    rw [Int.natCast_add, sumN_tcSH g n]

theorem sq_iffH (p Y a : Nat) (hp : 0 < p) (ha : a < p) :
    CF.zmodz p ((Y : Int) ^ 2 - a) = true ↔ (Y * Y) % p = a := by
  rw [CF.zmodz_iff, Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show (Y : Int) ^ 2 = ((Y * Y : Nat) : Int) by push_cast; ring, ← Int.natCast_mod,
    Int.emod_eq_of_lt (Int.natCast_nonneg a) (by omega)]
  constructor
  · intro h; omega
  · intro h; omega

/-- The number of square roots of `a` mod `p`: `sqc p a = #{b < p : b² ≡ a}`. -/
theorem sqc_cntH (p a : Nat) (hp : 0 < p) (ha : a < p) :
    ((CF.sqc p a : Nat) : Int) = CF.tcS (fun b => if (b * b) % p = a then 1 else 0) p := by
  unfold CF.sqc
  rw [sumN_tcSH]
  refine CF.tcS_congr _ fun Y _ => ?_
  by_cases h : (Y * Y) % p = a
  · rw [if_pos h, (sq_iffH p Y a hp ha).mpr h]; rfl
  · have h' : CF.zmodz p ((Y : Int) ^ 2 - a) = false := by
      cases e : CF.zmodz p ((Y : Int) ^ 2 - a) with
      | false => rfl
      | true => exact absurd ((sq_iffH p Y a hp ha).mp e) h
    rw [if_neg h, h']; rfl

theorem chi_cubeH (x : Int) (h : x = -1 ∨ x = 0 ∨ x = 1) : x * (x * x) = x ∧ (x * x) * (x * x) = x * x := by
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- Generic form: `Σ_r χ_p(r) k(r, p) = Σ_{p ∤ b} k(b², p) + 2c₀`. -/
theorem sumSQH (k : Nat → Nat → Int) (P : Nat) (hp : IsPrime (P + 1)) (h3 : 3 ≤ P + 1) (hH : HkH k (P + 1))
    (hper : ∀ a c, k (a + (P + 1) * c) (P + 1) = k a (P + 1)) (c0 : Int) (hz : k 0 (P + 1) = c0)
    (hz1 : k 0 1 = c0) :
    CF.tcS (fun r => chiP (P + 1) r * k r (P + 1)) (P + 1) =
      CF.tcS (fun b => uH (P + 1) b * k (b * b) (P + 1)) (P + 1) + 2 * c0 := by
  have e1 : CF.tcS (fun b => uH (P + 1) b * k (b * b) (P + 1)) (P + 1) =
      CF.tcS (fun b => (fun r => uH (P + 1) r * k r (P + 1)) ((b * b) % (P + 1))) (P + 1) :=
    CF.tcS_congr _ fun b _ => by
      show uH (P + 1) b * k (b * b) (P + 1) = uH (P + 1) ((b * b) % (P + 1)) * k ((b * b) % (P + 1)) (P + 1)
      have hk : k (b * b) (P + 1) = k ((b * b) % (P + 1)) (P + 1) := by
        conv_lhs => rw [← Nat.mod_add_div (b * b) (P + 1)]
        exact hper _ _
      rw [hk, uH_mod, uH_chi (P + 1) b, uH_chi (P + 1) (b * b), chiP_mulP hp h3, (chi_cubeH _ (chiP_valsP _ b)).2]
  rw [e1.trans (fibH (fun b => (b * b) % (P + 1)) (fun r => uH (P + 1) r * k r (P + 1)) (P + 1) (P + 1)
    (fun b _ => Nat.mod_lt _ (Nat.succ_pos P)))]
  have e2 : CF.tcS (fun a => CF.tcS (fun b => if (b * b) % (P + 1) = a then 1 else 0) (P + 1) *
      (uH (P + 1) a * k a (P + 1))) (P + 1) =
      CF.tcS (fun a => uH (P + 1) a * k a (P + 1) + chiP (P + 1) a * k a (P + 1)) (P + 1) :=
    CF.tcS_congr _ fun a ha => by
      rw [← sqc_cntH _ _ (Nat.succ_pos P) ha]
      have hl : chiP (P + 1) a = (CF.sqc (P + 1) a : Int) - 1 := chiP_legP hp h3 a
      have hc := (chi_cubeH _ (chiP_valsP (P + 1) a)).1
      rw [uH_chi]
      generalize chiP (P + 1) a = x at hl hc
      have hs : (CF.sqc (P + 1) a : Int) = x + 1 := by omega
      rw [hs]
      generalize k a (P + 1) = y
      rw [show (x + 1) * (x * x * y) = (x * (x * x)) * y + x * x * y by ring, hc]
      ring
  rw [e2, CF.tcS_add, sum1uH k P hH c0 hz hz1]
  omega

/-- `Q_p = Σ_{p ∤ b} κ(4b²/p)`. -/
def QH (p : Nat) : K41.GI := gsH (fun b => smulH (uH p b) (K41.kappa (b * b) p)) p

/-- **The sum over squares**: `S_p = Q_p + 2` for every prime `p ≡ 3 (mod 4)`. -/
theorem S_eq_Q {p : Nat} (hp : IsPrime p) (h3 : p % 4 = 3) : K41.S p = gaddH (QH p) (2, 0) := by
  obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by have := hp.1; omega⟩
  rw [S_tcSH, QH, gsH_tcS]
  have e1 := sumSQH _ P hp (by omega) (hk1H hp h3) (kper1H P) 1
    (congrArg Prod.fst (kappa_zeroH _ (Nat.succ_pos P))) (congrArg Prod.fst (kappa_zeroH _ Nat.one_pos))
  have e2 := sumSQH _ P hp (by omega) (hk2H hp h3) (kper2H P) 0
    (congrArg Prod.snd (kappa_zeroH _ (Nat.succ_pos P))) (congrArg Prod.snd (kappa_zeroH _ Nat.one_pos))
  unfold gaddH
  exact Prod.ext (e1.trans (by rfl)) (e2.trans (by rfl))


end TDLean.Millennium.BSD.MCx
