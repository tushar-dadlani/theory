/-
  TDLean.Millennium.BSDpZeroCx4 -- **the cusp limits of the Eichler integral of `32a2` at every cusp `4a/p`**,
  uniform in `p`, choice-free.

  * **`kapO_someP`**: the recursion `κ` terminates with fuel `q + 1` at every `p/q`, `q ≥ 1`: with `k = rnd p q`,
    `r = p − kq` one has `−q ≤ 2r < q`, so the new denominator `2|r|` is `< q` except in the tie `2r = −q`,
    where the next argument `q/q` is an integer;
  * **`kappa_specP`**: hence `kapO (n+2) (4a) n = some (κ(4a/n))` for every `n ≥ 1`;
  * **`cuspP`**: the cusp limits `R(t − 4ai/n) → κ(4a/n) Φ̂` as `t → 0⁺`, with explicit moduli, for every `n ≥ 1`
    and every `a` (`cuspZ41` with the shift and Fricke rules of `32a2`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx9d
import TDLean.Millennium.BSD41ZeroCx10

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-! ## Termination of `κ` -/

/-- `−q ≤ 2(p − kq) < q` for `k = rnd p q`, `q > 0`. -/
theorem rnd_boundsP (p Q : Int) (hQ : 0 < Q) :
    -Q ≤ 2 * (p - K41.rnd p Q * Q) ∧ 2 * (p - K41.rnd p Q * Q) < Q := by
  unfold K41.rnd
  have h2Q : (0 : Int) < 2 * Q := by omega
  have hd := Int.emod_add_ediv (2 * p + Q) (2 * Q)
  have h0 := Int.emod_nonneg (2 * p + Q) (show 2 * Q ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (2 * p + Q) h2Q
  generalize (2 * p + Q) / (2 * Q) = k at hd ⊢
  generalize (2 * p + Q) % (2 * Q) = M at hd h0 h1
  have e : 2 * Q * k = 2 * (k * Q) := by rw [Int.mul_comm k Q, Int.mul_assoc]
  rw [e] at hd
  generalize k * Q = X at hd ⊢
  constructor <;> omega

/-- `rnd q q = 1`. -/
theorem rnd_selfP (Q : Int) (hQ : 0 < Q) : K41.rnd Q Q = 1 := by
  have h := rnd_boundsP Q Q hQ
  generalize hk : K41.rnd Q Q = k at h
  have e : 2 * (Q - k * Q) = Q * (2 - 2 * k) := by ring
  rw [e] at h
  rcases h with ⟨h1, h2⟩
  have hk1 : k ≤ 1 := by
    rcases Int.lt_or_le 1 k with hk | hk
    · exfalso
      have : Q * (2 - 2 * k) ≤ Q * (-2) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · exact hk
  have hk2 : 1 ≤ k := by
    rcases Int.lt_or_le k 1 with hk | hk
    · exfalso
      have : Q * 2 ≤ Q * (2 - 2 * k) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · exact hk
  omega

/-- `κ(q/q)` with fuel `≥ 1`. -/
theorem kapO_selfP (f : Nat) (Q : Int) (hQ : 0 < Q) : ∃ v, K41.kapO (f + 1) Q Q = some v := by
  show ∃ v, (if Q - K41.rnd Q Q * Q = 0 then some (K41.ipow (K41.rnd Q Q)) else
    ((if 0 < Q - K41.rnd Q Q * Q then K41.kapO f (-Q) (2 * (Q - K41.rnd Q Q * Q))
      else K41.kapO f Q (-2 * (Q - K41.rnd Q Q * Q))).map fun z =>
        K41.gmul (K41.ipow (K41.rnd Q Q)) (1 - z.1, -z.2))) = some v
  rw [rnd_selfP Q hQ, if_pos (by rw [Int.one_mul, Int.sub_self])]
  exact ⟨_, rfl⟩

/-- **`κ` terminates**: `kapO f p (n+1) = some _` for every fuel `f ≥ n + 2`. -/
theorem kapO_someP : ∀ n : Nat, ∀ f : Nat, n + 2 ≤ f → ∀ p : Int, ∃ v, K41.kapO f p ((n : Int) + 1) = some v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf p
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hb := rnd_boundsP p ((n : Int) + 1) (by omega)
    show ∃ v, (if p - K41.rnd p ((n : Int) + 1) * ((n : Int) + 1) = 0 then some (K41.ipow (K41.rnd p ((n : Int) + 1)))
      else ((if 0 < p - K41.rnd p ((n : Int) + 1) * ((n : Int) + 1) then
          K41.kapO f' (-((n : Int) + 1)) (2 * (p - K41.rnd p ((n : Int) + 1) * ((n : Int) + 1)))
        else K41.kapO f' ((n : Int) + 1) (-2 * (p - K41.rnd p ((n : Int) + 1) * ((n : Int) + 1)))).map fun z =>
          K41.gmul (K41.ipow (K41.rnd p ((n : Int) + 1))) (1 - z.1, -z.2))) = some v
    generalize K41.rnd p ((n : Int) + 1) = k at hb ⊢
    generalize hr : p - k * ((n : Int) + 1) = r at hb ⊢
    by_cases h0 : r = 0
    · rw [if_pos h0]; exact ⟨_, rfl⟩
    rw [if_neg h0]
    by_cases hpos : 0 < r
    · rw [if_pos hpos]
      have hn' : (2 * r - 1).toNat < n := by omega
      obtain ⟨w, hw⟩ := ih _ hn' f' (by omega) (-((n : Int) + 1))
      rw [show (((2 * r - 1).toNat : Nat) : Int) + 1 = 2 * r by omega] at hw
      rw [hw]; exact ⟨_, rfl⟩
    · rw [if_neg hpos]
      by_cases htie : -2 * r = (n : Int) + 1
      · rw [htie]
        obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
        obtain ⟨w, hw⟩ := kapO_selfP f'' ((n : Int) + 1) (by omega)
        rw [hw]; exact ⟨_, rfl⟩
      · have hn' : (-2 * r - 1).toNat < n := by omega
        obtain ⟨w, hw⟩ := ih _ hn' f' (by omega) ((n : Int) + 1)
        rw [show (((-2 * r - 1).toNat : Nat) : Int) + 1 = -2 * r by omega] at hw
        rw [hw]; exact ⟨_, rfl⟩

/-- **`kapO (n+2) (4a) n = some κ(4a/n)`** for every `n ≥ 1`. -/
theorem kappa_specP (a q : Nat) :
    K41.kapO (q + 1 + 2) (((4 * a : Nat) : Int)) ((q : Int) + 1) = some (K41.kappa a (q + 1)) := by
  obtain ⟨v, hv⟩ := kapO_someP q (q + 1 + 2) (by omega) ((4 * a : Nat) : Int)
  have e : K41.kappa a (q + 1) = v := by
    unfold K41.kappa
    rw [show (4 * (a : Int)) = (((4 * a : Nat) : Int)) by push_cast; rfl,
      show (((q + 1 : Nat)) : Int) = (q : Int) + 1 by push_cast; rfl, hv]
    rfl
  rw [e]; exact hv

/-! ## The cusp limits -/

/-- **The cusp limits for `32a2` at `4a/n`**, `n = q + 1`, every `a`, with explicit moduli:
  `‖R(t − 4ai/n) − κ(4a/n) Φ̂‖ ≤ 1/(e+1)` for `1/(k+1) ≤ t ≤ 1/(T+1)`. -/
theorem cuspP (q a0 e : Nat) :
    ∃ T : Nat, ∀ (t : R) (k : Nat), R.Le (R.ofQ (invSucc k)) t → R.Le t (R.ofQ (invSucc T)) →
      R.Le (norm (RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a0) * invSucc q))⟩ +
        -(gZ41 (K41.kappa a0 (q + 1)) * PhZ41))) (R.ofQ (invSucc e)) :=
  cuspZ41 aN_W32_bd aW32_mod4Z41 frickeW32Z41 (kappa_specP a0 q) e

end TDLean.Millennium.BSD.MCx
