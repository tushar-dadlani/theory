/-
  TDLean.Constructive.CxZetaBits -- **W395: `ζ′/ζ ≪ log T` on the cover**.

  The constant `LTn(T)` of `Cx.zeta_ld_cover` is linear in the bit length `t(T)` of `A(T)·k_max(T)`. Here, by
  bookkeeping with powers of two:
  * `Cx.stepK_bits`: `k + 1 ≤ 2^b`, `A ≤ 2^a` ⇒ `stepK k A 1 + 1 ≤ 2^(9b + 8a + 10 + e)` (`e = eN1`);
  * `Cx.iterK_bits`: `iterK 11 A J + 1 ≤ 2^(10^J (8a + 14 + e))`;
  * `Cx.Az_bits`: `A(T) ≤ 2^(α(L+1))` with `T + 6 ≤ 2^L`, `α` depending on `j` only;
  * **`Cx.tT_log`**: `t(T) ≤ C (log₂(T+6) + 2)`, so **`Cx.zeta_ld_log`**: under `ZeroFreeHalfPlaneU σ₀`,
    **`|G′(s)| ≤ K (log₂(T+6) + 2)·|G(s)|`** on `σ_L + 4ρ + θ ≤ Re s ≤ 2`, `|Im s| ≤ T` — i.e. `ζ′/ζ ≪ log T`
    (with a constant of size about `10^{64m}`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaLogDeriv

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ### Powers of two -/

theorem p2_mul {x y a b : Nat} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [Nat.pow_add]; exact Nat.mul_le_mul hx hy

theorem p2_add {x y a b : Nat} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x + y ≤ 2 ^ (a + b + 1) := by
  have ha : 2 ^ a ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.pow_succ]; omega

theorem p2_pow {x a : Nat} (k : Nat) (hx : x ≤ 2 ^ a) : x ^ k ≤ 2 ^ (a * k) := by
  rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hx k

theorem p2_self (n : Nat) : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self

theorem p2_lt_succ (E : Nat) : 2 ^ E < 2 ^ (E + 1) := by
  rw [Nat.pow_succ]; have := Nat.two_pow_pos E; omega

theorem p2_mono {x a b : Nat} (hx : x ≤ 2 ^ a) (h : a ≤ b) : x ≤ 2 ^ b :=
  Nat.le_trans hx (Nat.pow_le_pow_right (by omega) h)

/-! ### The chain's rate -/

theorem stepK_bits {k A a b : Nat} (hk : k + 1 ≤ 2 ^ b) (hA : A ≤ 2 ^ a) :
    stepK k A 1 + 1 ≤ 2 ^ (9 * b + 8 * a + 10 + eN1) := by
  have h1 : A * (2 * (k + 1)) ≤ 2 ^ (a + (1 + b)) := p2_mul hA (p2_mul (show 2 ≤ 2 ^ 1 by decide) hk)
  have h2 := p2_pow (4 * (1 + 1)) h1
  have h3 := p2_mul h2 (p2_self eN1)
  have h4 := p2_mul (show 2 ≤ 2 ^ 1 by decide) h3
  have h5 := p2_mul hk h4
  have h6 : stepK k A 1 + 1 ≤ (k + 1) * (2 * ((A * (2 * (k + 1))) ^ (4 * (1 + 1)) * eN1)) + 1 := by
    show (k + 1) * (2 * ((A * (2 * (k + 1))) ^ (4 * (1 + 1)) * eN1)) - 1 + 1 ≤ _
    omega
  refine Nat.le_trans h6 (Nat.le_trans (p2_add h5 (show 1 ≤ 2 ^ 0 by decide)) (Nat.pow_le_pow_right (by omega) ?_))
  iring_nf; omega

theorem iterK_bits {A a : Nat} (hA : A ≤ 2 ^ a) : ∀ J, iterK 11 A J + 1 ≤ 2 ^ (10 ^ J * (8 * a + 14 + eN1))
  | 0 => by
    show 12 ≤ 2 ^ (1 * (8 * a + 14 + eN1))
    exact p2_mono (show 12 ≤ 2 ^ 14 by decide) (by omega)
  | J + 1 => by
    have ih := iterK_bits hA J
    have s := stepK_bits ih hA
    refine Nat.le_trans s (Nat.pow_le_pow_right (by omega) ?_)
    have hP : 1 ≤ 10 ^ J := Nat.one_le_pow _ _ (by omega)
    have hM : 8 * a + 14 + eN1 ≤ 10 ^ J * (8 * a + 14 + eN1) := Nat.le_mul_of_pos_left _ hP
    rw [Nat.pow_succ, Nat.mul_comm (10 ^ J) 10, Nat.mul_assoc]
    omega

/-! ### The growth constant `A(T)` -/

/-- `A(T) ≤ 2^(a(c₁, j, L))` for `T + 6 ≤ 2^L`, in variables (`c₁ = Cbd 1 + 2`). -/
theorem az_gen {c1 j Sy L : Nat} (hS : Sy + 5 ≤ 2 ^ L) :
    (Sy + 4 + 1) * (2 * ((2 * (1 + c1 * (Sy + 4 + 1)) * (j + 1) + 1) ^ (j + 1) + (Sy + 4) + 1) +
      4 * ((2 * (1 + c1 * (Sy + 4 + 1)) * (j + 1) + 1) ^ (j + 1) + (Sy + 4) + 2) + 1) ≤
    2 ^ ((2 * (c1 + j + 5) * (j + 2) + 20) * (L + 1)) := by
  have hc : c1 ≤ 2 ^ c1 := p2_self c1
  have hK : 1 + c1 * (Sy + 4 + 1) ≤ 2 ^ (0 + (c1 + L) + 1) := p2_add (by decide) (p2_mul hc hS)
  have hX := p2_add (p2_mul (p2_mul (show 2 ≤ 2 ^ 1 by decide) hK) (p2_self (j + 1))) (show 1 ≤ 2 ^ 0 by decide)
  have hP := p2_pow (j + 1) hX
  have hN := p2_add hP (show Sy + 4 ≤ 2 ^ L by omega)
  generalize (2 * (1 + c1 * (Sy + 4 + 1)) * (j + 1) + 1) ^ (j + 1) + (Sy + 4) = N at hN ⊢
  have h1 := p2_mul (show 2 ≤ 2 ^ 1 by decide) (p2_add hN (show 1 ≤ 2 ^ 0 by decide))
  have h2 := p2_mul (show 4 ≤ 2 ^ 2 by decide) (p2_add hN (show 2 ≤ 2 ^ 1 by decide))
  have h3 := p2_add (p2_add h1 h2) (show 1 ≤ 2 ^ 0 by decide)
  have h4 := p2_mul (show Sy + 4 + 1 ≤ 2 ^ L by omega) h3
  refine Nat.le_trans h4 (Nat.pow_le_pow_right (by omega) ?_)
  have hX : (c1 + j + 4) * (j + 1) ≤ (c1 + j + 5) * (j + 2) := Nat.mul_le_mul (by omega) (by omega)
  have hY : L * (j + 1) ≤ L * ((c1 + j + 5) * (j + 2)) :=
    Nat.mul_le_mul_left _ (Nat.le_trans (by omega : j + 1 ≤ j + 2) (Nat.le_mul_of_pos_left _ (by omega)))
  have e1 : (1 + (0 + (c1 + L) + 1) + (j + 1) + 0 + 1) * (j + 1) = (c1 + j + 4) * (j + 1) + L * (j + 1) := by iring
  have e2 : (2 * (c1 + j + 5) * (j + 2) + 20) * (L + 1) =
      2 * (L * ((c1 + j + 5) * (j + 2))) + 2 * ((c1 + j + 5) * (j + 2)) + 20 * L + 20 := by iring
  rw [e1, e2]
  generalize (c1 + j + 4) * (j + 1) = X at *; generalize L * (j + 1) = Y at *
  generalize L * ((c1 + j + 5) * (j + 2)) = W at *; generalize (c1 + j + 5) * (j + 2) = Z at *
  omega

theorem Az_bits (j T L : Nat) (hL : T + 6 ≤ 2 ^ L) :
    Az j (T + 1) ≤ 2 ^ ((2 * ((Cbd 1 + 2) + j + 5) * (j + 2) + 20) * (L + 1)) :=
  az_gen (c1 := Cbd 1 + 2) (Sy := T + 1) (by omega)

/-! ### The bit length `t(T)` -/

/-- The slope of `t(T)` in `log₂ T`. -/
abbrev Ct (j m : Nat) : Nat :=
  (1 + 8 * 10 ^ (64 * m + 65)) * (2 * ((Cbd 1 + 2) + j + 5) * (j + 2) + 20) + 10 ^ (64 * m + 65) * (14 + eN1) + 2

theorem tT_gen {A a P e L α : Nat} (hA1 : 1 ≤ A) {k : Nat} (hk : k + 1 ≤ 2 ^ (P * (8 * a + 14 + e)))
    (hA : A ≤ 2 ^ a) (ha : a ≤ α * (L + 1)) :
    Nat.log2 (A * (2 * (k + 1))) + 1 ≤ ((1 + 8 * P) * α + P * (14 + e) + 2) * (L + 1) := by
  have hX : A * (2 * (k + 1)) ≤ 2 ^ (a + (1 + P * (8 * a + 14 + e))) := p2_mul hA (p2_mul (by decide) hk)
  have hX0 : A * (2 * (k + 1)) ≠ 0 := Nat.ne_of_gt (Nat.le_trans hA1 (Nat.le_mul_of_pos_right _ (by omega)))
  have hl : Nat.log2 (A * (2 * (k + 1))) < a + (1 + P * (8 * a + 14 + e)) + 1 :=
    (Nat.log2_lt hX0).mpr (Nat.lt_of_le_of_lt hX (p2_lt_succ _))
  have h8 : P * (8 * a) ≤ P * (8 * (α * (L + 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha)
  have hL : 1 ≤ L + 1 := by omega
  have e1 : P * (14 + e) ≤ P * (14 + e) * (L + 1) := Nat.le_mul_of_pos_right _ hL
  have e2 : 2 ≤ 2 * (L + 1) := Nat.le_mul_of_pos_right _ hL
  have e3 : ((1 + 8 * P) * α + P * (14 + e) + 2) * (L + 1) =
      α * (L + 1) + 8 * (P * (α * (L + 1))) + P * (14 + e) * (L + 1) + 2 * (L + 1) := by iring
  have e4 : P * (8 * a + 14 + e) = 8 * (P * a) + P * (14 + e) := by iring
  have e5 : P * (8 * (α * (L + 1))) = 8 * (P * (α * (L + 1))) := by iring
  have e6 : P * (8 * a) = 8 * (P * a) := by iring
  rw [e3]; rw [e4] at hl; rw [e5, e6] at h8
  omega

theorem ld_nat {K1 t c L D : Nat} (ht : t ≤ c * L) (hL : 1 ≤ L) :
    K1 + (16 * (t + 1) + 1 + 1) * D ≤ (K1 + (16 * (c + 1) + 2) * D) * L := by
  have a1 : K1 ≤ K1 * L := Nat.le_mul_of_pos_right _ hL
  have a2 : 16 * (t + 1) + 1 + 1 ≤ (16 * (c + 1) + 2) * L := by
    have e : (16 * (c + 1) + 2) * L = 16 * (c * L) + 18 * L := by iring
    rw [e]; omega
  have a3 := Nat.mul_le_mul_right D a2
  have e2 : (K1 + (16 * (c + 1) + 2) * D) * L = K1 * L + (16 * (c + 1) + 2) * L * D := by iring
  rw [e2]; omega

/-- **`t(T) = O(log T)`**: `t(T) ≤ Ct·(log₂(T+6) + 2)`. -/
theorem tT_log (j m T : Nat) : tT j m T ≤ Ct j m * (Nat.log2 (T + 6) + 1 + 1) := by
  have hL : T + 6 ≤ 2 ^ (Nat.log2 (T + 6) + 1) := Nat.le_of_lt Nat.lt_log2_self
  have hA := Az_bits j T _ hL
  have hA1 : 1 ≤ Az j (T + 1) := Nat.mul_pos (by omega) (by omega)
  exact tT_gen hA1 (iterK_bits hA _) hA (Nat.le_refl _)

/-- **Step 2a, `ζ′/ζ ≪ log T`.** Under a uniform zero-free half-plane `Re s > σ₀`: there is `K` with
**`|G′(s)| ≤ K·(log₂(T+6) + 2)·|G(s)|`**, `G = (s−1)ζ`, on `σ_L + 4ρ + θ ≤ Re s ≤ 2`, `|Im s| ≤ T`. -/
theorem zeta_ld_log {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) :
    ∃ K : Nat, ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (norm (zeta1D j' S' s hs' hS'))
        (R.ofQ (mq (K * (Nat.log2 (T + 6) + 1 + 1))) * norm (zeta1 j' S' s hs' hS')) := by
  obtain ⟨K1, hK1⟩ := zeta_ld_cover hz hj h0 h1 hm
  refine ⟨K1 + (16 * (Ct j m + 1) + 2) * (2 * (1 * 2) * (2 * (mD m + 1))), fun T s j' S' hs' hS' hre hre2 hT => ?_⟩
  refine R.le_trans (hK1 T hs' hS' hre hre2 hT) (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr
    (ld_nat (tT_log j m T) (by omega))))) (norm_nonneg _))

end Cx

end TDLean.Constructive
