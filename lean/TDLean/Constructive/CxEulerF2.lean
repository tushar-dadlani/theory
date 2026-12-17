/-
  TDLean.Constructive.CxEulerF2 -- **the Euler product of `f_N(a)/a²`, prime by prime** (W717, Selberg constants C3).

  `Cx.sumF_le` bounded `Σ_{a ≤ Q} f_N(a)/a² ≤ ∏ᵢ(1 + 1537/pᵢ²) ≤ e^{1537}`, one constant for all primes. The constant `1537`
  is nearly sharp at `p = 2` (`f_N(2^k) = 6(2k+4)²2^k`), but for `p ≥ 3` the same invariant in base 3,
  **`T(E)3^E ≤ p^{2E−2}((p²+241)3^E + 54(14·3^E − (2E²+14E+26)))`** (`Cx.T_inv3`, from `Σ_{k≥2}(2k+4)²3^{−k} = 14`), gives
  **`T(E) ≤ p^{2E−2}(p² + 997)`** (`Cx.Tf_le3`). So `Σ_{a ≤ n+1} f_N(a)/a² ≤ ∏_{i ≤ n}(1 + K_i/pᵢ²)` with `K₀ = 1537`,
  `K_i = 997` (`Cx.sumF_leV`). The first 40 factors multiply to at most `2^{46}` (`Cx.PrKv_40`, by the kernel), and the
  rest to at most `e^{997/41}` (`Cx.PrKv_tail`, `pᵢ² ≥ (i+1)(i+2)` telescoping), so
  **`Σ_{a ≤ Q} f_N(a)/a² ≤ e^{71}`** (`Cx.sumF_le71`), against `e^{1537}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEulerF
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q TDLean.Factor TDLean.Factor.FactorGraph

set_option linter.unusedSimpArgs false

namespace Cx

theorem three_pow_le {p : Int} (hp : 3 ≤ p) : ∀ j : Nat, (3 : Int) ^ j ≤ p ^ j
  | 0 => Int.le_of_eq (by rw [Int.pow_zero, Int.pow_zero])
  | j + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul (three_pow_le hp j) hp (by decide) (Int.pow_nonneg (by omega))

/-- **The local invariant in base 3**, for `p ≥ 3`: `T(E)3^E ≤ p^{2E−2}((p²+241)3^E + 54(14·3^E − (2E²+14E+26)))`. -/
theorem T_inv3 (i : Nat) (hp3 : 3 ≤ (nthPrime i : Int)) : ∀ j, Tf i (j + 1) * 3 ^ (j + 1) ≤ (nthPrime i : Int) ^ (2 * j) *
    (((nthPrime i : Int) ^ 2 + 241) * 3 ^ (j + 1) + 54 * (14 * 3 ^ (j + 1) - (2 * ((j + 1 : Nat) : Int) ^ 2 + 14 * ((j + 1 : Nat) : Int) + 26)))
  | 0 => by
    have h1 : Tf i 1 = (nthPrime i : Int) ^ 2 + 241 := by
      rw [show (1 : Nat) = 0 + 1 from rfl, Tf_succ]
      show (nthPrime i : Int) ^ 2 * (fNc i 0 * cid2 i 0 + 0) + 241 = _
      rw [show fNc i 0 = 1 from rfl, show cid2 i 0 = 1 from rfl]; iring
    rw [h1]; exact Int.le_of_eq (by push_cast; iring)
  | j + 1 => by
    have ih := T_inv3 i hp3 j
    iset p : Int := (nthPrime i : Int)
    have hfe : fNc i (j + 2) = 6 * (2 * ((j + 2 : Nat) : Int) + 4) ^ 2 * p ^ (j + 2) := by
      show (if j + 2 = 0 then (1 : Int) else if j + 2 = 1 then 241 else _) = _; rw [if_neg (by omega), if_neg (by omega)]
    rw [Tf_succ, hfe]
    -- `p^{j+2}3^{j+2} ≤ 9p^{2j+2}`
    have hk : p ^ (j + 2) * 3 ^ (j + 2) ≤ 9 * p ^ (2 * (j + 1)) := by
      have h2 := three_pow_le hp3 j
      have e1 : p ^ (j + 2) * 3 ^ (j + 2) = 9 * (p ^ (j + 2) * 3 ^ j) := by rw [Int.pow_succ, Int.pow_succ (3 : Int) (j + 1), Int.pow_succ (3 : Int) j]; iring
      have e2 : 9 * p ^ (2 * (j + 1)) = 9 * (p ^ (j + 2) * p ^ j) := by rw [← Int.pow_add]; congr 2; omega
      rw [e1, e2]
      exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left h2 (Int.pow_nonneg (by omega))) (by decide)
    have hc0 : 0 ≤ (2 * ((j + 2 : Nat) : Int) + 4) ^ 2 := by rw [Int.pow_succ, Int.pow_one]; exact isq_nonneg _
    have hA := Int.mul_le_mul_of_nonneg_left ih (show (0 : Int) ≤ 3 * p ^ 2 from Int.mul_nonneg (by decide) (Int.pow_nonneg (by omega)))
    have hB := Int.mul_le_mul_of_nonneg_left hk (show (0 : Int) ≤ 6 * (2 * ((j + 2 : Nat) : Int) + 4) ^ 2 by omega)
    have eL : (p ^ 2 * Tf i (j + 1) + 6 * (2 * ((j + 2 : Nat) : Int) + 4) ^ 2 * p ^ (j + 2)) * 3 ^ (j + 1 + 1) =
        3 * p ^ 2 * (Tf i (j + 1) * 3 ^ (j + 1)) + 6 * (2 * ((j + 2 : Nat) : Int) + 4) ^ 2 * (p ^ (j + 2) * 3 ^ (j + 2)) := by
      rw [Int.pow_succ (3 : Int) (j + 1)]; iring
    have eR : p ^ (2 * (j + 1)) * ((p ^ 2 + 241) * 3 ^ (j + 1 + 1) + 54 * (14 * 3 ^ (j + 1 + 1) -
        (2 * ((j + 1 + 1 : Nat) : Int) ^ 2 + 14 * ((j + 1 + 1 : Nat) : Int) + 26))) =
        3 * p ^ 2 * (p ^ (2 * j) * ((p ^ 2 + 241) * 3 ^ (j + 1) + 54 * (14 * 3 ^ (j + 1) -
          (2 * ((j + 1 : Nat) : Int) ^ 2 + 14 * ((j + 1 : Nat) : Int) + 26)))) +
        6 * (2 * ((j + 2 : Nat) : Int) + 4) ^ 2 * (9 * p ^ (2 * (j + 1))) := by
      have : p ^ (2 * (j + 1)) = p ^ 2 * p ^ (2 * j) := by rw [← Int.pow_add]; congr 1; omega
      rw [this, Int.pow_succ (3 : Int) (j + 1)]; push_cast; iring
    rw [eL, eR]
    exact Int.add_le_add hA hB

/-- **`T(E) ≤ p^{2E−2}(p² + 997)`** for `p ≥ 3`, `E ≥ 1`. -/
theorem Tf_le3 (i j : Nat) (hp3 : 3 ≤ (nthPrime i : Int)) :
    Tf i (j + 1) ≤ (nthPrime i : Int) ^ (2 * j) * ((nthPrime i : Int) ^ 2 + 997) := by
  have h := T_inv3 i hp3 j
  have h2 : (0 : Int) < 3 ^ (j + 1) := Int.pow_pos (by decide)
  have hq : 0 ≤ (nthPrime i : Int) ^ (2 * j) := Int.pow_nonneg (by omega)
  have hR : 0 ≤ 2 * ((j + 1 : Nat) : Int) ^ 2 + 14 * ((j + 1 : Nat) : Int) + 26 := by
    have : 0 ≤ ((j + 1 : Nat) : Int) ^ 2 := by rw [Int.pow_succ, Int.pow_one]; exact isq_nonneg _
    have : (0 : Int) ≤ ((j + 1 : Nat) : Int) := Int.natCast_nonneg _
    omega
  refine Int.le_of_mul_le_mul_right (Int.le_trans h ?_) h2
  have e : (nthPrime i : Int) ^ (2 * j) * ((nthPrime i : Int) ^ 2 + 997) * 3 ^ (j + 1) =
      (nthPrime i : Int) ^ (2 * j) * (((nthPrime i : Int) ^ 2 + 241) * 3 ^ (j + 1) + 54 * (14 * 3 ^ (j + 1))) := by iring
  rw [e]
  exact Int.mul_le_mul_of_nonneg_left (by omega) hq

/-- The local constants: `K₀ = 1537` at `p = 2`, `K_i = 997` for `p ≥ 3`. -/
abbrev Kv (i : Nat) : Nat := if i = 0 then 1537 else 997

/-- **`T(E) ≤ p^{2E−2}(p² + K_i)`.** -/
theorem Tf_leV (i j : Nat) : Tf i (j + 1) ≤ (nthPrime i : Int) ^ (2 * j) * ((nthPrime i : Int) ^ 2 + Kv i) := by
  rcases i with _ | k
  · exact Tf_le 0 j
  · have hp : k + 1 + 2 ≤ nthPrime (k + 1) := nthPrime_ge (k + 1)
    have hp3 : 3 ≤ (nthPrime (k + 1) : Int) := by have := Int.ofNat_le.mpr hp; push_cast at this; omega
    exact Tf_le3 (k + 1) j hp3

/-- `∏_{i<L} (1 + K_i/pᵢ²)` as a real. -/
def PrKv : Nat → R
  | 0 => R.ofQ 1
  | L + 1 => PrKv L * R.ofQ (1 + ⟨(Kv L : Int), nthPrime L ^ 2, psq_pos L⟩)

theorem zprodKv_eq : ∀ L, R.Eqv (R.ofQ ⟨zprod (fun i => (nthPrime i : Int) ^ 2 + Kv i) L,
    (zprod (fun i => (nthPrime i : Int) ^ 2) L).toNat, by have := zprod_psq_pos L; omega⟩) (PrKv L)
  | 0 => R.ofQ_eqv (by unfold Q.Eqv; rfl)
  | L + 1 => by
    refine R.eqv_trans ?_ (R.mul_respects (zprodKv_eq L) (R.eqv_refl _))
    refine R.eqv_trans (R.ofQ_eqv ?_) (ofQ_mulA _ _)
    have h0 := zprod_psq_pos L
    have h1 : (0 : Int) < (nthPrime L : Int) ^ 2 := Int.pow_pos (by have := nthPrime_two L; omega)
    unfold Q.Eqv
    simp only [mul_num, mul_den, add_num, add_den]
    show zprod _ L * ((nthPrime L : Int) ^ 2 + Kv L) * (((zprod (fun i => (nthPrime i : Int) ^ 2) L).toNat *
      (1 * (nthPrime L ^ 2)) : Nat) : Int) = zprod _ L * (1 * ((nthPrime L ^ 2 : Nat) : Int) + (Kv L : Int) * 1) *
      (((zprod (fun i => (nthPrime i : Int) ^ 2) L * (nthPrime L : Int) ^ 2).toNat : Nat) : Int)
    rw [Int.toNat_of_nonneg (Int.le_of_lt (Int.mul_pos h0 h1))]
    push_cast
    rw [Int.toNat_of_nonneg (Int.le_of_lt h0)]
    iring


/-- **`Σ_{a ≤ n+1} f_N(a)/a² ≤ ∏_{i ≤ n}(1 + K_i/pᵢ²)`**, `K₀ = 1537`, `K_i = 997` (`i ≥ 1`). -/
theorem sumF_leV (n : Nat) : R.Le (R.sumR Fa n) (PrKv (n + 1)) := by
  iset S : Nat → Bool := fun i => decide (i < n + 1)
  have hL : ∀ i, n + 1 ≤ i → S i = false := fun i hi => decide_eq_false (by omega)
  iset M := Mof S (n + 1) n
  have hM : 0 < M := eval_pos _
  have hexpM : ∀ i, FactorGraph.exp (ofNat M) i = if i < n + 1 then n + 1 else 0 := fun i => by
    show FactorGraph.exp (ofNat (eval (gOf (n + 1) (expM S n)))) i = _
    rw [exp_ofNat_eval, exp_gOf]
    by_cases hi : i < n + 1
    · rw [if_pos hi, if_pos hi]; show (if S i = true then n + 1 else 0) = _; rw [if_pos (decide_eq_true hi)]
    · rw [if_neg hi, if_neg hi]
  have hsm : ∀ d, d ≤ n → smB S (d + 1) := fun d hd i hi hS => by
    have : S i = true := decide_eq_true (by omega)
    rw [this] at hS; exact absurd hS (by decide)
  have hdvd : ∀ d, d ≤ n → (d + 1) ∣ M := fun d hd => smooth_dvd S hL (Nat.succ_pos d) (by omega) (smB_cSm S (hsm d hd))
  iset g : Nat → Int := fun a => mulN fNc a * mulN cid2 (M / a)
  have hMM : 0 < M * M := Nat.mul_pos hM hM
  have hterm : ∀ d, d ≤ n → R.Eqv (Fa d) (R.ofQ ⟨g (d + 1), M * M, hMM⟩) := fun d hd => by
    refine R.ofQ_eqv ?_
    obtain ⟨b, hb⟩ := hdvd d hd
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h, Nat.mul_zero] at hb; omega
      · exact h
    have hdiv : M / (d + 1) = b := by rw [hb]; exact Nat.mul_div_cancel_left b (Nat.succ_pos d)
    unfold Q.Eqv
    show mulN fNc (d + 1) * ((M * M : Nat) : Int) = mulN fNc (d + 1) * mulN cid2 (M / (d + 1)) * (((d + 1) * (d + 1) : Nat) : Int)
    rw [hdiv, mulN_cid2 hb0, hb]
    push_cast; iring
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.sumR_congr hterm) (sumR_den (fun d => g (d + 1)) (M * M) hMM n))) ?_
  have hg0 : ∀ a, 0 ≤ g a := fun a => Int.mul_nonneg (zprod_nonneg' (fun i => fNc_nonneg i _) _)
    (zprod_nonneg' (fun i => Int.mul_nonneg (cid_nonneg i _) (cid_nonneg i _)) _)
  have hrange := range_le_div S hL n g hg0 (fun _ => True)
  rw [zsum_eq_lsum] at hrange
  have hsum : lsum (fun d => g (d + 1)) (List.range (n + 1)) ≤ mulN (cconv fNc cid2) M := by
    rw [← conv_div fNc cid2 (fun _ => rfl) (fun _ => rfl) hM]
    refine Int.le_trans (Int.le_of_eq (lsum_range_congr _ fun d hd => ?_)) hrange
    rw [if_pos ⟨hsm d (by omega), trivial⟩]
  have hn1 : n + 1 ≤ M := Nat.le_trans (by have := nthPrime_ge n; omega)
    (prime_le_Mof S (L := n + 1) (N := n) (Nat.lt_succ_self n) (decide_eq_true (Nat.lt_succ_self n)))
  have hprod : mulN (cconv fNc cid2) M ≤
      zprod (fun i => (nthPrime i : Int) ^ (2 * n) * ((nthPrime i : Int) ^ 2 + Kv i)) (n + 1) := by
    unfold mulN mulV
    rw [zprod_stableL (a := n + 1) (fun i hi => by rw [hexpM i, if_neg (by omega)]; rfl) hn1]
    refine zprod_le (fun i => lsum_range_nonneg _ fun k _ => Int.mul_nonneg (fNc_nonneg _ _)
      (Int.mul_nonneg (cid_nonneg _ _) (cid_nonneg _ _))) (fun i => ?_) (n + 1)
    rw [hexpM i]
    by_cases hi : i < n + 1
    · rw [if_pos hi]; exact Tf_leV i n
    · rw [if_neg hi]
      have hp := nthPrime_two i
      have h1 : (1 : Int) ≤ (nthPrime i : Int) ^ (2 * n) := Int.pow_pos (by omega)
      show (1 : Int) * 1 + 0 ≤ _
      have h2 : (1 : Int) ≤ (nthPrime i : Int) ^ 2 + Kv i := by
        have : (0 : Int) ≤ (nthPrime i : Int) ^ 2 := Int.pow_nonneg (by omega)
        have : (997 : Int) ≤ (Kv i : Int) := by unfold Kv; split <;> decide
        omega
      have := Int.mul_le_mul h1 h2 (by decide) (Int.le_trans (by decide) h1)
      omega
  have hM2 : ((M * M : Nat) : Int) = zprod (fun i => (nthPrime i : Int) ^ (2 * n)) (n + 1) *
      zprod (fun i => (nthPrime i : Int) ^ 2) (n + 1) := by
    rw [← zprod_mul, show ((M * M : Nat) : Int) = (M : Int) * M by push_cast; rfl, ← mulN_cid2 hM]
    unfold mulN mulV
    rw [zprod_stableL (a := n + 1) (fun i hi => by rw [hexpM i, if_neg (by omega)]; rfl) hn1]
    refine zprod_congr _ fun i hi => ?_
    rw [hexpM i, if_pos hi]
    show (nthPrime i : Int) ^ (n + 1) * (nthPrime i : Int) ^ (n + 1) = _
    rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
  have hQ : Q.Le ⟨lsum (fun d => g (d + 1)) (List.range (n + 1)), M * M, hMM⟩
      ⟨zprod (fun i => (nthPrime i : Int) ^ (2 * n) * ((nthPrime i : Int) ^ 2 + Kv i)) (n + 1), M * M, hMM⟩ := by
    unfold Q.Le
    exact Int.mul_le_mul_of_nonneg_right (Int.le_trans hsum hprod) (Int.natCast_nonneg _)
  refine R.le_trans (R.ofQ_le hQ) (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv ?_) (zprodKv_eq (n + 1))))
  have h0 := zprod_psq_pos (n + 1)
  unfold Q.Eqv
  show _ * (((zprod (fun i => (nthPrime i : Int) ^ 2) (n + 1)).toNat : Nat) : Int) = _ * ((M * M : Nat) : Int)
  rw [Int.toNat_of_nonneg (Int.le_of_lt h0), hM2, zprod_mul]
  show (zprod (fun i => (nthPrime i : Int) ^ (2 * n)) (n + 1) * zprod (fun i => (nthPrime i : Int) ^ 2 + (Kv i : Int)) (n + 1)) * zprod (fun i => (nthPrime i : Int) ^ 2) (n + 1) = zprod (fun i => (nthPrime i : Int) ^ 2 + (Kv i : Int)) (n + 1) * (zprod (fun i => (nthPrime i : Int) ^ (2 * n)) (n + 1) * zprod (fun i => (nthPrime i : Int) ^ 2) (n + 1))
  iring


/-! ## The product of the local factors -/

theorem PrKv_nonneg : ∀ L, R.Le (R.ofQ 0) (PrKv L)
  | 0 => R.ofQ_le (by decide)
  | L + 1 => R.mul_nonneg (PrKv_nonneg L) (R.ofQ_le (Q.add_nonneg (by decide) (by
      unfold Q.Le; show 0 * _ ≤ (Kv L : Int) * 1; have : (0 : Int) ≤ Kv L := Int.natCast_nonneg _; omega)))

theorem PrKv_succ_ge (L : Nat) : R.Le (PrKv L) (PrKv (L + 1)) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [PrKv L] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun _ => by qringc))
    (R.mul_le_mul_left' (PrKv_nonneg L) (R.ofQ_le ?_))
  unfold Q.Le; simp only [add_num, add_den]
  show (1 : Int) * ((1 * nthPrime L ^ 2 : Nat) : Int) ≤ (1 * ((nthPrime L ^ 2 : Nat) : Int) + (Kv L : Int) * 1) * 1
  have : (0 : Int) ≤ Kv L := Int.natCast_nonneg _
  push_cast; omega

theorem PrKv_mono (L : Nat) : ∀ k, R.Le (PrKv L) (PrKv (L + k))
  | 0 => R.le_refl _
  | k + 1 => R.le_trans (PrKv_mono L k) (PrKv_succ_ge (L + k))

/-- **The tail**: `∏_{40 ≤ i < 40+k}(1 + 997/pᵢ²) ≤ e^{997k/(41(41+k))}`. -/
theorem PrKv_tail : ∀ k, R.Le (PrKv (40 + k))
    (PrKv 40 * R.exp (R.ofQ ⟨((997 * k : Nat) : Int), 41 * (41 + k), Nat.mul_pos (by decide) (by omega)⟩))
  | 0 => by
    refine R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_respects
      (R.ofQ_eqv (by unfold Q.Eqv; rfl))) R.exp_zero)) ?_))
    exact RE.eqv [PrKv 40] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun _ => by qringc
  | k + 1 => by
    iset x : Q := ⟨(Kv (40 + k) : Int), nthPrime (40 + k) ^ 2, psq_pos (40 + k)⟩
    have hx0 : Q.Le 0 x := by
      unfold Q.Le; show 0 * _ ≤ (Kv (40 + k) : Int) * 1; have : (0 : Int) ≤ Kv (40 + k) := Int.natCast_nonneg _; omega
    have h1 : R.Le (R.ofQ (1 + x)) (R.exp (R.ofQ x)) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.one_add_le_exp (R.ofQ_le hx0))
    have ih := PrKv_tail k
    show R.Le (PrKv (40 + k) * R.ofQ (1 + x)) _
    refine R.le_trans (rmul_le2 ih h1 (R.mul_nonneg (PrKv_nonneg 40) (R.exp_nonneg _)) (R.ofQ_le (Q.add_nonneg (by decide) hx0))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [PrKv 40, R.exp (R.ofQ ⟨((997 * k : Nat) : Int), 41 * (41 + k), Nat.mul_pos (by decide) (by omega)⟩),
      R.exp (R.ofQ x)] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      fun _ => by qringc)) (R.mul_le_mul_left' (PrKv_nonneg 40) ?_)
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.exp_mono ?_)
    refine R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le ?_)
    have hK : Kv (40 + k) = 997 := by unfold Kv; rw [if_neg (by omega)]
    have hp := nthPrime_ge (40 + k)
    have hpp : (41 + k) * (42 + k) ≤ nthPrime (40 + k) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    have hpp' : ((k : Int) + 41) * ((k : Int) + 42) ≤ (nthPrime (40 + k) : Int) ^ 2 := by
      have h := Int.ofNat_le.mpr hpp
      push_cast at h
      exact Int.le_trans (Int.le_of_eq (by iring)) h
    unfold Q.Le
    simp only [add_num, add_den]
    show (((997 * k : Nat) : Int) * ((nthPrime (40 + k) ^ 2 : Nat) : Int) + (Kv (40 + k) : Int) * ((41 * (41 + k) : Nat) : Int)) *
      ((41 * (41 + (k + 1)) : Nat) : Int) ≤ ((997 * (k + 1) : Nat) : Int) * (((41 * (41 + k)) * nthPrime (40 + k) ^ 2 : Nat) : Int)
    rw [hK]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one, Int.cast_ofNat_Int]
    have e : (997 : Int) * ((k : Int) + 1) * (41 * (41 + (k : Int)) * (nthPrime (40 + k) : Int) ^ 2) -
        ((997 : Int) * k * (nthPrime (40 + k) : Int) ^ 2 + 997 * (41 * (41 + (k : Int)))) * (41 * (41 + ((k : Int) + 1))) =
        41 * 997 * ((nthPrime (40 + k) : Int) ^ 2 - ((k : Int) + 41) * ((k : Int) + 42)) * 41 := by iring
    have := Int.mul_nonneg (Int.mul_nonneg (show (0 : Int) ≤ 41 * 997 by decide)
      (show (0 : Int) ≤ (nthPrime (40 + k) : Int) ^ 2 - ((k : Int) + 41) * ((k : Int) + 42) by omega)) (show (0 : Int) ≤ 41 by decide)
    omega

/-- **The first 40 factors**: `∏_{i<40}(1 + K_i/pᵢ²) ≤ 2^{46}`, by the kernel. -/
theorem PrKv_40 : R.Le (PrKv 40) (R.ofQ (mq (2 ^ 46))) := by
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (zprodKv_eq 40))) (R.ofQ_le ?_)
  decide +kernel

theorem mq_pow_succ2 (n : Nat) : Q.Eqv (mq (2 ^ (n + 1))) (mq (2 ^ n) * mq 2) := by
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- `2ⁿ ≤ eⁿ`. -/
theorem two_pow_le_exp : ∀ n : Nat, R.Le (R.ofQ (mq (2 ^ n))) (R.exp (R.ofQ (mq n)))
  | 0 => by
    have h0 : Q.Eqv (mq 0) 0 := by unfold Q.Eqv mq ofInt; rfl
    have h1 : Q.Eqv 1 (mq (2 ^ 0)) := by unfold Q.Eqv mq ofInt; rfl
    exact R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.exp_respects (R.ofQ_eqv h0)) (R.eqv_trans R.exp_zero (R.ofQ_eqv h1))))
  | n + 1 => by
    have h2 : R.Le (R.ofQ (mq 2)) (R.exp (R.ofQ 1)) := by
      have e : Q.Eqv (1 + 1) (mq 2) := by unfold Q.Eqv mq ofInt; rfl
      exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans R.ofQ_add (R.ofQ_eqv e)))) (R.one_add_le_exp (R.ofQ_le (by decide)))
    have h := rmul_le2 (two_pow_le_exp n) h2 (R.exp_nonneg _) (R.ofQ_le (ofInt_nonneg _))
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (mq_pow_succ2 n)) (R.eqv_symm (ofQ_mulE _ _)))) (R.le_trans h (R.le_of_eqv ?_))
    exact R.eqv_symm (R.eqv_trans (R.exp_respects (mq_succ_eqv n))
      (R.exp_add _ _))

/-- **`Σ_{a ≤ n+1} f_N(a)/a² ≤ e^{71}`** (against `e^{1537}` in `Cx.sumF_le`). -/
theorem sumF_le71 (n : Nat) : R.Le (R.sumR Fa n) (R.exp (R.ofQ (mq 71))) := by
  refine R.le_trans (sumF_leV n) ?_
  have h46 : R.Le (PrKv 40) (R.exp (R.ofQ (mq 46))) := R.le_trans PrKv_40 (two_pow_le_exp 46)
  rcases Nat.lt_or_ge (n + 1) 40 with h | h
  · obtain ⟨k, hk⟩ : ∃ k, 40 = n + 1 + k := ⟨40 - (n + 1), by omega⟩
    have hm := PrKv_mono (n + 1) k
    rw [← hk] at hm
    exact R.le_trans hm (R.le_trans h46 (R.exp_mono (R.ofQ_le (ofInt_le (by decide)))))
  · obtain ⟨k, hk⟩ : ∃ k, n + 1 = 40 + k := ⟨n + 1 - 40, by omega⟩
    rw [hk]
    refine R.le_trans (PrKv_tail k) (R.le_trans (rmul_le2 h46 (R.exp_mono (R.ofQ_le (q := mq 25) ?_)) (R.exp_nonneg _)
      (R.exp_nonneg _)) (R.le_of_eqv ?_))
    · unfold Q.Le mq ofInt; show ((997 * k : Nat) : Int) * 1 ≤ 25 * ((41 * (41 + k) : Nat) : Int); omega
    · refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_)))
      unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast

end Cx

end TDLean.Constructive
