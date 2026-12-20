/-
  TDLean.Constructive.CxEulerF -- **A6g (Selberg): the Euler product of `f_N(a)/a²`**.

  Locally `T(E) = Σ_{k ≤ E} f_N(pᵏ)p^{2(E−k)}` satisfies `T(E)2^E ≤ p^{2E−2}((p²+241)2^E + 24(54·2^E − (4E²+32E+72)))`
  (`T_inv`, using `Σ_{k=2}^{E}(2k+4)²2^{−k} = 54 − (4E²+32E+72)2^{−E}`), so **`T(E) ≤ p^{2E−2}(p² + 1537)`** (`Tf_le`).
  With `∏(1 + K/pᵢ²) ≤ e^K` (`prodK_le`, from `1 + x ≤ eˣ` and `Σ 1/((i+1)(i+2)) ≤ 1`) and the divisors of
  `M = ∏_{i<Q} pᵢ^Q` dominating `a ≤ Q`: **`Σ_{a ≤ Q} f_N(a)/a² ≤ e^{1537}`** (`sumF_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHloc
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q TDLean.Factor TDLean.Factor.FactorGraph

set_option linter.unusedSimpArgs false

namespace Cx

/-- `p^{2k}` locally. -/
abbrev cid2 (i k : Nat) : Int := cid i k * cid i k

/-- `T(E) = Σ_{k ≤ E} f_N(pᵏ)p^{2(E−k)}`. -/
abbrev Tf (i E : Nat) : Int := cconv fNc cid2 i E

theorem Tf_succ (i E : Nat) : Tf i (E + 1) = (nthPrime i : Int) ^ 2 * Tf i E + fNc i (E + 1) := by
  unfold Tf cconv
  rw [lsum_range_succ (n := E + 1), Nat.sub_self, show cid2 i 0 = 1 from rfl, Int.mul_one, ← lsum_mul_left]
  congr 1
  refine lsum_range_congr _ fun k hk => ?_
  rw [show E + 1 - k = (E - k) + 1 by omega]
  show fNc i k * ((nthPrime i : Int) ^ (E - k + 1) * (nthPrime i : Int) ^ (E - k + 1)) =
    (nthPrime i : Int) ^ 2 * (fNc i k * ((nthPrime i : Int) ^ (E - k) * (nthPrime i : Int) ^ (E - k)))
  rw [Int.pow_succ, Int.pow_succ]; iring

theorem two_pow_le {p : Int} (hp : 2 ≤ p) : ∀ j : Nat, (2 : Int) ^ j ≤ p ^ j
  | 0 => Int.le_of_eq (by rw [Int.pow_zero, Int.pow_zero])
  | j + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul (two_pow_le hp j) hp (by decide) (Int.pow_nonneg (by omega))

/-- **The local invariant** `T(E)2^E ≤ p^{2E−2}((p²+241)2^E + 24(54·2^E − (4E²+32E+72)))`. -/
theorem T_inv (i : Nat) : ∀ j, Tf i (j + 1) * 2 ^ (j + 1) ≤ (nthPrime i : Int) ^ (2 * j) *
    (((nthPrime i : Int) ^ 2 + 241) * 2 ^ (j + 1) + 24 * (54 * 2 ^ (j + 1) - (4 * ((j + 1 : Nat) : Int) ^ 2 + 32 * ((j + 1 : Nat) : Int) + 72)))
  | 0 => by
    have h1 : Tf i 1 = (nthPrime i : Int) ^ 2 + 241 := by
      rw [show (1 : Nat) = 0 + 1 from rfl, Tf_succ]
      show (nthPrime i : Int) ^ 2 * (fNc i 0 * cid2 i 0 + 0) + 241 = _
      rw [show fNc i 0 = 1 from rfl, show cid2 i 0 = 1 from rfl]; iring
    rw [h1]; exact Int.le_of_eq (by push_cast; iring)
  | j + 1 => by
    have ih := T_inv i j
    have hp := nthPrime_two i
    iset p : Int := (nthPrime i : Int)
    have hfe : fNc i (j + 2) = 6 * (2 * ((j + 2 : Nat) : Int) + 4) ^ 2 * p ^ (j + 2) := by
      show (if j + 2 = 0 then (1 : Int) else if j + 2 = 1 then 241 else _) = _; rw [if_neg (by omega), if_neg (by omega)]
    rw [Tf_succ, hfe]
    -- `p^{j+2}2^{j+2} ≤ 4p^{2j+2}`
    have hk : p ^ (j + 2) * 2 ^ (j + 2) ≤ 4 * p ^ (2 * (j + 1)) := by
      have h2 := two_pow_le (by omega : (2 : Int) ≤ p) j
      have e1 : p ^ (j + 2) * 2 ^ (j + 2) = 4 * (p ^ (j + 2) * 2 ^ j) := by rw [Int.pow_succ, Int.pow_succ (2 : Int) (j + 1), Int.pow_succ (2 : Int) j]; iring
      have e2 : 4 * p ^ (2 * (j + 1)) = 4 * (p ^ (j + 2) * p ^ j) := by rw [← Int.pow_add]; congr 2; omega
      rw [e1, e2]
      exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left h2 (Int.pow_nonneg (by omega))) (by decide)
    have hc0 : 0 ≤ (2 * ((j + 2 : Nat) : Int) + 4) ^ 2 := by rw [Int.pow_succ, Int.pow_one]; exact isq_nonneg _
    have hA := Int.mul_le_mul_of_nonneg_left ih (show (0 : Int) ≤ 2 * p ^ 2 from Int.mul_nonneg (by decide) (Int.pow_nonneg (by omega)))
    have hB := Int.mul_le_mul_of_nonneg_left hk (show (0 : Int) ≤ 6 * (2 * ((j + 2 : Nat) : Int) + 4) ^ 2 by omega)
    have eL : (p ^ 2 * Tf i (j + 1) + 6 * (2 * ((j + 2 : Nat) : Int) + 4) ^ 2 * p ^ (j + 2)) * 2 ^ (j + 1 + 1) =
        2 * p ^ 2 * (Tf i (j + 1) * 2 ^ (j + 1)) + 6 * (2 * ((j + 2 : Nat) : Int) + 4) ^ 2 * (p ^ (j + 2) * 2 ^ (j + 2)) := by
      rw [Int.pow_succ (2 : Int) (j + 1)]; iring
    have eR : p ^ (2 * (j + 1)) * ((p ^ 2 + 241) * 2 ^ (j + 1 + 1) + 24 * (54 * 2 ^ (j + 1 + 1) -
        (4 * ((j + 1 + 1 : Nat) : Int) ^ 2 + 32 * ((j + 1 + 1 : Nat) : Int) + 72))) =
        2 * p ^ 2 * (p ^ (2 * j) * ((p ^ 2 + 241) * 2 ^ (j + 1) + 24 * (54 * 2 ^ (j + 1) -
          (4 * ((j + 1 : Nat) : Int) ^ 2 + 32 * ((j + 1 : Nat) : Int) + 72)))) +
        6 * (2 * ((j + 2 : Nat) : Int) + 4) ^ 2 * (4 * p ^ (2 * (j + 1))) := by
      have : p ^ (2 * (j + 1)) = p ^ 2 * p ^ (2 * j) := by rw [← Int.pow_add]; congr 1; omega
      rw [this, Int.pow_succ (2 : Int) (j + 1)]; push_cast; iring
    rw [eL, eR]
    exact Int.add_le_add hA hB

/-- **`T(E) ≤ p^{2E−2}(p² + 1537)`** for `E ≥ 1`. -/
theorem Tf_le (i j : Nat) : Tf i (j + 1) ≤ (nthPrime i : Int) ^ (2 * j) * ((nthPrime i : Int) ^ 2 + 1537) := by
  have h := T_inv i j
  have hp := nthPrime_two i
  have h2 : (0 : Int) < 2 ^ (j + 1) := Int.pow_pos (by decide)
  have hq : 0 ≤ (nthPrime i : Int) ^ (2 * j) := Int.pow_nonneg (by omega)
  have hR : 0 ≤ 4 * ((j + 1 : Nat) : Int) ^ 2 + 32 * ((j + 1 : Nat) : Int) + 72 := by
    have : 0 ≤ ((j + 1 : Nat) : Int) ^ 2 := by rw [Int.pow_succ, Int.pow_one]; exact isq_nonneg _
    have : (0 : Int) ≤ ((j + 1 : Nat) : Int) := Int.natCast_nonneg _
    omega
  refine Int.le_of_mul_le_mul_right (Int.le_trans h ?_) h2
  have e : (nthPrime i : Int) ^ (2 * j) * ((nthPrime i : Int) ^ 2 + 1537) * 2 ^ (j + 1) =
      (nthPrime i : Int) ^ (2 * j) * (((nthPrime i : Int) ^ 2 + 241) * 2 ^ (j + 1) + 24 * (54 * 2 ^ (j + 1))) := by iring
  rw [e]
  exact Int.mul_le_mul_of_nonneg_left (by omega) hq

/-! ## `∏(1 + K/pᵢ²) ≤ e^K` -/

theorem psq_pos (L : Nat) : 0 < nthPrime L ^ 2 := Nat.pow_pos (by have := nthPrime_ge L; omega)

/-- `∏_{i<L} (1 + K/pᵢ²)` as a real. -/
def PrK (K : Nat) : Nat → R
  | 0 => R.ofQ 1
  | L + 1 => PrK K L * R.ofQ (1 + ⟨(K : Int), nthPrime L ^ 2, psq_pos L⟩)

theorem prodK_inv (K : Nat) : ∀ L, R.Le (PrK K L) (R.exp (R.ofQ ⟨((K * L : Nat) : Int), L + 1, Nat.succ_pos L⟩))
  | 0 => R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.exp_respects (R.ofQ_eqv (by unfold Q.Eqv; rfl))) R.exp_zero))
  | L + 1 => by
    iset x : Q := ⟨(K : Int), nthPrime L ^ 2, psq_pos L⟩
    have hx0 : Q.Le 0 x := by unfold Q.Le; show 0 * _ ≤ (K : Int) * 1; have : (0 : Int) ≤ K := Int.natCast_nonneg _; omega
    have h1 : R.Le (R.ofQ (1 + x)) (R.exp (R.ofQ x)) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.one_add_le_exp (R.ofQ_le hx0))
    refine R.le_trans (rmul_le2 (prodK_inv K L) h1 (R.exp_nonneg _) (R.ofQ_le (Q.add_nonneg (by decide) hx0))) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.exp_mono ?_)
    refine R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le ?_)
    have hp := nthPrime_ge L
    have hpp : (L + 1) * (L + 2) ≤ nthPrime L ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) hp
    have hpp' : ((L : Int) + 1) * ((L : Int) + 2) ≤ (nthPrime L : Int) ^ 2 := by
      have h := Int.ofNat_le.mpr hpp
      rw [Int.natCast_mul, Int.natCast_pow] at h
      exact Int.le_trans (Int.le_of_eq (by push_cast; rfl)) h
    unfold Q.Le
    simp only [add_num, add_den]
    show (((K * L : Nat) : Int) * ((nthPrime L ^ 2 : Nat) : Int) + (K : Int) * ((L + 1 : Nat) : Int)) *
      ((L + 1 + 1 : Nat) : Int) ≤ ((K * (L + 1) : Nat) : Int) * (((L + 1) * nthPrime L ^ 2 : Nat) : Int)
    push_cast
    have hK : (0 : Int) ≤ K := Int.natCast_nonneg _
    have e : (K : Int) * ((L : Int) + 1) * (((L : Int) + 1) * (nthPrime L : Int) ^ 2) -
        ((K : Int) * L * (nthPrime L : Int) ^ 2 + K * ((L : Int) + 1)) * ((L : Int) + 1 + 1) =
        (K : Int) * ((nthPrime L : Int) ^ 2 - ((L : Int) + 1) * ((L : Int) + 2)) := by iring
    have := Int.mul_nonneg hK (show (0 : Int) ≤ (nthPrime L : Int) ^ 2 - ((L : Int) + 1) * ((L : Int) + 2) by omega)
    omega

/-- **`∏_{i<L}(1 + K/pᵢ²) ≤ e^K`.** -/
theorem prodK_le (K L : Nat) : R.Le (PrK K L) (R.exp (R.ofQ (mq K))) :=
  R.le_trans (prodK_inv K L) (R.exp_mono (R.ofQ_le (by
    unfold Q.Le mq ofInt; show ((K * L : Nat) : Int) * 1 ≤ (K : Int) * ((L + 1 : Nat) : Int)
    push_cast; have : (0 : Int) ≤ K := Int.natCast_nonneg _
    have := Int.mul_le_mul_of_nonneg_left (show (L : Int) ≤ L + 1 by omega) this
    omega)))

theorem zprod_psq_pos (L : Nat) : 0 < zprod (fun i => (nthPrime i : Int) ^ 2) L :=
  zprod_pos' (fun i => Int.pow_pos (by have := nthPrime_two i; omega)) L

theorem zprodK_eq (K : Nat) : ∀ L, R.Eqv (R.ofQ ⟨zprod (fun i => (nthPrime i : Int) ^ 2 + K) L,
    (zprod (fun i => (nthPrime i : Int) ^ 2) L).toNat, by have := zprod_psq_pos L; omega⟩) (PrK K L)
  | 0 => R.ofQ_eqv (by unfold Q.Eqv; rfl)
  | L + 1 => by
    refine R.eqv_trans ?_ (R.mul_respects (zprodK_eq K L) (R.eqv_refl _))
    refine R.eqv_trans (R.ofQ_eqv ?_) (ofQ_mulA _ _)
    have h0 := zprod_psq_pos L
    have h1 : (0 : Int) < (nthPrime L : Int) ^ 2 := Int.pow_pos (by have := nthPrime_two L; omega)
    unfold Q.Eqv
    simp only [mul_num, mul_den, add_num, add_den]
    show zprod _ L * ((nthPrime L : Int) ^ 2 + K) * (((zprod (fun i => (nthPrime i : Int) ^ 2) L).toNat *
      (1 * (nthPrime L ^ 2)) : Nat) : Int) = zprod _ L * (1 * ((nthPrime L ^ 2 : Nat) : Int) + (K : Int) * 1) *
      (((zprod (fun i => (nthPrime i : Int) ^ 2) L * (nthPrime L : Int) ^ 2).toNat : Nat) : Int)
    rw [Int.toNat_of_nonneg (Int.le_of_lt (Int.mul_pos h0 h1))]
    push_cast
    rw [Int.toNat_of_nonneg (Int.le_of_lt h0)]
    iring

/-! ## `Σ_{a ≤ Q} f_N(a)/a² ≤ e^{1537}` -/

theorem sq_pos' (d : Nat) : 0 < (d + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos d)

/-- `F(a) = f_N(a)/a²` at `a = d + 1`. -/
abbrev Fa (d : Nat) : R := R.ofQ ⟨mulN fNc (d + 1), (d + 1) * (d + 1), sq_pos' d⟩

theorem sumR_den (c : Nat → Int) (D : Nat) (hD : 0 < D) : ∀ n,
    R.Eqv (R.sumR (fun i => R.ofQ ⟨c i, D, hD⟩) n) (R.ofQ ⟨lsum c (List.range (n + 1)), D, hD⟩)
  | 0 => R.ofQ_eqv (by unfold Q.Eqv; show c 0 * (D : Int) = (c 0 + 0) * (D : Int); rw [Int.add_zero])
  | n + 1 => by
    show R.Eqv (R.sumR _ n + _) _
    refine R.eqv_trans (R.add_respects (sumR_den c D hD n) (R.eqv_refl _)) (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_))
    unfold Q.Eqv; simp only [add_num, add_den]; rw [lsum_range_succ (n := n + 1)]; push_cast; iring

theorem mulN_cid2 {b : Nat} (hb : 0 < b) : mulN cid2 b = (b : Int) * b := by
  show mulN (fun i k => cid i k * cid i k) b = _
  rw [mulN_mul, mulN_cid hb]

/-- **`Σ_{a ≤ n+1} f_N(a)/a² ≤ e^{1537}`.** -/
theorem sumF_le (n : Nat) : R.Le (R.sumR Fa n) (R.exp (R.ofQ (mq 1537))) := by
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
  iset K := (1537 : Nat)
  have hprod : mulN (cconv fNc cid2) M ≤
      zprod (fun i => (nthPrime i : Int) ^ (2 * n) * ((nthPrime i : Int) ^ 2 + K)) (n + 1) := by
    unfold mulN mulV
    rw [zprod_stableL (a := n + 1) (fun i hi => by rw [hexpM i, if_neg (by omega)]; rfl) hn1]
    refine zprod_le (fun i => lsum_range_nonneg _ fun k _ => Int.mul_nonneg (fNc_nonneg _ _)
      (Int.mul_nonneg (cid_nonneg _ _) (cid_nonneg _ _))) (fun i => ?_) (n + 1)
    rw [hexpM i]
    by_cases hi : i < n + 1
    · rw [if_pos hi]; exact Tf_le i n
    · rw [if_neg hi]
      have hp := nthPrime_two i
      have h1 : (1 : Int) ≤ (nthPrime i : Int) ^ (2 * n) := Int.pow_pos (by omega)
      show (1 : Int) * 1 + 0 ≤ _
      have h2 : (1 : Int) ≤ (nthPrime i : Int) ^ 2 + K := by
        have : (0 : Int) ≤ (nthPrime i : Int) ^ 2 := Int.pow_nonneg (by omega)
        have : (0 : Int) ≤ (K : Int) := Int.natCast_nonneg _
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
      ⟨zprod (fun i => (nthPrime i : Int) ^ (2 * n) * ((nthPrime i : Int) ^ 2 + K)) (n + 1), M * M, hMM⟩ := by
    unfold Q.Le
    exact Int.mul_le_mul_of_nonneg_right (Int.le_trans hsum hprod) (Int.natCast_nonneg _)
  refine R.le_trans (R.ofQ_le hQ) (R.le_of_eqv_of_le (R.eqv_trans (R.ofQ_eqv ?_) (zprodK_eq K (n + 1))) (prodK_le K (n + 1)))
  have h0 := zprod_psq_pos (n + 1)
  unfold Q.Eqv
  show _ * (((zprod (fun i => (nthPrime i : Int) ^ 2) (n + 1)).toNat : Nat) : Int) = _ * ((M * M : Nat) : Int)
  rw [Int.toNat_of_nonneg (Int.le_of_lt h0), hM2, zprod_mul]
  show (zprod (fun i => (nthPrime i : Int) ^ (2 * n)) (n + 1) * zprod (fun i => (nthPrime i : Int) ^ 2 + (K : Int)) (n + 1)) * zprod (fun i => (nthPrime i : Int) ^ 2) (n + 1) = zprod (fun i => (nthPrime i : Int) ^ 2 + (K : Int)) (n + 1) * (zprod (fun i => (nthPrime i : Int) ^ (2 * n)) (n + 1) * zprod (fun i => (nthPrime i : Int) ^ 2) (n + 1))
  iring

end Cx

end TDLean.Constructive
