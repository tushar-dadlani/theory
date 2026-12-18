/-
  TDLean.Constructive.CxZetaLogBd -- **`∫ log |ζ|` on the lines of `zC_line` is `O(log T)` explicitly** (W613, Turing's bound
  TB4, part 3).

  `lg (a + b) ≤ lg a + lg b` (`lg2N_add`, from `2ˣ + 2ʸ ≤ 2ˣ⁺ʸ` for `x, y ≥ 1`), with `lg (ab) ≤ lg a + lg b` and
  `lg aᵉ ≤ e lg a + 1` (W611), turns polynomial bounds into logarithmic ones term by term:
  * `lg zUB(T)² ≤ 56 lg(T+8) + 2 lg(eB 1) + 58` for the Euler–Maclaurin upper bound of `ζ` on the line (`Cx.lg_zUB`);
  * `lg (c₂(zLB T) + 1) ≤ (2e + 4) lg(T+8) + 2 lg c + 8` for the lower bound of `zC_line` (`Cx.lg_zLB`);
  * hence **`|∫_{½}^{17/10} log |ζ(σ + ih)| dσ| ≤ (K · lg(T+8)) · 6/5`** with one explicit `K` for all `T ≥ 5`
    (`Cx.zeta_logint_log`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaLogInt

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

theorem lg2N_pos (n : Nat) : 1 ≤ lg2N n := Nat.le_add_left 1 _

theorem two_le_pow_lg (n : Nat) : 2 ≤ 2 ^ lg2N n := by
  have : 2 ^ 1 ≤ 2 ^ lg2N n := Nat.pow_le_pow_right (by decide) (lg2N_pos n)
  simpa using this

/-- **`lg (a + b) ≤ lg a + lg b`.** -/
theorem lg2N_add (a b : Nat) : lg2N (a + b) ≤ lg2N a + lg2N b := by
  have ha : a < 2 ^ lg2N a := Nat.lt_log2_self
  have hb : b < 2 ^ lg2N b := Nat.lt_log2_self
  have hu := two_le_pow_lg a
  have hv := two_le_pow_lg b
  have h1 : 2 * 2 ^ lg2N b ≤ 2 ^ lg2N a * 2 ^ lg2N b := Nat.mul_le_mul_right _ hu
  have h2 : 2 ^ lg2N a * 2 ≤ 2 ^ lg2N a * 2 ^ lg2N b := Nat.mul_le_mul_left _ hv
  have hp : 2 ^ ((Nat.log2 a + Nat.log2 b + 1) + 1) = 2 ^ lg2N a * 2 ^ lg2N b := by
    rw [← Nat.pow_add]; congr 1; unfold lg2N; omega
  have hlt : a + b < 2 ^ ((Nat.log2 a + Nat.log2 b + 1) + 1) := by rw [hp]; omega
  have := Cx.log2_le_of_lt hlt
  show Nat.log2 (a + b) + 1 ≤ (Nat.log2 a + 1) + (Nat.log2 b + 1)
  omega

namespace Cx

/-- **`lg zUB(T)² ≤ 56 lg(T+8) + 2 lg(eB 1) + 58`.** -/
theorem lg_zUB (T : Nat) : lg2N (zUB T * zUB T) ≤ 56 * lg2N (T + 8) + 2 * lg2N (eB 1) + 58 := by
  have hU : lg2N (zUB T * zUB T) ≤ lg2N (zUB T) + lg2N (zUB T) := lg2N_mul _ _
  generalize hS : T + 1 + 2 = S
  have hzU : zUB T = (S + 1) * (2 * (S + 1) ^ 4) + 2 * (S + 2) ^ 4 * (2 * (0 + 1)) + 2 * (S + 2) ^ 4 +
      S * (2 * (S + 2) ^ 4) + ((2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * eB 1)) *
        (S + 2) ^ 5) * (0 + 2) + 2) := by rw [← hS]
  have hz : lg2N (zUB T) = lg2N ((S + 1) * (2 * (S + 1) ^ 4) + 2 * (S + 2) ^ 4 * (2 * (0 + 1)) + 2 * (S + 2) ^ 4 +
      S * (2 * (S + 2) ^ 4) + ((2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * eB 1)) *
        (S + 2) ^ 5) * (0 + 2) + 2)) := by rw [hzU]
  -- the atoms
  have L1 : lg2N (S + 1) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have L2 : lg2N (S + 2) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have L0 : lg2N S ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have P1 := lg2N_pow (S + 1) 4
  have P2 := lg2N_pow (S + 2) 4
  have P5 := lg2N_pow (S + 2) 5
  have c2 : lg2N 2 ≤ 2 := by
    have : Nat.log2 2 ≤ 1 := log2_le_of_lt (by decide)
    show Nat.log2 2 + 1 ≤ 2; omega
  have c1 : lg2N (0 + 1) ≤ 1 := by
    have : Nat.log2 (0 + 1) ≤ 0 := log2_le_of_lt (by decide)
    show Nat.log2 (0 + 1) + 1 ≤ 1; omega
  have c02 : lg2N (0 + 2) ≤ 2 := by
    have : Nat.log2 (0 + 2) ≤ 1 := log2_le_of_lt (by decide)
    show Nat.log2 (0 + 2) + 1 ≤ 2; omega
  have c5 : lg2N 5 ≤ 3 := by
    have : Nat.log2 5 ≤ 2 := log2_le_of_lt (by decide)
    show Nat.log2 5 + 1 ≤ 3; omega
  have c1' : lg2N 1 ≤ 1 := by
    have : Nat.log2 1 ≤ 0 := log2_le_of_lt (by decide)
    show Nat.log2 1 + 1 ≤ 1; omega
  -- the five terms
  have t1 : lg2N ((S + 1) * (2 * (S + 1) ^ 4)) ≤ 5 * lg2N (T + 8) + 3 := by
    have := lg2N_mul (S + 1) (2 * (S + 1) ^ 4)
    have := lg2N_mul 2 ((S + 1) ^ 4)
    omega
  have t2 : lg2N (2 * (S + 2) ^ 4 * (2 * (0 + 1))) ≤ 4 * lg2N (T + 8) + 6 := by
    have := lg2N_mul (2 * (S + 2) ^ 4) (2 * (0 + 1))
    have := lg2N_mul 2 ((S + 2) ^ 4)
    have := lg2N_mul 2 (0 + 1)
    omega
  have t3 : lg2N (2 * (S + 2) ^ 4) ≤ 4 * lg2N (T + 8) + 3 := by
    have := lg2N_mul 2 ((S + 2) ^ 4)
    omega
  have t4 : lg2N (S * (2 * (S + 2) ^ 4)) ≤ 5 * lg2N (T + 8) + 3 := by
    have := lg2N_mul S (2 * (S + 2) ^ 4)
    have := lg2N_mul 2 ((S + 2) ^ 4)
    omega
  have tC : lg2N ((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) ≤ 5 * lg2N (T + 8) + 1 := by
    have := lg2N_add ((S + 1) + (S * (S + 1) + S * (S + 1))) 1
    have := lg2N_add (S + 1) (S * (S + 1) + S * (S + 1))
    have := lg2N_add (S * (S + 1)) (S * (S + 1))
    have := lg2N_mul S (S + 1)
    omega
  have t5 : lg2N ((2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * eB 1)) * (S + 2) ^ 5) * (0 + 2) + 2)
      ≤ 10 * lg2N (T + 8) + lg2N (eB 1) + 14 := by
    have := lg2N_add ((2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * eB 1)) * (S + 2) ^ 5) * (0 + 2)) 2
    have := lg2N_mul (2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * eB 1)) * (S + 2) ^ 5) (0 + 2)
    have := lg2N_mul (2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * eB 1))) ((S + 2) ^ 5)
    have := lg2N_mul (2 * (0 + 1) * 2) (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * eB 1))
    have := lg2N_mul (2 * (0 + 1)) 2
    have := lg2N_mul 2 (0 + 1)
    have := lg2N_mul 5 (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * eB 1)
    have := lg2N_mul ((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) (eB 1)
    omega
  have s1 := lg2N_add ((S + 1) * (2 * (S + 1) ^ 4) + 2 * (S + 2) ^ 4 * (2 * (0 + 1)) + 2 * (S + 2) ^ 4 +
      S * (2 * (S + 2) ^ 4)) ((2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * eB 1)) *
        (S + 2) ^ 5) * (0 + 2) + 2)
  have s2 := lg2N_add ((S + 1) * (2 * (S + 1) ^ 4) + 2 * (S + 2) ^ 4 * (2 * (0 + 1)) + 2 * (S + 2) ^ 4)
    (S * (2 * (S + 2) ^ 4))
  have s3 := lg2N_add ((S + 1) * (2 * (S + 1) ^ 4) + 2 * (S + 2) ^ 4 * (2 * (0 + 1))) (2 * (S + 2) ^ 4)
  have s4 := lg2N_add ((S + 1) * (2 * (S + 1) ^ 4)) (2 * (S + 2) ^ 4 * (2 * (0 + 1)))
  omega

/-- **`lg (c₂(zLB T) + 1) ≤ 2 e lg(T+8) + 2 lg(T+8) + 2 lg c + 6`**, `c, e` the constants of `zC_line`. -/
theorem lg_zLB (T : Nat) : lg2N (c2i (zLB T) + 1) ≤
    2 * ((bpA_polyB (zK 7)).e * lg2N (T + 8)) + 2 * lg2N (T + 8) + 2 * lg2N (bpA_polyB (zK 7)).c + 6 := by
  have hc : ∀ Z, c2i Z + 1 = 2 * (Z + 1) * (Z + 1) := fun Z => by unfold c2i; iring
  rw [hc]
  have hLB : zLB T + 1 ≤ (T + 6 + 1) * ((bpA_polyB (zK 7)).c * (T + 8) ^ (bpA_polyB (zK 7)).e) + 1 := by
    show (T + 6 + 1) * ((bpA_polyB (zK 7)).c * (T + 8) ^ (bpA_polyB (zK 7)).e) - 1 + 1 ≤ _
    omega
  generalize (bpA_polyB (zK 7)).c = c at hLB ⊢
  generalize (bpA_polyB (zK 7)).e = e at hLB ⊢
  generalize zLB T + 1 = Z at hLB ⊢
  have c2 : lg2N 2 ≤ 2 := by
    have : Nat.log2 2 ≤ 1 := log2_le_of_lt (by decide)
    show Nat.log2 2 + 1 ≤ 2; omega
  have c1 : lg2N 1 ≤ 1 := by
    have : Nat.log2 1 ≤ 0 := log2_le_of_lt (by decide)
    show Nat.log2 1 + 1 ≤ 1; omega
  have m1 := lg2N_mul (2 * Z) Z
  have m2 := lg2N_mul 2 Z
  have hZ := lg2N_mono hLB
  have a1 := lg2N_add ((T + 6 + 1) * (c * (T + 8) ^ e)) 1
  have m3 := lg2N_mul (T + 6 + 1) (c * (T + 8) ^ e)
  have m4 := lg2N_mul c ((T + 8) ^ e)
  have p1 := lg2N_pow (T + 8) e
  have L1 : lg2N (T + 6 + 1) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  omega

/-- **`∫ log |ζ(σ + ih)| dσ = O(log T)` on the lines of `zC_line`**, with one explicit constant: for `T ≥ 5`, at the
  height of `zC_line`, `|∫_{½}^{17/10} log |ζ(σ + ih)| dσ| ≤ (K · lg(T + 8)) · 6/5`. -/
theorem zeta_logint_log : ∃ K : Nat, ∀ (T : Nat) (hT : 5 ≤ T), ∃ iy, ∃ hiy : iy ≤ zKc T,
    (∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) x))) ∧
    (∀ M, ∃ ω, R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (zLB T)) M ω) ∧
    ∀ {M : Nat} (hM1 : Q.Le (Q.abs (invSucc 1)) (mq M)) (hM2 : Q.Le (Q.abs s17) (mq M)) {ω : Nat → Nat}
      (hU : R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (zLB T)) M ω),
      R.Le (R.abs (R.integral hU hM1 hM2)) (R.ofQ (mq (K * lg2N (T + 8)) * Q.abs (s17 - invSucc 1))) := by
  refine ⟨56 + 2 * lg2N (eB 1) + 58 + 2 * (bpA_polyB (zK 7)).e + 2 + 2 * lg2N (bpA_polyB (zK 7)).c + 6,
    fun T hT => ?_⟩
  obtain ⟨iy, hiy, hl, hU, hI⟩ := zeta_logint T hT
  refine ⟨iy, hiy, hl, hU, fun {M} hM1 hM2 {ω} hU' => R.le_trans (hI hM1 hM2 hU') (R.ofQ_le ?_)⟩
  have hL := lg2N_pos (T + 8)
  have h1 := lg_zUB T
  have h2 := lg_zLB T
  have hle : lg2N (zUB T * zUB T) + lg2N (c2i (zLB T) + 1) ≤
      (56 + 2 * lg2N (eB 1) + 58 + 2 * (bpA_polyB (zK 7)).e + 2 + 2 * lg2N (bpA_polyB (zK 7)).c + 6) * lg2N (T + 8) := by
    generalize lg2N (T + 8) = L at hL h1 h2 ⊢
    generalize lg2N (eB 1) = E at h1 h2 ⊢
    generalize (bpA_polyB (zK 7)).e = e at h1 h2 ⊢
    generalize lg2N (bpA_polyB (zK 7)).c = c at h1 h2 ⊢
    have k1 : E ≤ E * L := Nat.le_mul_of_pos_right E hL
    have k2 : c ≤ c * L := Nat.le_mul_of_pos_right c hL
    have k3 : 58 ≤ 58 * L := Nat.le_mul_of_pos_right 58 hL
    have k4 : 6 ≤ 6 * L := Nat.le_mul_of_pos_right 6 hL
    have e1 : (56 + 2 * E + 58 + 2 * e + 2 + 2 * c + 6) * L = 56 * L + 2 * (E * L) + 58 * L + 2 * (e * L) + 2 * L +
      2 * (c * L) + 6 * L := by as_aux_lemma => iring
    omega
  exact Q.mul_le_mul (ofInt_nonneg _) (ofInt_le (Int.ofNat_le.2 hle)) (Q.abs_nonneg _) (Q.le_refl _)

end Cx

end TDLean.Constructive
