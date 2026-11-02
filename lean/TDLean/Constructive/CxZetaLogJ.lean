/-
  TDLean.Constructive.CxZetaLogJ -- **W662: `|∫ log |ζ||` on the side is `≤ K lg(T+8)` with the Jensen constant**
  (practical Turing constants, part 11: the Jensen route, step 5, the swap).

  * The budget parameters in logarithmic size (`Cx.bpB_le`, `Cx.bpL1_le`, `Cx.bpA0_lg`, `Cx.bpC_lg`, `Cx.bpm_le`):
    every one is linear in `lg(2z + 2)` and `lg X`; the master parameter `m` of the fine precision `z_F` only through
    `lg lg`. At height `T` (`Cx.lg_bpX`, `Cx.lg_zF`), everything is linear in `L = lg(T+8)`.
  * The upper side: `log |ζ| ≤ lg zUB²` pointwise, so `∫ log |ζ| ≤ lg zUB² · 6/5` (`Cx.zeta_int_hi`).
  * **`Cx.zeta_logint_logJ`**: the statement of `Cx.zeta_logint_log` with the constant `Cx.zKJ`
    (lower side `Cx.zeta_int_lo`, W661). `Cx.side_zlow_bd` now uses it, so the whole Turing certificate does.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaJensen

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Logarithmic sizes -/

theorem lg_lt {n k : Nat} (h : n < 2 ^ (k + 1)) : lg2N n ≤ k + 1 := by
  have := log2_le_of_lt h; show Nat.log2 n + 1 ≤ k + 1; omega

theorem lt_two_pow' : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by have := lt_two_pow' n; rw [Nat.pow_succ]; omega

/-- `lg n ≤ n + 1`. -/
theorem lg_self (n : Nat) : lg2N n ≤ n + 1 :=
  lg_lt (Nat.lt_of_lt_of_le (lt_two_pow' n) (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))

theorem eN1_eq : eN1 = 5 := by decide
theorem eB1_eq : eB 1 = 5 := by decide
theorem eB10_eq : eB (9 + 1) = 22029 := rfl

/-- **The Jensen budget `B`** is linear in `lg(2z + 2)` and `lg X`. -/
theorem bpB_le (z S : Nat) : bpB z S ≤ 20 + 10 * lg2N (2 * z + 2) + 10 * lg2N (bpX S) := by
  show 5 * lg2N (8 * (2 * z + 2) * (2 * z + 2) * (bpX S * bpX S)) - 1 ≤ _
  have h1 := lg2N_mul (8 * (2 * z + 2) * (2 * z + 2)) (bpX S * bpX S)
  have h2 := lg2N_mul (8 * (2 * z + 2)) (2 * z + 2)
  have h3 := lg2N_mul 8 (2 * z + 2)
  have h4 := lg2N_mul (bpX S) (bpX S)
  have c8 : lg2N 8 ≤ 4 := lg_lt (k := 3) (by decide)
  omega

/-- `L₁ ≤ 7 + 2 lg(2z+2) + 2 lg X + 11 B`. -/
theorem bpL1_le (z S : Nat) : bpL1 z S ≤ 7 + 2 * lg2N (2 * z + 2) + 2 * lg2N (bpX S) + 11 * bpB z S := by
  show lg2N (16 * ((2 * z + 2) * (2 * z + 2)) * (bpX S * bpX S) * 1200 ^ bpB z S) ≤ _
  have h1 := lg2N_mul (16 * ((2 * z + 2) * (2 * z + 2)) * (bpX S * bpX S)) (1200 ^ bpB z S)
  have h2 := lg2N_mul (16 * ((2 * z + 2) * (2 * z + 2))) (bpX S * bpX S)
  have h3 := lg2N_mul 16 ((2 * z + 2) * (2 * z + 2))
  have h4 := lg2N_mul (2 * z + 2) (2 * z + 2)
  have h5 := lg2N_mul (bpX S) (bpX S)
  have h6 := lg2N_pow 1200 (bpB z S)
  have c16 : lg2N 16 ≤ 5 := lg_lt (k := 4) (by decide)
  have c12 : lg2N 1200 ≤ 11 := lg_lt (k := 10) (by decide)
  have h7 : bpB z S * lg2N 1200 ≤ bpB z S * 11 := Nat.mul_le_mul_left _ c12
  omega

/-- `lg A₀ ≤ 20 + 2 lg(2z+2) + 18 B`. -/
theorem bpA0_lg (z S : Nat) : lg2N (bpA0 z S) ≤ 20 + 2 * lg2N (2 * z + 2) + 18 * bpB z S := by
  unfold bpA0; rw [eN1_eq]
  generalize bpB z S = B
  have h1 := lg2N_mul (4 * 3 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) * ((32 * (5 + 1)) ^ B * (32 * (5 + 1)) ^ B)) 32
  have h2 := lg2N_mul (4 * 3 ^ B * (8 * (2 * z + 2) * (2 * z + 2))) ((32 * (5 + 1)) ^ B * (32 * (5 + 1)) ^ B)
  have h3 := lg2N_mul (4 * 3 ^ B) (8 * (2 * z + 2) * (2 * z + 2))
  have h4 := lg2N_mul 4 (3 ^ B)
  have h5 := lg2N_mul (8 * (2 * z + 2)) (2 * z + 2)
  have h6 := lg2N_mul 8 (2 * z + 2)
  have h7 := lg2N_mul ((32 * (5 + 1)) ^ B) ((32 * (5 + 1)) ^ B)
  have p3 := lg2N_pow 3 B
  have p192 := lg2N_pow (32 * (5 + 1)) B
  have c3 : lg2N 3 ≤ 2 := lg_lt (k := 1) (by decide)
  have c4 : lg2N 4 ≤ 3 := lg_lt (k := 2) (by decide)
  have c8 : lg2N 8 ≤ 4 := lg_lt (k := 3) (by decide)
  have c32 : lg2N 32 ≤ 6 := lg_lt (k := 5) (by decide)
  have c192 : lg2N (32 * (5 + 1)) ≤ 8 := lg_lt (k := 7) (by decide)
  have m3 : B * lg2N 3 ≤ B * 2 := Nat.mul_le_mul_left _ c3
  have m192 : B * lg2N (32 * (5 + 1)) ≤ B * 8 := Nat.mul_le_mul_left _ c192
  omega

/-- `lg emK(S) ≤ 10 lg(S+2) + 16`. -/
theorem emK_lg (S : Nat) : lg2N (emK S 0) ≤ 10 * lg2N (S + 2) + 16 := by
  unfold emK emCB; rw [eB1_eq]
  have L1 : lg2N (S + 1) ≤ lg2N (S + 2) := lg2N_mono (by omega)
  have L0 : lg2N S ≤ lg2N (S + 2) := lg2N_mono (by omega)
  have h1 := lg2N_mul (2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * 5))) ((S + 2) ^ 5)
  have h2 := lg2N_mul (2 * (0 + 1) * 2) (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * 5))
  have h3 := lg2N_mul 5 (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * 5)
  have h4 := lg2N_mul ((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) 5
  have a1 := lg2N_add ((S + 1) + (S * (S + 1) + S * (S + 1))) 1
  have a2 := lg2N_add (S + 1) (S * (S + 1) + S * (S + 1))
  have a3 := lg2N_add (S * (S + 1)) (S * (S + 1))
  have m1 := lg2N_mul S (S + 1)
  have p5 := lg2N_pow (S + 2) 5
  have c4 : lg2N (2 * (0 + 1) * 2) ≤ 3 := lg_lt (k := 2) (by decide)
  have c5 : lg2N 5 ≤ 3 := lg_lt (k := 2) (by decide)
  have c1 : lg2N 1 ≤ 1 := lg_lt (k := 0) (by decide)
  omega

/-- `lg C ≤ lg(S+1) + lg emK + lg S + 2 lg A₀ + 2(240(L₁ + 2) + 1) + 20`. -/
theorem bpC_lg (z S : Nat) : lg2N (bpC z S) ≤ lg2N (S + 1) + lg2N (emK S 0) + lg2N S + 2 * lg2N (bpA0 z S) +
    2 * (240 * (bpL1 z S + 2) + 1) + 20 := by
  unfold bpC
  have hE : E1 = 6 := by decide
  rw [hE]
  generalize bpA0 z S = A at *
  generalize bpL1 z S = L1
  have p := lg2N_pow 6 (80 * (L1 + 2))
  have c6 : lg2N 6 ≤ 3 := lg_lt (k := 2) (by decide)
  have m6 : 80 * (L1 + 2) * lg2N 6 ≤ 80 * (L1 + 2) * 3 := Nat.mul_le_mul_left _ c6
  have a1 := lg2N_add ((S + 1) * emK S 0 * 17 * 4 * A * 6 ^ (80 * (L1 + 2)) + 4 * A * 6 ^ (80 * (L1 + 2)) + S) 2
  have a2 := lg2N_add ((S + 1) * emK S 0 * 17 * 4 * A * 6 ^ (80 * (L1 + 2)) + 4 * A * 6 ^ (80 * (L1 + 2))) S
  have a3 := lg2N_add ((S + 1) * emK S 0 * 17 * 4 * A * 6 ^ (80 * (L1 + 2))) (4 * A * 6 ^ (80 * (L1 + 2)))
  have m1 := lg2N_mul ((S + 1) * emK S 0 * 17 * 4 * A) (6 ^ (80 * (L1 + 2)))
  have m2 := lg2N_mul ((S + 1) * emK S 0 * 17 * 4) A
  have m3 := lg2N_mul ((S + 1) * emK S 0 * 17) 4
  have m4 := lg2N_mul ((S + 1) * emK S 0) 17
  have m5 := lg2N_mul (S + 1) (emK S 0)
  have m7 := lg2N_mul (4 * A) (6 ^ (80 * (L1 + 2)))
  have m8 := lg2N_mul 4 A
  have c4 : lg2N 4 ≤ 3 := lg_lt (k := 2) (by decide)
  have c17 : lg2N 17 ≤ 5 := lg_lt (k := 4) (by decide)
  have c2 : lg2N 2 ≤ 2 := lg_lt (k := 1) (by decide)
  omega

/-- **The master parameter `m`** is `2 lg lg C + O(1)`. -/
theorem bpm_lglg (z S : Nat) : bpm z S ≤ 2 * lg2N (lg2N (bpC z S)) + 170 := by
  show 2 * lg2N (bpa + ((168 * eB (9 + 1) + 1) * ((8 * E1 + 7) * 16 * lg2N (bpC z S) + 5) + 14)) + 10 ≤ _
  have hE : E1 = 6 := by decide
  rw [eB10_eq, hE]
  have hbpa : bpa = 781624377600 := rfl
  rw [hbpa]
  generalize lg2N (bpC z S) = c
  have a1 := lg2N_add 781624377600 ((168 * 22029 + 1) * ((8 * 6 + 7) * 16 * c + 5) + 14)
  have a2 := lg2N_add ((168 * 22029 + 1) * ((8 * 6 + 7) * 16 * c + 5)) 14
  have m1 := lg2N_mul (168 * 22029 + 1) ((8 * 6 + 7) * 16 * c + 5)
  have a3 := lg2N_add ((8 * 6 + 7) * 16 * c) 5
  have m2 := lg2N_mul ((8 * 6 + 7) * 16) c
  have ca : lg2N 781624377600 ≤ 40 := lg_lt (k := 39) (by decide)
  have cb : lg2N (168 * 22029 + 1) ≤ 22 := lg_lt (k := 21) (by decide)
  have cc : lg2N ((8 * 6 + 7) * 16) ≤ 10 := lg_lt (k := 9) (by decide)
  have c14 : lg2N 14 ≤ 4 := lg_lt (k := 3) (by decide)
  have c5 : lg2N 5 ≤ 3 := lg_lt (k := 2) (by decide)
  omega

/-! ## At height `T`: everything linear in `L = lg(T+8)` -/

/-- `lg X ≤ 29 L + 40` for the sample bound `X = (S+1) z_EB(S) + 1`, `S = T + 6`. -/
theorem lg_bpX (T : Nat) : lg2N (bpX (T + 6)) ≤ 29 * lg2N (T + 8) + 40 := by
  generalize hS : T + 6 = S
  have hX : bpX S = (S + 1) * ((S + 1) * (2 * (S + 1) ^ 4) + 2 * (S + 2) ^ 4 * (2 * (0 + 1)) + 2 * (S + 2) ^ 4 +
      S * (2 * (S + 2) ^ 4) + ((2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * eB 1)) *
        (S + 2) ^ 5) * (15 + 2) + 2)) + 1 := rfl
  rw [hX, eB1_eq]
  have L1 : lg2N (S + 1) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have L2 : lg2N (S + 2) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have L0 : lg2N S ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have P1 := lg2N_pow (S + 1) 4
  have P2 := lg2N_pow (S + 2) 4
  have P5 := lg2N_pow (S + 2) 5
  have c2 : lg2N 2 ≤ 2 := lg_lt (k := 1) (by decide)
  have c1 : lg2N (0 + 1) ≤ 1 := lg_lt (k := 0) (by decide)
  have c1' : lg2N 1 ≤ 1 := lg_lt (k := 0) (by decide)
  have c17 : lg2N (15 + 2) ≤ 5 := lg_lt (k := 4) (by decide)
  have c5 : lg2N 5 ≤ 3 := lg_lt (k := 2) (by decide)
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
  have t5 : lg2N ((2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * 5)) * (S + 2) ^ 5) * (15 + 2) + 2)
      ≤ 10 * lg2N (T + 8) + 22 := by
    have := lg2N_add ((2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * 5)) * (S + 2) ^ 5) * (15 + 2)) 2
    have := lg2N_mul (2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * 5)) * (S + 2) ^ 5) (15 + 2)
    have := lg2N_mul (2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * 5))) ((S + 2) ^ 5)
    have := lg2N_mul (2 * (0 + 1) * 2) (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * 5))
    have := lg2N_mul (2 * (0 + 1)) 2
    have := lg2N_mul 2 (0 + 1)
    have := lg2N_mul 5 (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * 5)
    have := lg2N_mul ((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) 5
    omega
  have s1 := lg2N_add ((S + 1) * (2 * (S + 1) ^ 4) + 2 * (S + 2) ^ 4 * (2 * (0 + 1)) + 2 * (S + 2) ^ 4 +
      S * (2 * (S + 2) ^ 4)) ((2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * 5)) *
        (S + 2) ^ 5) * (15 + 2) + 2)
  have s2 := lg2N_add ((S + 1) * (2 * (S + 1) ^ 4) + 2 * (S + 2) ^ 4 * (2 * (0 + 1)) + 2 * (S + 2) ^ 4)
    (S * (2 * (S + 2) ^ 4))
  have s3 := lg2N_add ((S + 1) * (2 * (S + 1) ^ 4) + 2 * (S + 2) ^ 4 * (2 * (0 + 1))) (2 * (S + 2) ^ 4)
  have s4 := lg2N_add ((S + 1) * (2 * (S + 1) ^ 4)) (2 * (S + 2) ^ 4 * (2 * (0 + 1)))
  have o1 := lg2N_add ((S + 1) * ((S + 1) * (2 * (S + 1) ^ 4) + 2 * (S + 2) ^ 4 * (2 * (0 + 1)) + 2 * (S + 2) ^ 4 +
      S * (2 * (S + 2) ^ 4) + ((2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * 5)) *
        (S + 2) ^ 5) * (15 + 2) + 2))) 1
  have o2 := lg2N_mul (S + 1) ((S + 1) * (2 * (S + 1) ^ 4) + 2 * (S + 2) ^ 4 * (2 * (0 + 1)) + 2 * (S + 2) ^ 4 +
      S * (2 * (S + 2) ^ 4) + ((2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * 5)) *
        (S + 2) ^ 5) * (15 + 2) + 2))
  omega

theorem bpA_e_eq : (bpA_polyB (zK 7)).e = 785220 := by decide

/-- `lg(2 z_F + 2) ≤ 2e L + 2L + 2 lg c + 12`, `e = 785220`. -/
theorem lg_zF (T : Nat) :
    lg2N (2 * zF T + 2) ≤ 1570442 * lg2N (T + 8) + 2 * lg2N (bpA_polyB (zK 7)).c + 12 := by
  have h := lg_zLB T
  rw [bpA_e_eq] at h
  have hle : 2 * zF T + 2 ≤ 40 * (c2i (zLB T) + 1) := by
    show 2 * (zLB T + (2 * (7 + 2) + 2 - 1)) + 2 ≤ 40 * (2 * zLB T * zLB T + 4 * zLB T + 1 + 1)
    have : 0 ≤ 2 * zLB T * zLB T := Nat.zero_le _
    omega
  have m := lg2N_mul 40 (c2i (zLB T) + 1)
  have c40 : lg2N 40 ≤ 6 := lg_lt (k := 5) (by decide)
  have := lg2N_mono hle
  omega

theorem lg_T8 (T : Nat) : 4 ≤ lg2N (T + 8) := by
  have : 3 ≤ Nat.log2 (T + 8) := (Nat.le_log2 (by omega)).2 (by omega)
  show 4 ≤ Nat.log2 (T + 8) + 1; omega

set_option maxRecDepth 20000 in
/-- **`lg C(z_F) ≤ 10¹¹ L + 10⁶ lg c + 10⁷`**. -/
theorem lgC_F (T : Nat) : lg2N (bpC (zF T) (T + 6)) ≤
    100000000000 * lg2N (T + 8) + 1000000 * lg2N (bpA_polyB (zK 7)).c + 10000000 := by
  have g := lg_zF T
  have x := lg_bpX T
  have hB := bpB_le (zF T) (T + 6)
  have hL1 := bpL1_le (zF T) (T + 6)
  have hA0 := bpA0_lg (zF T) (T + 6)
  have hC := bpC_lg (zF T) (T + 6)
  have hK := emK_lg (T + 6)
  have l1 : lg2N (T + 6 + 1) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have l0 : lg2N (T + 6) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have l2 : lg2N (T + 6 + 2) = lg2N (T + 8) := rfl
  rw [l2] at hK
  generalize lg2N (2 * zF T + 2) = gg at *
  generalize lg2N (bpX (T + 6)) = xx at *
  generalize bpB (zF T) (T + 6) = BB at *
  generalize bpL1 (zF T) (T + 6) = LL at *
  generalize lg2N (bpA0 (zF T) (T + 6)) = AA at *
  generalize lg2N (bpC (zF T) (T + 6)) = CC at *
  generalize lg2N (emK (T + 6) 0) = KK at *
  generalize lg2N (bpA_polyB (zK 7)).c = cc at *
  generalize lg2N (T + 8) = L at *
  have hB' : BB ≤ 15704710 * L + 20 * cc + 540 := by omega
  have hL1' : LL ≤ 175892752 * L + 224 * cc + 6051 := by omega
  have hA0' : AA ≤ 285825664 * L + 364 * cc + 9764 := by omega
  clear hB hL1 hA0 g x
  omega

/-- **The master parameter of the fine precision**: `m(z_F) ≤ 2L + 2 lg lg c + 334`. -/
theorem bpm_F (T : Nat) : bpm (zF T) (T + 6) ≤ 2 * lg2N (T + 8) + 2 * lg2N (lg2N (bpA_polyB (zK 7)).c) + 334 := by
  have h1 := bpm_lglg (zF T) (T + 6)
  have h2 := lg2N_mono (lgC_F T)
  have a1 := lg2N_add (100000000000 * lg2N (T + 8) + 1000000 * lg2N (bpA_polyB (zK 7)).c) 10000000
  have a2 := lg2N_add (100000000000 * lg2N (T + 8)) (1000000 * lg2N (bpA_polyB (zK 7)).c)
  have m1 := lg2N_mul 100000000000 (lg2N (T + 8))
  have m2 := lg2N_mul 1000000 (lg2N (bpA_polyB (zK 7)).c)
  have c1 : lg2N 100000000000 ≤ 37 := lg_lt (k := 36) (by decide)
  have c2 : lg2N 1000000 ≤ 20 := lg_lt (k := 19) (by decide)
  have c3 : lg2N 10000000 ≤ 24 := lg_lt (k := 23) (by decide)
  have s := lg_self (lg2N (T + 8))
  omega

theorem zKlo_eq (T : Nat) : zKlo T = 40 * (bpm (zF T) (T + 6) + bpL1 (zK 7) (T + 6) + 2) + 2 * bpB (zK 7) (T + 6) + 11 +
    lg2N (T + 1 + 2 + 1) := rfl
theorem zB0_eq (T : Nat) : zB0 T = bpB (zK 7) (T + 6) := rfl

set_option maxRecDepth 20000 in
/-- **`lg zUB² + 2B + K_lo ≤ K_J · L`** with `K_J = 188866 + 20 lg lg c ≈ 1.9·10⁵` (`lg lg c = 20`; the closed
  constant `c` is never unfolded: the kernel would try to evaluate it). -/
theorem zKJ_spec (T : Nat) : lg2N (zUB T * zUB T) + 2 * zB0 T + zKlo T ≤
    (188866 + 20 * lg2N (lg2N (bpA_polyB (zK 7)).c)) * lg2N (T + 8) := by
  have hU := lg_zUB T
  rw [eB1_eq] at hU
  have c5 : lg2N 5 ≤ 3 := lg_lt (k := 2) (by decide)
  have x := lg_bpX T
  have hB := bpB_le (zK 7) (T + 6)
  have hL1 := bpL1_le (zK 7) (T + 6)
  have hm := bpm_F T
  have c40 : lg2N (2 * zK 7 + 2) ≤ 6 := lg_lt (k := 5) (by decide)
  have l4 : lg2N (T + 1 + 2 + 1) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have hL := lg_T8 T
  rw [zKlo_eq, zB0_eq]
  generalize lg2N (lg2N (bpA_polyB (zK 7)).c) = q at *
  have k := Nat.mul_le_mul_left q hL
  have e : (188866 + 20 * q) * lg2N (T + 8) = 188866 * lg2N (T + 8) + 20 * (q * lg2N (T + 8)) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [e]
  generalize q * lg2N (T + 8) = P at k ⊢
  generalize lg2N (zUB T * zUB T) = u at *
  generalize bpm (zF T) (T + 6) = mm at *
  generalize bpL1 (zK 7) (T + 6) = LL at *
  generalize bpB (zK 7) (T + 6) = BB at *
  generalize lg2N (bpX (T + 6)) = xx at *
  generalize lg2N (2 * zK 7 + 2) = gg at *
  generalize lg2N (T + 1 + 2 + 1) = l4' at *
  generalize lg2N (T + 8) = L at *
  have hB' : BB ≤ 290 * L + 480 := by omega
  have hL1' : LL ≤ 3248 * L + 5379 := by omega
  clear hB hL1 x
  omega

/-! ## The upper side and the assembly -/

/-- **The upper side**: `∫_{½}^{17/10} log |ζ(σ + ih)| dσ ≤ lg zUB² · 6/5` (pointwise `log |ζ| ≤ ½ lg zUB²`). -/
theorem zeta_int_hi {T iy : Nat} (hT : 5 ≤ T) (hiy : iy ≤ zKc T)
    (hl : ∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) x)))
    {M : Nat} (hM1 : Q.Le (Q.abs (invSucc 1)) (mq M)) (hM2 : Q.Le (Q.abs s17) (mq M)) {ω : Nat → Nat}
    (hU : R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (zLB T)) M ω) :
    R.Le (R.integral hU hM1 hM2) (R.ofQ (mq (lg2N (zUB T * zUB T))) * (R.ofQ s17 + -R.ofQ (invSucc 1))) := by
  have hpt : ∀ q, Q.Le (invSucc 1) q → Q.Le q s17 →
      R.Le (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (zLB T) (R.ofQ q))
        (R.ofQ (mq (lg2N (zUB T * zUB T)))) := fun q _ _ => by
    have hK := normSq_low (hl (R.ofQ q))
    have pb := R.posBound_of_ge _ hK
    have e : R.Eqv (R.logC (c2i (zLB T)) (normSq (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) (R.ofQ q))))
        (R.log _ pb) := R.log_respects _ _ (R.clamp_eqv hK)
    have hu := zseg_upper (zHt_ge hT) (zHt_abs hT hiy) (R.ofQ q)
    have hy : R.Le (normSq (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) (R.ofQ q))) (R.ofQ (mq (zUB T * zUB T))) :=
      R.le_trans (normSq_le_norm_sq _) (R.le_of_le_of_eqv (rmul_le2 hu hu (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
        (lq_mul_eqv _ _))
    have hlg := R.log_le_lg pb hy
    have hq : Q.Le 0 qhalf := by unfold qhalf Q.Le; decide
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hq) (R.le_of_eqv_of_le e hlg)) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _))
      (R.ofQ_le ?_))
    unfold Q.Le qhalf mq ofInt; simp only [mul_num, mul_den]; push_cast; omega
  have hmono := R.integral_mono' hU (R.ucOn_constR (R.ofQ (mq (lg2N (zUB T * zUB T)))) M) hM1 hM2 q_half_le_s17 hpt
  exact R.le_trans hmono (R.le_of_eqv (R.integral_constR _ q_half_le_s17 hM1 hM2))

/-- The final comparison, with the constant as a variable. -/
theorem logint_fin {I : R} {u B Klo K L : Nat}
    (hlo : R.Le (-R.ofQ (mq (2 * B)) + -(R.ofQ (mq Klo) * R.ofQ (s17 + -invSucc 1))) I)
    (hhi : R.Le I (R.ofQ (mq u) * (R.ofQ s17 + -R.ofQ (invSucc 1)))) (hK : u + 2 * B + Klo ≤ K * L) :
    R.Le (R.abs I) (R.ofQ (mq (K * L) * Q.abs (s17 - invSucc 1))) := by
  have ed : Q.Eqv (Q.abs (s17 - invSucc 1)) (s17 + -invSucc 1) := by unfold s17 invSucc Q.Eqv; decide
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans hhi (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq u)) (.add (.const s17)
      (.neg (.const (invSucc 1))))) (e2 := .const (mq u * (s17 + -invSucc 1))) fun _ => Q.eqv_refl _)) (R.ofQ_le ?_))
    refine Q.le_of_le_of_eqv ?_ (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm ed))
    unfold Q.Le s17 invSucc mq ofInt; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast; omega
  · have h2 := R.neg_le_neg hlo
    refine R.le_trans h2 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.add (.neg (.const (mq (2 * B))))
      (.neg (.mul (.const (mq Klo)) (.const (s17 + -invSucc 1))))))
      (e2 := .const (mq (2 * B) + mq Klo * (s17 + -invSucc 1))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; ring))
      (R.ofQ_le ?_))
    refine Q.le_of_le_of_eqv ?_ (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm ed))
    unfold Q.Le s17 invSucc mq ofInt; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast; omega

/-- **`|∫ log |ζ|| ≤ K_J lg(T + 8) · 6/5` on the lines of `zC_line`**, `K_J = 188866 + 20 lg lg c ≈ 1.9·10⁵` (was
  `128 + 2e + 2 lg c ≈ 2.7·10⁶`): the statement of `Cx.zeta_logint_log` with the Jensen constant. -/
theorem zeta_logint_logJ : ∃ K : Nat, ∀ (T : Nat) (hT : 5 ≤ T), ∃ iy, ∃ hiy : iy ≤ zKc T,
    (∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) x))) ∧
    (∀ M, ∃ ω, R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (zLB T)) M ω) ∧
    ∀ {M : Nat} (hM1 : Q.Le (Q.abs (invSucc 1)) (mq M)) (hM2 : Q.Le (Q.abs s17) (mq M)) {ω : Nat → Nat}
      (hU : R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (zLB T)) M ω),
      R.Le (R.abs (R.integral hU hM1 hM2)) (R.ofQ (mq (K * lg2N (T + 8)) * Q.abs (s17 - invSucc 1))) :=
  ⟨188866 + 20 * lg2N (lg2N (bpA_polyB (zK 7)).c), fun T hT => by
    obtain ⟨iy, hiy, hl, hU, -⟩ := zeta_logint T hT
    exact ⟨iy, hiy, hl, hU, fun {M} hM1 hM2 {ω} hU' => logint_fin (zeta_int_lo hT hiy hl hM1 hM2 hU')
      (zeta_int_hi hT hiy hl hM1 hM2 hU') (zKJ_spec T)⟩⟩

end Cx

end TDLean.Constructive
