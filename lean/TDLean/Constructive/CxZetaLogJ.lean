/-
  TDLean.Constructive.CxZetaLogJ -- **W662: `|∫ log |ζ||` on the side is `≤ K lg(T+8)` with the Jensen constant**
  (practical Turing constants, part 11: the Jensen route, step 5, the swap).

  * The budget parameters in logarithmic size (`Cx.bpB_le`, `Cx.bpL1_le`, `Cx.bpA0_lg`, `Cx.bpC_lg`, `Cx.bpm_le`):
    every one is linear in `lg(2z + 2)` and `lg X`; the master parameter `m` of the fine precision `z_F` only through
    `lg lg`. At height `T` (`Cx.lg_bpX`, `Cx.lg_zF`), everything is linear in `L = lg(T+8)`.
  * W663: the Euler–Maclaurin bound is a polynomial of degree 7, `z_EB(S) ≤ (12 + 300(j+2))(S+2)⁷` (`Cx.zEB_dom`), so
    `lg X ≤ 8L + 16` and `lg zUB² ≤ 14L + 22` (W662 had `29L + 40` and `56L + 64`, through sums of logarithms).
  * W665: `L₁` with `25^B` (`1200^B ≤ 49^B 25^B`), `λ₀ = 10⌈(2m + L₁)/27⌉`, and `m ≤ 76 + 2 lg(lg C + 182)`
    (`Cx.bpm_tight`, `Cx.bpm_F2`): `K_J = 8242 + 15 lg lg c`.
  * W666: the sample bound `X` from the sharp Euler–Maclaurin bound at the samples (`Re s ≥ −7/8`, `Cx.zetaE_bitsG`):
    `lg X ≤ L + a + c_h + 6 ≈ 4.39L + 13.5` (`Cx.lg_zXs`; was `8L + 16`), `K_J = 6135 + 15 lg lg c`.
  * W667: the disc geometry `R₁ = 11/4`, `ρ = 7/4`, `θ = 5/6` (`B ≤ 14 + 2 lg X`, `L₁ ≤ 16 + 2 lg X + 2B`, far factor
    `24(λ₀ + 2)`), with samples at `Re s ≥ −13/8` (`lg X ≈ 6.07L + 16.7`): `K_J = 1553 + 9 lg lg c`.
  * W668: the sample count `2^m` with `m = blen(n + 1)` for the model's degree `n` (`Cx.zmS`, `Cx.zmS_le`:
    `m ≤ 48 + lg lg(T+8) + lg lg c`, was `2L + 2 lg lg c + 154`): `K_J = 1060 + 5 lg lg c`.
  * W669: the maximum principle inside half the circle, `|p(u)|² ≤ 4 max` for `2|u| ≤ R₁` (`Cx.max_princ4`), so the
    `λ` inequality pays `4` instead of `4^m` and `λ₀ = 10⌈(L₁ + 28)/27⌉`: **`K_J = 837`**, with no `lg lg c`.
  * W670: Borel–Carathéodory at `q = 26/27` (was `9/10`), `R_s = 7/6`, `θ = 3/4` (`Cx.heps_okJ2`: `q^{19} ≤ 1/2`), so the
    far factor is `16(λ₀ + 2)` (was `24`): **`K_J = 598`**.
  * W671: `(49/16)^B ≤ 2^{⌈13B/8⌉}` (`Cx.pow49_le`) in `L₁`, and `e ≥ 2718/1000` (`Cx.exp1_ge`) so `2^{20} ≤ e^{14}`,
    `λ₀ = 7⌈(L₁ + 21)/20⌉` (was `10⌈(L₁ + 28)/27⌉`): **`K_J = 513`**.
  * W672: the affine form **`K₁ lg(T + 8) + K₀`, `K₁ = 242`, `K₀ = 1084`** (`Cx.zKJ_spec`), carried through the Turing
    certificate: the slope is no longer charged for the additive constants at `lg(T+8) = 4`.
  * W679: the samples by the functional equation (`Cx.zsamp_bd`, `Cx.E_left_T`): **`lg X ≤ 4L + 23`** (`Cx.lg_zXs`;
    was `L + a + c_h + 6 ≈ 6.07L + 16.7`, now `Cx.lg_zXs0`), so **`K₁ = 165`, `K₀ = 1311`**.
  * W680–W683: the left samples by Stirling's ratio (`Cx.gam_stir_ratio`, `Cx.E_left_T2`, `T ≥ 24`):
    **`lg X ≤ ⌊25L/8⌋ + 27`** (`Cx.lg_zXs`), so **`K₁ = 135`, `K₀ = 1425`** (`Cx.kj_small` for `L ≤ 14`).
  * W684: the statement for `T ≥ 24` only (the certificate needs `r.y₁ ≥ 48`, i.e. heights `≳ 96`): `lg X ≤ ⌊25L/8⌋ + 11`
    (`Cx.lg_zXs24`), **`K₁ = 133`, `K₀ = 849`** (`Cx.zKJ_spec24`).
  * The upper side: `log |ζ| ≤ lg zUB²` pointwise, so `∫ log |ζ| ≤ lg zUB² · 6/5` (`Cx.zeta_int_hi`).
  * **`Cx.zeta_logint_logJ`**: the statement of `Cx.zeta_logint_log` with the constant `Cx.zKJ`
    (lower side `Cx.zeta_int_lo`, W661). `Cx.side_zlow_bd` now uses it, so the whole Turing certificate does.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaJensen
import TDLean.Constructive.CxZetaJensenB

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

/-- **The Euler–Maclaurin bound is a polynomial of degree 7**: `z_EB(S) ≤ (12 + 300(j+2))(S+2)⁷` (`e_B(1) = 5`). -/
theorem zEB_dom (S j : Nat) : zEB S 0 j S ≤ (12 + 300 * (j + 2)) * (S + 2) ^ 7 := by
  have hP : 1 ≤ S + 2 := by omega
  have p4 : (S + 2) ^ 4 ≤ (S + 2) ^ 7 := Nat.pow_le_pow_right hP (by omega)
  have p5 : (S + 2) ^ 5 ≤ (S + 2) ^ 7 := Nat.pow_le_pow_right hP (by omega)
  have p0 : 1 ≤ (S + 2) ^ 7 := Nat.one_le_pow _ _ (by omega)
  have q14 : (S + 1) ^ 4 ≤ (S + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have a1 : (S + 1) * (2 * (S + 1) ^ 4) ≤ 2 * (S + 2) ^ 5 := by
    calc (S + 1) * (2 * (S + 1) ^ 4) ≤ (S + 2) * (2 * (S + 2) ^ 4) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 2 q14)
      _ = 2 * (S + 2) ^ 5 := by iring
  have a4 : S * (2 * (S + 2) ^ 4) ≤ 2 * (S + 2) ^ 5 := by
    calc S * (2 * (S + 2) ^ 4) ≤ (S + 2) * (2 * (S + 2) ^ 4) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (S + 2) ^ 5 := by iring
  have hC : (S + 1) + (S * (S + 1) + S * (S + 1)) + 1 ≤ 3 * (S + 2) ^ 2 := by
    have m1 : S * (S + 1) ≤ (S + 2) * (S + 2) := Nat.mul_le_mul (by omega) (by omega)
    have m2 : 2 * (S + 2) ≤ (S + 2) * (S + 2) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.pow_two]; omega
  have hK : emK S 0 ≤ 300 * (S + 2) ^ 7 := by
    unfold emK emCB; rw [eB1_eq]
    calc 2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * 5)) * (S + 2) ^ 5
        ≤ 2 * (0 + 1) * 2 * (5 * ((3 * (S + 2) ^ 2) * 5)) * (S + 2) ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC)))
      _ = 300 * (S + 2) ^ 7 := by iring
  have hKj : emK S 0 * (j + 2) ≤ 300 * (S + 2) ^ 7 * (j + 2) := Nat.mul_le_mul_right _ hK
  have e : (12 + 300 * (j + 2)) * (S + 2) ^ 7 = 12 * (S + 2) ^ 7 + 300 * (S + 2) ^ 7 * (j + 2) := by iring
  rw [e]
  show (S + 1) * (2 * (S + 1) ^ 4) + 2 * (S + 2) ^ 4 * (2 * (0 + 1)) + 2 * (S + 2) ^ 4 + S * (2 * (S + 2) ^ 4) +
    (emK S 0 * (j + 2) + 2) ≤ _
  generalize 300 * (S + 2) ^ 7 * (j + 2) = W at hKj ⊢
  omega

/-- `lg z_EB(S) ≤ 7 lg(S+2) + lg(12 + 300(j+2)) + 1`. -/
theorem lg_zEB7 (S j : Nat) : lg2N (zEB S 0 j S) ≤ 7 * lg2N (S + 2) + lg2N (12 + 300 * (j + 2)) + 1 := by
  have h1 := lg2N_mono (zEB_dom S j)
  have h2 := lg2N_mul (12 + 300 * (j + 2)) ((S + 2) ^ 7)
  have h3 := lg2N_pow (S + 2) 7
  omega

/-- **`lg X ≤ 8L + 16`** for the sample bound `X = (S+1) z_EB(S) + 1`, `S = T + 6` (was `29L + 40` through sums). -/
theorem lg_bpX (T : Nat) : lg2N (bpX (T + 6)) ≤ 8 * lg2N (T + 8) + 16 := by
  show lg2N ((T + 6 + 1) * zEB (T + 6) 0 15 (T + 6) + 1) ≤ _
  have a := lg2N_add ((T + 6 + 1) * zEB (T + 6) 0 15 (T + 6)) 1
  have m := lg2N_mul (T + 6 + 1) (zEB (T + 6) 0 15 (T + 6))
  have z := lg_zEB7 (T + 6) 15
  have c : lg2N (12 + 300 * (15 + 2)) ≤ 13 := lg_lt (k := 12) (by decide)
  have c1 : lg2N 1 ≤ 1 := lg_lt (k := 0) (by decide)
  have l1 : lg2N (T + 6 + 1) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have l2 : lg2N (T + 6 + 2) = lg2N (T + 8) := rfl
  omega

/-- **`lg zUB² ≤ 14L + 22`** (was `56L + 64` through sums). -/
theorem lg_zUB7 (T : Nat) : lg2N (zUB T * zUB T) ≤ 14 * lg2N (T + 8) + 22 := by
  have m := lg2N_mul (zUB T) (zUB T)
  have z := lg_zEB7 (T + 1 + 2) 0
  have c : lg2N (12 + 300 * (0 + 2)) ≤ 10 := lg_lt (k := 9) (by decide)
  have l : lg2N (T + 1 + 2 + 2) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have e : lg2N (zUB T) = lg2N (zEB (T + 1 + 2) 0 0 (T + 1 + 2)) := rfl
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

/-- **The master parameter, without the losses of sums of logarithms**: `m ≤ 76 + 2 lg(lg C + 182)` (W665;
  `Cx.bpm_lglg` has `2 lg lg C + 170`). -/
theorem bpm_tight (z S : Nat) : bpm z S ≤ 76 + 2 * lg2N (lg2N (bpC z S) + 182) := by
  show 2 * lg2N (bpa + ((168 * eB (9 + 1) + 1) * ((8 * E1 + 7) * 16 * lg2N (bpC z S) + 5) + 14)) + 10 ≤ _
  have hE : E1 = 6 := by decide
  rw [eB10_eq, hE]
  have hbpa : bpa = 781624377600 := rfl
  rw [hbpa]
  generalize lg2N (bpC z S) = c
  have h : 781624377600 + ((168 * 22029 + 1) * ((8 * 6 + 7) * 16 * c + 5) + 14) ≤ 2 ^ 32 * (c + 182) := by omega
  have h1 := lg2N_mono h
  have m := lg2N_mul (2 ^ 32) (c + 182)
  have c32 : lg2N (2 ^ 32) ≤ 33 := lg_lt (k := 32) (by decide)
  omega

theorem lt_lg2N (n : Nat) : n < 2 ^ lg2N n := Nat.lt_log2_self

/-- The arithmetic of `Cx.bpm_F2`, on variables (so that no closed constant meets a defeq check). -/
theorem bpm_F2_core {C c q L l : Nat} (h2 : C ≤ 100000000000 * L + 1000000 * c + 10000000) (hc : c < 2 ^ q)
    (hL : L < 2 ^ l) : C + 182 < 2 ^ (37 + l + q + 1) := by
  have hX : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hY : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hP : 2 ^ (37 + l + q + 1) = 2 ^ 38 * (2 ^ l * 2 ^ q) := by
    rw [Nat.pow_succ, Nat.pow_add, Nat.pow_add]; iring
  have hXP : 2 ^ l ≤ 2 ^ l * 2 ^ q := Nat.le_mul_of_pos_right _ hY
  have hYP : 2 ^ q ≤ 2 ^ l * 2 ^ q := Nat.le_mul_of_pos_left _ hX
  rw [hP]
  generalize 2 ^ l * 2 ^ q = P at hXP hYP
  generalize 2 ^ l = X at hX hL hXP
  generalize 2 ^ q = Y at hY hc hYP
  omega

/-- **`m(z_F) ≤ 2L + 2 lg lg c + 154`** (W665; `Cx.bpm_F` has `+ 334`). -/
theorem bpm_F2 (T : Nat) : bpm (zF T) (T + 6) ≤ 2 * lg2N (T + 8) + 2 * lg2N (lg2N (bpA_polyB (zK 7)).c) + 154 := by
  have h1 := bpm_tight (zF T) (T + 6)
  have hb := bpm_F2_core (lgC_F T) (lt_lg2N (lg2N (bpA_polyB (zK 7)).c)) (lt_lg2N (lg2N (T + 8)))
  have h3 := lg_lt hb
  have s := lg_self (lg2N (T + 8))
  omega

/-! ### The sample bound at height `T` (W666) -/

/-- `emK(S) ≤ 300 (S+2)⁷`. -/
theorem emK_dom (S : Nat) : emK S 0 ≤ 300 * (S + 2) ^ 7 := by
  have hC : (S + 1) + (S * (S + 1) + S * (S + 1)) + 1 ≤ 3 * (S + 2) ^ 2 := by
    have m1 : S * (S + 1) ≤ (S + 2) * (S + 2) := Nat.mul_le_mul (by omega) (by omega)
    have m2 : 2 * (S + 2) ≤ (S + 2) * (S + 2) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.pow_two]; omega
  unfold emK emCB; rw [eB1_eq]
  calc 2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * 5)) * (S + 2) ^ 5
      ≤ 2 * (0 + 1) * 2 * (5 * ((3 * (S + 2) ^ 2) * 5)) * (S + 2) ^ 5 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC)))
    _ = 300 * (S + 2) ^ 7 := by iring

/-- `lg emK(T + 6) ≤ 7L + 10`. -/
theorem zEm_le (T : Nat) : zEm T ≤ 7 * lg2N (T + 8) + 10 := by
  have h1 := lg2N_mono (emK_dom (T + 6))
  have h2 := lg2N_mul 300 ((T + 6 + 2) ^ 7)
  have h3 := lg2N_pow (T + 6 + 2) 7
  have c : lg2N 300 ≤ 9 := lg_lt (k := 8) (by decide)
  have l : lg2N (T + 6 + 2) = lg2N (T + 8) := rfl
  show lg2N (emK (T + 6) 0) ≤ _
  omega

/-- The arithmetic of `Cx.zXs_le`, on variables. -/
theorem zXs_core {S P H Y K C1 C2 C3 : Nat} (hP : S + 1 ≤ P) (hY : P * H = Y) (hH : 1 ≤ H) (hK : K ≤ Y)
    (hC2 : C2 ≤ 4 * H) (hC3 : C3 ≤ H) (hC1 : C1 ≤ 16 * Y) :
    (S + 1) * (P * (2 * H) + 1 * (2 * C2) + S * (2 * C3) + (K * (2 + 2) + 2)) + 2 * C1 + 1 ≤ (S + 2) * (Y * 32) := by
  have hPY : P ≤ Y := by rw [← hY]; exact Nat.le_mul_of_pos_right _ hH
  have hP1 : 1 ≤ P := by omega
  have hHY : H ≤ Y := by rw [← hY]; exact Nat.le_mul_of_pos_left _ hP1
  have e1 : P * (2 * H) = 2 * Y := by rw [← hY]; iring
  have hSC : S * C3 ≤ Y := by rw [← hY]; exact Nat.mul_le_mul (by omega) hC3
  have e3 : S * (2 * C3) = 2 * (S * C3) := by iring
  have hW : P * (2 * H) + 1 * (2 * C2) + S * (2 * C3) + (K * (2 + 2) + 2) ≤ 18 * Y := by rw [e1, e3]; omega
  have h1 := Nat.mul_le_mul_left (S + 1) hW
  have e2 : (S + 1) * (18 * Y) = 18 * ((S + 1) * Y) := by iring
  have e4 : (S + 2) * (Y * 32) = 32 * ((S + 1) * Y) + 32 * Y := by iring
  have hZ : Y ≤ (S + 1) * Y := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [e4]; rw [e2] at h1
  generalize (S + 1) * Y = Z at h1 hZ ⊢
  generalize (S + 1) * (P * (2 * H) + 1 * (2 * C2) + S * (2 * C3) + (K * (2 + 2) + 2)) = V at h1 ⊢
  omega

/-- **`X ≤ (T+8)·2^{a + c_h + 5}`** (W667). -/
theorem zXs0_le (T : Nat) : zXs0 T ≤ (T + 8) * 2 ^ (za T + zch T + 5) := by
  have hN := za_hN T
  have ha1 : 1 ≤ za T := by
    rcases Nat.eq_zero_or_pos (za T) with h | h
    · rw [h, Nat.pow_zero] at hN; omega
    · exact h
  have hE : emK (T + 6) 0 < 2 ^ zEm T := Nat.lt_log2_self
  have ha : 8 * zEm T ≤ 29 * za T := by unfold za; omega
  have hc : 13 * za T ≤ 8 * zch T := by unfold zch; omega
  have hE3 : zEm T ≤ za T + (za T + zch T) := by omega
  have hc2 : zc2 T ≤ zch T + 2 := by unfold zc2 zch; omega
  have hc3 : zc3 T ≤ zch T := by unfold zc3 zch; omega
  have hc1 : zc1 T ≤ za T + zch T + 4 := by unfold zc1 zch; omega
  have hY : 2 ^ za T * 2 ^ zch T = 2 ^ (za T + zch T) := (Nat.pow_add _ _ _).symm
  have hK : zKs T ≤ 2 ^ (za T + zch T) := by
    have h1 : emK (T + 6) 0 < 2 ^ (za T + zch T) * 2 ^ za T := by
      have h2 : 2 ^ zEm T ≤ 2 ^ (za T + (za T + zch T)) := Nat.pow_le_pow_right (by decide) hE3
      have e : 2 ^ (za T + zch T) * 2 ^ za T = 2 ^ (za T + (za T + zch T)) := by
        rw [← Nat.pow_add]; congr 1; omega
      omega
    have h3 := (Nat.div_lt_iff_lt_mul Nat.one_le_two_pow).2 h1
    show emK (T + 6) 0 / 2 ^ za T + 1 ≤ _
    omega
  have hC2 : 2 ^ zc2 T ≤ 4 * 2 ^ zch T := by
    rw [show 4 * 2 ^ zch T = 2 ^ (zch T + 2) by rw [Nat.pow_add 2 _ 2]; iring]
    exact Nat.pow_le_pow_right (by decide) hc2
  have hC3 : 2 ^ zc3 T ≤ 2 ^ zch T := Nat.pow_le_pow_right (by decide) hc3
  have hC1 : 2 ^ zc1 T ≤ 16 * 2 ^ (za T + zch T) := by
    rw [show 16 * 2 ^ (za T + zch T) = 2 ^ (za T + zch T + 4) by rw [Nat.pow_add 2 _ 4]; iring]
    exact Nat.pow_le_pow_right (by decide) hc1
  have hP : T + 6 + 1 ≤ 2 ^ za T := by omega
  have h := zXs_core (S := T + 6) hP hY Nat.one_le_two_pow hK hC2 hC3 hC1
  have e : 2 ^ (za T + zch T + 5) = 2 ^ (za T + zch T) * 32 := by rw [Nat.pow_add]
  rw [e]
  exact h

theorem lt_pow2_succ (k : Nat) : 2 ^ k < 2 ^ (k + 1) := by
  rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := k); omega

/-- **`lg X₀ ≤ L + a + c_h + 6`**. -/
theorem lg_zXs0 (T : Nat) : lg2N (zXs0 T) ≤ lg2N (T + 8) + za T + zch T + 6 := by
  have h1 := lg2N_mono (zXs0_le T)
  have h2 := lg2N_mul (T + 8) (2 ^ (za T + zch T + 5))
  have h3 : lg2N (2 ^ (za T + zch T + 5)) ≤ za T + zch T + 5 + 1 :=
    lg_lt (lt_pow2_succ _)
  omega

theorem eB5_eq : eB 5 = 151 := by decide

/-- **`X_L(T) ≤ 2511440 (T + 8)⁴`** (W678b): `X_L = 1028685 (2H_T)⁴`, `4·2H_T ≤ 5(T + 8)`. -/
theorem XL_le (T : Nat) : XL T ≤ 2511440 * (T + 8) ^ 4 := by
  have hX : 4 * (2 * HhT T) ≤ 5 * (T + 8) := by show 4 * (2 * (T / 2 + 5)) ≤ _; omega
  have h4 := Nat.pow_le_pow_left hX 4
  rw [show (4 * (2 * HhT T)) ^ 4 = 256 * (2 * HhT T) ^ 4 by iring, show (5 * (T + 8)) ^ 4 = 625 * (T + 8) ^ 4 by iring] at h4
  have g : GamB 1 2 = 388 := by decide
  have e : XL T = 1028685 * (2 * HhT T) ^ 4 := by
    show 2 * (HhT T * HhT T) * (2 * (HhT T * HhT T)) * 35 * GamB 1 2 * (2 * eB (eB 1) + 1) = _
    rw [g, eB1_eq, eB5_eq]; iring
  rw [e]
  generalize (2 * HhT T) ^ 4 = Y at h4 ⊢
  generalize (T + 8) ^ 4 = Z at h4 ⊢
  omega

/-- The arithmetic of `Cx.zXm_le`, on variables (`j = 15`, `c₃ = 0`). -/
theorem zXm_core {S P H Y K C1 C2 : Nat} (hP : S + 1 ≤ P) (hY : P * H = Y) (hH : 1 ≤ H) (hK : K ≤ Y)
    (hC2 : C2 ≤ 4 * H) (hC1 : C1 ≤ 16 * Y) :
    (S + 1) * (P * (2 * H) + 1 * (2 * C2) + S * (2 * 2 ^ 0) + (K * (15 + 2) + 2)) + 2 * C1 + 1 ≤ (S + 2) * (Y * 32) := by
  have hPY : P ≤ Y := by rw [← hY]; exact Nat.le_mul_of_pos_right _ hH
  have hP1 : 1 ≤ P := by omega
  have hHY : H ≤ Y := by rw [← hY]; exact Nat.le_mul_of_pos_left _ hP1
  have e1 : P * (2 * H) = 2 * Y := by rw [← hY]; iring
  have hW : P * (2 * H) + 1 * (2 * C2) + S * (2 * 2 ^ 0) + (K * (15 + 2) + 2) ≤ 31 * Y := by rw [e1]; omega
  have h1 := Nat.mul_le_mul_left (S + 1) hW
  have e2 : (S + 1) * (31 * Y) = 31 * ((S + 1) * Y) := by iring
  have e4 : (S + 2) * (Y * 32) = 32 * ((S + 1) * Y) + 32 * Y := by iring
  have hZ : Y ≤ (S + 1) * Y := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [e4]; rw [e2] at h1
  generalize (S + 1) * Y = Z at h1 hZ ⊢
  generalize (S + 1) * (P * (2 * H) + 1 * (2 * C2) + S * (2 * 2 ^ 0) + (K * (15 + 2) + 2)) = V at h1 ⊢
  omega

/-- **`X_m + 1 ≤ (T+8)·2^{a + c_h + 5}`** at the middle samples (W678b). -/
theorem zXm_le (T : Nat) : zXm T + 1 ≤ (T + 8) * 2 ^ (zma T + zmch T + 5) := by
  have hN := zma_hN T
  have hE : emK (T + 6) 0 < 2 ^ zEm T := Nat.lt_log2_self
  have ha : 8 * zEm T ≤ 31 * zma T := by unfold zma; omega
  have hc : zma T ≤ 8 * zmch T := by unfold zmch; omega
  have hd : 11 * zma T ≤ 4 * zmd T + 3 := by unfold zmd; omega
  have hE3 : zEm T ≤ zmd T + (zma T + zmch T) := by omega
  have hc2 : zmc2 T ≤ zmch T + 2 := by unfold zmc2 zmch; omega
  have hc1 : zmc1 T ≤ zma T + zmch T + 4 := by unfold zmc1 zmch; omega
  have hY : 2 ^ zma T * 2 ^ zmch T = 2 ^ (zma T + zmch T) := (Nat.pow_add _ _ _).symm
  have hK : zmK T ≤ 2 ^ (zma T + zmch T) := by
    have h1 : emK (T + 6) 0 < 2 ^ (zma T + zmch T) * 2 ^ zmd T := by
      have h2 : 2 ^ zEm T ≤ 2 ^ (zmd T + (zma T + zmch T)) := Nat.pow_le_pow_right (by decide) hE3
      have e : 2 ^ (zma T + zmch T) * 2 ^ zmd T = 2 ^ (zmd T + (zma T + zmch T)) := by
        rw [← Nat.pow_add]; congr 1; omega
      omega
    have h3 := (Nat.div_lt_iff_lt_mul Nat.one_le_two_pow).2 h1
    show emK (T + 6) 0 / 2 ^ zmd T + 1 ≤ _
    omega
  have hC2 : 2 ^ zmc2 T ≤ 4 * 2 ^ zmch T := by
    rw [show 4 * 2 ^ zmch T = 2 ^ (zmch T + 2) by rw [Nat.pow_add 2 _ 2]; iring]
    exact Nat.pow_le_pow_right (by decide) hc2
  have hC1 : 2 ^ zmc1 T ≤ 16 * 2 ^ (zma T + zmch T) := by
    rw [show 16 * 2 ^ (zma T + zmch T) = 2 ^ (zma T + zmch T + 4) by rw [Nat.pow_add 2 _ 4]; iring]
    exact Nat.pow_le_pow_right (by decide) hc1
  have hP : T + 6 + 1 ≤ 2 ^ zma T := by omega
  have h := zXm_core (S := T + 6) hP hY Nat.one_le_two_pow hK hC2 hC1
  have e : 2 ^ (zma T + zmch T + 5) = 2 ^ (zma T + zmch T) * 32 := by rw [Nat.pow_add]
  rw [e]
  exact h

theorem lgX_core {A M Z P : Nat} (hX : A ≤ 2511440 * Z) (hZ : Z ≤ P) (hM : M + 1 ≤ P * 4194304) :
    A + M + 1 < P * 4194304 * 2 := by omega

theorem lg5 {T : Nat} (h : 8 ≤ T) : 5 ≤ lg2N (T + 8) := by
  have : 4 ≤ Nat.log2 (T + 8) := (Nat.le_log2 (by omega)).2 (by omega)
  show 5 ≤ Nat.log2 (T + 8) + 1; omega

theorem small_core {A Z : Nat} (hA : A ≤ 2511440 * 31 ^ 4) (hZ : Z + 1 ≤ 31 * 2 ^ 19) : A + Z + 1 < 2 ^ (41 + 1) := by
  have c : 2511440 * 31 ^ 4 + 31 * 2 ^ 19 < 2 ^ (41 + 1) := by decide
  omega

theorem lgX2_core {A M P : Nat} (hA : A < P) (hM : M + 1 ≤ P) : A + M + 1 < P * 2 := by omega

/-- **`lg X ≤ ⌊25L/8⌋ + 27`** (W683; `4L + 23` in W679, `≈ 6.07L + 16.7` before): `X₀ ≤ 2^{39}` for `T < 8`,
  `X_L + X_m + 1 < 2^{42}` for `8 ≤ T < 24`, and `X_L′ < 2^{3L + k + 9}`, `X_m + 1 ≤ 2^{L + a + c_h + 5}` beyond. -/
theorem lg_zXs (T : Nat) : lg2N (zXs T) ≤ 25 * lg2N (T + 8) / 8 + 27 := by
  have hL4 := lg_T8 T
  have hzE := zEm_le T
  have hL : T + 8 < 2 ^ lg2N (T + 8) := Nat.lt_log2_self
  rcases Nat.lt_or_ge T 8 with h8 | h8
  · have e : zXs T = zXs0 T := if_pos h8
    rw [e]
    have x := lg_zXs0 T
    have hl : lg2N (T + 8) ≤ 4 := lg_lt (k := 3) (by show T + 8 < 16; omega)
    have hza : 29 * za T ≤ 8 * zEm T + 28 := by unfold za; omega
    have hzc : 8 * zch T ≤ 13 * za T + 7 := by unfold zch; omega
    omega
  have hza : 31 * zma T ≤ 8 * zEm T + 30 := by unfold zma; omega
  have hzc : 8 * zmch T ≤ zma T + 7 := by unfold zmch; omega
  have hM := zXm_le T
  have l5 := lg5 h8
  rcases Nat.lt_or_ge T 24 with h24 | h24
  · have e : zXs T = XL T + zXm T + 1 := by
      show (if T < 8 then zXs0 T else if T < 24 then XL T + zXm T + 1 else XL2 T + zXm T + 1) = _
      rw [if_neg (by omega), if_pos h24]
    rw [e]
    clear e
    have hl : lg2N (T + 8) ≤ 5 := lg_lt (k := 4) (by show T + 8 < 32; omega)
    have h31 : (T + 8) ^ 4 ≤ 31 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have hMa : zXm T + 1 ≤ 31 * 2 ^ 19 := by
      have p : 2 ^ (zma T + zmch T + 5) ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans hM (Nat.mul_le_mul (by omega) p)
    have hX : XL T ≤ 2511440 * 31 ^ 4 := Nat.le_trans (XL_le T) (Nat.mul_le_mul_left _ h31)
    have hlt : XL T + zXm T + 1 < 2 ^ (41 + 1) := small_core hX hMa
    have := lg_lt hlt
    omega
  · have e : zXs T = XL2 T + zXm T + 1 := by
      show (if T < 8 then zXs0 T else if T < 24 then XL T + zXm T + 1 else XL2 T + zXm T + 1) = _
      rw [if_neg (by omega), if_neg (by omega)]
    rw [e]
    clear e
    have hP := Nat.one_le_two_pow (n := 25 * lg2N (T + 8) / 8 + 26)
    -- `X_L′ < 2^{25L/8 + 26}`
    have h3 : (T + 8) ^ 3 ≤ (2 ^ lg2N (T + 8)) ^ 3 := Nat.pow_le_pow_left (Nat.le_of_lt hL) 3
    have hXa : XL2 T < 2 ^ (25 * lg2N (T + 8) / 8 + 26) := by
      have e1 : (2 ^ lg2N (T + 8)) ^ 3 * 2 ^ kT8 T * 2 ^ 9 = 2 ^ (3 * lg2N (T + 8) + kT8 T + 9) := by
        rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]; iring_nf
      have p : 2 ^ (3 * lg2N (T + 8) + kT8 T + 9) ≤ 2 ^ (25 * lg2N (T + 8) / 8 + 26) :=
        Nat.pow_le_pow_right (by decide) (by unfold kT8; omega)
      have q : XL2 T ≤ 330 * ((2 ^ lg2N (T + 8)) ^ 3 * 2 ^ kT8 T) := by
        show 330 * (T + 8) ^ 3 * 2 ^ kT8 T ≤ _
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
      have hk1 := Nat.one_le_two_pow (n := kT8 T)
      have hp1 : 1 ≤ (2 ^ lg2N (T + 8)) ^ 3 := Nat.one_le_pow _ _ Nat.one_le_two_pow
      have hQ : 1 * 1 ≤ (2 ^ lg2N (T + 8)) ^ 3 * 2 ^ kT8 T := Nat.mul_le_mul hp1 hk1
      generalize (2 ^ lg2N (T + 8)) ^ 3 * 2 ^ kT8 T = Q at q e1 hQ
      omega
    have hMa : zXm T + 1 ≤ 2 ^ (25 * lg2N (T + 8) / 8 + 26) := by
      have p : 2 ^ lg2N (T + 8) * 2 ^ (zma T + zmch T + 5) ≤ 2 ^ (25 * lg2N (T + 8) / 8 + 26) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans hM (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hL)) p)
    have hlt : XL2 T + zXm T + 1 < 2 ^ (25 * lg2N (T + 8) / 8 + 26 + 1) := by
      rw [Nat.pow_succ]; exact lgX2_core hXa hMa
    exact lg_lt hlt

theorem le24_5 {T : Nat} (h : 24 ≤ T) : 5 ≤ T := by omega

theorem lg6 {T : Nat} (h : 24 ≤ T) : 6 ≤ lg2N (T + 8) := by
  have : 5 ≤ Nat.log2 (T + 8) := (Nat.le_log2 (by omega)).2 (by omega)
  show 6 ≤ Nat.log2 (T + 8) + 1; omega

/-- **`lg X ≤ ⌊25L/8⌋ + 11`** for `T ≥ 24` (W684): `X_L′ < 2^{3L+k+9}`, `X_m + 1 ≤ 2^{L+a+c_h+5}`, both `≤ 2^{⌊25L/8⌋+10}`. -/
theorem lg_zXs24 {T : Nat} (h24 : 24 ≤ T) : lg2N (zXs T) ≤ 25 * lg2N (T + 8) / 8 + 11 := by
  have hL6 := lg6 h24
  have hzE := zEm_le T
  have hL : T + 8 < 2 ^ lg2N (T + 8) := Nat.lt_log2_self
  have hza : 31 * zma T ≤ 8 * zEm T + 30 := by unfold zma; omega
  have hzc : 8 * zmch T ≤ zma T + 7 := by unfold zmch; omega
  have hM := zXm_le T
  have e : zXs T = XL2 T + zXm T + 1 := by
    show (if T < 8 then zXs0 T else if T < 24 then XL T + zXm T + 1 else XL2 T + zXm T + 1) = _
    rw [if_neg (by omega), if_neg (by omega)]
  rw [e]
  clear e
  have hP := Nat.one_le_two_pow (n := 25 * lg2N (T + 8) / 8 + 10)
  have h3 : (T + 8) ^ 3 ≤ (2 ^ lg2N (T + 8)) ^ 3 := Nat.pow_le_pow_left (Nat.le_of_lt hL) 3
  have hXa : XL2 T < 2 ^ (25 * lg2N (T + 8) / 8 + 10) := by
    have e1 : (2 ^ lg2N (T + 8)) ^ 3 * 2 ^ kT8 T * 2 ^ 9 = 2 ^ (3 * lg2N (T + 8) + kT8 T + 9) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]; iring_nf
    have p : 2 ^ (3 * lg2N (T + 8) + kT8 T + 9) ≤ 2 ^ (25 * lg2N (T + 8) / 8 + 10) :=
      Nat.pow_le_pow_right (by decide) (by unfold kT8; omega)
    have q : XL2 T ≤ 330 * ((2 ^ lg2N (T + 8)) ^ 3 * 2 ^ kT8 T) := by
      show 330 * (T + 8) ^ 3 * 2 ^ kT8 T ≤ _
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
    have hk1 := Nat.one_le_two_pow (n := kT8 T)
    have hp1 : 1 ≤ (2 ^ lg2N (T + 8)) ^ 3 := Nat.one_le_pow _ _ Nat.one_le_two_pow
    have hQ : 1 * 1 ≤ (2 ^ lg2N (T + 8)) ^ 3 * 2 ^ kT8 T := Nat.mul_le_mul hp1 hk1
    generalize (2 ^ lg2N (T + 8)) ^ 3 * 2 ^ kT8 T = Q at q e1 hQ
    omega
  have hex : lg2N (T + 8) + zma T + zmch T + 5 ≤ 25 * lg2N (T + 8) / 8 + 10 := by
    rcases Nat.lt_or_ge (lg2N (T + 8)) 8 with hs | hs
    · have h67 : lg2N (T + 8) = 6 ∨ lg2N (T + 8) = 7 := by omega
      rcases h67 with h | h
      · rw [h] at hzE ⊢
        have : zma T ≤ 14 := by omega
        have : zmch T ≤ 2 := by omega
        omega
      · rw [h] at hzE ⊢
        have : zma T ≤ 16 := by omega
        have : zmch T ≤ 2 := by omega
        omega
    · omega
  have hMa : zXm T + 1 ≤ 2 ^ (25 * lg2N (T + 8) / 8 + 10) := by
    have p : 2 ^ lg2N (T + 8) * 2 ^ (zma T + zmch T + 5) ≤ 2 ^ (25 * lg2N (T + 8) / 8 + 10) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans hM (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hL)) p)
  have hlt : XL2 T + zXm T + 1 < 2 ^ (25 * lg2N (T + 8) / 8 + 10 + 1) := by
    rw [Nat.pow_succ]; exact lgX2_core hXa hMa
  exact lg_lt hlt

/-- `D + 3 = 211200 m + 880 lg C + 5` (`Cx.bp_len` with `E₁ = 6`). -/
theorem bpD3_eq (z S : Nat) : bpD z S + 3 = 211200 * bpm z S + (880 * lg2N (bpC z S) + 5) := by
  rw [bp_len]
  show (8 * E1 + 7) * 16 * (80 * blen E1) * bpm z S + ((8 * E1 + 7) * 16 * blen (bpC z S) + 5) =
    211200 * bpm z S + (880 * blen (bpC z S) + 5)
  generalize blen (bpC z S) = b
  generalize bpm z S = m
  have hE : E1 = 6 := by decide
  have hb : blen 6 = 3 := by decide
  rw [hE, hb]

/-- The arithmetic of `Cx.zmS_le`, on variables. -/
theorem zmS_core {D m C c q L l : Nat} (hD : D + 3 = 211200 * m + (880 * C + 5)) (hm : m ≤ 2 * L + 2 * q + 154)
    (hC : C ≤ 100000000000 * L + 1000000 * c + 10000000) (hc : c < 2 ^ q) (hL : L < 2 ^ l) :
    D + 4 < 2 ^ (46 + l + q + 1) := by
  have hq := lt_two_pow_J q
  have hX : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hY : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hP : 2 ^ (46 + l + q + 1) = 2 ^ 47 * (2 ^ l * 2 ^ q) := by
    rw [show 46 + l + q + 1 = 47 + l + q by omega, Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
  have hXP : 2 ^ l ≤ 2 ^ l * 2 ^ q := Nat.le_mul_of_pos_right _ hY
  have hYP : 2 ^ q ≤ 2 ^ l * 2 ^ q := Nat.le_mul_of_pos_left _ hX
  rw [hP, show (2 : Nat) ^ 47 = 140737488355328 by decide]
  generalize 2 ^ l * 2 ^ q = P at hXP hYP
  generalize 2 ^ l = X at hX hL hXP
  generalize 2 ^ q = Y at hY hc hq hYP
  omega

/-- **The sample count is `m ≤ 48 + lg lg(T + 8) + lg lg c`** (W668; the budget's `m` is `≤ 2L + 2 lg lg c + 154`). -/
theorem zmS_le (T : Nat) : zmS T ≤ 48 + lg2N (lg2N (T + 8)) + lg2N (lg2N (bpA_polyB (zK 7)).c) := by
  have hb := zmS_core (bpD3_eq (zF T) (T + 6)) (bpm_F2 T) (lgC_F T) (lt_lg2N (lg2N (bpA_polyB (zK 7)).c))
    (lt_lg2N (lg2N (T + 8)))
  have h := blen_le_lt2 hb
  show blen (bpD (zF T) (T + 6) + 4) ≤ _
  omega

theorem two_mul_le_pow2 : ∀ k : Nat, 2 * k ≤ 2 ^ k
  | 0 => by decide
  | k + 1 => by
    rw [Nat.pow_succ]; have := two_mul_le_pow2 k; have := Nat.one_le_two_pow (n := k); omega

/-- `2 lg n ≤ n + 2`. -/
theorem lg2_half (n : Nat) : 2 * lg2N n ≤ n + 2 := by
  show 2 * (Nat.log2 n + 1) ≤ n + 2
  by_cases h : n = 0
  · subst h; decide
  · have h1 := Nat.log2_self_le h
    have h2 := two_mul_le_pow2 (Nat.log2 n)
    omega

theorem zKlo_eq (T : Nat) : zKlo T = 16 * (7 * ((2 * 1 + zL1 T + 19) / 20) + 2) + 2 * zB0 T + 11 +
    lg2N (T + 1 + 2 + 1) := rfl

/-- `B ≤ 14 + 2 lg X` (W667 budget). -/
theorem zB0_le (T : Nat) : zB0 T ≤ 14 + 2 * lg2N (zXs T) := by
  show 10 * (lg2N (8 * (2 * zK 7 + 2) * (2 * zK 7 + 2) * (zXs T * zXs T)) / 13) +
    lg2N (8 * (2 * zK 7 + 2) * (2 * zK 7 + 2) * (zXs T * zXs T)) % 13 - 1 ≤ _
  have h1 := lg2N_mul (8 * (2 * zK 7 + 2) * (2 * zK 7 + 2)) (zXs T * zXs T)
  have h2 := lg2N_mul (zXs T) (zXs T)
  have c : lg2N (8 * (2 * zK 7 + 2) * (2 * zK 7 + 2)) ≤ 14 := lg_lt (k := 13) (by decide)
  generalize lg2N (8 * (2 * zK 7 + 2) * (2 * zK 7 + 2) * (zXs T * zXs T)) = b at *
  omega

theorem zL1_le (T : Nat) : zL1 T ≤ 16 + 2 * lg2N (zXs T) + (13 * zB0 T + 7) / 8 := by
  show lg2N (16 * ((2 * zK 7 + 2) * (2 * zK 7 + 2)) * (zXs T * zXs T) * 2 ^ ((13 * zB0 T + 7) / 8)) ≤ _
  have h1 := lg2N_mul (16 * ((2 * zK 7 + 2) * (2 * zK 7 + 2)) * (zXs T * zXs T)) (2 ^ ((13 * zB0 T + 7) / 8))
  have h2 := lg2N_mul (16 * ((2 * zK 7 + 2) * (2 * zK 7 + 2))) (zXs T * zXs T)
  have h4 := lg2N_mul (zXs T) (zXs T)
  have h6 : lg2N (2 ^ ((13 * zB0 T + 7) / 8)) ≤ (13 * zB0 T + 7) / 8 + 1 := lg_lt (lt_pow2_succ _)
  have c : lg2N (16 * ((2 * zK 7 + 2) * (2 * zK 7 + 2))) ≤ 15 := lg_lt (k := 14) (by decide)
  omega

/-- `20k ≤ 21L + 181 ⇒ 112k ≤ 118L + 1006` for small `L`, case by case (`omega` lacks the dark shadow). -/
theorem hk_small : ∀ L k : Nat, 4 ≤ L → L < 19 → 20 * k ≤ 21 * L + 181 → 112 * k ≤ 118 * L + 1006
  | 0, k, h0, _, h => by omega
  | 1, k, h0, _, h => by omega
  | 2, k, h0, _, h => by omega
  | 3, k, h0, _, h => by omega
  | 4, k, h0, _, h => by omega
  | 5, k, h0, _, h => by omega
  | 6, k, h0, _, h => by omega
  | 7, k, h0, _, h => by omega
  | 8, k, h0, _, h => by omega
  | 9, k, h0, _, h => by omega
  | 10, k, h0, _, h => by omega
  | 11, k, h0, _, h => by omega
  | 12, k, h0, _, h => by omega
  | 13, k, h0, _, h => by omega
  | 14, k, h0, _, h => by omega
  | 15, k, h0, _, h => by omega
  | 16, k, h0, _, h => by omega
  | 17, k, h0, _, h => by omega
  | 18, k, h0, _, h => by omega
  | L + 19, _, _, hL, _ => by omega

/-- The arithmetic of `Cx.zKJ_spec` for `4 ≤ L ≤ 14`, case by case (`omega` lacks the dark shadow). -/
theorem kj_small : ∀ L xx BB LL k u l : Nat, 4 ≤ L → L < 15 → xx ≤ 25 * L / 8 + 27 → BB ≤ 14 + 2 * xx →
    LL ≤ 16 + 2 * xx + (13 * BB + 7) / 8 → 20 * k ≤ 2 * 1 + LL + 19 → u ≤ 14 * L + 22 → l ≤ L →
    u + 2 * BB + (16 * (7 * k + 2) + 2 * BB + 11 + l) ≤ 135 * L + 1425
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 1, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 2, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 3, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 4, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 92 := by omega
    have b : LL ≤ 244 := by omega
    have c : k ≤ 13 := by omega
    omega
  | 5, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 98 := by omega
    have b : LL ≤ 260 := by omega
    have c : k ≤ 14 := by omega
    omega
  | 6, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 104 := by omega
    have b : LL ≤ 275 := by omega
    have c : k ≤ 14 := by omega
    omega
  | 7, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 110 := by omega
    have b : LL ≤ 291 := by omega
    have c : k ≤ 15 := by omega
    omega
  | 8, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 118 := by omega
    have b : LL ≤ 312 := by omega
    have c : k ≤ 16 := by omega
    omega
  | 9, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 124 := by omega
    have b : LL ≤ 328 := by omega
    have c : k ≤ 17 := by omega
    omega
  | 10, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 130 := by omega
    have b : LL ≤ 344 := by omega
    have c : k ≤ 18 := by omega
    omega
  | 11, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 136 := by omega
    have b : LL ≤ 359 := by omega
    have c : k ≤ 19 := by omega
    omega
  | 12, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 142 := by omega
    have b : LL ≤ 375 := by omega
    have c : k ≤ 19 := by omega
    omega
  | 13, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 148 := by omega
    have b : LL ≤ 391 := by omega
    have c : k ≤ 20 := by omega
    omega
  | 14, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 154 := by omega
    have b : LL ≤ 407 := by omega
    have c : k ≤ 21 := by omega
    omega
  | L + 15, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by omega

/-- **`lg zUB² + 2B + K_lo ≤ K₁ L + K₀`** with **`K₁ = 135`, `K₀ = 1425`** (W683: `lg X ≤ ⌊25L/8⌋ + 27` by the Stirling
  ratio, `Cx.lg_zXs`; W679 had `K₁ = 165`, `K₀ = 1311` with `lg X ≤ 4L + 23`; W672 had `K₁ = 242`, `K₀ = 1084`, the
  affine form; folded, `K_J = 513`, W671; W670 had `598`, W669 had `837`, W668 had `1060 + 5 lg lg c`, W667
  `1553 + 9 lg lg c`, W666 `6135 + 15 lg lg c`, W665 `8242`, W664 `17866 + 20 lg lg c`). -/
theorem zKJ_spec (T : Nat) : lg2N (zUB T * zUB T) + 2 * zB0 T + zKlo T ≤ 135 * lg2N (T + 8) + 1425 := by
  have hU := lg_zUB7 T
  have x := lg_zXs T
  have hB := zB0_le T
  have hL1 := zL1_le T
  have l4 : lg2N (T + 1 + 2 + 1) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have hL := lg_T8 T
  rw [zKlo_eq]
  generalize lg2N (zUB T * zUB T) = u at *
  generalize zL1 T = LL at *
  generalize zB0 T = BB at *
  generalize lg2N (zXs T) = xx at *
  generalize lg2N (T + 1 + 2 + 1) = l4' at *
  generalize lg2N (T + 8) = L at *
  have hk : 20 * ((2 * 1 + LL + 19) / 20) ≤ 2 * 1 + LL + 19 := Nat.mul_div_le _ _
  generalize (2 * 1 + LL + 19) / 20 = k at hk ⊢
  rcases Nat.lt_or_ge L 15 with hs | hs
  · exact kj_small L xx BB LL k u l4' hL hs x hB hL1 hk hU l4
  · omega

/-- The arithmetic of `Cx.zKJ_spec24` for `6 ≤ L ≤ 20`, case by case. -/
theorem kj_small24 : ∀ L xx BB LL k u l : Nat, 6 ≤ L → L < 21 → xx ≤ 25 * L / 8 + 11 → BB ≤ 14 + 2 * xx →
    LL ≤ 16 + 2 * xx + (13 * BB + 7) / 8 → 20 * k ≤ 2 * 1 + LL + 19 → u ≤ 14 * L + 22 → l ≤ L →
    u + 2 * BB + (16 * (7 * k + 2) + 2 * BB + 11 + l) ≤ 133 * L + 849
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 1, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 2, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 3, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 4, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 5, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 6, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 72 := by omega
    have b : LL ≤ 191 := by omega
    have c : k ≤ 10 := by omega
    omega
  | 7, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 78 := by omega
    have b : LL ≤ 207 := by omega
    have c : k ≤ 11 := by omega
    omega
  | 8, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 86 := by omega
    have b : LL ≤ 228 := by omega
    have c : k ≤ 12 := by omega
    omega
  | 9, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 92 := by omega
    have b : LL ≤ 244 := by omega
    have c : k ≤ 13 := by omega
    omega
  | 10, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 98 := by omega
    have b : LL ≤ 260 := by omega
    have c : k ≤ 14 := by omega
    omega
  | 11, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 104 := by omega
    have b : LL ≤ 275 := by omega
    have c : k ≤ 14 := by omega
    omega
  | 12, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 110 := by omega
    have b : LL ≤ 291 := by omega
    have c : k ≤ 15 := by omega
    omega
  | 13, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 116 := by omega
    have b : LL ≤ 307 := by omega
    have c : k ≤ 16 := by omega
    omega
  | 14, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 122 := by omega
    have b : LL ≤ 323 := by omega
    have c : k ≤ 17 := by omega
    omega
  | 15, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 128 := by omega
    have b : LL ≤ 338 := by omega
    have c : k ≤ 17 := by omega
    omega
  | 16, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 136 := by omega
    have b : LL ≤ 359 := by omega
    have c : k ≤ 19 := by omega
    omega
  | 17, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 142 := by omega
    have b : LL ≤ 375 := by omega
    have c : k ≤ 19 := by omega
    omega
  | 18, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 148 := by omega
    have b : LL ≤ 391 := by omega
    have c : k ≤ 20 := by omega
    omega
  | 19, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 154 := by omega
    have b : LL ≤ 407 := by omega
    have c : k ≤ 21 := by omega
    omega
  | 20, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 160 := by omega
    have b : LL ≤ 422 := by omega
    have c : k ≤ 22 := by omega
    omega
  | L + 21, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by omega

/-- **`lg zUB² + 2B + K_lo ≤ 133L + 849` for `T ≥ 24`** (W684: the heights Turing's certificate uses; `lg X ≤ ⌊25L/8⌋ + 11`
  there, `Cx.lg_zXs24`, where all heights cost `+27`, `Cx.zKJ_spec`). -/
theorem zKJ_spec24 {T : Nat} (h24 : 24 ≤ T) :
    lg2N (zUB T * zUB T) + 2 * zB0 T + zKlo T ≤ 133 * lg2N (T + 8) + 849 := by
  have hU := lg_zUB7 T
  have x := lg_zXs24 h24
  have hB := zB0_le T
  have hL1 := zL1_le T
  have l4 : lg2N (T + 1 + 2 + 1) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have hL := lg6 h24
  rw [zKlo_eq]
  generalize lg2N (zUB T * zUB T) = u at *
  generalize zL1 T = LL at *
  generalize zB0 T = BB at *
  generalize lg2N (zXs T) = xx at *
  generalize lg2N (T + 1 + 2 + 1) = l4' at *
  generalize lg2N (T + 8) = L at *
  have hk : 20 * ((2 * 1 + LL + 19) / 20) ≤ 2 * 1 + LL + 19 := Nat.mul_div_le _ _
  generalize (2 * 1 + LL + 19) / 20 = k at hk ⊢
  rcases Nat.lt_or_ge L 21 with hs | hs
  · exact kj_small24 L xx BB LL k u l4' hL hs x hB hL1 hk hU l4
  · omega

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
theorem logint_fin {I : R} {u B Klo W : Nat}
    (hlo : R.Le (-R.ofQ (mq (2 * B)) + -(R.ofQ (mq Klo) * R.ofQ (s17 + -invSucc 1))) I)
    (hhi : R.Le I (R.ofQ (mq u) * (R.ofQ s17 + -R.ofQ (invSucc 1)))) (hK : u + 2 * B + Klo ≤ W) :
    R.Le (R.abs I) (R.ofQ (mq W * Q.abs (s17 - invSucc 1))) := by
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
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; iring))
      (R.ofQ_le ?_))
    refine Q.le_of_le_of_eqv ?_ (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm ed))
    unfold Q.Le s17 invSucc mq ofInt; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast; omega

/-- W687: `13B ≤ 10(14 + 2 lg X) + 23` (`B + 1 = 10⌊b/13⌋ + (b mod 13)`, `b ≤ 14 + 2 lg X`). -/
theorem zB0_le13 (T : Nat) : 13 * zB0 T ≤ 10 * (14 + 2 * lg2N (zXs T)) + 23 := by
  show 13 * (10 * (lg2N (8 * (2 * zK 7 + 2) * (2 * zK 7 + 2) * (zXs T * zXs T)) / 13) +
    lg2N (8 * (2 * zK 7 + 2) * (2 * zK 7 + 2) * (zXs T * zXs T)) % 13 - 1) ≤ _
  have h1 := lg2N_mul (8 * (2 * zK 7 + 2) * (2 * zK 7 + 2)) (zXs T * zXs T)
  have h2 := lg2N_mul (zXs T) (zXs T)
  have c : lg2N (8 * (2 * zK 7 + 2) * (2 * zK 7 + 2)) ≤ 14 := lg_lt (k := 13) (by decide)
  generalize lg2N (8 * (2 * zK 7 + 2) * (2 * zK 7 + 2) * (zXs T * zXs T)) = b at *
  omega

/-- The arithmetic of `Cx.zKJ_spec115` for `6 ≤ L ≤ 28`, case by case (W687). -/
theorem kj_small115 : ∀ L xx BB LL k u l : Nat, 6 ≤ L → L < 29 → xx ≤ 25 * L / 8 + 11 → 13 * BB ≤ 10 * (14 + 2 * xx) + 23 →
    LL ≤ 16 + 2 * xx + (13 * BB + 7) / 8 → 20 * k ≤ 2 * 1 + LL + 19 → u ≤ 14 * L + 22 → l ≤ L →
    u + 2 * BB + (16 * (7 * k + 2) + 2 * BB + 11 + l) ≤ 115 * L + 729
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 1, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 2, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 3, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 4, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 5, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 6, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 57 := by omega
    have b : LL ≤ 167 := by omega
    have c : k ≤ 9 := by omega
    omega
  | 7, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 61 := by omega
    have b : LL ≤ 180 := by omega
    have c : k ≤ 10 := by omega
    omega
  | 8, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 67 := by omega
    have b : LL ≤ 197 := by omega
    have c : k ≤ 10 := by omega
    omega
  | 9, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 72 := by omega
    have b : LL ≤ 211 := by omega
    have c : k ≤ 11 := by omega
    omega
  | 10, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 77 := by omega
    have b : LL ≤ 226 := by omega
    have c : k ≤ 12 := by omega
    omega
  | 11, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 81 := by omega
    have b : LL ≤ 238 := by omega
    have c : k ≤ 12 := by omega
    omega
  | 12, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 86 := by omega
    have b : LL ≤ 252 := by omega
    have c : k ≤ 13 := by omega
    omega
  | 13, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 91 := by omega
    have b : LL ≤ 266 := by omega
    have c : k ≤ 14 := by omega
    omega
  | 14, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 95 := by omega
    have b : LL ≤ 279 := by omega
    have c : k ≤ 15 := by omega
    omega
  | 15, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 100 := by omega
    have b : LL ≤ 293 := by omega
    have c : k ≤ 15 := by omega
    omega
  | 16, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 106 := by omega
    have b : LL ≤ 311 := by omega
    have c : k ≤ 16 := by omega
    omega
  | 17, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 111 := by omega
    have b : LL ≤ 325 := by omega
    have c : k ≤ 17 := by omega
    omega
  | 18, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 115 := by omega
    have b : LL ≤ 337 := by omega
    have c : k ≤ 17 := by omega
    omega
  | 19, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 120 := by omega
    have b : LL ≤ 351 := by omega
    have c : k ≤ 18 := by omega
    omega
  | 20, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 124 := by omega
    have b : LL ≤ 364 := by omega
    have c : k ≤ 19 := by omega
    omega
  | 21, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 129 := by omega
    have b : LL ≤ 378 := by omega
    have c : k ≤ 19 := by omega
    omega
  | 22, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 134 := by omega
    have b : LL ≤ 392 := by omega
    have c : k ≤ 20 := by omega
    omega
  | 23, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 138 := by omega
    have b : LL ≤ 405 := by omega
    have c : k ≤ 21 := by omega
    omega
  | 24, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 144 := by omega
    have b : LL ≤ 422 := by omega
    have c : k ≤ 22 := by omega
    omega
  | 25, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 149 := by omega
    have b : LL ≤ 437 := by omega
    have c : k ≤ 22 := by omega
    omega
  | 26, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 154 := by omega
    have b : LL ≤ 451 := by omega
    have c : k ≤ 23 := by omega
    omega
  | 27, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 158 := by omega
    have b : LL ≤ 463 := by omega
    have c : k ≤ 24 := by omega
    omega
  | 28, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 163 := by omega
    have b : LL ≤ 477 := by omega
    have c : k ≤ 24 := by omega
    omega
  | L + 29, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by omega

/-- **`lg zUB² + 2B + K_lo ≤ 115L + 729` for `T ≥ 24`** (W687: the Jensen count at 13 bits per 10 roots,
  `Cx.zB0_le13`; was `133L + 849`, `Cx.zKJ_spec24`). -/
theorem zKJ_spec115 {T : Nat} (h24 : 24 ≤ T) :
    lg2N (zUB T * zUB T) + 2 * zB0 T + zKlo T ≤ 115 * lg2N (T + 8) + 729 := by
  have hU := lg_zUB7 T
  have x := lg_zXs24 h24
  have hB := zB0_le13 T
  have hL1 := zL1_le T
  have l4 : lg2N (T + 1 + 2 + 1) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have hL := lg6 h24
  rw [zKlo_eq]
  generalize lg2N (zUB T * zUB T) = u at *
  generalize zL1 T = LL at *
  generalize zB0 T = BB at *
  generalize lg2N (zXs T) = xx at *
  generalize lg2N (T + 1 + 2 + 1) = l4' at *
  generalize lg2N (T + 8) = L at *
  have hk : 20 * ((2 * 1 + LL + 19) / 20) ≤ 2 * 1 + LL + 19 := Nat.mul_div_le _ _
  generalize (2 * 1 + LL + 19) / 20 = k at hk ⊢
  rcases Nat.lt_or_ge L 29 with hs | hs
  · exact kj_small115 L xx BB LL k u l4' hL hs x hB hL1 hk hU l4
  · omega

/-! ## W689: the constants with Blaschke factors -/

theorem zKloB_eq (T : Nat) : zKloB T = 16 * (7 * ((2 * 1 + zL1B T + 19) / 20) + 2) + 2 * zB0 T + 11 +
    lg2N (T + 1 + 2 + 1) := rfl

/-- `L₁ ≤ 16 + 2 lg X` with Blaschke factors (`Cx.zL1B`). -/
theorem zL1B_le (T : Nat) : zL1B T ≤ 16 + 2 * lg2N (zXs T) := by
  show lg2N (16 * ((2 * zK 7 + 2) * (2 * zK 7 + 2)) * (zXs T * zXs T)) ≤ _
  have h2 := lg2N_mul (16 * ((2 * zK 7 + 2) * (2 * zK 7 + 2))) (zXs T * zXs T)
  have h4 := lg2N_mul (zXs T) (zXs T)
  have c : lg2N (16 * ((2 * zK 7 + 2) * (2 * zK 7 + 2))) ≤ 15 := lg_lt (k := 14) (by decide)
  omega

/-- The arithmetic of `Cx.zKJ_specB` for `6 ≤ L ≤ 11`, case by case (W689). -/
theorem kj_smallB : ∀ L xx BB LL k u l : Nat, 6 ≤ L → L < 12 → xx ≤ 25 * L / 8 + 11 → 13 * BB ≤ 10 * (14 + 2 * xx) + 23 →
    LL ≤ 16 + 2 * xx → 20 * k ≤ 2 * 1 + LL + 19 → u ≤ 14 * L + 22 → l ≤ L →
    u + 2 * BB + (16 * (7 * k + 2) + 2 * BB + 11 + l) ≤ 75 * L + 449
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 1, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 2, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 3, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 4, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 5, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by omega
  | 6, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 57 := by omega
    have b : LL ≤ 74 := by omega
    have c : k ≤ 4 := by omega
    omega
  | 7, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 61 := by omega
    have b : LL ≤ 80 := by omega
    have c : k ≤ 5 := by omega
    omega
  | 8, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 67 := by omega
    have b : LL ≤ 88 := by omega
    have c : k ≤ 5 := by omega
    omega
  | 9, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 72 := by omega
    have b : LL ≤ 94 := by omega
    have c : k ≤ 5 := by omega
    omega
  | 10, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 77 := by omega
    have b : LL ≤ 100 := by omega
    have c : k ≤ 6 := by omega
    omega
  | 11, xx, BB, LL, k, u, l, _, _, h1, h2, h3, h4, h5, h6 => by
    have a : BB ≤ 81 := by omega
    have b : LL ≤ 106 := by omega
    have c : k ≤ 6 := by omega
    omega
  | L + 12, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by omega

/-- **`lg zUB² + 2B + K_lo ≤ 75L + 449` for `T ≥ 24`** (W689: Blaschke factors for the near roots, `Cx.zL1B`;
  was `115L + 729`, `Cx.zKJ_spec115`). -/
theorem zKJ_specB {T : Nat} (h24 : 24 ≤ T) :
    lg2N (zUB T * zUB T) + 2 * zB0 T + zKloB T ≤ 75 * lg2N (T + 8) + 449 := by
  have hU := lg_zUB7 T
  have x := lg_zXs24 h24
  have hB := zB0_le13 T
  have hL1 := zL1B_le T
  have l4 : lg2N (T + 1 + 2 + 1) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have hL := lg6 h24
  rw [zKloB_eq]
  generalize lg2N (zUB T * zUB T) = u at *
  generalize zL1B T = LL at *
  generalize zB0 T = BB at *
  generalize lg2N (zXs T) = xx at *
  generalize lg2N (T + 1 + 2 + 1) = l4' at *
  generalize lg2N (T + 8) = L at *
  have hk : 20 * ((2 * 1 + LL + 19) / 20) ≤ 2 * 1 + LL + 19 := Nat.mul_div_le _ _
  generalize (2 * 1 + LL + 19) / 20 = k at hk ⊢
  rcases Nat.lt_or_ge L 12 with hs | hs
  · exact kj_smallB L xx BB LL k u l4' hL hs x hB hL1 hk hU l4
  · omega

/-- **`zeta_logint_logJ` at a chosen line** (W685): for any line `iy ≤ zKc T` on which `|ζ| ≥ 1/(zLB T + 1)` along
  `σ ∈ [½, 17/10]` (a hypothesis the caller certifies numerically), `|∫ log|ζ|| ≤ (75 lg(T + 8) + 449)(17/10 − ½)`,
  with the constants explicit (W689; `115`, `729` in W687, `133`, `849` in W685). -/
theorem zeta_logint_at {T : Nat} (hT : 24 ≤ T) {iy : Nat} (hiy : iy ≤ zKc T)
    (hl : ∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy) x))) :
    (∀ M, ∃ ω, R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T)) M ω) ∧
    ∀ {M : Nat} (hM1 : Q.Le (Q.abs (invSucc 1)) (mq M)) (hM2 : Q.Le (Q.abs s17) (mq M)) {ω : Nat → Nat}
      (hU : R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T)) M ω),
      R.Le (R.abs (R.integral hU hM1 hM2)) (R.ofQ (mq (75 * lg2N (T + 8) + 449) * Q.abs (s17 - invSucc 1))) :=
  ⟨fun M => ⟨_, logAbsU_ucOn hl (fun x => zseg_upper (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy) x)
      (zseg_uc (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) M⟩,
    fun {M} hM1 hM2 {ω} hU' => logint_fin (zeta_int_loB (le24_5 hT) hiy hl hM1 hM2 hU')
      (zeta_int_hi (le24_5 hT) hiy hl hM1 hM2 hU') (zKJ_specB hT)⟩

/-- **`|∫ log |ζ|| ≤ (K₁ lg(T + 8) + K₀) · 6/5` on the lines of `zC_line`**, for `T ≥ 24`, `K₁ = 133`, `K₀ = 849` (W684: only the heights Turing's certificate
  uses, `r.y₁ ≥ Z₀ = 48`, so the small-height fallbacks drop out, `Cx.zKJ_spec24`; W683 had `135`, `1425` for `T ≥ 5`, the
  Stirling ratio at the left samples; W679 had `K₁ = 165`, `K₀ = 1311`, the sample bound by the functional equation; W672 had `K₁ = 242`, `K₀ = 1084`, the affine form;
  folded into the slope through `lg(T+8) ≥ 4` this is `K_J = 513`, W671; W670 had `598`, W669 had `837`, W668 had `1060 + 5 lg lg c`, W667 had `1553 + 9 lg lg c`, W666 had `6135 + 15 lg lg c`, W665 `8242`, W664 `17866 + 20 lg lg c`, W663 `66774`, W662 `188866`, was
  `128 + 2e + 2 lg c ≈ 2.7·10⁶`): the statement of `Cx.zeta_logint_log` with the Jensen constant. -/
theorem zeta_logint_logJ : ∃ K1 K0 : Nat, ∀ (T : Nat) (hT : 24 ≤ T), ∃ iy, ∃ hiy : iy ≤ zKc T,
    (∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy) x))) ∧
    (∀ M, ∃ ω, R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T)) M ω) ∧
    ∀ {M : Nat} (hM1 : Q.Le (Q.abs (invSucc 1)) (mq M)) (hM2 : Q.Le (Q.abs s17) (mq M)) {ω : Nat → Nat}
      (hU : R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T)) M ω),
      R.Le (R.abs (R.integral hU hM1 hM2)) (R.ofQ (mq (K1 * lg2N (T + 8) + K0) * Q.abs (s17 - invSucc 1))) :=
  ⟨133, 849, fun T hT => by
    obtain ⟨iy, hiy, hl, hU, -⟩ := zeta_logint T (le24_5 hT)
    exact ⟨iy, hiy, hl, hU, fun {M} hM1 hM2 {ω} hU' => logint_fin (zeta_int_lo (le24_5 hT) hiy hl hM1 hM2 hU')
      (zeta_int_hi (le24_5 hT) hiy hl hM1 hM2 hU') (zKJ_spec24 hT)⟩⟩

end Cx

end TDLean.Constructive
