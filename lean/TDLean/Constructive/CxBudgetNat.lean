/-
  TDLean.Constructive.CxBudgetNat -- **the master parameter choice for the zeta budget**.

  Every parameter of `Cx.zeta_belowA` as an explicit function of `z` (standing for `z_K`, never evaluated)
  and the box size `S`, and each Nat hypothesis of the budget proved.
  * `Cx.gpoly_length`: the approximating polynomial has `D + 3` coefficients.
  * `X = (S+1)z_EB + 1`, `B + 1 = 5·blen(8G²X²)`, `L₁ = blen(16G²X²1200^B)`, `L₀ = m + L₁`,
    `A = 4·3^B·8G²(32E₁)^{2B}·32·E₁^{80(L₀+2)}` (so `e = 1/A`), `r₁ = blen C + 80·blen(E₁)·m`,
    `N₀ + 2 = 2^{16r₁}`, `D = (8E₁+7)·16r₁ + 2`, `w = blen(12·len·e_B)`, `K = 7w − 1`.
  * The loop `E → L₀ → m → len → D → N₀` is closed by `m = 2·blen(a + b) + 10`, since `len` and `14w` are at most
    `a·m + b` (`Cx.bp_lin`, from `Cx.log_pow`). Until W657 it was `m = a + b + 10` (`Cx.lin_pow`), about `7·10¹⁵`
    instead of about `120`; `A` carries `E₁^{80m}`, so that choice alone put `K_z` at `3·10¹⁸`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBudgetRest

namespace TDLean.Constructive

open Q

namespace Cx

theorem blen_pos (n : Nat) : 1 ≤ blen n := Nat.le_add_left 1 _

theorem blen_le (n : Nat) : blen n ≤ n + 1 := by
  show n.log2 + 1 ≤ n + 1
  refine Nat.succ_le_succ ?_
  by_cases h : n = 0
  · rw [h]; exact Nat.le_refl _
  · exact Nat.le_of_lt ((Nat.log2_lt h).mpr Nat.lt_two_pow_self)

theorem tpoly_length (c : Cx) (D : Nat) : ∀ N, (tpoly c D N).length = D + 1
  | 0 => tlist_length _ _
  | N + 1 => by
    show (padd (tpoly c D N) (tlist (tcoefN c (N + 1)) (D + 1))).length = D + 1
    rw [padd_length, tpoly_length c D N, tlist_length]; exact Nat.max_self _

theorem gpoly_length (c : Cx) (N0 D : Nat) : (gpoly c N0 D).length = D + 3 := by
  unfold gpoly
  simp only [padd_length, pmulLin_length, pscale_length, tlist_length, tpoly_length]
  have e1 : Nat.max (D + 1 + 1) (D + 1) = D + 1 + 1 := Nat.max_eq_left (Nat.le_succ _)
  have e2 : Nat.max (D + 1 + 1) (D + 1 + 1) = D + 1 + 1 := Nat.max_self _
  have e3 : Nat.max (D + 1 + 1) (D + 1 + 1 + 1) = D + 1 + 1 + 1 := Nat.max_eq_right (Nat.le_succ _)
  rw [e1, e2, e3]

/-! ### The parameters -/

def bpX (S : Nat) : Nat := (S + 1) * zEB S 0 15 S + 1
def bpb (z S : Nat) : Nat := blen (8 * (2 * z + 2) * (2 * z + 2) * (bpX S * bpX S))
def bpB (z S : Nat) : Nat := 5 * bpb z S - 1
def bpL1 (z S : Nat) : Nat := blen (16 * ((2 * z + 2) * (2 * z + 2)) * (bpX S * bpX S) * 1200 ^ bpB z S)
def bpA0 (z S : Nat) : Nat :=
  4 * 3 ^ bpB z S * (8 * (2 * z + 2) * (2 * z + 2)) * ((32 * (eN1 + 1)) ^ bpB z S * (32 * (eN1 + 1)) ^ bpB z S) * 32
def bpC (z S : Nat) : Nat :=
  (S + 1) * emK S 0 * 17 * 4 * bpA0 z S * E1 ^ (80 * (bpL1 z S + 2)) + 4 * bpA0 z S * E1 ^ (80 * (bpL1 z S + 2)) + S + 2
def bE : Nat := blen E1
def bpα : Nat := (8 * E1 + 7) * 16 * (80 * bE)
def bpβ (z S : Nat) : Nat := (8 * E1 + 7) * 16 * blen (bpC z S) + 5
def bpa : Nat := (168 * eB (9 + 1) + 1) * bpα
def bpb' (z S : Nat) : Nat := (168 * eB (9 + 1) + 1) * bpβ z S + 14
/-- The master parameter `m` (`2^m` exceeds the polynomial length and the Bernoulli count): logarithmic in
  `a + b` (W657). -/
def bpm (z S : Nat) : Nat := 2 * blen (bpa + bpb' z S) + 10
def bpL0 (z S : Nat) : Nat := bpm z S + bpL1 z S
/-- `A = 1/e`, the size of the lower bound. -/
def bpA (z S : Nat) : Nat :=
  4 * 3 ^ bpB z S * (8 * (2 * z + 2) * (2 * z + 2)) * ((32 * (eN1 + 1)) ^ bpB z S * (32 * (eN1 + 1)) ^ bpB z S) * 32 *
    (E1 ^ (40 * (bpL0 z S + 2)) * E1 ^ (40 * (bpL0 z S + 2)))
def bpr1 (z S : Nat) : Nat := blen (bpC z S) + 80 * bE * bpm z S
def bpr (z S : Nat) : Nat := 16 * bpr1 z S
def bpN0 (z S : Nat) : Nat := 2 ^ bpr z S - 2
def bpD (z S : Nat) : Nat := (8 * E1 + 7) * bpr z S + 2
def bpw (z S : Nat) : Nat := blen (3 * ((bpD z S + 3) * (4 * eB (9 + 1))))
def bpK (z S : Nat) : Nat := 7 * bpw z S - 1
def bpKη (z S : Nat) : Nat := 4 ^ (bpD z S + 3) * (4 * bpA z S) - 1
def bpk (z S : Nat) : Nat := 2 * (S + 1) * (4 * bpA z S) - 1

/-! ### The Nat hypotheses -/

theorem E1_pos : 0 < E1 := Nat.succ_pos _

theorem bpA0_pos (z S : Nat) : 0 < bpA0 z S := by
  unfold bpA0
  have h32 : 0 < 32 * (eN1 + 1) := by omega
  have hG : 0 < 8 * (2 * z + 2) * (2 * z + 2) := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hG)
    (Nat.mul_pos (Nat.pow_pos h32) (Nat.pow_pos h32))) (by decide)

private theorem bpA_eq_aux (z X Y P T : Nat) : 4 * T * (8 * (2 * z + 2) * (2 * z + 2)) * (P * P) * 32 * (X * Y) =
    4 * T * (8 * (2 * z + 2) * (2 * z + 2)) * (P * P) * 32 * X * Y := by iring

private theorem bp_hge_aux (z X P T : Nat) : 4 * T * (8 * (2 * z + 2) * (2 * z + 2)) * (P * P) * 32 * (X * X) =
    (8 * (2 * z + 2) * (2 * z + 2)) * (4 * T * (P * P) * 32 * (X * X)) := by iring

theorem bpA_eq (z S : Nat) : bpA z S = bpA0 z S * E1 ^ (80 * (bpL1 z S + 2)) * E1 ^ (80 * bpm z S) := by
  unfold bpA bpA0 bpL0
  generalize bpm z S = m; generalize bpL1 z S = L; generalize bpB z S = B
  generalize eN1 = e
  have hx : E1 ^ (40 * (m + L + 2)) * E1 ^ (40 * (m + L + 2)) = E1 ^ (80 * (L + 2)) * E1 ^ (80 * m) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [hx]
  generalize E1 ^ (80 * (L + 2)) = X; generalize E1 ^ (80 * m) = Y; generalize (32 * (e + 1)) ^ B = P
  generalize 3 ^ B = T
  exact bpA_eq_aux z X Y P T

theorem bpA_pos (z S : Nat) : 1 ≤ bpA z S := by
  rw [bpA_eq]; exact Nat.mul_pos (Nat.mul_pos (bpA0_pos z S) (Nat.pow_pos E1_pos)) (Nat.pow_pos E1_pos)

theorem bpA_succ (z S : Nat) : bpA z S - 1 + 1 = bpA z S := Nat.sub_add_cancel (bpA_pos z S)

theorem bpB_succ (z S : Nat) : bpB z S + 1 = 5 * bpb z S := by
  unfold bpB; have := blen_pos (8 * (2 * z + 2) * (2 * z + 2) * (bpX S * bpX S)); unfold bpb; omega

/-- Jensen's count: `8G²X²3^{B+1} + 1 ≤ 4^{B+1}`. -/
theorem bp_hB (z S : Nat) : 8 * (2 * z + 2) * (2 * z + 2) * (bpX S * bpX S) * 3 ^ (bpB z S + 1) + 1 ≤ 4 ^ (bpB z S + 1) := by
  have hZ := lt_blen (8 * (2 * z + 2) * (2 * z + 2) * (bpX S * bpX S))
  rw [bpB_succ]; unfold bpb at hZ ⊢
  generalize 8 * (2 * z + 2) * (2 * z + 2) * (bpX S * bpX S) = Z at hZ ⊢
  generalize blen Z = b at hZ ⊢
  rw [Nat.pow_mul, Nat.pow_mul]
  have h1 : 1 ≤ (3 ^ 5) ^ b := Nat.one_le_pow _ _ (by decide)
  have h2 : (Z + 1) * (3 ^ 5) ^ b ≤ 2 ^ b * (3 ^ 5) ^ b := Nat.mul_le_mul_right _ hZ
  have h3 : 2 ^ b * (3 ^ 5) ^ b ≤ (4 ^ 5) ^ b := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  have e : (Z + 1) * (3 ^ 5) ^ b = Z * (3 ^ 5) ^ b + (3 ^ 5) ^ b := by iring
  omega

/-- The `λ` inequality: `16G²X²·1200^B·4^m ≤ 49^B·4^{L₀}`. -/
theorem bp_hlam (z S : Nat) : 16 * ((2 * z + 2) * (2 * z + 2)) * (bpX S * bpX S) * 1200 ^ bpB z S * 4 ^ bpm z S ≤
    49 ^ bpB z S * 4 ^ bpL0 z S := by
  have hY := lt_blen (16 * ((2 * z + 2) * (2 * z + 2)) * (bpX S * bpX S) * 1200 ^ bpB z S)
  unfold bpL0 bpL1 at *
  generalize 16 * ((2 * z + 2) * (2 * z + 2)) * (bpX S * bpX S) * 1200 ^ bpB z S = Y at hY ⊢
  generalize blen Y = L at hY ⊢
  have h4 : 2 ^ L ≤ 4 ^ L := Nat.pow_le_pow_left (by decide) _
  have h49 : 1 ≤ 49 ^ bpB z S := Nat.one_le_pow _ _ (by decide)
  calc Y * 4 ^ bpm z S ≤ 4 ^ L * 4 ^ bpm z S := Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt hY) h4)
    _ = 1 * 4 ^ (bpm z S + L) := by rw [Nat.pow_add, Nat.one_mul, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ h49

theorem bp_hdom (z S : Nat) : bpA z S ≤ (bpA z S - 1 + 1) * (bpA z S - 1 + 1) := by
  rw [bpA_succ]; exact Nat.le_mul_of_pos_left _ (bpA_pos z S)

theorem bp_hge (z S : Nat) : 2 * (2 * z + 2) ≤ bpA z S - 1 + 1 := by
  rw [bpA_succ]
  have e : bpA z S = (8 * (2 * z + 2) * (2 * z + 2)) * (4 * 3 ^ bpB z S * ((32 * (eN1 + 1)) ^ bpB z S * (32 * (eN1 + 1)) ^ bpB z S) * 32 *
      (E1 ^ (40 * (bpL0 z S + 2)) * E1 ^ (40 * (bpL0 z S + 2)))) := by
    unfold bpA; generalize E1 ^ (40 * (bpL0 z S + 2)) = X; generalize (32 * (eN1 + 1)) ^ bpB z S = P
    generalize 3 ^ bpB z S = T; exact bp_hge_aux z X P T
  have h32 : 0 < 32 * (eN1 + 1) := by omega
  have hR : 1 ≤ 4 * 3 ^ bpB z S * ((32 * (eN1 + 1)) ^ bpB z S * (32 * (eN1 + 1)) ^ bpB z S) * 32 *
      (E1 ^ (40 * (bpL0 z S + 2)) * E1 ^ (40 * (bpL0 z S + 2))) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.mul_pos (Nat.pow_pos h32) (Nat.pow_pos h32)))
      (by decide)) (Nat.mul_pos (Nat.pow_pos E1_pos) (Nat.pow_pos E1_pos))
  rw [e]
  refine Nat.le_trans ?_ (Nat.le_mul_of_pos_right _ hR)
  have : 2 * (2 * z + 2) ≤ 8 * (2 * z + 2) * 1 := by omega
  exact Nat.le_trans this (Nat.mul_le_mul_left _ (by omega))

theorem bE_spec : E1 < 2 ^ bE := lt_blen E1

theorem mul_pow_le (C E b k : Nat) (hE : E < 2 ^ b) : C * E ^ k ≤ 2 ^ (blen C + b * k) := by
  rw [Nat.pow_add, Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.le_of_lt (lt_blen C)) (Nat.pow_le_pow_left (Nat.le_of_lt hE) _)

theorem key_gen {S K P Q R : Nat} (hQ1 : 1 ≤ Q) (h : ((S + 1) * K * 17 * 4 * P + 4 * P + S + 2) * Q ≤ R) :
    (S + 1) * K * 17 * (4 * (P * Q)) ≤ R ∧ 4 * (P * Q) ≤ R ∧ S + 2 ≤ R := by
  have e1 : (S + 1) * K * 17 * (4 * (P * Q)) = ((S + 1) * K * 17 * 4 * P) * Q := by iring
  have e2 : 4 * (P * Q) = (4 * P) * Q := by iring
  have hc : ((S + 1) * K * 17 * 4 * P + 4 * P + S + 2) * Q =
      ((S + 1) * K * 17 * 4 * P) * Q + (4 * P) * Q + (S + 2) * Q := by iring
  have h3 : S + 2 ≤ (S + 2) * Q := Nat.le_mul_of_pos_right _ hQ1
  rw [e1, e2]; exact ⟨by omega, by omega, by omega⟩

/-- The three sizes controlled by `2^{r₁}`. -/
theorem bp_key (z S : Nat) : (S + 1) * emK S 0 * 17 * (4 * bpA z S) ≤ 2 ^ bpr1 z S ∧ 4 * bpA z S ≤ 2 ^ bpr1 z S ∧
    S + 2 ≤ 2 ^ bpr1 z S := by
  have hCQ := mul_pow_le (bpC z S) E1 bE (80 * bpm z S) bE_spec
  rw [show blen (bpC z S) + bE * (80 * bpm z S) = bpr1 z S by unfold bpr1; iring] at hCQ
  have e : bpC z S = (S + 1) * emK S 0 * 17 * 4 * (bpA0 z S * E1 ^ (80 * (bpL1 z S + 2))) +
      4 * (bpA0 z S * E1 ^ (80 * (bpL1 z S + 2))) + S + 2 := by unfold bpC; iring
  rw [e] at hCQ; rw [bpA_eq]
  exact key_gen (Nat.pow_pos E1_pos) hCQ

theorem bp_r (z S : Nat) : 2 ^ bpr1 z S ≤ 2 ^ bpr z S := Nat.pow_le_pow_right (by decide) (by unfold bpr; omega)

theorem bp_hr (z S : Nat) : bpN0 z S + 2 = 2 ^ bpr z S := by
  have := Nat.le_trans (bp_key z S).2.2 (bp_r z S); unfold bpN0; omega

theorem bp_hr1 (z S : Nat) : (2 ^ bpr1 z S) ^ 16 ≤ bpN0 z S + 1 + 1 := by
  rw [← Nat.pow_mul, show bpr1 z S * 16 = bpr z S by unfold bpr; exact Nat.mul_comm _ _]; have := bp_hr z S; omega

theorem bp_hN0 (z S : Nat) : S ≤ bpN0 z S := by
  have := Nat.le_trans (bp_key z S).2.2 (bp_r z S); have := bp_hr z S; omega

theorem bp_hD (z S : Nat) : 2 * E1 * (4 * bpr z S) ≤ bpD z S + 1 := by
  unfold bpD; generalize E1 = E; generalize bpr z S = r
  have e1 : (8 * E + 7) * r = 8 * (E * r) + 7 * r := by rw [Nat.add_mul, Nat.mul_assoc]
  have e2 : 2 * E * (4 * r) = 8 * (E * r) := by rw [Nat.mul_mul_mul_comm]
  omega

theorem hD2_gen {S N0 r A D : Nat} (hP : N0 + 2 = 2 ^ r) (hSN : S ≤ N0) (hAP : 4 * A ≤ 2 ^ r) (hD : 7 * r + 2 ≤ D + 1) :
    ((S + 1) * (N0 + 1) + 1 + (S + 1) + (S + 1) * S) * (2 * 2 ^ (4 * r)) * (4 * A) ≤ 2 ^ (D + 1) := by
  generalize hP' : 2 ^ r = P at hP hAP
  have hf : (S + 1) * (N0 + 1) + 1 + (S + 1) + (S + 1) * S ≤ 2 * (P * P) := by
    have e : (S + 1) * (N0 + 1) + 1 + (S + 1) + (S + 1) * S = (S + 1) * (N0 + 1) + (S + 1) * (S + 1) + 1 := by iring
    have h1 : (S + 1) * (N0 + 1) ≤ (N0 + 1) * (N0 + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (S + 1) * (S + 1) ≤ (N0 + 1) * (N0 + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (N0 + 1) * (N0 + 1) + 1 ≤ P * P := by
      rw [← hP]; have : (N0 + 2) * (N0 + 2) = (N0 + 1) * (N0 + 1) + 2 * N0 + 3 := by iring
      omega
    omega
  have h4 : 2 ^ (4 * r) = P * P * P * P := by
    rw [← hP', show 4 * r = r + r + r + r by iring, Nat.pow_add, Nat.pow_add, Nat.pow_add]
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ hf) hAP) ?_
  rw [h4]
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.pow_le_pow_right (by decide) hD)
  rw [show 7 * r + 2 = r + r + r + r + r + r + r + 2 by omega, Nat.pow_add, Nat.pow_add, Nat.pow_add,
    Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add, hP']
  iring

theorem bp_hD2 (z S : Nat) : ((S + 1) * (bpN0 z S + 1) + 1 + (S + 1) + (S + 1) * S) * (2 * 2 ^ (4 * bpr z S)) *
    (4 * (bpA z S - 1 + 1)) ≤ 2 ^ (bpD z S + 1) := by
  rw [bpA_succ]
  refine hD2_gen (bp_hr z S) (bp_hN0 z S) (Nat.le_trans (bp_key z S).2.1 (bp_r z S)) ?_
  unfold bpD; generalize E1 = E; generalize bpr z S = r
  have : (8 * E + 7) * r = 8 * (E * r) + 7 * r := by rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem bp_hT5 (z S : Nat) : (S + 1) * emK S 0 * 17 * (4 * (bpA z S - 1 + 1)) ≤ 2 ^ bpr1 z S := by
  rw [bpA_succ]; exact (bp_key z S).1

theorem bp_hk (z S : Nat) : 2 * (S + 1) * (4 * (bpA z S - 1 + 1)) ≤ bpk z S + 1 := by
  rw [bpA_succ]; unfold bpk
  have : 1 ≤ 2 * (S + 1) * (4 * bpA z S) := Nat.mul_pos (by omega) (Nat.mul_pos (by decide) (bpA_pos z S))
  omega

theorem bp_hKη (z S : Nat) : 4 ^ (bpD z S + 3) * (4 * (bpA z S - 1 + 1)) ≤ bpKη z S + 1 := by
  rw [bpA_succ]; unfold bpKη
  have : 1 ≤ 4 ^ (bpD z S + 3) * (4 * bpA z S) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (by decide) (bpA_pos z S))
  omega

/-! ### The master parameter -/

theorem lin_pow (a b : Nat) : a * (a + b + 10) + b ≤ 2 ^ (a + b + 10) := by
  have h := pow_ge_sq (a + b + 10) (by omega)
  generalize hm : a + b + 10 = m at h ⊢
  have h1 : a * m + b ≤ m * m := by
    have : b ≤ b * m := Nat.le_mul_of_pos_right _ (by omega)
    have : (a + b) * m ≤ m * m := Nat.mul_le_mul_right _ (by omega)
    have e : (a + b) * m = a * m + b * m := by iring
    omega
  have h2 : m * m ≤ 4 * ((m + 1) * (m + 1)) := by
    have : m * m ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  omega

/-- **The logarithmic closure of the loop**: `a·m + b ≤ 2^m` for `m = 2·blen(a + b) + 10`. -/
theorem log_pow (a b : Nat) : a * (2 * blen (a + b) + 10) + b ≤ 2 ^ (2 * blen (a + b) + 10) := by
  have hn := lt_blen (a + b)
  generalize blen (a + b) = k at hn ⊢
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have e : 2 ^ (2 * k + 10) = 2 ^ k * (2 ^ k * 1024) := by
    rw [show 2 * k + 10 = k + (k + 10) by omega, Nat.pow_add, Nat.pow_add]
  rw [e]
  generalize 2 ^ k = P at hn hk ⊢
  have h1 : a * (2 * k + 10) + b ≤ (a + b) * (2 * k + 11) := by
    have hb : b ≤ b * (2 * k + 11) := Nat.le_mul_of_pos_right b (by omega)
    have e : (a + b) * (2 * k + 11) = a * (2 * k + 10) + a + b * (2 * k + 11) := by iring
    omega
  exact Nat.le_trans h1 (Nat.mul_le_mul (show a + b ≤ P by omega) (show 2 * k + 11 ≤ P * 1024 by omega))

theorem two_mul_le_pow : ∀ k : Nat, 2 * (k + 4) ≤ 2 ^ (k + 3)
  | 0 => by decide
  | k + 1 => by have := two_mul_le_pow k; rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.pow_succ]; omega

theorem two_blen_le {n : Nat} (h : 8 ≤ n) : 2 * blen n ≤ n := by
  show 2 * (n.log2 + 1) ≤ n
  have h0 : n ≠ 0 := by omega
  have h3 : 3 ≤ n.log2 := (Nat.le_log2 h0).mpr (by simpa using h)
  have hs := Nat.log2_self_le h0
  have := two_mul_le_pow (n.log2 - 3)
  rw [show n.log2 - 3 + 4 = n.log2 + 1 by omega, show n.log2 - 3 + 3 = n.log2 by omega] at this
  omega

/-- The new `m` is at most the old one. -/
theorem bpm_le (z S : Nat) : bpm z S ≤ bpa + bpb' z S + 10 := by
  have : 8 ≤ bpa + bpb' z S := by unfold bpb'; omega
  have := two_blen_le this; unfold bpm; omega

theorem bp_len (z S : Nat) : bpD z S + 3 = bpα * bpm z S + bpβ z S := by
  unfold bpD bpr bpr1 bpα bpβ; iring

theorem bp_lin (z S : Nat) : 14 * bpw z S ≤ 2 ^ bpm z S ∧ bpD z S + 3 + 1 ≤ 2 ^ bpm z S := by
  have hp := log_pow bpa (bpb' z S)
  rw [show 2 * blen (bpa + bpb' z S) + 10 = bpm z S from rfl] at hp
  have hw := blen_le (3 * ((bpD z S + 3) * (4 * eB (9 + 1))))
  have hl := bp_len z S
  unfold bpw; unfold bpa bpb' at hp
  generalize blen (3 * ((bpD z S + 3) * (4 * eB (9 + 1)))) = w at hw ⊢
  generalize bpD z S + 3 = L at hw hl ⊢
  generalize eB (9 + 1) = c at hw hp ⊢
  generalize bpm z S = m at hl hp ⊢
  rw [hl] at hw ⊢
  have e1 : (168 * c + 1) * bpα * m + ((168 * c + 1) * bpβ z S + 14) = 168 * c * (bpα * m + bpβ z S) + (bpα * m + bpβ z S) + 14 := by iring
  have e2 : 3 * ((bpα * m + bpβ z S) * (4 * c)) = 12 * (c * (bpα * m + bpβ z S)) := by iring
  have e3 : 168 * c * (bpα * m + bpβ z S) = 14 * (12 * (c * (bpα * m + bpβ z S))) := by iring
  exact ⟨by omega, by omega⟩

theorem bp_hM (z S : Nat) : bpD z S + 3 + 1 ≤ 2 ^ bpm z S := (bp_lin z S).2

theorem bp_hK (z S : Nat) : 2 * bpK z S < 2 ^ bpm z S := by
  have := (bp_lin z S).1; have := blen_pos (3 * ((bpD z S + 3) * (4 * eB (9 + 1)))); unfold bpK; unfold bpw at *; omega

theorem bp_hKw (z S : Nat) : bpK z S + 1 = 7 * bpw z S := by
  have := blen_pos (3 * ((bpD z S + 3) * (4 * eB (9 + 1)))); unfold bpK bpw at *; omega

theorem bp_hw (z S : Nat) : 3 * ((bpD z S + 3) * (4 * eB (9 + 1))) ≤ 2 ^ bpw z S :=
  Nat.le_of_lt (lt_blen _)

end Cx

end TDLean.Constructive
