/-
  TDLean.Constructive.CxBudgetPig -- **W338: EF10g, the zeta budget with a free gap factor**.

  `TDLean.Constructive.CxBudgetNat` with the factor `32(e_{N₁}+1)` of the averaged height choice replaced by a free
  `F + 1`: `A = 4·3^B·8G²·(F+1)^{2B}·32·E₁^{80(L₀+2)}`. The factor enters only `A₀ → C → β → b′ → m`, so the loop
  `A → D → len → m → L₀ → A` closes exactly as before (`Cx.bq_lin`, from `Cx.lin_pow`), for every `F`; `B`, `X`, `L₁`
  do not depend on it. With `F + 1 = 32(e_{N₁}+1)` this is the old budget; with `F + 1 = 4(S_h+1)` it pays for the
  pigeonhole line, whose lower bound carries `(1/(4(S_h+1)))^{2B}` instead of `(1/(32 e_{N₁}))^{2B}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogdTransfer

namespace TDLean.Constructive

open Q

namespace Cx

def bqA0 (F z S : Nat) : Nat :=
  4 * 3 ^ bpB z S * (8 * (2 * z + 2) * (2 * z + 2)) * ((F + 1) ^ bpB z S * (F + 1) ^ bpB z S) * 32
def bqC (F z S : Nat) : Nat :=
  (S + 1) * emK S 0 * 17 * 4 * bqA0 F z S * E1 ^ (80 * (bpL1 z S + 2)) + 4 * bqA0 F z S * E1 ^ (80 * (bpL1 z S + 2)) + S + 2
def bqβ (F z S : Nat) : Nat := (8 * E1 + 7) * 16 * blen (bqC F z S) + 5
def bqb' (F z S : Nat) : Nat := (168 * eB (9 + 1) + 1) * bqβ F z S + 14
/-- The master parameter `m` (`2^m` exceeds the polynomial length and the Bernoulli count). -/
def bqm (F z S : Nat) : Nat := bpa + bqb' F z S + 10
def bqL0 (F z S : Nat) : Nat := bqm F z S + bpL1 z S
/-- `A = 1/e`, the size of the lower bound. -/
def bqA (F z S : Nat) : Nat :=
  4 * 3 ^ bpB z S * (8 * (2 * z + 2) * (2 * z + 2)) * ((F + 1) ^ bpB z S * (F + 1) ^ bpB z S) * 32 *
    (E1 ^ (40 * (bqL0 F z S + 2)) * E1 ^ (40 * (bqL0 F z S + 2)))
def bqr1 (F z S : Nat) : Nat := blen (bqC F z S) + 80 * bE * bqm F z S
def bqr (F z S : Nat) : Nat := 16 * bqr1 F z S
def bqN0 (F z S : Nat) : Nat := 2 ^ bqr F z S - 2
def bqD (F z S : Nat) : Nat := (8 * E1 + 7) * bqr F z S + 2
def bqw (F z S : Nat) : Nat := blen (3 * ((bqD F z S + 3) * (4 * eB (9 + 1))))
def bqK (F z S : Nat) : Nat := 7 * bqw F z S - 1
def bqKη (F z S : Nat) : Nat := 4 ^ (bqD F z S + 3) * (4 * bqA F z S) - 1
def bqk (F z S : Nat) : Nat := 2 * (S + 1) * (4 * bqA F z S) - 1

/-! ### Algebra with every quantity abstract (keeps the kernel off the large constants) -/

private theorem pow_split (X E m L : Nat) :
    X * (E ^ (40 * (m + L + 2)) * E ^ (40 * (m + L + 2))) = X * E ^ (80 * (L + 2)) * E ^ (80 * m) := by
  rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega

private theorem bqA_shuffle (a G b d : Nat) : 4 * a * G * b * 32 * d = G * (4 * a * b * 32 * d) := by iring

private theorem bqr1_alg (a b c : Nat) : a + b * (80 * c) = a + 80 * b * c := by iring

private theorem bqC_alg (u a p S : Nat) : u * a * p + 4 * a * p + S + 2 = u * (a * p) + 4 * (a * p) + S + 2 := by
  iring

private theorem hD_alg1 (E r : Nat) : (8 * E + 7) * r = 8 * (E * r) + 7 * r := by iring

private theorem hD_alg2 (E r : Nat) : 2 * E * (4 * r) = 8 * (E * r) := by iring

/-! ### The Nat hypotheses -/

theorem bqA0_pos (F z S : Nat) : 0 < bqA0 F z S := by
  unfold bqA0
  have h32 : 0 < F + 1 := Nat.succ_pos F
  have hG : 0 < 8 * (2 * z + 2) * (2 * z + 2) := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hG)
    (Nat.mul_pos (Nat.pow_pos h32) (Nat.pow_pos h32))) (by decide)

theorem bqA_eq (F z S : Nat) : bqA F z S = bqA0 F z S * E1 ^ (80 * (bpL1 z S + 2)) * E1 ^ (80 * bqm F z S) := by
  unfold bqA bqA0 bqL0
  generalize bqm F z S = m; generalize bpL1 z S = L; generalize bpB z S = B
  exact pow_split _ E1 m L

theorem bqA_pos (F z S : Nat) : 1 ≤ bqA F z S := by
  rw [bqA_eq]; exact Nat.mul_pos (Nat.mul_pos (bqA0_pos F z S) (Nat.pow_pos E1_pos)) (Nat.pow_pos E1_pos)

theorem bqA_succ (F z S : Nat) : bqA F z S - 1 + 1 = bqA F z S := Nat.sub_add_cancel (bqA_pos F z S)

/-- The `λ` inequality: `16G²X²·1200^B·4^m ≤ 49^B·4^{L₀}`. -/
theorem bq_hlam (F z S : Nat) : 16 * ((2 * z + 2) * (2 * z + 2)) * (bpX S * bpX S) * 1200 ^ bpB z S * 4 ^ bqm F z S ≤
    49 ^ bpB z S * 4 ^ bqL0 F z S := by
  have hY := lt_blen (16 * ((2 * z + 2) * (2 * z + 2)) * (bpX S * bpX S) * 1200 ^ bpB z S)
  unfold bqL0 bpL1 at *
  generalize 16 * ((2 * z + 2) * (2 * z + 2)) * (bpX S * bpX S) * 1200 ^ bpB z S = Y at hY ⊢
  generalize blen Y = L at hY ⊢
  have h4 : 2 ^ L ≤ 4 ^ L := Nat.pow_le_pow_left (by decide) _
  have h49 : 1 ≤ 49 ^ bpB z S := Nat.one_le_pow _ _ (by decide)
  calc Y * 4 ^ bqm F z S ≤ 4 ^ L * 4 ^ bqm F z S := Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt hY) h4)
    _ = 1 * 4 ^ (bqm F z S + L) := by rw [Nat.pow_add, Nat.one_mul, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ h49

theorem bq_hdom (F z S : Nat) : bqA F z S ≤ (bqA F z S - 1 + 1) * (bqA F z S - 1 + 1) := by
  rw [bqA_succ]; exact Nat.le_mul_of_pos_left _ (bqA_pos F z S)

theorem bq_hge (F z S : Nat) : 2 * (2 * z + 2) ≤ bqA F z S - 1 + 1 := by
  rw [bqA_succ]
  have e : bqA F z S = (8 * (2 * z + 2) * (2 * z + 2)) * (4 * 3 ^ bpB z S * ((F + 1) ^ bpB z S * (F + 1) ^ bpB z S) * 32 *
      (E1 ^ (40 * (bqL0 F z S + 2)) * E1 ^ (40 * (bqL0 F z S + 2)))) := by
    unfold bqA; exact bqA_shuffle _ _ _ _
  have h32 : 0 < F + 1 := Nat.succ_pos F
  have hR : 1 ≤ 4 * 3 ^ bpB z S * ((F + 1) ^ bpB z S * (F + 1) ^ bpB z S) * 32 *
      (E1 ^ (40 * (bqL0 F z S + 2)) * E1 ^ (40 * (bqL0 F z S + 2))) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.mul_pos (Nat.pow_pos h32) (Nat.pow_pos h32)))
      (by decide)) (Nat.mul_pos (Nat.pow_pos E1_pos) (Nat.pow_pos E1_pos))
  rw [e]
  refine Nat.le_trans ?_ (Nat.le_mul_of_pos_right _ hR)
  have : 2 * (2 * z + 2) ≤ 8 * (2 * z + 2) * 1 := by omega
  exact Nat.le_trans this (Nat.mul_le_mul_left _ (by omega))

/-- The three sizes controlled by `2^{r₁}`. -/
theorem bq_key (F z S : Nat) : (S + 1) * emK S 0 * 17 * (4 * bqA F z S) ≤ 2 ^ bqr1 F z S ∧ 4 * bqA F z S ≤ 2 ^ bqr1 F z S ∧
    S + 2 ≤ 2 ^ bqr1 F z S := by
  have hCQ := mul_pow_le (bqC F z S) E1 bE (80 * bqm F z S) bE_spec
  rw [show blen (bqC F z S) + bE * (80 * bqm F z S) = bqr1 F z S by unfold bqr1; exact bqr1_alg _ _ _] at hCQ
  have e : bqC F z S = (S + 1) * emK S 0 * 17 * 4 * (bqA0 F z S * E1 ^ (80 * (bpL1 z S + 2))) +
      4 * (bqA0 F z S * E1 ^ (80 * (bpL1 z S + 2))) + S + 2 := by unfold bqC; exact bqC_alg _ _ _ _
  rw [e] at hCQ; rw [bqA_eq]
  exact key_gen (Nat.pow_pos E1_pos) hCQ

theorem bq_r (F z S : Nat) : 2 ^ bqr1 F z S ≤ 2 ^ bqr F z S := Nat.pow_le_pow_right (by decide) (by unfold bqr; omega)

theorem bq_hr (F z S : Nat) : bqN0 F z S + 2 = 2 ^ bqr F z S := by
  have := Nat.le_trans (bq_key F z S).2.2 (bq_r F z S); unfold bqN0; omega

theorem bq_hr1 (F z S : Nat) : (2 ^ bqr1 F z S) ^ 16 ≤ bqN0 F z S + 1 + 1 := by
  rw [← Nat.pow_mul, show bqr1 F z S * 16 = bqr F z S by unfold bqr; exact Nat.mul_comm _ _]; have := bq_hr F z S; omega

theorem bq_hN0 (F z S : Nat) : S ≤ bqN0 F z S := by
  have := Nat.le_trans (bq_key F z S).2.2 (bq_r F z S); have := bq_hr F z S; omega

theorem bq_hD (F z S : Nat) : 2 * E1 * (4 * bqr F z S) ≤ bqD F z S + 1 := by
  unfold bqD; generalize E1 = E; generalize bqr F z S = r
  have e1 : (8 * E + 7) * r = 8 * (E * r) + 7 * r := hD_alg1 E r
  have e2 : 2 * E * (4 * r) = 8 * (E * r) := hD_alg2 E r
  omega

theorem bq_hD2 (F z S : Nat) : ((S + 1) * (bqN0 F z S + 1) + 1 + (S + 1) + (S + 1) * S) * (2 * 2 ^ (4 * bqr F z S)) *
    (4 * (bqA F z S - 1 + 1)) ≤ 2 ^ (bqD F z S + 1) := by
  rw [bqA_succ]
  refine hD2_gen (bq_hr F z S) (bq_hN0 F z S) (Nat.le_trans (bq_key F z S).2.1 (bq_r F z S)) ?_
  unfold bqD; generalize E1 = E; generalize bqr F z S = r
  have : (8 * E + 7) * r = 8 * (E * r) + 7 * r := hD_alg1 E r
  omega

theorem bq_hT5 (F z S : Nat) : (S + 1) * emK S 0 * 17 * (4 * (bqA F z S - 1 + 1)) ≤ 2 ^ bqr1 F z S := by
  rw [bqA_succ]; exact (bq_key F z S).1

theorem bq_hk (F z S : Nat) : 2 * (S + 1) * (4 * (bqA F z S - 1 + 1)) ≤ bqk F z S + 1 := by
  rw [bqA_succ]; unfold bqk
  have : 1 ≤ 2 * (S + 1) * (4 * bqA F z S) := Nat.mul_pos (by omega) (Nat.mul_pos (by decide) (bqA_pos F z S))
  omega

theorem bq_hKη (F z S : Nat) : 4 ^ (bqD F z S + 3) * (4 * (bqA F z S - 1 + 1)) ≤ bqKη F z S + 1 := by
  rw [bqA_succ]; unfold bqKη
  have : 1 ≤ 4 ^ (bqD F z S + 3) * (4 * bqA F z S) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (by decide) (bqA_pos F z S))
  omega

/-! ### The master parameter -/

theorem bq_len (F z S : Nat) : bqD F z S + 3 = bpα * bqm F z S + bqβ F z S := by
  unfold bqD bqr bqr1 bpα bqβ; iring

theorem bq_lin (F z S : Nat) : 14 * bqw F z S ≤ 2 ^ bqm F z S ∧ bqD F z S + 3 + 1 ≤ 2 ^ bqm F z S := by
  have hp := lin_pow bpa (bqb' F z S)
  rw [show bpa + bqb' F z S + 10 = bqm F z S from rfl] at hp
  have hw := blen_le (3 * ((bqD F z S + 3) * (4 * eB (9 + 1))))
  have hl := bq_len F z S
  unfold bqw; unfold bpa bqb' at hp
  generalize blen (3 * ((bqD F z S + 3) * (4 * eB (9 + 1)))) = w at hw ⊢
  generalize bqD F z S + 3 = L at hw hl ⊢
  generalize eB (9 + 1) = c at hw hp ⊢
  generalize bqm F z S = m at hl hp ⊢
  rw [hl] at hw ⊢
  have e1 : (168 * c + 1) * bpα * m + ((168 * c + 1) * bqβ F z S + 14) = 168 * c * (bpα * m + bqβ F z S) + (bpα * m + bqβ F z S) + 14 := by iring
  have e2 : 3 * ((bpα * m + bqβ F z S) * (4 * c)) = 12 * (c * (bpα * m + bqβ F z S)) := by iring
  have e3 : 168 * c * (bpα * m + bqβ F z S) = 14 * (12 * (c * (bpα * m + bqβ F z S))) := by iring
  exact ⟨by omega, by omega⟩

theorem bq_hM (F z S : Nat) : bqD F z S + 3 + 1 ≤ 2 ^ bqm F z S := (bq_lin F z S).2

theorem bq_hK (F z S : Nat) : 2 * bqK F z S < 2 ^ bqm F z S := by
  have := (bq_lin F z S).1; have := blen_pos (3 * ((bqD F z S + 3) * (4 * eB (9 + 1)))); unfold bqK; unfold bqw at *; omega

theorem bq_hKw (F z S : Nat) : bqK F z S + 1 = 7 * bqw F z S := by
  have := blen_pos (3 * ((bqD F z S + 3) * (4 * eB (9 + 1)))); unfold bqK bqw at *; omega

theorem bq_hw (F z S : Nat) : 3 * ((bqD F z S + 3) * (4 * eB (9 + 1))) ≤ 2 ^ bqw F z S :=
  Nat.le_of_lt (lt_blen _)

end Cx

end TDLean.Constructive
