import TDLean.Millennium.BSDQGauss3

/-!
# Quartic twists, Gauss sums IV: the Gauss sum of `χ_D`, family-wide, choice-free

For `D ≠ 0` with `|D|` fourth-power-free write `e = v₂(D) ≤ 3` (`eD`), `a ≡ [D < 0] + #{ℓ ≡ 3 (4)}`
mod 2 (`aD`), `t = 3` for `e` odd and `t = 2` for `e` even (`tD`), `M₀ = 2^t`, `r` the odd radical
of `D` (`rD`) and `N = M₀ r` (`NQ`). The weight of `ψ_D = conj(χ_D) α` on primary residues is

    P_D(α) = [α primary] conj χ_D(α) = P₂(α) Λ(α)   (`PD_dec`),

with the 2-adic part `P₂ = [α primary] conj(chiM1^a chi2^e)` (periodic mod `M₀`, `P2_per`) and the odd
part `Λ = conj Π χ'_ℓ` (`LD`). **`gaussD`** (the Gauss-sum identity for `χ_D`, every `D`):

    P̂_D(β) mod N  =  P̂₂(cβ) mod M₀ · r · Λ(i) · Λ(β),     c r ≡ 1 (mod M₀),

from `gaussInd`. Further: `Λ` is multiplicative (`LD_mul`), `Λ(i) = ±1` (`LD_i`), `Λ(1 + i)² = Λ(i)`
(`LD_W1`), and `P_D(x, −y) = conj P_D(x, y)` (`PD_conj`; for `chiL3` through `b₃(ᾱ) = conj b₃(α)`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.QG

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime lf lf_spec lf_prime LeastFactor)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QT

set_option linter.unusedSectionVars false
set_option linter.style.show false

/-! ## The data of `D` -/

/-- `v₂(D)`. -/
def eD (D : ℤ) : ℕ := cnt2 D.natAbs D.natAbs
/-- `[D < 0] + #{ℓ ≡ 3 mod 4}` mod 2. -/
def aD (D : ℤ) : ℕ := ((if D < 0 then 1 else 0) + cnt3 D.natAbs D.natAbs) % 2
/-- The 2-adic exponent of the modulus: `3` for `e` odd, `2` for `e` even. -/
def tD (D : ℤ) : ℕ := if eD D % 2 = 1 then 3 else 2
/-- `M₀ = 2^t`. -/
def M0D (D : ℤ) : ℕ := 2 ^ tD D
/-- The odd radical of `D`. -/
def rD (D : ℤ) : ℕ := RN D.natAbs
/-- The modulus `N = M₀ r` of the self-dual table. -/
def NQ (D : ℤ) : ℕ := M0D D * rD D
/-- The odd part `Λ = conj Π χ'_ℓ`. -/
abbrev LD (D : ℤ) : ℤ → ℤ → GaussianInt := LamN D.natAbs

/-- The 2-adic symbol `chiM1^a chi2^e`. -/
def T2 (e a : ℕ) (x y : ℤ) : GaussianInt := chiM1 x y ^ a * chi2 x y ^ e
/-- The 2-adic weight `[α primary] conj(chiM1^a chi2^e)`. -/
def P2 (e a : ℕ) (x y : ℤ) : GaussianInt := (primI x y : GaussianInt) * cj17 (T2 e a x y)
/-- The weight `[α primary] conj χ_D(α)`. -/
def PD (D : ℤ) (x y : ℤ) : GaussianInt := (primI x y : GaussianInt) * cj17 (chiD D x y)

theorem chiM1_sq (x y : ℤ) : chiM1 x y * chiM1 x y = 1 := by
  unfold chiM1; split <;> ring

theorem chiM1_pow (x y : ℤ) (n : ℕ) : chiM1 x y ^ n = chiM1 x y ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, _root_.pow_add, _root_.pow_mul, sq, chiM1_sq, one_pow, one_mul]

theorem PD_dec (D : ℤ) (x y : ℤ) : PD D x y = P2 (eD D) (aD D) x y * LD D x y := by
  unfold PD P2 T2 LD LamN chiD eD aD
  rw [chiNF_dec]
  have e : (if D < 0 then chiM1 x y else 1) * (chiM1 x y ^ cnt3 D.natAbs D.natAbs *
      chi2 x y ^ cnt2 D.natAbs D.natAbs * oddNF D.natAbs D.natAbs x y) =
      chiM1 x y ^ (((if D < 0 then 1 else 0) + cnt3 D.natAbs D.natAbs) % 2) *
        chi2 x y ^ cnt2 D.natAbs D.natAbs * oddNF D.natAbs D.natAbs x y := by
    rw [← chiM1_pow, _root_.pow_add]
    split <;> ring
  rw [e, cj17_mul, cj17_mul]; ring

/-! ## Periodicity of the 2-adic weight -/

theorem primI_congr {x y x' y' : ℤ} (hx : (4 : ℤ) ∣ x - x') (hy : (4 : ℤ) ∣ y - y') :
    primI x y = primI x' y' := by
  have h1 : y % 2 = y' % 2 := by omega
  have h2 : (x + y) % 4 = (x' + y') % 4 := by omega
  unfold primI; rw [h1, h2]

theorem P2_per8 (e a : ℕ) : Per 8 (P2 e a) := fun x y x' y' hx hy => by
  unfold P2 T2
  rw [primI_congr (Int.dvd_trans ⟨2, rfl⟩ hx) (Int.dvd_trans ⟨2, rfl⟩ hy), chiM1_congr hx hy,
    chi2_congr hx hy]

theorem P2_shift4_0 : ∀ a, a < 2 → ∀ x : ℕ, x < 8 → ∀ y : ℕ, y < 8 →
    P2 0 a (x : ℤ) (y : ℤ) = P2 0 a (((x + 4) % 8 : ℕ) : ℤ) (y : ℤ) ∧
    P2 0 a (x : ℤ) (y : ℤ) = P2 0 a (x : ℤ) (((y + 4) % 8 : ℕ) : ℤ) := by decide +kernel

theorem P2_shift4_2 : ∀ a, a < 2 → ∀ x : ℕ, x < 8 → ∀ y : ℕ, y < 8 →
    P2 2 a (x : ℤ) (y : ℤ) = P2 2 a (((x + 4) % 8 : ℕ) : ℤ) (y : ℤ) ∧
    P2 2 a (x : ℤ) (y : ℤ) = P2 2 a (x : ℤ) (((y + 4) % 8 : ℕ) : ℤ) := by decide +kernel

theorem P2_shift4 {e : ℕ} (he : e < 4) (he2 : e % 2 = 0) {a : ℕ} (ha : a < 2) {x : ℕ} (hx : x < 8)
    {y : ℕ} (hy : y < 8) :
    P2 e a (x : ℤ) (y : ℤ) = P2 e a (((x + 4) % 8 : ℕ) : ℤ) (y : ℤ) ∧
    P2 e a (x : ℤ) (y : ℤ) = P2 e a (x : ℤ) (((y + 4) % 8 : ℕ) : ℤ) := by
  match e, he, he2 with
  | 0, _, _ => exact P2_shift4_0 a ha x hx y hy
  | 2, _, _ => exact P2_shift4_2 a ha x hx y hy
  | 1, _, h => exact absurd h (by decide)
  | 3, _, h => exact absurd h (by decide)
  | n + 4, h, _ => exact absurd h (by omega)

theorem mod8_cases {x x' : ℤ} (h : (4 : ℤ) ∣ x - x') :
    x' % 8 = x % 8 ∨ x' % 8 = (x % 8 + 4) % 8 := by
  rcases Int.emod_two_eq_zero_or_one ((x - x') / 4) with h0 | h1
  · left; omega
  · right; omega

theorem P2_red (e a : ℕ) (x y : ℤ) : P2 e a x y = P2 e a ((x % 8).toNat : ℕ) ((y % 8).toNat : ℕ) := by
  refine P2_per8 e a _ _ _ _ ⟨x / 8, ?_⟩ ⟨y / 8, ?_⟩
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]; have := Int.emod_add_mul_ediv x 8; omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]; have := Int.emod_add_mul_ediv y 8; omega

theorem P2_per4 {e a : ℕ} (he : e < 4) (he2 : e % 2 = 0) (ha : a < 2) : Per 4 (P2 e a) := by
  intro x y x' y' hx hy
  rw [P2_red e a x y, P2_red e a x' y']
  have hxl : (x % 8).toNat < 8 := by omega
  have hyl : (y % 8).toNat < 8 := by omega
  have key := P2_shift4 he he2 ha hxl hyl
  have ex : (x' % 8).toNat = (x % 8).toNat ∨ (x' % 8).toNat = ((x % 8).toNat + 4) % 8 := by
    rcases mod8_cases hx with h | h
    · left; rw [h]
    · right; omega
  have ey : (y' % 8).toNat = (y % 8).toNat ∨ (y' % 8).toNat = ((y % 8).toNat + 4) % 8 := by
    rcases mod8_cases hy with h | h
    · left; rw [h]
    · right; omega
  have hxl' : ((x % 8).toNat + 4) % 8 < 8 := Nat.mod_lt _ (by decide)
  have key2 := P2_shift4 he he2 ha hxl' hyl
  rcases ex with ex | ex <;> rcases ey with ey | ey <;> rw [ex, ey]
  · exact key.2
  · exact key.1
  · rw [key.1, key2.2]

theorem cnt2_dvd : ∀ f n : ℕ, n ≤ f → 1 ≤ n → 2 ^ cnt2 f n ∣ n
  | 0, n, h, h1 => absurd h1 (by omega)
  | f + 1, n, h, h1 => by
    unfold cnt2
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2]
      obtain ⟨_, _, he, hlt, hm0⟩ := lf_facts h2
      have ih := cnt2_dvd f (n / lf n) (by omega) hm0
      by_cases hl : lf n = 2
      · rw [if_pos hl, Nat.add_comm, Nat.pow_succ]
        have e2 : n / lf n * 2 = n := by rw [hl] at he ⊢; omega
        exact (Nat.mul_dvd_mul ih (dvd_refl 2)).trans (by rw [e2])
      · rw [if_neg hl, Nat.zero_add]
        exact Nat.dvd_trans ih ⟨lf n, by rw [Nat.mul_comm]; exact he⟩
    · rw [if_neg h2]; exact Nat.one_dvd _

theorem eD_le {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) : eD D < 4 := by
  rcases Nat.lt_or_ge (eD D) 4 with h | h
  · exact h
  · exfalso
    have hd := cnt2_dvd D.natAbs D.natAbs (le_refl _) (by omega)
    exact hfree 2 (le_refl _) (Nat.dvd_trans (Nat.pow_dvd_pow 2 h) hd)

theorem aD_lt (D : ℤ) : aD D < 2 := Nat.mod_lt _ (by decide)

theorem P2_per {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    Per (M0D D) (P2 (eD D) (aD D)) := by
  unfold M0D tD
  by_cases h : eD D % 2 = 1
  · rw [if_pos h]; exact P2_per8 _ _
  · rw [if_neg h]; exact P2_per4 (eD_le hD0 hfree) (by omega) (aD_lt D)

theorem noOdd_pow2 (t : ℕ) : NoOdd (2 ^ t) := by
  intro l hl h3
  induction t with
  | zero => intro h; have := Int.le_of_dvd (by decide) h; omega
  | succ t ih =>
    intro h
    rw [Nat.pow_succ, Nat.cast_mul] at h
    rcases zdvd_mul hl _ _ h with h' | h'
    · exact ih h'
    · have := Int.le_of_dvd (by decide) h'; omega

theorem M0D_pos (D : ℤ) : 1 ≤ M0D D := Nat.one_le_two_pow

/-! ## The Gauss sum of `χ_D` -/

/-- **The Gauss-sum identity for `χ_D`**: `P̂_D(β) mod N = P̂₂(cβ) mod M₀ · r Λ(i) Λ(β)`. -/
theorem gaussD {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    ∃ c : ℕ, (M0D D : ℤ) ∣ (c : ℤ) * (rD D : ℤ) - 1 ∧ ∀ k l : ℕ,
      Eqv (dftM (NQ D) (PD D) k l)
        (dftM (M0D D) (P2 (eD D) (aD D)) (c * k) (c * l) *
          (ofZ (rD D : ℤ) * (ofG (LD D 0 1) * ofG (LD D k l)))) := by
  obtain ⟨_, _, _, _, h5⟩ := gaussInd D.natAbs D.natAbs (le_refl _) (by omega) hfree
  obtain ⟨c, hc, hf⟩ := h5 (M0D D) (P2 (eD D) (aD D)) (M0D_pos D) (noOdd_pow2 _) (P2_per hD0 hfree)
  exact ⟨c, hc, fun k l => eqv_trans (dftM_respects (fun x y => PD_dec D x y) k l) (hf k l)⟩

/-! ## Properties of `Λ` -/

theorem chiO_unit (l : ℕ) (x y : ℤ) : IsU (chiO l x y) := by
  unfold chiO
  split
  · unfold chiL1 chiG17
    obtain ⟨c, hc⟩ := iU_cj (chiK17 l (sqm1 l) (x - y * sqm1 l))
    rw [hc]; exact isU_mul ⟨_, rfl⟩ ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem oddNF_unit (x y : ℤ) : ∀ f n : ℕ, IsU (oddNF f n x y)
  | 0, _ => isU_one
  | f + 1, n => by
    unfold oddNF
    split
    · refine isU_mul ?_ (oddNF_unit x y f _)
      split
      · exact isU_one
      · exact chiO_unit _ _ _
    · exact isU_one

theorem oddNF_mul (x y u v : ℤ) : ∀ f n : ℕ,
    oddNF f n (x * u - y * v) (x * v + y * u) = oddNF f n x y * oddNF f n u v
  | 0, _ => by simp [oddNF]
  | f + 1, n => by
    unfold oddNF
    by_cases h : 2 ≤ n
    · simp only [if_pos h]
      rw [oddNF_mul x y u v f]
      by_cases hl : lf n = 2
      · simp only [if_pos hl]; ring
      · simp only [if_neg hl]
        have hlp := lf_prime h
        have hl3 : 3 ≤ lf n := by have := hlp.1; omega
        rw [(chiO_props hlp hl3).2.1]; ring
    · simp only [if_neg h]; ring

theorem LD_mul (D : ℤ) (x y u v : ℤ) : LD D (x * u - y * v) (x * v + y * u) = LD D x y * LD D u v := by
  unfold LD LamN; rw [oddNF_mul, cj17_mul]

theorem LD_unit (D : ℤ) (x y : ℤ) : IsU (LD D x y) := by
  obtain ⟨c, hc⟩ := oddNF_unit x y D.natAbs D.natAbs
  unfold LD LamN; rw [hc]; obtain ⟨d, hd⟩ := iU_cj c; exact ⟨d, hd⟩

theorem rD_pos {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) : 1 ≤ rD D :=
  (gaussInd D.natAbs D.natAbs (le_refl _) (by omega) hfree).1

theorem LD_rat {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    RatT (rD D) (LD D) :=
  (gaussInd D.natAbs D.natAbs (le_refl _) (by omega) hfree).2.2.2.1

theorem LD_per {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    Per (rD D) (LD D) :=
  (gaussInd D.natAbs D.natAbs (le_refl _) (by omega) hfree).2.2.1

theorem isU_sq_one : ∀ c, c < 5 → iU17 c * iU17 c = 1 → iU17 c = 1 ∨ iU17 c = -1 := by decide +kernel

theorem oddNF_one : ∀ f n : ℕ, oddNF f n 1 0 = 1
  | 0, _ => rfl
  | f + 1, n => by
    unfold oddNF
    by_cases h : 2 ≤ n
    · simp only [if_pos h]
      rw [oddNF_one f]
      by_cases hl : lf n = 2
      · simp only [if_pos hl]; ring
      · simp only [if_neg hl]
        have hlp := lf_prime h
        have hl3 : 3 ≤ lf n := by have := hlp.1; omega
        rw [(chiO_props hlp hl3).2.2.1 1 (fun h' => by have := Int.le_of_dvd (by decide) h'; omega)]
        ring
    · simp only [if_neg h]

theorem LD_one (D : ℤ) : LD D 1 0 = 1 := by unfold LD LamN; rw [oddNF_one]; rfl

/-- `Λ(i)² = Λ(−1) = 1`, so `Λ(i) = ±1`. -/
theorem LD_i {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    LD D 0 1 = 1 ∨ LD D 0 1 = -1 := by
  have h := LD_mul D 0 1 0 1
  rw [show (0 : ℤ) * 0 - 1 * 1 = -1 * 1 by ring, show (0 : ℤ) * 1 + 1 * 0 = -1 * 0 by ring,
    LD_rat hD0 hfree (-1) (-1) ⟨0, by ring⟩, LD_one] at h
  obtain ⟨c, hc⟩ := LD_unit D 0 1
  obtain ⟨c', hc', ec⟩ := iU_red c
  rw [hc, ec] at h ⊢
  exact isU_sq_one c' hc' h.symm

theorem roddF_odd : ∀ f n : ℕ, roddF f n % 2 = 1
  | 0, _ => rfl
  | f + 1, n => by
    unfold roddF
    by_cases h : 2 ≤ n
    · simp only [if_pos h]
      have ih := roddF_odd f (n / lf n)
      split
      · rw [Nat.one_mul]; exact ih
      · rename_i hc
        have hl2 : lf n ≠ 2 := fun e => hc (Or.inl e)
        have hlp := lf_prime h
        have hodd := prime_odd hlp (by have := hlp.1; omega)
        rw [Nat.mul_mod, hodd, ih]
    · simp only [if_neg h]

theorem rD_odd (D : ℤ) : rD D % 2 = 1 := roddF_odd _ _

/-- `Λ(1 + i)² = Λ(2i) = Λ(i)`. -/
theorem LD_W1 {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    LD D 1 1 * LD D 1 1 = LD D 0 1 := by
  have h := LD_mul D 1 1 1 1
  have hr := rD_odd D
  rw [show (1 : ℤ) * 1 - 1 * 1 = 2 * 0 by ring, show (1 : ℤ) * 1 + 1 * 1 = 2 * 1 by ring,
    LD_rat hD0 hfree 2 ((rD D + 1) / 2 : ℕ) ⟨1, by
      have : 2 * ((rD D + 1) / 2) = rD D + 1 := by omega
      have h' : (2 : ℤ) * (((rD D + 1) / 2 : ℕ) : ℤ) = (rD D : ℤ) + 1 := by exact_mod_cast this
      linear_combination h'⟩] at h
  exact h.symm

/-! ## Conjugation: `P_D(x, −y) = conj P_D(x, y)` -/

theorem cj17_cj (z : GaussianInt) : cj17 (cj17 z) = z := Zsqrtd.ext rfl (by simp [cj17])

theorem cj17_pow (z : GaussianInt) : ∀ n : ℕ, cj17 (z ^ n) = cj17 z ^ n
  | 0 => rfl
  | n + 1 => by rw [pow_succ, cj17_mul, cj17_pow z n, pow_succ]

theorem cj17_int (k : ℤ) : cj17 (k : GaussianInt) = (k : GaussianInt) := Zsqrtd.ext (by simp [cj17]) (by simp [cj17])

theorem cj17_sub (z w : GaussianInt) : cj17 (z - w) = cj17 z - cj17 w :=
  Zsqrtd.ext (by simp [cj17]) (by simp [cj17]; ring)

theorem gN_cj (z : GaussianInt) : QT.gN (cj17 z) = QT.gN z := by unfold QT.gN cj17; simp

theorem b3_cj (l : ℕ) (z : GaussianInt) : b3 l (cj17 z) = cj17 (b3 l z) := by
  unfold b3; rw [cj17_mul, cj17_pow, cj17_pow, cj17_int, gN_cj]

theorem chiL3_conj {l : ℕ} (hl : IsPrime l) (h3m : l % 4 = 3) (x y : ℤ) :
    chiL3 l x (-y) = cj17 (chiL3 l x y) := by
  have h3 : 3 ≤ l := by have := hl.1; omega
  have hz : (⟨x, -y⟩ : GaussianInt) = cj17 ⟨x, y⟩ := rfl
  unfold chiL3
  rw [hz]
  by_cases hN : (l : ℤ) ∣ QT.gN ⟨x, y⟩
  · rw [chiK3_four hl h3m hN, chiK3_four hl h3m (by rw [gN_cj]; exact hN)]; rfl
  · obtain ⟨hc, w, hw⟩ := chiK3_spec hl h3m hN
    have G : GDvd l (b3 l (cj17 ⟨x, y⟩) - iU17 ((4 - chiK3 l ⟨x, y⟩) % 4)) := by
      refine ⟨cj17 w, ?_⟩
      rw [b3_cj, ← iU_cj4 _ hc, ← cj17_sub, hw, cj17_mul]
      congr 1
    rw [chiK3_of h3 (Nat.mod_lt _ (by decide)) G, iU_cj4 _ hc]

theorem chiO_conj (l : ℕ) (hl : IsPrime l) (h3 : 3 ≤ l) (x y : ℤ) : chiO l x (-y) = cj17 (chiO l x y) := by
  unfold chiO
  split
  · rename_i h1
    unfold chiL1
    rw [cj17_mul, cj17_cj, show x + -y * sqm1 l = x - y * sqm1 l by ring,
      show x - -y * sqm1 l = x + y * sqm1 l by ring, _root_.mul_comm]
  · rename_i h1
    exact chiL3_conj hl (by have := prime_odd hl h3; omega) x y

theorem oddNF_conj (x y : ℤ) : ∀ f n : ℕ, oddNF f n x (-y) = cj17 (oddNF f n x y)
  | 0, _ => rfl
  | f + 1, n => by
    unfold oddNF
    by_cases h : 2 ≤ n
    · simp only [if_pos h]
      rw [cj17_mul, oddNF_conj x y f]
      by_cases hl : lf n = 2
      · simp only [if_pos hl]; rfl
      · simp only [if_neg hl]
        have hlp := lf_prime h
        rw [chiO_conj _ hlp (by have := hlp.1; omega)]
    · simp only [if_neg h]; rfl

theorem P2_conj8 : ∀ e, e < 4 → ∀ a, a < 2 → ∀ x : ℕ, x < 8 → ∀ y : ℕ, y < 8 →
    P2 e a (x : ℤ) (((8 - y) % 8 : ℕ) : ℤ) = cj17 (P2 e a (x : ℤ) (y : ℤ)) := by decide +kernel

theorem P2_conj {e a : ℕ} (he : e < 4) (ha : a < 2) (x y : ℤ) : P2 e a x (-y) = cj17 (P2 e a x y) := by
  rw [P2_red e a x (-y), P2_red e a x y]
  have hyl : (y % 8).toNat < 8 := by omega
  have e1 : ((-y) % 8).toNat = (8 - (y % 8).toNat) % 8 := by omega
  rw [e1]
  exact P2_conj8 e he a ha _ (by omega) _ hyl

theorem PD_conj {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) (x y : ℤ) :
    PD D x (-y) = cj17 (PD D x y) := by
  rw [PD_dec, PD_dec, cj17_mul, P2_conj (eD_le hD0 hfree) (aD_lt D)]
  unfold LD LamN
  rw [oddNF_conj]

end TDLean.Millennium.BSD.QG

/-- info: 'TDLean.Millennium.BSD.QG.gaussD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.gaussD

/-- info: 'TDLean.Millennium.BSD.QG.PD_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.PD_conj

/-- info: 'TDLean.Millennium.BSD.QG.LD_i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.LD_i

/-- info: 'TDLean.Millennium.BSD.QG.LD_W1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.LD_W1
