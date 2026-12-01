/-
  TDLean.Millennium.BSDnTheta1 -- **the rotation by `1 + i` of the dual lattice coefficients for a general
  character table mod `M`** (the `CxBSDpQ2` argument with `χ_p` replaced by any `χ : ℕ → ℤ` on residues mod `M`),
  choice-free.

  * `chZN M χ x = χ(x mod M)` on integers, `ChiMul2N M χ`: `χ(2n) = χ(2) χ(n)`;
  * `TGN_md`, `TqGN_md`: on integer points the tables are a mod-4 part times `χ(a² + b²)`;
  * **`rotN_odd`**: `cUP (4M) (TqGN M χ) (2k+1) = 0`;
  * **`rotN_even`**: under `ChiMul2N M χ`, `cUP (4M) (TqGN M χ) (2k) = 4 χ(2) · cUP (4M) (TGN M χ) k`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDnFour3
import TDLean.Millennium.BSDnCont

namespace TDLean.Constructive

open Q

namespace Cx

/-- **`χ` on integers**. -/
abbrev chZN (M : Nat) (χ : Nat → Int) (x : Int) : Int := χ (x % (M : Int)).toNat

/-- The hypothesis `χ(2n) = χ(2) χ(n)`. -/
abbrev ChiMul2N (M : Nat) (χ : Nat → Int) : Prop := ∀ n : Int, chZN M χ (2 * n) = χ 2 * chZN M χ n

/-- `χ_p((r² + s²) mod p)` for the residues `r = a mod 4p`, `s = b mod 4p`. -/
theorem chiN_md {M : Nat} {χ : Nat → Int} (hp : 0 < M) (r s : Nat) (a b : Int) (hr : (r : Int) % (M : Int) = a % (M : Int))
    (hs : (s : Int) % (M : Int) = b % (M : Int)) :
    χ ((r * r + s * s) % M) = chZN M χ (a * a + b * b) := by
  unfold chZN
  congr 1
  have h1 := Int.emod_nonneg (a * a + b * b) (show (M : Int) ≠ 0 by omega)
  have h2 : (((r * r + s * s) % M : Nat) : Int) = ((r : Int) * r + (s : Int) * s) % (M : Int) := by
    rw [Int.natCast_mod]; push_cast; rfl
  have h3 := sqmodP (M : Int) _ _ _ _ hr hs
  rw [h3] at h2
  generalize (a * a + b * b) % (M : Int) = z at *
  omega

theorem chiN_md' {M : Nat} {χ : Nat → Int} (hp : 0 < M) (r s : Nat) (a b : Int) (hr : (r : Int) % (M : Int) = a % (M : Int))
    (hs : (s : Int) % (M : Int) = b % (M : Int)) :
    χ (((r % M) * (r % M) + (s % M) * (s % M)) % M) = chZN M χ (a * a + b * b) := by
  refine chiN_md hp _ _ a b ?_ ?_
  · rw [Int.natCast_mod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), hr]
  · rw [Int.natCast_mod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), hs]

/-- **The weight table on integer points.** -/
theorem TGN_md {M : Nat} {χ : Nat → Int} (hp : 0 < M) (a b : Int) :
    TGN M χ (mdP (4 * M) a) (mdP (4 * M) b) = P41 (m4P a) (m4P b) * chZN M χ (a * a + b * b) := by
  unfold TGN CGN
  rw [mdP_m4 hp, mdP_m4 hp, chiN_md' (χ := χ) hp _ _ a b (mdP_modp hp a) (mdP_modp hp b)]

/-- **The dual table on integer points.** -/
theorem TqGN_md {M : Nat} {χ : Nat → Int} (hp : 0 < M) (a b : Int) :
    TqGN M χ (mdP (4 * M) a) (mdP (4 * M) b) = gq41 (m4P a) (m4P b) * chZN M χ (a * a + b * b) := by
  unfold TqGN
  rw [mdP_m4 hp, mdP_m4 hp, chiN_md (χ := χ) hp _ _ a b (mdP_modp hp a) (mdP_modp hp b)]

/-! ## The weights on the lattice -/

/-- The rotated dual weight `Tq(a − b, a + b)·(a − b)`. -/
abbrev hqN (M : Nat) (χ : Nat → Int) (a b : Int) : Int := TqGN M χ (mdP (4 * M) (a - b)) (mdP (4 * M) (a + b)) * (a - b)

/-- The weight `T(a, b)·a`. -/
abbrev fqN (M : Nat) (χ : Nat → Int) (a b : Int) : Int := TGN M χ (mdP (4 * M) a) (mdP (4 * M) b) * a

theorem hqN_eq {M : Nat} {χ : Nat → Int} (hp : 0 < M) (hχ : ChiMul2N M χ) (a b : Int) :
    hqN M χ a b = χ 2 * chZN M χ (a * a + b * b) * hq4P a b := by
  unfold hqN hq4P
  rw [TqGN_md hp, show (a - b) * (a - b) + (a + b) * (a + b) = 2 * (a * a + b * b) by ring, hχ]
  ring

theorem fqN_eq {M : Nat} {χ : Nat → Int} (hp : 0 < M) (a b : Int) : fqN M χ a b = chZN M χ (a * a + b * b) * fq4P a b := by
  unfold fqN fq4P
  rw [TGN_md hp]
  ring

theorem symN_rot {M : Nat} {χ : Nat → Int} (hp : 0 < M) (hχ : ChiMul2N M χ) (a b : Int) :
    sym41 (hqN M χ) a b = (4 * χ 2) * sym41 (fqN M χ) a b := by
  have e1 : sym41 (hqN M χ) a b = sym41 (fun x y => (χ 2 * chZN M χ (x * x + y * y)) * hq4P x y) a b := by
    unfold sym41; simp only [hqN_eq hp hχ]
  have e2 : sym41 (fqN M χ) a b = sym41 (fun x y => chZN M χ (x * x + y * y) * fq4P x y) a b := by
    unfold sym41; simp only [fqN_eq hp]
  rw [e1, e2, sym41_K (fun n => χ 2 * chZN M χ n) hq4P, sym41_K (fun n => chZN M χ n) fq4P, sym4P_rot]
  ring

/-! ## Parity -/

/-- **The odd dual coefficients vanish.** -/
theorem rotN_odd {M : Nat} {χ : Nat → Int} (hp : 0 < M) (k : Nat) : cUP (4 * M) (TqGN M χ) (2 * k + 1) = 0 := by
  unfold cUP
  refine zbx41_zero fun a _ _ => zbx41_zero fun b _ _ => ?_
  by_cases h : a * a + b * b = ((2 * k + 1 : Nat) : Int)
  · rw [if_pos h, TqGN_md hp]
    have pa := sqpar41 a
    have pb := sqpar41 b
    have hne : m4P a % 2 ≠ m4P b % 2 := by
      unfold m4P
      generalize a * a = A at *; generalize b * b = B at *
      push_cast at h; omega
    rcases gq41_par _ (m4P_lt a) _ (m4P_lt b) with h' | h'
    · exact absurd h' hne
    · rw [h', Int.zero_mul, Int.zero_mul]
  · rw [if_neg h]

/-! ## The rotation `(a, b) ↦ (a − b, a + b)` -/

/-- The dual weight on the circle `m² + n² = 2k`. -/
abbrev XqN (M : Nat) (χ : Nat → Int) (k : Nat) (m n : Int) : Int :=
  if m * m + n * n = ((2 * k : Nat) : Int) then TqGN M χ (mdP (4 * M) m) (mdP (4 * M) n) * m else 0

theorem rotAN (M : Nat) (χ : Nat → Int) (k : Nat) (m n : Int) (hm1 : -((2 * k : Nat) : Int) ≤ m) (hm2 : m ≤ ((2 * k : Nat) : Int))
    (hn1 : -((2 * k : Nat) : Int) ≤ n) (hn2 : n ≤ ((2 * k : Nat) : Int)) :
    XqN M χ k m n = zbx41 (fun a => zbx41 (fun b => if a - b = m ∧ a + b = n then XqN M χ k m n else 0) (2 * k))
      (2 * k) := by
  by_cases h : m * m + n * n = ((2 * k : Nat) : Int)
  · have pm := sqpar41 m
    have pn := sqpar41 n
    have hpar : (m + n) % 2 = 0 := by
      generalize m * m = A at *; generalize n * n = B at *; push_cast at h; omega
    exact (pick2_41 _ m n (2 * k) hpar hm1 hm2 hn1 hn2).symm
  · have e : XqN M χ k m n = 0 := by unfold XqN; rw [if_neg h]
    rw [e]
    exact (zbx41_zero fun a _ _ => zbx41_zero fun b _ _ => by
      by_cases hc : a - b = m ∧ a + b = n
      · rw [if_pos hc]
      · rw [if_neg hc]).symm

theorem rotCN (M : Nat) (χ : Nat → Int) (k : Nat) (a b : Int) :
    zbx41 (fun m => zbx41 (fun n => if a - b = m ∧ a + b = n then XqN M χ k m n else 0) (2 * k)) (2 * k) =
      XqN M χ k (a - b) (a + b) := by
  by_cases hin : (-((2 * k : Nat) : Int) ≤ a - b ∧ a - b ≤ ((2 * k : Nat) : Int)) ∧
      (-((2 * k : Nat) : Int) ≤ a + b ∧ a + b ≤ ((2 * k : Nat) : Int))
  · rw [zbx41_congr (g := fun m => if m = a - b then XqN M χ k m (a + b) else 0) fun m _ _ => by
      beta_reduce
      by_cases hm : m = a - b
      · rw [if_pos hm]
        rw [zbx41_congr (g := fun n => if n = a + b then XqN M χ k m n else 0) fun n _ _ => by
          beta_reduce
          by_cases hn : n = a + b
          · rw [if_pos hn, if_pos ⟨hm.symm, hn.symm⟩]
          · rw [if_neg hn, if_neg (fun h => hn h.2.symm)]]
        exact zbx41_pick (fun n => XqN M χ k m n) hin.2.1 hin.2.2
      · rw [if_neg hm]
        exact zbx41_zero fun n _ _ => by rw [if_neg (fun h => hm h.1.symm)]]
    exact zbx41_pick (fun m => XqN M χ k m (a + b)) hin.1.1 hin.1.2
  · have hX : XqN M χ k (a - b) (a + b) = 0 := by
      unfold XqN
      refine if_neg fun h => ?_
      have h' : (a + b) * (a + b) + (a - b) * (a - b) = ((2 * k : Nat) : Int) := by rw [Int.add_comm]; exact h
      by_cases p1 : -((2 * k : Nat) : Int) ≤ a - b
      · by_cases p2 : a - b ≤ ((2 * k : Nat) : Int)
        · by_cases p3 : -((2 * k : Nat) : Int) ≤ a + b
          · by_cases p4 : a + b ≤ ((2 * k : Nat) : Int)
            · exact hin ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
            · exact big41 _ _ _ (Or.inl (Int.not_le.mp p4)) h'
          · exact big41 _ _ _ (Or.inr (Int.not_le.mp p3)) h'
        · exact big41 _ _ _ (Or.inl (Int.not_le.mp p2)) h
      · exact big41 _ _ _ (Or.inr (Int.not_le.mp p1)) h
    rw [hX]
    exact zbx41_zero fun m h1 h2 => zbx41_zero fun n h3 h4 => by
      rw [if_neg (fun h => hin ⟨⟨by rw [h.1]; exact h1, by rw [h.1]; exact h2⟩,
        ⟨by rw [h.2]; exact h3, by rw [h.2]; exact h4⟩⟩)]

/-- **The dual coefficient at `2k` is the circle sum of the rotated weight.** -/
theorem rotN_box (M : Nat) (χ : Nat → Int) (k : Nat) : cUP (4 * M) (TqGN M χ) (2 * k) = S41 k (hqN M χ) := by
  have e0 : cUP (4 * M) (TqGN M χ) (2 * k) = zbx41 (fun m => zbx41 (fun n => XqN M χ k m n) (2 * k)) (2 * k) := rfl
  rw [e0]
  rw [zbx41_congr (g := fun m => zbx41 (fun n => zbx41 (fun a => zbx41 (fun b =>
      if a - b = m ∧ a + b = n then XqN M χ k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun m h1 h2 =>
    zbx41_congr fun n h3 h4 => rotAN M χ k m n h1 h2 h3 h4]
  rw [zbx41_congr (g := fun m => zbx41 (fun a => zbx41 (fun n => zbx41 (fun b =>
      if a - b = m ∧ a + b = n then XqN M χ k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun m _ _ =>
    zbx41_comm (fun n a => zbx41 (fun b => if a - b = m ∧ a + b = n then XqN M χ k m n else 0) (2 * k)) _ _]
  rw [zbx41_comm (fun m a => zbx41 (fun n => zbx41 (fun b =>
      if a - b = m ∧ a + b = n then XqN M χ k m n else 0) (2 * k)) (2 * k))]
  rw [zbx41_congr (g := fun a => zbx41 (fun m => zbx41 (fun b => zbx41 (fun n =>
      if a - b = m ∧ a + b = n then XqN M χ k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun a _ _ =>
    zbx41_congr fun m _ _ => zbx41_comm (fun n b => if a - b = m ∧ a + b = n then XqN M χ k m n else 0) _ _]
  rw [zbx41_congr (g := fun a => zbx41 (fun b => zbx41 (fun m => zbx41 (fun n =>
      if a - b = m ∧ a + b = n then XqN M χ k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun a _ _ =>
    zbx41_comm (fun m b => zbx41 (fun n => if a - b = m ∧ a + b = n then XqN M χ k m n else 0) (2 * k)) _ _]
  rw [zbx41_congr (g := fun a => zbx41 (fun b => if a * a + b * b = (k : Int) then hqN M χ a b else 0) (2 * k))
    fun a _ _ => zbx41_congr fun b _ _ => by
      rw [rotCN]
      unfold XqN
      have e : (a - b) * (a - b) + (a + b) * (a + b) = 2 * (a * a + b * b) := by ring
      rw [e]
      by_cases h : a * a + b * b = (k : Int)
      · rw [if_pos (by push_cast; omega), if_pos h]
      · rw [if_neg (by push_cast; omega), if_neg h]]
  unfold S41
  have hk : k ≤ 2 * k := by omega
  rw [zbx41_congr (g := fun a => zbx41 (fun b => if a * a + b * b = (k : Int) then hqN M χ a b else 0) k)
    fun a _ _ => zbx41_ext hk fun b hb => by
      have := sq_ge41 b (by omega); have := sq_nn41 a
      rw [if_neg (by generalize a * a = A at *; generalize b * b = B at *; omega)]]
  exact zbx41_ext hk fun a ha => zbx41_zero fun b _ _ => by
    have := sq_ge41 a (by omega); have := sq_nn41 b
    rw [if_neg (by generalize a * a = A at *; generalize b * b = B at *; omega)]

/-- **The even dual coefficients**: `cUP (4p) (TqGN M χ) (2k) = 4 χ_p(2) · cUP (4p) (TGN M χ) k`. -/
theorem rotN_even {M : Nat} {χ : Nat → Int} (hp : 0 < M) (hχ : ChiMul2N M χ) (k : Nat) :
    cUP (4 * M) (TqGN M χ) (2 * k) = (4 * χ 2) * cUP (4 * M) (TGN M χ) k := by
  rw [rotN_box]
  have e1 := S41_sym k (hqN M χ)
  have e2 := S41_sym k (fqN M χ)
  have e3 : S41 k (sym41 (hqN M χ)) = (4 * χ 2) * S41 k (sym41 (fqN M χ)) := by
    rw [S41_congr k (g := fun a b => (4 * χ 2) * sym41 (fqN M χ) a b) (symN_rot hp hχ), S41_mul]
  have e4 : cUP (4 * M) (TGN M χ) k = S41 k (fqN M χ) := rfl
  rw [e4]
  rw [e1, e2] at e3
  generalize S41 k (hqN M χ) = X at *
  generalize S41 k (fqN M χ) = Y at *
  generalize χ 2 = c at *
  have : 8 * X = 8 * ((4 * c) * Y) := by rw [e3]; ring
  generalize (4 * c) * Y = Z at *
  omega

end Cx

end TDLean.Constructive
