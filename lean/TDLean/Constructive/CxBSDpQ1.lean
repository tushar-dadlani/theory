/-
  TDLean.Constructive.CxBSDpQ1 -- **BSD for `E_p : y² = x³ − p²x`: the coefficients of the class-sum products, for
  a variable modulus `N`** (generic analogue of `CxBSD41Q1` + `CxBSD41Q3`), choice-free.

  UNCONDITIONAL, finite (`Int`-valued sums `chIsum`). For any modulus `N > 0` (later `N = 4p`):
  * residues `Cx.mdP N a = a mod N` (`mdP_lt`, `mdP_natc`, `mdP_neg_iff`);
  * `oSP N r n = Σ_{a² = n, a ≡ r (N)} a`, `eSP N s n = #{b : b² = n, b ≡ s (N)}`, the Cauchy coefficients
    `CUP N U n` of `Σ_{r,s<N} U(r,s) O_r E_s` and the lattice coefficient
    `cUP N U n = Σ_{a² + b² = n} U(a mod N, b mod N)·a`; **`Cx.CUP_eq`**: `CUP N U n = cUP N U n`;
  * **`Cx.eSP_split`**, **`Cx.oSP_split`**: the two-sided class coefficients are the one-sided ones of the classes
    `c` and `−c` (and the constant `1` of the class `0`), matching `Cx.Ecl41 (N − 1)`, `Cx.Ocl41 (N − 1)`;
  * `Cx.cUP_bd`: `|cUP N U n| ≤ (2n+1)² n` for tables `|U| ≤ 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDpDefs
import TDLean.Constructive.CxBSD41Q3

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## Residues mod `N` -/

/-- `a mod N` as a natural number. -/
abbrev mdP (N : Nat) (a : Int) : Nat := (a % (N : Int)).toNat

theorem mdP_lt {N : Nat} (hN : 0 < N) (a : Int) : mdP N a < N := by
  have h1 := Int.emod_nonneg a (show (N : Int) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos a (show (0 : Int) < N by omega)
  unfold mdP
  generalize a % (N : Int) = r at *
  omega

theorem mdP_cast {N : Nat} (hN : 0 < N) (a : Int) : ((mdP N a : Nat) : Int) = a % (N : Int) := by
  have h1 := Int.emod_nonneg a (show (N : Int) ≠ 0 by omega)
  unfold mdP
  generalize a % (N : Int) = r at *
  omega

theorem mdP_natc (N i : Nat) : mdP N (i : Int) = i % N := by
  unfold mdP
  rw [← Int.natCast_emod]
  rfl

theorem mdP_zero (N : Nat) : mdP N 0 = 0 := by
  have := mdP_natc N 0
  rw [Nat.zero_mod] at this
  exact this

/-- `(−x) mod N = (N − x mod N) mod N`. -/
theorem mdP_neg {N : Nat} (hN : 0 < N) (x : Int) : mdP N (-x) = (N - mdP N x) % N := by
  have h1 := Int.emod_nonneg x (show (N : Int) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos x (show (0 : Int) < N by omega)
  have hx := Int.emod_add_mul_ediv x (N : Int)
  have e1 : -x = -(x % (N : Int)) + (N : Int) * (-(x / (N : Int))) := by
    have : (N : Int) * (-(x / (N : Int))) = -((N : Int) * (x / (N : Int))) := by iring
    rw [this]; omega
  have e2 : (-x) % (N : Int) = (-(x % (N : Int))) % (N : Int) := by
    rw [e1, Int.add_mul_emod_self_left]
  have e3 := mdP_cast hN x
  unfold mdP
  rw [e2]
  unfold mdP at e3
  generalize x % (N : Int) = r at *
  by_cases hr : r = 0
  · subst hr
    have : (N - (0 : Int).toNat) % N = 0 := by
      show (N - 0) % N = 0
      rw [Nat.sub_zero, Nat.mod_self]
    rw [this]; rfl
  · have e4 : -r = ((N : Int) - r) + (N : Int) * (-1) := by iring
    have e5 : (-r) % (N : Int) = (N : Int) - r := by
      rw [e4, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [e5]
    have e6 : (N - r.toNat) % N = N - r.toNat := Nat.mod_eq_of_lt (by omega)
    rw [e6]
    omega

/-- The class of `−(i+1)`. -/
theorem mdP_neg_iff {N : Nat} (hN : 0 < N) (i s : Nat) (hs : s < N) :
    mdP N (-((i : Int) + 1)) = s ↔ (i + 1) % N = (N - s) % N := by
  have e : ((i : Int) + 1) = ((i + 1 : Nat) : Int) := by push_cast; rfl
  rw [e, mdP_neg hN, mdP_natc]
  have hm := Nat.mod_lt (i + 1) hN
  generalize (i + 1) % N = m at *
  by_cases hm0 : m = 0
  · subst hm0
    rw [Nat.sub_zero, Nat.mod_self]
    by_cases hs0 : s = 0
    · subst hs0; rw [Nat.sub_zero, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (show N - s < N by omega)]; constructor <;> intro h <;> omega
  · rw [Nat.mod_eq_of_lt (show N - m < N by omega)]
    by_cases hs0 : s = 0
    · subst hs0; rw [Nat.sub_zero, Nat.mod_self]; constructor <;> intro h <;> omega
    · rw [Nat.mod_eq_of_lt (show N - s < N by omega)]; constructor <;> intro h <;> omega

/-! ## Coefficients -/

/-- `Σ_{a² = n, a ≡ r (N)} a`. -/
def oSP (N r n : Nat) : Int := zbx41 (fun a => if a * a = (n : Int) ∧ mdP N a = r then a else 0) n

/-- `#{b : b² = n, b ≡ s (N)}`. -/
def eSP (N s n : Nat) : Int := zbx41 (fun b => if b * b = (n : Int) ∧ mdP N b = s then 1 else 0) n

/-- The coefficients of `Σ_{r,s<N} U(r,s) O_r E_s` (Cauchy products). -/
def CUP (N : Nat) (U : Nat → Nat → Int) (n : Nat) : Int :=
  chIsum (fun r => chIsum (fun s => U r s * chIsum (fun d => oSP N r d * eSP N s (n - d)) (n + 1)) N) N

/-- **The lattice coefficient** `Σ_{a² + b² = n} U(a mod N, b mod N)·a`. -/
def cUP (N : Nat) (U : Nat → Nat → Int) (n : Nat) : Int :=
  zbx41 (fun a => zbx41 (fun b => if a * a + b * b = (n : Int) then U (mdP N a) (mdP N b) * a else 0) n) n

theorem cPL_eq (p n : Nat) : cPL p n = cUP (4 * p) (TP p) n := rfl

theorem oSP_ext (N r : Nat) {d n : Nat} (h : d ≤ n) :
    oSP N r d = zbx41 (fun a => if a * a = (d : Int) ∧ mdP N a = r then a else 0) n := by
  unfold oSP
  refine (zbx41_ext h fun a ha => ?_).symm
  have := sq_ge41 a (by omega)
  rw [if_neg (by omega)]

theorem eSP_ext (N s : Nat) {d n : Nat} (h : d ≤ n) :
    eSP N s d = zbx41 (fun b => if b * b = (d : Int) ∧ mdP N b = s then 1 else 0) n := by
  unfold eSP
  refine (zbx41_ext h fun b hb => ?_).symm
  have := sq_ge41 b (by omega)
  rw [if_neg (by omega)]

theorem dsumP (N n r s : Nat) (a b : Int) :
    chIsum (fun d => (if a * a = (d : Int) ∧ mdP N a = r then a else 0) *
      (if b * b = ((n - d : Nat) : Int) ∧ mdP N b = s then 1 else 0)) (n + 1) =
    (if a * a + b * b = (n : Int) ∧ mdP N a = r ∧ mdP N b = s then a else 0) := by
  have ha := sq_nn41 a
  have hb := sq_nn41 b
  generalize a * a = A at *
  generalize b * b = B at *
  rw [cs41_congr (g := fun d => if d = A.toNat then
      (if A + B = (n : Int) ∧ mdP N a = r ∧ mdP N b = s then a else 0) else 0) fun d hd => by
    try dsimp only
    by_cases hdA : d = A.toNat
    · rw [if_pos hdA]
      by_cases hc : A + B = (n : Int) ∧ mdP N a = r ∧ mdP N b = s
      · rw [if_pos hc, if_pos ⟨by omega, hc.2.1⟩, if_pos ⟨by omega, hc.2.2⟩, Int.mul_one]
      · rw [if_neg hc]
        by_cases h1 : A = (d : Int) ∧ mdP N a = r
        · rw [if_pos h1, if_neg (fun h2 => hc ⟨by omega, h1.2, h2.2⟩), Int.mul_zero]
        · rw [if_neg h1, Int.zero_mul]
    · rw [if_neg hdA, if_neg (fun h1 => hdA (by omega)), Int.zero_mul]]
  by_cases hA : A.toNat < n + 1
  · exact cs41_pick (fun _ => if A + B = (n : Int) ∧ mdP N a = r ∧ mdP N b = s then a else 0) hA
  · rw [cs41_pick0 _ (by omega), if_neg (by omega)]

theorem rsumP {N : Nat} (hN : 0 < N) (U : Nat → Nat → Int) (n : Nat) (a b : Int) :
    chIsum (fun r => chIsum (fun s => U r s *
      (if a * a + b * b = (n : Int) ∧ mdP N a = r ∧ mdP N b = s then a else 0)) N) N =
    (if a * a + b * b = (n : Int) then U (mdP N a) (mdP N b) * a else 0) := by
  by_cases hn : a * a + b * b = (n : Int)
  · rw [if_pos hn]
    rw [cs41_congr (g := fun r => if r = mdP N a then U r (mdP N b) * a else 0) fun r _ => by
      try dsimp only
      by_cases hr : r = mdP N a
      · rw [if_pos hr]
        rw [cs41_congr (g := fun s => if s = mdP N b then U r s * a else 0) fun s _ => by
          try dsimp only
          by_cases hs : s = mdP N b
          · rw [if_pos hs, if_pos ⟨hn, hr.symm, hs.symm⟩]
          · rw [if_neg hs, if_neg (fun h => hs h.2.2.symm), Int.mul_zero]]
        exact cs41_pick (fun s => U r s * a) (mdP_lt hN b)
      · rw [if_neg hr]
        exact cs41_zero fun s _ => by rw [if_neg (fun h => hr h.2.1.symm), Int.mul_zero]]
    exact cs41_pick (fun r => U r (mdP N b) * a) (mdP_lt hN a)
  · rw [if_neg hn]
    exact cs41_zero fun r _ => cs41_zero fun s _ => by rw [if_neg (fun h => hn h.1), Int.mul_zero]

/-- **The coefficients of the class-sum products are the lattice coefficients.** -/
theorem CUP_eq {N : Nat} (hN : 0 < N) (U : Nat → Nat → Int) (n : Nat) : CUP N U n = cUP N U n := by
  unfold CUP cUP
  have hd : ∀ r s, chIsum (fun d => oSP N r d * eSP N s (n - d)) (n + 1) =
      zbx41 (fun a => zbx41 (fun b => if a * a + b * b = (n : Int) ∧ mdP N a = r ∧ mdP N b = s then a else 0) n) n := by
    intro r s
    rw [cs41_congr (g := fun d => zbx41 (fun a => zbx41 (fun b =>
        (if a * a = (d : Int) ∧ mdP N a = r then a else 0) *
        (if b * b = ((n - d : Nat) : Int) ∧ mdP N b = s then 1 else 0)) n) n) fun d hd => by
      rw [oSP_ext N r (show d ≤ n by omega), eSP_ext N s (show n - d ≤ n by omega), zbx41_prod]]
    unfold zbx41
    rw [cs41_comm]
    refine cs41_congr fun i _ => ?_
    rw [cs41_comm]
    exact cs41_congr fun j _ => dsumP N n r s _ _
  rw [cs41_congr (g := fun r => chIsum (fun s => zbx41 (fun a => zbx41 (fun b => U r s *
      (if a * a + b * b = (n : Int) ∧ mdP N a = r ∧ mdP N b = s then a else 0)) n) n) N) fun r _ =>
    cs41_congr fun s _ => by rw [hd r s, ← zbx41_mul]; exact zbx41_congr fun a _ _ => by rw [← zbx41_mul]]
  rw [cs41_congr (g := fun r => zbx41 (fun a => chIsum (fun s => zbx41 (fun b => U r s *
      (if a * a + b * b = (n : Int) ∧ mdP N a = r ∧ mdP N b = s then a else 0)) n) N) n) fun r _ => by
    rw [zbx41_cs (fun s a => zbx41 (fun b => U r s *
      (if a * a + b * b = (n : Int) ∧ mdP N a = r ∧ mdP N b = s then a else 0)) n)]]
  rw [zbx41_cs]
  refine zbx41_congr fun a _ _ => ?_
  rw [cs41_congr (g := fun r => zbx41 (fun b => chIsum (fun s => U r s *
      (if a * a + b * b = (n : Int) ∧ mdP N a = r ∧ mdP N b = s then a else 0)) N) n) fun r _ => by
    rw [zbx41_cs (fun s b => U r s * (if a * a + b * b = (n : Int) ∧ mdP N a = r ∧ mdP N b = s then a else 0))]]
  rw [zbx41_cs]
  exact zbx41_congr fun b _ _ => rsumP hN U n a b

/-! ## The one-sided split -/

theorem eSP_split {N : Nat} (hN : 0 < N) (s : Nat) (hs : s < N) (n : Nat) :
    eSP N s n = (if s = 0 ∧ n = 0 then 1 else 0) + pw41 (wcl41 (N - 1) s) n +
      pw41 (wcl41 (N - 1) (cng41 (N - 1) s)) n := by
  have hN1 : N - 1 + 1 = N := by omega
  unfold eSP pw41
  rw [zbx41_split3]
  congr 1
  congr 1
  · by_cases h : s = 0 ∧ n = 0
    · rw [if_pos h, if_pos ⟨by omega, by rw [mdP_zero]; exact h.1.symm⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨by have := h'.2; rw [mdP_zero] at this; omega, by omega⟩)]
  · refine cs41_congr fun i _ => ?_
    unfold wcl41
    rw [hN1]
    have em : mdP N ((i : Int) + 1) = (i + 1) % N := by
      rw [show ((i : Int) + 1) = ((i + 1 : Nat) : Int) by push_cast; rfl, mdP_natc]
    by_cases h1 : (i + 1) ^ 2 = n
    · have h1' : ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) := by rw [← h1]; push_cast; iring
      rw [if_pos h1]
      by_cases h2 : (i + 1) % N = s
      · rw [if_pos h2, if_pos ⟨h1', by rw [em]; exact h2⟩]
      · rw [if_neg h2, if_neg (fun h' => h2 (by rw [← em]; exact h'.2))]
    · have h1' : ¬ ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) := fun h' => h1 (by
        have : (((i + 1) ^ 2 : Nat) : Int) = (n : Int) := by push_cast; rw [← h']; iring
        omega)
      rw [if_neg h1, if_neg (fun h' => h1' h'.1)]
  · refine cs41_congr fun i _ => ?_
    unfold wcl41 cng41
    rw [hN1]
    have em := mdP_neg_iff hN i s hs
    by_cases h1 : (i + 1) ^ 2 = n
    · have h1' : -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) := by rw [← h1]; push_cast; iring
      rw [if_pos h1]
      by_cases h2 : (i + 1) % N = (N - s) % N
      · rw [if_pos h2, if_pos ⟨h1', em.mpr h2⟩]
      · rw [if_neg h2, if_neg (fun h' => h2 (em.mp h'.2))]
    · have h1' : ¬ -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) := fun h' => h1 (by
        have : (((i + 1) ^ 2 : Nat) : Int) = (n : Int) := by push_cast; rw [← h']; iring
        omega)
      rw [if_neg h1, if_neg (fun h' => h1' h'.1)]

theorem oSP_split {N : Nat} (hN : 0 < N) (r : Nat) (hr : r < N) (n : Nat) :
    oSP N r n = pw41 (wm41 (wcl41 (N - 1) r)) n - pw41 (wm41 (wcl41 (N - 1) (cng41 (N - 1) r))) n := by
  have hN1 : N - 1 + 1 = N := by omega
  unfold oSP pw41
  rw [zbx41_split3]
  have e0 : (if (0 : Int) * 0 = (n : Int) ∧ mdP N 0 = r then (0 : Int) else 0) = 0 := by
    by_cases h : (0 : Int) * 0 = (n : Int) ∧ mdP N 0 = r
    · rw [if_pos h]
    · rw [if_neg h]
  rw [e0, Int.zero_add, Int.sub_eq_add_neg, Int.neg_eq_neg_one_mul, ← cs41_mul]
  congr 1
  · refine cs41_congr fun i _ => ?_
    unfold wm41 wcl41
    rw [hN1]
    have em : mdP N ((i : Int) + 1) = (i + 1) % N := by
      rw [show ((i : Int) + 1) = ((i + 1 : Nat) : Int) by push_cast; rfl, mdP_natc]
    by_cases h1 : (i + 1) ^ 2 = n
    · have h1' : ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) := by rw [← h1]; push_cast; iring
      rw [if_pos h1]
      by_cases h2 : (i + 1) % N = r
      · rw [if_pos h2, if_pos ⟨h1', by rw [em]; exact h2⟩]; push_cast; iring
      · rw [if_neg h2, if_neg (fun h' => h2 (by rw [← em]; exact h'.2)), Int.zero_mul]
    · have h1' : ¬ ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) := fun h' => h1 (by
        have : (((i + 1) ^ 2 : Nat) : Int) = (n : Int) := by push_cast; rw [← h']; iring
        omega)
      rw [if_neg h1, if_neg (fun h' => h1' h'.1)]
  · refine cs41_congr fun i _ => ?_
    unfold wm41 wcl41 cng41
    rw [hN1]
    have em := mdP_neg_iff hN i r hr
    by_cases h1 : (i + 1) ^ 2 = n
    · have h1' : -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) := by rw [← h1]; push_cast; iring
      rw [if_pos h1]
      by_cases h2 : (i + 1) % N = (N - r) % N
      · rw [if_pos h2, if_pos ⟨h1', em.mpr h2⟩]; push_cast; iring
      · rw [if_neg h2, if_neg (fun h' => h2 (em.mp h'.2))]
        iring
    · have h1' : ¬ -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) := fun h' => h1 (by
        have : (((i + 1) ^ 2 : Nat) : Int) = (n : Int) := by push_cast; rw [← h']; iring
        omega)
      rw [if_neg h1, if_neg (fun h' => h1' h'.1)]; iring

/-! ## Bounds -/

/-- **`|cUP N U n| ≤ (2n+1)² n`** for a table bounded by `1`. -/
theorem cUP_bd {N : Nat} (hN : 0 < N) (U : Nat → Nat → Int) (hU : ∀ r, r < N → ∀ s, s < N → (U r s).natAbs ≤ 1)
    (n : Nat) : (cUP N U n).natAbs ≤ (2 * n + 1) * ((2 * n + 1) * n) := by
  unfold cUP
  refine zbx41_abs fun a ha1 ha2 => zbx41_abs fun b _ _ => ?_
  by_cases h : a * a + b * b = (n : Int)
  · rw [if_pos h, Int.natAbs_mul]
    have h1 := hU _ (mdP_lt hN a) _ (mdP_lt hN b)
    have h2 : a.natAbs ≤ n := by omega
    calc (U (mdP N a) (mdP N b)).natAbs * a.natAbs ≤ 1 * n := Nat.mul_le_mul h1 h2
      _ = n := Nat.one_mul n
  · rw [if_neg h]; exact Nat.zero_le _

end Cx

end TDLean.Constructive
