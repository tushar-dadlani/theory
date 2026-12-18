/-
  TDLean.Constructive.CxBSD41Q2 -- **BSD rank 2, `y² = x³ − 1681x`: the rotation by `1 + i` of the dual lattice
  coefficients** (theta function of conductor 53792, step Q2), choice-free.

  UNCONDITIONAL, finite. For the weight table `T41` and the dual table `Tq41` (`CxBSD41Defs`):
  * `Cx.tq41_par`: `Tq41(r, s) = 0` unless `r ≡ s (mod 2)` (a table check), so **`Cx.rot41_odd`**:
    `cU41 Tq41 (2k+1) = 0`;
  * the dual lattice points `(m, n)` with `m² + n² = 2k` are `(a − b, a + b)` with `a² + b² = k` (`m + in = (1+i)(a + ib)`,
    `Cx.rot41_box`), and the sum over the circle is invariant under the eight symmetries `(±a, ±b)`, `(±b, ±a)`
    (`Cx.S41_negA`, `Cx.S41_negB`, `Cx.S41_swap`); the symmetrised weights agree up to the factor `4`
    (`Cx.rot41_tab`, a table check on `(ℤ/164)²`), so **`Cx.rot41_even`**: `cU41 Tq41 (2k) = 4·cU41 T41 k`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Q1

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## Table checks -/

theorem tq41_par : ∀ r, r < 164 → ∀ s, s < 164 → r % 2 = s % 2 ∨ Tq41 r s = 0 := by decide +kernel

abbrev U1q41 (r s : Nat) : Nat := (r + (164 - s)) % 164
abbrev U2q41 (r s : Nat) : Nat := (r + s) % 164
abbrev U3q41 (r s : Nat) : Nat := ((164 - r) % 164 + (164 - s)) % 164
abbrev U4q41 (r s : Nat) : Nat := (s + (164 - r)) % 164
abbrev V1q41 (r : Nat) : Nat := (164 - r) % 164

/-- The `a`-coefficient of the symmetrised rotated weight. -/
def Ah41 (r s : Nat) : Int :=
  Tq41 (U1q41 r s) (U2q41 r s) - Tq41 (U3q41 r s) (U4q41 r s) + Tq41 (U2q41 r s) (U1q41 r s) - Tq41 (U4q41 r s) (U3q41 r s)
    - Tq41 (U4q41 r s) (U2q41 r s) - Tq41 (U3q41 r s) (U1q41 r s) + Tq41 (U2q41 r s) (U4q41 r s) + Tq41 (U1q41 r s) (U3q41 r s)

/-- The `b`-coefficient of the symmetrised rotated weight. -/
def Bh41 (r s : Nat) : Int :=
  -Tq41 (U1q41 r s) (U2q41 r s) - Tq41 (U3q41 r s) (U4q41 r s) + Tq41 (U2q41 r s) (U1q41 r s) + Tq41 (U4q41 r s) (U3q41 r s)
    + Tq41 (U4q41 r s) (U2q41 r s) - Tq41 (U3q41 r s) (U1q41 r s) + Tq41 (U2q41 r s) (U4q41 r s) - Tq41 (U1q41 r s) (U3q41 r s)

/-- The `a`-coefficient of the symmetrised weight. -/
def Af41 (r s : Nat) : Int := T41 r s - T41 (V1q41 r) s + T41 r (V1q41 s) - T41 (V1q41 r) (V1q41 s)

/-- The `b`-coefficient of the symmetrised weight. -/
def Bf41 (r s : Nat) : Int := T41 s r - T41 (V1q41 s) r + T41 s (V1q41 r) - T41 (V1q41 s) (V1q41 r)

theorem rot41_tab : ∀ r, r < 164 → ∀ s, s < 164 → Ah41 r s = 4 * Af41 r s ∧ Bh41 r s = 4 * Bf41 r s := by
  decide +kernel

/-! ## Residue arithmetic -/

theorem md41_1 (a b : Int) : md164 (a - b) = U1q41 (md164 a) (md164 b) := by unfold md164 U1q41; omega
theorem md41_2 (a b : Int) : md164 (a + b) = U2q41 (md164 a) (md164 b) := by unfold md164 U2q41; omega
theorem md41_3 (a b : Int) : md164 (-a - b) = U3q41 (md164 a) (md164 b) := by unfold md164 U3q41; omega
theorem md41_4 (a b : Int) : md164 (-a + b) = U4q41 (md164 a) (md164 b) := by unfold md164 U4q41; omega
theorem md41_5 (a b : Int) : md164 (a - -b) = U2q41 (md164 a) (md164 b) := by unfold md164 U2q41; omega
theorem md41_6 (a b : Int) : md164 (a + -b) = U1q41 (md164 a) (md164 b) := by unfold md164 U1q41; omega
theorem md41_7 (a b : Int) : md164 (-a - -b) = U4q41 (md164 a) (md164 b) := by unfold md164 U4q41; omega
theorem md41_8 (a b : Int) : md164 (-a + -b) = U3q41 (md164 a) (md164 b) := by unfold md164 U3q41; omega
theorem md41_9 (a b : Int) : md164 (b - a) = U4q41 (md164 a) (md164 b) := by unfold md164 U4q41; omega
theorem md41_10 (a b : Int) : md164 (b + a) = U2q41 (md164 a) (md164 b) := by unfold md164 U2q41; omega
theorem md41_11 (a b : Int) : md164 (-b - a) = U3q41 (md164 a) (md164 b) := by unfold md164 U3q41; omega
theorem md41_12 (a b : Int) : md164 (-b + a) = U1q41 (md164 a) (md164 b) := by unfold md164 U1q41; omega
theorem md41_13 (a b : Int) : md164 (b - -a) = U2q41 (md164 a) (md164 b) := by unfold md164 U2q41; omega
theorem md41_14 (a b : Int) : md164 (b + -a) = U4q41 (md164 a) (md164 b) := by unfold md164 U4q41; omega
theorem md41_15 (a b : Int) : md164 (-b - -a) = U1q41 (md164 a) (md164 b) := by unfold md164 U1q41; omega
theorem md41_16 (a b : Int) : md164 (-b + -a) = U3q41 (md164 a) (md164 b) := by unfold md164 U3q41; omega
theorem md41_41 (a : Int) : md164 (-a) = V1q41 (md164 a) := by unfold md164 V1q41; omega

/-! ## The weights and their symmetrisations -/

/-- The rotated dual weight `h(a, b) = Tq41(a − b, a + b)·(a − b)`. -/
abbrev hq41 (a b : Int) : Int := Tq41 (md164 (a - b)) (md164 (a + b)) * (a - b)

/-- The weight `f(a, b) = T41(a, b)·a`. -/
abbrev fq41 (a b : Int) : Int := T41 (md164 a) (md164 b) * a

/-- The sum over the eight symmetries. -/
abbrev sym41 (f : Int → Int → Int) (a b : Int) : Int :=
  f a b + f (-a) b + f a (-b) + f (-a) (-b) + f b a + f (-b) a + f b (-a) + f (-b) (-a)

theorem hsym41 (a b : Int) : sym41 hq41 a b = Ah41 (md164 a) (md164 b) * a + Bh41 (md164 a) (md164 b) * b := by
  unfold sym41 hq41 Ah41 Bh41
  rw [md41_1, md41_2, md41_3, md41_4, md41_5, md41_6, md41_7, md41_8, md41_9, md41_10, md41_11, md41_12,
    md41_13, md41_14, md41_15, md41_16]
  iring

theorem fsym41 (a b : Int) : sym41 fq41 a b = Af41 (md164 a) (md164 b) * a + Bf41 (md164 a) (md164 b) * b := by
  unfold sym41 fq41 Af41 Bf41
  rw [md41_41, md41_41]
  iring

theorem sym41_rot (a b : Int) : sym41 hq41 a b = 4 * sym41 fq41 a b := by
  rw [hsym41, fsym41]
  obtain ⟨h1, h2⟩ := rot41_tab _ (md164_lt a) _ (md164_lt b)
  rw [h1, h2]; iring

/-! ## Sums over the circle `a² + b² = k` -/

/-- `Σ_{a² + b² = k} f(a, b)`. -/
def S41 (k : Nat) (f : Int → Int → Int) : Int :=
  zbx41 (fun a => zbx41 (fun b => if a * a + b * b = (k : Int) then f a b else 0) k) k

theorem S41_add (k : Nat) (f g : Int → Int → Int) : S41 k (fun a b => f a b + g a b) = S41 k f + S41 k g := by
  unfold S41
  rw [← zbx41_add]
  refine zbx41_congr fun a _ _ => ?_
  rw [← zbx41_add]
  refine zbx41_congr fun b _ _ => ?_
  by_cases h : a * a + b * b = (k : Int)
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h]; rfl

theorem S41_mul (k : Nat) (c : Int) (f : Int → Int → Int) : S41 k (fun a b => c * f a b) = c * S41 k f := by
  unfold S41
  rw [← zbx41_mul]
  refine zbx41_congr fun a _ _ => ?_
  rw [← zbx41_mul]
  refine zbx41_congr fun b _ _ => ?_
  by_cases h : a * a + b * b = (k : Int)
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, Int.mul_zero]

theorem S41_congr (k : Nat) {f g : Int → Int → Int} (h : ∀ a b, f a b = g a b) : S41 k f = S41 k g := by
  unfold S41
  exact zbx41_congr fun a _ _ => zbx41_congr fun b _ _ => by rw [h]

theorem S41_negA (k : Nat) (f : Int → Int → Int) : S41 k f = S41 k (fun a b => f (-a) b) := by
  unfold S41
  rw [zbx41_neg]
  refine zbx41_congr fun a _ _ => zbx41_congr fun b _ _ => ?_
  rw [show -a * -a = a * a by iring]

theorem S41_negB (k : Nat) (f : Int → Int → Int) : S41 k f = S41 k (fun a b => f a (-b)) := by
  unfold S41
  refine zbx41_congr fun a _ _ => ?_
  rw [zbx41_neg]
  refine zbx41_congr fun b _ _ => ?_
  rw [show -b * -b = b * b by iring]

theorem S41_swap (k : Nat) (f : Int → Int → Int) : S41 k f = S41 k (fun a b => f b a) := by
  unfold S41
  rw [zbx41_comm]
  refine zbx41_congr fun a _ _ => zbx41_congr fun b _ _ => ?_
  rw [show b * b + a * a = a * a + b * b by iring]

theorem S41_sym (k : Nat) (f : Int → Int → Int) : S41 k (sym41 f) = 8 * S41 k f := by
  unfold sym41
  have e1 := S41_negA k f
  have e2 := S41_negB k f
  have e3 := S41_negB k (fun a b => f (-a) b)
  have e4 := S41_swap k f
  have e5 := S41_negA k (fun a b => f b a)
  have e6 := S41_negB k (fun a b => f b a)
  have e7 := S41_negB k (fun a b => f b (-a))
  rw [S41_add, S41_add, S41_add, S41_add, S41_add, S41_add, S41_add]
  rw [← e1, ← e2, ← e3, ← e1, ← e4, ← e5, ← e4, ← e6, ← e4, ← e7, ← e5, ← e4]
  iring

/-! ## Parity -/

theorem sqpar41 (m : Int) : (m * m) % 2 = m % 2 := by
  obtain ⟨q, hq⟩ : ∃ q, q = m / 2 := ⟨_, rfl⟩
  rcases Int.emod_two_eq m with h | h
  · have e : m = 2 * q := by omega
    subst e
    have e2 : 2 * q * (2 * q) = 2 * (2 * (q * q)) := by iring
    rw [e2]; omega
  · have e : m = 2 * q + 1 := by omega
    subst e
    have e2 : (2 * q + 1) * (2 * q + 1) = 2 * (2 * (q * q) + 2 * q) + 1 := by iring
    rw [e2]; omega

theorem md164_par (a : Int) : md164 a % 2 = (a % 2).toNat := by unfold md164; omega

/-- **The odd dual coefficients vanish.** -/
theorem rot41_odd (k : Nat) : cU41 Tq41 (2 * k + 1) = 0 := by
  unfold cU41
  refine zbx41_zero fun a _ _ => zbx41_zero fun b _ _ => ?_
  by_cases h : a * a + b * b = ((2 * k + 1 : Nat) : Int)
  · rw [if_pos h]
    have pa := sqpar41 a
    have pb := sqpar41 b
    have ha := md164_par a
    have hb := md164_par b
    have hne : md164 a % 2 ≠ md164 b % 2 := by
      generalize a * a = A at *; generalize b * b = B at *
      push_cast at h; omega
    rcases tq41_par _ (md164_lt a) _ (md164_lt b) with h' | h'
    · exact absurd h' hne
    · rw [h', Int.zero_mul]
  · rw [if_neg h]


/-! ## The rotation `(a, b) ↦ (a − b, a + b)` -/

theorem pick2_41 (v m n : Int) (K : Nat) (hpar : (m + n) % 2 = 0)
    (hm1 : -(K : Int) ≤ m) (hm2 : m ≤ K) (hn1 : -(K : Int) ≤ n) (hn2 : n ≤ K) :
    zbx41 (fun a => zbx41 (fun b => if a - b = m ∧ a + b = n then v else 0) K) K = v := by
  have inner : ∀ a : Int, zbx41 (fun b => if a - b = m ∧ a + b = n then v else 0) K =
      if a = (m + n) / 2 then v else 0 := by
    intro a
    by_cases ha : a = (m + n) / 2
    · rw [if_pos ha]
      rw [zbx41_congr (g := fun b => if b = a - m then v else 0) fun b _ _ => by
        try dsimp only
        by_cases hb : b = a - m
        · rw [if_pos hb, if_pos ⟨by omega, by omega⟩]
        · rw [if_neg hb, if_neg (fun h => hb (by omega))]]
      exact zbx41_pick (fun _ => v) (by omega) (by omega)
    · rw [if_neg ha]
      exact zbx41_zero fun b _ _ => by rw [if_neg (fun h => ha (by omega))]
  rw [zbx41_congr (g := fun a => if a = (m + n) / 2 then v else 0) fun a _ _ => inner a]
  exact zbx41_pick (fun _ => v) (by omega) (by omega)

/-- The dual weight on the circle `m² + n² = 2k`. -/
abbrev Xq41 (k : Nat) (m n : Int) : Int :=
  if m * m + n * n = ((2 * k : Nat) : Int) then Tq41 (md164 m) (md164 n) * m else 0

theorem rotA41 (k : Nat) (m n : Int) (hm1 : -((2 * k : Nat) : Int) ≤ m) (hm2 : m ≤ ((2 * k : Nat) : Int))
    (hn1 : -((2 * k : Nat) : Int) ≤ n) (hn2 : n ≤ ((2 * k : Nat) : Int)) :
    Xq41 k m n = zbx41 (fun a => zbx41 (fun b => if a - b = m ∧ a + b = n then Xq41 k m n else 0) (2 * k))
      (2 * k) := by
  by_cases h : m * m + n * n = ((2 * k : Nat) : Int)
  · have pm := sqpar41 m
    have pn := sqpar41 n
    have hpar : (m + n) % 2 = 0 := by
      generalize m * m = A at *; generalize n * n = B at *; push_cast at h; omega
    exact (pick2_41 _ m n (2 * k) hpar hm1 hm2 hn1 hn2).symm
  · have e : Xq41 k m n = 0 := by unfold Xq41; rw [if_neg h]
    rw [e]
    exact (zbx41_zero fun a _ _ => zbx41_zero fun b _ _ => by
      by_cases hc : a - b = m ∧ a + b = n
      · rw [if_pos hc]
      · rw [if_neg hc]).symm

theorem big41 (x y : Int) (K : Nat) (hx : (K : Int) < x ∨ x < -(K : Int)) (h : x * x + y * y = (K : Int)) :
    False := by
  have s2 := sq_nn41 y
  rcases hx with hx | hx
  · have := (sq_ge41 x (Or.inl (by omega))).1
    generalize x * x = A at *; generalize y * y = B at *; omega
  · have := (sq_ge41 x (Or.inr (by omega))).2
    generalize x * x = A at *; generalize y * y = B at *; omega

theorem rotC41 (k : Nat) (a b : Int) :
    zbx41 (fun m => zbx41 (fun n => if a - b = m ∧ a + b = n then Xq41 k m n else 0) (2 * k)) (2 * k) =
      Xq41 k (a - b) (a + b) := by
  by_cases hin : (-((2 * k : Nat) : Int) ≤ a - b ∧ a - b ≤ ((2 * k : Nat) : Int)) ∧
      (-((2 * k : Nat) : Int) ≤ a + b ∧ a + b ≤ ((2 * k : Nat) : Int))
  · rw [zbx41_congr (g := fun m => if m = a - b then Xq41 k m (a + b) else 0) fun m _ _ => by
      try dsimp only
      by_cases hm : m = a - b
      · rw [if_pos hm]
        rw [zbx41_congr (g := fun n => if n = a + b then Xq41 k m n else 0) fun n _ _ => by
          try dsimp only
          by_cases hn : n = a + b
          · rw [if_pos hn, if_pos ⟨hm.symm, hn.symm⟩]
          · rw [if_neg hn, if_neg (fun h => hn h.2.symm)]]
        exact zbx41_pick (fun n => Xq41 k m n) hin.2.1 hin.2.2
      · rw [if_neg hm]
        exact zbx41_zero fun n _ _ => by rw [if_neg (fun h => hm h.1.symm)]]
    exact zbx41_pick (fun m => Xq41 k m (a + b)) hin.1.1 hin.1.2
  · have hX : Xq41 k (a - b) (a + b) = 0 := by
      unfold Xq41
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
theorem rot41_box (k : Nat) : cU41 Tq41 (2 * k) = S41 k hq41 := by
  have e0 : cU41 Tq41 (2 * k) = zbx41 (fun m => zbx41 (fun n => Xq41 k m n) (2 * k)) (2 * k) := rfl
  rw [e0]
  rw [zbx41_congr (g := fun m => zbx41 (fun n => zbx41 (fun a => zbx41 (fun b =>
      if a - b = m ∧ a + b = n then Xq41 k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun m h1 h2 =>
    zbx41_congr fun n h3 h4 => rotA41 k m n h1 h2 h3 h4]
  rw [zbx41_congr (g := fun m => zbx41 (fun a => zbx41 (fun n => zbx41 (fun b =>
      if a - b = m ∧ a + b = n then Xq41 k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun m _ _ =>
    zbx41_comm (fun n a => zbx41 (fun b => if a - b = m ∧ a + b = n then Xq41 k m n else 0) (2 * k)) _ _]
  rw [zbx41_comm (fun m a => zbx41 (fun n => zbx41 (fun b =>
      if a - b = m ∧ a + b = n then Xq41 k m n else 0) (2 * k)) (2 * k))]
  rw [zbx41_congr (g := fun a => zbx41 (fun m => zbx41 (fun b => zbx41 (fun n =>
      if a - b = m ∧ a + b = n then Xq41 k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun a _ _ =>
    zbx41_congr fun m _ _ => zbx41_comm (fun n b => if a - b = m ∧ a + b = n then Xq41 k m n else 0) _ _]
  rw [zbx41_congr (g := fun a => zbx41 (fun b => zbx41 (fun m => zbx41 (fun n =>
      if a - b = m ∧ a + b = n then Xq41 k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun a _ _ =>
    zbx41_comm (fun m b => zbx41 (fun n => if a - b = m ∧ a + b = n then Xq41 k m n else 0) (2 * k)) _ _]
  rw [zbx41_congr (g := fun a => zbx41 (fun b => if a * a + b * b = (k : Int) then hq41 a b else 0) (2 * k))
    fun a _ _ => zbx41_congr fun b _ _ => by
      rw [rotC41]
      unfold Xq41
      have e : (a - b) * (a - b) + (a + b) * (a + b) = 2 * (a * a + b * b) := by iring
      rw [e]
      by_cases h : a * a + b * b = (k : Int)
      · rw [if_pos (by push_cast; omega), if_pos h]
      · rw [if_neg (by push_cast; omega), if_neg h]]
  unfold S41
  have hk : k ≤ 2 * k := by omega
  rw [zbx41_congr (g := fun a => zbx41 (fun b => if a * a + b * b = (k : Int) then hq41 a b else 0) k)
    fun a _ _ => zbx41_ext hk fun b hb => by
      have := sq_ge41 b (by omega); have := sq_nn41 a
      rw [if_neg (by generalize a * a = A at *; generalize b * b = B at *; omega)]]
  exact zbx41_ext hk fun a ha => zbx41_zero fun b _ _ => by
    have := sq_ge41 a (by omega); have := sq_nn41 b
    rw [if_neg (by generalize a * a = A at *; generalize b * b = B at *; omega)]

/-- **The even dual coefficients are four times the lattice coefficients**: `cU41 Tq41 (2k) = 4 cU41 T41 k`. -/
theorem rot41_even (k : Nat) : cU41 Tq41 (2 * k) = 4 * cU41 T41 k := by
  rw [rot41_box]
  have e1 := S41_sym k hq41
  have e2 := S41_sym k fq41
  have e3 : S41 k (sym41 hq41) = 4 * S41 k (sym41 fq41) := by
    rw [S41_congr k (g := fun a b => 4 * sym41 fq41 a b) sym41_rot, S41_mul]
  have e4 : cU41 T41 k = S41 k fq41 := rfl
  rw [e4]; omega

end Cx

end TDLean.Constructive
