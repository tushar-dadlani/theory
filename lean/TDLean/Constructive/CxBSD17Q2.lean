/-
  TDLean.Constructive.CxBSD17Q2 -- **BSD rank 2, `y² = x³ − 17x`: the rotation by `1 + i` of the dual lattice
  coefficients** (theta function of conductor 9248, step Q2), choice-free.

  UNCONDITIONAL, finite. For the weight table `T17` and the dual table `Tq17` (`CxBSD17Defs`):
  * `Cx.tq17_par`: `Tq17(r, s) = 0` unless `r ≡ s (mod 2)` (a table check), so **`Cx.rot17_odd`**:
    `cU17 Tq17 (2k+1) = 0`;
  * the dual lattice points `(m, n)` with `m² + n² = 2k` are `(a − b, a + b)` with `a² + b² = k` (`m + in = (1+i)(a + ib)`,
    `Cx.rot17_box`), and the sum over the circle is invariant under the eight symmetries `(±a, ±b)`, `(±b, ±a)`
    (`Cx.S17_negA`, `Cx.S17_negB`, `Cx.S17_swap`); the symmetrised weights agree up to the factor `4`
    (`Cx.rot17_tab`, a table check on `(ℤ/68)²`), so **`Cx.rot17_even`**: `cU17 Tq17 (2k) = 4·cU17 T17 k`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD17Q1

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## Table checks -/

theorem tq17_par : ∀ r, r < 68 → ∀ s, s < 68 → r % 2 = s % 2 ∨ Tq17 r s = 0 := by decide +kernel

abbrev U1q (r s : Nat) : Nat := (r + (68 - s)) % 68
abbrev U2q (r s : Nat) : Nat := (r + s) % 68
abbrev U3q (r s : Nat) : Nat := ((68 - r) % 68 + (68 - s)) % 68
abbrev U4q (r s : Nat) : Nat := (s + (68 - r)) % 68
abbrev V1q (r : Nat) : Nat := (68 - r) % 68

/-- The `a`-coefficient of the symmetrised rotated weight. -/
def Ah17 (r s : Nat) : Int :=
  Tq17 (U1q r s) (U2q r s) - Tq17 (U3q r s) (U4q r s) + Tq17 (U2q r s) (U1q r s) - Tq17 (U4q r s) (U3q r s)
    - Tq17 (U4q r s) (U2q r s) - Tq17 (U3q r s) (U1q r s) + Tq17 (U2q r s) (U4q r s) + Tq17 (U1q r s) (U3q r s)

/-- The `b`-coefficient of the symmetrised rotated weight. -/
def Bh17 (r s : Nat) : Int :=
  -Tq17 (U1q r s) (U2q r s) - Tq17 (U3q r s) (U4q r s) + Tq17 (U2q r s) (U1q r s) + Tq17 (U4q r s) (U3q r s)
    + Tq17 (U4q r s) (U2q r s) - Tq17 (U3q r s) (U1q r s) + Tq17 (U2q r s) (U4q r s) - Tq17 (U1q r s) (U3q r s)

/-- The `a`-coefficient of the symmetrised weight. -/
def Af17 (r s : Nat) : Int := T17 r s - T17 (V1q r) s + T17 r (V1q s) - T17 (V1q r) (V1q s)

/-- The `b`-coefficient of the symmetrised weight. -/
def Bf17 (r s : Nat) : Int := T17 s r - T17 (V1q s) r + T17 s (V1q r) - T17 (V1q s) (V1q r)

theorem rot17_tab : ∀ r, r < 68 → ∀ s, s < 68 → Ah17 r s = 4 * Af17 r s ∧ Bh17 r s = 4 * Bf17 r s := by
  decide +kernel

/-! ## Residue arithmetic -/

theorem md17_1 (a b : Int) : md68 (a - b) = U1q (md68 a) (md68 b) := by unfold md68 U1q; omega
theorem md17_2 (a b : Int) : md68 (a + b) = U2q (md68 a) (md68 b) := by unfold md68 U2q; omega
theorem md17_3 (a b : Int) : md68 (-a - b) = U3q (md68 a) (md68 b) := by unfold md68 U3q; omega
theorem md17_4 (a b : Int) : md68 (-a + b) = U4q (md68 a) (md68 b) := by unfold md68 U4q; omega
theorem md17_5 (a b : Int) : md68 (a - -b) = U2q (md68 a) (md68 b) := by unfold md68 U2q; omega
theorem md17_6 (a b : Int) : md68 (a + -b) = U1q (md68 a) (md68 b) := by unfold md68 U1q; omega
theorem md17_7 (a b : Int) : md68 (-a - -b) = U4q (md68 a) (md68 b) := by unfold md68 U4q; omega
theorem md17_8 (a b : Int) : md68 (-a + -b) = U3q (md68 a) (md68 b) := by unfold md68 U3q; omega
theorem md17_9 (a b : Int) : md68 (b - a) = U4q (md68 a) (md68 b) := by unfold md68 U4q; omega
theorem md17_10 (a b : Int) : md68 (b + a) = U2q (md68 a) (md68 b) := by unfold md68 U2q; omega
theorem md17_11 (a b : Int) : md68 (-b - a) = U3q (md68 a) (md68 b) := by unfold md68 U3q; omega
theorem md17_12 (a b : Int) : md68 (-b + a) = U1q (md68 a) (md68 b) := by unfold md68 U1q; omega
theorem md17_13 (a b : Int) : md68 (b - -a) = U2q (md68 a) (md68 b) := by unfold md68 U2q; omega
theorem md17_14 (a b : Int) : md68 (b + -a) = U4q (md68 a) (md68 b) := by unfold md68 U4q; omega
theorem md17_15 (a b : Int) : md68 (-b - -a) = U1q (md68 a) (md68 b) := by unfold md68 U1q; omega
theorem md17_16 (a b : Int) : md68 (-b + -a) = U3q (md68 a) (md68 b) := by unfold md68 U3q; omega
theorem md17_17 (a : Int) : md68 (-a) = V1q (md68 a) := by unfold md68 V1q; omega

/-! ## The weights and their symmetrisations -/

/-- The rotated dual weight `h(a, b) = Tq17(a − b, a + b)·(a − b)`. -/
abbrev hq17 (a b : Int) : Int := Tq17 (md68 (a - b)) (md68 (a + b)) * (a - b)

/-- The weight `f(a, b) = T17(a, b)·a`. -/
abbrev fq17 (a b : Int) : Int := T17 (md68 a) (md68 b) * a

/-- The sum over the eight symmetries. -/
abbrev sym17 (f : Int → Int → Int) (a b : Int) : Int :=
  f a b + f (-a) b + f a (-b) + f (-a) (-b) + f b a + f (-b) a + f b (-a) + f (-b) (-a)

theorem hsym17 (a b : Int) : sym17 hq17 a b = Ah17 (md68 a) (md68 b) * a + Bh17 (md68 a) (md68 b) * b := by
  unfold sym17 hq17 Ah17 Bh17
  rw [md17_1, md17_2, md17_3, md17_4, md17_5, md17_6, md17_7, md17_8, md17_9, md17_10, md17_11, md17_12,
    md17_13, md17_14, md17_15, md17_16]
  iring

theorem fsym17 (a b : Int) : sym17 fq17 a b = Af17 (md68 a) (md68 b) * a + Bf17 (md68 a) (md68 b) * b := by
  unfold sym17 fq17 Af17 Bf17
  rw [md17_17, md17_17]
  iring

theorem sym17_rot (a b : Int) : sym17 hq17 a b = 4 * sym17 fq17 a b := by
  rw [hsym17, fsym17]
  obtain ⟨h1, h2⟩ := rot17_tab _ (md68_lt a) _ (md68_lt b)
  rw [h1, h2]; iring

/-! ## Sums over the circle `a² + b² = k` -/

/-- `Σ_{a² + b² = k} f(a, b)`. -/
def S17 (k : Nat) (f : Int → Int → Int) : Int :=
  zb17 (fun a => zb17 (fun b => if a * a + b * b = (k : Int) then f a b else 0) k) k

theorem S17_add (k : Nat) (f g : Int → Int → Int) : S17 k (fun a b => f a b + g a b) = S17 k f + S17 k g := by
  unfold S17
  rw [← zb17_add]
  refine zb17_congr fun a _ _ => ?_
  rw [← zb17_add]
  refine zb17_congr fun b _ _ => ?_
  by_cases h : a * a + b * b = (k : Int)
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h]; rfl

theorem S17_mul (k : Nat) (c : Int) (f : Int → Int → Int) : S17 k (fun a b => c * f a b) = c * S17 k f := by
  unfold S17
  rw [← zb17_mul]
  refine zb17_congr fun a _ _ => ?_
  rw [← zb17_mul]
  refine zb17_congr fun b _ _ => ?_
  by_cases h : a * a + b * b = (k : Int)
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, Int.mul_zero]

theorem S17_congr (k : Nat) {f g : Int → Int → Int} (h : ∀ a b, f a b = g a b) : S17 k f = S17 k g := by
  unfold S17
  exact zb17_congr fun a _ _ => zb17_congr fun b _ _ => by rw [h]

theorem S17_negA (k : Nat) (f : Int → Int → Int) : S17 k f = S17 k (fun a b => f (-a) b) := by
  unfold S17
  rw [zb17_neg]
  refine zb17_congr fun a _ _ => zb17_congr fun b _ _ => ?_
  rw [show -a * -a = a * a by iring]

theorem S17_negB (k : Nat) (f : Int → Int → Int) : S17 k f = S17 k (fun a b => f a (-b)) := by
  unfold S17
  refine zb17_congr fun a _ _ => ?_
  rw [zb17_neg]
  refine zb17_congr fun b _ _ => ?_
  rw [show -b * -b = b * b by iring]

theorem S17_swap (k : Nat) (f : Int → Int → Int) : S17 k f = S17 k (fun a b => f b a) := by
  unfold S17
  rw [zb17_comm]
  refine zb17_congr fun a _ _ => zb17_congr fun b _ _ => ?_
  rw [show b * b + a * a = a * a + b * b by iring]

theorem S17_sym (k : Nat) (f : Int → Int → Int) : S17 k (sym17 f) = 8 * S17 k f := by
  unfold sym17
  have e1 := S17_negA k f
  have e2 := S17_negB k f
  have e3 := S17_negB k (fun a b => f (-a) b)
  have e4 := S17_swap k f
  have e5 := S17_negA k (fun a b => f b a)
  have e6 := S17_negB k (fun a b => f b a)
  have e7 := S17_negB k (fun a b => f b (-a))
  rw [S17_add, S17_add, S17_add, S17_add, S17_add, S17_add, S17_add]
  rw [← e1, ← e2, ← e3, ← e1, ← e4, ← e5, ← e4, ← e6, ← e4, ← e7, ← e5, ← e4]
  iring

/-! ## Parity -/

theorem sqpar17 (m : Int) : (m * m) % 2 = m % 2 := by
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

theorem md68_par (a : Int) : md68 a % 2 = (a % 2).toNat := by unfold md68; omega

/-- **The odd dual coefficients vanish.** -/
theorem rot17_odd (k : Nat) : cU17 Tq17 (2 * k + 1) = 0 := by
  unfold cU17
  refine zb17_zero fun a _ _ => zb17_zero fun b _ _ => ?_
  by_cases h : a * a + b * b = ((2 * k + 1 : Nat) : Int)
  · rw [if_pos h]
    have pa := sqpar17 a
    have pb := sqpar17 b
    have ha := md68_par a
    have hb := md68_par b
    have hne : md68 a % 2 ≠ md68 b % 2 := by
      generalize a * a = A at *; generalize b * b = B at *
      push_cast at h; omega
    rcases tq17_par _ (md68_lt a) _ (md68_lt b) with h' | h'
    · exact absurd h' hne
    · rw [h', Int.zero_mul]
  · rw [if_neg h]


/-! ## The rotation `(a, b) ↦ (a − b, a + b)` -/

theorem pick2_17 (v m n : Int) (K : Nat) (hpar : (m + n) % 2 = 0)
    (hm1 : -(K : Int) ≤ m) (hm2 : m ≤ K) (hn1 : -(K : Int) ≤ n) (hn2 : n ≤ K) :
    zb17 (fun a => zb17 (fun b => if a - b = m ∧ a + b = n then v else 0) K) K = v := by
  have inner : ∀ a : Int, zb17 (fun b => if a - b = m ∧ a + b = n then v else 0) K =
      if a = (m + n) / 2 then v else 0 := by
    intro a
    by_cases ha : a = (m + n) / 2
    · rw [if_pos ha]
      rw [zb17_congr (g := fun b => if b = a - m then v else 0) fun b _ _ => by
        try dsimp only
        by_cases hb : b = a - m
        · rw [if_pos hb, if_pos ⟨by omega, by omega⟩]
        · rw [if_neg hb, if_neg (fun h => hb (by omega))]]
      exact zb17_pick (fun _ => v) (by omega) (by omega)
    · rw [if_neg ha]
      exact zb17_zero fun b _ _ => by rw [if_neg (fun h => ha (by omega))]
  rw [zb17_congr (g := fun a => if a = (m + n) / 2 then v else 0) fun a _ _ => inner a]
  exact zb17_pick (fun _ => v) (by omega) (by omega)

/-- The dual weight on the circle `m² + n² = 2k`. -/
abbrev Xq17 (k : Nat) (m n : Int) : Int :=
  if m * m + n * n = ((2 * k : Nat) : Int) then Tq17 (md68 m) (md68 n) * m else 0

theorem rotA17 (k : Nat) (m n : Int) (hm1 : -((2 * k : Nat) : Int) ≤ m) (hm2 : m ≤ ((2 * k : Nat) : Int))
    (hn1 : -((2 * k : Nat) : Int) ≤ n) (hn2 : n ≤ ((2 * k : Nat) : Int)) :
    Xq17 k m n = zb17 (fun a => zb17 (fun b => if a - b = m ∧ a + b = n then Xq17 k m n else 0) (2 * k))
      (2 * k) := by
  by_cases h : m * m + n * n = ((2 * k : Nat) : Int)
  · have pm := sqpar17 m
    have pn := sqpar17 n
    have hpar : (m + n) % 2 = 0 := by
      generalize m * m = A at *; generalize n * n = B at *; push_cast at h; omega
    exact (pick2_17 _ m n (2 * k) hpar hm1 hm2 hn1 hn2).symm
  · have e : Xq17 k m n = 0 := by unfold Xq17; rw [if_neg h]
    rw [e]
    exact (zb17_zero fun a _ _ => zb17_zero fun b _ _ => by
      by_cases hc : a - b = m ∧ a + b = n
      · rw [if_pos hc]
      · rw [if_neg hc]).symm

theorem big17 (x y : Int) (K : Nat) (hx : (K : Int) < x ∨ x < -(K : Int)) (h : x * x + y * y = (K : Int)) :
    False := by
  have s2 := sq_nn17 y
  rcases hx with hx | hx
  · have := (sq_ge17 x (Or.inl (by omega))).1
    generalize x * x = A at *; generalize y * y = B at *; omega
  · have := (sq_ge17 x (Or.inr (by omega))).2
    generalize x * x = A at *; generalize y * y = B at *; omega

theorem rotC17 (k : Nat) (a b : Int) :
    zb17 (fun m => zb17 (fun n => if a - b = m ∧ a + b = n then Xq17 k m n else 0) (2 * k)) (2 * k) =
      Xq17 k (a - b) (a + b) := by
  by_cases hin : (-((2 * k : Nat) : Int) ≤ a - b ∧ a - b ≤ ((2 * k : Nat) : Int)) ∧
      (-((2 * k : Nat) : Int) ≤ a + b ∧ a + b ≤ ((2 * k : Nat) : Int))
  · rw [zb17_congr (g := fun m => if m = a - b then Xq17 k m (a + b) else 0) fun m _ _ => by
      try dsimp only
      by_cases hm : m = a - b
      · rw [if_pos hm]
        rw [zb17_congr (g := fun n => if n = a + b then Xq17 k m n else 0) fun n _ _ => by
          try dsimp only
          by_cases hn : n = a + b
          · rw [if_pos hn, if_pos ⟨hm.symm, hn.symm⟩]
          · rw [if_neg hn, if_neg (fun h => hn h.2.symm)]]
        exact zb17_pick (fun n => Xq17 k m n) hin.2.1 hin.2.2
      · rw [if_neg hm]
        exact zb17_zero fun n _ _ => by rw [if_neg (fun h => hm h.1.symm)]]
    exact zb17_pick (fun m => Xq17 k m (a + b)) hin.1.1 hin.1.2
  · have hX : Xq17 k (a - b) (a + b) = 0 := by
      unfold Xq17
      refine if_neg fun h => ?_
      have h' : (a + b) * (a + b) + (a - b) * (a - b) = ((2 * k : Nat) : Int) := by rw [Int.add_comm]; exact h
      by_cases p1 : -((2 * k : Nat) : Int) ≤ a - b
      · by_cases p2 : a - b ≤ ((2 * k : Nat) : Int)
        · by_cases p3 : -((2 * k : Nat) : Int) ≤ a + b
          · by_cases p4 : a + b ≤ ((2 * k : Nat) : Int)
            · exact hin ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
            · exact big17 _ _ _ (Or.inl (Int.not_le.mp p4)) h'
          · exact big17 _ _ _ (Or.inr (Int.not_le.mp p3)) h'
        · exact big17 _ _ _ (Or.inl (Int.not_le.mp p2)) h
      · exact big17 _ _ _ (Or.inr (Int.not_le.mp p1)) h
    rw [hX]
    exact zb17_zero fun m h1 h2 => zb17_zero fun n h3 h4 => by
      rw [if_neg (fun h => hin ⟨⟨by rw [h.1]; exact h1, by rw [h.1]; exact h2⟩,
        ⟨by rw [h.2]; exact h3, by rw [h.2]; exact h4⟩⟩)]

/-- **The dual coefficient at `2k` is the circle sum of the rotated weight.** -/
theorem rot17_box (k : Nat) : cU17 Tq17 (2 * k) = S17 k hq17 := by
  have e0 : cU17 Tq17 (2 * k) = zb17 (fun m => zb17 (fun n => Xq17 k m n) (2 * k)) (2 * k) := rfl
  rw [e0]
  rw [zb17_congr (g := fun m => zb17 (fun n => zb17 (fun a => zb17 (fun b =>
      if a - b = m ∧ a + b = n then Xq17 k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun m h1 h2 =>
    zb17_congr fun n h3 h4 => rotA17 k m n h1 h2 h3 h4]
  rw [zb17_congr (g := fun m => zb17 (fun a => zb17 (fun n => zb17 (fun b =>
      if a - b = m ∧ a + b = n then Xq17 k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun m _ _ =>
    zb17_comm (fun n a => zb17 (fun b => if a - b = m ∧ a + b = n then Xq17 k m n else 0) (2 * k)) _ _]
  rw [zb17_comm (fun m a => zb17 (fun n => zb17 (fun b =>
      if a - b = m ∧ a + b = n then Xq17 k m n else 0) (2 * k)) (2 * k))]
  rw [zb17_congr (g := fun a => zb17 (fun m => zb17 (fun b => zb17 (fun n =>
      if a - b = m ∧ a + b = n then Xq17 k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun a _ _ =>
    zb17_congr fun m _ _ => zb17_comm (fun n b => if a - b = m ∧ a + b = n then Xq17 k m n else 0) _ _]
  rw [zb17_congr (g := fun a => zb17 (fun b => zb17 (fun m => zb17 (fun n =>
      if a - b = m ∧ a + b = n then Xq17 k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun a _ _ =>
    zb17_comm (fun m b => zb17 (fun n => if a - b = m ∧ a + b = n then Xq17 k m n else 0) (2 * k)) _ _]
  rw [zb17_congr (g := fun a => zb17 (fun b => if a * a + b * b = (k : Int) then hq17 a b else 0) (2 * k))
    fun a _ _ => zb17_congr fun b _ _ => by
      rw [rotC17]
      unfold Xq17
      have e : (a - b) * (a - b) + (a + b) * (a + b) = 2 * (a * a + b * b) := by iring
      rw [e]
      by_cases h : a * a + b * b = (k : Int)
      · rw [if_pos (by push_cast; omega), if_pos h]
      · rw [if_neg (by push_cast; omega), if_neg h]]
  unfold S17
  have hk : k ≤ 2 * k := by omega
  rw [zb17_congr (g := fun a => zb17 (fun b => if a * a + b * b = (k : Int) then hq17 a b else 0) k)
    fun a _ _ => zb17_ext hk fun b hb => by
      have := sq_ge17 b (by omega); have := sq_nn17 a
      rw [if_neg (by generalize a * a = A at *; generalize b * b = B at *; omega)]]
  exact zb17_ext hk fun a ha => zb17_zero fun b _ _ => by
    have := sq_ge17 a (by omega); have := sq_nn17 b
    rw [if_neg (by generalize a * a = A at *; generalize b * b = B at *; omega)]

/-- **The even dual coefficients are four times the lattice coefficients**: `cU17 Tq17 (2k) = 4 cU17 T17 k`. -/
theorem rot17_even (k : Nat) : cU17 Tq17 (2 * k) = 4 * cU17 T17 k := by
  rw [rot17_box]
  have e1 := S17_sym k hq17
  have e2 := S17_sym k fq17
  have e3 : S17 k (sym17 hq17) = 4 * S17 k (sym17 fq17) := by
    rw [S17_congr k (g := fun a b => 4 * sym17 fq17 a b) sym17_rot, S17_mul]
  have e4 : cU17 T17 k = S17 k fq17 := rfl
  rw [e4]; omega

end Cx

end TDLean.Constructive
