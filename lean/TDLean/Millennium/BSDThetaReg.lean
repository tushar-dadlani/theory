import TDLean.Millennium.BSDThetaCoeff

/-!
# BSD-3: the theta coefficients as a Cauchy product, choice-free

The theta function of `y² = x³ − x` is a product of two one-dimensional series,
`F = (1 + 2Ψ_A) Ψ_B` with `Ψ_A = Σ_{c≥1} (−1)^c q^{4c²}` and `Ψ_B = Σ_{k≥1} χ₄(k) k q^{k²}`.
As power series in `q` their coefficients are `regA d = Σ_{c ≥ 1, 4c² = d} (−1)^c` and
`regB e = Σ_{k² = e} χ₄(k) k`. Here, as an identity of integers:

* **`thetaCoeff_reg`**: `thetaCoeff n = regB n + 2 Σ_{d + e = n} regA d · regB e`.

So the coefficients of `(1 + 2Ψ_A)Ψ_B` are the `c_n` of `BSDThetaCoeff`, hence `aₙ(y² = x³ − x)`
(`aN_W32_eq`). The proof folds the box `[−n, n]²` of `thetaCoeff` onto `k = |a| ≥ 0` (`a ≡ 1 (mod 4)`
fixes the sign of `a` from `|a|`: `a = χ₄(|a|)|a|`) and `c ≥ 0` (the terms `±c` agree), with
`tcBox_reindex`, and collapses the Cauchy convolution to the same double sum.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.CF

/-! ## Finite sums -/

theorem tcS_tail {f : ℕ → ℤ} {A : ℕ} (h : ∀ i, A ≤ i → f i = 0) : ∀ t, tcS f (A + t) = tcS f A
  | 0 => rfl
  | t + 1 => by
    show tcS f (A + t) + f (A + t) = tcS f A
    rw [tcS_tail h t, h (A + t) (Nat.le_add_right _ _), Int.add_zero]

theorem tcS_ext {f : ℕ → ℤ} {A B : ℕ} (h : ∀ i, A ≤ i → f i = 0) (hAB : A ≤ B) :
    tcS f B = tcS f A := by
  obtain ⟨t, rfl⟩ : ∃ t, B = A + t := ⟨B - A, by omega⟩
  exact tcS_tail h t

theorem tcS_mul_tcS (f g : ℕ → ℤ) (B : ℕ) : ∀ A,
    tcS f A * tcS g B = tcS (fun i => tcS (fun j => f i * g j) B) A
  | 0 => Int.zero_mul _
  | A + 1 => by
    show (tcS f A + f A) * tcS g B = tcS _ A + tcS (fun j => f A * g j) B
    rw [Int.add_mul, tcS_mul_tcS f g B A, tcS_mul]

theorem tcS_append (f : ℕ → ℤ) (A : ℕ) : ∀ B, tcS f (A + B) = tcS f A + tcS (fun i => f (A + i)) B
  | 0 => (Int.add_zero _).symm
  | B + 1 => by
    show tcS f (A + B) + f (A + B) = tcS f A + (tcS (fun i => f (A + i)) B + f (A + B))
    rw [tcS_append f A B, Int.add_assoc]

/-- A box row over `[−n, n]` of a function vanishing on negatives is a sum over `[0, n]`. -/
theorem tcS_half (f : ℤ → ℤ) (h : ∀ x, x < 0 → f x = 0) (n : ℕ) :
    tcS (fun i => f ((i : ℤ) - n)) (2 * n + 1) = tcS (fun k => f (k : ℤ)) (n + 1) := by
  rw [show 2 * n + 1 = n + (n + 1) by omega, tcS_append, tcS_zero n (fun i hi => h _ (by omega)),
    Int.zero_add]
  exact tcS_congr _ fun k _ => by rw [show ((n + k : ℕ) : ℤ) - n = k by omega]

/-! ## The coefficients -/

/-- `χ₄` on `ℕ`. -/
def chi4N (k : ℕ) : ℤ := if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0

/-- `χ₄` on `ℤ`. -/
def chi4Z (x : ℤ) : ℤ := if x % 4 = 1 then 1 else if x % 4 = 3 then -1 else 0

/-- The `q^d` coefficient of `Ψ_A = Σ_{c≥1} (−1)^c q^{4c²}`. -/
def regA (d : ℕ) : ℤ := tcS (fun c => if 4 * c ^ 2 = d ∧ 0 < c then (-1) ^ c else 0) (d + 1)

/-- The `q^e` coefficient of `Ψ_B = Σ_{k≥1} χ₄(k) k q^{k²}`. -/
def regB (e : ℕ) : ℤ := tcS (fun k => if k ^ 2 = e then chi4N k * k else 0) (e + 1)

/-- The Cauchy convolution `Σ_{d + e = n} regA d · regB e`. -/
def regConv (n : ℕ) : ℤ :=
  tcS (fun d => tcS (fun e => if d + e = n then regA d * regB e else 0) (n + 1)) (n + 1)

/-- The common double sum `Σ_{k, c ≤ n, k² + 4c² = n, c ≥ 1} (−1)^c χ₄(k) k`. -/
def regD (n : ℕ) : ℤ :=
  tcS (fun k => tcS (fun c => if k ^ 2 + 4 * c ^ 2 = n ∧ 0 < c then (-1) ^ c * (chi4N k * k)
    else 0) (n + 1)) (n + 1)

theorem sq_ge_self (k : ℕ) : k ≤ k ^ 2 := by
  rw [Nat.pow_two]; rcases k with _ | k
  · exact Nat.le_refl _
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k)

theorem regA_ext {d M : ℕ} (hM : d + 1 ≤ M) :
    tcS (fun c => if 4 * c ^ 2 = d ∧ 0 < c then (-1 : ℤ) ^ c else 0) M = regA d :=
  tcS_ext (fun c hc => if_neg fun ⟨h, _⟩ => by
    have := sq_ge_self c; omega) hM

theorem regB_ext {e M : ℕ} (hM : e + 1 ≤ M) :
    tcS (fun k => if k ^ 2 = e then chi4N k * k else 0) M = regB e :=
  tcS_ext (fun k hk => if_neg fun h => by
    have := sq_ge_self k; omega) hM

/-! ## The convolution collapses to `regD` -/

theorem regConv_eq (n : ℕ) : regConv n = regD n := by
  -- expand the products over the full range `[0, n]`
  have e1 : regConv n = tcS (fun d => tcS (fun e => tcS (fun k => tcS (fun c =>
      if d + e = n then (if 4 * c ^ 2 = d ∧ 0 < c then (-1 : ℤ) ^ c else 0) *
        (if k ^ 2 = e then chi4N k * k else 0) else 0) (n + 1)) (n + 1)) (n + 1)) (n + 1) := by
    refine tcS_congr _ fun d hd => tcS_congr _ fun e he => ?_
    by_cases hde : d + e = n
    · rw [if_pos hde, ← regA_ext (M := n + 1) (by omega), ← regB_ext (M := n + 1) (by omega),
        Int.mul_comm, tcS_mul_tcS]
      exact tcS_congr _ fun k _ => tcS_congr _ fun c _ => by rw [if_pos hde, Int.mul_comm]
    · rw [if_neg hde]
      exact (tcS_zero _ fun k _ => tcS_zero _ fun c _ => if_neg hde).symm
  rw [e1, tcS_swap4]
  refine tcS_congr _ fun k hk => tcS_congr _ fun c hc => ?_
  by_cases hkc : k ^ 2 + 4 * c ^ 2 = n ∧ 0 < c
  · rw [if_pos hkc]
    have h1 : 4 * c ^ 2 < n + 1 := by omega
    have h2 : k ^ 2 < n + 1 := by omega
    rw [tcS_one (i0 := 4 * c ^ 2) _ h1 (fun d _ hne => tcS_zero _ fun e _ => by
      rw [if_neg (show ¬ (4 * c ^ 2 = d ∧ 0 < c) from fun h => hne h.1.symm), Int.zero_mul]
      split <;> rfl)]
    rw [tcS_one (i0 := k ^ 2) _ h2 (fun e _ hne => by
      rw [if_neg (show ¬ (k ^ 2 = e) from fun h => hne h.symm), Int.mul_zero]
      split <;> rfl)]
    rw [if_pos (by omega), if_pos ⟨rfl, hkc.2⟩, if_pos rfl]
  · rw [if_neg hkc]
    refine tcS_zero _ fun d _ => tcS_zero _ fun e _ => ?_
    split
    · rename_i hde
      by_cases ha : 4 * c ^ 2 = d ∧ 0 < c
      · by_cases hb : k ^ 2 = e
        · exact absurd ⟨by omega, ha.2⟩ hkc
        · rw [if_neg hb, Int.mul_zero]
      · rw [if_neg ha, Int.zero_mul]
    · rfl

/-! ## The box of `thetaCoeff` folds to `regD` -/

/-- The part `c ≥ 0` of the box, in the coordinates `(|a|, c)`. -/
def regGp (n : ℕ) (x y : ℤ) : ℤ :=
  if 0 ≤ x ∧ 0 ≤ y ∧ x ^ 2 + 4 * y ^ 2 = (n : ℤ) then chi4Z x * x * (-1) ^ y.natAbs else 0

/-- The part `c < 0` of the box, in the coordinates `(|a|, −c)`. -/
def regGm (n : ℕ) (x y : ℤ) : ℤ :=
  if 0 ≤ x ∧ 0 < y ∧ x ^ 2 + 4 * y ^ 2 = (n : ℤ) then chi4Z x * x * (-1) ^ y.natAbs else 0

theorem in_box {n : ℕ} {a c : ℤ} (h : a ^ 2 + 4 * c ^ 2 = (n : ℤ)) : tcIn n a ∧ tcIn n c := by
  have h' : a ^ 2 + (2 * c) ^ 2 = (n : ℤ) := by rw [← h]; ring
  obtain ⟨ha, hc⟩ := norm_box h'
  unfold tcIn at *
  exact ⟨ha, by constructor <;> omega⟩

theorem chi4Z_abs {a : ℤ} (h : a % 4 = 1) : chi4Z (a.natAbs : ℤ) * (a.natAbs : ℤ) = a := by
  unfold chi4Z
  by_cases h0 : 0 ≤ a
  · have e : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg h0
    rw [e, if_pos h, Int.one_mul]
  · have e : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (by omega)
    rw [e, if_neg (by omega), if_pos (by omega)]; ring

theorem chi4Z_ne {x : ℤ} (h : chi4Z x ≠ 0) : x % 4 = 1 ∨ x % 4 = 3 := by
  unfold chi4Z at h
  by_cases h1 : x % 4 = 1
  · exact Or.inl h1
  · by_cases h3 : x % 4 = 3
    · exact Or.inr h3
    · rw [if_neg h1, if_neg h3] at h; exact absurd rfl h

theorem chi4Z_mod {x : ℤ} (h0 : 0 ≤ x) (h : chi4Z x ≠ 0) :
    (chi4Z x * x) % 4 = 1 ∧ ((chi4Z x * x).natAbs : ℤ) = x ∧ (chi4Z x * x) ^ 2 = x ^ 2 := by
  rcases chi4Z_ne h with h1 | h3
  · have e : chi4Z x = 1 := by unfold chi4Z; rw [if_pos h1]
    rw [e, Int.one_mul]
    exact ⟨h1, Int.natAbs_of_nonneg h0, rfl⟩
  · have e : chi4Z x = -1 := by unfold chi4Z; rw [if_neg (by omega), if_pos h3]
    rw [e, show (-1 : ℤ) * x = -x by ring]
    refine ⟨by omega, ?_, by ring⟩
    rw [Int.natAbs_neg]; exact Int.natAbs_of_nonneg h0

theorem natAbs_sq' (a : ℤ) : (a.natAbs : ℤ) ^ 2 = a ^ 2 := Int.natAbs_sq a

theorem tcIn_abs {n : ℕ} {a : ℤ} (h : tcIn n a) : tcIn n (a.natAbs : ℤ) := by
  unfold tcIn at *
  by_cases h0 : 0 ≤ a
  · rw [Int.natAbs_of_nonneg h0]; exact h
  · rw [Int.ofNat_natAbs_of_nonpos (by omega)]; constructor <;> omega

theorem box_p (n : ℕ) :
    tcBox n (fun a c => if 0 ≤ c then tcTerm n a c else 0) = tcBox n (regGp n) := by
  refine tcBox_reindex (fun a _ => (a.natAbs : ℤ)) (fun _ c => c) (fun x _ => chi4Z x * x)
    (fun _ y => y) (fun a c hF => ?_) (fun x y hG => ?_)
  · have hc : 0 ≤ c := by
      by_contra h; exact hF (if_neg h)
    rw [if_pos hc] at hF
    have hT : a % 4 = 1 ∧ a ^ 2 + 4 * c ^ 2 = (n : ℤ) := by
      by_contra h; exact hF (if_neg h)
    obtain ⟨ha, hcb⟩ := in_box hT.2
    refine ⟨tcIn_abs ha, hcb, chi4Z_abs hT.1, rfl, ?_⟩
    · unfold regGp
      rw [if_pos ⟨Int.natCast_nonneg _, hc, by rw [natAbs_sq']; exact hT.2⟩, chi4Z_abs hT.1,
        if_pos hc]
      unfold tcTerm; rw [if_pos hT, Int.mul_comm]
  · have hP : 0 ≤ x ∧ 0 ≤ y ∧ x ^ 2 + 4 * y ^ 2 = (n : ℤ) := by
      by_contra h; exact hG (if_neg h)
    have hchi : chi4Z x ≠ 0 := by
      intro h0; apply hG; unfold regGp; rw [if_pos hP, h0, Int.zero_mul, Int.zero_mul]
    obtain ⟨m1, m2, m3⟩ := chi4Z_mod hP.1 hchi
    have hn : (chi4Z x * x) ^ 2 + 4 * y ^ 2 = (n : ℤ) := by rw [m3]; exact hP.2.2
    obtain ⟨ha, hyb⟩ := in_box hn
    refine ⟨ha, hyb, m2, rfl, ?_⟩
    show (if 0 ≤ y then tcTerm n (chi4Z x * x) y else 0) = regGp n x y
    rw [if_pos hP.2.1]
    unfold tcTerm regGp
    rw [if_pos ⟨m1, hn⟩, if_pos hP, Int.mul_comm]

theorem box_m (n : ℕ) :
    tcBox n (fun a c => if c < 0 then tcTerm n a c else 0) = tcBox n (regGm n) := by
  refine tcBox_reindex (fun a _ => (a.natAbs : ℤ)) (fun _ c => -c) (fun x _ => chi4Z x * x)
    (fun _ y => -y) (fun a c hF => ?_) (fun x y hG => ?_)
  · have hc : c < 0 := by
      by_contra h; exact hF (if_neg h)
    rw [if_pos hc] at hF
    have hT : a % 4 = 1 ∧ a ^ 2 + 4 * c ^ 2 = (n : ℤ) := by
      by_contra h; exact hF (if_neg h)
    obtain ⟨ha, hcb⟩ := in_box hT.2
    refine ⟨tcIn_abs ha, ?_, chi4Z_abs hT.1, Int.neg_neg c, ?_⟩
    · show tcIn n (-c); unfold tcIn at hcb ⊢; constructor <;> omega
    · show regGm n (a.natAbs : ℤ) (-c) = (if c < 0 then tcTerm n a c else 0)
      have hsq : (-c) ^ 2 = c ^ 2 := by ring
      unfold regGm
      rw [if_pos ⟨Int.natCast_nonneg _, by omega, by rw [natAbs_sq', hsq]; exact hT.2⟩,
        chi4Z_abs hT.1, if_pos hc, Int.natAbs_neg]
      unfold tcTerm; rw [if_pos hT, Int.mul_comm]
  · have hP : 0 ≤ x ∧ 0 < y ∧ x ^ 2 + 4 * y ^ 2 = (n : ℤ) := by
      by_contra h; exact hG (if_neg h)
    have hchi : chi4Z x ≠ 0 := by
      intro h0; apply hG; unfold regGm; rw [if_pos hP, h0, Int.zero_mul, Int.zero_mul]
    obtain ⟨m1, m2, m3⟩ := chi4Z_mod hP.1 hchi
    have hsq : (-y) ^ 2 = y ^ 2 := by ring
    have hn : (chi4Z x * x) ^ 2 + 4 * (-y) ^ 2 = (n : ℤ) := by rw [m3, hsq]; exact hP.2.2
    obtain ⟨ha, hyb⟩ := in_box hn
    refine ⟨ha, hyb, m2, Int.neg_neg y, ?_⟩
    show (if -y < 0 then tcTerm n (chi4Z x * x) (-y) else 0) = regGm n x y
    rw [if_pos (by omega)]
    unfold tcTerm regGm
    rw [if_pos ⟨m1, hn⟩, if_pos hP, Int.natAbs_neg, Int.mul_comm]

theorem chi4Z_cast (k : ℕ) : chi4Z (k : ℤ) = chi4N k := by
  unfold chi4Z chi4N
  by_cases h1 : k % 4 = 1
  · rw [if_pos (by omega), if_pos h1]
  · by_cases h3 : k % 4 = 3
    · rw [if_neg (by omega), if_pos (by omega), if_neg h1, if_pos h3]
    · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h3]

/-- A box over a function supported in the first quadrant is a sum over `[0, n]²`. -/
theorem tcBox_quad (n : ℕ) (G : ℤ → ℤ → ℤ) (h : ∀ x y, (x < 0 ∨ y < 0) → G x y = 0) :
    tcBox n G = tcS (fun k => tcS (fun c => G (k : ℤ) (c : ℤ)) (n + 1)) (n + 1) := by
  unfold tcBox
  rw [tcS_half (fun x => tcS (fun j => G x ((j : ℤ) - n)) (2 * n + 1))
    (fun x hx => tcS_zero _ fun _ _ => h _ _ (Or.inl hx))]
  exact tcS_congr _ fun k _ => tcS_half (fun y => G k y) (fun y hy => h _ _ (Or.inr hy)) n

theorem pt_term (n k c : ℕ) :
    regGp n k c + regGm n k c =
      (if c = 0 then (if k ^ 2 = n then chi4N k * k else 0) else 0) +
        2 * (if k ^ 2 + 4 * c ^ 2 = n ∧ 0 < c then (-1) ^ c * (chi4N k * k) else 0) := by
  unfold regGp regGm
  rw [chi4Z_cast, Int.natAbs_natCast]
  have ek : ((k : ℤ) ^ 2 + 4 * (c : ℤ) ^ 2 = (n : ℤ)) ↔ k ^ 2 + 4 * c ^ 2 = n := by
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  by_cases hc : c = 0
  · subst hc
    have e0 : k ^ 2 + 4 * 0 ^ 2 = k ^ 2 := by rw [Nat.pow_two 0, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
    rw [if_pos rfl, if_neg (show ¬ ((0 : ℤ) ≤ k ∧ (0 : ℤ) < ((0 : ℕ) : ℤ) ∧
      (k : ℤ) ^ 2 + 4 * ((0 : ℕ) : ℤ) ^ 2 = n) from fun h => absurd h.2.1 (by decide)),
      if_neg (show ¬ (k ^ 2 + 4 * 0 ^ 2 = n ∧ 0 < 0) from fun h => absurd h.2 (by decide))]
    by_cases hk : k ^ 2 = n
    · rw [if_pos (show (0 : ℤ) ≤ k ∧ (0 : ℤ) ≤ ((0 : ℕ) : ℤ) ∧
        (k : ℤ) ^ 2 + 4 * ((0 : ℕ) : ℤ) ^ 2 = n from ⟨hk0, Int.le_refl _, ek.mpr (by rw [e0]; exact hk)⟩),
        if_pos hk]; ring
    · rw [if_neg (show ¬ ((0 : ℤ) ≤ k ∧ (0 : ℤ) ≤ ((0 : ℕ) : ℤ) ∧
        (k : ℤ) ^ 2 + 4 * ((0 : ℕ) : ℤ) ^ 2 = n) from fun h => hk (by rw [← e0]; exact ek.mp h.2.2)),
        if_neg hk]; rfl
  · rw [if_neg hc]
    have hc' : (0 : ℤ) < c := by omega
    by_cases hk : k ^ 2 + 4 * c ^ 2 = n
    · rw [if_pos (show (0 : ℤ) ≤ k ∧ (0 : ℤ) ≤ (c : ℤ) ∧ (k : ℤ) ^ 2 + 4 * (c : ℤ) ^ 2 = n from
          ⟨hk0, Int.le_of_lt hc', ek.mpr hk⟩),
        if_pos (show (0 : ℤ) ≤ k ∧ (0 : ℤ) < (c : ℤ) ∧ (k : ℤ) ^ 2 + 4 * (c : ℤ) ^ 2 = n from
          ⟨hk0, hc', ek.mpr hk⟩), if_pos (show k ^ 2 + 4 * c ^ 2 = n ∧ 0 < c from ⟨hk, by omega⟩)]
      ring
    · rw [if_neg (show ¬ ((0 : ℤ) ≤ k ∧ (0 : ℤ) ≤ (c : ℤ) ∧ (k : ℤ) ^ 2 + 4 * (c : ℤ) ^ 2 = n) from
          fun h => hk (ek.mp h.2.2)),
        if_neg (show ¬ ((0 : ℤ) ≤ k ∧ (0 : ℤ) < (c : ℤ) ∧ (k : ℤ) ^ 2 + 4 * (c : ℤ) ^ 2 = n) from
          fun h => hk (ek.mp h.2.2)),
        if_neg (show ¬ (k ^ 2 + 4 * c ^ 2 = n ∧ 0 < c) from fun h => hk h.1)]; rfl

theorem thetaCoeff_regD (n : ℕ) : thetaCoeff n = regB n + 2 * regD n := by
  have split : thetaCoeff n = tcBox n (fun a c => if 0 ≤ c then tcTerm n a c else 0) +
      tcBox n (fun a c => if c < 0 then tcTerm n a c else 0) := by
    rw [thetaCoeff_eq_box, ← tcBox_add]
    exact tcBox_congr fun a c _ _ => by
      by_cases hc : 0 ≤ c
      · rw [if_pos hc, if_neg (by omega), Int.add_zero]
      · rw [if_neg hc, if_pos (by omega), Int.zero_add]
  have qp := tcBox_quad n (regGp n) (fun x y h => by
    unfold regGp; exact if_neg fun h' => by omega)
  have qm := tcBox_quad n (regGm n) (fun x y h => by
    unfold regGm; exact if_neg fun h' => by omega)
  rw [split, box_p, box_m, qp, qm, ← tcS_add]
  rw [tcS_congr _ fun k _ => by rw [← tcS_add]]
  rw [tcS_congr _ fun k _ => tcS_congr _ fun c _ => pt_term n k c]
  rw [tcS_congr _ fun k _ => by rw [tcS_add, tcS_mul]]
  rw [tcS_add, tcS_mul]
  congr 1
  refine tcS_congr _ fun k _ => ?_
  rw [tcS_one (i0 := 0) _ (Nat.succ_pos n) (fun c _ hne => if_neg hne), if_pos rfl]

/-- **The theta coefficients are the coefficients of `(1 + 2Ψ_A)Ψ_B`.** -/
theorem thetaCoeff_reg (n : ℕ) : thetaCoeff n = regB n + 2 * regConv n := by
  rw [thetaCoeff_regD, regConv_eq]

end TDLean.Millennium.BSD.CF
