import TDLean.Millennium.BSDAdelChi1

/-!
# Adelic-lite layer over `ℤ[ω]`, place 3, I: the place-3 component in nine classes, choice-free

The place-3 component of the sextic Hecke character (`BSDAdelChi1.lam3G`)

    λ_3(z) = u · (Nz/3)^{v₃} · χ₃(uz)^{v₃} · Π_{ℓ ∣ n, ℓ ≠ 3} χ_ℓ(u)^{e_ℓ},      u = uW (kP z)

depends on the fuel `n` (`4|D|` for `lam3 D`, `|E|` for `lam3X E`) only through two residues:

* `b = v₃(n) mod 3` (the quadratic factor `(Nz/3)` is `1` on units: `leg_unitT`, so only `v₃ mod 3` of
  `v₃ mod 6` survives), and
* `c = e₉(n/3^{v₃(n)}) mod 3`, where `χ_ℓ(1 + ω) = ω^{2e₉(ℓ)}` (`chiL_uW1`) and `e₉` is the discrete
  logarithm on `(ℤ/9)^× / ±1` (`e₉(±1) = 0`, `e₉(±2) = 1`, `e₉(±4) = 2`).

**`lam3G_eq`**: `lam3G nq n = lam3c c b`, with the explicit nine-class family

    lam3c c b z = u · χ₃(uz)^b · ω^{2ck},      u = uW k,  k = kP z.

For `lam3 D` (`n = 4|D|`): `c = e₉(4D') mod 3`, `D' = |D|/3^{v₃(D)}` (`k3c`), `b = v₃(D) mod 3` (`k3v`);
for `lam3X E` (`n = |E|`): `c = e₉(E') mod 3` (`k3cX`). The 36 classes `(v₃ mod 6, D' mod 9)` of the
scoping document collapse to these 9 (`D' ↦ ±D'` and `v₃ ↦ v₃ + 3` do not change `λ_3`).

Also: the 3-adic valuation `v3N` and cofactor `r3N` (fuelled, multiplicative: `v3r_mul`), and the basic
properties of `lam3c` (multiplicative, `UZ`, `λ(1) = 1`, periodic mod `9`, mod `3` when `b = 0`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. The 3-adic valuation -/

/-- `v₃(n)` with fuel. -/
def v3F : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if 0 < n ∧ n % 3 = 0 then v3F f (n / 3) + 1 else 0

/-- **`v₃(n)`** (`v₃(0) = 0`). -/
def v3N (n : ℕ) : ℕ := v3F n n

/-- **The prime-to-3 part** `n / 3^{v₃(n)}`. -/
def r3N (n : ℕ) : ℕ := n / 3 ^ v3N n

theorem v3F_eq : ∀ (a m f : ℕ), 0 < m → m % 3 ≠ 0 → 3 ^ a * m ≤ f → v3F f (3 ^ a * m) = a
  | 0, m, f, _, h3, _ => by
    rw [pow_zero, Nat.one_mul]
    cases f with
    | zero => rfl
    | succ f => unfold v3F; rw [if_neg (fun h => h3 h.2)]
  | a + 1, m, f, hm, h3, hf => by
    have hpos : 0 < 3 ^ a * m := Nat.mul_pos (Nat.pow_pos (by decide)) hm
    have e : 3 ^ (a + 1) * m = 3 * (3 ^ a * m) := by rw [pow_succ]; ring
    rw [e] at hf ⊢
    obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 1 := ⟨f - 1, by omega⟩
    unfold v3F
    rw [if_pos ⟨by omega, by omega⟩, Nat.mul_div_cancel_left _ (by decide), v3F_eq a m f0 hm h3 (by omega)]

theorem v3N_eq {a m : ℕ} (hm : 0 < m) (h3 : m % 3 ≠ 0) : v3N (3 ^ a * m) = a :=
  v3F_eq a m _ hm h3 (le_refl _)

theorem r3N_eq {a m : ℕ} (hm : 0 < m) (h3 : m % 3 ≠ 0) : r3N (3 ^ a * m) = m := by
  unfold r3N
  rw [v3N_eq hm h3, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

theorem v3_exists : ∀ f n : ℕ, n ≤ f → 0 < n → ∃ a m, 0 < m ∧ m % 3 ≠ 0 ∧ n = 3 ^ a * m
  | 0, _, hn, h0 => absurd h0 (by omega)
  | f + 1, n, hn, h0 => by
    by_cases h : n % 3 = 0
    · obtain ⟨a, m, hm, h3, e⟩ := v3_exists f (n / 3) (by omega) (by omega)
      refine ⟨a + 1, m, hm, h3, ?_⟩
      have h' : n = 3 * (n / 3) := by omega
      rw [h', e, pow_succ]; ring
    · exact ⟨0, n, h0, h, by rw [pow_zero, Nat.one_mul]⟩

theorem mod3cT {m : ℕ} (h : m % 3 ≠ 0) : m % 3 = 1 ∨ m % 3 = 2 := by
  rcases Nat.lt_or_ge (m % 3) 2 with h' | h'
  · exact Or.inl (by omega)
  · exact Or.inr (by have := Nat.mod_lt m (show 3 > 0 by decide); omega)

theorem mod3_mul {m k : ℕ} (hm : m % 3 ≠ 0) (hk : k % 3 ≠ 0) : (m * k) % 3 ≠ 0 := by
  rw [Nat.mul_mod]
  rcases mod3cT hm with h1 | h1 <;> rcases mod3cT hk with h2 | h2 <;> rw [h1, h2] <;> decide

/-- **`v₃` is additive and the cofactor multiplicative.** -/
theorem v3r_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    v3N (x * y) = v3N x + v3N y ∧ r3N (x * y) = r3N x * r3N y := by
  obtain ⟨a, m, hm, h3, rfl⟩ := v3_exists x x (le_refl _) hx
  obtain ⟨b, k, hk, h3', rfl⟩ := v3_exists y y (le_refl _) hy
  have e : 3 ^ a * m * (3 ^ b * k) = 3 ^ (a + b) * (m * k) := by rw [pow_add]; ring
  rw [e, v3N_eq (Nat.mul_pos hm hk) (mod3_mul h3 h3'), r3N_eq (Nat.mul_pos hm hk) (mod3_mul h3 h3'),
    v3N_eq hm h3, v3N_eq hk h3', r3N_eq hm h3, r3N_eq hk h3']
  exact ⟨rfl, rfl⟩

theorem r3N_mod {n : ℕ} (hn : 0 < n) : 0 < r3N n ∧ r3N n % 3 ≠ 0 := by
  obtain ⟨a, m, hm, h3, rfl⟩ := v3_exists n n (le_refl _) hn
  rw [r3N_eq hm h3]
  exact ⟨hm, h3⟩

theorem v3N_prime {l : ℕ} (hl : IsPrime l) (h3 : l ≠ 3) : v3N l = 0 ∧ r3N l = l := by
  have hl3 : l % 3 ≠ 0 := fun h => by
    rcases hl.2 3 (Nat.dvd_of_mod_eq_zero h) with e | e
    · exact absurd e (by decide)
    · exact h3 e.symm
  have hpos : 0 < l := by have := hl.1; omega
  have h1 := v3N_eq (a := 0) hpos hl3
  have h2 := r3N_eq (a := 0) hpos hl3
  rw [pow_zero, Nat.one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-! ## 2. `ω`-powers -/

theorem om_powT (j : ℕ) : ∀ n : ℕ, om j ^ n = om (j * n)
  | 0 => by rw [pow_zero, Nat.mul_zero, om_zero]
  | n + 1 => by rw [pow_succ, om_powT j n, ← om_add, Nat.mul_succ]

theorem om_congr3 {i j : ℕ} (h : i % 3 = j % 3) : om i = om j := by
  rw [← om_mod i, ← om_mod j, h]

theorem om_pow_modT (j v : ℕ) : om j ^ v = om j ^ (v % 3) := by
  rw [om_powT, om_powT]
  refine om_congr3 ?_
  rw [Nat.mul_mod, Nat.mul_mod j (v % 3), Nat.mod_mod]

theorem uW_pow6T : ∀ k, k < 6 → uW k = uW 1 ^ (k + 6) := by decide +kernel

theorem chiL_pow_succ {l : ℕ} (hl : IsPrime l) (h3 : l ≠ 3) (z : ZW) :
    ∀ n : ℕ, chiL l (z ^ (n + 1)) = chiL l z ^ (n + 1)
  | 0 => by rw [pow_one, pow_one]
  | n + 1 => by rw [pow_succ z (n + 1), chiL_mul hl h3, chiL_pow_succ hl h3 z n, ← pow_succ]

/-- **`χ_ℓ(uW k) = ω^{2k e₉(ℓ)}`** at a prime `ℓ ≠ 3`. -/
theorem chiL_uWk {l : ℕ} (hl : IsPrime l) (h3 : l ≠ 3) {k : ℕ} (hk : k < 6) :
    chiL l (uW k) = om (2 * k * e9 l) := by
  rw [uW_pow6T k hk, show k + 6 = (k + 5) + 1 by omega, chiL_pow_succ hl h3, chiL_uW1 hl h3, om_powT]
  refine om_congr3 ?_
  rw [show 2 * e9 (l : ℤ) * (k + 5 + 1) = 2 * k * e9 (l : ℤ) + 3 * (4 * e9 (l : ℤ)) by ring,
    Nat.add_mul_mod_self_left]

/-! ## 3. The multiplicative function `φ` behind the cubic product -/

/-- `φ(n) = A^{v₃(n)} ω^{2k e₉(n/3^{v₃})}` (`φ(0) = 0`), completely multiplicative. -/
def phi3 (A : ZW) (k : ℕ) (n : ℕ) : ZW :=
  if n = 0 then 0 else A ^ v3N n * om (2 * k * e9 (r3N n : ℤ))

theorem phi3_one (A : ZW) (k : ℕ) : phi3 A k 1 = 1 := by
  unfold phi3
  rw [if_neg (by decide), show v3N 1 = 0 by decide, show r3N 1 = 1 by decide,
    show e9 ((1 : ℕ) : ℤ) = 0 by decide, pow_zero, Nat.mul_zero, om_zero, _root_.one_mul]

theorem phi3_three (A : ZW) (k : ℕ) : phi3 A k 3 = A := by
  unfold phi3
  rw [if_neg (by decide), show v3N 3 = 1 by decide, show r3N 3 = 1 by decide,
    show e9 ((1 : ℕ) : ℤ) = 0 by decide, pow_one, Nat.mul_zero, om_zero, _root_.mul_one]

theorem phi3_prime (A : ZW) (k : ℕ) {l : ℕ} (hl : IsPrime l) (h3 : l ≠ 3) :
    phi3 A k l = om (2 * k * e9 l) := by
  obtain ⟨hv, hr⟩ := v3N_prime hl h3
  unfold phi3
  rw [if_neg (by have := hl.1; omega), hv, hr, pow_zero, _root_.one_mul]

theorem e9_mul3 (k : ℕ) {x y : ℕ} (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) :
    (2 * k * e9 ((x * y : ℕ) : ℤ)) % 3 = (2 * k * e9 (x : ℤ) + 2 * k * e9 (y : ℤ)) % 3 := by
  have hx' : 0 < (x : ℤ) % 3 := by rcases mod3cT hx with h | h <;> omega
  have hy' : 0 < (y : ℤ) % 3 := by rcases mod3cT hy with h | h <;> omega
  have he := e9_mul hx' hy'
  rw [Nat.cast_mul, Nat.mul_mod, he, ← Nat.mul_mod, Nat.mul_add]

theorem phi3_mul (A : ZW) (k : ℕ) (x y : ℕ) : phi3 A k (x * y) = phi3 A k x * phi3 A k y := by
  unfold phi3
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [Nat.zero_mul, if_pos rfl, MulZeroClass.zero_mul]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [Nat.mul_zero, if_pos rfl, MulZeroClass.mul_zero]
  rw [if_neg (Nat.pos_iff_ne_zero.mp (Nat.mul_pos hx hy)), if_neg (Nat.pos_iff_ne_zero.mp hx),
    if_neg (Nat.pos_iff_ne_zero.mp hy)]
  obtain ⟨hv, hr⟩ := v3r_mul hx hy
  rw [hv, hr, pow_add, om_congr3 (e9_mul3 k (r3N_mod hx).2 (r3N_mod hy).2), om_add]
  ring

/-! ## 4. The nine-class family -/

/-- **The place-3 character of class `(c, b)`**: `λ(z) = u · χ₃(uz)^b · ω^{2ck}`, `u = uW k`, `k = kP z`. -/
def lam3c (c b : ℕ) (z : ZW) : ZW := uW (kP z) * chi3S (uW (kP z) * z) ^ b * om (2 * c * kP z)

theorem leg_unit_tabT : ∀ r, r < 3 → ∀ s, s < 3 → kTab r s < 6 → leg 3 (nW ⟨(r : ℤ), (s : ℤ)⟩) = 1 := by
  decide +kernel

theorem wdvd_z3 (z : ZW) : WDvd 3 (z - z3 z) := by
  have e := z3_dec z
  generalize z3 z = a at e ⊢
  refine ⟨⟨z.re / 3, z.im / 3⟩, ?_⟩
  calc z - a = (a + ((3 : ℤ) : ZW) * ⟨z.re / 3, z.im / 3⟩) - a := congrArg (· - a) e
    _ = _ := by ring

/-- **The quadratic factor is trivial on units**: `(Nz/3) = 1` when `3 ∤ Nz`. -/
theorem leg_unitT {z : ZW} (hk : kP z < 6) : leg 3 (nW z) = 1 := by
  rw [leg_congr 3 (nW_sub_dvd (wdvd_z3 z))]
  exact leg_unit_tabT _ (r3_lt _) _ (r3_lt _) hk

/-- **The place-3 component in the nine classes.** -/
theorem lam3G_eq (nq : ℕ) {nc : ℕ} (hnc : 0 < nc) (z : ZW) :
    lam3G nq nc z = lam3c (e9 (r3N nc : ℤ) % 3) (v3N nc % 3) z := by
  unfold lam3G lam3c
  rcases Nat.lt_or_ge (kP z) 6 with hk | hk
  · rw [pf_one_of nq nq (le_refl _) (fun l _ _ => by
        by_cases h : l = 3
        · rw [if_pos h, leg_unitT hk]
        · rw [if_neg h]),
      pf_eval (φ := phi3 (chi3S (uW (kP z) * z)) (kP z)) (phi3_one _ _) (phi3_mul _ _) nc nc (le_refl _) hnc
        (fun l hl _ => by
          by_cases h : l = 3
          · rw [if_pos h, h, phi3_three]
          · rw [if_neg h, phi3_prime _ _ hl h, chiL_uWk hl h hk])]
    unfold phi3
    rw [if_neg (Nat.pos_iff_ne_zero.mp hnc), Int.cast_one, _root_.mul_one]
    have hA : chi3S (uW (kP z) * z) ^ v3N nc = chi3S (uW (kP z) * z) ^ (v3N nc % 3) := by
      unfold chi3S; exact om_pow_modT _ _
    rw [hA, om_congr3 (i := 2 * kP z * e9 (r3N nc : ℤ)) (j := 2 * (e9 (r3N nc : ℤ) % 3) * kP z) (by
      rw [show 2 * (e9 (r3N nc : ℤ) % 3) * kP z = (2 * kP z) * (e9 (r3N nc : ℤ) % 3) by ring,
        Nat.mul_mod (2 * kP z) (e9 (r3N nc : ℤ) % 3), Nat.mod_mod, ← Nat.mul_mod])]
    ring
  · have h6 : kP z = 6 := by have := kP_lt7 z; omega
    rw [h6, show uW 6 = 0 from rfl]; ring

/-- The class invariants of `D`: `b = v₃(D) mod 3`. -/
def k3v (D : ℤ) : ℕ := v3N D.natAbs % 3

/-- `c = e₉(4D') mod 3`, `D' = |D|/3^{v₃(D)}` (for `lam3 D`, fuel `4|D|`). -/
def k3c (D : ℤ) : ℕ := e9 (4 * (r3N D.natAbs : ℤ)) % 3

/-- `c = e₉(E') mod 3`, `E' = |E|/3^{v₃(E)}` (for `lam3X E`, fuel `|E|`). -/
def k3cX (E : ℤ) : ℕ := e9 (r3N E.natAbs : ℤ) % 3

theorem v3r_four {n : ℕ} (hn : 0 < n) : v3N (4 * n) = v3N n ∧ r3N (4 * n) = 4 * r3N n := by
  obtain ⟨hv, hr⟩ := v3r_mul (show 0 < 4 by decide) hn
  rw [hv, hr, show v3N 4 = 0 by decide, show r3N 4 = 4 by decide, Nat.zero_add]
  exact ⟨rfl, rfl⟩

/-- **`lam3 D` is the class `(k3c D, k3v D)`.** -/
theorem lam3_eq {D : ℤ} (hD : D ≠ 0) (z : ZW) : lam3 D z = lam3c (k3c D) (k3v D) z := by
  have hn : 0 < D.natAbs := Int.natAbs_pos.mpr hD
  unfold lam3 k3c k3v
  rw [lam3G_eq _ (by omega), (v3r_four hn).1, (v3r_four hn).2]
  push_cast
  rfl

/-- **`lam3X E` is the class `(k3cX E, k3v E)`.** -/
theorem lam3X_eq {E : ℤ} (hE : E ≠ 0) (z : ZW) : lam3X E z = lam3c (k3cX E) (k3v E) z := by
  unfold lam3X k3cX k3v
  exact lam3G_eq _ (Int.natAbs_pos.mpr hE) z

/-! ## 5. Properties of the family -/

/-- A representative fuel of each class. -/
def nRep (c b : ℕ) : ℕ := 3 ^ b * (if c = 0 then 1 else if c = 1 then 2 else 4)

theorem nRep_cls : ∀ c, c < 3 → ∀ b, b < 3 →
    0 < nRep c b ∧ e9 (r3N (nRep c b) : ℤ) % 3 = c ∧ v3N (nRep c b) % 3 = b := by decide +kernel

theorem lam3c_rep {c b : ℕ} (hc : c < 3) (hb : b < 3) (z : ZW) : lam3c c b z = lam3G 1 (nRep c b) z := by
  obtain ⟨h0, h1, h2⟩ := nRep_cls c hc b hb
  rw [lam3G_eq 1 h0, h1, h2]

theorem lam3c_mul {c b : ℕ} (hc : c < 3) (hb : b < 3) (z w : ZW) :
    lam3c c b (z * w) = lam3c c b z * lam3c c b w := by
  rw [lam3c_rep hc hb, lam3c_rep hc hb, lam3c_rep hc hb, lam3G_mul]

theorem lam3c_UZ {c b : ℕ} (hc : c < 3) (hb : b < 3) (z : ZW) : UZ (lam3c c b z) := by
  rw [lam3c_rep hc hb]; exact lam3G_UZ _ _ z

theorem lam3c_one : ∀ c, c < 3 → ∀ b, b < 3 → lam3c c b 1 = 1 := by decide +kernel

theorem lam3c_congr9 (c b : ℕ) {z z' : ZW} (h : WDvd 9 (z - z')) : lam3c c b z = lam3c c b z' := by
  unfold lam3c
  have hk := kP_congr9 h
  rw [hk, chi3S_congr (z := uW (kP z') * z) (u := uW (kP z') * z') (by
    have := (wdvd_iff.mp (wdvd_mul_left (uW (kP z')) h)).2
    rwa [mul_sub, im_sub] at this)]

theorem lam3c_congr3 (c : ℕ) {z z' : ZW} (h : WDvd 3 (z - z')) : lam3c c 0 z = lam3c c 0 z' := by
  unfold lam3c
  obtain ⟨h1, h2⟩ := wdvd_iff.mp h
  rw [ZW.re_sub] at h1; rw [ZW.im_sub] at h2
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  rw [kP_congr (z' := z') (by omega) (by omega), pow_zero, pow_zero]

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam3_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam3_eq

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam3X_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam3X_eq

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam3c_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam3c_mul

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam3c_UZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam3c_UZ

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam3c_congr9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam3c_congr9

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam3c_congr3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam3c_congr3
