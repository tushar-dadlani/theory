/-
  TDLean.Constructive.CxBSDpQ2 -- **BSD for `E_p : y² = x³ − p²x`: the rotation by `1 + i` of the dual lattice
  coefficients, uniform in `p`** (generic analogue of `CxBSD41Q2`), choice-free.

  UNCONDITIONAL, finite. With `N = 4p`, `Cx.chZP p x = χ_p(x mod p)` on integers:
  * `Cx.TP_md`, `Cx.TqP_md`: on integer points the weight tables factor as a mod-4 part times
    `χ_p(a² + b²)` (`P41`, `gq41` of `CxBSD41Defs`), with no table over `p`;
  * the mod-4 rotation identity `Cx.rot4P_tab` (a `4 × 4` table check) and the symmetrisation over the eight
    symmetries `(±a, ±b)`, `(±b, ±a)` (`Cx.S41_sym`);
  * **`Cx.rotP_odd`**: `cUP (4p) (TqP p) (2k+1) = 0`;
  * **`Cx.rotP_even`**: if `χ_p(2n) = χ_p(2) χ_p(n)` for all `n` (`ChiMul2P p`, true for every odd prime: see
    `BSDpThetaQ1`), then `cUP (4p) (TqP p) (2k) = 4 χ_p(2) · cUP (4p) (TP p) k`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDpQ1
import TDLean.Constructive.CxBSD41Q2

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## Residues mod 4 and mod `p` of the residues mod `4p` -/

/-- `x mod 4` as a natural number. -/
abbrev m4P (x : Int) : Nat := (x % 4).toNat

/-- **`χ_p` on integers**. -/
abbrev chZP (p : Nat) (x : Int) : Int := chiP p (x % (p : Int)).toNat

/-- The hypothesis `χ_p(2n) = χ_p(2) χ_p(n)`. -/
abbrev ChiMul2P (p : Nat) : Prop := ∀ n : Int, chZP p (2 * n) = chiP p 2 * chZP p n

theorem mdP_m4 {p : Nat} (hp : 0 < p) (x : Int) : mdP (4 * p) x % 4 = m4P x := by
  have hc := mdP_cast (show 0 < 4 * p by omega) x
  have hd : (4 : Int) ∣ ((4 * p : Nat) : Int) := ⟨(p : Int), by push_cast; iring⟩
  have e := Int.emod_emod_of_dvd x hd
  have e2 : ((mdP (4 * p) x % 4 : Nat) : Int) = ((mdP (4 * p) x : Nat) : Int) % 4 := Int.natCast_emod _ _
  rw [hc, e] at e2
  unfold m4P
  omega

theorem mdP_modp {p : Nat} (hp : 0 < p) (x : Int) : ((mdP (4 * p) x : Nat) : Int) % (p : Int) = x % (p : Int) := by
  rw [mdP_cast (show 0 < 4 * p by omega) x]
  exact Int.emod_emod_of_dvd x ⟨4, by push_cast; iring⟩

theorem sqmodP (p : Int) (A B A' B' : Int) (hA : A % p = A' % p) (hB : B % p = B' % p) :
    (A * A + B * B) % p = (A' * A' + B' * B') % p := by
  rw [Int.add_emod, Int.mul_emod A, Int.mul_emod B, hA, hB, ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]

theorem chiP_mod (p r : Nat) : chiP p (r % p) = chiP p r := by
  unfold chiP
  rw [Nat.mod_mod]

/-- `χ_p((r² + s²) mod p)` for the residues `r = a mod 4p`, `s = b mod 4p`. -/
theorem chiP_md {p : Nat} (hp : 0 < p) (r s : Nat) (a b : Int) (hr : (r : Int) % (p : Int) = a % (p : Int))
    (hs : (s : Int) % (p : Int) = b % (p : Int)) :
    chiP p ((r * r + s * s) % p) = chZP p (a * a + b * b) := by
  unfold chZP
  congr 1
  have h1 := Int.emod_nonneg (a * a + b * b) (show (p : Int) ≠ 0 by omega)
  have h2 : (((r * r + s * s) % p : Nat) : Int) = ((r : Int) * r + (s : Int) * s) % (p : Int) := by
    rw [Int.natCast_emod]; push_cast; rfl
  have h3 := sqmodP (p : Int) _ _ _ _ hr hs
  rw [h3] at h2
  generalize (a * a + b * b) % (p : Int) = z at *
  omega

theorem chiP_md' {p : Nat} (hp : 0 < p) (r s : Nat) (a b : Int) (hr : (r : Int) % (p : Int) = a % (p : Int))
    (hs : (s : Int) % (p : Int) = b % (p : Int)) :
    chiP p (((r % p) * (r % p) + (s % p) * (s % p)) % p) = chZP p (a * a + b * b) := by
  refine chiP_md hp _ _ a b ?_ ?_
  · rw [Int.natCast_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), hr]
  · rw [Int.natCast_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), hs]

/-- **The weight table on integer points.** -/
theorem TP_md {p : Nat} (hp : 0 < p) (a b : Int) :
    TP p (mdP (4 * p) a) (mdP (4 * p) b) = P41 (m4P a) (m4P b) * chZP p (a * a + b * b) := by
  unfold TP CP
  rw [mdP_m4 hp, mdP_m4 hp, chiP_md' hp _ _ a b (mdP_modp hp a) (mdP_modp hp b)]

/-- **The dual table on integer points.** -/
theorem TqP_md {p : Nat} (hp : 0 < p) (a b : Int) :
    TqP p (mdP (4 * p) a) (mdP (4 * p) b) = gq41 (m4P a) (m4P b) * chZP p (a * a + b * b) := by
  unfold TqP
  rw [mdP_m4 hp, mdP_m4 hp, chiP_md hp _ _ a b (mdP_modp hp a) (mdP_modp hp b)]

/-! ## The mod-4 identity -/

abbrev U1q4 (r s : Nat) : Nat := (r + (4 - s)) % 4
abbrev U2q4 (r s : Nat) : Nat := (r + s) % 4
abbrev U3q4 (r s : Nat) : Nat := ((4 - r) % 4 + (4 - s)) % 4
abbrev U4q4 (r s : Nat) : Nat := (s + (4 - r)) % 4
abbrev V1q4 (r : Nat) : Nat := (4 - r) % 4

def Ah4 (r s : Nat) : Int :=
  gq41 (U1q4 r s) (U2q4 r s) - gq41 (U3q4 r s) (U4q4 r s) + gq41 (U2q4 r s) (U1q4 r s) - gq41 (U4q4 r s) (U3q4 r s)
    - gq41 (U4q4 r s) (U2q4 r s) - gq41 (U3q4 r s) (U1q4 r s) + gq41 (U2q4 r s) (U4q4 r s) + gq41 (U1q4 r s) (U3q4 r s)

def Bh4 (r s : Nat) : Int :=
  -gq41 (U1q4 r s) (U2q4 r s) - gq41 (U3q4 r s) (U4q4 r s) + gq41 (U2q4 r s) (U1q4 r s) + gq41 (U4q4 r s) (U3q4 r s)
    + gq41 (U4q4 r s) (U2q4 r s) - gq41 (U3q4 r s) (U1q4 r s) + gq41 (U2q4 r s) (U4q4 r s) - gq41 (U1q4 r s) (U3q4 r s)

def Af4 (r s : Nat) : Int := P41 r s - P41 (V1q4 r) s + P41 r (V1q4 s) - P41 (V1q4 r) (V1q4 s)

def Bf4 (r s : Nat) : Int := P41 s r - P41 (V1q4 s) r + P41 s (V1q4 r) - P41 (V1q4 s) (V1q4 r)

theorem rot4P_tab : ∀ r, r < 4 → ∀ s, s < 4 → Ah4 r s = 4 * Af4 r s ∧ Bh4 r s = 4 * Bf4 r s := by
  decide +kernel

theorem m4P_lt (a : Int) : m4P a < 4 := by unfold m4P; omega

theorem m4_1 (a b : Int) : m4P (a - b) = U1q4 (m4P a) (m4P b) := by unfold m4P U1q4; omega
theorem m4_2 (a b : Int) : m4P (a + b) = U2q4 (m4P a) (m4P b) := by unfold m4P U2q4; omega
theorem m4_3 (a b : Int) : m4P (-a - b) = U3q4 (m4P a) (m4P b) := by unfold m4P U3q4; omega
theorem m4_4 (a b : Int) : m4P (-a + b) = U4q4 (m4P a) (m4P b) := by unfold m4P U4q4; omega
theorem m4_5 (a b : Int) : m4P (a - -b) = U2q4 (m4P a) (m4P b) := by unfold m4P U2q4; omega
theorem m4_6 (a b : Int) : m4P (a + -b) = U1q4 (m4P a) (m4P b) := by unfold m4P U1q4; omega
theorem m4_7 (a b : Int) : m4P (-a - -b) = U4q4 (m4P a) (m4P b) := by unfold m4P U4q4; omega
theorem m4_8 (a b : Int) : m4P (-a + -b) = U3q4 (m4P a) (m4P b) := by unfold m4P U3q4; omega
theorem m4_9 (a b : Int) : m4P (b - a) = U4q4 (m4P a) (m4P b) := by unfold m4P U4q4; omega
theorem m4_10 (a b : Int) : m4P (b + a) = U2q4 (m4P a) (m4P b) := by unfold m4P U2q4; omega
theorem m4_11 (a b : Int) : m4P (-b - a) = U3q4 (m4P a) (m4P b) := by unfold m4P U3q4; omega
theorem m4_12 (a b : Int) : m4P (-b + a) = U1q4 (m4P a) (m4P b) := by unfold m4P U1q4; omega
theorem m4_13 (a b : Int) : m4P (b - -a) = U2q4 (m4P a) (m4P b) := by unfold m4P U2q4; omega
theorem m4_14 (a b : Int) : m4P (b + -a) = U4q4 (m4P a) (m4P b) := by unfold m4P U4q4; omega
theorem m4_15 (a b : Int) : m4P (-b - -a) = U1q4 (m4P a) (m4P b) := by unfold m4P U1q4; omega
theorem m4_16 (a b : Int) : m4P (-b + -a) = U3q4 (m4P a) (m4P b) := by unfold m4P U3q4; omega
theorem m4_41 (a : Int) : m4P (-a) = V1q4 (m4P a) := by unfold m4P V1q4; omega

/-- The mod-4 part of the rotated dual weight. -/
abbrev hq4P (a b : Int) : Int := gq41 (m4P (a - b)) (m4P (a + b)) * (a - b)

/-- The mod-4 part of the weight. -/
abbrev fq4P (a b : Int) : Int := P41 (m4P a) (m4P b) * a

theorem hsym4P (a b : Int) : sym41 hq4P a b = Ah4 (m4P a) (m4P b) * a + Bh4 (m4P a) (m4P b) * b := by
  unfold sym41 hq4P Ah4 Bh4
  rw [m4_1, m4_2, m4_3, m4_4, m4_5, m4_6, m4_7, m4_8, m4_9, m4_10, m4_11, m4_12,
    m4_13, m4_14, m4_15, m4_16]
  iring

theorem fsym4P (a b : Int) : sym41 fq4P a b = Af4 (m4P a) (m4P b) * a + Bf4 (m4P a) (m4P b) * b := by
  unfold sym41 fq4P Af4 Bf4
  rw [m4_41, m4_41]
  iring

theorem sym4P_rot (a b : Int) : sym41 hq4P a b = 4 * sym41 fq4P a b := by
  rw [hsym4P, fsym4P]
  obtain ⟨h1, h2⟩ := rot4P_tab _ (m4P_lt a) _ (m4P_lt b)
  rw [h1, h2]; iring

/-- A factor depending only on `a² + b²` comes out of the symmetrisation. -/
theorem sym41_K (K : Int → Int) (g : Int → Int → Int) (a b : Int) :
    sym41 (fun x y => K (x * x + y * y) * g x y) a b = K (a * a + b * b) * sym41 g a b := by
  unfold sym41
  have e1 : -a * -a + b * b = a * a + b * b := by iring
  have e2 : a * a + -b * -b = a * a + b * b := by iring
  have e3 : -a * -a + -b * -b = a * a + b * b := by iring
  have e4 : b * b + a * a = a * a + b * b := by iring
  have e5 : -b * -b + a * a = a * a + b * b := by iring
  have e6 : b * b + -a * -a = a * a + b * b := by iring
  have e7 : -b * -b + -a * -a = a * a + b * b := by iring
  try dsimp only
  rw [e1, e2, e3, e4, e5, e6, e7]
  iring

/-! ## The weights on the lattice -/

/-- The rotated dual weight `Tq(a − b, a + b)·(a − b)`. -/
abbrev hqP (p : Nat) (a b : Int) : Int := TqP p (mdP (4 * p) (a - b)) (mdP (4 * p) (a + b)) * (a - b)

/-- The weight `T(a, b)·a`. -/
abbrev fqP (p : Nat) (a b : Int) : Int := TP p (mdP (4 * p) a) (mdP (4 * p) b) * a

theorem hqP_eq {p : Nat} (hp : 0 < p) (hχ : ChiMul2P p) (a b : Int) :
    hqP p a b = chiP p 2 * chZP p (a * a + b * b) * hq4P a b := by
  unfold hqP hq4P
  rw [TqP_md hp, show (a - b) * (a - b) + (a + b) * (a + b) = 2 * (a * a + b * b) by iring, hχ]
  iring

theorem fqP_eq {p : Nat} (hp : 0 < p) (a b : Int) : fqP p a b = chZP p (a * a + b * b) * fq4P a b := by
  unfold fqP fq4P
  rw [TP_md hp]
  iring

theorem symP_rot {p : Nat} (hp : 0 < p) (hχ : ChiMul2P p) (a b : Int) :
    sym41 (hqP p) a b = (4 * chiP p 2) * sym41 (fqP p) a b := by
  have e1 : sym41 (hqP p) a b = sym41 (fun x y => (chiP p 2 * chZP p (x * x + y * y)) * hq4P x y) a b := by
    unfold sym41; simp only [hqP_eq hp hχ]
  have e2 : sym41 (fqP p) a b = sym41 (fun x y => chZP p (x * x + y * y) * fq4P x y) a b := by
    unfold sym41; simp only [fqP_eq hp]
  rw [e1, e2, sym41_K (fun n => chiP p 2 * chZP p n) hq4P, sym41_K (fun n => chZP p n) fq4P, sym4P_rot]
  iring

/-! ## Parity -/

theorem gq41_par : ∀ x, x < 4 → ∀ y, y < 4 → x % 2 = y % 2 ∨ gq41 x y = 0 := by decide

/-- **The odd dual coefficients vanish.** -/
theorem rotP_odd {p : Nat} (hp : 0 < p) (k : Nat) : cUP (4 * p) (TqP p) (2 * k + 1) = 0 := by
  unfold cUP
  refine zbx41_zero fun a _ _ => zbx41_zero fun b _ _ => ?_
  by_cases h : a * a + b * b = ((2 * k + 1 : Nat) : Int)
  · rw [if_pos h, TqP_md hp]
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
abbrev XqP (p k : Nat) (m n : Int) : Int :=
  if m * m + n * n = ((2 * k : Nat) : Int) then TqP p (mdP (4 * p) m) (mdP (4 * p) n) * m else 0

theorem rotAP (p k : Nat) (m n : Int) (hm1 : -((2 * k : Nat) : Int) ≤ m) (hm2 : m ≤ ((2 * k : Nat) : Int))
    (hn1 : -((2 * k : Nat) : Int) ≤ n) (hn2 : n ≤ ((2 * k : Nat) : Int)) :
    XqP p k m n = zbx41 (fun a => zbx41 (fun b => if a - b = m ∧ a + b = n then XqP p k m n else 0) (2 * k))
      (2 * k) := by
  by_cases h : m * m + n * n = ((2 * k : Nat) : Int)
  · have pm := sqpar41 m
    have pn := sqpar41 n
    have hpar : (m + n) % 2 = 0 := by
      generalize m * m = A at *; generalize n * n = B at *; push_cast at h; omega
    exact (pick2_41 _ m n (2 * k) hpar hm1 hm2 hn1 hn2).symm
  · have e : XqP p k m n = 0 := by unfold XqP; rw [if_neg h]
    rw [e]
    exact (zbx41_zero fun a _ _ => zbx41_zero fun b _ _ => by
      by_cases hc : a - b = m ∧ a + b = n
      · rw [if_pos hc]
      · rw [if_neg hc]).symm

theorem rotCP (p k : Nat) (a b : Int) :
    zbx41 (fun m => zbx41 (fun n => if a - b = m ∧ a + b = n then XqP p k m n else 0) (2 * k)) (2 * k) =
      XqP p k (a - b) (a + b) := by
  by_cases hin : (-((2 * k : Nat) : Int) ≤ a - b ∧ a - b ≤ ((2 * k : Nat) : Int)) ∧
      (-((2 * k : Nat) : Int) ≤ a + b ∧ a + b ≤ ((2 * k : Nat) : Int))
  · rw [zbx41_congr (g := fun m => if m = a - b then XqP p k m (a + b) else 0) fun m _ _ => by
      try dsimp only
      by_cases hm : m = a - b
      · rw [if_pos hm]
        rw [zbx41_congr (g := fun n => if n = a + b then XqP p k m n else 0) fun n _ _ => by
          try dsimp only
          by_cases hn : n = a + b
          · rw [if_pos hn, if_pos ⟨hm.symm, hn.symm⟩]
          · rw [if_neg hn, if_neg (fun h => hn h.2.symm)]]
        exact zbx41_pick (fun n => XqP p k m n) hin.2.1 hin.2.2
      · rw [if_neg hm]
        exact zbx41_zero fun n _ _ => by rw [if_neg (fun h => hm h.1.symm)]]
    exact zbx41_pick (fun m => XqP p k m (a + b)) hin.1.1 hin.1.2
  · have hX : XqP p k (a - b) (a + b) = 0 := by
      unfold XqP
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
theorem rotP_box (p k : Nat) : cUP (4 * p) (TqP p) (2 * k) = S41 k (hqP p) := by
  have e0 : cUP (4 * p) (TqP p) (2 * k) = zbx41 (fun m => zbx41 (fun n => XqP p k m n) (2 * k)) (2 * k) := rfl
  rw [e0]
  rw [zbx41_congr (g := fun m => zbx41 (fun n => zbx41 (fun a => zbx41 (fun b =>
      if a - b = m ∧ a + b = n then XqP p k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun m h1 h2 =>
    zbx41_congr fun n h3 h4 => rotAP p k m n h1 h2 h3 h4]
  rw [zbx41_congr (g := fun m => zbx41 (fun a => zbx41 (fun n => zbx41 (fun b =>
      if a - b = m ∧ a + b = n then XqP p k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun m _ _ =>
    zbx41_comm (fun n a => zbx41 (fun b => if a - b = m ∧ a + b = n then XqP p k m n else 0) (2 * k)) _ _]
  rw [zbx41_comm (fun m a => zbx41 (fun n => zbx41 (fun b =>
      if a - b = m ∧ a + b = n then XqP p k m n else 0) (2 * k)) (2 * k))]
  rw [zbx41_congr (g := fun a => zbx41 (fun m => zbx41 (fun b => zbx41 (fun n =>
      if a - b = m ∧ a + b = n then XqP p k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun a _ _ =>
    zbx41_congr fun m _ _ => zbx41_comm (fun n b => if a - b = m ∧ a + b = n then XqP p k m n else 0) _ _]
  rw [zbx41_congr (g := fun a => zbx41 (fun b => zbx41 (fun m => zbx41 (fun n =>
      if a - b = m ∧ a + b = n then XqP p k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun a _ _ =>
    zbx41_comm (fun m b => zbx41 (fun n => if a - b = m ∧ a + b = n then XqP p k m n else 0) (2 * k)) _ _]
  rw [zbx41_congr (g := fun a => zbx41 (fun b => if a * a + b * b = (k : Int) then hqP p a b else 0) (2 * k))
    fun a _ _ => zbx41_congr fun b _ _ => by
      rw [rotCP]
      unfold XqP
      have e : (a - b) * (a - b) + (a + b) * (a + b) = 2 * (a * a + b * b) := by iring
      rw [e]
      by_cases h : a * a + b * b = (k : Int)
      · rw [if_pos (by push_cast; omega), if_pos h]
      · rw [if_neg (by push_cast; omega), if_neg h]]
  unfold S41
  have hk : k ≤ 2 * k := by omega
  rw [zbx41_congr (g := fun a => zbx41 (fun b => if a * a + b * b = (k : Int) then hqP p a b else 0) k)
    fun a _ _ => zbx41_ext hk fun b hb => by
      have := sq_ge41 b (by omega); have := sq_nn41 a
      rw [if_neg (by generalize a * a = A at *; generalize b * b = B at *; omega)]]
  exact zbx41_ext hk fun a ha => zbx41_zero fun b _ _ => by
    have := sq_ge41 a (by omega); have := sq_nn41 b
    rw [if_neg (by generalize a * a = A at *; generalize b * b = B at *; omega)]

/-- **The even dual coefficients**: `cUP (4p) (TqP p) (2k) = 4 χ_p(2) · cUP (4p) (TP p) k`. -/
theorem rotP_even {p : Nat} (hp : 0 < p) (hχ : ChiMul2P p) (k : Nat) :
    cUP (4 * p) (TqP p) (2 * k) = (4 * chiP p 2) * cUP (4 * p) (TP p) k := by
  rw [rotP_box]
  have e1 := S41_sym k (hqP p)
  have e2 := S41_sym k (fqP p)
  have e3 : S41 k (sym41 (hqP p)) = (4 * chiP p 2) * S41 k (sym41 (fqP p)) := by
    rw [S41_congr k (g := fun a b => (4 * chiP p 2) * sym41 (fqP p) a b) (symP_rot hp hχ), S41_mul]
  have e4 : cUP (4 * p) (TP p) k = S41 k (fqP p) := rfl
  rw [e4]
  rw [e1, e2] at e3
  generalize S41 k (hqP p) = X at *
  generalize S41 k (fqP p) = Y at *
  generalize chiP p 2 = c at *
  have : 8 * X = 8 * ((4 * c) * Y) := by rw [e3]; iring
  generalize (4 * c) * Y = Z at *
  omega

end Cx

end TDLean.Constructive
