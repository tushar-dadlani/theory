import TDLean.Millennium.HeckeC3TorsorRoots
import TDLean.Millennium.HeckeC3PairCong

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# Route C+ (T4): the interface `LocalPC` and `PairCong ⇐ RootPoly ∧ LocalPC`

The explicit-algebra half of discharging `HeckeC3PairCong.PairCong` (`docs/placeat2_scoping.md` §5)
is reduced here to two named inputs about one explicit polynomial
`F = Σ_{k≤m} f_k X^k + lc·X^{m+1}` over `ℤ[i]` (`f : ℕ → GaussianInt`, `lc : GaussianInt`):

* **`RootPoly P f lc m`** (T1, "the full root set"; analytic, about route C's values): for every
  normalisation, `m + 1` **unit labels** `lab j = (g₁, g₂)` (`1 ≤ g₁, g₂ < p`) whose base values
  `x(lab j) = (obB … g₁ g₂).xs 0 ∈ CxQ` are **pairwise apart** (differences invertible) and are
  **roots of `F`**. (`deg F = m + 1 =` the number of these values, so `F = lc·∏(X − x(lab j))`; the
  intended `F` is the off-axis part of the `p`-division polynomial in `x`, `m + 1 = (p − 1)²/2`.)
* **`LocalPC p f lc m`** (T4, local algebra at `2`; this is what the "unramified at 2" side
  discharges): for every `r` (`r < p`, `p ∣ r² + 1`), a `LocalWit`:
  - a commutative ring `B` with `i² = −1`, `2` cancellable, `1 ∉ (1+i)B`;
  - **a root `t ∈ B` of `F`** (through `ℤ[i] → B`, `i ↦ iB`), with `lc` cancellable in `B`;
  - elements `a(x, y) ∈ B` with **`a_h·D_h(t) = N_h(t)`** and `D_h(t)` cancellable at every nonzero
    label (`N_h, D_h` the explicit ladder polynomials of `HeckeC3TorsorRoots`: `a_h` is "the orbit unit
    `w_h` at the place `t`");
  - **PC** and **Res** for `a` (the two congruences of `PairWit`).

  No `σ`-invariance, no route C identity, no map out of `CxQ`: those are supplied here.

**`pairCong_of_localPC`**: `p` prime, `p ≡ 1 (8)`, `RootPoly (p/2) f lc m`, `LocalPC p f lc m` ⟹
`PairCong p`. The `PairWit` is `(B, iB, a)`; its `sig` and `ident` fields are **transported**
(`TorsorAlg.transport_PS`): the polynomials `sigPoly` and `Eform` vanish at all `m + 1` roots
(`HeckeC3TorsorRoots.sigP_root`, `eform_root`), hence at `t`, and the denominators cancel.
With `HeckeC3PairCong.S_ne_of_pairCong` this gives `S_p ≠ 0` on route C's family from `RootPoly` and
`LocalPC` (`S_ne_of_localPC`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3LocalPC

open TDLean.Constructive
open TDLean.Millennium.HeckeC3Cx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC5Assembly (Wtot)
open TDLean.Millennium.HeckeC3Digit (obB tP per2_tP)
open TDLean.Millennium.HeckeC3Place (SigInv)
open TDLean.Millennium.HeckeC3PairCong (PairWit PairCong S_ne_of_pairCong)
open TDLean.Millennium.HeckeC3TorsorRoots
open TDLean.TorsorAlg (Fev PS gX gC prC prB transport_PS prC_gC prC_gX prB_gC prB_gX)
open TDLean.Millennium.BSD

/-! ## 1. The two inputs -/

/-- **T1, the root datum.** For every normalisation (`p = 2P + 1`): `m + 1` unit labels whose base values
are pairwise apart roots of `F = Σ_{k≤m} f_k X^k + lc X^{m+1}`. -/
def RootPoly (P : ℕ) (f : ℕ → GaussianInt) (lc : GaussianInt) (m : ℕ) : Prop :=
  ∀ (r : ℕ) (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)), r < 2 * P + 1 →
    ∃ lab : ℕ → ℕ × ℕ,
      (∀ j, j < m + 1 → (lab j).1 ≠ 0 ∧ (lab j).1 < 2 * P + 1 ∧ (lab j).2 ≠ 0 ∧ (lab j).2 < 2 * P + 1) ∧
      (∀ j k, j < m + 1 → k < m + 1 → j ≠ k →
        ∃ u, (xv P r hP hm hr' h2k (lab j) - xv P r hP hm hr' h2k (lab k)) * u = 1) ∧
      (∀ j, j < m + 1 → Fev (gi CxQ.i CxQ.i_sq) f lc (m + 1) (xv P r hP hm hr' h2k (lab j)) = 0)

/-- **T4, the local witness at `r`.** See the module docstring. -/
structure LocalWit (p r : ℕ) (f : ℕ → GaussianInt) (lc : GaussianInt) (m : ℕ) where
  /-- the local ring (intended: a localisation at a prime over `2` of `ℤ_(2)[i][X]/F`, or an extension) -/
  B : Type
  [inst : CommRing B]
  iB : B
  hi : iB * iB = -1
  can2 : ∀ x : B, 2 * x = 0 → x = 0
  nondeg : ∀ w : B, (1 + iB) * w = 1 → False
  /-- the place: a root of `F` in `B` -/
  t : B
  root : Fev (gi iB hi) f lc (m + 1) t = 0
  lc_can : ∀ b : B, gi iB hi lc * b = 0 → b = 0
  /-- the images of the orbit units -/
  a : ℕ → ℕ → B
  den_can : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → ∀ b : B, Dd iB t p r x y * b = 0 → b = 0
  val : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → a x y * Dd iB t p r x y = Nn iB t p r x y
  /-- **PC**: `a_h + a_{ιh} ≡ 1 + i (mod 2(1+i))`, `ι(x, y) = (y, −x)` -/
  pc : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
    ∃ s, a x y + a y ((p - 1) * x % p) = (1 + iB) + 2 * (1 + iB) * s
  /-- **Res**: `a_h ≡ 1 (mod 1+i)` -/
  res : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → ∃ s, a x y = 1 + (1 + iB) * s

attribute [instance] LocalWit.inst

/-- **`LocalPC p f lc m`**: a local witness for every `r` with `r < p`, `p ∣ r² + 1`. -/
def LocalPC (p : ℕ) (f : ℕ → GaussianInt) (lc : GaussianInt) (m : ℕ) : Prop :=
  ∀ r : ℕ, r < p → (p : ℤ) ∣ (r : ℤ) ^ 2 + 1 → Nonempty (LocalWit p r f lc m)

/-! ## 2. Cancellation -/

section can

variable {B : Type} [CommRing B]

theorem can_mul {c d : B} (hc : ∀ b, c * b = 0 → b = 0) (hd : ∀ b, d * b = 0 → b = 0) :
    ∀ b, c * d * b = 0 → b = 0 := fun b h => hd b (hc _ (by rw [← mul_assoc]; exact h))

theorem can_vprod (g : ℕ → B) : ∀ n, (∀ k, k < n → ∀ b, g k * b = 0 → b = 0) →
    ∀ b, vprod g n * b = 0 → b = 0
  | 0, _ => fun b h => by rwa [vprod, one_mul] at h
  | n + 1, H => by
    rw [vprod]
    exact can_mul (can_vprod g n fun k hk => H k (Nat.lt_succ_of_lt hk)) (H n (Nat.lt_succ_self n))

end can

/-! ## 3. `PairCong` from the two inputs -/

section main

variable {P : ℕ} (hp : IsPrime (2 * P + 1)) (h8 : (2 * P + 1) % 8 = 1)

include hp h8 in
/-- **`RootPoly ∧ LocalPC ⟹ PairCong`** (`p = 2P + 1`). -/
theorem pairCong_of_localPC' {f : ℕ → GaussianInt} {lc : GaussianInt} {m : ℕ}
    (hR : RootPoly P f lc m) (hL : LocalPC (2 * P + 1) f lc m) : PairCong (2 * P + 1) := by
  intro r a₀ b₀ hsum hb2 hprim hrp hr hA
  have hP := one_le_of_p8 h8 hp.1
  have hm := four_of_p8 h8
  have hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1 := by rw [← pow_two]; exact hr
  have h2k := per2_tP hp h8
  obtain ⟨lab, hlab, hap, hroot⟩ := hR r hP hm hr' h2k hrp
  obtain ⟨W⟩ := hL r hrp hr
  have hp0 : 0 < 2 * P + 1 := Nat.succ_pos _
  -- the transport data
  have hT := transport_PS (gi CxQ.i CxQ.i_sq) (fun j => xv P r hP hm hr' h2k (lab j)) (gi W.iB W.hi) W.t gi_inj
    f lc m hap hroot W.root W.lc_can
  -- σ-invariance in `B`
  have hsigP : ∀ x y, x < 2 * P + 1 → y < 2 * P + 1 → (x ≠ 0 ∨ y ≠ 0) → sigPoly W.iB W.t (2 * P + 1) r x y = 0 := by
    intro x y hx hy hne
    have h := hT (sigPoly (gC (gi CxQ.i CxQ.i_sq) (fun j => xv P r hP hm hr' h2k (lab j)) (gi W.iB W.hi) W.t gI)
      (gX (gi CxQ.i CxQ.i_sq) (fun j => xv P r hP hm hr' h2k (lab j)) (gi W.iB W.hi) W.t) (2 * P + 1) r x y)
      fun j hj => by
        rw [sigP_map, prC_gC, prC_gX, gi_I]
        obtain ⟨h1, h2, h3, h4⟩ := hlab j hj
        exact sigP_root hp hrp hP hm hr' h2k h2 h4 h1 h3 hx hy hne
    rwa [sigP_map, prB_gC, prB_gX, gi_I] at h
  have hsig : SigInv (2 * P + 1) r W.a := by
    intro x y hx hy hne
    have hsne := HeckeC3Cx.sig_ne hp hrp.le hr' hx hy hne
    have e1 := W.val x y hx hy hne
    have e2 := W.val _ _ (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) hsne
    have e3 := hsigP x y hx hy hne
    unfold sigPoly sgx sgy at e3
    rw [← e1, ← e2] at e3
    have e4 : Dd W.iB W.t (2 * P + 1) r (r * x % (2 * P + 1)) ((2 * P + 1 - r) * y % (2 * P + 1))
        * Dd W.iB W.t (2 * P + 1) r x y * (W.a (r * x % (2 * P + 1)) ((2 * P + 1 - r) * y % (2 * P + 1)) - W.a x y) = 0 := by
      linear_combination e3
    have := can_mul (W.den_can _ _ (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) hsne) (W.den_can x y hx hy hne) _ e4
    exact sub_eq_zero.mp this
  -- route C's identity in `B`
  have hE : Eform W.iB W.t (2 * P + 1) r ((a₀ - 1) / 4) (b₀ / 4) (K41.S (2 * P + 1)).1 = 0 := by
    have h := hT (Eform (gC (gi CxQ.i CxQ.i_sq) (fun j => xv P r hP hm hr' h2k (lab j)) (gi W.iB W.hi) W.t gI)
      (gX (gi CxQ.i CxQ.i_sq) (fun j => xv P r hP hm hr' h2k (lab j)) (gi W.iB W.hi) W.t) (2 * P + 1) r
        ((a₀ - 1) / 4) (b₀ / 4) (K41.S (2 * P + 1)).1)
      fun j hj => by
        rw [Eform_map, prC_gC, prC_gX, gi_I]
        obtain ⟨h1, h2, h3, h4⟩ := hlab j hj
        exact eform_root hp h8 hsum hb2 hprim hrp hr hA hP hm hr' h2k h2 h4 h1 h3
    rwa [Eform_map, prB_gC, prB_gX, gi_I] at h
  rw [eform_of W.iB W.t (2 * P + 1) r _ _ _ W.a W.val] at hE
  have hDen : ∀ b : W.B, Den W.iB W.t (2 * P + 1) r * b = 0 → b = 0 := by
    unfold Den
    refine can_vprod _ _ fun x hx => can_vprod _ _ fun y hy => ?_
    by_cases h0 : x = 0 ∧ y = 0
    · intro b hb
      unfold Dd at hb
      rwa [if_pos h0, one_mul] at hb
    · have hne : x ≠ 0 ∨ y ≠ 0 := by
        by_cases hx0 : x = 0
        · exact Or.inr fun hy0 => h0 ⟨hx0, hy0⟩
        · exact Or.inl hx0
      exact W.den_can x y hx hy hne
  have hid := can_mul hDen hDen _ (by rw [pow_two] at hE; exact hE)
  exact ⟨{
    B := W.B
    iB := W.iB
    hi := W.hi
    can2 := W.can2
    nondeg := W.nondeg
    a := W.a
    sig := hsig
    pc := W.pc
    res := W.res
    ident := by rw [Int.cast_natCast]; exact sub_eq_zero.mp hid }⟩

end main

/-- **`RootPoly ∧ LocalPC ⟹ PairCong`** (`p` prime, `p ≡ 1 (mod 8)`). -/
theorem pairCong_of_localPC {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) {f : ℕ → GaussianInt}
    {lc : GaussianInt} {m : ℕ} (hR : RootPoly (p / 2) f lc m) (hL : LocalPC p f lc m) : PairCong p := by
  have hP2 := odd_of_p8 h8
  generalize p / 2 = P at hP2 hR
  subst hP2
  exact pairCong_of_localPC' hp h8 hR hL

/-- **`S_p ≠ 0` from `RootPoly ∧ LocalPC`** on route C's family (`p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`). -/
theorem S_ne_of_localPC {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) {f : ℕ → GaussianInt} {lc : GaussianInt} {m : ℕ}
    (hR : RootPoly (p / 2) f lc m) (hL : LocalPC p f lc m)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1) {r : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) :
    K41.S p ≠ (0, 0) :=
  S_ne_of_pairCong hp h8 hne (pairCong_of_localPC hp h8 hR hL) hsum hb2 hprim hrp hr

end TDLean.Millennium.HeckeC3LocalPC

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3LocalPC.pairCong_of_localPC'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3LocalPC.pairCong_of_localPC'

/-- info: 'TDLean.Millennium.HeckeC3LocalPC.pairCong_of_localPC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3LocalPC.pairCong_of_localPC

/-- info: 'TDLean.Millennium.HeckeC3LocalPC.S_ne_of_localPC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3LocalPC.S_ne_of_localPC
