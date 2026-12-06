import TDLean.Millennium.HeckeC3Digit

/-!
# Route C+, piece N2: the local pairing algebra (steps 3–5 of `docs/sp_nonzero_probe_p1.md` §6)

The purely algebraic part of the inertia-at-2 argument, abstracted from the place. Setting
(`LocConj B`, the review's G4 datum): a commutative ring `B` with `i² = −1`, a ring endomorphism `τ` with
`τ i = −i`, and a subset `U ⊆ B` (closed under `+`, `·`, containing `ℤ` and `i`, `(1+i)`-saturated) with

    τ z − z ∈ 2B   for z ∈ U       (U = O_{L,v₀} ≅ O_{U₀}[i], τ(a + bi) = a − bi, by S1; U = B allowed).

(Not "`τ ≡ id mod 𝔓²`": an order-2 inertia element always acts trivially mod `𝔓²`; review G4.) Congruences are explicit
witnesses (`x = 2(1+i)·y`); finite sums are `List`-indexed (`lsum`), no `Finset`.

## Results

* **`pair_term`**: `a ≡ 1 (mod 1+i)` ⟹ `a + i·τ(a) = (1+i) + 2(1+i)·y` (doc step 3, one pair:
  `(1+i)(α + β)` with `α + β` odd).
* **`pair_sum`**: elements `a_h` (`h` in a list `L` of pair representatives, partner `ι h`) with
  `a_{ι h} = i·τ(a_h)` and `a_h ≡ 1`: `Σ_{h∈L} (a_h + a_{ιh}) = (1+i)·|L| + 2(1+i)·Y`, i.e.
  `Σ_{all} a ≡ (1+i)·(count/2) (mod 2(1+i))`; **`pair_sum_even`**: `|L|` even ⟹ `≡ 0`.
* **`no_fixed`**: `a = i·τ(a)` and `a ≡ 1 (mod 1+i)` force `1 ∈ (1+i)B` (if `1+i` is cancellable):
  the pairing `ι` has no fixed points (doc step 2).
* **`corr_term`**, **`corr_wtot`**: `Y ≡ 0 (mod 1+i)` ⟹ `Y + i·τ(Y) ≡ 0 (mod 2(1+i))`; in route C's
  shape `((π̄−1)/4)·W_π + ((π−1)/4)·W_π̄ ≡ 0 (mod 2(1+i))` given `W_π ≡ 0 (mod 1+i)` and
  `W_π̄ = i·τ(W_π)` (doc step 4).
* **`final_W`**, **`final_W_even`**: `W = W_H − n(1+i) − V` with `W_H, V ≡ 0 (mod 2(1+i))`:
  `W = (1+i)·(−1) + 2·T` if `n` is odd (`δ = 1`), `W ≡ 0 (mod 2(1+i))` if `n` is even (doc step 5).
* **`wtot_loc`**: steps 3–5 assembled in exactly the shape of `HeckeC5Assembly.Wtot`.
* **`res_of_lemmaA`** (review G1): `(1+i)` radical in `B`, `x_M² ≡ x₂² ≡ 1 (mod 1+i)` (Lemma A) and
  `w² = −x_M/x₂` ⟹ `w ≡ 1 (mod 1+i)`.
* **Connection to `Step4`.** `LocStep4 i z` is `HeckeC3Digit.Step4` without the membership
  conditions (`z = (1+i)u + 2t`, `uv = 1 + (1+i)t'`); `locStep4_of_final`, `locStep4_mul_unit`
  (transfer through `τ_p` with `τ_p·τ_p' = p`), and **`mod32_loc`**: the digit lemma in any ring with
  `2` cancellable and `1 ∉ (1+i)B`: `N·s = (1+i)⁷·z`, `16 ∣ s`, `LocStep4 z` ⟹ `s % 32 = 16`.
  **`step4_of_final`**: if the two congruences hold *in route C's span `B_m`* (witnesses in `B_m`),
  the global `Step4` follows with `u = v = −1`, `t' = 0`.

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Pair

/-! ## 0. Data and list sums -/

/-- **Local conjugation data**: `i² = −1`, a ring endomorphism `τ` with `τ i = −i`, and `τ ≡ id (mod 2)`. -/
structure LocConj (B : Type*) [CommRing B] where
  i : B
  hi : i * i = -1
  τ : B →+* B
  τi : τ i = -i
  /-- the set on which `τ ≡ id (mod 2)` is asserted (the image of the integers of `L`; `U = ⊤` is allowed) -/
  U : B → Prop
  U_add : ∀ x y, U x → U y → U (x + y)
  U_mul : ∀ x y, U x → U y → U (x * y)
  U_int : ∀ n : ℤ, U (n : B)
  U_i : U i
  /-- `U` is `(1+i)`-saturated (`U = O_{L,v₀}` is integrally closed) -/
  sat : ∀ t, U ((1 + i) * t) → U t
  /-- **G4**: `τ(z) − z ∈ 2B` for `z ∈ U` -/
  unram : ∀ z : B, U z → ∃ y : B, τ z = z + 2 * y

/-- A `List`-indexed finite sum. -/
def lsum {B : Type*} [CommRing B] {ι : Type*} (f : ι → B) : List ι → B
  | [] => 0
  | h :: t => f h + lsum f t

theorem lsum_nil {B : Type*} [CommRing B] {ι : Type*} (f : ι → B) : lsum f [] = 0 := rfl

theorem lsum_cons {B : Type*} [CommRing B] {ι : Type*} (f : ι → B) (h : ι) (t : List ι) :
    lsum f (h :: t) = f h + lsum f t := rfl

section loc

variable {B : Type*} [CommRing B] (L : LocConj B)

theorem tau_one_add_i : L.τ (1 + L.i) = 1 - L.i := by
  rw [map_add, map_one, L.τi, sub_eq_add_neg]

theorem tau_nat : ∀ n : ℕ, L.τ (n : B) = n
  | 0 => by rw [Nat.cast_zero, map_zero]
  | n + 1 => by rw [Nat.cast_succ, map_add, map_one, tau_nat n]

theorem tau_int : ∀ q : ℤ, L.τ (q : B) = q
  | Int.ofNat n => by rw [Int.ofNat_eq_natCast, Int.cast_natCast, tau_nat]
  | Int.negSucc n => by rw [Int.cast_negSucc, map_neg, tau_nat]

theorem U_neg {x : B} (hx : L.U x) : L.U (-x) := by
  have := L.U_mul _ _ (L.U_int (-1)) hx
  rwa [Int.cast_neg, Int.cast_one, _root_.neg_one_mul] at this

theorem U_sub {x y : B} (hx : L.U x) (hy : L.U y) : L.U (x - y) := by
  rw [sub_eq_add_neg]; exact L.U_add _ _ hx (U_neg L hy)

theorem U_one : L.U 1 := by have := L.U_int 1; rwa [Int.cast_one] at this

/-- The residue witness of an element of `U` lies in `U`. -/
theorem U_res {a t : B} (hU : L.U a) (ha : a = 1 + (1 + L.i) * t) : L.U t :=
  L.sat t (by have := U_sub L hU (U_one L); rwa [ha, add_sub_cancel_left] at this)

/-- `t + τ t ∈ 2B` for `t ∈ U`. -/
theorem trace_even {t : B} (ht : L.U t) : ∃ y, t + L.τ t = 2 * y := by
  obtain ⟨y, hy⟩ := L.unram t ht
  exact ⟨t + y, by rw [hy]; ring⟩

/-- **One pair** (doc step 3): `a ≡ 1 (mod 1+i)` ⟹ `a + i·τ(a) = (1+i) + 2(1+i)·y`. -/
theorem pair_term {a t : B} (hU : L.U a) (ha : a = 1 + (1 + L.i) * t) :
    ∃ y, a + L.i * L.τ a = (1 + L.i) + 2 * (1 + L.i) * y := by
  obtain ⟨y, hy⟩ := L.unram t (U_res L hU ha)
  refine ⟨t + y, ?_⟩
  have hta : L.τ a = 1 + (1 - L.i) * L.τ t := by
    rw [ha, map_add, map_one, map_mul, tau_one_add_i]
  rw [hta, hy, ha]
  linear_combination (-(t + 2 * y)) * L.hi

/-- **Pair sums**: `Σ_{h∈L} (a_h + a_{ιh}) = (1+i)·|L| + 2(1+i)·Y`. -/
theorem pair_sum {ι : Type*} (ι' : ι → ι) (a : ι → B) :
    ∀ (Ls : List ι), (∀ h, List.Mem h Ls → a (ι' h) = L.i * L.τ (a h)) →
      (∀ h, List.Mem h Ls → L.U (a h) ∧ ∃ t, a h = 1 + (1 + L.i) * t) →
      ∃ Y, lsum (fun h => a h + a (ι' h)) Ls = (1 + L.i) * (Ls.length : B) + 2 * (1 + L.i) * Y
  | [], _, _ => ⟨0, by rw [lsum_nil, List.length_nil, Nat.cast_zero]; ring⟩
  | h :: Ls, hp, hr => by
    obtain ⟨Y, hY⟩ := pair_sum ι' a Ls (fun k hk => hp k (List.Mem.tail _ hk))
      (fun k hk => hr k (List.Mem.tail _ hk))
    obtain ⟨hU, t, ht⟩ := hr h (List.Mem.head _)
    obtain ⟨y, hy⟩ := pair_term L hU ht
    refine ⟨y + Y, ?_⟩
    rw [lsum_cons, hY, hp h (List.Mem.head _), hy, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- **`W_H ≡ 0 (mod 2(1+i))`** when the number of pairs is even. -/
theorem pair_sum_even {ι : Type*} (ι' : ι → ι) (a : ι → B) (Ls : List ι) (k : ℕ)
    (hk : Ls.length = 2 * k)
    (hp : ∀ h, List.Mem h Ls → a (ι' h) = L.i * L.τ (a h))
    (hr : ∀ h, List.Mem h Ls → L.U (a h) ∧ ∃ t, a h = 1 + (1 + L.i) * t) :
    ∃ Y, lsum (fun h => a h + a (ι' h)) Ls = 2 * (1 + L.i) * Y := by
  obtain ⟨Y, hY⟩ := pair_sum L ι' a Ls hp hr
  refine ⟨(k : B) + Y, ?_⟩
  rw [hY, hk, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- **No fixed points** (doc step 2): `a = i·τ(a)`, `a ≡ 1 (mod 1+i)` and `1+i` cancellable force
`1 ∈ (1+i)B`. -/
theorem no_fixed (hcan : ∀ x : B, (1 + L.i) * x = 0 → x = 0) {a t : B} (hU : L.U a)
    (ha : a = 1 + (1 + L.i) * t) (hfix : a = L.i * L.τ a) : ∃ w, (1 + L.i) * w = 1 := by
  obtain ⟨y, hy⟩ := L.unram t (U_res L hU ha)
  have hta : L.τ a = 1 + (1 - L.i) * L.τ t := by
    rw [ha, map_add, map_one, map_mul, tau_one_add_i]
  rw [hta, hy] at hfix
  -- `(1+i)(i + 2y) = 0`
  have h0 : (1 + L.i) * (L.i + 2 * y) = 0 := by
    rw [ha] at hfix
    linear_combination (-1 : B) * hfix + (1 + t + 2 * y) * L.hi
  have h1 := hcan _ h0
  refine ⟨(1 - L.i) * L.i * y, ?_⟩
  linear_combination L.i * h1 - (1 + L.i * y) * L.hi

/-- **Correction terms** (doc step 4): `Y ≡ 0 (mod 1+i)` ⟹ `Y + i·τ(Y) ≡ 0 (mod 2(1+i))`. -/
theorem corr_term {Y t : B} (hUY : L.U Y) (hY : Y = (1 + L.i) * t) :
    ∃ y, Y + L.i * L.τ Y = 2 * (1 + L.i) * y := by
  obtain ⟨y, hy⟩ := L.unram t (L.sat t (hY ▸ hUY))
  refine ⟨t + y, ?_⟩
  rw [hY, map_mul, tau_one_add_i, hy]
  linear_combination (-(t + 2 * y)) * L.hi

/-- **Route C's correction** `V = ((π̄−1)/4)W_π + ((π−1)/4)W_π̄ ≡ 0 (mod 2(1+i))`, with
`(π̄−1)/4 = q₁ − q₂ i`, from `W_π ≡ 0 (mod 1+i)` and `W_π̄ = i·τ(W_π)`. -/
theorem corr_wtot (q₁ q₂ : ℤ) {Wp Wpb t : B} (hU : L.U Wp) (hWp : Wp = (1 + L.i) * t)
    (hWpb : Wpb = L.i * L.τ Wp) :
    ∃ y, ((q₁ : B) - q₂ * L.i) * Wp + ((q₁ : B) + q₂ * L.i) * Wpb = 2 * (1 + L.i) * y := by
  obtain ⟨y, hy⟩ := corr_term L (Y := ((q₁ : B) - q₂ * L.i) * Wp) (t := ((q₁ : B) - q₂ * L.i) * t)
    (L.U_mul _ _ (U_sub L (L.U_int _) (L.U_mul _ _ (L.U_int _) L.U_i)) hU) (by rw [hWp]; ring)
  refine ⟨y, ?_⟩
  have e : L.τ (((q₁ : B) - q₂ * L.i) * Wp) = ((q₁ : B) + q₂ * L.i) * L.τ Wp := by
    rw [map_mul, sub_eq_add_neg, map_add, map_neg, map_mul, tau_int, tau_int, L.τi]; ring
  rw [e] at hy
  rw [hWpb]
  linear_combination hy

/-- **Conclusion** (doc step 5, `δ = 1`): `W = W_H − n(1+i) − V`, `W_H = 2(1+i)a`, `V = 2(1+i)b`, `n` odd ⟹
`W = (1+i)·(−1) + 2·((1+i)(a − b − ⌊n/2⌋))`. -/
theorem final_W {WH V W a b : B} {n : ℤ} (hW : W = WH - (n : B) * (1 + L.i) - V)
    (hWH : WH = 2 * (1 + L.i) * a) (hV : V = 2 * (1 + L.i) * b) (hn : n % 2 = 1) :
    W = (1 + L.i) * (-1) + 2 * ((1 + L.i) * (a - b - ((n / 2 : ℤ) : B))) := by
  have e : n = 2 * (n / 2) + 1 := by
    have := Int.emod_add_mul_ediv n 2
    rw [hn] at this
    linear_combination -this
  have e' : (n : B) = 2 * ((n / 2 : ℤ) : B) + 1 := by
    rw [e]; push_cast; rw [← e]
  rw [hW, hWH, hV, e']
  ring

/-- **Conclusion, `δ = 0`**: `n` even ⟹ `W ≡ 0 (mod 2(1+i))`. -/
theorem final_W_even {WH V W a b : B} {n : ℤ} (hW : W = WH - (n : B) * (1 + L.i) - V)
    (hWH : WH = 2 * (1 + L.i) * a) (hV : V = 2 * (1 + L.i) * b) (hn : n % 2 = 0) :
    W = 2 * (1 + L.i) * (a - b - ((n / 2 : ℤ) : B)) := by
  have e : n = 2 * (n / 2) := by
    have := Int.emod_add_mul_ediv n 2
    rw [hn] at this
    linear_combination -this
  have e' : (n : B) = 2 * ((n / 2 : ℤ) : B) := by
    rw [e]; push_cast; rw [← e]
  rw [hW, hWH, hV, e']
  ring

/-- `LocStep4 i z`: `z = (1+i)u + 2t` with `u` a unit modulo `(1+i)` (`uv = 1 + (1+i)t'`), in `B`. -/
def LocStep4 (i z : B) : Prop :=
  ∃ u t v t' : B, z = (1 + i) * u + 2 * t ∧ u * v = 1 + (1 + i) * t'

theorem locStep4_of_final {W T : B} (h : W = (1 + L.i) * (-1) + 2 * T) : LocStep4 L.i W :=
  ⟨-1, T, -1, 0, h, by ring⟩

/-- **Steps 3–5 assembled, in the shape of `HeckeC5Assembly.Wtot`**: with `W_H` a pair sum over a list
of even length, `W_π ≡ 0 (mod 1+i)`, `W_π̄ = i·τ(W_π)` and `n = q₁² + q₂²` odd,
`W = W_H − n(1+i) − (q₁ − q₂ i)W_π − (q₁ + q₂ i)W_π̄` satisfies `LocStep4`. -/
theorem wtot_loc {ι : Type*} (ι' : ι → ι) (a : ι → B) (Ls : List ι) (k : ℕ) (hk : Ls.length = 2 * k)
    (hp : ∀ h, List.Mem h Ls → a (ι' h) = L.i * L.τ (a h))
    (hr : ∀ h, List.Mem h Ls → L.U (a h) ∧ ∃ t, a h = 1 + (1 + L.i) * t)
    {WH Wp Wpb t : B} (hWH : WH = lsum (fun h => a h + a (ι' h)) Ls)
    (hUp : L.U Wp) (hWp : Wp = (1 + L.i) * t) (hWpb : Wpb = L.i * L.τ Wp) (q₁ q₂ : ℤ) (hn : (q₁ ^ 2 + q₂ ^ 2) % 2 = 1) :
    ∃ T, WH - (((q₁ ^ 2 + q₂ ^ 2 : ℤ) : B)) * (1 + L.i) - ((q₁ : B) - q₂ * L.i) * Wp
      - ((q₁ : B) + q₂ * L.i) * Wpb = (1 + L.i) * (-1) + 2 * T := by
  obtain ⟨A, hA⟩ := pair_sum_even L ι' a Ls k hk hp hr
  obtain ⟨Bv, hB⟩ := corr_wtot L q₁ q₂ hUp hWp hWpb
  refine ⟨_, final_W L (V := ((q₁ : B) - q₂ * L.i) * Wp + ((q₁ : B) + q₂ * L.i) * Wpb) (by ring)
    (hWH.trans hA) hB hn⟩

/-- **Transfer through a unit factor** (`y = τ_p`, `y·y' = N'` odd). -/
theorem locStep4_mul_unit {W y y' : B} {N' : ℤ} (hN' : N' % 2 = 1) (hyy : y * y' = N')
    (h : LocStep4 L.i W) : LocStep4 L.i (y * W) := by
  obtain ⟨u, t, v, t', hz, huv⟩ := h
  have e : N' = 2 * (N' / 2) + 1 := by
    have := Int.emod_add_mul_ediv N' 2
    rw [hN'] at this
    linear_combination -this
  have e' : (N' : B) = 2 * ((N' / 2 : ℤ) : B) + 1 := by
    rw [e]; push_cast; rw [← e]
  refine ⟨y * u, y * t, y' * v, (1 - L.i) * ((N' / 2 : ℤ) : B) + (N' : B) * t', by rw [hz]; ring, ?_⟩
  linear_combination (u * v) * hyy + (N' : B) * huv + e' + ((N' / 2 : ℤ) : B) * L.hi

/-! ### G1: residues from Lemma A -/

/-- `x² ≡ 1 (mod 1+i)` ⟹ `(x − 1)² ≡ 0 (mod 1+i)` (`x + 1 = (x − 1) + 2`). -/
theorem sq_sub_one_res {x α : B} (h : x * x - 1 = (1 + L.i) * α) :
    (x - 1) * (x - 1) = (1 + L.i) * (α - (1 - L.i) * (x - 1)) := by
  linear_combination h + (1 - x) * L.hi

/-- **G1** (review): if `(1+i)` is radical in `B` (`z² ∈ (1+i)B ⇒ z ∈ (1+i)B`, e.g. `O_U[i]`, whose residue
field is perfect of characteristic 2), then Lemma A's integrality form `x_M² ≡ 1`, `x₂² ≡ 1 (mod 1+i)`
(`v(x² − 1) = v(2) > 0`) and `w² = −x_M·(1/x₂)` give `w ≡ 1 (mod 1+i)`. -/
theorem res_of_lemmaA (rad : ∀ z : B, (∃ c, z * z = (1 + L.i) * c) → ∃ c, z = (1 + L.i) * c)
    {w xM x2 c2 α β : B} (hw : w * w = -(xM * c2)) (hc2 : x2 * c2 = 1)
    (hM : xM * xM - 1 = (1 + L.i) * α) (h2 : x2 * x2 - 1 = (1 + L.i) * β) :
    ∃ t, w = 1 + (1 + L.i) * t := by
  obtain ⟨cM, hcM⟩ := rad _ ⟨_, sq_sub_one_res L hM⟩
  obtain ⟨c2', hc2'⟩ := rad _ ⟨_, sq_sub_one_res L h2⟩
  -- `w² − 1 = −(x_M − 1)c₂ − (1 − x₂)c₂ − 2 ... ∈ (1+i)B`
  have hw1 : w * w - 1 = (1 + L.i) * (-(cM * c2) + c2' * c2 + (L.i - 1)) := by
    have e1 : xM = 1 + (1 + L.i) * cM := by linear_combination hcM
    have e2 : x2 = 1 + (1 + L.i) * c2' := by linear_combination hc2'
    rw [hw, e1]
    have hc : c2 = 1 - (1 + L.i) * c2' * c2 := by rw [e2] at hc2; linear_combination hc2
    linear_combination (-(1 : B)) * hc - L.hi
  obtain ⟨t, ht⟩ := rad _ ⟨_, sq_sub_one_res L hw1⟩
  exact ⟨t, by linear_combination ht⟩

end loc

/-! ## 1. The local digit lemma -/

section digit

variable {B : Type*} [CommRing B]

theorem one_add_i_pow_eight_loc {i : B} (hi : i * i = -1) : (1 + i) ^ 8 = 16 := by
  have h2 : (1 + i) ^ 2 = 2 * i := by linear_combination hi
  rw [show (1 + i) ^ 8 = ((1 + i) ^ 2) ^ 4 by ring, h2]
  linear_combination (16 * i * i - 16) * hi

theorem one_add_i_pow_seven_loc {i : B} (hi : i * i = -1) : (1 + i) ^ 7 = 8 * (1 - i) := by
  have h2 : (1 + i) ^ 2 = 2 * i := by linear_combination hi
  rw [show (1 + i) ^ 7 = (1 + i) * ((1 + i) ^ 2) ^ 3 by ring, h2]
  linear_combination (8 * i * i + 8 * i - 8) * hi

/-- **The digit lemma in a local ring.** `i² = −1`, `2` cancellable, `1 ∉ (1+i)B`; `N` odd, `s = 16c`,
`N·s = (1+i)⁷·z` and `LocStep4 i z` ⟹ `s % 32 = 16`. -/
theorem mod32_loc {i : B} (hi : i * i = -1) (hcan : ∀ x : B, 2 * x = 0 → x = 0)
    (hnd : ∀ w : B, (1 + i) * w = 1 → False) {N s c : ℤ} (hc16 : s = 16 * c)
    {z : B} (hid : (N : B) * (s : B) = (1 + i) ^ 7 * z) (h4 : LocStep4 i z) : s % 32 = 16 := by
  rcases Int.emod_two_eq_zero_or_one c with h0 | h0
  · exfalso
    obtain ⟨u, t, v, t', hzu, huv⟩ := h4
    have hs : (s : B) = 32 * ((c / 2 : ℤ) : B) := by
      have e : s = 32 * (c / 2) := by
        have := Int.emod_add_mul_ediv c 2
        rw [h0] at this
        rw [hc16]; linear_combination (-16) * this
      rw [e]; push_cast; ring
    have h8 := one_add_i_pow_eight_loc hi
    have h7 := one_add_i_pow_seven_loc hi
    have h16 : 2 * (2 * (2 * (2 * (u - (2 * (N : B) * ((c / 2 : ℤ) : B) - (1 - i) * t))))) = 0 := by
      linear_combination -hid + (N : B) * hs - (1 + i) ^ 7 * hzu - u * h8 - 2 * t * h7
    have hX := hcan _ (hcan _ (hcan _ (hcan _ h16)))
    refine hnd (((1 - i) * ((N : B) * ((c / 2 : ℤ) : B)) + i * t) * v - t') ?_
    linear_combination huv - v * hX + v * (t - (N : B) * ((c / 2 : ℤ) : B)) * hi
  · exact HeckeC3Digit.mod32_of_odd hc16 h0

end digit

/-! ## 2. The global form: `Step4` from congruences in `B_m` -/

section global

open TDLean.Millennium.LocalNakayama TDLean.Millennium.MonomialSpan

variable {A : Type*} [CommRing A] (D : GaussInvData A) {g : ℕ → A} {d : ℕ → ℕ} {m : ℕ}

/-- **`Step4` from the two congruences in `B_m`**: if `W = W_H − n(1+i) − V` with `W_H = 2(1+i)a`,
`V = 2(1+i)b`, `a, b ∈ B_m` and `n` odd, then `W` has Zhao's step-4 shape in `B_m`. (The local argument
gives these congruences only in the completion at one place; see `HeckeC3Place`.) -/
theorem step4_of_final (hT : Tower D g d m) {WH V W a b : A} {n : ℤ}
    (hW : W = WH - (n : A) * (1 + D.i) - V) (hWH : WH = 2 * (1 + D.i) * a) (hV : V = 2 * (1 + D.i) * b)
    (ha : InB D g d m a) (hb : InB D g d m b) (hn : n % 2 = 1) :
    HeckeC3Digit.Step4 D g d m W := by
  have e : n = 2 * (n / 2) + 1 := by
    have := Int.emod_add_mul_ediv n 2
    rw [hn] at this
    linear_combination -this
  have e' : (n : A) = 2 * ((n / 2 : ℤ) : A) + 1 := by
    rw [e]; push_cast; rw [← e]
  have hm1 : InB D g d m (-1 : A) := by
    have := HeckeC5Assembly.InB_int hT (-1)
    rwa [Int.cast_neg, Int.cast_one] at this
  have hT' : InB D g d m ((1 + D.i) * (a - b - ((n / 2 : ℤ) : A))) :=
    HeckeC5Assembly.InB_mul' hT (InB_add (InB_one hT (Nat.le_refl m)) (HeckeC5Assembly.InB_i hT))
      (HeckeC5Assembly.InB_sub hT (HeckeC5Assembly.InB_sub hT ha hb) (HeckeC5Assembly.InB_int hT _))
  refine ⟨-1, (1 + D.i) * (a - b - ((n / 2 : ℤ) : A)), -1, 0, hm1, hT', hm1, InB_zero m, ?_, by ring⟩
  rw [hW, hWH, hV, e']
  ring

end global

end TDLean.Millennium.HeckeC3Pair

/-! ## Axiom audit -/

/-- info: 'TDLean.Millennium.HeckeC3Pair.pair_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Pair.pair_term

/-- info: 'TDLean.Millennium.HeckeC3Pair.pair_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Pair.pair_sum

/-- info: 'TDLean.Millennium.HeckeC3Pair.pair_sum_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Pair.pair_sum_even

/-- info: 'TDLean.Millennium.HeckeC3Pair.no_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Pair.no_fixed

/-- info: 'TDLean.Millennium.HeckeC3Pair.corr_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Pair.corr_term

/-- info: 'TDLean.Millennium.HeckeC3Pair.corr_wtot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Pair.corr_wtot

/-- info: 'TDLean.Millennium.HeckeC3Pair.final_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Pair.final_W

/-- info: 'TDLean.Millennium.HeckeC3Pair.final_W_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Pair.final_W_even

/-- info: 'TDLean.Millennium.HeckeC3Pair.wtot_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Pair.wtot_loc

/-- info: 'TDLean.Millennium.HeckeC3Pair.locStep4_mul_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Pair.locStep4_mul_unit

/-- info: 'TDLean.Millennium.HeckeC3Pair.mod32_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Pair.mod32_loc

/-- info: 'TDLean.Millennium.HeckeC3Pair.res_of_lemmaA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Pair.res_of_lemmaA

/-- info: 'TDLean.Millennium.HeckeC3Pair.step4_of_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Pair.step4_of_final
