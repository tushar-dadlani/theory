/-
  TDLean.Constructive.CxDistLabel -- **(Dist) in CRT coordinates: the relabelling of `Cx.dist_lim`**,
  choice-free.

  Setting: `p ≡ 1 (mod 4)`, `p = a₀² + b₀²`, `π = a₀ + b₀ i` primary (`b₀` even, `a₀ + b₀ ≡ 1 (mod 4)`),
  `r` with `p ∣ r² + 1` **and `p ∣ a₀ − b₀ r`** (i.e. `i ↦ r` kills `π̄`: `r ≡ i (mod π̄)`), `c ≡ 2a₀ (mod p)`.
  CRT coordinates of `α = u + v i`: `x = u + r v`, `y = u − r v` (mod `p`), so `x` is the coordinate
  modulo `π̄` and `y` the coordinate modulo `π`. A class `β mod g = (2+2i)p` with `β ≡ 1 (mod 2+2i)` is
  determined by `(x, y)`.

  * **`Cx.dlLab p r x y b₁ b₂`**: `b₁ + b₂ i` has CRT coordinates `(x, y)` and `b₁ + b₂ i ≡ 1 (mod 2+2i)`.
  * **`Cx.dlB1`, `Cx.dlB2`**: explicit natural labels with `dlLab` (`Cx.dlB_lab`), via `u ≡ (x+y)/2`,
    `v ≡ r(y−x)/2 (mod p)`, lifted to `u ≡ 1`, `v ≡ 0 (mod 4)`; **`Cx.eLab p r x y = LgG(dlB(x, y))`**.
  * **`Cx.lgG_class`**: `LgG` depends only on the class mod `g` (`(b₁, b₂)` mod `M = 4p` up to `+(2p, 2p)`).
  * **`Cx.esum_perm`**: a finite `esum` is invariant under a bijection of `range n`.
  * **`Cx.dist_row`**: for any labels satisfying `dlLab`, `Σ_{x<p} LgG(B(x,y)) = π · LgG(B(0, c y mod p))`.
  * **`Cx.dist_Dp`**, **`Cx.dist_Dpb`** (the shapes of `hDp`, `hDpb` in `HeckeC5Assembly.sixteen_dvd_Sp`, over `Cx`):

        Σ_{x<p} eLab(x, y) = (a₀ + b₀ i) · eLab(0, c y mod p),
        Σ_{y<p} eLab(x, y) = (a₀ − b₀ i) · eLab(c x mod p, 0).

    The second is `dist_row` for `π̄` (also primary) with `r ↦ p − r` and the coordinates swapped.
  * **`Cx.dlC1`, `Cx.dlC2`, `Cx.lgG_phi`**: the label `u + v i` lifted to `≡ 1 (mod 2+2i)` has `LgG` equal to
    `eLab` at `φ(u, v) = ((u + r v) mod p, (u + (p − r) v) mod p)` (`HeckeC5CRT.φ1`, `φ2`): the bridge to (K′).
  * **`Cx.bez_of_prime`**, **`Cx.sign_choice`**: Bézout `u a₀ + w b₀ = 1` from `p` prime, and for every `r`
    with `p ∣ r² + 1` one of `p ∣ a₀ − b₀ r`, `p ∣ a₀ + b₀ r` (so the side condition only fixes the sign of `b₀`).

  Conventions: with the docstring of `HeckeC5Assembly` ("`r ≡ i mod π`", i.e. `p ∣ a₀ + b₀ r`), the same
  statements hold with `b₀` replaced by `−b₀`, i.e. `Σ_x e = π̄·e(0, cy)` and `Σ_y e = π·e(cx, 0)`.
  `sixteen_dvd_Sp` uses `a₀, b₀` only through `hsum`, `hb2`, `hprim`, `hc`, `hDp`, `hDpb`, all invariant
  under `b₀ ↦ −b₀` except `hDp`/`hDpb`, so one picks the sign of `b₀` with `p ∣ a₀ − b₀ r` (`sign_choice`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDist4
import TDLean.Constructive.CxDirMul
import TDLean.Constructive.CxIdentity
import TDLean.Factor.PureUnique

namespace TDLean.Constructive

open Q
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Permutation invariance of finite sums -/

/-- **`Σ_{c<n} f(σ c) = Σ_{x<n} f x`** for a bijection `σ` of `range n`. -/
theorem esum_perm (f : Nat → Cx) (σ : Nat → Nat) (n : Nat) (hσ : ∀ c, c < n → σ c < n)
    (hsurj : ∀ x, x < n → ∃ c, c < n ∧ σ c = x)
    (hinj : ∀ c c', c < n → c' < n → σ c = σ c' → c = c') :
    Eqv (esum (fun c => f (σ c)) n) (esum f n) := by
  have h1 : Eqv (esum (fun c => f (σ c)) n)
      (esum (fun c => esum (fun x => f x * (if x = σ c then ofR (R.ofQ 1) else ofR (R.ofQ 0))) n) n) :=
    esum_respects' fun c hc => eqv_symm (esum_pick f (σ c) n (hσ c hc))
  have h2 := esum_swap (fun c x => f x * (if x = σ c then ofR (R.ofQ 1) else ofR (R.ofQ 0))) n n
  have h3 : Eqv (esum (fun x => esum (fun c => f x * (if x = σ c then ofR (R.ofQ 1) else ofR (R.ofQ 0))) n) n)
      (esum f n) := esum_respects' fun x hx => by
    obtain ⟨c0, hc0, hσc0⟩ := hsurj x hx
    refine eqv_trans (esum_one_term (l := c0) hc0 fun k hk hkc => ?_) ?_
    · have hne : ¬ x = σ k := fun h => hkc (hinj k c0 hk hc0 (by rw [hσc0]; exact h.symm))
      rw [if_neg hne]; exact mul_zero_eqv _
    · rw [if_pos hσc0.symm]; exact mul_one_eqv _
  exact eqv_trans h1 (eqv_trans h2 h3)

/-! ## `LgG` depends only on the class mod `g` -/

theorem natmod_of_dvd {P a b : Nat} (h : (P : Int) + 1 ∣ (a : Int) - (b : Int)) : a % (P + 1) = b % (P + 1) := by
  have e : ((a % (P + 1) : Nat) : Int) = ((b % (P + 1) : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_emod, ncs1]; exact emod_eq_iff_dvd.2 h
  exact Int.ofNat.inj e

theorem par_split (z : Int) : ∃ j, z = 2 * j ∨ z = 2 * j + 1 :=
  ⟨z / 2, by
    have h := Int.emod_add_mul_ediv z 2
    rcases Int.emod_two_eq_zero_or_one z with h0 | h1
    · left; omega
    · right; omega⟩

theorem addc_dl (A B : Cx) : Eqv (A + B) (B + A) :=
  CE.eqv [A, B] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) (fun v => by cering)
    (fun v => by cering)

theorem half_eq {a b : Int} (h : 2 * a = 2 * b) : a = b := Int.eq_of_mul_eq_mul_left (by decide) h

/-- **`LgG` is a function of the class mod `g`**: `(b₁, b₂) ≡ (b₁′, b₂′) (mod g)` (with `M = 2d`). -/
theorem lgG_class (P d b1 b2 b1' b2' : Nat) (hd : P + 1 = 2 * d)
    (h : cGc ((P : Int) + 1) ((b1 : Int) - b1') ((b2 : Int) - b2')) :
    Eqv (LgG P d b1 b2) (LgG P d b1' b2') := by
  obtain ⟨h1, h2⟩ := h
  rw [emz_iff] at h1 h2
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  have hM : (P : Int) + 1 = 2 * (d : Int) := by omega
  rw [hM] at hs ht
  obtain ⟨j, hj⟩ := par_split (s - t)
  have e1 : (b1 : Int) - b1' = (d : Int) * (s - t) := half_eq (by linear_combination hs - ht)
  have e2 : (b2 : Int) - b2' = (d : Int) * (s + t) := half_eq (by linear_combination hs + ht)
  unfold LgG
  rcases hj with hj | hj
  · -- both differences are multiples of `M`
    have d1 : (P : Int) + 1 ∣ (b1 : Int) - b1' := ⟨j, by rw [e1, hj, hM]; ring⟩
    have d2 : (P : Int) + 1 ∣ (b2 : Int) - b2' := ⟨j + t, by
      rw [e2, hM]; linear_combination (d : Int) * hj⟩
    have d3 : (P : Int) + 1 ∣ ((b1 + d : Nat) : Int) - ((b1' + d : Nat) : Int) := by
      push_cast; rw [show (b1 : Int) + d - (b1' + d) = b1 - b1' by ring]; exact d1
    have d4 : (P : Int) + 1 ∣ ((b2 + d : Nat) : Int) - ((b2' + d : Nat) : Int) := by
      push_cast; rw [show (b2 : Int) + d - (b2' + d) = b2 - b2' by ring]; exact d2
    rw [natmod_of_dvd d1, natmod_of_dvd d2, natmod_of_dvd d3, natmod_of_dvd d4]
    exact eqv_refl _
  · -- both differences are `d` modulo `M`: the two classes swap
    have d1 : (P : Int) + 1 ∣ (b1 : Int) - ((b1' + d : Nat) : Int) := ⟨j, by
      push_cast; rw [hM]; linear_combination e1 + (d : Int) * hj⟩
    have d2 : (P : Int) + 1 ∣ (b2 : Int) - ((b2' + d : Nat) : Int) := ⟨j + t, by
      push_cast; rw [hM]; linear_combination e2 + (d : Int) * hj⟩
    have d3 : (P : Int) + 1 ∣ ((b1 + d : Nat) : Int) - (b1' : Int) := ⟨j + 1, by
      push_cast; rw [hM]; linear_combination e1 + (d : Int) * hj⟩
    have d4 : (P : Int) + 1 ∣ ((b2 + d : Nat) : Int) - (b2' : Int) := ⟨j + t + 1, by
      push_cast; rw [hM]; linear_combination e2 + (d : Int) * hj⟩
    rw [natmod_of_dvd d1, natmod_of_dvd d2, natmod_of_dvd d3, natmod_of_dvd d4]
    exact addc_dl _ _

/-! ## CRT labels -/

/-- **`b₁ + b₂ i` has CRT coordinates `(x, y)` (`x = u + rv`, `y = u − rv` mod `p`) and is `≡ 1 (mod 2+2i)`.** -/
def dlLab (p r : Nat) (x y b1 b2 : Int) : Prop :=
  (p : Int) ∣ b1 + r * b2 - x ∧ (p : Int) ∣ b1 - r * b2 - y ∧ (4 : Int) ∣ b1 - 1 + b2 ∧ (4 : Int) ∣ b2 - b1 + 1

theorem dl_mulL {a b : Int} (h : a ∣ b) (c : Int) : a ∣ c * b := Int.dvd_trans h (Int.dvd_mul_left c b)

theorem dl_mulR {a b : Int} (h : a ∣ b) (c : Int) : a ∣ b * c := Int.dvd_trans h (Int.dvd_mul_right b c)

theorem dvd_of_eq_lin {m E : Int} (A : Int) (hA : m ∣ A) (e : E = A) : m ∣ E := e ▸ hA

theorem dvd_four_p {p E : Int} (h : 4 * p ∣ E) : p ∣ E := Int.dvd_trans ⟨4, by ring⟩ h

theorem dvd_four_p' {p E : Int} (h : 4 * p ∣ E) : 4 ∣ E := Int.dvd_trans ⟨p, rfl⟩ h

/-- **Transfer**: congruent coordinates mod `p`, congruent labels mod `4p`. -/
theorem dlLab_transfer {p r : Nat} {x y b1 b2 x' y' b1' b2' : Int} (h : dlLab p r x y b1 b2)
    (hx : (p : Int) ∣ x - x') (hy : (p : Int) ∣ y - y') (h1 : 4 * (p : Int) ∣ b1 - b1')
    (h2 : 4 * (p : Int) ∣ b2 - b2') : dlLab p r x' y' b1' b2' := by
  obtain ⟨hx0, hy0, hm1, hm2⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_sub (Int.dvd_sub hx0 (dvd_four_p h1))
      (dl_mulL (dvd_four_p h2) (r : Int))) hx) (by ring)
  · exact dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_add (Int.dvd_sub hy0 (dvd_four_p h1))
      (dl_mulL (dvd_four_p h2) (r : Int))) hy) (by ring)
  · exact dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_sub hm1 (dvd_four_p' h1)) (dvd_four_p' h2)) (by ring)
  · exact dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_sub hm2 (dvd_four_p' h2)) (dvd_four_p' h1)) (by ring)

/-- `p ∣ 2z ⇒ p ∣ z` for `p = 4m + 1`. -/
theorem dvd_of_dvd_two {p m z : Int} (hm : p = 4 * m + 1) (h : p ∣ 2 * z) : p ∣ z := by
  obtain ⟨k, hk⟩ := h
  exact ⟨z - 2 * m * k, by linear_combination (-z) * hm - 2 * m * hk⟩

/-- `p ∣ X, 4 ∣ X ⇒ 4p ∣ X` for `p = 4m + 1`. -/
theorem dvd_four_mul {p m X : Int} (hm : p = 4 * m + 1) (h1 : p ∣ X) (h2 : 4 ∣ X) : 4 * p ∣ X := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨b - m * a, by linear_combination p * hb - 4 * m * ha - X * hm⟩

/-- **Uniqueness**: two labels with the same coordinates mod `p` are in the same class mod `g`. -/
theorem dlLab_uniq {p r : Nat} {m : Int} (hm : (p : Int) = 4 * m + 1) (hr : (p : Int) ∣ (r : Int) * r + 1)
    {x y b1 b2 x' y' b1' b2' : Int} (h : dlLab p r x y b1 b2) (h' : dlLab p r x' y' b1' b2')
    (hx : (p : Int) ∣ x - x') (hy : (p : Int) ∣ y - y') :
    4 * (p : Int) ∣ (b1 - b1') + (b2 - b2') ∧ 4 * (p : Int) ∣ (b2 - b2') - (b1 - b1') := by
  obtain ⟨hx0, hy0, hm1, hm2⟩ := h
  obtain ⟨hx1, hy1, hm1', hm2'⟩ := h'
  have s1 : (p : Int) ∣ (b1 - b1') + r * (b2 - b2') :=
    dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_sub hx0 hx1) hx) (by ring)
  have s2 : (p : Int) ∣ (b1 - b1') - r * (b2 - b2') :=
    dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_sub hy0 hy1) hy) (by ring)
  have e1 : (p : Int) ∣ b1 - b1' := dvd_of_dvd_two hm (dvd_of_eq_lin _ (Int.dvd_add s1 s2) (by ring))
  have re2 : (p : Int) ∣ r * (b2 - b2') := dvd_of_dvd_two hm (dvd_of_eq_lin _ (Int.dvd_sub s1 s2) (by ring))
  have e2 : (p : Int) ∣ b2 - b2' :=
    dvd_of_eq_lin _ (Int.dvd_sub (dl_mulL hr (b2 - b2')) (dl_mulL re2 r))
      (by ring)
  constructor
  · exact dvd_four_mul hm (Int.dvd_add e1 e2)
      (dvd_of_eq_lin _ (Int.dvd_sub hm1 hm1') (by ring))
  · exact dvd_four_mul hm (Int.dvd_sub e2 e1)
      (dvd_of_eq_lin _ (Int.dvd_sub hm2 hm2') (by ring))

/-- **Adding `g′c = (2+2i)πc`** moves the `π̄`-coordinate by `c·k`, `k = 2(a₀−b₀) + 2r(a₀+b₀)`, and fixes
the rest. -/
theorem dlLab_shift {p r : Nat} {a0 b0 : Int} (hA : (p : Int) ∣ a0 - b0 * r)
    (hr : (p : Int) ∣ (r : Int) * r + 1) {x y b1 b2 : Int} (h : dlLab p r x y b1 b2) (c : Int) :
    dlLab p r (x + c * (2 * (a0 - b0) + r * (2 * (a0 + b0)))) y
      (b1 + 2 * c * (a0 - b0)) (b2 + 2 * c * (a0 + b0)) := by
  obtain ⟨hx0, hy0, hm1, hm2⟩ := h
  refine ⟨dvd_of_eq_lin _ hx0 (by ring), ?_, ?_, ?_⟩
  · exact dvd_of_eq_lin _ (Int.dvd_add hy0 (Int.dvd_sub (dl_mulL hA (2 * c * (1 - r)))
      (dl_mulL hr (2 * c * b0)))) (by ring)
  · exact dvd_of_eq_lin _ (Int.dvd_add hm1 (Int.dvd_mul_right 4 (c * a0))) (by ring)
  · exact dvd_of_eq_lin _ (Int.dvd_add hm2 (Int.dvd_mul_right 4 (c * b0))) (by ring)

/-- **Multiplying by `π̄`**: `π̄β` has coordinates `(0, 2a₀ y)`, and stays `≡ 1 (mod 2+2i)` (`π̄` primary). -/
theorem dlLab_mul {p r : Nat} {a0 b0 : Int} (hA : (p : Int) ∣ a0 - b0 * r)
    (hr : (p : Int) ∣ (r : Int) * r + 1) (hπ1 : (4 : Int) ∣ a0 - 1 - b0) (hπ2 : (4 : Int) ∣ -b0 - a0 + 1)
    {x y b1 b2 : Int} (h : dlLab p r x y b1 b2) :
    dlLab p r 0 (2 * a0 * y) (a0 * b1 + b0 * b2) (a0 * b2 - b0 * b1) := by
  obtain ⟨_, hy0, hm1, hm2⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dvd_of_eq_lin _ (Int.dvd_add (dl_mulR hA (b1 + r * b2))
      (dl_mulL hr (b0 * b2))) (by ring)
  · exact dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_add (dl_mulL hy0 (2 * a0))
      (dl_mulL hr (b0 * b2))) (dl_mulR hA (b1 - r * b2))) (by ring)
  · obtain ⟨k1, hk1⟩ := hm1
    obtain ⟨k2, hk2⟩ := hm2
    obtain ⟨n1, hn1⟩ := hπ1
    exact ⟨a0 * k1 + b0 * k2 + n1, by linear_combination a0 * hk1 + b0 * hk2 + hn1⟩
  · obtain ⟨k1, hk1⟩ := hm1
    obtain ⟨k2, hk2⟩ := hm2
    obtain ⟨n2, hn2⟩ := hπ2
    exact ⟨a0 * k2 - b0 * k1 + n2, by linear_combination a0 * hk2 - b0 * hk1 + hn2⟩

/-- **Swapping the coordinates** is `r ↦ p − r`. -/
theorem dlLab_swap {p r : Nat} (hrp : r ≤ p) {x y b1 b2 : Int} (h : dlLab p r x y b1 b2) :
    dlLab p (p - r) y x b1 b2 := by
  obtain ⟨hx0, hy0, hm1, hm2⟩ := h
  have e : (((p - r : Nat)) : Int) = (p : Int) - r := by omega
  refine ⟨?_, ?_, hm1, hm2⟩
  · rw [e]; exact dvd_of_eq_lin _ (Int.dvd_add hy0 (Int.dvd_mul_right (p : Int) b2)) (by ring)
  · rw [e]; exact dvd_of_eq_lin _ (Int.dvd_sub hx0 (Int.dvd_mul_right (p : Int) b2)) (by ring)

/-! ## Explicit labels -/

/-- `u₀ ≡ (x + y)/2 (mod p)`. -/
def dlU (p x y : Nat) : Int := (((x : Int) + y) * (((p + 1) / 2 : Nat) : Int)) % (p : Int)

/-- `v₀ ≡ r(y − x)/2 (mod p)`. -/
def dlV (p r x y : Nat) : Int := (((y : Int) - x) * r * (((p + 1) / 2 : Nat) : Int)) % (p : Int)

/-- **The label `b₁`**: `≡ u₀ (mod p)`, `≡ 1 (mod 4)`. -/
def dlB1 (p x y : Nat) : Nat := (dlU p x y + (p : Int) * ((1 - dlU p x y) % 4)).toNat

/-- **The label `b₂`**: `≡ v₀ (mod p)`, `≡ 0 (mod 4)`. -/
def dlB2 (p r x y : Nat) : Nat := (dlV p r x y + (p : Int) * ((0 - dlV p r x y) % 4)).toNat

/-- **The CRT table** `e(x, y) = LgG(β(x, y))` (`M = 4p`, `d = 2p`). -/
def eLab (p r x y : Nat) : Cx := LgG (4 * p - 1) (2 * p) (dlB1 p x y) (dlB2 p r x y)

theorem emod_dvd_sub (a b : Int) : b ∣ a % b - a :=
  ⟨-(a / b), by have := Int.emod_add_mul_ediv a b; linear_combination this⟩

theorem dvd_sub_emod (a b : Int) : b ∣ a - a % b :=
  ⟨a / b, by have := Int.emod_add_mul_ediv a b; linear_combination -this⟩

/-- `u + p·((s − u) mod 4) ≡ s (mod 4)` for `p ≡ 1 (mod 4)`. -/
theorem lift_mod4 {p m : Int} (hm : p = 4 * m + 1) (u s : Int) : (4 : Int) ∣ u + p * ((s - u) % 4) - s := by
  obtain ⟨k, hk⟩ := emod_dvd_sub (s - u) 4
  exact ⟨m * ((s - u) % 4) + k, by linear_combination ((s - u) % 4) * hm + hk⟩

theorem lift_nonneg {p : Nat} (hp : 0 < p) (u s : Int) (hu : u = s % (p : Int)) (t : Int) :
    0 ≤ u + (p : Int) * (t % 4) := by
  have h1 : 0 ≤ u := by rw [hu]; exact Int.emod_nonneg _ (by omega)
  have h2 : 0 ≤ t % 4 := Int.emod_nonneg _ (by decide)
  exact Int.add_nonneg h1 (Int.mul_nonneg (by omega) h2)

/-- **The explicit labels are labels.** -/
theorem dlB_lab {p r : Nat} {m : Int} (hm : (p : Int) = 4 * m + 1) (hr : (p : Int) ∣ (r : Int) * r + 1)
    (x y : Nat) : dlLab p r x y (dlB1 p x y) (dlB2 p r x y) := by
  have hp : 0 < p := by omega
  have e1 : ((dlB1 p x y : Nat) : Int) = dlU p x y + (p : Int) * ((1 - dlU p x y) % 4) :=
    Int.toNat_of_nonneg (lift_nonneg hp _ _ rfl _)
  have e2 : ((dlB2 p r x y : Nat) : Int) = dlV p r x y + (p : Int) * ((0 - dlV p r x y) % 4) :=
    Int.toNat_of_nonneg (lift_nonneg hp _ _ rfl _)
  have dU : (p : Int) ∣ dlU p x y - ((x : Int) + y) * (((p + 1) / 2 : Nat) : Int) := emod_dvd_sub _ _
  have dV : (p : Int) ∣ dlV p r x y - ((y : Int) - x) * r * (((p + 1) / 2 : Nat) : Int) := emod_dvd_sub _ _
  have m1 := lift_mod4 hm (dlU p x y) 1
  have m2 := lift_mod4 hm (dlV p r x y) 0
  have hh : 2 * (((p + 1) / 2 : Nat) : Int) = (p : Int) + 1 := by omega
  unfold dlLab
  rw [e1, e2]
  generalize dlU p x y = U at *
  generalize dlV p r x y = V at *
  generalize (((p + 1) / 2 : Nat) : Int) = h at *
  generalize (1 - U) % 4 = t1 at *
  generalize (0 - V) % 4 = t2 at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_add (Int.dvd_add dU (dl_mulL dV r))
      (Int.dvd_mul_right (p : Int) (t1 + r * t2 + x))) (dl_mulL hr (((y : Int) - x) * h)))
      (by linear_combination (x : Int) * hh)
  · exact dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_add (Int.dvd_sub dU (dl_mulL dV r))
      (Int.dvd_mul_right (p : Int) (t1 - r * t2 + y))) (dl_mulL hr (((y : Int) - x) * h)))
      (by linear_combination (y : Int) * hh)
  · exact dvd_of_eq_lin _ (Int.dvd_add m1 m2) (by ring)
  · exact dvd_of_eq_lin _ (Int.dvd_sub m2 m1) (by ring)

/-! ## Modular helpers -/

theorem tn_mod_eq (z : Int) {n : Nat} (hn : 0 < n) : (((z % (n : Int)).toNat : Nat) : Int) = z % (n : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem tn_mod_lt (z : Int) {n : Nat} (hn : 0 < n) : (z % (n : Int)).toNat < n := by
  have h1 := Int.emod_nonneg z (show (n : Int) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos z (show (0 : Int) < n by omega)
  omega

/-- Units mod `p` multiply. -/
theorem inv_mul_dl {p a a' b b' : Int} (h1 : p ∣ a * a' - 1) (h2 : p ∣ b * b' - 1) :
    p ∣ (a * b) * (a' * b') - 1 :=
  dvd_of_eq_lin _ (Int.dvd_add (dl_mulR h1 (b * b')) h2) (by ring)

/-- `p ∣ c₁ − c₂`, `c₁, c₂ < p` ⇒ `c₁ = c₂`. -/
theorem eq_of_dvd_small {p : Nat} {c1 c2 : Nat} (h1 : c1 < p) (h2 : c2 < p) (h : (p : Int) ∣ (c1 : Int) - c2) :
    c1 = c2 := by
  have hz := mod_small_zero (M := (p : Int)) (x := (c1 : Int) - c2) (by omega) (by omega) (by omega)
    (emz_iff.2 h)
  omega

/-- The labels of the terms `β + g′c` (mod `M = 4p`). -/
def dlS1 (p : Nat) (β1 a0 b0 : Int) (c : Nat) : Nat :=
  ((β1 + 2 * (c : Int) * (a0 - b0)) % ((4 * p : Nat) : Int)).toNat

def dlS2 (p : Nat) (β2 a0 b0 : Int) (c : Nat) : Nat :=
  ((β2 + 2 * (c : Int) * (a0 + b0)) % ((4 * p : Nat) : Int)).toNat

/-- The coordinate permutation `c ↦ c·k mod p`. -/
def dlSig (p : Nat) (k : Int) (c : Nat) : Nat := (((c : Int) * k) % (p : Int)).toNat

/-! ## (Dist) along a row -/

/-- **(Dist) in CRT coordinates**: for labels `B(x, y)` with `dlLab`, at fixed `y`,
`Σ_{x<p} LgG(B(x, y)) = π · LgG(B(0, c y mod p))` (`p = q + 1`, `π = a₀ + b₀ i`, `p ∣ a₀ − b₀ r`). -/
theorem dist_row {q : Nat} {a0 b0 u w m : Int} {r c : Nat}
    (hp : ((q + 1 : Nat) : Int) = a0 * a0 + b0 * b0) (hbez : u * a0 + w * b0 = 1)
    (hm : ((q + 1 : Nat) : Int) = 4 * m + 1)
    (hA : ((q + 1 : Nat) : Int) ∣ a0 - b0 * r) (hr : ((q + 1 : Nat) : Int) ∣ (r : Int) * r + 1)
    (hc : ((q + 1 : Nat) : Int) ∣ (c : Int) - 2 * a0)
    (hπ1 : (4 : Int) ∣ a0 - 1 - b0) (hπ2 : (4 : Int) ∣ -b0 - a0 + 1)
    (B1 B2 : Nat → Nat → Nat)
    (hB : ∀ x y, x < q + 1 → y < q + 1 → dlLab (q + 1) r x y (B1 x y) (B2 x y))
    (y : Nat) (hy : y < q + 1) :
    Eqv (esum (fun x => LgG (4 * (q + 1) - 1) (2 * (q + 1)) (B1 x y) (B2 x y)) (q + 1))
      ((ofZ a0 + I * ofZ b0) *
        LgG (4 * (q + 1) - 1) (2 * (q + 1)) (B1 0 (c * y % (q + 1))) (B2 0 (c * y % (q + 1)))) := by
  have hP : 4 * (q + 1) - 1 + 1 = 4 * (q + 1) := by omega
  have hd : 4 * (q + 1) - 1 + 1 = 2 * (2 * (q + 1)) := by omega
  have ha0 : a0 ≠ 0 := by
    intro h0; rw [h0] at hπ1 hπ2; omega
  have hq : 0 < q + 1 := Nat.succ_pos q
  have h4q : 0 < 4 * (q + 1) := by omega
  have hMI : ((4 * (q + 1) - 1 : Nat) : Int) + 1 = ((4 * (q + 1) : Nat) : Int) := by omega
  have hM4 : ((4 * (q + 1) : Nat) : Int) = 4 * ((q + 1 : Nat) : Int) := by omega
  have hβ := hB 0 y hq hy
  generalize hβ1 : ((B1 0 y : Nat) : Int) = β1 at hβ
  generalize hβ2 : ((B2 0 y : Nat) : Int) = β2 at hβ
  -- the labels of `dist_lim`
  have hB1 : ∀ c' : Nat, ((dlS1 (q + 1) β1 a0 b0 c' : Nat) : Int) % (((4 * (q + 1) - 1 : Nat) : Int) + 1) =
      (β1 + 2 * (c' : Int) * (a0 - b0)) % (((4 * (q + 1) - 1 : Nat) : Int) + 1) := fun c' => by
    unfold dlS1; rw [hMI, tn_mod_eq _ h4q, Int.emod_emod]
  have hB2 : ∀ c' : Nat, ((dlS2 (q + 1) β2 a0 b0 c' : Nat) : Int) % (((4 * (q + 1) - 1 : Nat) : Int) + 1) =
      (β2 + 2 * (c' : Int) * (a0 + b0)) % (((4 * (q + 1) - 1 : Nat) : Int) + 1) := fun c' => by
    unfold dlS2; rw [hMI, tn_mod_eq _ h4q, Int.emod_emod]
  generalize hR1d : ((a0 * β1 + b0 * β2) % ((4 * (q + 1) : Nat) : Int)).toNat = R1
  generalize hR2d : ((a0 * β2 - b0 * β1) % ((4 * (q + 1) : Nat) : Int)).toNat = R2
  have hR1 : ((R1 : Nat) : Int) % (((4 * (q + 1) - 1 : Nat) : Int) + 1) =
      (a0 * β1 + b0 * β2) % (((4 * (q + 1) - 1 : Nat) : Int) + 1) := by
    rw [← hR1d, hMI, tn_mod_eq _ h4q, Int.emod_emod]
  have hR2 : ((R2 : Nat) : Int) % (((4 * (q + 1) - 1 : Nat) : Int) + 1) =
      (a0 * β2 - b0 * β1) % (((4 * (q + 1) - 1 : Nat) : Int) + 1) := by
    rw [← hR2d, hMI, tn_mod_eq _ h4q, Int.emod_emod]
  have D := dist_lim hP hp ha0 hbez (dlS1 (q + 1) β1 a0 b0) (dlS2 (q + 1) β2 a0 b0) hB1 hB2 hR1 hR2
  -- class equality from label uniqueness
  have cls : ∀ {x y x' y' : Int} {b1 b2 b1' b2' : Nat}, dlLab (q + 1) r x y b1 b2 →
      dlLab (q + 1) r x' y' b1' b2' → ((q + 1 : Nat) : Int) ∣ x - x' → ((q + 1 : Nat) : Int) ∣ y - y' →
      Eqv (LgG (4 * (q + 1) - 1) (2 * (q + 1)) b1 b2) (LgG (4 * (q + 1) - 1) (2 * (q + 1)) b1' b2') := by
    intro x y x' y' b1 b2 b1' b2' h h' hx hy
    obtain ⟨u1, u2⟩ := dlLab_uniq hm hr h h' hx hy
    refine lgG_class _ _ _ _ _ _ hd ⟨?_, ?_⟩
    · rw [hMI, hM4]; exact emz_iff.2 u1
    · rw [hMI, hM4]; exact emz_iff.2 u2
  have mod4 : ∀ E : Int, 4 * ((q + 1 : Nat) : Int) ∣ E - ((E % ((4 * (q + 1) : Nat) : Int)).toNat : Nat) :=
    fun E => by rw [tn_mod_eq _ h4q, ← hM4]; exact dvd_sub_emod _ _
  have z0 : ∀ z : Int, ((q + 1 : Nat) : Int) ∣ z - z := fun z => ⟨0, by ring⟩
  -- the inverse of `k = 2(a₀−b₀) + 2r(a₀+b₀) ≡ 4b₀(r−1)` mod `p`
  have hh : 2 * (((q + 1 + 1) / 2 : Nat) : Int) - 1 = ((q + 1 : Nat) : Int) := by omega
  generalize (((q + 1 + 1) / 2 : Nat) : Int) = h at hh
  have i2 : ((q + 1 : Nat) : Int) ∣ 2 * h - 1 := ⟨1, by rw [hh]; ring⟩
  have ib : ((q + 1 : Nat) : Int) ∣ b0 * (u * r + w) - 1 :=
    dvd_of_eq_lin _ (dl_mulL hA (-u)) (by linear_combination hbez)
  have ir : ((q + 1 : Nat) : Int) ∣ ((r : Int) - 1) * (-((r : Int) + 1) * h) - 1 :=
    dvd_of_eq_lin _ (Int.dvd_add (dl_mulL hr (-h)) i2) (by ring)
  have i4 := inv_mul_dl (inv_mul_dl i2 i2) (inv_mul_dl ib ir)
  have hk : ((q + 1 : Nat) : Int) ∣ (2 * (a0 - b0) + r * (2 * (a0 + b0))) - (2 * 2) * (b0 * ((r : Int) - 1)) :=
    dvd_of_eq_lin _ (Int.dvd_add (dl_mulL hA (2 * (1 + (r : Int)))) (dl_mulL hr (2 * b0))) (by ring)
  generalize hkd : 2 * (a0 - b0) + r * (2 * (a0 + b0)) = k at hk
  generalize hKd : (h * h) * ((u * r + w) * (-((r : Int) + 1) * h)) = K at i4
  have hK : ((q + 1 : Nat) : Int) ∣ k * K - 1 :=
    dvd_of_eq_lin _ (Int.dvd_add (dl_mulR hk K) i4) (by ring)
  -- the permutation `σ c = c·k mod p`
  have hσE : ∀ c', ((dlSig (q + 1) k c' : Nat) : Int) = ((c' : Int) * k) % ((q + 1 : Nat) : Int) :=
    fun c' => tn_mod_eq _ hq
  have hσ : ∀ c', c' < q + 1 → dlSig (q + 1) k c' < q + 1 := fun c' _ => tn_mod_lt _ hq
  have hsurj : ∀ x, x < q + 1 → ∃ c', c' < q + 1 ∧ dlSig (q + 1) k c' = x := by
    intro x hx
    refine ⟨(((x : Int) * K) % ((q + 1 : Nat) : Int)).toNat, tn_mod_lt _ hq, ?_⟩
    have e1 := tn_mod_eq ((x : Int) * K) hq
    generalize (((x : Int) * K) % ((q + 1 : Nat) : Int)).toNat = c' at e1
    have dx : ((q + 1 : Nat) : Int) ∣ (c' : Int) * k - x := by
      have := dvd_sub_emod ((x : Int) * K) ((q + 1 : Nat) : Int)
      rw [← e1] at this
      exact dvd_of_eq_lin _ (Int.dvd_add (dl_mulR hK x) (dl_mulL this (-k))) (by ring)
    have e2 : ((dlSig (q + 1) k c' : Nat) : Int) = (x : Int) := by
      rw [hσE, emod_eq_iff_dvd.2 dx]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    exact Int.ofNat.inj e2
  have hinj : ∀ c1 c2, c1 < q + 1 → c2 < q + 1 → dlSig (q + 1) k c1 = dlSig (q + 1) k c2 → c1 = c2 := by
    intro c1 c2 h1 h2 he
    have e := congrArg (fun n : Nat => (n : Int)) he
    simp only [hσE] at e
    have d := emod_eq_iff_dvd.1 e
    exact eq_of_dvd_small h1 h2 (dvd_of_eq_lin _ (Int.dvd_sub (dl_mulL d K) (dl_mulR hK ((c1 : Int) - c2)))
      (by ring))
  have P1 := esum_perm (fun x => LgG (4 * (q + 1) - 1) (2 * (q + 1)) (B1 x y) (B2 x y)) (dlSig (q + 1) k)
    (q + 1) hσ hsurj hinj
  -- termwise: `LgG(β + g′c) = LgG(B(σ c, y))`
  have T : ∀ c', c' < q + 1 → Eqv (LgG (4 * (q + 1) - 1) (2 * (q + 1)) (B1 (dlSig (q + 1) k c') y)
      (B2 (dlSig (q + 1) k c') y))
      (LgG (4 * (q + 1) - 1) (2 * (q + 1)) (dlS1 (q + 1) β1 a0 b0 c') (dlS2 (q + 1) β2 a0 b0 c')) := by
    intro c' hc'
    have hs := dlLab_shift hA hr hβ (c' : Int)
    rw [hkd] at hs
    have hl := dlLab_transfer hs (z0 _) (z0 _) (mod4 _) (mod4 _)
    refine cls (hB _ y (hσ c' hc') hy) hl ?_ (z0 _)
    rw [hσE]
    exact dvd_of_eq_lin _ (Int.dvd_neg.2 (dvd_sub_emod ((c' : Int) * k) ((q + 1 : Nat) : Int))) (by ring)
  -- the right side: `LgG(π̄β) = LgG(B(0, c y))`
  have hm' := dlLab_mul hA hr hπ1 hπ2 hβ
  have hR : dlLab (q + 1) r 0 (2 * a0 * y) R1 R2 := by
    rw [← hR1d, ← hR2d]
    exact dlLab_transfer hm' (z0 _) (z0 _) (mod4 _) (mod4 _)
  have hcy : ((q + 1 : Nat) : Int) ∣ 2 * a0 * y - ((c * y % (q + 1) : Nat) : Int) := by
    rw [Int.natCast_emod, Nat.cast_mul]
    exact dvd_of_eq_lin _ (Int.dvd_sub (dvd_sub_emod ((c : Int) * y) ((q + 1 : Nat) : Int)) (dl_mulR hc (y : Int)))
      (by ring)
  have Rc := cls hR (hB 0 (c * y % (q + 1)) hq (Nat.mod_lt _ hq)) ⟨0, by push_cast; ring⟩ hcy
  exact eqv_trans (eqv_symm P1) (eqv_trans (esum_respects' T) (eqv_trans D (mul_respects (eqv_refl _) Rc)))

/-! ## Number theory: Bézout and the sign of `b₀` -/

theorem prime_not_dvd_one {p : Nat} (hp : IsPrime p) (h : (p : Int) ∣ 1) : False := by
  have := Int.eq_one_of_dvd_one (by omega) h
  have := hp.1
  omega

/-- **Bézout** `u a₀ + w b₀ = 1` for `p = a₀² + b₀²` prime. -/
theorem bez_of_prime {p : Nat} (hp : IsPrime p) {a0 b0 : Int} (hsum : (p : Int) = a0 * a0 + b0 * b0) :
    ∃ u w : Int, u * a0 + w * b0 = 1 := by
  have hg := Int.gcd_eq_gcd_ab a0 b0
  have ga : ((Int.gcd a0 b0 : Nat) : Int) ∣ a0 := Int.gcd_dvd_left _ _
  have gb : ((Int.gcd a0 b0 : Nat) : Int) ∣ b0 := Int.gcd_dvd_right _ _
  have gp : ((Int.gcd a0 b0 : Nat) : Int) ∣ (p : Int) :=
    dvd_of_eq_lin _ (Int.dvd_add (dl_mulR ga a0) (dl_mulR gb b0)) hsum
  rcases hp.2 _ (Int.ofNat_dvd.1 gp) with h1 | hP
  · rw [h1] at hg
    exact ⟨Int.gcdA a0 b0, Int.gcdB a0 b0, by linear_combination -hg⟩
  · rw [hP] at ga gb
    obtain ⟨k, hk⟩ := ga
    obtain ⟨l, hl⟩ := gb
    have hp0 : (p : Int) ≠ 0 := by have := hp.1; omega
    have e : (p : Int) * 1 = (p : Int) * ((p : Int) * (k * k + l * l)) := by
      rw [Int.mul_one]; conv_lhs => rw [hsum, hk, hl]
      ring
    exact (prime_not_dvd_one hp ⟨k * k + l * l, Int.eq_of_mul_eq_mul_left hp0 e⟩).elim

/-- **The sign of `b₀`**: for `p ∣ r² + 1`, `p` prime, `p = a₀² + b₀²`: `p ∣ a₀ − b₀ r` or `p ∣ a₀ + b₀ r`. -/
theorem sign_choice {p r : Nat} (hp : IsPrime p) {a0 b0 : Int} (hsum : (p : Int) = a0 * a0 + b0 * b0)
    (hr : (p : Int) ∣ (r : Int) * r + 1) :
    (p : Int) ∣ a0 - b0 * r ∨ (p : Int) ∣ a0 + b0 * r := by
  have h : (p : Int) ∣ (a0 - b0 * r) * (a0 + b0 * r) :=
    dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_refl _) (dl_mulL hr (b0 * b0)))
      (by rw [hsum]; ring)
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  rcases Factor.Pure.euclid_lemma hp _ _ h with h1 | h1
  · exact .inl (Int.ofNat_dvd_left.2 h1)
  · exact .inr (Int.ofNat_dvd_left.2 h1)

/-! ## The CRT table: `hDp`, `hDpb` -/

theorem prim_split {a0 b0 : Int} (hb2 : b0 % 2 = 0) (hprim : (a0 + b0) % 4 = 1) :
    (4 : Int) ∣ a0 - 1 - b0 ∧ (4 : Int) ∣ -b0 - a0 + 1 ∧ (4 : Int) ∣ a0 - 1 - -b0 ∧ (4 : Int) ∣ - -b0 - a0 + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **(Dp) for the CRT table `eLab`**: `Σ_{x<p} e(x, y) = (a₀ + b₀ i)·e(0, c y mod p)` (in `Cx`), for `p` prime,
`p ≡ 1 (mod 8)`, `p = a₀² + b₀²` primary, `p ∣ r² + 1`, `p ∣ a₀ − b₀ r`, `p ∣ c − 2a₀`. -/
theorem dist_Dp {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) {a0 b0 : Int}
    (hsum : (p : Int) = a0 ^ 2 + b0 ^ 2) (hb2 : b0 % 2 = 0) (hprim : (a0 + b0) % 4 = 1)
    {r c : Nat} (hr : (p : Int) ∣ (r : Int) ^ 2 + 1) (hA : (p : Int) ∣ a0 - b0 * r)
    (hc : (p : Int) ∣ (c : Int) - 2 * a0) :
    ∀ y, y < p → Eqv (esum (fun x => eLab p r x y) p) ((ofZ a0 + I * ofZ b0) * eLab p r 0 (c * y % p)) := by
  rw [pow_two, pow_two] at hsum
  rw [pow_two] at hr
  obtain ⟨u, w, hbez⟩ := bez_of_prime hp hsum
  obtain ⟨π1, π2, -, -⟩ := prim_split hb2 hprim
  have hp2 := hp.1
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hm : ((q + 1 : Nat) : Int) = 4 * (((q + 1) / 4 : Nat) : Int) + 1 := by omega
  intro y hy
  exact dist_row hsum hbez hm hA hr hc π1 π2 (fun x y => dlB1 (q + 1) x y) (fun x y => dlB2 (q + 1) r x y)
    (fun x y _ _ => dlB_lab hm hr x y) y hy

/-- **(Dpb) for the CRT table `eLab`**: `Σ_{y<p} e(x, y) = (a₀ − b₀ i)·e(c x mod p, 0)` (in `Cx`; `π̄ = a₀ + (−b₀) i`).
It is `dist_row` for `π̄` (primary) with `r ↦ p − r` and the coordinates swapped (`dlLab_swap`). -/
theorem dist_Dpb {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) {a0 b0 : Int}
    (hsum : (p : Int) = a0 ^ 2 + b0 ^ 2) (hb2 : b0 % 2 = 0) (hprim : (a0 + b0) % 4 = 1)
    {r c : Nat} (hrp : r < p) (hr : (p : Int) ∣ (r : Int) ^ 2 + 1) (hA : (p : Int) ∣ a0 - b0 * r)
    (hc : (p : Int) ∣ (c : Int) - 2 * a0) :
    ∀ x, x < p → Eqv (esum (fun y => eLab p r x y) p) ((ofZ a0 + I * ofZ (-b0)) * eLab p r (c * x % p) 0) := by
  rw [pow_two, pow_two] at hsum
  rw [pow_two] at hr
  obtain ⟨u, w, hbez⟩ := bez_of_prime hp hsum
  obtain ⟨-, -, π1, π2⟩ := prim_split hb2 hprim
  have hp2 := hp.1
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hm : ((q + 1 : Nat) : Int) = 4 * (((q + 1) / 4 : Nat) : Int) + 1 := by omega
  have e : (((q + 1 - r : Nat)) : Int) = ((q + 1 : Nat) : Int) - r := by omega
  have hsum' : ((q + 1 : Nat) : Int) = a0 * a0 + -b0 * -b0 := by rw [hsum]; ring
  have hbez' : u * a0 + -w * -b0 = 1 := by linear_combination hbez
  have hA' : ((q + 1 : Nat) : Int) ∣ a0 - -b0 * ((q + 1 - r : Nat) : Int) := by
    rw [e]; exact dvd_of_eq_lin _ (Int.dvd_add hA (Int.dvd_mul_right ((q + 1 : Nat) : Int) b0)) (by ring)
  have hr' : ((q + 1 : Nat) : Int) ∣ ((q + 1 - r : Nat) : Int) * ((q + 1 - r : Nat) : Int) + 1 := by
    rw [e]; exact dvd_of_eq_lin _ (Int.dvd_add hr (Int.dvd_mul_right _ (((q + 1 : Nat) : Int) - 2 * r)))
      (by ring)
  intro x hx
  exact dist_row hsum' hbez' hm hA' hr' hc π1 π2 (fun x' y' => dlB1 (q + 1) y' x')
    (fun x' y' => dlB2 (q + 1) r y' x') (fun x' y' _ _ => dlLab_swap hrp.le (dlB_lab hm hr y' x')) x hx

/-! ## Labels by `u + v i` and the CRT map `φ` -/

/-- **The label `u + v i` lifted to `≡ 1 (mod 2+2i)`**: first component `≡ u (mod p)`, `≡ 1 (mod 4)`. -/
def dlC1 (p u : Nat) : Nat := ((u : Int) + (p : Int) * ((1 - (u : Int)) % 4)).toNat

/-- Second component `≡ v (mod p)`, `≡ 0 (mod 4)`. -/
def dlC2 (p v : Nat) : Nat := ((v : Int) + (p : Int) * ((0 - (v : Int)) % 4)).toNat

/-- `u + v i` (lifted) has CRT coordinates `φ(u, v) = ((u + r v) mod p, (u + (p − r) v) mod p)`
(`HeckeC5CRT.φ1`, `φ2`). -/
theorem dlC_lab {p r : Nat} {m : Int} (hm : (p : Int) = 4 * m + 1) (hrp : r ≤ p) (u v : Nat) :
    dlLab p r (((u + r * v) % p : Nat) : Int) (((u + (p - r) * v) % p : Nat) : Int) (dlC1 p u) (dlC2 p v) := by
  have hp : 0 < p := by omega
  have e1 : ((dlC1 p u : Nat) : Int) = (u : Int) + (p : Int) * ((1 - (u : Int)) % 4) :=
    Int.toNat_of_nonneg (Int.add_nonneg (by omega) (Int.mul_nonneg (by omega) (Int.emod_nonneg _ (by decide))))
  have e2 : ((dlC2 p v : Nat) : Int) = (v : Int) + (p : Int) * ((0 - (v : Int)) % 4) :=
    Int.toNat_of_nonneg (Int.add_nonneg (by omega) (Int.mul_nonneg (by omega) (Int.emod_nonneg _ (by decide))))
  have m1 := lift_mod4 hm (u : Int) 1
  have m2 := lift_mod4 hm (v : Int) 0
  have d1 := dvd_sub_emod ((u + r * v : Nat) : Int) (p : Int)
  have d2 := dvd_sub_emod ((u + (p - r) * v : Nat) : Int) (p : Int)
  have er : (((p - r : Nat)) : Int) = (p : Int) - r := by omega
  unfold dlLab
  rw [e1, e2, Int.natCast_emod, Int.natCast_emod]
  rw [Nat.cast_add, Nat.cast_mul] at d1 ⊢
  rw [Nat.cast_add, Nat.cast_mul, er] at d2
  rw [Nat.cast_add, Nat.cast_mul, er]
  generalize (1 - (u : Int)) % 4 = t1 at *
  generalize (0 - (v : Int)) % 4 = t2 at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dvd_of_eq_lin _ (Int.dvd_add d1 (Int.dvd_mul_right (p : Int) (t1 + r * t2))) (by ring)
  · exact dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_sub d2 (Int.dvd_mul_right (p : Int) (v : Int)))
      (Int.dvd_mul_right (p : Int) (t1 - r * t2))) (by ring)
  · exact dvd_of_eq_lin _ (Int.dvd_add m1 m2) (by ring)
  · exact dvd_of_eq_lin _ (Int.dvd_sub m2 m1) (by ring)

/-- **`LgG` of the lifted `u + v i` is the CRT table at `φ(u, v)`**: the bridge from labels `u + v i`
(the shape of (K′)/(Kg)) to `eLab` (the shape of (Dist)). -/
theorem lgG_phi {p r : Nat} {m : Int} (hm : (p : Int) = 4 * m + 1) (hr : (p : Int) ∣ (r : Int) * r + 1)
    (hrp : r ≤ p) (u v : Nat) :
    Eqv (LgG (4 * p - 1) (2 * p) (dlC1 p u) (dlC2 p v)) (eLab p r ((u + r * v) % p) ((u + (p - r) * v) % p)) := by
  have hd : 4 * p - 1 + 1 = 2 * (2 * p) := by omega
  have hMI : ((4 * p - 1 : Nat) : Int) + 1 = 4 * (p : Int) := by omega
  obtain ⟨u1, u2⟩ := dlLab_uniq hm hr (dlC_lab hm hrp u v) (dlB_lab hm hr ((u + r * v) % p) ((u + (p - r) * v) % p))
    ⟨0, by ring⟩ ⟨0, by ring⟩
  refine lgG_class _ _ _ _ _ _ hd ⟨?_, ?_⟩
  · rw [hMI]; exact emz_iff.2 u1
  · rw [hMI]; exact emz_iff.2 u2

/-! ## The other convention (`r ≡ i mod π`, i.e. `p ∣ a₀ + b₀ r`) -/

/-- With `p ∣ a₀ + b₀ r` (the `HeckeC5Assembly` docstring's "`r ≡ i mod π`"): `Σ_{x<p} e(x, y) = π̄·e(0, c y)`. -/
theorem dist_Dp_conj {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) {a0 b0 : Int}
    (hsum : (p : Int) = a0 ^ 2 + b0 ^ 2) (hb2 : b0 % 2 = 0) (hprim : (a0 + b0) % 4 = 1)
    {r c : Nat} (hr : (p : Int) ∣ (r : Int) ^ 2 + 1) (hA : (p : Int) ∣ a0 + b0 * r)
    (hc : (p : Int) ∣ (c : Int) - 2 * a0) :
    ∀ y, y < p → Eqv (esum (fun x => eLab p r x y) p) ((ofZ a0 + I * ofZ (-b0)) * eLab p r 0 (c * y % p)) :=
  dist_Dp hp h8 (by rw [hsum]; ring) (by omega) (by omega) hr
    (dvd_of_eq_lin _ hA (by ring)) hc

/-- With `p ∣ a₀ + b₀ r`: `Σ_{y<p} e(x, y) = π·e(c x, 0)`. -/
theorem dist_Dpb_conj {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) {a0 b0 : Int}
    (hsum : (p : Int) = a0 ^ 2 + b0 ^ 2) (hb2 : b0 % 2 = 0) (hprim : (a0 + b0) % 4 = 1)
    {r c : Nat} (hrp : r < p) (hr : (p : Int) ∣ (r : Int) ^ 2 + 1) (hA : (p : Int) ∣ a0 + b0 * r)
    (hc : (p : Int) ∣ (c : Int) - 2 * a0) :
    ∀ x, x < p → Eqv (esum (fun y => eLab p r x y) p) ((ofZ a0 + I * ofZ (- -b0)) * eLab p r (c * x % p) 0) :=
  dist_Dpb hp h8 (by rw [hsum]; ring) (by omega) (by omega) hrp hr
    (dvd_of_eq_lin _ hA (by ring)) hc

end Cx

end TDLean.Constructive

