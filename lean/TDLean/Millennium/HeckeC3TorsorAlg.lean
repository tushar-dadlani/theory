import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# Route C+ (T2/T3 engine): the Vandermonde transport, choice-free

`docs/placeat2_scoping.md` §5.1–5.2 moves route C's identity from the `CxQ` values at **all** roots
into the torsor algebra `A = R[X]/F` "by Vandermonde": an element of `A` of degree `< deg F` that
vanishes at `deg F` roots with pairwise invertible differences is `0`. This file is that engine,
over arbitrary commutative rings and without `Mathlib.Polynomial` (which is classical):

* polynomials are coefficient lists `List R` (lowest degree first), evaluated through a ring map
  `κ : R →+* S` at a point `t : S` (`ev κ t`), with list `+`, `−`, `·` (`ladd`, `lneg`, `lmul`) and their
  evaluation laws;
* `F = Σ_{k<n} f_k X^k + lc·X^n` is given by `(f, lc, n)`; **pseudo-reduction** `red` maps a list `Q` to a
  coefficient vector of length `n` with `vev (red Q) = lc^{|Q|}·Q(t)` at every root `t` of `F` in every
  `R`-algebra (`vev_red`). No division: `lc` need not be a unit in `R`;
* **Lagrange / Vandermonde** (`lagrange`): a list of length `≤ n` over a commutative ring `C` vanishing at
  `n` points with pairwise invertible differences is identically `0` (synthetic division `sd`);
* **`transport`**: if `ι : R →+* C` has trivial kernel, `F` has the `n` roots `ρ 0, …, ρ (n−1)` in `C`
  (pairwise apart), `Q` vanishes at all of them, and `t : B` is a root of `F` in an `R`-algebra
  `κ : R →+* B`, then `κ(lc)^{|Q|}·Q(t) = 0`; so `Q(t) = 0` when `κ lc` is cancellable;
* **the polynomial subring** `PS ι ρ κ t ⊆ (ℕ → C) × B`: pairs `(u, b)` coming from one coefficient
  list `L` (`u g = L(ρ g)`, `b = L(t)`). It is a commutative ring in which any ring-generic formula
  (CM ladders, route C's `W`, …) can be evaluated at the generic point `gX = (ρ, t)`; its two kinds of
  projections are ring maps. **`transport_PS`**: an element of `PS` whose `C`-components vanish at the
  `n` roots has `B`-component `0` (given `κ lc` cancellable). This is "the identity holds in `A`, hence
  in every ring `A` maps to", with `A` never constructed as a quotient: `PS` carries exactly the
  polynomial expressions, and no knowledge of the kernel of `R[X] → C` is needed beyond `F`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.TorsorAlg

/-! ## 1. Coefficient lists -/

section lists

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Evaluation of a coefficient list (lowest degree first) through `κ` at `t`, by Horner. -/
def ev (κ : R →+* S) (t : S) : List R → S
  | [] => 0
  | c :: cs => κ c + t * ev κ t cs

theorem ev_nil (κ : R →+* S) (t : S) : ev κ t [] = 0 := rfl

theorem ev_cons (κ : R →+* S) (t : S) (c : R) (cs : List R) : ev κ t (c :: cs) = κ c + t * ev κ t cs := rfl

/-- Sum of coefficient lists. -/
def ladd : List R → List R → List R
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: ladd p q

/-- Scalar multiple. -/
def lsmul (c : R) : List R → List R
  | [] => []
  | a :: p => (c * a) :: lsmul c p

/-- Negation. -/
def lneg : List R → List R
  | [] => []
  | a :: p => (-a) :: lneg p

/-- Product of coefficient lists. -/
def lmul : List R → List R → List R
  | [], _ => []
  | a :: p, q => ladd (lsmul a q) (0 :: lmul p q)

variable (κ : R →+* S) (t : S)

theorem ev_ladd : ∀ p q : List R, ev κ t (ladd p q) = ev κ t p + ev κ t q
  | [], q => by simp only [ladd, ev_nil, zero_add]
  | a :: p, [] => by simp only [ladd, ev_nil, add_zero]
  | a :: p, b :: q => by
    simp only [ladd, ev_cons, ev_ladd p q, κ.map_add]; ring

theorem ev_lsmul (c : R) : ∀ p : List R, ev κ t (lsmul c p) = κ c * ev κ t p
  | [] => by simp only [lsmul, ev_nil, mul_zero]
  | a :: p => by simp only [lsmul, ev_cons, ev_lsmul c p, κ.map_mul]; ring

theorem ev_lneg : ∀ p : List R, ev κ t (lneg p) = -ev κ t p
  | [] => by simp only [lneg, ev_nil, neg_zero]
  | a :: p => by simp only [lneg, ev_cons, ev_lneg p, κ.map_neg]; ring

theorem ev_lmul : ∀ p q : List R, ev κ t (lmul p q) = ev κ t p * ev κ t q
  | [], q => by simp only [lmul, ev_nil, zero_mul]
  | a :: p, q => by
    simp only [lmul, ev_ladd, ev_lsmul, ev_cons, ev_lmul p q, κ.map_zero]; ring

theorem ev_const (c : R) : ev κ t [c] = κ c := by simp only [ev_cons, ev_nil, mul_zero, add_zero]

theorem ev_X : ev κ t [(0 : R), 1] = t := by
  simp only [ev_cons, ev_nil, κ.map_zero, κ.map_one, mul_zero, add_zero, zero_add, mul_one]

end lists

/-! ## 2. Finite sums and coefficient vectors -/

section vec

variable {S : Type*} [CommRing S]

/-- `vsum g m = Σ_{k<m} g k`. -/
def vsum (g : ℕ → S) : ℕ → S
  | 0 => 0
  | m + 1 => vsum g m + g m

theorem vsum_zero (g : ℕ → S) : vsum g 0 = 0 := rfl

theorem vsum_succ (g : ℕ → S) (m : ℕ) : vsum g (m + 1) = vsum g m + g m := rfl

theorem vsum_add (g h : ℕ → S) : ∀ m, vsum (fun k => g k + h k) m = vsum g m + vsum h m
  | 0 => by simp only [vsum_zero, add_zero]
  | m + 1 => by simp only [vsum_succ, vsum_add g h m]; ring

theorem vsum_mul_left (c : S) (g : ℕ → S) : ∀ m, vsum (fun k => c * g k) m = c * vsum g m
  | 0 => by simp only [vsum_zero, mul_zero]
  | m + 1 => by simp only [vsum_succ, vsum_mul_left c g m]; ring

theorem vsum_congr {g h : ℕ → S} : ∀ m, (∀ k, k < m → g k = h k) → vsum g m = vsum h m
  | 0, _ => rfl
  | m + 1, H => by
    simp only [vsum_succ]
    rw [vsum_congr m fun k hk => H k (Nat.lt_succ_of_lt hk), H m (Nat.lt_succ_self m)]

theorem vsum_eq_zero {g : ℕ → S} : ∀ m, (∀ k, k < m → g k = 0) → vsum g m = 0
  | 0, _ => rfl
  | m + 1, H => by
    simp only [vsum_succ]
    rw [vsum_eq_zero m fun k hk => H k (Nat.lt_succ_of_lt hk), H m (Nat.lt_succ_self m), add_zero]

/-- Peel off the first term. -/
theorem vsum_succ' (g : ℕ → S) : ∀ m, vsum g (m + 1) = g 0 + vsum (fun k => g (k + 1)) m
  | 0 => by simp only [vsum_succ, vsum_zero, zero_add, add_zero]
  | m + 1 => by
    rw [vsum_succ, vsum_succ' g m, vsum_succ]; ring

variable {R : Type*} [CommRing R]

/-- Evaluation of a coefficient vector of length `m`. -/
def vev (κ : R →+* S) (t : S) (v : ℕ → R) (m : ℕ) : S := vsum (fun k => κ (v k) * t ^ k) m

/-- Shift up by one (multiplication by `X`, no reduction). -/
def shift (v : ℕ → R) : ℕ → R
  | 0 => 0
  | k + 1 => v k

/-- The vector `c·e₀`. -/
def e0 (c : R) : ℕ → R
  | 0 => c
  | _ + 1 => 0

theorem vev_shift (κ : R →+* S) (t : S) (v : ℕ → R) : ∀ m, vev κ t (shift v) (m + 1) = t * vev κ t v m
  | 0 => by
    unfold vev; simp only [vsum_succ, vsum_zero, shift, κ.map_zero, zero_mul, zero_add, mul_zero]
  | m + 1 => by
    have ih := vev_shift κ t v m
    unfold vev at ih ⊢
    rw [vsum_succ, ih, vsum_succ]
    simp only [shift]
    ring

theorem vev_e0 (κ : R →+* S) (t : S) (c : R) : ∀ m, vev κ t (e0 c) (m + 1) = κ c
  | 0 => by unfold vev; simp only [vsum_succ, vsum_zero, e0, pow_zero, mul_one, zero_add]
  | m + 1 => by
    have ih := vev_e0 κ t c m
    unfold vev at ih ⊢
    rw [vsum_succ, ih]
    simp only [e0, κ.map_zero, zero_mul, add_zero]

theorem vev_add (κ : R →+* S) (t : S) (v w : ℕ → R) (m : ℕ) :
    vev κ t (fun k => v k + w k) m = vev κ t v m + vev κ t w m := by
  unfold vev
  rw [← vsum_add]
  exact vsum_congr m fun k _ => by rw [κ.map_add]; ring

end vec

/-! ## 3. Pseudo-reduction modulo `F = Σ_{k<n} f_k X^k + lc·X^n` -/

section red

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `κ (a − b) = κ a − κ b` (choice-free). -/
theorem rh_sub (κ : R →+* S) (a b : R) : κ (a - b) = κ a - κ b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, κ.map_add, κ.map_neg]

/-- `F(t)` for `F = Σ_{k<n} f_k X^k + lc·X^n`. -/
def Fev (κ : R →+* S) (f : ℕ → R) (lc : R) (n : ℕ) (t : S) : S :=
  vsum (fun k => κ (f k) * t ^ k) n + κ lc * t ^ n

/-- Multiplication by `lc·X`, reduced modulo `F` (vectors of length `n = m + 1`). -/
def mulXred (f : ℕ → R) (lc : R) (m : ℕ) (v : ℕ → R) : ℕ → R :=
  fun k => lc * shift v k - v m * f k

theorem vev_mulXred (κ : R →+* S) (t : S) (f : ℕ → R) (lc : R) (m : ℕ) (v : ℕ → R) :
    vev κ t (mulXred f lc m v) (m + 1)
      = κ lc * t * vev κ t v (m + 1) - κ (v m) * Fev κ f lc (m + 1) t := by
  have h1 : vev κ t (mulXred f lc m v) (m + 1)
      = κ lc * vev κ t (shift v) (m + 1) - κ (v m) * vsum (fun k => κ (f k) * t ^ k) (m + 1) := by
    unfold vev mulXred
    rw [vsum_congr (m + 1) (h := fun k => κ lc * (κ (shift v k) * t ^ k) + (-κ (v m)) * (κ (f k) * t ^ k))
      (fun k _ => by rw [rh_sub, κ.map_mul, κ.map_mul]; ring), vsum_add, vsum_mul_left, vsum_mul_left]
    ring
  rw [h1, vev_shift]
  unfold Fev
  have h2 : vev κ t v (m + 1) = vev κ t v m + κ (v m) * t ^ m := by unfold vev; rw [vsum_succ]
  rw [h2]
  ring

/-- **Pseudo-reduction**: `red Q` is a coefficient vector of length `n = m + 1` with
`vev (red Q) = lc^{|Q|}·Q(t)` at every root `t` of `F`. -/
def red (f : ℕ → R) (lc : R) (m : ℕ) : List R → ℕ → R
  | [] => fun _ => 0
  | q :: Q => fun k => e0 (lc ^ (Q.length + 1) * q) k + mulXred f lc m (red f lc m Q) k

theorem vev_red (κ : R →+* S) (t : S) (f : ℕ → R) (lc : R) (m : ℕ) (ht : Fev κ f lc (m + 1) t = 0) :
    ∀ Q : List R, vev κ t (red f lc m Q) (m + 1) = κ lc ^ Q.length * ev κ t Q
  | [] => by
    unfold vev red
    simp only [ev_nil, mul_zero]
    exact vsum_eq_zero _ fun k _ => by rw [κ.map_zero, zero_mul]
  | q :: Q => by
    have ih := vev_red κ t f lc m ht Q
    change vev κ t (fun k => e0 (lc ^ (Q.length + 1) * q) k + mulXred f lc m (red f lc m Q) k) (m + 1) = _
    rw [vev_add, vev_e0, vev_mulXred, ih, ht, ev_cons, List.length_cons, κ.map_mul, κ.map_pow]
    ring

end red

/-! ## 4. Lagrange / Vandermonde -/

section lagrange

variable {C : Type*} [CommRing C]

/-- Plain evaluation of a list over `C`. -/
def lev (t : C) : List C → C
  | [] => 0
  | c :: cs => c + t * lev t cs

/-- Every entry is `0`. -/
def AllZ : List C → Prop
  | [] => True
  | c :: cs => c = 0 ∧ AllZ cs

/-- Synthetic division by `X − r`. -/
def sd (r : C) : List C → List C
  | [] => []
  | [_] => []
  | _ :: w :: ws => lev r (w :: ws) :: sd r (w :: ws)

theorem sd_spec (r s : C) : ∀ V : List C, lev s V = (s - r) * lev s (sd r V) + lev r V
  | [] => by simp only [lev, sd]; ring
  | [v] => by simp only [lev, sd]; ring
  | v :: w :: ws => by
    have ih := sd_spec r s (w :: ws)
    change v + s * lev s (w :: ws) = (s - r) * (lev r (w :: ws) + s * lev s (sd r (w :: ws)))
      + (v + r * lev r (w :: ws))
    rw [ih]; ring

theorem sd_length (r : C) : ∀ V : List C, (sd r V).length + 1 ≤ V.length + 1 ∧ ((sd r V).length + 1 = V.length ∨ V = [])
  | [] => ⟨Nat.le_refl _, Or.inr rfl⟩
  | [_] => ⟨by simp only [sd, List.length_nil, List.length_cons]; omega, Or.inl rfl⟩
  | v :: w :: ws => by
    have ih := sd_length r (w :: ws)
    refine ⟨?_, Or.inl ?_⟩
    · change (sd r (w :: ws)).length + 1 + 1 ≤ (w :: ws).length + 1 + 1
      rcases ih.2 with h | h
      · omega
      · exact absurd h (List.cons_ne_nil _ _)
    · change (sd r (w :: ws)).length + 1 + 1 = (w :: ws).length + 1
      rcases ih.2 with h | h
      · omega
      · exact absurd h (List.cons_ne_nil _ _)

theorem sd_len_le (r : C) {n : ℕ} (V : List C) (h : V.length ≤ n + 1) : (sd r V).length ≤ n := by
  have := sd_length r V
  rcases this.2 with h' | h'
  · omega
  · subst h'; simp only [sd, List.length_nil]; omega

theorem allZ_of_sd (r : C) : ∀ V : List C, AllZ (sd r V) → lev r V = 0 → AllZ V
  | [], _, _ => trivial
  | [v], _, h => ⟨by simpa only [lev, mul_zero, add_zero] using h, trivial⟩
  | v :: w :: ws, hs, h => by
    obtain ⟨h1, h2⟩ := hs
    have hw := allZ_of_sd r (w :: ws) h2 h1
    refine ⟨?_, hw⟩
    change v + r * lev r (w :: ws) = 0 at h
    rw [h1, mul_zero, add_zero] at h
    exact h

theorem allZ_nil_len {V : List C} (h : V.length ≤ 0) : AllZ V := by
  cases V with
  | nil => trivial
  | cons c cs => exact absurd h (Nat.not_succ_le_zero _)

/-- **Lagrange / Vandermonde.** A list of length `≤ n` vanishing at `n` points `ρ 0, …, ρ (n−1)` with
pairwise invertible differences is identically `0`. -/
theorem lagrange (ρ : ℕ → C) :
    ∀ n, (∀ j k, j < n → k < n → j ≠ k → ∃ u, (ρ j - ρ k) * u = 1) →
      ∀ V : List C, V.length ≤ n → (∀ j, j < n → lev (ρ j) V = 0) → AllZ V
  | 0, _, V, hV, _ => allZ_nil_len hV
  | n + 1, hap, V, hV, hz => by
    have hW : AllZ (sd (ρ n) V) := by
      refine lagrange ρ n (fun j k hj hk hjk => hap j k (Nat.lt_succ_of_lt hj) (Nat.lt_succ_of_lt hk) hjk)
        (sd (ρ n) V) (sd_len_le (ρ n) V hV) fun j hj => ?_
      have e := sd_spec (ρ n) (ρ j) V
      rw [hz j (Nat.lt_succ_of_lt hj), hz n (Nat.lt_succ_self n), add_zero] at e
      obtain ⟨u, hu⟩ := hap j n (Nat.lt_succ_of_lt hj) (Nat.lt_succ_self n) (Nat.ne_of_lt hj)
      linear_combination (-u) * e - lev (ρ j) (sd (ρ n) V) * hu
    exact allZ_of_sd (ρ n) V hW (hz n (Nat.lt_succ_self n))

/-- The list `[v 0, …, v (m−1)]`. -/
def tl (v : ℕ → C) : ℕ → List C
  | 0 => []
  | m + 1 => v 0 :: tl (fun k => v (k + 1)) m

theorem tl_length : ∀ (v : ℕ → C) (m : ℕ), (tl v m).length = m
  | _, 0 => rfl
  | v, m + 1 => by simp only [tl, List.length_cons, tl_length _ m]

theorem lev_tl (t : C) : ∀ (v : ℕ → C) (m : ℕ), lev t (tl v m) = vsum (fun k => v k * t ^ k) m
  | _, 0 => rfl
  | v, m + 1 => by
    rw [vsum_succ', tl, lev, lev_tl t _ m, pow_zero, mul_one, ← vsum_mul_left]
    congr 1
    exact vsum_congr m fun k _ => by ring

theorem allZ_tl : ∀ (v : ℕ → C) (m : ℕ), AllZ (tl v m) → ∀ k, k < m → v k = 0
  | _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | v, m + 1, h, k, hk => by
    obtain ⟨h0, h1⟩ := h
    cases k with
    | zero => exact h0
    | succ k => exact allZ_tl (fun k => v (k + 1)) m h1 k (Nat.lt_of_succ_lt_succ hk)

end lagrange

/-! ## 5. The transport -/

section transport

variable {R C B : Type*} [CommRing R] [CommRing C] [CommRing B]

/-- **The Vandermonde transport.** `ι : R →+* C` with trivial kernel; `F = Σ_{k≤m} f_k X^k + lc X^{m+1}`
has the `m + 1` roots `ρ 0, …, ρ m` in `C` with pairwise invertible differences; `Q` vanishes at all of
them. Then at every root `t` of `F` in every `R`-algebra `κ : R →+* B`: `κ(lc)^{|Q|}·Q(t) = 0`. -/
theorem transport (ι : R →+* C) (hι : ∀ a, ι a = 0 → a = 0) (κ : R →+* B) (f : ℕ → R) (lc : R) (m : ℕ)
    (ρ : ℕ → C) (hap : ∀ j k, j < m + 1 → k < m + 1 → j ≠ k → ∃ u, (ρ j - ρ k) * u = 1)
    (hroot : ∀ j, j < m + 1 → Fev ι f lc (m + 1) (ρ j) = 0)
    (Q : List R) (hQ : ∀ j, j < m + 1 → ev ι (ρ j) Q = 0) (t : B) (ht : Fev κ f lc (m + 1) t = 0) :
    κ lc ^ Q.length * ev κ t Q = 0 := by
  have hz : AllZ (tl (fun k => ι (red f lc m Q k)) (m + 1)) := by
    refine lagrange ρ (m + 1) hap _ (by rw [tl_length]) fun j hj => ?_
    rw [lev_tl]
    have e := vev_red ι (ρ j) f lc m (hroot j hj) Q
    unfold vev at e
    rw [e, hQ j hj, mul_zero]
  have h0 := allZ_tl _ _ hz
  rw [← vev_red κ t f lc m ht Q]
  unfold vev
  exact vsum_eq_zero _ fun k hk => by rw [hι _ (h0 k hk), κ.map_zero, zero_mul]

/-! ### The polynomial subring -/

variable (ι : R →+* C) (ρ : ℕ → C) (κ : R →+* B) (t : B)

/-- **The polynomial subring** of `(ℕ → C) × B`: pairs `(u, b)` given by one coefficient list `L` over `R`,
`u g = L(ρ g)` for every `g`, `b = L(t)`. -/
def PS : Subring ((ℕ → C) × B) where
  carrier := {u | ∃ L : List R, (∀ g, u.1 g = ev ι (ρ g) L) ∧ u.2 = ev κ t L}
  mul_mem' := by
    rintro a b ⟨L, hL1, hL2⟩ ⟨M, hM1, hM2⟩
    exact ⟨lmul L M, fun g => by
      change a.1 g * b.1 g = _; rw [ev_lmul, hL1, hM1], by change a.2 * b.2 = _; rw [ev_lmul, hL2, hM2]⟩
  one_mem' := ⟨[1], fun g => by change (1 : C) = _; rw [ev_const, ι.map_one],
    by change (1 : B) = _; rw [ev_const, κ.map_one]⟩
  add_mem' := by
    rintro a b ⟨L, hL1, hL2⟩ ⟨M, hM1, hM2⟩
    exact ⟨ladd L M, fun g => by
      change a.1 g + b.1 g = _; rw [ev_ladd, hL1, hM1], by change a.2 + b.2 = _; rw [ev_ladd, hL2, hM2]⟩
  zero_mem' := ⟨[], fun _ => rfl, rfl⟩
  neg_mem' := by
    rintro a ⟨L, hL1, hL2⟩
    exact ⟨lneg L, fun g => by change -a.1 g = _; rw [ev_lneg, hL1], by change -a.2 = _; rw [ev_lneg, hL2]⟩

/-- The generic point `X = (ρ, t)`. -/
def gX : PS ι ρ κ t := ⟨(ρ, t), [0, 1], fun g => (ev_X ι (ρ g)).symm, (ev_X κ t).symm⟩

/-- A constant `c ∈ R`. -/
def gC (c : R) : PS ι ρ κ t := ⟨(fun _ => ι c, κ c), [c], fun g => (ev_const ι (ρ g) c).symm, (ev_const κ t c).symm⟩

/-- The projection to the `g`-th `C`-component (evaluation at `ρ g`). -/
def prC (g : ℕ) : PS ι ρ κ t →+* C :=
  ((Pi.evalRingHom (fun _ : ℕ => C) g).comp (RingHom.fst (ℕ → C) B)).comp (PS ι ρ κ t).subtype

/-- The projection to `B` (evaluation at `t`). -/
def prB : PS ι ρ κ t →+* B := ((RingHom.snd (ℕ → C) B)).comp (PS ι ρ κ t).subtype

theorem prC_gX (g : ℕ) : prC ι ρ κ t g (gX ι ρ κ t) = ρ g := rfl

theorem prB_gX : prB ι ρ κ t (gX ι ρ κ t) = t := rfl

theorem prC_gC (g : ℕ) (c : R) : prC ι ρ κ t g (gC ι ρ κ t c) = ι c := rfl

theorem prB_gC (c : R) : prB ι ρ κ t (gC ι ρ κ t c) = κ c := rfl

/-- **Transport in the polynomial subring.** If `F` has the roots `ρ 0, …, ρ m` (pairwise apart) in `C`,
`ι` has trivial kernel, `t` is a root of `F` in `B` and `κ lc` is cancellable in `B`, then every element of
`PS` whose components at `ρ 0, …, ρ m` vanish has `B`-component `0`. -/
theorem transport_PS (hι : ∀ a, ι a = 0 → a = 0) (f : ℕ → R) (lc : R) (m : ℕ)
    (hap : ∀ j k, j < m + 1 → k < m + 1 → j ≠ k → ∃ u, (ρ j - ρ k) * u = 1)
    (hroot : ∀ j, j < m + 1 → Fev ι f lc (m + 1) (ρ j) = 0)
    (ht : Fev κ f lc (m + 1) t = 0) (hlc : ∀ b : B, κ lc * b = 0 → b = 0)
    (E : PS ι ρ κ t) (hE : ∀ j, j < m + 1 → prC ι ρ κ t j E = 0) : prB ι ρ κ t E = 0 := by
  obtain ⟨⟨u, b⟩, L, hL1, hL2⟩ := E
  change b = 0
  change ∀ j, j < m + 1 → u j = 0 at hE
  have h := transport ι hι κ f lc m ρ hap hroot L (fun j hj => by rw [← hL1 j]; exact hE j hj) t ht
  rw [← hL2] at h
  have hpow : ∀ k : ℕ, ∀ b : B, κ lc ^ k * b = 0 → b = 0 := by
    intro k
    induction k with
    | zero => intro b hb; rwa [pow_zero, one_mul] at hb
    | succ k ih => intro b hb; exact ih b (hlc _ (by rw [pow_succ] at hb; linear_combination hb))
  exact hpow _ b h

end transport

end TDLean.TorsorAlg

/-! ## Axiom guards -/

/-- info: 'TDLean.TorsorAlg.ev_lmul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TorsorAlg.ev_lmul

/-- info: 'TDLean.TorsorAlg.vev_red' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TorsorAlg.vev_red

/-- info: 'TDLean.TorsorAlg.lagrange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TorsorAlg.lagrange

/-- info: 'TDLean.TorsorAlg.transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TorsorAlg.transport

/-- info: 'TDLean.TorsorAlg.transport_PS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TorsorAlg.transport_PS
