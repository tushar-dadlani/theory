/-
  TDLean.Constructive.CxTraceZeta -- **the Ihara zeta from closed non-backtracking walks, certified by a trace
  recursion** (Move 9; W849).

  For a square integer matrix given by successor lists `S` (row `i` of `B` has a `1` in each column of `S[i]`, with
  multiplicity), `N_m = tr(Bᵐ)` (`tzN`). For the non-backtracking edge matrix of a graph, `N_m` is the number of closed
  non-backtracking tailless walks of length `m`, and the Ihara zeta is `Z(u) = exp(Σ_{m≥1} N_m uᵐ/m)` (equivalently
  the Euler product over prime cycles). A polynomial `P = Σ c_k uᵏ` with `c₀ = 1` is `1/Z` iff `−uP′ = P · Σ N_m uᵐ`,
  i.e. the **Newton identities** `Σ_{k<m} c_k N_{m−k} + m c_m = 0` for every `m ≥ 1`.

  **`tz_newton`**: if the Bool certificate `tzChk S c` passes, the Newton identities hold for **all** `m ≥ 1`. The
  certificate runs the Horner/Faddeev–LeVerrier recursion `H₀ = c₀I`, `H_{m+1} = B·H_m + c_{m+1}I` and checks
  `tr H_m = (D − m) c_m` for `1 ≤ m ≤ D` and `H_D = 0` (`D` the size, `deg P ≤ D`). The proof: entrywise
  `H_m = Σ_{k≤m} c_k B^{m−k}` (`tz_H_ent`), so `tr H_m = Σ_{k≤m} c_k N_{m−k}`; past `D` the recursion stays at `0`.

  No determinant is needed: this replaces Hashimoto's `det(I − uB)` by the walk counts themselves. The kernel cost is
  `D` sparse matrix products. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIharaQCert

namespace TDLean.Constructive

namespace Cx

/-! ## Lists, sums -/

/-- `l[n]` with default. -/
def tzGet {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, n + 1 => tzGet d l n

/-- `Σ_{k<n} f k`. -/
def tzS (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => tzS f n + f n

/-- `Σ_{x ∈ l} f x`. -/
def tzL (f : Nat → Int) : List Nat → Int
  | [] => 0
  | x :: l => f x + tzL f l

theorem tzS_congr {f g : Nat → Int} : ∀ {n : Nat}, (∀ k, k < n → f k = g k) → tzS f n = tzS g n
  | 0, _ => rfl
  | n + 1, h => by
    show tzS f n + f n = tzS g n + g n
    rw [tzS_congr fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)]

theorem tzL_congr {f g : Nat → Int} (h : ∀ x, f x = g x) : ∀ l, tzL f l = tzL g l
  | [] => rfl
  | x :: l => by show f x + tzL f l = g x + tzL g l; rw [h x, tzL_congr h l]

theorem tzL_zero : ∀ l, tzL (fun _ => 0) l = 0
  | [] => rfl
  | _ :: l => by show 0 + tzL (fun _ => 0) l = 0; rw [tzL_zero l]; rfl

theorem tzS_zero : ∀ n, tzS (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by show tzS (fun _ => 0) n + 0 = 0; rw [tzS_zero n]; rfl

theorem tzL_swap (F : Nat → Nat → Int) (l : List Nat) : ∀ n,
    tzL (fun x => tzS (fun k => F x k) n) l = tzS (fun k => tzL (fun x => F x k) l) n
  | 0 => tzL_zero l
  | n + 1 => by
    show tzL (fun x => tzS (fun k => F x k) n + F x n) l = tzS (fun k => tzL (fun x => F x k) l) n + tzL (fun x => F x n) l
    rw [← tzL_swap F l n]
    clear tzL_swap
    induction l with
    | nil => rfl
    | cons x l ih => show _ + _ = (_ + _) + (_ + _); rw [ih]; dsimp only; iring

theorem tzS_swap (F : Nat → Nat → Int) (m : Nat) : ∀ n,
    tzS (fun x => tzS (fun k => F x k) n) m = tzS (fun k => tzS (fun x => F x k) m) n
  | 0 => tzS_zero m
  | n + 1 => by
    show tzS (fun x => tzS (fun k => F x k) n + F x n) m = tzS (fun k => tzS (fun x => F x k) m) n + tzS (fun x => F x n) m
    rw [← tzS_swap F m n]
    clear tzS_swap
    induction m with
    | zero => rfl
    | succ m ih => show (_ + _) = (_ + _) + (_ + _); rw [ih]; dsimp only; iring

theorem tzL_mul (c : Int) (f : Nat → Int) : ∀ l, tzL (fun x => c * f x) l = c * tzL f l
  | [] => by show (0 : Int) = c * 0; rw [Int.mul_zero]
  | x :: l => by show c * f x + tzL (fun x => c * f x) l = c * (f x + tzL f l); rw [tzL_mul c f l, Int.mul_add]

theorem tzS_mul (c : Int) (f : Nat → Int) : ∀ n, tzS (fun x => c * f x) n = tzS f n * c
  | 0 => by show (0 : Int) = 0 * c; rw [Int.zero_mul]
  | n + 1 => by show tzS (fun x => c * f x) n + c * f n = (tzS f n + f n) * c; rw [tzS_mul c f n]; iring

/-! ## Vectors and matrices -/

/-- Vector sum of a list of rows. -/
def tzVsum : List (List Int) → List Int
  | [] => []
  | v :: vs => zpAdd v (tzVsum vs)

/-- `B·X` for `B` given by successor lists. -/
def tzMulB (S : List (List Nat)) (X : List (List Int)) : List (List Int) :=
  S.map fun ks => tzVsum (ks.map fun k => tzGet [] X k)

/-- `c·eᵢ`. -/
def tzUnitC (c : Int) : Nat → List Int
  | 0 => [c]
  | i + 1 => 0 :: tzUnitC c i

/-- Rows `f i, f (i+1), …, f (i+n−1)`. -/
def tzGen (f : Nat → List Int) : Nat → Nat → List (List Int)
  | _, 0 => []
  | i, n + 1 => f i :: tzGen f (i + 1) n

/-- `X + cI` (size `D`). -/
def tzAddD (X : List (List Int)) (c : Int) (D : Nat) : List (List Int) :=
  tzGen (fun i => zpAdd (tzGet [] X i) (tzUnitC c i)) 0 D

/-- The entry `X i j`. -/
def tzEnt (X : List (List Int)) (i j : Nat) : Int := tzGet 0 (tzGet [] X i) j

/-- Powers `Bᵐ`. -/
def tzPw (S : List (List Nat)) : Nat → List (List Int)
  | 0 => tzAddD [] 1 S.length
  | m + 1 => tzMulB S (tzPw S m)

/-- The trace over the first `D` rows. -/
def tzTr (D : Nat) (X : List (List Int)) : Int := tzS (fun i => tzEnt X i i) D

/-- **The walk counts** `N_m = tr(Bᵐ)`. -/
def tzN (S : List (List Nat)) (m : Nat) : Int := tzTr S.length (tzPw S m)

/-- The Horner / Faddeev–LeVerrier matrices `H_m = Σ_{k≤m} c_k B^{m−k}`. -/
def tzH (S : List (List Nat)) (c : List Int) : Nat → List (List Int)
  | 0 => tzAddD [] (tzGet 0 c 0) S.length
  | m + 1 => tzAddD (tzMulB S (tzH S c m)) (tzGet 0 c (m + 1)) S.length

theorem zpAdd_get : ∀ (p q : List Int) (j : Nat), tzGet 0 (zpAdd p q) j = tzGet 0 p j + tzGet 0 q j
  | [], q, j => by show tzGet 0 q j = 0 + tzGet 0 q j; rw [Int.zero_add]
  | a :: p, [], j => by show tzGet 0 (a :: p) j = tzGet 0 (a :: p) j + 0; rw [Int.add_zero]
  | a :: p, b :: q, 0 => rfl
  | a :: p, b :: q, j + 1 => zpAdd_get p q j

theorem tzVsum_get (g : Nat → List Int) (j : Nat) : ∀ ks : List Nat,
    tzGet 0 (tzVsum (ks.map g)) j = tzL (fun l => tzGet 0 (g l) j) ks
  | [] => by show tzGet 0 [] j = 0; cases j <;> rfl
  | k :: ks => by
    show tzGet 0 (zpAdd (g k) (tzVsum (ks.map g))) j = _
    rw [zpAdd_get, tzVsum_get g j ks]; rfl

theorem tzGet_map_nil {β : Type} (F : β → List Int) (hF : ∀ d, F d = [] → True) (d0 : β) (h0 : F d0 = []) :
    ∀ (L : List β) (i : Nat), tzGet [] (L.map F) i = F (tzGet d0 L i)
  | [], i => by show tzGet [] [] i = F d0; rw [h0]; cases i <;> rfl
  | a :: L, 0 => rfl
  | a :: L, i + 1 => tzGet_map_nil F hF d0 h0 L i

theorem tz_ent_mulB (S : List (List Nat)) (X : List (List Int)) (i j : Nat) :
    tzEnt (tzMulB S X) i j = tzL (fun l => tzEnt X l j) (tzGet [] S i) := by
  unfold tzEnt tzMulB
  rw [tzGet_map_nil (fun ks : List Nat => tzVsum (ks.map fun k => tzGet [] X k)) (fun _ _ => trivial) [] rfl S i]
  exact tzVsum_get _ j _

theorem tzUnitC_get (c : Int) : ∀ i j : Nat, tzGet 0 (tzUnitC c i) j = if i = j then c else 0
  | 0, 0 => rfl
  | 0, j + 1 => by show tzGet 0 [] j = _; cases j <;> rfl
  | i + 1, 0 => rfl
  | i + 1, j + 1 => by
    show tzGet 0 (tzUnitC c i) j = _
    rw [tzUnitC_get c i j]
    by_cases h : i = j
    · rw [if_pos h, if_pos (congrArg (· + 1) h)]
    · rw [if_neg h, if_neg fun e => h (Nat.succ.inj e)]

theorem tzGen_get (f : Nat → List Int) : ∀ (n i k : Nat), tzGet [] (tzGen f i n) k = if k < n then f (i + k) else []
  | 0, i, k => by show tzGet [] [] k = _; rw [if_neg (Nat.not_lt_zero k)]; cases k <;> rfl
  | n + 1, i, 0 => by show f i = _; rw [if_pos (Nat.zero_lt_succ n)]; rfl
  | n + 1, i, k + 1 => by
    show tzGet [] (tzGen f (i + 1) n) k = _
    rw [tzGen_get f n (i + 1) k]
    by_cases h : k < n
    · rw [if_pos h, if_pos (Nat.succ_lt_succ h), Nat.add_right_comm, Nat.add_assoc]
    · rw [if_neg h, if_neg fun e => h (Nat.lt_of_succ_lt_succ e)]

theorem tz_ent_addD (X : List (List Int)) (c : Int) (D i j : Nat) :
    tzEnt (tzAddD X c D) i j = if i < D then tzEnt X i j + (if i = j then c else 0) else 0 := by
  unfold tzEnt tzAddD
  rw [tzGen_get]
  by_cases h : i < D
  · rw [if_pos h, if_pos h, Nat.zero_add, zpAdd_get, tzUnitC_get]
  · rw [if_neg h, if_neg h]; cases j <;> rfl

theorem tzGet_nil_rows : ∀ i j : Nat, tzEnt [] i j = 0 := by
  intro i j; unfold tzEnt; cases i <;> (show tzGet 0 [] j = 0; cases j <;> rfl)

theorem tzGet_out (S : List (List Nat)) : ∀ i, S.length ≤ i → tzGet [] S i = []
  | i, h => by
    induction S generalizing i with
    | nil => cases i <;> rfl
    | cons a S ih =>
      cases i with
      | zero => exact absurd h (Nat.not_succ_le_zero _)
      | succ i => exact ih i (Nat.le_of_succ_le_succ h)

/-! ## The entrywise formula -/

theorem tz_ent_pw0 (S : List (List Nat)) (i j : Nat) :
    tzEnt (tzPw S 0) i j = if i < S.length then (if i = j then 1 else 0) else 0 := by
  show tzEnt (tzAddD [] 1 S.length) i j = _
  rw [tz_ent_addD, tzGet_nil_rows, Int.zero_add]

/-- **`H_m = Σ_{k≤m} c_k B^{m−k}`, entrywise.** -/
theorem tz_H_ent (S : List (List Nat)) (c : List Int) : ∀ (m i j : Nat),
    tzEnt (tzH S c m) i j = tzS (fun k => tzGet 0 c k * tzEnt (tzPw S (m - k)) i j) (m + 1)
  | 0, i, j => by
    show tzEnt (tzAddD [] (tzGet 0 c 0) S.length) i j = 0 + tzGet 0 c 0 * tzEnt (tzPw S 0) i j
    rw [tz_ent_addD, tz_ent_pw0, tzGet_nil_rows, Int.zero_add, Int.zero_add]
    by_cases h : i < S.length
    · rw [if_pos h, if_pos h]
      by_cases h2 : i = j
      · rw [if_pos h2, if_pos h2, Int.mul_one]
      · rw [if_neg h2, if_neg h2, Int.mul_zero]
    · rw [if_neg h, if_neg h, Int.mul_zero]
  | m + 1, i, j => by
    show tzEnt (tzAddD (tzMulB S (tzH S c m)) (tzGet 0 c (m + 1)) S.length) i j = _
    rw [tz_ent_addD, tz_ent_mulB]
    have hstep : tzS (fun k => tzGet 0 c k * tzEnt (tzPw S (m + 1 - k)) i j) (m + 1) =
        tzL (fun l => tzEnt (tzH S c m) l j) (tzGet [] S i) := by
      rw [tzL_congr (fun l => tz_H_ent S c m l j), tzL_swap]
      refine tzS_congr fun k hk => ?_
      rw [Nat.succ_sub (Nat.le_of_lt_succ hk)]
      show _ = tzL (fun x => tzGet 0 c k * tzEnt (tzPw S (m - k)) x j) (tzGet [] S i)
      rw [tzL_mul]
      show _ = tzGet 0 c k * tzL (fun x => tzEnt (tzPw S (m - k)) x j) (tzGet [] S i)
      show tzGet 0 c k * tzEnt (tzMulB S (tzPw S (m - k))) i j = _
      rw [tz_ent_mulB]
    show _ = tzS (fun k => tzGet 0 c k * tzEnt (tzPw S (m + 1 - k)) i j) (m + 1) +
      tzGet 0 c (m + 1) * tzEnt (tzPw S (m + 1 - (m + 1))) i j
    rw [hstep, Nat.sub_self, tz_ent_pw0]
    by_cases h : i < S.length
    · rw [if_pos h, if_pos h]
      by_cases h2 : i = j
      · rw [if_pos h2, if_pos h2, Int.mul_one]
      · rw [if_neg h2, if_neg h2, Int.mul_zero]
    · rw [if_neg h, if_neg h, Int.mul_zero, tzGet_out S i (Nat.le_of_not_lt h)]; rfl

/-- `tr H_m = Σ_{k≤m} c_k N_{m−k}`. -/
theorem tz_H_tr (S : List (List Nat)) (c : List Int) (m : Nat) :
    tzTr S.length (tzH S c m) = tzS (fun k => tzGet 0 c k * tzN S (m - k)) (m + 1) := by
  unfold tzTr
  rw [tzS_congr fun i _ => tz_H_ent S c m i i, tzS_swap]
  refine tzS_congr fun k _ => ?_
  show tzS (fun x => tzGet 0 c k * tzEnt (tzPw S (m - k)) x x) S.length = tzGet 0 c k * tzS _ S.length
  rw [tzS_mul, Int.mul_comm]

theorem tz_N0 (S : List (List Nat)) : tzN S 0 = S.length := by
  unfold tzN tzTr
  rw [tzS_congr (g := fun _ => 1) fun i hi => by rw [tz_ent_pw0, if_pos hi, if_pos rfl]]
  generalize S.length = n
  induction n with
  | zero => rfl
  | succ n ih => show tzS (fun _ => 1) n + 1 = _; rw [ih]; rfl

/-! ## The certificate -/

/-- All entries zero. -/
def tzAllZero (X : List (List Int)) : Bool := X.all fun r => r.all fun a => a == 0

theorem tzAllZero_ent {X : List (List Int)} (h : tzAllZero X = true) (i j : Nat) : tzEnt X i j = 0 := by
  unfold tzAllZero at h
  unfold tzEnt
  induction X generalizing i with
  | nil => cases i <;> (show tzGet 0 [] j = 0; cases j <;> rfl)
  | cons r X ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases i with
    | succ i => exact ih h.2 i
    | zero =>
      show tzGet 0 r j = 0
      have hr := h.1
      clear ih h
      induction r generalizing j with
      | nil => cases j <;> rfl
      | cons a r ihr =>
        simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hr
        cases j with
        | zero => exact hr.1
        | succ j => exact ihr j hr.2

/-- The loop: from `H_m`, check `tr H_{m+1} = (D − m − 1) c_{m+1}`, …, and `H_{m+f} = 0`. -/
def tzLoop (S : List (List Nat)) (c : List Int) : Nat → Nat → List (List Int) → Bool
  | 0, _, H => tzAllZero H
  | f + 1, m, H =>
    (tzTr S.length (tzAddD (tzMulB S H) (tzGet 0 c (m + 1)) S.length) ==
        ((S.length - (m + 1) : Nat) : Int) * tzGet 0 c (m + 1)) &&
      tzLoop S c f (m + 1) (tzAddD (tzMulB S H) (tzGet 0 c (m + 1)) S.length)

/-- **The certificate**: `c₀ = 1`, `deg ≤ D`, and the trace recursion. -/
def tzChk (S : List (List Nat)) (c : List Int) : Bool :=
  (tzGet 0 c 0 == 1) && Nat.ble c.length (S.length + 1) && tzLoop S c S.length 0 (tzH S c 0)

theorem tzLoop_sound (S : List (List Nat)) (c : List Int) : ∀ (f m : Nat), tzLoop S c f m (tzH S c m) = true →
    (∀ k, m < k → k ≤ m + f → tzTr S.length (tzH S c k) = ((S.length - k : Nat) : Int) * tzGet 0 c k) ∧
      tzAllZero (tzH S c (m + f)) = true
  | 0, m, h => ⟨fun k h1 h2 => absurd h2 (Nat.not_le_of_lt h1), h⟩
  | f + 1, m, h => by
    simp only [tzLoop, Bool.and_eq_true, beq_iff_eq] at h
    have ih := tzLoop_sound S c f (m + 1) h.2
    refine ⟨fun k h1 h2 => ?_, by rw [Nat.add_succ, ← Nat.succ_add]; exact ih.2⟩
    by_cases hk : k = m + 1
    · subst hk; exact h.1
    · exact ih.1 k (Nat.lt_of_le_of_ne h1 (Ne.symm hk)) (by rw [Nat.add_right_comm]; exact h2)

theorem tzGet_len {c : List Int} : ∀ k, c.length ≤ k → tzGet 0 c k = 0 := by
  induction c with
  | nil => intro k _; cases k <;> rfl
  | cons a c ih =>
    intro k h
    cases k with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ k => exact ih k (Nat.le_of_succ_le_succ h)

/-- **Newton identities for all `m ≥ 1`**: `Σ_{k<m} c_k N_{m−k} + m c_m = 0`, i.e. `−uP′(u) = P(u) Σ N_m uᵐ`, i.e.
  `P = 1/Z` with `Z(u) = exp(Σ N_m uᵐ/m)`. -/
theorem tz_newton_of {S : List (List Nat)} {c : List Int} (hlen : c.length ≤ S.length + 1)
    (hs : (∀ k, 0 < k → k ≤ 0 + S.length → tzTr S.length (tzH S c k) = ((S.length - k : Nat) : Int) * tzGet 0 c k) ∧
      tzAllZero (tzH S c (0 + S.length)) = true) (m : Nat) (hm : 1 ≤ m) :
    tzS (fun k => tzGet 0 c k * tzN S (m - k)) m + (m : Int) * tzGet 0 c m = 0 := by
  have htr := tz_H_tr S c m
  have hsplit : tzS (fun k => tzGet 0 c k * tzN S (m - k)) (m + 1) =
      tzS (fun k => tzGet 0 c k * tzN S (m - k)) m + tzGet 0 c m * S.length := by
    show _ + tzGet 0 c m * tzN S (m - m) = _; rw [Nat.sub_self, tz_N0]
  by_cases hD : m ≤ S.length
  · have hc := hs.1 m hm (by rw [Nat.zero_add]; exact hD)
    rw [htr, hsplit, Int.ofNat_sub hD] at hc
    have e : tzS (fun k => tzGet 0 c k * tzN S (m - k)) m + (m : Int) * tzGet 0 c m =
        (tzS (fun k => tzGet 0 c k * tzN S (m - k)) m + tzGet 0 c m * S.length) -
          ((S.length : Int) - m) * tzGet 0 c m := by iring
    rw [e, hc, Int.sub_self]
  · have hz : ∀ n, tzAllZero (tzH S c (S.length + n)) = true ∨ True := fun _ => Or.inr trivial
    clear hz
    have hzero : ∀ n i j, tzEnt (tzH S c (S.length + n)) i j = 0 := by
      intro n
      induction n with
      | zero => exact tzAllZero_ent (by rw [Nat.add_zero]; have := hs.2; rw [Nat.zero_add] at this; exact this)
      | succ n ih =>
        intro i j
        show tzEnt (tzAddD (tzMulB S (tzH S c (S.length + n))) (tzGet 0 c (S.length + n + 1)) S.length) i j = 0
        rw [tz_ent_addD, tz_ent_mulB, tzL_congr (fun l => ih l j), tzL_zero,
          tzGet_len _ (by rw [Nat.add_assoc]; exact Nat.le_trans hlen (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) _))]
        by_cases h1 : i < S.length
        · rw [if_pos h1]; by_cases h2 : i = j
          · rw [if_pos h2]; rfl
          · rw [if_neg h2]; rfl
        · rw [if_neg h1]
    have hgt : S.length < m := Nat.lt_of_not_le hD
    obtain ⟨n, rfl⟩ : ∃ n, m = S.length + n := ⟨m - S.length, (Nat.add_sub_cancel' (Nat.le_of_lt hgt)).symm⟩
    have h0 : tzTr S.length (tzH S c (S.length + n)) = 0 := by
      unfold tzTr; rw [tzS_congr (g := fun _ => 0) fun i _ => hzero n i i, tzS_zero]
    have hcm : tzGet 0 c (S.length + n) = 0 := tzGet_len _ (Nat.le_trans hlen hgt)
    rw [htr, hsplit, hcm, Int.zero_mul, Int.add_zero] at h0
    rw [hcm, Int.mul_zero, Int.add_zero, h0]

theorem tz_newton {S : List (List Nat)} {c : List Int} (h : tzChk S c = true) (m : Nat) (hm : 1 ≤ m) :
    tzS (fun k => tzGet 0 c k * tzN S (m - k)) m + (m : Int) * tzGet 0 c m = 0 := by
  simp only [tzChk, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  exact tz_newton_of h.1.2 (tzLoop_sound S c S.length 0 h.2) m hm

/-! ## Checkpointed runs (for large graphs) -/

/-- `f` steps from `H` (`= H_m`), checking traces, ending at the literal `L`. -/
def tzSeg (S : List (List Nat)) (c : List Int) : Nat → Nat → List (List Int) → List (List Int) → Bool
  | 0, _, H, L => H == L
  | f + 1, m, H, L =>
    (tzTr S.length (tzAddD (tzMulB S H) (tzGet 0 c (m + 1)) S.length) ==
        ((S.length - (m + 1) : Nat) : Int) * tzGet 0 c (m + 1)) &&
      tzSeg S c f (m + 1) (tzAddD (tzMulB S H) (tzGet 0 c (m + 1)) S.length) L

theorem tzSeg_sound (S : List (List Nat)) (c : List Int) (L : List (List Int)) : ∀ (f m : Nat),
    tzSeg S c f m (tzH S c m) L = true →
      (∀ k, m < k → k ≤ m + f → tzTr S.length (tzH S c k) = ((S.length - k : Nat) : Int) * tzGet 0 c k) ∧
        tzH S c (m + f) = L
  | 0, m, h => ⟨fun k h1 h2 => absurd h2 (Nat.not_le_of_lt h1), by simpa [tzSeg] using h⟩
  | f + 1, m, h => by
    simp only [tzSeg, Bool.and_eq_true, beq_iff_eq] at h
    have ih := tzSeg_sound S c L f (m + 1) h.2
    refine ⟨fun k h1 h2 => ?_, by rw [Nat.add_succ, ← Nat.succ_add]; exact ih.2⟩
    by_cases hk : k = m + 1
    · subst hk; exact h.1
    · exact ih.1 k (Nat.lt_of_le_of_ne h1 (Ne.symm hk)) (by rw [Nat.add_right_comm]; exact h2)

/-- Gluing two runs. -/
theorem tzRun_glue {S : List (List Nat)} {c : List Int} {a b : Nat}
    (h1 : ∀ k, 0 < k → k ≤ a → tzTr S.length (tzH S c k) = ((S.length - k : Nat) : Int) * tzGet 0 c k)
    (h2 : ∀ k, a < k → k ≤ a + b → tzTr S.length (tzH S c k) = ((S.length - k : Nat) : Int) * tzGet 0 c k) :
    ∀ k, 0 < k → k ≤ a + b → tzTr S.length (tzH S c k) = ((S.length - k : Nat) : Int) * tzGet 0 c k := by
  intro k hk hkb
  by_cases ha : k ≤ a
  · exact h1 k hk ha
  · exact h2 k (Nat.lt_of_not_le ha) hkb

end Cx

end TDLean.Constructive
