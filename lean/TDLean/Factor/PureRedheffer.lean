/-
  TDLean.Factor.PureRedheffer -- **the Redheffer determinant is the Mertens function, with no axioms
  at all** (no `Classical.choice`, no `propext`, no `Quot.sound`; no `Int`).

  The Redheffer matrix `R_N` is the `N × N` matrix of zeros and ones with `R(i, j) = 1` exactly when
  `j = 1` or `i ∣ j`.  Redheffer (1977): `det R_N = M(N) = Σ_{n ≤ N} μ(n)`.

  * signed numbers are pairs `(plus, minus)` as in `PureMobius`; `zeq p q` is equality of the
    differences, `p.1 + q.2 = q.1 + p.2`;
  * `detN n A`: the determinant of the leading `n × n` block of `A : Nat → Nat → Nat`, by cofactor
    expansion along the last row, valued in signed pairs.  `detN_two`: it is `ad − bc` for `n = 2`;
  * `Rmat`: the Redheffer matrix (0-indexed, one infinite matrix whose leading blocks are the `R_N`);
    `Hmat`: `R` without its first column (rows `1..k`, columns `2..k+1`);
    `Gmat k N`: rows `1..k`, columns `2..k` and `N`;
  * `detG`: `det G(k, N) = (−1)^{k−1} Σ_{d ≤ k, d ∣ N} μ(d)`;
    `detH`: `det H_k = (−1)^k μ(k+1)` (Möbius inversion `Σ_{d ∣ n} μ(d) = 0` enters here);
  * `redheffer_det`: **`det R_N = M(N)`** for every `N ≥ 1`, as
    `(detN N Rmat).1 + (mertens N).2 = (mertens N).1 + (detN N Rmat).2`;
  * `detR_four`, `detR_seven`: small cases evaluated by the kernel.

  No general theory of determinants is used: the three families `R`, `H`, `G` are closed under the
  minors that the last-row expansions need.

  What this is and is not: a classical identity (Redheffer 1977) restated on the axiom-free
  definitions.  The Riemann hypothesis is equivalent to `det R_N = O(N^{1/2+ε})`; nothing here
  bounds the determinant.

  Guards in `TDLean/Audit/FactorWave20.lean`: every declaration here "does not depend on any axioms".
-/
import TDLean.Factor.PureMertens

namespace TDLean.Factor.Pure

open TDLean.Factor.EuclidLoop

/-! ### Signed pairs up to cancellation -/

/-- Negation of a signed pair: swap the plus and the minus part. -/
def pneg (p : Nat × Nat) : Nat × Nat := (p.2, p.1)

theorem pneg_pneg (p : Nat × Nat) : pneg (pneg p) = p := rfl

/-- Two signed pairs denote the same integer. -/
def zeq (p q : Nat × Nat) : Prop := p.1 + q.2 = q.1 + p.2

theorem zeq_refl (p : Nat × Nat) : zeq p p := rfl

theorem zeq_symm {p q : Nat × Nat} (h : zeq p q) : zeq q p := Eq.symm h

private theorem aaac (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c d, ← Nat.add_assoc]

theorem zeq_trans {p q r : Nat × Nat} (h1 : zeq p q) (h2 : zeq q r) : zeq p r := by
  have h1' : p.1 + q.2 = q.1 + p.2 := h1
  have h2' : q.1 + r.2 = r.1 + q.2 := h2
  show p.1 + r.2 = r.1 + p.2
  apply add_left_cancel' (a := q.1 + q.2)
  calc q.1 + q.2 + (p.1 + r.2) = p.1 + q.2 + (q.1 + r.2) := by
        rw [aaac q.1 q.2 p.1 r.2, aaac p.1 q.2 q.1 r.2, Nat.add_comm q.1 p.1]
    _ = q.1 + p.2 + (r.1 + q.2) := by rw [h1', h2']
    _ = q.1 + q.2 + (r.1 + p.2) := by
        rw [aaac q.1 p.2 r.1 q.2, aaac q.1 q.2 r.1 p.2, Nat.add_comm p.2 q.2]

theorem zeq_padd {p p' q q' : Nat × Nat} (h1 : zeq p p') (h2 : zeq q q') :
    zeq (padd p q) (padd p' q') := by
  have h1' : p.1 + p'.2 = p'.1 + p.2 := h1
  have h2' : q.1 + q'.2 = q'.1 + q.2 := h2
  show p.1 + q.1 + (p'.2 + q'.2) = p'.1 + q'.1 + (p.2 + q.2)
  rw [aaac p.1 q.1 p'.2 q'.2, aaac p'.1 q'.1 p.2 q.2, h1', h2']

theorem zeq_pneg {p q : Nat × Nat} (h : zeq p q) : zeq (pneg p) (pneg q) := by
  have h' : p.1 + q.2 = q.1 + p.2 := h
  show p.2 + q.1 = q.2 + p.1
  rw [Nat.add_comm p.2 q.1, Nat.add_comm q.2 p.1]
  exact h'.symm

theorem zeq_nsmul (k : Nat) {p q : Nat × Nat} (h : zeq p q) : zeq (nsmul k p) (nsmul k q) := by
  have h' : p.1 + q.2 = q.1 + p.2 := h
  show k * p.1 + k * q.2 = k * q.1 + k * p.2
  rw [← Nat.mul_add, ← Nat.mul_add, h']

/-! ### The sign `(−1)^t` -/

/-- `sg t p = (−1)^t · p`. -/
def sg : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | t + 1, p => pneg (sg t p)

theorem sg_pneg : ∀ (t : Nat) (p : Nat × Nat), sg t (pneg p) = pneg (sg t p)
  | 0, _ => rfl
  | t + 1, p => congrArg pneg (sg_pneg t p)

theorem sg_self : ∀ (t : Nat) (p : Nat × Nat), sg t (sg t p) = p
  | 0, _ => rfl
  | t + 1, p => by
    show pneg (sg t (pneg (sg t p))) = p
    rw [sg_pneg, sg_self t p, pneg_pneg]

theorem sg_add (a : Nat) : ∀ (b : Nat) (p : Nat × Nat), sg (a + b) p = sg b (sg a p)
  | 0, _ => rfl
  | b + 1, p => congrArg pneg (sg_add a b p)

theorem sg_double (t : Nat) (p : Nat × Nat) : sg (t + t) p = p := by
  rw [sg_add, sg_self]

theorem sg_odd (m : Nat) (p : Nat × Nat) : sg (m + 1 + m) p = pneg p := by
  rw [sg_add]
  show sg m (pneg (sg m p)) = pneg p
  rw [sg_pneg, sg_self]

theorem sg_padd : ∀ (t : Nat) (p q : Nat × Nat), sg t (padd p q) = padd (sg t p) (sg t q)
  | 0, _, _ => rfl
  | t + 1, p, q => congrArg pneg (sg_padd t p q)

theorem sg_nsmul : ∀ (t k : Nat) (p : Nat × Nat), sg t (nsmul k p) = nsmul k (sg t p)
  | 0, _, _ => rfl
  | t + 1, k, p => congrArg pneg (sg_nsmul t k p)

theorem sg_zero : ∀ t : Nat, sg t (0, 0) = (0, 0)
  | 0 => rfl
  | t + 1 => congrArg pneg (sg_zero t)

theorem zeq_sg {p q : Nat × Nat} (h : zeq p q) : ∀ t : Nat, zeq (sg t p) (sg t q)
  | 0 => h
  | t + 1 => zeq_pneg (zeq_sg h t)

/-! ### Sums over `j < m` -/

/-- `Σ_{j < m} f(j)`. -/
def csum (f : Nat → Nat × Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | m + 1 => padd (csum f m) (f m)

theorem csum_congr {f g : Nat → Nat × Nat} :
    ∀ m, (∀ j, j < m → f j = g j) → csum f m = csum g m
  | 0, _ => rfl
  | m + 1, h => by
    show padd (csum f m) (f m) = padd (csum g m) (g m)
    rw [csum_congr m (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

theorem csum_zero {f : Nat → Nat × Nat} :
    ∀ m, (∀ j, j < m → f j = (0, 0)) → csum f m = (0, 0)
  | 0, _ => rfl
  | m + 1, h => by
    show padd (csum f m) (f m) = (0, 0)
    rw [csum_zero m (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]
    rfl

/-- A sum whose terms vanish after the first. -/
theorem csum_first {f : Nat → Nat × Nat} :
    ∀ m, (∀ j, j < m → f (j + 1) = (0, 0)) → csum f (m + 1) = f 0
  | 0, _ => zero_padd (f 0)
  | m + 1, h => by
    show padd (csum f (m + 1)) (f (m + 1)) = f 0
    rw [csum_first m (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]
    rfl

/-! ### The determinant by expansion along the last row -/

/-- The column index map that skips column `j`. -/
def skip : Nat → Nat → Nat
  | 0, c => c + 1
  | _ + 1, 0 => 0
  | j + 1, c + 1 => skip j c + 1

theorem skip_le : ∀ j c : Nat, skip j c ≤ c + 1
  | 0, _ => Nat.le_refl _
  | _ + 1, 0 => Nat.zero_le _
  | j + 1, c + 1 => Nat.succ_le_succ (skip_le j c)

theorem skip_lt : ∀ j c : Nat, c < j → skip j c = c
  | 0, c, h => absurd h (Nat.not_lt_zero c)
  | _ + 1, 0, _ => rfl
  | j + 1, c + 1, h => congrArg (· + 1) (skip_lt j c (Nat.lt_of_succ_lt_succ h))

theorem skip_ge : ∀ j c : Nat, j ≤ c → skip j c = c + 1
  | 0, _, _ => rfl
  | j + 1, 0, h => absurd h (Nat.not_succ_le_zero j)
  | j + 1, c + 1, h => congrArg (· + 1) (skip_ge j c (Nat.le_of_succ_le_succ h))

/-- Delete column `j`. -/
def del (j : Nat) (A : Nat → Nat → Nat) : Nat → Nat → Nat := fun r c => A r (skip j c)

/-- The determinant of the leading `n × n` block of `A` (entries in `Nat`), as a signed pair:
cofactor expansion along the last row. -/
def detN : Nat → (Nat → Nat → Nat) → Nat × Nat
  | 0, _ => (1, 0)
  | n + 1, A => csum (fun j => sg (n + j) (nsmul (A n j) (detN n (del j A)))) (n + 1)

/-- The `j`-th term of the last-row expansion of the `(n+1) × (n+1)` determinant. -/
def detRow (n : Nat) (A : Nat → Nat → Nat) (j : Nat) : Nat × Nat :=
  sg (n + j) (nsmul (A n j) (detN n (del j A)))

theorem detN_succ (n : Nat) (A : Nat → Nat → Nat) :
    detN (n + 1) A = csum (detRow n A) (n + 1) := rfl

theorem detRow_zero {n : Nat} {A : Nat → Nat → Nat} {j : Nat} (h : A n j = 0) :
    detRow n A j = (0, 0) := by
  show sg (n + j) (nsmul (A n j) (detN n (del j A))) = (0, 0)
  rw [h, nsmul_zero, sg_zero]

theorem detRow_one {n : Nat} {A : Nat → Nat → Nat} {j : Nat} (h : A n j = 1) :
    detRow n A j = sg (n + j) (detN n (del j A)) := by
  show sg (n + j) (nsmul (A n j) (detN n (del j A))) = sg (n + j) (detN n (del j A))
  rw [h, nsmul_one]

/-- The determinant only reads the leading block. -/
theorem detN_congr : ∀ (n : Nat) {A B : Nat → Nat → Nat},
    (∀ r c, r < n → c < n → A r c = B r c) → detN n A = detN n B
  | 0, _, _, _ => rfl
  | n + 1, A, B, h => by
    show csum (detRow n A) (n + 1) = csum (detRow n B) (n + 1)
    refine csum_congr (n + 1) fun j hj => ?_
    show sg (n + j) (nsmul (A n j) (detN n (del j A))) =
      sg (n + j) (nsmul (B n j) (detN n (del j B)))
    rw [h n j (Nat.lt_succ_self n) hj,
      detN_congr n (A := del j A) (B := del j B) (fun r c hr hc =>
        h r (skip j c) (Nat.lt_succ_of_lt hr) (Nat.lt_succ_of_le (Nat.le_trans (skip_le j c) hc)))]

/-- Sanity: for `n = 2` this is `a d − b c`. -/
theorem detN_two (A : Nat → Nat → Nat) : detN 2 A = (A 1 1 * A 0 0, A 1 0 * A 0 1) := by
  show (0 + A 1 0 * (0 + A 0 1 * 0) + A 1 1 * (0 + A 0 0 * 1),
    0 + A 1 0 * (0 + A 0 1 * 1) + A 1 1 * (0 + A 0 0 * 0)) = (A 1 1 * A 0 0, A 1 0 * A 0 1)
  rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.mul_one, Nat.zero_add, Nat.zero_add,
    Nat.zero_add, Nat.zero_add, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]

/-! ### Divisibility indicators -/

theorem dvdInd_self (n : Nat) : dvdInd n n = 1 := ind_pos (decDvd n n) (dvd_refl' n)

theorem dvdInd_one (N : Nat) : dvdInd 1 N = 1 := ind_pos (decDvd 1 N) ⟨N, (Nat.one_mul N).symm⟩

theorem dvdInd_lt {a b : Nat} (hb : 0 < b) (h : b < a) : dvdInd a b = 0 :=
  ind_neg (decDvd a b) fun hd =>
    absurd (Nat.lt_of_lt_of_le h (le_of_dvd' hb hd)) (Nat.lt_irrefl b)

/-! ### The three families of matrices -/

/-- The Redheffer matrix, 0-indexed: entry `(r, c)` is `1` when `c = 0` or `r + 1 ∣ c + 1`.
Its leading `N × N` block is `R_N`. -/
def Rmat : Nat → Nat → Nat
  | _, 0 => 1
  | r, c + 1 => dvdInd (r + 1) (c + 2)

/-- The Redheffer matrix without its first column: rows `1..k`, columns `2..k+1`. -/
def Hmat (r c : Nat) : Nat := dvdInd (r + 1) (c + 2)

/-- Rows `1..k`, columns `2..k` followed by the column `N`. -/
def Gmat (k N r c : Nat) : Nat := if c + 1 < k then dvdInd (r + 1) (c + 2) else dvdInd (r + 1) N

theorem Gmat_lt {k N r c : Nat} (h : c + 1 < k) : Gmat k N r c = dvdInd (r + 1) (c + 2) :=
  if_pos h

theorem Gmat_ge {k N r c : Nat} (h : ¬ c + 1 < k) : Gmat k N r c = dvdInd (r + 1) N :=
  if_neg h

/-- `Σ_{d ≤ k, d ∣ N} μ(d)`. -/
def Ssum (k N : Nat) : Nat × Nat := rsum (fun d => nsmul (dvdInd d N) (val (muNat d))) k

/-- Möbius inversion in the form used here: `Σ_{d ≤ m+1, d ∣ m+2} μ(d) = −μ(m+2)`. -/
theorem Ssum_self (m : Nat) : zeq (Ssum (m + 1) (m + 2)) (pneg (val (muNat (m + 2)))) := by
  have h := mobius_inversion (n := m + 2) (Nat.le_add_left 2 m)
  rw [musum_divisors_range (Nat.le_add_left 1 (m + 1))] at h
  have h' : (Ssum (m + 1) (m + 2)).1 + (nsmul (dvdInd (m + 2) (m + 2)) (val (muNat (m + 2)))).1 =
      (Ssum (m + 1) (m + 2)).2 + (nsmul (dvdInd (m + 2) (m + 2)) (val (muNat (m + 2)))).2 := h
  rw [dvdInd_self, nsmul_one] at h'
  show (Ssum (m + 1) (m + 2)).1 + (val (muNat (m + 2))).1 =
    (val (muNat (m + 2))).2 + (Ssum (m + 1) (m + 2)).2
  rw [Nat.add_comm (val (muNat (m + 2))).2]
  exact h'

/-! ### The determinants of `G` and `H` -/

/-- Last-row expansion of `G`: the last row has ones only in the last two columns. -/
theorem detG_step (m N : Nat) :
    detN (m + 2) (Gmat (m + 2) N) =
      padd (pneg (detN (m + 1) (Gmat (m + 1) N)))
        (nsmul (dvdInd (m + 2) N) (detN (m + 1) Hmat)) := by
  have hz : csum (detRow (m + 1) (Gmat (m + 2) N)) m = (0, 0) :=
    csum_zero m fun j hj => detRow_zero
      ((Gmat_lt (Nat.succ_lt_succ (Nat.lt_succ_of_lt hj))).trans
        (dvdInd_lt (Nat.succ_pos _) (Nat.succ_lt_succ (Nat.succ_lt_succ hj))))
  have e1 : Gmat (m + 2) N (m + 1) m = 1 :=
    (Gmat_lt (Nat.lt_succ_self (m + 1))).trans (dvdInd_self (m + 2))
  have e2 : Gmat (m + 2) N (m + 1) (m + 1) = dvdInd (m + 2) N := Gmat_ge (Nat.lt_irrefl (m + 2))
  have d1 : detN (m + 1) (del m (Gmat (m + 2) N)) = detN (m + 1) (Gmat (m + 1) N) :=
    detN_congr (m + 1) fun r c _ hc => by
      show Gmat (m + 2) N r (skip m c) = Gmat (m + 1) N r c
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hc) with
      | inl h =>
        rw [h, skip_ge m m (Nat.le_refl m), Gmat_ge (Nat.lt_irrefl (m + 2)),
          Gmat_ge (Nat.lt_irrefl (m + 1))]
      | inr h =>
        rw [skip_lt m c h, Gmat_lt (Nat.succ_lt_succ (Nat.lt_succ_of_lt h)),
          Gmat_lt (Nat.succ_lt_succ h)]
  have d2 : detN (m + 1) (del (m + 1) (Gmat (m + 2) N)) = detN (m + 1) Hmat :=
    detN_congr (m + 1) fun r c _ hc => by
      show Gmat (m + 2) N r (skip (m + 1) c) = Hmat r c
      rw [skip_lt (m + 1) c hc]
      exact Gmat_lt (Nat.succ_lt_succ hc)
  have hm : detRow (m + 1) (Gmat (m + 2) N) m = pneg (detN (m + 1) (Gmat (m + 1) N)) := by
    rw [detRow_one e1, sg_odd, d1]
  have hl : detRow (m + 1) (Gmat (m + 2) N) (m + 1) =
      nsmul (dvdInd (m + 2) N) (detN (m + 1) Hmat) := by
    show sg (m + 1 + (m + 1))
      (nsmul (Gmat (m + 2) N (m + 1) (m + 1)) (detN (m + 1) (del (m + 1) (Gmat (m + 2) N)))) = _
    rw [sg_double, e2, d2]
  show padd (padd (csum (detRow (m + 1) (Gmat (m + 2) N)) m) (detRow (m + 1) (Gmat (m + 2) N) m))
    (detRow (m + 1) (Gmat (m + 2) N) (m + 1)) = _
  rw [hz, zero_padd, hm, hl]

theorem detG_zero (N : Nat) : zeq (detN 1 (Gmat 1 N)) (sg 0 (Ssum 1 N)) := by
  have g : Gmat 1 N 0 0 = 1 := (Gmat_ge (Nat.lt_irrefl 1)).trans (dvdInd_one N)
  have e1 : detN 1 (Gmat 1 N) = (1, 0) := by
    show padd (0, 0) (detRow 0 (Gmat 1 N) 0) = (1, 0)
    rw [detRow_one g]
    rfl
  have e2 : Ssum 1 N = (1, 0) := by
    show padd (0, 0) (nsmul (dvdInd 1 N) (val (muNat 1))) = (1, 0)
    rw [dvdInd_one, nsmul_one]
    rfl
  show zeq (detN 1 (Gmat 1 N)) (Ssum 1 N)
  rw [e1, e2]
  exact zeq_refl _

/-- `G` at the next size, from `G` and `H` at this size. -/
theorem detG_succ {m : Nat}
    (hA : ∀ N, zeq (detN (m + 1) (Gmat (m + 1) N)) (sg m (Ssum (m + 1) N)))
    (hB : zeq (detN (m + 1) Hmat) (sg (m + 1) (val (muNat (m + 2))))) (N : Nat) :
    zeq (detN (m + 2) (Gmat (m + 2) N)) (sg (m + 1) (Ssum (m + 2) N)) := by
  have e : sg (m + 1) (Ssum (m + 2) N) =
      padd (pneg (sg m (Ssum (m + 1) N)))
        (nsmul (dvdInd (m + 2) N) (sg (m + 1) (val (muNat (m + 2))))) :=
    (sg_padd (m + 1) (Ssum (m + 1) N) (nsmul (dvdInd (m + 2) N) (val (muNat (m + 2))))).trans
      (congrArg (padd (sg (m + 1) (Ssum (m + 1) N))) (sg_nsmul (m + 1) _ _))
  rw [detG_step, e]
  exact zeq_padd (zeq_pneg (hA N)) (zeq_nsmul _ hB)

/-- `H` is `G` with last column `N = k + 1`, and `Σ_{d ∣ k+1} μ(d) = 0`. -/
theorem detH_succ {m : Nat}
    (hA : ∀ N, zeq (detN (m + 1) (Gmat (m + 1) N)) (sg m (Ssum (m + 1) N))) :
    zeq (detN (m + 1) Hmat) (sg (m + 1) (val (muNat (m + 2)))) := by
  have e : detN (m + 1) Hmat = detN (m + 1) (Gmat (m + 1) (m + 2)) :=
    detN_congr (m + 1) fun r c _ hc => by
      show Hmat r c = Gmat (m + 1) (m + 2) r c
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hc) with
      | inl h => rw [h]; exact (Gmat_ge (Nat.lt_irrefl (m + 1))).symm
      | inr h => exact (Gmat_lt (Nat.succ_lt_succ h)).symm
  have h2 : zeq (sg m (Ssum (m + 1) (m + 2))) (sg m (pneg (val (muNat (m + 2))))) :=
    zeq_sg (Ssum_self m) m
  rw [sg_pneg] at h2
  rw [e]
  exact zeq_trans (hA (m + 2)) h2

/-- `det G(k, N) = (−1)^{k−1} Σ_{d ≤ k, d ∣ N} μ(d)` (with `k = m + 1`). -/
theorem detG : ∀ m N : Nat, zeq (detN (m + 1) (Gmat (m + 1) N)) (sg m (Ssum (m + 1) N))
  | 0, N => detG_zero N
  | m + 1, N => detG_succ (detG m) (detH_succ (detG m)) N

/-- `det H_k = (−1)^k μ(k + 1)`. -/
theorem detH : ∀ k : Nat, zeq (detN k Hmat) (sg k (val (muNat (k + 1))))
  | 0 => zeq_refl (1, 0)
  | m + 1 => detH_succ (detG m)

/-! ### The Redheffer determinant -/

/-- Last-row expansion of `R`: the last row has ones only in the first and the last column. -/
theorem detR_step (n : Nat) :
    detN (n + 2) Rmat = padd (sg (n + 1) (detN (n + 1) Hmat)) (detN (n + 1) Rmat) := by
  have h0 : csum (detRow (n + 1) Rmat) (n + 1) = detRow (n + 1) Rmat 0 :=
    csum_first n fun j hj => detRow_zero
      (show Rmat (n + 1) (j + 1) = 0 from
        dvdInd_lt (Nat.succ_pos _) (Nat.succ_lt_succ (Nat.succ_lt_succ hj)))
  have a0 : detRow (n + 1) Rmat 0 = sg (n + 1) (detN (n + 1) Hmat) :=
    (detRow_one (show Rmat (n + 1) 0 = 1 from rfl)).trans
      (congrArg (sg (n + 1)) (detN_congr (n + 1) (A := del 0 Rmat) (B := Hmat) fun r c _ _ => by
        show Rmat r (skip 0 c) = Hmat r c
        rw [skip_ge 0 c (Nat.zero_le c)]
        rfl))
  have a1 : detRow (n + 1) Rmat (n + 1) = detN (n + 1) Rmat := by
    rw [detRow_one (show Rmat (n + 1) (n + 1) = 1 from dvdInd_self (n + 2)), sg_double]
    exact detN_congr (n + 1) fun r c _ hc => by
      show Rmat r (skip (n + 1) c) = Rmat r c
      rw [skip_lt (n + 1) c hc]
  show padd (csum (detRow (n + 1) Rmat) (n + 1)) (detRow (n + 1) Rmat (n + 1)) = _
  rw [h0, a0, a1]

theorem redheffer_zeq : ∀ n : Nat, zeq (detN (n + 1) Rmat) (mertens (n + 1))
  | 0 => zeq_refl (1, 0)
  | n + 1 => by
    have h := zeq_sg (detH (n + 1)) (n + 1)
    rw [sg_self] at h
    rw [detR_step]
    show zeq _ (padd (mertens (n + 1)) (val (muNat (n + 2))))
    rw [padd_comm (mertens (n + 1))]
    exact zeq_padd h (redheffer_zeq n)

/-- **Redheffer's identity, with no axioms**: the determinant of the `N × N` Redheffer matrix is
the Mertens function `M(N)`, as an equality of differences of natural numbers. -/
theorem redheffer_det : ∀ N : Nat, 1 ≤ N →
    (detN N Rmat).1 + (mertens N).2 = (mertens N).1 + (detN N Rmat).2
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | n + 1, _ => redheffer_zeq n

/-! ### Small cases, evaluated by the kernel

The pairs differ (the determinant's plus and minus parts are sums over all the expansion paths, the
Mertens pair counts the squarefree `n` by the sign of `μ`); the differences agree. -/

theorem detR_four : detN 4 Rmat = (2, 3) := by decide +kernel

theorem mertens_four : mertens 4 = (1, 2) := by decide +kernel

theorem detR_seven : detN 7 Rmat = (4, 6) := by decide +kernel

theorem mertens_seven : mertens 7 = (2, 4) := by decide +kernel

end TDLean.Factor.Pure
