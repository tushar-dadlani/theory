/-
  TDLean.Millennium.BSDCubeCert -- **a generic certificate `Re Λ_p(1) > 0` for `x³ + y³ = p`,
  `p ≡ 5 (mod 9)` prime** (choice-free).

  The p = 5 certificate of `BSDCube5Cert`, made generic: with `k` satisfying `4k + 1 = Ec p` (so `y² + y = x³ + k`
  is the minimal model of `x³ + y³ = p`) and `aₙ = CF.aN (WXc k)`, a record `CCert p` of rational data and a
  record `CCert.Valid` of decidable inequalities about it give

  * **`cube_cert_apart`**: `Λ_p(1) = LamPE (scC p) 1 aₙ (1)` is apart from `0`,

  from `Λ_p(1) = 2 Σ aₙ ιₙ e^{−λₙ}` (`IvCP_one_PZE`) with

  * `qEl ≤ e^ℓ ≤ qEh`, `qFl ≤ e^{−ℓ} ≤ qFh` (`32 e^{2ℓ} = 27p²`, `scC_N`);
  * `λₘ ∈ [(m+1)·lamL, (m+1)·lamH]` and `rL^{m+1} ≤ e^{−λₘ} ≤ rH^{m+1}` (Taylor enclosures of `exp`);
  * the head `a₁, …, a_{N0+1}`, read off the theta table on a *small* box (`thetaG_smallG`: the box
    `[−M, M]²` with `3(M+1)² > 4n` already contains every `x² − xy + y² = n`; `tcBox_three`: only
    `x ≡ 1`, `y ≡ 0 (mod 3)` count, so `(3i + 1, 3j)` over `[−M₃, M₃]²`), each term bounded below by
    a rational `lw` (`lowG`), and the geometric tail `|aₙ| ≤ 4n` (`tail_invC`, invariant `T + D·rH^{N+1}`).

  Each new prime is then only a kernel table (`decide +kernel`) plus rational bounds.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube5Cert
import TDLean.Millennium.BSDThetaReg

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 0. The theta table on a small box -/

theorem tcS_shrinkCc (g : ℤ → ℤ) {M M' : ℕ} (hM : M' ≤ M)
    (h : ∀ x : ℤ, ((M' : ℤ) < x ∨ x < -(M' : ℤ)) → g x = 0) :
    tcS (fun i => g ((i : ℤ) - M)) (2 * M + 1) = tcS (fun i => g ((i : ℤ) - M')) (2 * M' + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, M = M' + d := ⟨M - M', by omega⟩
  have e : 2 * (M' + d) + 1 = d + ((2 * M' + 1) + d) := by omega
  rw [e, tcS_append, tcS_append]
  have z1 : tcS (fun i => g ((i : ℤ) - ((M' + d : ℕ) : ℤ))) d = 0 :=
    tcS_zero _ fun i hi => h _ (Or.inr (by omega))
  have z3 : tcS (fun i => g (((d + (2 * M' + 1 + i) : ℕ) : ℤ) - ((M' + d : ℕ) : ℤ))) d = 0 :=
    tcS_zero _ fun i hi => h _ (Or.inl (by omega))
  have m2 : tcS (fun i => g (((d + i : ℕ) : ℤ) - ((M' + d : ℕ) : ℤ))) (2 * M' + 1) =
      tcS (fun i => g ((i : ℤ) - M')) (2 * M' + 1) :=
    tcS_congr _ fun i _ => by
      have : ((d + i : ℕ) : ℤ) - ((M' + d : ℕ) : ℤ) = (i : ℤ) - M' := by omega
      rw [this]
  show tcS (fun i => g ((i : ℤ) - ((M' + d : ℕ) : ℤ))) d +
      (tcS (fun i => g (((d + i : ℕ) : ℤ) - ((M' + d : ℕ) : ℤ))) (2 * M' + 1) +
        tcS (fun i => g (((d + (2 * M' + 1 + i) : ℕ) : ℤ) - ((M' + d : ℕ) : ℤ))) d) = _
  rw [z1, z3, m2, Int.zero_add, Int.add_zero]

theorem tcBox_shrinkCc {F : ℤ → ℤ → ℤ} {M M' : ℕ} (hM : M' ≤ M)
    (h : ∀ x y, F x y ≠ 0 → tcIn M' x ∧ tcIn M' y) : tcBox M F = tcBox M' F := by
  have hz : ∀ x y, ¬ (tcIn M' x ∧ tcIn M' y) → F x y = 0 := fun x y hn => by
    cases Int.decEq (F x y) 0 with
    | isTrue e => exact e
    | isFalse ne => exact absurd (h x y ne) hn
  unfold tcBox
  refine (tcS_congr _ fun i _ => tcS_shrinkCc (F ((i : ℤ) - M)) hM fun y hy =>
    hz _ _ fun ⟨_, h2⟩ => by unfold tcIn at h2; omega).trans ?_
  refine tcS_shrinkCc (fun x => tcS (fun j => F x ((j : ℤ) - M')) (2 * M' + 1)) hM fun x hx =>
    tcS_zero _ fun j _ => hz _ _ fun ⟨h1, _⟩ => by unfold tcIn at h1; omega

theorem sq_bdCc {x : ℤ} {M : ℕ} (h : x * x < ((M : ℤ) + 1) * ((M : ℤ) + 1)) : tcIn M x := by
  have hM : (0 : ℤ) ≤ (M : ℤ) + 1 := by omega
  unfold tcIn
  constructor
  · rcases Int.lt_or_le x (-(M : ℤ)) with hx | hx
    · exfalso
      have h1 : ((M : ℤ) + 1) * ((M : ℤ) + 1) ≤ (-x) * (-x) :=
        Int.mul_le_mul (by omega) (by omega) hM (by omega)
      rw [Int.neg_mul_neg] at h1
      generalize x * x = X at h h1
      generalize ((M : ℤ) + 1) * ((M : ℤ) + 1) = Y at h h1
      omega
    · exact hx
  · rcases Int.lt_or_le (M : ℤ) x with hx | hx
    · exfalso
      have h1 : ((M : ℤ) + 1) * ((M : ℤ) + 1) ≤ x * x :=
        Int.mul_le_mul (by omega) (by omega) hM (by omega)
      generalize x * x = X at h h1
      generalize ((M : ℤ) + 1) * ((M : ℤ) + 1) = Y at h h1
      omega
    · exact hx

theorem norm_bdCc {x y : ℤ} {n M : ℕ} (hN : x ^ 2 - x * y + y ^ 2 = (n : ℤ))
    (h1 : 4 * n < 3 * ((M + 1) * (M + 1))) : tcIn M x := by
  refine sq_bdCc ?_
  have e : 4 * (x ^ 2 - x * y + y ^ 2) = (2 * y - x) * (2 * y - x) + 3 * (x * x) := by ring
  have h0 : 0 ≤ (2 * y - x) * (2 * y - x) := by
    rcases Int.le_total 0 (2 * y - x) with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have h1' : 4 * (n : ℤ) < 3 * (((M : ℤ) + 1) * ((M : ℤ) + 1)) := by
    have : ((4 * n : ℕ) : ℤ) < ((3 * ((M + 1) * (M + 1)) : ℕ) : ℤ) := Int.ofNat_lt.2 h1
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using this
  rw [hN] at e
  generalize (2 * y - x) * (2 * y - x) = A at e h0
  generalize x * x = X at e h1' ⊢
  generalize ((M : ℤ) + 1) * ((M : ℤ) + 1) = Y at h1' ⊢
  omega

/-- **The theta coefficient on a small box**: `[−M, M]²` with `3(M+1)² > 4n` suffices. -/
theorem thetaG_smallG (χ : ZW → ZW) {n M : ℕ} (h1 : 4 * n < 3 * ((M + 1) * (M + 1))) (h2 : M ≤ n) :
    thetaG χ n = tcBox M (tsW n fun x y => trW (psiG χ ⟨x, y⟩)) :=
  tcBox_shrinkCc h2 fun x y hne => by
    obtain ⟨-, -, hN⟩ := tsW_ne hne
    refine ⟨norm_bdCc hN h1, norm_bdCc (x := y) (y := x) ?_ h1⟩
    rw [← hN]; ring

/-- The least `s ≥ s₀` with `3(s+1)² > 4n` (with fuel). -/
def mbCc (n : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | f + 1, s => if 4 * n < 3 * ((s + 1) * (s + 1)) then s else mbCc n f (s + 1)

/-- The small box radius for `n`. -/
def mbSc (n : ℕ) : ℕ := mbCc n n 0

/-- **Only `x ≡ 1`, `y ≡ 0 (mod 3)` count**: the box sum over `[−M, M]²` is the sum of
`(i, j) ↦ F(3i + 1, 3j)` over `[−M₃, M₃]²` when `M + 1 ≤ 3M₃` (a ninth of the points). -/
theorem tcBox_three {n M M3 : ℕ} (W : ℤ → ℤ → ℤ) (h1 : 4 * n < 3 * ((M + 1) * (M + 1)))
    (h3 : M + 1 ≤ 3 * M3) :
    tcBox M (tsW n W) = tcBox M3 (fun i j => tsW n W (3 * i + 1) (3 * j)) := by
  refine tcBox_reindex (fun x _ => (x - 1) / 3) (fun _ y => y / 3) (fun i _ => 3 * i + 1) (fun _ j => 3 * j)
    (fun a c hne => ?_) (fun x y hne => ?_)
  · obtain ⟨ha, hc, hN⟩ := tsW_ne hne
    clear hne
    have ba := norm_bdCc hN h1
    have bc := norm_bdCc (x := c) (y := a) (by rw [← hN]; ring) h1
    unfold tcIn at ba bc
    have e1 : 3 * ((a - 1) / 3) + 1 = a := by omega
    have e2 : 3 * (c / 3) = c := by omega
    refine ⟨(⟨by omega, by omega⟩ : tcIn M3 ((a - 1) / 3)), (⟨by omega, by omega⟩ : tcIn M3 (c / 3)), e1, e2, ?_⟩
    show tsW n W (3 * ((a - 1) / 3) + 1) (3 * (c / 3)) = tsW n W a c
    rw [e1, e2]
  · obtain ⟨-, -, hN⟩ := tsW_ne hne
    clear hne
    refine ⟨norm_bdCc hN h1, norm_bdCc (x := 3 * y) (y := 3 * x + 1) (by rw [← hN]; ring) h1,
      by show (3 * x + 1 - 1) / 3 = x; omega, by show 3 * y / 3 = y; omega, rfl⟩

/-- The `(mod 3)`-reduced box radius. -/
def mb3c (n : ℕ) : ℕ := (mbSc n + 3) / 3

/-- The theta coefficient on the small `(mod 3)` box. -/
def thSc (l n : ℕ) : ℤ :=
  tcBox (mb3c n) (fun i j => tsW n (fun x y => trW (psiG (chiI l) ⟨x, y⟩)) (3 * i + 1) (3 * j))

/-- The kernel-checkable statement for one table entry. -/
abbrev ThOK (l : ℕ) (tbl : List ℤ) (m : ℕ) : Prop :=
  4 * (m + 1) < 3 * ((mbSc (m + 1) + 1) * (mbSc (m + 1) + 1)) ∧ mbSc (m + 1) ≤ m + 1 ∧
    thSc l (m + 1) = 2 * tbl.getD m 0

theorem ThOK.theta {l : ℕ} {tbl : List ℤ} {m : ℕ} (h : ThOK l tbl m) :
    thetaG (chiI l) (m + 1) = 2 * tbl.getD m 0 := by
  rw [thetaG_smallG (chiI l) h.1 h.2.1, tcBox_three (M3 := mb3c (m + 1)) _ h.1 (by unfold mb3c; omega)]
  exact h.2.2

/-! ## 1. The data -/

/-- `1/(27p²)`. -/
def qNi (p : ℕ) (h5 : 5 ≤ p) : Q := ⟨1, 27 * (p * p), Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))⟩

/-- The rational data of a certificate for `x³ + y³ = p`. -/
structure CCert (p : ℕ) where
  qEl : Q
  qEh : Q
  qFl : Q
  qFh : Q
  lamL : Q
  lamH : Q
  rL : Q
  rH : Q
  KL : ℕ
  KH : ℕ
  D : Q
  T : Q
  N0 : ℕ
  Ki : ℕ
  dd : ℕ
  ld : ℕ
  tbl : List ℤ
  lw : List ℤ

/-- The lower bound of the `m`-th term with `aₘ₊₁ = t`. -/
def lowG {p : ℕ} (C : CCert p) (t : ℤ) (m : ℕ) : Q :=
  if 0 ≤ t then ofInt t * invSucc m * (C.qEl * ilo17) * powC C.rL (m + 1)
  else ofInt t * invSucc m * (C.qEh * iq17) * powC C.rH (m + 1)

/-- The rounded lower bound `lw_m / (ld + 1)`. -/
def lwQ {p : ℕ} (C : CCert p) (m : ℕ) : Q := ⟨C.lw.getD m 0, C.ld + 1, Nat.succ_pos _⟩

/-- Partial sums of the rounded lower bounds. -/
def lwSum {p : ℕ} (C : CCert p) : ℕ → Q
  | 0 => lwQ C 0
  | N + 1 => lwSum C N + lwQ C (N + 1)

/-- Partial sums of the numerators `lw_m` (an integer sum, cheap for the kernel). -/
def lwNum {p : ℕ} (C : CCert p) : ℕ → ℤ
  | 0 => C.lw.getD 0 0
  | N + 1 => lwNum C N + C.lw.getD (N + 1) 0

/-- `l₀ + ⋯ + l_{k−1}`, by structural recursion on the list (linear for the kernel). -/
def sumUpTo : List ℤ → ℕ → ℤ
  | [], _ => 0
  | _ :: _, 0 => 0
  | a :: l, k + 1 => a + sumUpTo l k

theorem sumUpTo_zero : ∀ l : List ℤ, sumUpTo l 0 = 0
  | [] => rfl
  | _ :: _ => rfl

theorem sumUpTo_succ : ∀ (l : List ℤ) (k : ℕ), sumUpTo l (k + 1) = sumUpTo l k + l.getD k 0
  | [], _ => rfl
  | a :: l, 0 => by
    show a + sumUpTo l 0 = 0 + a
    rw [sumUpTo_zero]; omega
  | a :: l, k + 1 => by
    show a + sumUpTo l (k + 1) = (a + sumUpTo l k) + l.getD k 0
    rw [sumUpTo_succ l k]; omega

theorem lwNum_eq {p : ℕ} (C : CCert p) : ∀ N, lwNum C N = sumUpTo C.lw (N + 1)
  | 0 => by rw [sumUpTo_succ, sumUpTo_zero, Int.zero_add]; rfl
  | N + 1 => by rw [sumUpTo_succ, ← lwNum_eq C N]; rfl

theorem lwSum_eqv {p : ℕ} (C : CCert p) : ∀ N, Q.Eqv (lwSum C N) ⟨lwNum C N, C.ld + 1, Nat.succ_pos _⟩
  | 0 => Q.eqv_refl _
  | N + 1 => by
    have ih : (lwSum C N).num * ((C.ld + 1 : ℕ) : ℤ) = lwNum C N * ((lwSum C N).den : ℤ) := lwSum_eqv C N
    show ((lwSum C N).num * ((C.ld + 1 : ℕ) : ℤ) + C.lw.getD (N + 1) 0 * ((lwSum C N).den : ℤ)) * ((C.ld + 1 : ℕ) : ℤ) =
      (lwNum C N + C.lw.getD (N + 1) 0) * (((lwSum C N).den * (C.ld + 1) : ℕ) : ℤ)
    rw [Nat.cast_mul]
    linear_combination ((C.ld + 1 : ℕ) : ℤ) * ih

/-- The decidable conditions of a certificate. -/
structure CCert.Valid {p : ℕ} (h5 : 5 ≤ p) (C : CCert p) : Prop where
  hEh0 : 0 < C.qEh.num
  hEhnn : Q.Le 0 C.qEh
  hEh : Q.Le (invSucc 31 * mq (27 * (p * p))) (C.qEh * C.qEh)
  hFl : Q.Le (C.qFl * C.qEh) 1
  hFl0 : Q.Le 0 C.qFl
  hFh0 : 0 < C.qFh.num
  hFhnn : Q.Le 0 C.qFh
  hFh : Q.Le (qNi p h5 * mq 32) (C.qFh * C.qFh)
  hEl : Q.Le (C.qEl * C.qFh) 1
  hEl0 : Q.Le 0 C.qEl
  hlamL : Q.Le C.lamL (blo17 * C.qFl)
  hlamH : Q.Le (qbU * C.qFh) C.lamH
  hKL : 2 * R.bound (R.ofQ C.lamL) ≤ C.KL
  hrH : Q.Le 1 (C.rH * (tay C.lamL C.KL + -(tm (mq (R.bound (R.ofQ C.lamL))) C.KL)))
  hrH0 : Q.Le 0 C.rH
  hKH : 2 * R.bound (R.ofQ C.lamH) ≤ C.KH
  hrL : Q.Le (C.rL * (tay C.lamH C.KH + tm (mq (R.bound (R.ofQ C.lamH))) C.KH)) 1
  hrL0 : Q.Le 0 C.rL
  hD0 : Q.Le 0 C.D
  hDr : Q.Eqv (C.D * C.rH) (C.D + -4 * (C.qEh * iq17) * C.rH)
  hlw : ∀ m, m < C.N0 + 1 → Q.Le (lwQ C m) (lowG C (C.tbl.getD m 0) m)
  hhead : Q.Le (C.T + C.D * powC C.rH (C.N0 + 1)) ⟨sumUpTo C.lw (C.N0 + 1), C.ld + 1, Nat.succ_pos _⟩
  hinv : Q.Le (invSucc C.Ki) C.qFl
  hT : Q.Le (invSucc C.dd) (C.T + C.T)

/-! ## 2. The scale -/

section Scale

variable {p : ℕ}

theorem E_sqG (h5 : 5 ≤ p) : R.Eqv (R.ofQ (mq 32) * (R.exp (ellC p) * R.exp (ellC p))) (R.ofQ (mq (27 * (p * p)))) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _))) (scC_N h5)

theorem E_leG (h5 : 5 ≤ p) {qEh : Q} (h0 : 0 < qEh.num) (hq : Q.Le (invSucc 31 * mq (27 * (p * p))) (qEh * qEh)) :
    R.Le (R.exp (ellC p)) (R.ofQ qEh) := by
  refine R.le_of_sq_le_q h0 (R.exp_nonneg _) ?_
  have h := E_sqG h5
  generalize R.exp (ellC p) * R.exp (ellC p) = X at h ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (invSucc 31)) (.mul (.const (mq 32)) (.var 0)))
    fun v => by qringP)) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) h)) ?_
  exact R.le_trans (R.le_of_eqv (ofQ_mulC _ _)) (R.le_trans (R.ofQ_le hq) (R.le_of_eqv (R.eqv_symm (ofQ_mulC _ _))))

theorem F_sqG (h5 : 5 ≤ p) : R.Eqv (R.ofQ (mq (27 * (p * p))) * (R.exp (-ellC p) * R.exp (-ellC p))) (R.ofQ (mq 32)) := by
  have h := E_sqG h5
  have hi := exp_inv (ellC p)
  generalize R.exp (ellC p) = E at h hi ⊢
  generalize R.exp (-ellC p) = F at hi ⊢
  refine R.eqv_trans (R.mul_respects (R.eqv_symm h) (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [E, F] (e1 := .mul (.mul (.const (mq 32)) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.const (mq 32)) (.mul (.mul (.var 1) (.var 0)) (.mul (.var 1) (.var 0)))) fun v => by qringP) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects hi hi)) ?_
  exact RE.eqv [] (e1 := .mul (.const (mq 32)) (.mul (.const 1) (.const 1))) (e2 := .const (mq 32)) fun v => by qrCube

theorem F_leG (h5 : 5 ≤ p) {qFh : Q} (h0 : 0 < qFh.num) (hq : Q.Le (qNi p h5 * mq 32) (qFh * qFh)) :
    R.Le (R.exp (-ellC p)) (R.ofQ qFh) := by
  refine R.le_of_sq_le_q h0 (R.exp_nonneg _) ?_
  have h := F_sqG h5
  generalize R.exp (-ellC p) * R.exp (-ellC p) = X at h ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.const (qNi p h5)) (.mul (.const (mq (27 * (p * p)))) (.var 0)))
    fun v => by unfold qNi; qringP)) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) h)) ?_
  exact R.le_trans (R.le_of_eqv (ofQ_mulC _ _)) (R.le_trans (R.ofQ_le hq) (R.le_of_eqv (R.eqv_symm (ofQ_mulC _ _))))

end Scale

theorem E_geG {p : ℕ} {qFh qEl : Q} (hF : R.Le (R.exp (-ellC p)) (R.ofQ qFh)) (h1 : Q.Le (qEl * qFh) 1)
    (h0 : Q.Le 0 qEl) : R.Le (R.ofQ qEl) (R.exp (ellC p)) :=
  R.le_of_le_of_eqv (exp_neg_lo hF h1 h0)
    (R.exp_respects (RE.eqv [ellC p] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qringP))

/-! ## 3. The certificate -/

section Cert

variable {p : ℕ} {h5 : 5 ≤ p} {C : CCert p} (V : C.Valid h5)

include V

theorem C_Ele : R.Le (R.exp (ellC p)) (R.ofQ C.qEh) := E_leG h5 V.hEh0 V.hEh
theorem C_Fge : R.Le (R.ofQ C.qFl) (R.exp (-ellC p)) := exp_neg_lo (C_Ele V) V.hFl V.hFl0
theorem C_Fle : R.Le (R.exp (-ellC p)) (R.ofQ C.qFh) := F_leG h5 V.hFh0 V.hFh
theorem C_Ege : R.Le (R.ofQ C.qEl) (R.exp (ellC p)) := E_geG (C_Fle V) V.hEl V.hEl0

omit V in
theorem X_eqC (m : ℕ) : R.Eqv (R.exp (ellC p + -Lb m)) (R.exp (ellC p) * (R.exp (-lB) * R.ofQ (invSucc m))) :=
  R.eqv_trans (R.exp_respects (RE.eqv [ellC p, lB, R.lnat m] (e1 := .add (.var 0) (.neg (.add (.var 1) (.var 2))))
    (e2 := .add (.var 0) (.add (.neg (.var 1)) (.neg (.var 2)))) fun v => by qringP))
    (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnat m)))))

omit V in
/-- `λₘ = e^{Lb m} e^{0 − ℓ}`. -/
abbrev ZC (p m : ℕ) : R := R.exp (Lb m) * R.exp (R.ofQ 0 + -ellC p)

omit V in
theorem Z_eqC (m : ℕ) : R.Eqv (ZC p m) (R.exp lB * R.ofQ (mq (m + 1)) * R.exp (-ellC p)) :=
  R.mul_respects (expLb m) (R.exp_respects (RE.eqv [ellC p] (e1 := .add (.const 0) (.neg (.var 0)))
    (e2 := .neg (.var 0)) fun v => by qringP))

theorem Z_geC (m : ℕ) : R.Le (R.ofQ (mq (m + 1)) * R.ofQ C.lamL) (ZC p m) := by
  refine R.le_trans ?_ (R.le_trans (rmul_le2 (R.mul_le_mul_nonneg beta_ge17 (R.ofQ_le (ofInt_nonneg _))) (C_Fge V)
    (R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (ofInt_nonneg _))) (R.ofQ_le V.hFl0))
    (R.le_of_eqv (R.eqv_symm (Z_eqC m))))
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le V.hlamL)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq (m + 1))) (.const (blo17 * C.qFl)))
    (e2 := .mul (.mul (.const blo17) (.const (mq (m + 1)))) (.const C.qFl))
    fun _ => by qrCube

theorem Z_leC (m : ℕ) : R.Le (ZC p m) (R.ofQ (mq (m + 1)) * R.ofQ C.lamH) := by
  refine R.le_trans (R.le_of_eqv (Z_eqC m)) (R.le_trans (rmul_le2 (R.mul_le_mul_nonneg expLB_le' (R.ofQ_le (ofInt_nonneg _)))
    (C_Fle V) (R.mul_nonneg (R.ofQ_le (by unfold qbU Q.Le; decide)) (R.ofQ_le (ofInt_nonneg _))) (R.exp_nonneg _)) ?_)
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le V.hlamH))
  exact RE.eqv [] (e1 := .mul (.mul (.const qbU) (.const (mq (m + 1)))) (.const C.qFh))
    (e2 := .mul (.const (mq (m + 1))) (.const (qbU * C.qFh))) fun _ => by qrCube

omit V in
/-- `e^{−k λ_lo}`. -/
abbrev GHC (C : CCert p) (k : ℕ) : R := R.exp (-(R.ofQ (mq k) * R.ofQ C.lamL))

omit V in
/-- `e^{−k λ_hi}`. -/
abbrev GLC (C : CCert p) (k : ℕ) : R := R.exp (-(R.ofQ (mq k) * R.ofQ C.lamH))

omit V in
theorem exp_mul_succC (k : ℕ) (q : Q) : R.Eqv (R.exp (-(R.ofQ (mq (k + 1)) * R.ofQ q)))
    (R.exp (-(R.ofQ (mq k) * R.ofQ q)) * R.exp (-(R.ofQ (mq 1) * R.ofQ q))) :=
  R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ q] (e1 := .neg (.mul (.const (mq (k + 1))) (.var 0)))
    (e2 := .add (.neg (.mul (.const (mq k)) (.var 0))) (.neg (.mul (.const (mq 1)) (.var 0)))) fun v => by qringP))
    (R.exp_add _ _)

omit V in
theorem exp_mul_oneC (q : Q) : R.Eqv (R.exp (-(R.ofQ (mq 1) * R.ofQ q))) (R.exp (-R.ofQ q)) :=
  R.exp_respects (RE.eqv [R.ofQ q] (e1 := .neg (.mul (.const (mq 1)) (.var 0)))
    (e2 := .neg (.var 0)) fun v => by qringP)

omit V in
theorem exp_mul_zeroC (q : Q) : R.Eqv (R.exp (-(R.ofQ (mq 0) * R.ofQ q))) (R.ofQ (powC q 0)) :=
  R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ q] (e1 := .neg (.mul (.const (mq 0)) (.var 0))) (e2 := .const 0)
    fun v => by qringP)) R.exp_zero

theorem GH_oneC : R.Le (GHC C 1) (R.ofQ C.rH) :=
  R.le_trans (R.le_of_eqv (exp_mul_oneC _)) (exp_neg_hi (R.exp_ofQ_ge C.lamL V.hKL) V.hrH V.hrH0)

theorem GL_oneC : R.Le (R.ofQ C.rL) (GLC C 1) :=
  R.le_trans (exp_neg_lo (R.exp_ofQ_le C.lamH V.hKH) V.hrL V.hrL0) (R.le_of_eqv (R.eqv_symm (exp_mul_oneC _)))

theorem GH_leC : ∀ k, R.Le (GHC C k) (R.ofQ (powC C.rH k))
  | 0 => R.le_of_eqv (exp_mul_zeroC _)
  | k + 1 => R.le_trans (R.le_of_eqv (exp_mul_succC k _)) (R.le_trans (rmul_le2 (GH_leC k) (GH_oneC V)
      (R.ofQ_le (powC_nonneg V.hrH0 k)) (R.exp_nonneg _)) (R.le_of_eqv (ofQ_mulC _ _)))

theorem GL_geC : ∀ k, R.Le (R.ofQ (powC C.rL k)) (GLC C k)
  | 0 => R.le_of_eqv (R.eqv_symm (exp_mul_zeroC _))
  | k + 1 => R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulC _ _))) (R.le_trans (rmul_le2 (GL_geC k) (GL_oneC V)
      (R.exp_nonneg _) (R.ofQ_le V.hrL0)) (R.le_of_eqv (R.eqv_symm (exp_mul_succC k _))))

theorem Y_leC (m : ℕ) : R.Le (R.exp (-ZC p m)) (R.ofQ (powC C.rH (m + 1))) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (Z_geC V m))) (GH_leC V (m + 1))

theorem Y_geC (m : ℕ) : R.Le (R.ofQ (powC C.rL (m + 1))) (R.exp (-ZC p m)) :=
  R.le_trans (GL_geC V (m + 1)) (R.exp_mono (R.neg_le_neg (Z_leC V m)))

omit V in
/-- `ι₀ = e^ℓ e^{−lB}`. -/
abbrev X0Cc (p : ℕ) : R := R.exp (ellC p) * R.exp (-lB)

theorem X0_leC : R.Le (X0Cc p) (R.ofQ (C.qEh * iq17)) :=
  R.le_trans (rmul_le2 (C_Ele V) iota0_le (R.ofQ_le V.hEhnn) (R.exp_nonneg _)) (R.le_of_eqv (ofQ_mulC _ _))

theorem X0_geC : R.Le (R.ofQ (C.qEl * ilo17)) (X0Cc p) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulC _ _)))
    (rmul_le2 (C_Ege V) iota0_ge (R.exp_nonneg _) (R.ofQ_le (by unfold ilo17 Q.Le; decide)))

omit V in
theorem X0_nnC : R.Le (R.ofQ 0) (X0Cc p) := R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)

omit V in
/-- The `m`-th term of `I(1) = P(ℓ, 0)`. -/
abbrev fC (p : ℕ) (a : ℕ → ℤ) (m : ℕ) : Cx := wPZ41 (ellC p) m * qB a (R.ofQ 0 + -ellC p) m

omit V in
theorem f_reC (a : ℕ → ℤ) (m : ℕ) :
    R.Eqv (fC p a m).re (X0Cc p * (R.ofQ (ofInt (a (m + 1)) * invSucc m) * R.exp (-ZC p m))) := by
  have e : Cx.Eqv (exp (-ofR (ZC p m))) (ofR (R.exp (-ZC p m))) :=
    eqv_trans (exp_respects (neg_ofR_eqv _)) (exp_ofR _)
  have h : R.Eqv (fC p a m).re (ofR (R.exp (ellC p + -Lb m)) * (ofR (R.ofQ (ofInt (a (m + 1)))) * ofR (R.exp (-ZC p m)))).re :=
    (mul_respects (eqv_refl (wPZ41 (ellC p) m)) (mul_respects (eqv_refl (ofZ (a (m + 1)))) e)).1
  refine R.eqv_trans h (R.eqv_trans (reProd _ _ _) ?_)
  refine R.eqv_trans (R.mul_respects (X_eqC m) (R.eqv_refl _)) ?_
  exact RE.eqv [R.exp (ellC p), R.exp (-lB), R.exp (-ZC p m)]
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.const (invSucc m)))) (.mul (.const (ofInt (a (m + 1)))) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (ofInt (a (m + 1)) * invSucc m)) (.var 2))) fun v => by qringP

/-- **Tail bound**: `Re fₘ ≥ −4 ι⁺ rH^{m+1}` from `|aₘ₊₁| ≤ 4(m+1)`. -/
theorem f_tailC {a : ℕ → ℤ} (hb : CBd a 4) (m : ℕ) :
    R.Le (R.ofQ (-4 * (C.qEh * iq17) * powC C.rH (m + 1))) (fC p a m).re := by
  have hbm := hb m
  have hA : Q.Le (-4) (ofInt (a (m + 1)) * invSucc m) := by
    unfold Q.Le
    show -((4 : ℕ) : ℤ) * (((1 * (m + 1) : ℕ)) : ℤ) ≤ a (m + 1) * 1 * ((1 : ℕ) : ℤ)
    omega
  have hY0 : R.Le (R.ofQ 0) (R.exp (-ZC p m)) := R.exp_nonneg _
  refine R.le_trans (negT (by decide) X0_nnC (X0_leC V) hY0 (Y_leC V m)) (R.le_trans (R.mul_le_mul_left' X0_nnC
    (R.mul_le_mul_nonneg (R.ofQ_le hA) hY0)) (R.le_of_eqv (R.eqv_symm (f_reC (p := p) a m))))

theorem f_headC {a : ℕ → ℤ} (m : ℕ) {t : ℤ} (ht : a (m + 1) = t) :
    R.Le (R.ofQ (lowG C t m)) (fC p a m).re := by
  have e := f_reC (p := p) a m
  rw [ht] at e
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
  have hY0 : R.Le (R.ofQ 0) (R.exp (-ZC p m)) := R.exp_nonneg _
  unfold lowG
  split
  · rename_i h
    have hk : Q.Le 0 (ofInt t * invSucc m) := by
      unfold Q.Le
      change ((0 : ℕ) : ℤ) * (((1 * (m + 1) : ℕ)) : ℤ) ≤ t * 1 * ((1 : ℕ) : ℤ)
      omega
    refine R.le_trans (R.le_of_eqv ?_) (rmul_le2 (X0_geC V) (R.mul_le_mul_left' (R.ofQ_le hk) (Y_geC V m))
      X0_nnC (R.mul_nonneg (R.ofQ_le hk) (R.ofQ_le (powC_nonneg V.hrL0 _))))
    exact RE.eqv [] (e1 := .const (ofInt t * invSucc m * (C.qEl * ilo17) * powC C.rL (m + 1)))
      (e2 := .mul (.const (C.qEl * ilo17)) (.mul (.const (ofInt t * invSucc m)) (.const (powC C.rL (m + 1)))))
      fun _ => by qrCube
  · rename_i h
    refine negT ?_ X0_nnC (X0_leC V) hY0 (Y_leC V m)
    unfold Q.Le
    change t * 1 * ((1 : ℕ) : ℤ) ≤ ((0 : ℕ) : ℤ) * (((1 * (m + 1) : ℕ)) : ℤ)
    omega

theorem head_sumC {a : ℕ → ℤ} (ha : ∀ m, m < C.N0 + 1 → a (m + 1) = C.tbl.getD m 0) :
    ∀ N, N < C.N0 + 1 → R.Le (R.ofQ (lwSum C N)) (dsum (fC p a) N).re
  | 0, h => R.le_trans (R.ofQ_le (V.hlw 0 h)) (f_headC V 0 (ha 0 h))
  | N + 1, h => R.le_trans (R.le_of_eqv (ofQ_addC _ _))
      (R.add_le_add (head_sumC ha N (by omega)) (R.le_trans (R.ofQ_le (V.hlw (N + 1) h)) (f_headC V (N + 1) (ha (N + 1) h))))

theorem hDrC : R.Eqv (R.ofQ C.D * R.ofQ C.rH) (R.ofQ C.D + R.ofQ (-4 * (C.qEh * iq17)) * R.ofQ C.rH) :=
  R.eqv_trans (ofQ_mulC C.D C.rH) (R.eqv_trans (R.ofQ_eqv V.hDr)
    (R.eqv_trans (ofQ_addC C.D (-4 * (C.qEh * iq17) * C.rH))
      (R.add_respects (R.eqv_refl (R.ofQ C.D)) (R.eqv_symm (ofQ_mulC (-4 * (C.qEh * iq17)) C.rH)))))

theorem step_eqvC (P : Q) : R.Eqv (R.ofQ C.T + R.ofQ C.D * R.ofQ (P * C.rH))
    ((R.ofQ C.T + R.ofQ C.D * R.ofQ P) + R.ofQ (-4 * (C.qEh * iq17) * (P * C.rH))) :=
  R.eqv_trans (R.add_respects (R.eqv_refl (R.ofQ C.T)) (R.mul_respects (R.eqv_refl (R.ofQ C.D)) (R.eqv_symm (ofQ_mulC P C.rH))))
    (R.eqv_trans (step_gen (t := R.ofQ C.T) (x := R.ofQ P) (hDrC V))
      (R.add_respects (R.eqv_refl (R.ofQ C.T + R.ofQ C.D * R.ofQ P)) (R.eqv_trans
        (R.mul_respects (R.eqv_refl (R.ofQ (-4 * (C.qEh * iq17)))) (R.eqv_symm (ofQ_mulC P C.rH)))
        (R.eqv_symm (ofQ_mulC (-4 * (C.qEh * iq17)) (P * C.rH))))))

theorem tail_invC {a : ℕ → ℤ} (hb : CBd a 4) (ha : ∀ m, m < C.N0 + 1 → a (m + 1) = C.tbl.getD m 0)
    (N : ℕ) (hN : C.N0 ≤ N) :
    R.Le (R.ofQ C.T + R.ofQ C.D * R.ofQ (powC C.rH (N + 1))) (dsum (fC p a) N).re := by
  induction N, hN using Nat.le_induction with
  | base =>
    have e : R.Eqv (R.ofQ (C.T + C.D * powC C.rH (C.N0 + 1))) (R.ofQ C.T + R.ofQ C.D * R.ofQ (powC C.rH (C.N0 + 1))) :=
      R.eqv_trans (ofQ_addC C.T (C.D * powC C.rH (C.N0 + 1))) (R.add_respects (R.eqv_refl _) (ofQ_mulC C.D (powC C.rH (C.N0 + 1))))
    exact R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (R.ofQ_le (Q.le_of_le_of_eqv V.hhead (Q.eqv_symm (by have h := lwSum_eqv C C.N0; rw [lwNum_eq] at h; exact h)))) (head_sumC V ha C.N0 (Nat.lt_succ_self _)))
  | succ N _ ih =>
    have ht : R.Le (R.ofQ (-4 * (C.qEh * iq17) * (powC C.rH (N + 1) * C.rH))) (fC p a (N + 1)).re := f_tailC V hb (N + 1)
    have hs : R.Le ((R.ofQ C.T + R.ofQ C.D * R.ofQ (powC C.rH (N + 1))) + R.ofQ (-4 * (C.qEh * iq17) * (powC C.rH (N + 1) * C.rH)))
        (dsum (fC p a) (N + 1)).re := R.add_le_add ih ht
    exact R.le_trans (R.le_of_eqv (step_eqvC V (powC C.rH (N + 1)))) hs

theorem I_geC {a : ℕ → ℤ} (hb : CBd a 4) (ha : ∀ m, m < C.N0 + 1 → a (m + 1) = C.tbl.getD m 0) :
    R.Le (R.ofQ C.T) (IvCPE (scC p h5) a hb oneB).re := by
  have hinv : R.Le (R.ofQ (invSucc C.Ki)) (R.exp (-(scC p h5).ℓ)) := R.le_trans (R.ofQ_le V.hinv) (C_Fge V)
  refine R.le_trans ?_ (R.le_of_eqv (eqv_symm (IvCP_one_PZE (scC p h5) hinv a hb)).1)
  unfold PZ41
  exact dLim_re_ge _ C.N0 fun N hN => R.le_trans (le_add_nnE (R.mul_nonneg (R.ofQ_le V.hD0)
    (R.ofQ_le (powC_nonneg V.hrH0 _)))) (tail_invC V hb ha N hN)

/-- **`Re Λ_p(1) ≥ 2T`.** -/
theorem Lam_one_reC {a : ℕ → ℤ} (hb : CBd a 4) (ha : ∀ m, m < C.N0 + 1 → a (m + 1) = C.tbl.getD m 0) :
    R.Le (R.ofQ (C.T + C.T)) (LamPE (scC p h5) 1 a hb oneB).re := by
  have e : Cx.Eqv (LamPE (scC p h5) 1 a hb oneB)
      (IvCPE (scC p h5) a hb oneB + ofZ 1 * IvCPE (scC p h5) a hb oneB) :=
    add_respects (eqv_refl _) (mul_respects (eqv_refl _) (IvCP_respectsE (scC p h5) a hb two_one_B))
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e.1))
  have h := I_geC V hb ha
  generalize IvCPE (scC p h5) a hb oneB = I at h ⊢
  refine R.le_trans (R.le_of_eqv (ofQ_addC _ _)) (R.le_trans (R.add_le_add h h) (R.le_of_eqv ?_))
  exact RE.eqv [I.re, I.im] (e1 := .add (.var 0) (.var 0))
    (e2 := .add (.var 0) (.add (.mul (.const (ofInt 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) fun v => by qringP

end Cert

/-! ## 4. The certificate for `x³ + y³ = p` -/

section Cube

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5) {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hp hp9 hk

theorem th_kC (m : ℕ) : thetaG (chiI p) (m + 1) = 2 * CF.aN (SX.WXc k) (m + 1) := by
  have h := (SXT.L_WX_cont k).1 m
  rw [hk, thetaG_cube hp (by omega) (by omega)] at h
  exact h

theorem a_kC_bd : CBd (CF.aN (SX.WXc k)) 4 := fun m => by
  have h := tI_bd hp hp9 m
  rw [th_kC hp hp9 hk, Int.natAbs_mul] at h
  have : (2 : ℤ).natAbs = 2 := rfl
  rw [this] at h
  omega

/-- **The certificate**: from a valid `CCert p` and its theta table, `Λ_p(1)` is apart from `0`. -/
def cube_cert_apart (C : CCert p) (V : C.Valid (p_ge5C hp hp9))
    (htb : ∀ m, m < C.N0 + 1 → ThOK p C.tbl m) :
    Apart0 (LamPE (scC p (p_ge5C hp hp9)) 1 (CF.aN (SX.WXc k)) (a_kC_bd hp hp9 hk) oneB) :=
  apart_of_re (d := C.dd) (R.le_trans (R.ofQ_le V.hT) (Lam_one_reC V (a_kC_bd hp hp9 hk) fun m hm => by
    have h1 := (htb m hm).theta
    have h2 := th_kC hp hp9 hk m
    omega))

end Cube

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.thetaG_smallG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.thetaG_smallG

/-- info: 'TDLean.Millennium.BSD.SX.CS.tcBox_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.tcBox_three

/-- info: 'TDLean.Millennium.BSD.SX.CS.ThOK.theta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.ThOK.theta

/-- info: 'TDLean.Millennium.BSD.SX.CS.F_leG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.F_leG

/-- info: 'TDLean.Millennium.BSD.SX.CS.Y_geC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.Y_geC

/-- info: 'TDLean.Millennium.BSD.SX.CS.tail_invC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.tail_invC

/-- info: 'TDLean.Millennium.BSD.SX.CS.Lam_one_reC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.Lam_one_reC

/-- info: 'TDLean.Millennium.BSD.SX.CS.cube_cert_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.cube_cert_apart
