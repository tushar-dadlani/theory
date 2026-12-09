/-
  TDLean.Millennium.BSDRVZU1 -- **route T, M4 (T5(i)): a rigorous upper bound `|Re Λ(1)| ≤ δ`** (choice-free).

  For `Λ = LamPE sc 1 c hc` (root number `+1`) at an arbitrary scale `sc`, `Re Λ(1) = 2 Re I(1)` and
  `I(1) = Σₘ X₀ · c(m+1)/(m+1) · Yₘ` (`IvCP_one_PZE`, `f_reK2`), with `X₀ = e^ℓ e^{−lB} = 1/λ`,
  `λ = e^{lB} e^{−ℓ}` and `Yₘ = e^{−(m+1)λ}`. The certificate is the head/tail machinery of the `Λ'`, `Λ''`
  certificates with the inequality reversed: the head sum is enclosed from **both** sides, the tail is small.

  * `dLim_re_leU`: an upper bound of `Re` of a series from its partial sums (the mirror of `dLim_re_ge`);
  * `lamU_re`: `Re Λ(1) = 2 Re PZ41`; `prU`: partial sums of `Re fₘ`, `dsum_prU`;
  * `YU_zero`, `YU_succ`: `Y₀ = e^{−λ}`, `Yₘ₊₁ = Yₘ e^{−λ}`;
  * the head pass `goU` (integers over a fixed denominator `D + 1`: running powers `pl ≤ (D+1) Yₘ ≤ ph`
    rounded down/up, and the floor/ceiling of every head term into `sl`, `sh`, forced to literals at each step),
    its invariant **`InvU`** (`X₀ sl/(D+1) ≤ Σ_{i<m} Re fᵢ ≤ X₀ sh/(D+1)`), `invU_zero`, and **`goU_inv`**: a
    pass over a chunk of the head preserves `InvU` (so the head is checked in pieces from literal checkpoints);
  * `tailU`: the tail `m ≥ N` from `|c(m+1)| ≤ B(m+1)` and `Du ≥ B + Du·r`;
  * **`lamU_abs_le`**: `|Re Λ(1)| ≤ δ` from `InvU` at the end of the head and four rational checks;
  * **`ScUOk`**, `scU_X`, `scU_rl`, `scU_rh`, `scU_inv`: decidable rational enclosures of `X₀`, `e^{−λ}` at
    `scC p` (with `π` to `10⁻¹⁸`, `CxPiCert.pi_ge_cert2/pi_le_cert2`);
  * **`cube_lamU_le`**: the instance `Λ_p = LamPE (scC p) 1 aₙ(y² + y = x³ + k) (a_kX_bd k)` of
    `BSDRVZH2.hecke_trick_cube_aN` and `BSDCubeDer2nd3.cube_der2_apart`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerM
import TDLean.Millennium.BSDCube2Cert
import TDLean.Constructive.CxPiCert

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. `Re Λ(1)` as a series -/

/-- **An upper bound of `Re` of a series** from eventual bounds of its partial sums. -/
theorem dLim_re_leU {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) {c : R} (N0 : Nat)
    (h : ∀ N, N0 ≤ N → R.Le (dsum f N).re c) : R.Le (dLim f hf).re c := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dLim_spec hf k (dμ K j k + N0) (Nat.le_add_right _ _)
  have h1 := h (dμ K j k + N0) (Nat.le_add_left _ _)
  generalize dLim f hf = L at e ⊢
  generalize dsum f (dμ K j k + N0) = S at e h1
  have hre : R.Le (L.re + -S.re) (R.ofQ (invSucc k + invSucc k)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [S.re, L.re] (e1 := .add (.var 1) (.neg (.var 0)))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
      (R.le_trans (R.neg_le_abs _) (R.le_trans (abs_re_le (S + -L)) e))
  refine R.le_trans (R.le_of_eqv (RE.eqv [S.re, L.re]
    (e1 := .var 1) (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) fun v => by qrc))
    (R.add_le_add h1 (R.le_trans hre (R.le_of_eqv (two_k_eqv k))))

/-- `Σ_{i<m} Re fᵢ` for the terms `fᵢ = fK2 sc c i` of `I(1)`. -/
def prU (sc : ScaleE) (c : ℕ → ℤ) : ℕ → R
  | 0 => R.ofQ 0
  | m + 1 => prU sc c m + (fK2 sc c m).re

theorem dsum_prU (sc : ScaleE) (c : ℕ → ℤ) : ∀ N, R.Eqv (dsum (fK2 sc c) N).re (prU sc c (N + 1))
  | 0 => RE.eqv [(fK2 sc c 0).re] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrc
  | N + 1 => R.add_respects (dsum_prU sc c N) (R.eqv_refl _)

/-- **`Re Λ(1) = 2 Re I(1)`**, `I(1) = PZ41 = Σₘ fK2 sc c m`. -/
theorem lamU_re (sc : ScaleE) {Ki : Nat} (hinv : R.Le (R.ofQ (invSucc Ki)) (R.exp (-sc.ℓ))) (c : ℕ → ℤ) {B : ℕ}
    (hc : CBd c B) :
    R.Eqv (LamPE sc 1 c hc oneB).re ((PZ41 c hc sc.ℓ (R.ofQ 0)).re + (PZ41 c hc sc.ℓ (R.ofQ 0)).re) := by
  have e : Cx.Eqv (LamPE sc 1 c hc oneB) (IvCPE sc c hc oneB + ofZ 1 * IvCPE sc c hc oneB) :=
    add_respects (eqv_refl _) (mul_respects (eqv_refl _) (IvCP_respectsE sc c hc two_one_B))
  have hI := (IvCP_one_PZE sc hinv c hc).1
  refine R.eqv_trans e.1 ?_
  generalize IvCPE sc c hc oneB = I at hI ⊢
  refine R.eqv_trans (RE.eqv [I.re, I.im] (e1 := .add (.var 0) (.add (.mul (.const (ofInt 1)) (.var 0))
    (.neg (.mul (.const 0) (.var 1))))) (e2 := .add (.var 0) (.var 0)) fun v => by qringP) (R.add_respects hI hI)

/-- `λ = e^{lB} e^{−ℓ}`. -/
abbrev lamS (sc : ScaleE) : R := R.exp lB * R.exp (-sc.ℓ)

/-- `Yₘ = e^{−λₘ}`, `λₘ = (m+1)λ`. -/
abbrev YU (sc : ScaleE) (m : ℕ) : R := R.exp (-ZK2 sc m)

theorem YU_zero (sc : ScaleE) : R.Eqv (YU sc 0) (R.exp (-lamS sc)) :=
  R.exp_respects (R.neg_respects (R.eqv_trans (Z_eqK2 sc 0) (RE.eqv [R.exp lB, R.exp (-sc.ℓ)]
    (e1 := .mul (.mul (.var 0) (.const (mq (0 + 1)))) (.var 1)) (e2 := .mul (.var 0) (.var 1)) fun v => by qrc)))

theorem YU_succ (sc : ScaleE) (m : ℕ) : R.Eqv (YU sc (m + 1)) (YU sc m * R.exp (-lamS sc)) := by
  refine R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _)
  refine R.eqv_trans (R.neg_respects (Z_eqK2 sc (m + 1))) (R.eqv_trans ?_
    (R.add_respects (R.neg_respects (R.eqv_symm (Z_eqK2 sc m))) (R.eqv_refl _)))
  exact RE.eqv [R.exp lB, R.exp (-sc.ℓ)] (e1 := .neg (.mul (.mul (.var 0) (.const (mq (m + 1 + 1)))) (.var 1)))
    (e2 := .add (.neg (.mul (.mul (.var 0) (.const (mq (m + 1)))) (.var 1))) (.neg (.mul (.var 0) (.var 1))))
    fun v => by qrc

/-! ## 2. Rounding -/

/-- `n/(D+1)`. -/
abbrev qU (D : ℕ) (n : ℤ) : Q := ⟨n, D + 1, Nat.succ_pos D⟩

/-- `⌊x/(d+1)⌋`. -/
def fdU (x : ℤ) (d : ℕ) : ℤ := x / ((d : ℤ) + 1)

/-- `⌈x/(d+1)⌉`. -/
def cdU (x : ℤ) (d : ℕ) : ℤ := -((-x) / ((d : ℤ) + 1))

theorem fdU_le (x : ℤ) (d : ℕ) : fdU x d * ((d : ℤ) + 1) ≤ x := by
  unfold fdU
  have h1 := Int.emod_add_mul_ediv x ((d : ℤ) + 1)
  have h2 := Int.emod_nonneg x (show ((d : ℤ) + 1) ≠ 0 by omega)
  rw [Int.mul_comm]
  generalize ((d : ℤ) + 1) * (x / ((d : ℤ) + 1)) = P at h1 ⊢
  omega

theorem cdU_ge (x : ℤ) (d : ℕ) : x ≤ cdU x d * ((d : ℤ) + 1) := by
  have h := fdU_le (-x) d
  unfold cdU
  unfold fdU at h
  rw [Int.neg_mul]
  generalize -x / ((d : ℤ) + 1) * ((d : ℤ) + 1) = P at h ⊢
  omega

theorem fdU_nonneg {x : ℤ} (hx : 0 ≤ x) (d : ℕ) : 0 ≤ fdU x d :=
  Int.ediv_nonneg hx (by omega)

/-- `⌊x/(d+1)⌋/(D+1) ≤ x/((d+1)(D+1))`. -/
theorem fdU_q (x : ℤ) (d D : ℕ) :
    Q.Le (qU D (fdU x d)) ⟨x, (d + 1) * (D + 1), Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos D)⟩ := by
  show fdU x d * (((d + 1) * (D + 1) : ℕ) : ℤ) ≤ x * ((D + 1 : ℕ) : ℤ)
  have h := Int.mul_le_mul_of_nonneg_right (fdU_le x d) (show (0 : ℤ) ≤ (D : ℤ) + 1 by omega)
  push_cast
  rw [← Int.mul_assoc]
  exact h

theorem cdU_q (x : ℤ) (d D : ℕ) :
    Q.Le ⟨x, (d + 1) * (D + 1), Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos D)⟩ (qU D (cdU x d)) := by
  show x * ((D + 1 : ℕ) : ℤ) ≤ cdU x d * (((d + 1) * (D + 1) : ℕ) : ℤ)
  have h := Int.mul_le_mul_of_nonneg_right (cdU_ge x d) (show (0 : ℤ) ≤ (D : ℤ) + 1 by omega)
  push_cast
  rw [← Int.mul_assoc]
  exact h

theorem qU_mul_eqv (D : ℕ) (a b : ℤ) :
    Q.Eqv (qU D a * qU D b) ⟨a * b, (D + 1) * (D + 1), Nat.mul_pos (Nat.succ_pos D) (Nat.succ_pos D)⟩ := rfl

theorem qt_mul_eqv (D m : ℕ) (a y : ℤ) :
    Q.Eqv (ofInt a * invSucc m * qU D y) ⟨a * y, (m + 1) * (D + 1), Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos D)⟩ := by
  unfold Q.Eqv ofInt invSucc
  simp only [mul_num, mul_den]
  push_cast
  ring

theorem qU_add_eqv (D : ℕ) (a b : ℤ) : Q.Eqv (qU D (a + b)) (qU D a + qU D b) := by
  unfold Q.Eqv
  simp only [add_num, add_den]
  push_cast
  ring

theorem qU_nonneg {D : ℕ} {a : ℤ} (h : 0 ≤ a) : Q.Le 0 (qU D a) := by
  show (0 : ℤ) * ((D + 1 : ℕ) : ℤ) ≤ a * ((1 : ℕ) : ℤ)
  push_cast
  omega

/-- `ofQ (−q) = −ofQ q`. -/
theorem ofQ_negU (q : Q) : R.Eqv (R.ofQ (-q)) (-R.ofQ q) :=
  RE.eqv [] (e1 := .const (-q)) (e2 := .neg (.const q)) fun v => by qrc

/-- Multiplication by a nonpositive rational reverses `≤`. -/
theorem mul_le_nonposU {t : Q} (ht : Q.Le t 0) {a b : R} (h : R.Le a b) : R.Le (R.ofQ t * b) (R.ofQ t * a) := by
  have ht' : Q.Le 0 (-t) := by
    have h0 : t.num * ((1 : ℕ) : ℤ) ≤ (0 : ℤ) * (t.den : ℤ) := ht
    show (0 : ℤ) * (t.den : ℤ) ≤ -t.num * ((1 : ℕ) : ℤ)
    push_cast at h0 ⊢
    omega
  have h1 := R.mul_le_mul_left' (R.ofQ_le ht') h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv ?_))
  · exact RE.eqv [b] (e1 := .mul (.const t) (.var 0)) (e2 := .neg (.mul (.const (-t)) (.var 0))) fun v => by qrc
  · exact RE.eqv [a] (e1 := .neg (.mul (.const (-t)) (.var 0))) (e2 := .mul (.const t) (.var 0)) fun v => by qrc

/-! ## 3. The head pass -/

/-- The lower head term `⌊c(m+1) Y/(m+1)⌋` over `Y ∈ [pl, ph]`. -/
def loU (a pl ph : ℤ) (m : ℕ) : ℤ := if 0 ≤ a then fdU (a * pl) m else fdU (a * ph) m

/-- The upper head term `⌈c(m+1) Y/(m+1)⌉` over `Y ∈ [pl, ph]`. -/
def hiU (a pl ph : ℤ) (m : ℕ) : ℤ := if 0 ≤ a then cdU (a * ph) m else cdU (a * pl) m

/-- Force `x` to constructor form before continuing with `k`. -/
def frcU {α : Sort _} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | .ofNat n => k (.ofNat n)
  | .negSucc n => k (.negSucc n)

theorem frcU_eq {α : Sort _} (x : ℤ) (k : ℤ → α) : frcU x k = k x := by
  cases x <;> rfl

/-- **The head pass** over `n` terms from `m`, with running values forced to literals. -/
def goU (rl rh : ℤ) (D : ℕ) (tr : BTM ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → ℤ × ℤ × ℤ × ℤ
  | 0, _, pl, ph, sl, sh => (pl, ph, sl, sh)
  | n + 1, m, pl, ph, sl, sh =>
    frcU (tr.get 0 m) fun a => frcU (sl + loU a pl ph m) fun sl' => frcU (sh + hiU a pl ph m) fun sh' =>
      frcU (fdU (pl * rl) D) fun pl' => frcU (cdU (ph * rh) D) fun ph' =>
        goU rl rh D tr n (m + 1) pl' ph' sl' sh'

theorem goU_succ (rl rh : ℤ) (D : ℕ) (tr : BTM ℤ) (n m : ℕ) (pl ph sl sh : ℤ) :
    goU rl rh D tr (n + 1) m pl ph sl sh = goU rl rh D tr n (m + 1) (fdU (pl * rl) D) (cdU (ph * rh) D)
      (sl + loU (tr.get 0 m) pl ph m) (sh + hiU (tr.get 0 m) pl ph m) := by
  show frcU (tr.get 0 m) (fun a => frcU (sl + loU a pl ph m) fun sl' => frcU (sh + hiU a pl ph m) fun sh' =>
      frcU (fdU (pl * rl) D) fun pl' => frcU (cdU (ph * rh) D) fun ph' =>
        goU rl rh D tr n (m + 1) pl' ph' sl' sh') = _
  rw [frcU_eq, frcU_eq, frcU_eq, frcU_eq, frcU_eq]

/-- **The head invariant** at `m`: `pl ≤ (D+1) Yₘ ≤ ph` and `X₀ sl ≤ (D+1) Σ_{i<m} Re fᵢ ≤ X₀ sh`. -/
structure InvU (sc : ScaleE) (c : ℕ → ℤ) (D : ℕ) (m : ℕ) (pl ph sl sh : ℤ) : Prop where
  hpl : 0 ≤ pl
  hyl : R.Le (R.ofQ (qU D pl)) (YU sc m)
  hyh : R.Le (YU sc m) (R.ofQ (qU D ph))
  hsl : R.Le (X0K2 sc * R.ofQ (qU D sl)) (prU sc c m)
  hsh : R.Le (prU sc c m) (X0K2 sc * R.ofQ (qU D sh))

section Pass

variable {sc : ScaleE} {c : ℕ → ℤ} {D : ℕ} {rl rh : ℤ} (hrl0 : 0 ≤ rl)
  (hrl : R.Le (R.ofQ (qU D rl)) (R.exp (-lamS sc))) (hrh : R.Le (R.exp (-lamS sc)) (R.ofQ (qU D rh)))

theorem X0_zeroU (sc : ScaleE) (D : ℕ) : R.Eqv (X0K2 sc * R.ofQ (qU D 0)) (R.ofQ 0) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (show Q.Eqv (qU D 0) 0 from by
    show (0 : ℤ) * ((1 : ℕ) : ℤ) = 0 * ((D + 1 : ℕ) : ℤ); simp))) (RE.eqv [X0K2 sc] (e1 := .mul (.var 0) (.const 0))
      (e2 := .const 0) fun v => by qrc)

include hrl0 hrl hrh in
/-- The invariant at the start of the head. -/
theorem invU_zero : InvU sc c D 0 rl rh 0 0 where
  hpl := hrl0
  hyl := R.le_trans hrl (R.le_of_eqv (R.eqv_symm (YU_zero sc)))
  hyh := R.le_trans (R.le_of_eqv (YU_zero sc)) hrh
  hsl := R.le_of_eqv (X0_zeroU sc D)
  hsh := R.le_of_eqv (R.eqv_symm (X0_zeroU sc D))

/-- The lower bound of one head term. -/
theorem termU_lo {a pl ph : ℤ} (m : ℕ) {Y : R} (hyl : R.Le (R.ofQ (qU D pl)) Y) (hyh : R.Le Y (R.ofQ (qU D ph))) :
    R.Le (R.ofQ (qU D (loU a pl ph m))) (R.ofQ (ofInt a * invSucc m) * Y) := by
  unfold loU
  split
  · rename_i ha
    have ht : Q.Le 0 (ofInt a * invSucc m) := by
      show (0 : ℤ) * ((1 * (m + 1) : ℕ) : ℤ) ≤ a * 1 * ((1 : ℕ) : ℤ); push_cast; omega
    refine R.le_trans (R.ofQ_le (Q.le_of_le_of_eqv (fdU_q (a * pl) m D) (Q.eqv_symm (qt_mul_eqv D m a pl))))
      (R.le_trans (R.le_of_eqv (ofQ_mulG _ _)) (R.mul_le_mul_left' (R.ofQ_le ht) hyl))
  · rename_i ha
    have ht : Q.Le (ofInt a * invSucc m) 0 := by
      show a * 1 * ((1 : ℕ) : ℤ) ≤ (0 : ℤ) * ((1 * (m + 1) : ℕ) : ℤ); push_cast; omega
    refine R.le_trans (R.ofQ_le (Q.le_of_le_of_eqv (fdU_q (a * ph) m D) (Q.eqv_symm (qt_mul_eqv D m a ph))))
      (R.le_trans (R.le_of_eqv (ofQ_mulG _ _)) (mul_le_nonposU ht hyh))

/-- The upper bound of one head term. -/
theorem termU_hi {a pl ph : ℤ} (m : ℕ) {Y : R} (hyl : R.Le (R.ofQ (qU D pl)) Y) (hyh : R.Le Y (R.ofQ (qU D ph))) :
    R.Le (R.ofQ (ofInt a * invSucc m) * Y) (R.ofQ (qU D (hiU a pl ph m))) := by
  unfold hiU
  split
  · rename_i ha
    have ht : Q.Le 0 (ofInt a * invSucc m) := by
      show (0 : ℤ) * ((1 * (m + 1) : ℕ) : ℤ) ≤ a * 1 * ((1 : ℕ) : ℤ); push_cast; omega
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le ht) hyh) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulG _ _)))
      (R.ofQ_le (Q.le_of_eqv_of_le (Q.eqv_symm (qt_mul_eqv D m a ph)) (cdU_q (a * ph) m D))))
  · rename_i ha
    have ht : Q.Le (ofInt a * invSucc m) 0 := by
      show a * 1 * ((1 : ℕ) : ℤ) ≤ (0 : ℤ) * ((1 * (m + 1) : ℕ) : ℤ); push_cast; omega
    refine R.le_trans (mul_le_nonposU ht hyl) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulG _ _)))
      (R.ofQ_le (Q.le_of_eqv_of_le (Q.eqv_symm (qt_mul_eqv D m a pl)) (cdU_q (a * pl) m D))))

theorem sumU_split (X : R) (D : ℕ) (s t : ℤ) :
    R.Eqv (X * R.ofQ (qU D (s + t))) (X * R.ofQ (qU D s) + X * R.ofQ (qU D t)) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.ofQ_eqv (qU_add_eqv D s t)) (ofQ_addC _ _)))
    (RE.eqv [X, R.ofQ (qU D s), R.ofQ (qU D t)] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) fun v => by qrc)

include hrl0 hrl hrh in
/-- **One step of the pass** preserves the invariant. -/
theorem invU_step {m : ℕ} {pl ph sl sh a : ℤ} (hI : InvU sc c D m pl ph sl sh) (ha : c (m + 1) = a) :
    InvU sc c D (m + 1) (fdU (pl * rl) D) (cdU (ph * rh) D) (sl + loU a pl ph m) (sh + hiU a pl ph m) := by
  have hX0 := X0_nnK2 sc
  have hE0 := R.exp_nonneg (-lamS sc)
  have hY0 : R.Le (R.ofQ 0) (YU sc m) := R.exp_nonneg _
  have hrl0' : R.Le (R.ofQ 0) (R.ofQ (qU D rl)) := R.ofQ_le (qU_nonneg hrl0)
  have hph0 : R.Le (R.ofQ 0) (R.ofQ (qU D ph)) := R.le_trans hY0 hI.hyh
  have hf : R.Eqv (fK2 sc c m).re (X0K2 sc * (R.ofQ (ofInt a * invSucc m) * YU sc m)) := by
    have h := f_reK2 sc c m
    rw [ha] at h
    exact h
  refine ⟨fdU_nonneg (Int.mul_nonneg hI.hpl hrl0) D, ?_, ?_, ?_, ?_⟩
  · refine R.le_trans (R.ofQ_le (Q.le_of_le_of_eqv (fdU_q (pl * rl) D D) (Q.eqv_symm (qU_mul_eqv D pl rl))))
      (R.le_trans (R.le_of_eqv (ofQ_mulG _ _)) (R.le_trans (rmul_le2 hI.hyl hrl hY0 hrl0')
        (R.le_of_eqv (R.eqv_symm (YU_succ sc m)))))
  · refine R.le_trans (R.le_of_eqv (YU_succ sc m)) (R.le_trans (rmul_le2 hI.hyh hrh hph0 hE0)
      (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulG _ _)))
        (R.ofQ_le (Q.le_of_eqv_of_le (Q.eqv_symm (qU_mul_eqv D ph rh)) (cdU_q (ph * rh) D D)))))
  · refine R.le_trans (R.le_of_eqv (sumU_split _ D sl _)) (R.le_trans (R.add_le_add hI.hsl
      (R.mul_le_mul_left' hX0 (termU_lo m hI.hyl hI.hyh))) (R.le_of_eqv ?_))
    exact R.add_respects (R.eqv_refl _) (R.eqv_symm hf)
  · refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add hI.hsh
      (R.mul_le_mul_left' hX0 (termU_hi m hI.hyl hI.hyh))) (R.le_of_eqv (R.eqv_symm (sumU_split _ D sh _))))
    exact R.add_respects (R.eqv_refl _) hf

include hrl0 hrl hrh in
/-- **A pass over a chunk** of the head preserves the invariant (`tr` agrees with `c` on the head). -/
theorem goU_inv {tr : BTM ℤ} {M : ℕ} (ha : ∀ i, i < M → c (i + 1) = tr.get 0 i) :
    ∀ (n m : ℕ) (pl ph sl sh : ℤ), m + n ≤ M → InvU sc c D m pl ph sl sh →
      ∀ {r : ℤ × ℤ × ℤ × ℤ}, goU rl rh D tr n m pl ph sl sh = r →
        InvU sc c D (m + n) r.1 r.2.1 r.2.2.1 r.2.2.2
  | 0, m, pl, ph, sl, sh, _, hI, r, hr => by
    subst hr
    exact hI
  | n + 1, m, pl, ph, sl, sh, hM, hI, r, hr => by
    rw [goU_succ] at hr
    have h := goU_inv ha n (m + 1) _ _ _ _ (by omega) (invU_step hrl0 hrl hrh hI (ha m (by omega))) hr
    rwa [show m + 1 + n = m + (n + 1) by omega] at h

end Pass

/-! ## 4. The tail and the bound -/

section Tail

variable {sc : ScaleE} {c : ℕ → ℤ} {B : ℕ} (hc : CBd c B) {D : ℕ} {rh : ℤ} (hrh0 : 0 ≤ rh)
  (hrh : R.Le (R.exp (-lamS sc)) (R.ofQ (qU D rh))) {Du : Q} (hDu0 : Q.Le 0 Du)
  (hDu : Q.Le (mq B + Du * qU D rh) Du)

theorem coefU_bd (hc : CBd c B) (m : ℕ) :
    Q.Le (ofInt (c (m + 1)) * invSucc m) (mq B) ∧ Q.Le (-mq B) (ofInt (c (m + 1)) * invSucc m) := by
  have hb : (c (m + 1)).natAbs ≤ B * (m + 1) := hc m
  have e : (B : ℤ) * ((1 * (m + 1) : ℕ) : ℤ) = ((B * (m + 1) : ℕ) : ℤ) := by push_cast; ring
  constructor
  · show c (m + 1) * 1 * ((1 : ℕ) : ℤ) ≤ (B : ℤ) * ((1 * (m + 1) : ℕ) : ℤ)
    rw [e]
    generalize B * (m + 1) = K at hb ⊢
    omega
  · show -(B : ℤ) * ((1 * (m + 1) : ℕ) : ℤ) ≤ c (m + 1) * 1 * ((1 : ℕ) : ℤ)
    rw [Int.neg_mul, e]
    generalize B * (m + 1) = K at hb ⊢
    omega

include hc hrh0 hrh hDu0 hDu in
/-- **The tail**: from the invariant at `N`, for every `j`, with `P_j = ph/(D+1) · (rh/(D+1))^j`:
`Y_{N+j} ≤ P_j` and `X₀ (sl − Du ph + Du P_j) ≤ Σ_{i<N+j} Re fᵢ ≤ X₀ (sh + Du ph − Du P_j)`. -/
theorem tailU {N : ℕ} {pl ph sl sh : ℤ} (hI : InvU sc c D N pl ph sl sh) : ∀ j,
    R.Le (YU sc (N + j)) (R.ofQ (qU D ph * pwQ (qU D rh) j)) ∧
    R.Le (prU sc c (N + j)) (X0K2 sc * (R.ofQ (qU D sh + Du * qU D ph) +
      -(R.ofQ Du * R.ofQ (qU D ph * pwQ (qU D rh) j)))) ∧
    R.Le (X0K2 sc * (R.ofQ (qU D sl + -(Du * qU D ph)) + R.ofQ Du * R.ofQ (qU D ph * pwQ (qU D rh) j)))
      (prU sc c (N + j))
  | 0 => by
    have e1 : R.Eqv (R.ofQ (qU D ph * pwQ (qU D rh) 0)) (R.ofQ (qU D ph)) :=
      R.ofQ_eqv (by
        show Q.Eqv (qU D ph * 1) (qU D ph)
        unfold Q.Eqv
        simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
        push_cast; ring)
    refine ⟨R.le_trans hI.hyh (R.le_of_eqv (R.eqv_symm e1)), R.le_trans hI.hsh (R.le_of_eqv ?_),
      R.le_trans (R.le_of_eqv ?_) hI.hsl⟩
    · refine R.mul_respects (R.eqv_refl _) (R.eqv_trans ?_ (R.add_respects (R.eqv_symm (ofQ_addC _ _))
        (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm e1)))))
      exact R.eqv_trans (RE.eqv [R.ofQ (qU D sh), R.ofQ Du, R.ofQ (qU D ph)] (e1 := .var 0)
        (e2 := .add (.add (.var 0) (.mul (.var 1) (.var 2))) (.neg (.mul (.var 1) (.var 2)))) fun v => by qrc)
        (R.add_respects (R.add_respects (R.eqv_refl _) (ofQ_mulC _ _)) (R.eqv_refl _))
    · refine R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.add_respects (ofQ_addC _ _)
        (R.mul_respects (R.eqv_refl _) e1)) ?_)
      refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.eqv_trans (ofQ_negU _)
        (R.neg_respects (R.eqv_symm (ofQ_mulC _ _))))) (R.eqv_refl _)) ?_
      exact RE.eqv [R.ofQ (qU D sl), R.ofQ Du, R.ofQ (qU D ph)]
        (e1 := .add (.add (.var 0) (.neg (.mul (.var 1) (.var 2)))) (.mul (.var 1) (.var 2))) (e2 := .var 0)
        fun v => by qrc
  | j + 1 => by
    obtain ⟨hY, hU, hL⟩ := tailU hI j
    have hX0 := X0_nnK2 sc
    have hY0 : R.Le (R.ofQ 0) (YU sc (N + j)) := R.exp_nonneg _
    have hP0 : R.Le (R.ofQ 0) (R.ofQ (qU D ph * pwQ (qU D rh) j)) := R.le_trans hY0 hY
    have eP : R.Eqv (R.ofQ (qU D ph * pwQ (qU D rh) (j + 1)))
        (R.ofQ (qU D ph * pwQ (qU D rh) j) * R.ofQ (qU D rh)) :=
      R.eqv_trans (R.ofQ_eqv (show Q.Eqv (qU D ph * pwQ (qU D rh) (j + 1)) ((qU D ph * pwQ (qU D rh) j) * qU D rh)
        from by
        show Q.Eqv (qU D ph * (pwQ (qU D rh) j * qU D rh)) ((qU D ph * pwQ (qU D rh) j) * qU D rh)
        generalize pwQ (qU D rh) j = P
        unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; ring)) (ofQ_mulG _ _)
    have hf : R.Eqv (fK2 sc c (N + j)).re
        (X0K2 sc * (R.ofQ (ofInt (c (N + j + 1)) * invSucc (N + j)) * YU sc (N + j))) := f_reK2 sc c (N + j)
    obtain ⟨hb1, hb2⟩ := coefU_bd hc (N + j)
    have hB0 : Q.Le 0 (mq B) := ofInt_nonneg _
    -- |t Y| ≤ B P
    have ht1 : R.Le (R.ofQ (ofInt (c (N + j + 1)) * invSucc (N + j)) * YU sc (N + j))
        (R.ofQ (mq B) * R.ofQ (qU D ph * pwQ (qU D rh) j)) :=
      R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hb1) hY0) (R.mul_le_mul_left' (R.ofQ_le hB0) hY)
    have ht2 : R.Le (-(R.ofQ (mq B) * R.ofQ (qU D ph * pwQ (qU D rh) j)))
        (R.ofQ (ofInt (c (N + j + 1)) * invSucc (N + j)) * YU sc (N + j)) := by
      have hnB : Q.Le (-mq B) 0 := by
        show -(B : ℤ) * ((1 : ℕ) : ℤ) ≤ (0 : ℤ) * ((1 : ℕ) : ℤ); push_cast; omega
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (mul_le_nonposU hnB hY) (R.mul_le_mul_nonneg (R.ofQ_le hb2) hY0))
      exact RE.eqv [R.ofQ (qU D ph * pwQ (qU D rh) j)] (e1 := .neg (.mul (.const (mq B)) (.var 0)))
        (e2 := .mul (.const (-mq B)) (.var 0)) fun v => by qrc
    -- (B + Du r) P ≤ Du P
    have hk : R.Le ((R.ofQ (mq B) + R.ofQ Du * R.ofQ (qU D rh)) * R.ofQ (qU D ph * pwQ (qU D rh) j))
        (R.ofQ Du * R.ofQ (qU D ph * pwQ (qU D rh) j)) :=
      R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (R.add_respects (R.eqv_refl _) (ofQ_mulC _ _)))
        (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_addC _ _))) (R.ofQ_le hDu))) hP0
    rw [show N + (j + 1) = N + j + 1 by omega]
    refine ⟨R.le_trans (R.le_of_eqv (YU_succ sc (N + j))) (R.le_trans (rmul_le2 hY hrh hP0 (R.exp_nonneg _))
      (R.le_of_eqv (R.eqv_symm eP))), ?_, ?_⟩
    · show R.Le (prU sc c (N + j) + (fK2 sc c (N + j)).re) _
      have hfu : R.Le (fK2 sc c (N + j)).re (X0K2 sc * (R.ofQ (mq B) * R.ofQ (qU D ph * pwQ (qU D rh) j))) :=
        R.le_trans (R.le_of_eqv hf) (R.mul_le_mul_left' hX0 ht1)
      have hs := R.add_le_add hU hfu
      generalize R.ofQ (qU D sh + Du * qU D ph) = H at hs ⊢
      refine R.le_trans hs ?_
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' hX0 (R.add_le_add (R.le_refl
        (H + -(R.ofQ Du * (R.ofQ (qU D ph * pwQ (qU D rh) j) * R.ofQ (qU D rh))))) (R.add_le_add hk
          (R.le_refl (-(R.ofQ Du * R.ofQ (qU D ph * pwQ (qU D rh) j))))))) (R.le_of_eqv ?_))
      · exact RE.eqv [X0K2 sc, H, R.ofQ Du, R.ofQ (qU D ph * pwQ (qU D rh) j), R.ofQ (qU D rh), R.ofQ (mq B)]
          (e1 := .add (.mul (.var 0) (.add (.var 1) (.neg (.mul (.var 2) (.var 3)))))
            (.mul (.var 0) (.mul (.var 5) (.var 3))))
          (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.mul (.var 2) (.mul (.var 3) (.var 4)))))
            (.add (.mul (.add (.var 5) (.mul (.var 2) (.var 4))) (.var 3)) (.neg (.mul (.var 2) (.var 3))))))
          fun v => by qrc
      · refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
          (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm eP)))))
        exact RE.eqv [X0K2 sc, H, R.ofQ Du, R.ofQ (qU D ph * pwQ (qU D rh) j), R.ofQ (qU D rh)]
          (e1 := .mul (.var 0) (.add (.add (.var 1) (.neg (.mul (.var 2) (.mul (.var 3) (.var 4)))))
            (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.var 2) (.var 3))))))
          (e2 := .mul (.var 0) (.add (.var 1) (.neg (.mul (.var 2) (.mul (.var 3) (.var 4)))))) fun v => by qrc
    · show R.Le _ (prU sc c (N + j) + (fK2 sc c (N + j)).re)
      have hfl : R.Le (X0K2 sc * -(R.ofQ (mq B) * R.ofQ (qU D ph * pwQ (qU D rh) j))) (fK2 sc c (N + j)).re :=
        R.le_trans (R.mul_le_mul_left' hX0 ht2) (R.le_of_eqv (R.eqv_symm hf))
      have hs := R.add_le_add hL hfl
      generalize R.ofQ (qU D sl + -(Du * qU D ph)) = L at hs ⊢
      refine R.le_trans ?_ hs
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' hX0 (R.add_le_add (R.le_refl
        (L + R.ofQ Du * (R.ofQ (qU D ph * pwQ (qU D rh) j) * R.ofQ (qU D rh)))) (R.neg_le_neg (R.add_le_add hk
          (R.le_refl (-(R.ofQ Du * R.ofQ (qU D ph * pwQ (qU D rh) j)))))))) (R.le_of_eqv ?_))
      · refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
          (R.mul_respects (R.eqv_refl _) eP))) ?_
        exact RE.eqv [X0K2 sc, L, R.ofQ Du, R.ofQ (qU D ph * pwQ (qU D rh) j), R.ofQ (qU D rh)]
          (e1 := .mul (.var 0) (.add (.var 1) (.mul (.var 2) (.mul (.var 3) (.var 4)))))
          (e2 := .mul (.var 0) (.add (.add (.var 1) (.mul (.var 2) (.mul (.var 3) (.var 4))))
            (.neg (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.var 2) (.var 3))))))) fun v => by qrc
      · exact RE.eqv [X0K2 sc, L, R.ofQ Du, R.ofQ (qU D ph * pwQ (qU D rh) j), R.ofQ (qU D rh), R.ofQ (mq B)]
          (e1 := .mul (.var 0) (.add (.add (.var 1) (.mul (.var 2) (.mul (.var 3) (.var 4))))
            (.neg (.add (.mul (.add (.var 5) (.mul (.var 2) (.var 4))) (.var 3)) (.neg (.mul (.var 2) (.var 3)))))))
          (e2 := .add (.mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3))))
            (.mul (.var 0) (.neg (.mul (.var 5) (.var 3)))))
          fun v => by qrc

end Tail

/-- `x + −y ≤ x` for `y ≥ 0`. -/
theorem add_neg_leU {x y : R} (hy : R.Le (R.ofQ 0) y) : R.Le (x + -y) x :=
  R.le_trans (R.add_le_add (R.le_refl x) (R.neg_le_neg hy)) (R.le_of_eqv (RE.eqv [x]
    (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc))

/-- `x ≤ x + y` for `y ≥ 0`. -/
theorem le_add_nnU {x y : R} (hy : R.Le (R.ofQ 0) y) : R.Le x (x + y) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
    (R.add_le_add (R.le_refl x) hy)

/-- **`|Re Λ(1)| ≤ δ`** at an arbitrary scale, from the head invariant at `N` (`InvU`), the tail constant
`Du ≥ B + Du·r` and four rational checks (`H = sh + Du·ph`, `L = sl − Du·ph` over `D + 1`). -/
theorem lamU_abs_le (sc : ScaleE) {Ki : Nat} (hinv : R.Le (R.ofQ (invSucc Ki)) (R.exp (-sc.ℓ))) {c : ℕ → ℤ} {B : ℕ}
    (hc : CBd c B) {D : ℕ} {rh : ℤ} (hrh0 : 0 ≤ rh) (hrh : R.Le (R.exp (-lamS sc)) (R.ofQ (qU D rh)))
    {xH : Q} (hX : R.Le (X0K2 sc) (R.ofQ xH)) {N : ℕ} {pl ph sl sh : ℤ} (hI : InvU sc c D N pl ph sl sh)
    {Du δ : Q} (hDu0 : Q.Le 0 Du) (hDu : Q.Le (mq B + Du * qU D rh) Du)
    (hH : Q.Le 0 (qU D sh + Du * qU D ph)) (hL : Q.Le (qU D sl + -(Du * qU D ph)) 0)
    (hδH : Q.Le (xH * (qU D sh + Du * qU D ph) + xH * (qU D sh + Du * qU D ph)) δ)
    (hδL : Q.Le (-δ) (xH * (qU D sl + -(Du * qU D ph)) + xH * (qU D sl + -(Du * qU D ph)))) :
    R.Le (R.abs (LamPE sc 1 c hc oneB).re) (R.ofQ δ) := by
  have hT := tailU hc hrh0 hrh hDu0 hDu hI
  have hX0 := X0_nnK2 sc
  have hDP : ∀ j, R.Le (R.ofQ 0) (R.ofQ Du * R.ofQ (qU D ph * pwQ (qU D rh) j)) := fun j =>
    R.mul_nonneg (R.ofQ_le hDu0) (R.le_trans (R.exp_nonneg _) (hT j).1)
  have hup : ∀ n, N ≤ n → R.Le (prU sc c n) (X0K2 sc * R.ofQ (qU D sh + Du * qU D ph)) := fun n hn => by
    obtain ⟨j, rfl⟩ : ∃ j, n = N + j := ⟨n - N, by omega⟩
    exact R.le_trans (hT j).2.1 (R.mul_le_mul_left' hX0 (add_neg_leU (hDP j)))
  have hlo : ∀ n, N ≤ n → R.Le (X0K2 sc * R.ofQ (qU D sl + -(Du * qU D ph))) (prU sc c n) := fun n hn => by
    obtain ⟨j, rfl⟩ : ∃ j, n = N + j := ⟨n - N, by omega⟩
    exact R.le_trans (R.mul_le_mul_left' hX0 (le_add_nnU (hDP j))) (hT j).2.2
  have hPu : R.Le (PZ41 c hc sc.ℓ (R.ofQ 0)).re (R.ofQ xH * R.ofQ (qU D sh + Du * qU D ph)) := by
    refine R.le_trans (dLim_re_leU _ N fun n hn => R.le_trans (R.le_of_eqv (dsum_prU sc c n))
      (hup (n + 1) (by omega))) (R.mul_le_mul_nonneg hX (R.ofQ_le hH))
  have hPl : R.Le (R.ofQ xH * R.ofQ (qU D sl + -(Du * qU D ph))) (PZ41 c hc sc.ℓ (R.ofQ 0)).re := by
    refine R.le_trans ?_ (dLim_re_ge _ N fun n hn => R.le_trans (hlo (n + 1) (by omega))
      (R.le_of_eqv (R.eqv_symm (dsum_prU sc c n))))
    exact R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (mul_le_nonposU hL hX) (R.le_of_eqv (R.mul_comm _ _)))
  have e := lamU_re sc hinv c hc
  generalize (PZ41 c hc sc.ℓ (R.ofQ 0)).re = P at hPu hPl e
  generalize (LamPE sc 1 c hc oneB).re = Λ at e ⊢
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.add_le_add hPu hPu) (R.le_trans (R.le_of_eqv ?_)
      (R.ofQ_le hδH)))
    exact R.eqv_trans (R.add_respects (ofQ_mulC _ _) (ofQ_mulC _ _)) (R.eqv_symm (ofQ_addC _ _))
  · refine R.le_trans (R.neg_le_neg (R.le_trans (R.le_trans (R.le_of_eqv ?_) (R.add_le_add hPl hPl))
      (R.le_of_eqv (R.eqv_symm e)))) (R.le_trans (R.neg_le_neg (R.ofQ_le hδL)) (R.le_of_eqv ?_))
    · exact R.eqv_trans (ofQ_addC _ _) (R.add_respects (R.eqv_symm (ofQ_mulC _ _)) (R.eqv_symm (ofQ_mulC _ _)))
    · exact R.eqv_trans (R.neg_respects (ofQ_negU δ)) (RE.eqv [R.ofQ δ] (e1 := .neg (.neg (.var 0)))
        (e2 := .var 0) fun v => by qrc)

/-! ## 5. The scale `scC p` -/

/-- `e^{lB} ≤ bH` from `π ≤ 2·qpiU2`. -/
theorem expLB_leU {bH : Q} (h0 : 0 < bH.num)
    (hq : Q.Le (⟨1, 8, by decide⟩ * ((qpiU2 + qpiU2) * (qpiU2 + qpiU2))) (bH * bH)) : R.Le (R.exp lB) (R.ofQ bH) := by
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (ofInt_nonneg 3)) three_le_pi
  have hpp : R.Le (R.pi * R.pi) (R.ofQ (qpiU2 + qpiU2) * R.ofQ (qpiU2 + qpiU2)) :=
    rmul_le2 pi_le_cert2 pi_le_cert2 (R.ofQ_le (by decide)) hpi0
  have h8 : R.Le (R.ofQ (mq 8) * (R.exp lB * R.exp lB)) (R.ofQ (qpiU2 + qpiU2) * R.ofQ (qpiU2 + qpiU2)) :=
    R.le_trans (R.le_of_eqv expLB_sq) hpp
  have hq8 := R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 ⟨1, 8, by decide⟩ by unfold Q.Le; decide)) h8
  refine R.le_of_sq_le_q h0 (R.exp_nonneg _) (R.le_trans (R.le_of_eqv ?_) (R.le_trans hq8
    (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.ofQ_le hq) (R.le_of_eqv ?_)))))
  · exact RE.eqv [R.exp lB] (e1 := .mul (.var 0) (.var 0))
      (e2 := .mul (.const ⟨1, 8, by decide⟩) (.mul (.const (mq 8)) (.mul (.var 0) (.var 0)))) fun v => by qrc
  · generalize qpiU2 + qpiU2 = P
    generalize (⟨1, 8, by decide⟩ : Q) = c
    exact RE.eqv [] (e1 := .mul (.const c) (.mul (.const P) (.const P)))
      (e2 := .const (c * (P * P))) fun _ => Q.eqv_refl _
  · exact RE.eqv [] (e1 := .const (bH * bH)) (e2 := .mul (.const bH) (.const bH)) fun _ => Q.eqv_refl _

/-- `bL ≤ e^{lB}` from `2·qpiL2 ≤ π`. -/
theorem expLB_geU {bL : Q} (h0 : 0 < bL.num)
    (hq : Q.Le (mq 8 * (bL * bL)) ((qpiL2 + qpiL2) * (qpiL2 + qpiL2))) : R.Le (R.ofQ bL) (R.exp lB) := by
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (ofInt_nonneg 3)) three_le_pi
  have hpp : R.Le (R.ofQ (qpiL2 + qpiL2) * R.ofQ (qpiL2 + qpiL2)) (R.pi * R.pi) :=
    rmul_le2 pi_ge_cert2 pi_ge_cert2 hpi0 (R.ofQ_le (by decide))
  have h1 : R.Le (R.ofQ (mq 8 * (bL * bL))) (R.ofQ (mq 8) * (R.exp lB * R.exp lB)) :=
    R.le_trans (R.ofQ_le hq) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulC _ _)))
      (R.le_trans hpp (R.le_of_eqv (R.eqv_symm expLB_sq))))
  have h2 := R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 ⟨1, 8, by decide⟩ by unfold Q.Le; decide)) h1
  refine R.ge_of_sq_ge_q h0 (R.exp_nonneg _) (R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_of_eqv ?_)))
  · exact RE.eqv [] (e1 := .mul (.const bL) (.const bL))
      (e2 := .mul (.const ⟨1, 8, by decide⟩) (.const (mq 8 * (bL * bL)))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; ring
  · exact RE.eqv [R.exp lB] (e1 := .mul (.const ⟨1, 8, by decide⟩) (.mul (.const (mq 8)) (.mul (.var 0) (.var 0))))
      (e2 := .mul (.var 0) (.var 0)) fun v => by qrc

/-- **The decidable data of the scale `scC p`**: `e^ℓ ≤ eH`, `e^{−ℓ} ≤ fH`, `bL ≤ e^{lB} ≤ bH`,
`e^{−lB} ≤ iH`, `X₀ ≤ xH`, `lamL ≤ λ ≤ lamH`, and `rl/(D+1) ≤ e^{−λ} ≤ rh/(D+1)` (Taylor). -/
structure ScUOk (p : ℕ) (h5 : 5 ≤ p) (eH fH bL bH iH xH lamL lamH : Q) (Ki KL KH D : ℕ) (rl rh : ℤ) : Prop where
  hEh0 : 0 < eH.num
  hEh : Q.Le (invSucc 31 * mq (27 * (p * p))) (eH * eH)
  hFh0 : 0 < fH.num
  hFh : Q.Le (qNi p h5 * mq 32) (fH * fH)
  hbL0 : 0 < bL.num
  hbL : Q.Le (mq 8 * (bL * bL)) ((qpiL2 + qpiL2) * (qpiL2 + qpiL2))
  hbH0 : 0 < bH.num
  hbH : Q.Le (⟨1, 8, by decide⟩ * ((qpiU2 + qpiU2) * (qpiU2 + qpiU2))) (bH * bH)
  hiH : Q.Le 1 (iH * bL)
  hiH0 : Q.Le 0 iH
  hxH : Q.Le (eH * iH) xH
  hlamL : Q.Le (lamL * xH) 1
  hlamL0 : Q.Le 0 lamL
  hlamH : Q.Le (bH * fH) lamH
  hKi : Q.Le (invSucc Ki * eH) 1
  hKL : 2 * R.bound (R.ofQ lamL) ≤ KL
  hrh : Q.Le 1 (qU D rh * (tay lamL KL + -(tm (mq (R.bound (R.ofQ lamL))) KL)))
  hrh0 : 0 ≤ rh
  hKH : 2 * R.bound (R.ofQ lamH) ≤ KH
  hrl : Q.Le (qU D rl * (tay lamH KH + tm (mq (R.bound (R.ofQ lamH))) KH)) 1
  hrl0 : 0 ≤ rl

section ScU

variable {p : ℕ} {h5 : 5 ≤ p} {eH fH bL bH iH xH lamL lamH : Q} {Ki KL KH D : ℕ} {rl rh : ℤ}
  (S : ScUOk p h5 eH fH bL bH iH xH lamL lamH Ki KL KH D rl rh)
include S

theorem scU_E : R.Le (R.exp (scC p h5).ℓ) (R.ofQ eH) := E_leG h5 S.hEh0 S.hEh

theorem scU_iota : R.Le (R.exp (-lB)) (R.ofQ iH) := exp_neg_hi (expLB_geU S.hbL0 S.hbL) S.hiH S.hiH0

theorem scU_inv : R.Le (R.ofQ (invSucc Ki)) (R.exp (-(scC p h5).ℓ)) :=
  exp_neg_lo (scU_E S) S.hKi (invSucc_nonneg _)

/-- `X₀ = e^ℓ e^{−lB} ≤ xH`. -/
theorem scU_X : R.Le (X0K2 (scC p h5)) (R.ofQ xH) :=
  R.le_trans (rmul_le2 (scU_E S) (scU_iota S) (R.le_trans (R.exp_nonneg _) (scU_E S)) (R.exp_nonneg _))
    (R.le_trans (R.le_of_eqv (ofQ_mulC _ _)) (R.ofQ_le S.hxH))

/-- `λ ≤ lamH`. -/
theorem scU_lamH : R.Le (lamS (scC p h5)) (R.ofQ lamH) :=
  R.le_trans (rmul_le2 (expLB_leU S.hbH0 S.hbH) (F_leG h5 S.hFh0 S.hFh)
    (R.le_trans (R.exp_nonneg _) (expLB_leU S.hbH0 S.hbH)) (R.exp_nonneg _))
    (R.le_trans (R.le_of_eqv (ofQ_mulC _ _)) (R.ofQ_le S.hlamH))

/-- `lamL ≤ λ`, from `λ X₀ = 1`. -/
theorem scU_lamL : R.Le (R.ofQ lamL) (lamS (scC p h5)) := by
  have hX : R.Le (R.exp ((scC p h5).ℓ + -lB)) (R.ofQ xH) :=
    R.le_trans (R.le_of_eqv (R.exp_add _ _)) (scU_X S)
  refine R.le_trans (exp_neg_lo hX S.hlamL S.hlamL0) (R.le_of_eqv ?_)
  refine R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _)
  exact RE.eqv [(scC p h5).ℓ, lB] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
    (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qrc

theorem scU_rh : R.Le (R.exp (-lamS (scC p h5))) (R.ofQ (qU D rh)) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (scU_lamL S)))
    (exp_neg_hi (R.exp_ofQ_ge lamL S.hKL) S.hrh (qU_nonneg S.hrh0))

theorem scU_rl : R.Le (R.ofQ (qU D rl)) (R.exp (-lamS (scC p h5))) :=
  R.le_trans (exp_neg_lo (R.exp_ofQ_le lamH S.hKH) S.hrl (qU_nonneg S.hrl0))
    (R.exp_mono (R.neg_le_neg (scU_lamH S)))

end ScU

/-! ## 6. The cube sums -/

/-- **`|Re Λ_p(1)| ≤ δ` for `x³ + y³ = p`** (`Λ_p = LamPE (scC p) 1 aₙ(y² + y = x³ + k) (a_kX_bd k)`, the `Λ` of
`hecke_trick_cube_aN` and `cube_der2_apart`), from the scale data, the head invariant and the rational checks. -/
theorem cube_lamU_le {p : ℕ} {h5 : 5 ≤ p} {k : ℤ} {eH fH bL bH iH xH lamL lamH : Q} {Ki KL KH D : ℕ} {rl rh : ℤ}
    (S : ScUOk p h5 eH fH bL bH iH xH lamL lamH Ki KL KH D rl rh) {N : ℕ} {pl ph sl sh : ℤ}
    (hI : InvU (scC p h5) (CF.aN (SX.WXc k)) D N pl ph sl sh) {Du δ : Q} (hDu0 : Q.Le 0 Du)
    (hDu : Q.Le (mq 12 + Du * qU D rh) Du)
    (hH : Q.Le 0 (qU D sh + Du * qU D ph)) (hL : Q.Le (qU D sl + -(Du * qU D ph)) 0)
    (hδH : Q.Le (xH * (qU D sh + Du * qU D ph) + xH * (qU D sh + Du * qU D ph)) δ)
    (hδL : Q.Le (-δ) (xH * (qU D sl + -(Du * qU D ph)) + xH * (qU D sl + -(Du * qU D ph)))) :
    R.Le (R.abs (LamPE (scC p h5) 1 (CF.aN (SX.WXc k)) (a_kX_bd k) oneB).re) (R.ofQ δ) :=
  lamU_abs_le (scC p h5) (scU_inv S) (a_kX_bd k) S.hrh0 (scU_rh S) (scU_X S) hI hDu0 hDu hH hL hδH hδL

/-- **The head invariant for `x³ + y³ = p`**, one more chunk of the pass. -/
theorem cube_invU {p : ℕ} {h5 : 5 ≤ p} {k : ℤ} {eH fH bL bH iH xH lamL lamH : Q} {Ki KL KH D : ℕ} {rl rh : ℤ}
    (S : ScUOk p h5 eH fH bL bH iH xH lamL lamH Ki KL KH D rl rh) {tr : BTM ℤ} {M : ℕ}
    (ha : ∀ i, i < M → CF.aN (SX.WXc k) (i + 1) = tr.get 0 i) {n m : ℕ} {pl ph sl sh : ℤ} (hM : m + n ≤ M)
    (hI : InvU (scC p h5) (CF.aN (SX.WXc k)) D m pl ph sl sh) {r : ℤ × ℤ × ℤ × ℤ}
    (hr : goU rl rh D tr n m pl ph sl sh = r) :
    InvU (scC p h5) (CF.aN (SX.WXc k)) D (m + n) r.1 r.2.1 r.2.2.1 r.2.2.2 :=
  goU_inv S.hrl0 (scU_rl S) (scU_rh S) ha n m pl ph sl sh hM hI hr

/-- The head invariant at the start. -/
theorem cube_invU0 {p : ℕ} {h5 : 5 ≤ p} {k : ℤ} {eH fH bL bH iH xH lamL lamH : Q} {Ki KL KH D : ℕ} {rl rh : ℤ}
    (S : ScUOk p h5 eH fH bL bH iH xH lamL lamH Ki KL KH D rl rh) :
    InvU (scC p h5) (CF.aN (SX.WXc k)) D 0 rl rh 0 0 :=
  invU_zero S.hrl0 (scU_rl S) (scU_rh S)

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.goU_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.goU_inv

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamU_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamU_abs_le

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_lamU_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_lamU_le

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_invU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_invU

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_invU0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_invU0
