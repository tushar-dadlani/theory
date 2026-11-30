import TDLean.Millennium.BSDThetaReg
import TDLean.Constructive.CxSparse
import TDLean.Constructive.CxGamma
import TDLean.Constructive.CxThetaCx
import TDLean.Constructive.CxLineK4
import TDLean.Constructive.CxLchChar
import TDLean.Constructive.CxCircle
import TDLean.Constructive.CxExpLog

/-!
# BSD-3: the theta function of `y² = x³ − x` as a `q`-series, choice-free

In the Constructive tower, for real `λ ≥ 1/(L+1)` and `q^n = e^{−nλ}` (`qe λ n`):

* `Ψ_A(λ) = Σ_{m≥0} (−1)^{m+1} q^{4(m+1)²}` (terms `tA`) and `Ψ_B(λ) = Σ_{m≥0} χ₄(m+1)(m+1) q^{(m+1)²}`
  (terms `tB`): the two one-dimensional factors of `f = η(4τ)²η(8τ)²`, `f = (1 + 2Ψ_A)Ψ_B`
  (`θ_A(8y) = 1 + 2Ψ_A`, `4θ_O(32y) = Ψ_B` at `λ = 2πy`);
* `Σ_n c_n q^n` (terms `tN`, `c_n = thetaCoeff n = aₙ(E)` for `n ≥ 1`, `aN_W32_eq`);
* `qe_dbound`: `|c(n)| ≤ M(n+1)⁶` gives domination `M·10321920(L+1)⁸ (n+1)^{−2}`, from `x⁸ ≤ 8! eˣ`;
* **`theta_qseries`**: `Ψ_B + 2 Ψ_A Ψ_B = Σ_n c_n q^n` — sparse reindexing (`Cx.dLim_sparse`) turns the factors
  into power series in `q`, the Cauchy product (`Cx.cmul_lim`) multiplies them, and the coefficient identity
  `thetaCoeff_reg` (`c_n = regB n + 2 Σ_{d+e=n} regA d regB e`) finishes.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## `q^n` and the exponential bound -/

/-- `q^n = e^{−nλ}`. -/
abbrev qe (lam : R) (n : Nat) : Cx := ofR (R.exp (-(R.ofQ (mq n) * lam)))

theorem qe_norm (lam : R) (n : Nat) :
    R.Eqv (norm (qe lam n)) (R.exp (-(R.ofQ (mq n) * lam))) :=
  R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _))

/-- `q^d q^e = q^{d+e}`. -/
theorem qe_mul (lam : R) (d e : Nat) : Eqv (qe lam d * qe lam e) (qe lam (d + e)) := by
  refine eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (R.eqv_trans
    (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)))
  exact RE.eqv [lam] (e1 := .add (.neg (.mul (.const (mq d)) (.var 0)))
      (.neg (.mul (.const (mq e)) (.var 0))))
    (e2 := .neg (.mul (.const (mq (d + e))) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; ring

/-! ## Degree 8 -/

/-- `e^{−x} x⁸ ≤ 8!` for `x ≥ 0`. -/
theorem exp_neg_pw8 {x : R} (hx : R.Le (R.ofQ 0) x) :
    R.Le (R.exp (-x) * R.pw x 8) (R.ofQ (mq 40320)) := by
  have h := pw_le_fact_exp hx 8
  have e : R.Eqv (R.exp (-x) * R.exp x) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [x]
      (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) fun v => by qrc)) R.exp_zero)
  refine R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) h) (R.le_of_eqv ?_)
  show R.Eqv (R.exp (-x) * (R.ofQ (mq 40320) * R.exp x)) (R.ofQ (mq 40320))
  refine R.eqv_trans (RE.eqv [R.exp (-x), R.exp x]
    (e1 := .mul (.var 0) (.mul (.const (mq 40320)) (.var 1)))
    (e2 := .mul (.const (mq 40320)) (.mul (.var 0) (.var 1))) fun v => by qring)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) e) (RE.eqv []
      (e1 := .mul (.const (mq 40320)) (.const 1)) (e2 := .const (mq 40320)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
        push_cast))

theorem pw8_ofQ (q : Q) : R.Eqv (R.pw (R.ofQ q) 8) (R.ofQ (q * q * q * q * q * q * q * q)) :=
  RE.eqv [] (e1 := .mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.const 1) (.const q)) (.const q))
    (.const q)) (.const q)) (.const q)) (.const q)) (.const q)) (.const q))
    (e2 := .const (q * q * q * q * q * q * q * q)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      push_cast; ring

/-- `(n+2)⁸ e^{−(n+1)λ} ≤ 10321920 (L+1)⁸` for `λ ≥ 1/(L+1)`. -/
theorem pexp_bound8 (L n : Nat) {lam : R} (hl : R.Le (R.ofQ (invSucc L)) lam) :
    R.Le (R.ofQ (mq ((n + 2) ^ 8)) * R.exp (-(R.ofQ (mq (n + 1)) * lam)))
      (R.ofQ (mq (10321920 * (L + 1) ^ 8))) := by
  have hq0 : Q.Le 0 (mq (n + 1) * invSucc L) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hx := R.ofQ_le hq0
  have hE : R.Le (R.exp (-(R.ofQ (mq (n + 1)) * lam))) (R.exp (-(R.ofQ (mq (n + 1) * invSucc L)))) :=
    R.exp_mono (R.neg_le_neg (R.le_of_eqv_of_le (RE.eqv []
      (e1 := .const (mq (n + 1) * invSucc L)) (e2 := .mul (.const (mq (n + 1))) (.const (invSucc L)))
      fun _ => Q.eqv_refl _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hl)))
  have hP := exp_neg_pw8 hx
  have hQ : Q.Le (mq ((n + 2) ^ 8)) (mq (256 * (L + 1) ^ 8) *
      ((mq (n + 1) * invSucc L) * (mq (n + 1) * invSucc L) * (mq (n + 1) * invSucc L) *
        (mq (n + 1) * invSucc L) * (mq (n + 1) * invSucc L) * (mq (n + 1) * invSucc L) *
        (mq (n + 1) * invSucc L) * (mq (n + 1) * invSucc L))) := by
    refine Q.le_trans (ofInt_le (Int.ofNat_le.2 (show (n + 2) ^ 8 ≤ 256 * (n + 1) ^ 8 by
      have : n + 2 ≤ 2 * (n + 1) := by omega
      calc (n + 2) ^ 8 ≤ (2 * (n + 1)) ^ 8 := Nat.pow_le_pow_left this 8
        _ = 256 * (n + 1) ^ 8 := by ring))) (Q.le_of_eqv ?_)
    unfold Q.Eqv mq ofInt invSucc
    simp only [mul_num, mul_den]
    push_cast; ring
  have hR : R.Le (R.ofQ (mq ((n + 2) ^ 8)))
      (R.ofQ (mq (256 * (L + 1) ^ 8)) * R.pw (R.ofQ (mq (n + 1) * invSucc L)) 8) :=
    R.le_of_le_of_eqv (R.ofQ_le hQ) (R.eqv_trans (RE.eqv []
      (e1 := .const (mq (256 * (L + 1) ^ 8) * ((mq (n + 1) * invSucc L) * (mq (n + 1) * invSucc L) *
        (mq (n + 1) * invSucc L) * (mq (n + 1) * invSucc L) * (mq (n + 1) * invSucc L) *
        (mq (n + 1) * invSucc L) * (mq (n + 1) * invSucc L) * (mq (n + 1) * invSucc L))))
      (e2 := .mul (.const (mq (256 * (L + 1) ^ 8))) (.const ((mq (n + 1) * invSucc L) *
        (mq (n + 1) * invSucc L) * (mq (n + 1) * invSucc L) * (mq (n + 1) * invSucc L) *
        (mq (n + 1) * invSucc L) * (mq (n + 1) * invSucc L) * (mq (n + 1) * invSucc L) *
        (mq (n + 1) * invSucc L))))
      fun _ => Q.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (pw8_ofQ _))))
  have hP0 := R.pw_nonneg hx 8
  have hE0 := R.exp_nonneg (-(R.ofQ (mq (n + 1)) * lam))
  generalize R.pw (R.ofQ (mq (n + 1) * invSucc L)) 8 = P at hR hP hP0
  generalize R.exp (-(R.ofQ (mq (n + 1)) * lam)) = E at hE hE0 ⊢
  generalize R.exp (-(R.ofQ (mq (n + 1) * invSucc L))) = X at hE hP
  have hC0 : R.Le (R.ofQ 0) (R.ofQ (mq (256 * (L + 1) ^ 8))) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (R.mul_le_mul_nonneg hR hE0) (R.le_trans (R.mul_le_mul_left'
    (R.mul_nonneg hC0 hP0) hE) (R.le_of_eqv_of_le (RE.eqv [R.ofQ (mq (256 * (L + 1) ^ 8)), P, X]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 2) (.var 1)))
      fun v => by qring) (R.le_trans (R.mul_le_mul_left' hC0 hP) (R.le_of_eqv ?_))))
  exact RE.eqv [] (e1 := .mul (.const (mq (256 * (L + 1) ^ 8))) (.const (mq 40320)))
    (e2 := .const (mq (10321920 * (L + 1) ^ 8))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; ring

/-! ## Domination of `Σ c(n) q^n` -/

theorem norm_ofZ_le {z : Int} {B : Nat} (h : z.natAbs ≤ B) : R.Le (norm (ofZ z)) (R.ofQ (mq B)) :=
  norm_ofR_le (abs_ofQ_le (by
    unfold Q.Le Q.abs mq ofInt
    show (z.natAbs : Int) * ((1 : Nat) : Int) ≤ (B : Int) * ((1 : Nat) : Int)
    omega))

/-- **Domination**: `|c(n)| ≤ M (n+1)⁶`, `c(0) = 0` give `‖c(n) q^n‖ ≤ M·10321920(L+1)⁸ (n+1)^{−2}`. -/
theorem qe_dbound (L : Nat) {lam : R} (hl : R.Le (R.ofQ (invSucc L)) lam) {c : Nat → Int} {M : Nat}
    (hc : ∀ n, (c n).natAbs ≤ M * (n + 1) ^ 6) (h0 : c 0 = 0) :
    DBound (fun n => ofZ (c n) * qe lam n) (M * (10321920 * (L + 1) ^ 8)) 0
  | 0 => by
    show R.Le (norm (ofZ (c 0) * qe lam 0)) _
    rw [h0]
    exact R.le_of_eqv_of_le (norm_respects (eqv_trans (mul_respects (eqv_symm ofZ_zero)
      (eqv_refl _)) (zero_mul_eqv _))) (R.le_trans norm_zero_le' (R.mul_nonneg
        (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)))
  | m + 1 => by
    show R.Le (norm (ofZ (c (m + 1)) * qe lam (m + 1))) _
    have hZ := norm_ofZ_le (hc (m + 1))
    have hB := pexp_bound8 L m hl
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hZ (norm_nonneg _))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (qe_norm lam (m + 1))))
        ?_))
    refine R.le_of_eqv_of_le (RE.eqv [R.exp (-(R.ofQ (mq (m + 1)) * lam))]
      (e1 := .mul (.const (mq (M * (m + 1 + 1) ^ 6))) (.var 0))
      (e2 := .mul (.mul (.const (mq M)) (.const (invSucc (m + 1) * invSucc (m + 1))))
        (.mul (.const (mq ((m + 2) ^ 8))) (.var 0))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
          simp only [mul_num, mul_den]; push_cast; ring) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))) hB) (R.le_of_eqv ?_)
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv (m + 1))))
    exact RE.eqv [] (e1 := .mul (.mul (.const (mq M)) (.const (invSucc (m + 1) * invSucc (m + 1))))
        (.const (mq (10321920 * (L + 1) ^ 8))))
      (e2 := .mul (.const (mq (M * (10321920 * (L + 1) ^ 8))))
        (.const (invSucc (m + 1) * invSucc (m + 1)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
          simp only [mul_num, mul_den]; push_cast; ring

theorem dbound_of_eqv {f g : Nat → Cx} {K j : Nat} (hf : DBound f K j) (h : ∀ n, Eqv (g n) (f n)) :
    DBound g K j := fun n => R.le_of_eqv_of_le (norm_respects (h n)) (hf n)

/-! ## Coefficient bounds and values -/

theorem tcS_natAbs (f : Nat → Int) (B : Nat) : ∀ n, (∀ i, i < n → (f i).natAbs ≤ B) →
    (tcS f n).natAbs ≤ n * B
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    show (tcS f n + f n).natAbs ≤ (n + 1) * B
    have h1 := tcS_natAbs f B n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    have h3 := Int.natAbs_add_le (tcS f n) (f n)
    rw [Nat.succ_mul]; omega

theorem le_pow6 (n : Nat) : n + 1 ≤ (n + 1) ^ 6 := Nat.le_self_pow (by decide) _

theorem chi4N_natAbs (k : Nat) : (chi4N k).natAbs ≤ 1 := by
  unfold chi4N
  by_cases h1 : k % 4 = 1
  · rw [if_pos h1]; decide
  · rw [if_neg h1]
    by_cases h3 : k % 4 = 3
    · rw [if_pos h3]; decide
    · rw [if_neg h3]; decide

theorem regA_bd (d : Nat) : (regA d).natAbs ≤ 1 * (d + 1) ^ 6 := by
  refine Nat.le_trans (tcS_natAbs _ 1 (d + 1) fun c _ => ?_) (by rw [Nat.mul_one, Nat.one_mul]; exact le_pow6 d)
  split
  · rw [Int.natAbs_pow]; show (1 : Nat) ^ c ≤ 1; rw [Nat.one_pow]
  · exact Nat.zero_le _

theorem regB_term (e k : Nat) : (if k ^ 2 = e then chi4N k * k else 0).natAbs ≤ e := by
  split
  · rename_i h
    rw [Int.natAbs_mul]
    have := chi4N_natAbs k
    have hk : k ≤ e := by have := sq_ge_self k; omega
    show (chi4N k).natAbs * k ≤ e
    calc (chi4N k).natAbs * k ≤ 1 * k := Nat.mul_le_mul_right _ this
      _ ≤ e := by omega
  · exact Nat.zero_le _

theorem regB_le (e : Nat) : (regB e).natAbs ≤ (e + 1) * e :=
  tcS_natAbs _ e (e + 1) fun k _ => regB_term e k

theorem regB_bd (e : Nat) : (regB e).natAbs ≤ 1 * (e + 1) ^ 6 := by
  refine Nat.le_trans (regB_le e) ?_
  rw [Nat.one_mul]
  calc (e + 1) * e ≤ (e + 1) * (e + 1) := Nat.mul_le_mul_left _ (Nat.le_succ e)
    _ = (e + 1) ^ 2 := (Nat.pow_two _).symm
    _ ≤ (e + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos e) (by decide)

theorem regConv_bd (n : Nat) : (regConv n).natAbs ≤ 1 * (n + 1) ^ 6 := by
  have hT : ∀ d, d < n + 1 → ∀ e, e < n + 1 →
      (if d + e = n then regA d * regB e else 0).natAbs ≤ (n + 1) * ((n + 1) * n) := by
    intro d hd e he
    split
    · rw [Int.natAbs_mul]
      have hA : (regA d).natAbs ≤ n + 1 := Nat.le_trans (tcS_natAbs _ 1 (d + 1) fun c _ => by
        split
        · rw [Int.natAbs_pow]; show (1 : Nat) ^ c ≤ 1; rw [Nat.one_pow]
        · exact Nat.zero_le _) (by omega)
      have hB : (regB e).natAbs ≤ (n + 1) * n := Nat.le_trans (regB_le e)
        (Nat.mul_le_mul (by omega) (by omega))
      exact Nat.mul_le_mul hA hB
    · exact Nat.zero_le _
  have h1 := tcS_natAbs _ ((n + 1) * ((n + 1) * ((n + 1) * n))) (n + 1) fun d hd =>
    tcS_natAbs _ ((n + 1) * ((n + 1) * n)) (n + 1) fun e he => hT d hd e he
  refine Nat.le_trans h1 ?_
  rw [Nat.one_mul]
  have : n ≤ n + 1 := Nat.le_succ n
  calc (n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * n)))
      ≤ (n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * (n + 1)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)))
    _ = (n + 1) ^ 5 := by ring
    _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)

theorem regConv2_bd (n : Nat) : (2 * regConv n).natAbs ≤ 2 * (n + 1) ^ 6 := by
  rw [Int.natAbs_mul]; have := regConv_bd n; rw [Nat.one_mul] at this
  exact Nat.mul_le_mul (by decide) this

theorem thetaCoeff_bd (n : Nat) : (thetaCoeff n).natAbs ≤ 3 * (n + 1) ^ 6 := by
  rw [thetaCoeff_reg]
  have h1 := regB_bd n; have h2 := regConv2_bd n
  have h3 := Int.natAbs_add_le (regB n) (2 * regConv n)
  omega

theorem regA_zero : regA 0 = 0 := rfl
theorem regB_zero : regB 0 = 0 := rfl
theorem regConv_zero : regConv 0 = 0 := rfl
theorem thetaCoeff_zero : thetaCoeff 0 = 0 := by decide

theorem sq_inj {a b : Nat} (h : a ^ 2 = b ^ 2) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact absurd h (Nat.ne_of_lt (Nat.pow_lt_pow_left hab (by decide)))
  · exact hab
  · exact absurd h (Nat.ne_of_gt (Nat.pow_lt_pow_left hab (by decide)))

theorem regA_at (m : Nat) : regA (4 * (m + 1) ^ 2) = (-1) ^ (m + 1) := by
  have hs := sq_ge_self (m + 1)
  unfold regA
  rw [tcS_one (i0 := m + 1) _ (by omega) (fun c _ hne => if_neg fun h => hne (sq_inj (by omega)))]
  exact if_pos ⟨rfl, Nat.succ_pos m⟩

theorem regA_off {n : Nat} (h : ∀ m, 4 * (m + 1) ^ 2 ≠ n) : regA n = 0 :=
  tcS_zero _ fun c _ => if_neg fun ⟨h1, h2⟩ =>
    h (c - 1) (by rw [show c - 1 + 1 = c by omega]; exact h1)

theorem regB_at (m : Nat) : regB ((m + 1) ^ 2) = chi4N (m + 1) * ((m + 1 : Nat) : Int) := by
  have hs := sq_ge_self (m + 1)
  unfold regB
  rw [tcS_one (i0 := m + 1) _ (by omega) (fun k _ hne => if_neg fun h => hne (sq_inj h))]
  exact if_pos rfl

theorem regB_off {n : Nat} (h : ∀ m, (m + 1) ^ 2 ≠ n) : regB n = 0 :=
  tcS_zero _ fun k _ => by
    split
    · rename_i hk
      rcases k with _ | k
      · rfl
      · exact absurd hk (h k)
    · rfl

/-! ## The series -/

/-- `Ψ_A = Σ_{m≥0} (−1)^{m+1} q^{4(m+1)²}`. -/
abbrev tA (lam : R) (m : Nat) : Cx := ofZ ((-1) ^ (m + 1)) * qe lam (4 * (m + 1) ^ 2)

/-- `Ψ_B = Σ_{m≥0} χ₄(m+1)(m+1) q^{(m+1)²}`. -/
abbrev tB (lam : R) (m : Nat) : Cx := ofZ (chi4N (m + 1) * ((m + 1 : Nat) : Int)) * qe lam ((m + 1) ^ 2)

/-- `Σ_n c_n q^n`. -/
abbrev tN (lam : R) (n : Nat) : Cx := ofZ (thetaCoeff n) * qe lam n

/-- `Ψ_A` as a power series in `q`. -/
abbrev sA (lam : R) (n : Nat) : Cx := ofZ (regA n) * qe lam n

/-- `Ψ_B` as a power series in `q`. -/
abbrev sB (lam : R) (n : Nat) : Cx := ofZ (regB n) * qe lam n

/-- The Cauchy product as a power series. -/
abbrev sC (lam : R) (n : Nat) : Cx := ofZ (regConv n) * qe lam n

theorem ofZ_zero_mul (X : Cx) : Eqv (ofZ 0 * X) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects (eqv_symm ofZ_zero) (eqv_refl _)) (zero_mul_eqv _)

theorem sigA_lt (m : Nat) : 4 * (m + 1) ^ 2 < 4 * (m + 1 + 1) ^ 2 := by
  have := Nat.pow_lt_pow_left (show m + 1 < m + 1 + 1 by omega) (show (2 : Nat) ≠ 0 by decide); omega

theorem sigB_lt (m : Nat) : (m + 1) ^ 2 < (m + 1 + 1) ^ 2 :=
  Nat.pow_lt_pow_left (show m + 1 < m + 1 + 1 by omega) (by decide)

theorem esum_ofZ (z : Nat → Int) (C : Cx) : ∀ m,
    Eqv (esum (fun i => ofZ (z i) * C) m) (ofZ (tcS z m) * C)
  | 0 => eqv_symm (ofZ_zero_mul C)
  | m + 1 => by
    show Eqv (esum (fun i => ofZ (z i) * C) m + ofZ (z m) * C) (ofZ (tcS z m + z m) * C)
    exact eqv_trans (add_respects (esum_ofZ z C m) (eqv_refl _)) (eqv_trans (eqv_symm (rd_alg _ _ _))
      (mul_respects (ofZ_add _ _) (eqv_refl _)))

theorem mm_alg (a b c d : Cx) : Eqv ((a * b) * (c * d)) ((a * c) * (b * d)) :=
  eqv_trans (Cx.mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans
    (eqv_symm (Cx.mul_assoc _ _ _)) (eqv_trans (mul_respects (Cx.mul_comm _ _) (eqv_refl _))
      (Cx.mul_assoc _ _ _)))) (eqv_symm (Cx.mul_assoc _ _ _)))

/-- The Cauchy product of the two power series, termwise. -/
theorem aconv_sAB (lam : R) (n : Nat) : Eqv (aconv (sA lam) (sB lam) n) (sC lam n) := by
  have hT : ∀ d e, Eqv (cond (decide (d + e = n)) (sA lam d * sB lam e) (ofR (R.ofQ 0)))
      (ofZ (if d + e = n then regA d * regB e else 0) * qe lam n) := by
    intro d e
    by_cases h : d + e = n
    · rw [decide_eq_true h, if_pos h]
      show Eqv (sA lam d * sB lam e) _
      subst h
      exact eqv_trans (mm_alg _ _ _ _) (mul_respects (eqv_symm (ofZ_mul _ _)) (qe_mul lam d e))
    · rw [decide_eq_false h, if_neg h]
      exact eqv_symm (ofZ_zero_mul _)
  unfold aconv
  refine eqv_trans (esum_congr (fun d _ => esum_congr (fun e _ => hT d e) _ (Nat.le_refl _)) _
    (Nat.le_refl _)) ?_
  refine eqv_trans (esum_congr (fun d _ => esum_ofZ _ _ _) _ (Nat.le_refl _)) ?_
  exact esum_ofZ _ _ _

theorem sum_term (lam : R) (n : Nat) : Eqv (sB lam n + ofZ 2 * sC lam n) (tN lam n) := by
  show Eqv (ofZ (regB n) * qe lam n + ofZ 2 * (ofZ (regConv n) * qe lam n))
    (ofZ (thetaCoeff n) * qe lam n)
  rw [thetaCoeff_reg]
  exact eqv_trans (add_respects (eqv_refl _) (eqv_trans (eqv_symm (Cx.mul_assoc _ _ _))
    (mul_respects (eqv_symm (ofZ_mul _ _)) (eqv_refl _)))) (eqv_trans (eqv_symm (rd_alg _ _ _))
      (mul_respects (ofZ_add _ _) (eqv_refl _)))

theorem two_sC (lam : R) (n : Nat) :
    Eqv (ofZ 2 * sC lam n) (ofZ (2 * regConv n) * qe lam n) :=
  eqv_trans (eqv_symm (Cx.mul_assoc _ _ _)) (mul_respects (eqv_symm (ofZ_mul _ _)) (eqv_refl _))

/-- **The theta function of `y² = x³ − x` as a `q`-series**: for real `λ ≥ 1/(L+1)` and `q = e^{−λ}`,
  `Ψ_B + 2 Ψ_A Ψ_B = Σ_{n≥0} c_n q^n`, i.e. `(1 + 2Σ_{c≥1}(−1)^c q^{4c²}) · Σ_{k≥1} χ₄(k) k q^{k²}
  = Σ_n aₙ q^n` (any dominations of the three series). -/
theorem theta_qseries (L : Nat) {lam : R} (hl : R.Le (R.ofQ (invSucc L)) lam)
    {KA jA KB jB KN jN : Nat} (hA : DBound (tA lam) KA jA) (hB : DBound (tB lam) KB jB)
    (hN : DBound (tN lam) KN jN) :
    Eqv (dLim (tB lam) hB + ofZ 2 * (dLim (tA lam) hA * dLim (tB lam) hB)) (dLim (tN lam) hN) := by
  have hsA : DBound (sA lam) _ 0 := qe_dbound L hl regA_bd regA_zero
  have hsB : DBound (sB lam) _ 0 := qe_dbound L hl regB_bd regB_zero
  have hsC : DBound (sC lam) _ 0 := qe_dbound L hl regConv_bd regConv_zero
  have hC : DBound (aconv (sA lam) (sB lam)) _ 0 := dbound_of_eqv hsC (aconv_sAB lam)
  have h2 : DBound (fun n => ofZ 2 * sC lam n) _ 0 :=
    dbound_of_eqv (qe_dbound L hl (c := fun n => 2 * regConv n) regConv2_bd (by rfl)) (two_sC lam)
  have hS : DBound (fun n => sB lam n + ofZ 2 * sC lam n) _ 0 :=
    dbound_of_eqv (qe_dbound L hl thetaCoeff_bd thetaCoeff_zero) (sum_term lam)
  have eA : Eqv (dLim (tA lam) hA) (dLim (sA lam) hsA) :=
    dLim_sparse (σ := fun m => 4 * (m + 1) ^ 2) sigA_lt hsA hA
      (fun m => by show Eqv (ofZ _ * _) (ofZ (regA _) * _); rw [regA_at]; exact eqv_refl _)
      (fun n hn => by show Eqv (ofZ (regA n) * _) _; rw [regA_off hn]; exact ofZ_zero_mul _)
  have eB : Eqv (dLim (tB lam) hB) (dLim (sB lam) hsB) :=
    dLim_sparse (σ := fun m => (m + 1) ^ 2) sigB_lt hsB hB
      (fun m => by show Eqv (ofZ _ * _) (ofZ (regB _) * _); rw [regB_at]; exact eqv_refl _)
      (fun n hn => by show Eqv (ofZ (regB n) * _) _; rw [regB_off hn]; exact ofZ_zero_mul _)
  have eP : Eqv (dLim (sA lam) hsA * dLim (sB lam) hsB) (dLim (aconv (sA lam) (sB lam)) hC) :=
    cmul_lim hsA hsB hC
  have eC : Eqv (dLim (aconv (sA lam) (sB lam)) hC) (dLim (sC lam) hsC) :=
    dLim_congr _ _ (aconv_sAB lam)
  have e2 := dLim_cmul (ofZ 2) hsC h2
  have eS := dLim_add hsB h2 hS
  have eN : Eqv (dLim (tN lam) hN) (dLim (fun n => sB lam n + ofZ 2 * sC lam n) hS) :=
    dLim_congr _ _ fun n => eqv_symm (sum_term lam n)
  refine eqv_trans (add_respects eB (mul_respects (eqv_refl _) (mul_respects eA eB))) ?_
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans eP eC))) ?_
  refine eqv_trans (add_respects (eqv_refl _) (eqv_symm e2)) ?_
  exact eqv_trans (eqv_symm eS) (eqv_symm eN)

end TDLean.Millennium.BSD.CF
