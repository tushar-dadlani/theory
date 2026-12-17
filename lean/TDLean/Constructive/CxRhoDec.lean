/-
  TDLean.Constructive.CxRhoDec -- **A6a (Selberg): splitting off the `S`-part of an integer**.

  For a set `S` of prime indices: `n = sPart n · cPart n` with `sPart n` `S`-smooth and `cPart n` coprime to `S` (`sPart_mul_cPart`), and
  the splitting is unique (`split_unique`). Hence finite sums reindex: `Σ_{n ≤ X} G(n) = Σ_{d,e ≤ X}
  [d S-smooth, e S-coprime, de ≤ X] G(de)` (`sum_split`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLem13D
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q TDLean.Factor TDLean.Factor.FactorGraph

set_option linter.unusedSimpArgs false

namespace Cx

/-- `S`-smooth: no exponent outside `S`. -/
abbrev Smooth (S : Nat → Bool) (n : Nat) : Prop := ∀ i, S i = false → FactorGraph.exp (ofNat n) i = 0

/-- Coprime to `S`: no exponent in `S`. -/
abbrev Cop (S : Nat → Bool) (n : Nat) : Prop := ∀ i, S i = true → FactorGraph.exp (ofNat n) i = 0

/-- The `S`-part. -/
def sPart (S : Nat → Bool) (n : Nat) : Nat := eval (gOf n (fun i => if S i then FactorGraph.exp (ofNat n) i else 0))

/-- The part coprime to `S`. -/
def cPart (S : Nat → Bool) (n : Nat) : Nat := eval (gOf n (fun i => if S i then 0 else FactorGraph.exp (ofNat n) i))

theorem exp_ofNat_eval (g : FactorGraph) (i : Nat) : FactorGraph.exp (ofNat (eval g)) i = FactorGraph.exp g i := by
  rw [ZGraph.ofNat_eval]

theorem sPart_mul_cPart (S : Nat → Bool) {n : Nat} (hn : 0 < n) : sPart S n * cPart S n = n := by
  unfold sPart cPart
  rw [← eval_mul]
  conv => rhs; rw [← eval_ofNat n hn]
  congr 1
  refine ext fun i => ?_
  rw [exp_mul', exp_gOf, exp_gOf]
  by_cases hi : i < n
  · rw [if_pos hi, if_pos hi]; split <;> omega
  · rw [if_neg hi, if_neg hi, ofNat_stage hn i (by omega)]

theorem sPart_smooth (S : Nat → Bool) (n : Nat) : Smooth S (sPart S n) := fun i hi => by
  unfold sPart; rw [exp_ofNat_eval, exp_gOf]
  by_cases h : i < n
  · rw [if_pos h, if_neg (by rw [hi]; decide)]
  · rw [if_neg h]

theorem cPart_cop (S : Nat → Bool) (n : Nat) : Cop S (cPart S n) := fun i hi => by
  unfold cPart; rw [exp_ofNat_eval, exp_gOf]
  by_cases h : i < n
  · rw [if_pos h, if_pos hi]
  · rw [if_neg h]

theorem ofNat_mul' {m n : Nat} (hm : 0 < m) (hn : 0 < n) (i : Nat) :
    FactorGraph.exp (ofNat (m * n)) i = FactorGraph.exp (ofNat m) i + FactorGraph.exp (ofNat n) i := by
  rw [ofNat_mul hm hn, exp_mul']

/-- **Uniqueness of the splitting.** -/
theorem split_unique (S : Nat → Bool) {d e n : Nat} (hd : 0 < d) (he : 0 < e) (hde : d * e = n)
    (hs : Smooth S d) (hc : Cop S e) : d = sPart S n ∧ e = cPart S n := by
  have hn : 0 < n := by rw [← hde]; exact Nat.mul_pos hd he
  have hexp : ∀ i, FactorGraph.exp (ofNat n) i = FactorGraph.exp (ofNat d) i + FactorGraph.exp (ofNat e) i := fun i => by
    rw [← hde]; exact ofNat_mul' hd he i
  constructor
  · rw [← eval_ofNat d hd]; unfold sPart; congr 1
    refine ext fun i => ?_
    rw [exp_gOf]
    by_cases hi : i < n
    · rw [if_pos hi, hexp]
      cases h : S i
      · rw [if_neg (by decide), hs i h]
      · rw [if_pos rfl, hc i h, Nat.add_zero]
    · rw [if_neg hi]
      have := hexp i; rw [ofNat_stage hn i (by omega)] at this; omega
  · rw [← eval_ofNat e he]; unfold cPart; congr 1
    refine ext fun i => ?_
    rw [exp_gOf]
    by_cases hi : i < n
    · rw [if_pos hi, hexp]
      cases h : S i
      · rw [if_neg (by decide), hs i h, Nat.zero_add]
      · rw [if_pos rfl, hc i h]
    · rw [if_neg hi]
      have := hexp i; rw [ofNat_stage hn i (by omega)] at this; omega

/-! ## Decidable versions -/

/-- Smooth, decidably. -/
abbrev smB (S : Nat → Bool) (n : Nat) : Prop := ∀ i, i < n → S i = false → FactorGraph.exp (ofNat n) i = 0

/-- Coprime, decidably. -/
abbrev cpB (S : Nat → Bool) (n : Nat) : Prop := ∀ i, i < n → S i = true → FactorGraph.exp (ofNat n) i = 0

theorem smB_iff (S : Nat → Bool) {n : Nat} (hn : 0 < n) : smB S n ↔ Smooth S n :=
  ⟨fun h i hi => if hlt : i < n then h i hlt hi else ofNat_stage hn i (by omega), fun h i _ hi => h i hi⟩

theorem cpB_iff (S : Nat → Bool) {n : Nat} (hn : 0 < n) : cpB S n ↔ Cop S n :=
  ⟨fun h i hi => if hlt : i < n then h i hlt hi else ofNat_stage hn i (by omega), fun h i _ hi => h i hi⟩

/-! ## Finite sums -/

theorem sumR_zero' {f : Nat → R} : ∀ n, (∀ i, i ≤ n → R.Eqv (f i) (R.ofQ 0)) → R.Eqv (R.sumR f n) (R.ofQ 0)
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => R.eqv_trans (R.add_respects (sumR_zero' n fun i hi => h i (by omega)) (h (n + 1) (Nat.le_refl _)))
      (RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide)

theorem sumR_single' {f : Nat → R} {q : Nat} : ∀ n, q ≤ n → (∀ i, i ≤ n → i ≠ q → R.Eqv (f i) (R.ofQ 0)) →
    R.Eqv (R.sumR f n) (f q)
  | 0, hq, _ => by rw [Nat.le_zero.mp hq]; exact R.eqv_refl _
  | n + 1, hq, h => by
    show R.Eqv (R.sumR f n + f (n + 1)) (f q)
    by_cases hqn : q = n + 1
    · subst hqn
      refine R.eqv_trans (R.add_respects (sumR_zero' n fun i hi => h i (by omega) (by omega)) (R.eqv_refl _)) ?_
      exact RE.eqv [f (n + 1)] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA
    · refine R.eqv_trans (R.add_respects (sumR_single' n (by omega) fun i hi hne => h i (by omega) hne) (h (n + 1) (Nat.le_refl _) (Ne.symm hqn))) ?_
      exact RE.eqv [f q] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA

theorem sumR_swapR (G : Nat → Nat → R) (M : Nat) : ∀ N,
    R.Eqv (R.sumR (fun i => R.sumR (fun j => G i j) M) N) (R.sumR (fun j => R.sumR (fun i => G i j) N) M)
  | 0 => R.eqv_refl _
  | N + 1 => R.eqv_trans (R.add_respects (sumR_swapR G M N) (R.eqv_refl _)) (R.eqv_symm (R.sumR_add _ _ M))

theorem ite_zero_eqv {P : Prop} [Decidable P] {x : R} (h : ¬ P) : R.Eqv (if P then x else R.ofQ 0) (R.ofQ 0) := by
  rw [if_neg h]; exact R.eqv_refl _

/-- **Reindexing by the splitting** `n = d·e`. -/
theorem sum_split (S : Nat → Bool) (G : Nat → R) (X : Nat) :
    R.Eqv (R.sumR (fun k => G (k + 1)) X)
      (R.sumR (fun a => R.sumR (fun b => if smB S (a + 1) ∧ cpB S (b + 1) ∧ (a + 1) * (b + 1) ≤ X + 1
        then G ((a + 1) * (b + 1)) else R.ofQ 0) X) X) := by
  -- each (a, b) term as a single-term sum over k
  have h1 : ∀ a b, R.Eqv (if smB S (a + 1) ∧ cpB S (b + 1) ∧ (a + 1) * (b + 1) ≤ X + 1 then G ((a + 1) * (b + 1)) else R.ofQ 0)
      (R.sumR (fun k => if (a + 1) * (b + 1) = k + 1 ∧ smB S (a + 1) ∧ cpB S (b + 1) then G (k + 1) else R.ofQ 0) X) := fun a b => by
    by_cases hc : smB S (a + 1) ∧ cpB S (b + 1) ∧ (a + 1) * (b + 1) ≤ X + 1
    · rw [if_pos hc]
      have hp : 1 ≤ (a + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
      refine R.eqv_symm (R.eqv_trans (sumR_single' (q := (a + 1) * (b + 1) - 1) X (by omega) fun k _ hk => ite_zero_eqv (by omega)) ?_)
      rw [if_pos ⟨by omega, hc.1, hc.2.1⟩, Nat.sub_add_cancel hp]; exact R.eqv_refl _
    · rw [if_neg hc]
      exact R.eqv_symm (sumR_zero' X fun k hk => ite_zero_eqv fun h => hc ⟨h.2.1, h.2.2, by omega⟩)
  refine R.eqv_symm (R.eqv_trans (R.sumR_congr fun a _ => R.sumR_congr fun b _ => h1 a b) ?_)
  -- swap the sums
  refine R.eqv_trans (R.sumR_congr fun a _ => sumR_swapR (fun b k => if (a + 1) * (b + 1) = k + 1 ∧ smB S (a + 1) ∧ cpB S (b + 1)
    then G (k + 1) else R.ofQ 0) X X) ?_
  refine R.eqv_trans (sumR_swapR (fun a k => R.sumR (fun b => if (a + 1) * (b + 1) = k + 1 ∧ smB S (a + 1) ∧ cpB S (b + 1)
    then G (k + 1) else R.ofQ 0) X) X X) (R.sumR_congr fun k hk => ?_)
  -- for each `k`, exactly one `(a, b)`
  have hn : 0 < k + 1 := Nat.succ_pos k
  have hsP : 0 < sPart S (k + 1) := eval_pos _
  have hcP : 0 < cPart S (k + 1) := eval_pos _
  have hm := sPart_mul_cPart S hn
  have hsle : sPart S (k + 1) ≤ k + 1 := by
    have := Nat.le_mul_of_pos_right (sPart S (k + 1)) hcP; omega
  have hcle : cPart S (k + 1) ≤ k + 1 := by
    have := Nat.le_mul_of_pos_left (cPart S (k + 1)) hsP; omega
  refine R.eqv_trans (sumR_single' (q := sPart S (k + 1) - 1) X (by omega) fun a _ ha => sumR_zero' X fun b _ => ite_zero_eqv ?_) ?_
  · intro hc
    have hu := split_unique S (Nat.succ_pos a) (Nat.succ_pos b) hc.1 ((smB_iff S (Nat.succ_pos a)).mp hc.2.1)
      ((cpB_iff S (Nat.succ_pos b)).mp hc.2.2)
    omega
  refine R.eqv_trans (sumR_single' (q := cPart S (k + 1) - 1) X (by omega) fun b _ hb => ite_zero_eqv ?_) ?_
  · intro hc
    have hu := split_unique S (Nat.succ_pos _) (Nat.succ_pos b) hc.1 ((smB_iff S (Nat.succ_pos _)).mp hc.2.1)
      ((cpB_iff S (Nat.succ_pos b)).mp hc.2.2)
    omega
  have e1 : sPart S (k + 1) - 1 + 1 = sPart S (k + 1) := Nat.sub_add_cancel hsP
  have e2 : cPart S (k + 1) - 1 + 1 = cPart S (k + 1) := Nat.sub_add_cancel hcP
  rw [if_pos ⟨by rw [e1, e2, hm], by rw [e1]; exact (smB_iff S hsP).mpr (sPart_smooth S _),
    by rw [e2]; exact (cpB_iff S hcP).mpr (cPart_cop S _)⟩]
  exact R.eqv_refl _

/-! ## Multiplicativity on the splitting -/

theorem zprod_disj (c : Nat → Nat → Int) (hc : ∀ i, c i 0 = 1) (v w : Nat → Nat) (hd : ∀ i, v i = 0 ∨ w i = 0) :
    ∀ n, zprod (fun i => c i (v i + w i)) n = zprod (fun i => c i (v i)) n * zprod (fun i => c i (w i)) n
  | 0 => rfl
  | n + 1 => by
    show zprod _ n * c n (v n + w n) = zprod _ n * c n (v n) * (zprod _ n * c n (w n))
    rw [zprod_disj c hc v w hd n]
    rcases hd n with h | h
    · rw [h, Nat.zero_add, hc n]; iring
    · rw [h, Nat.add_zero, hc n]; iring

/-- **`f(de) = f(d)f(e)`** for `d` `S`-smooth and `e` coprime to `S`. -/
theorem mulN_split (c : Nat → Nat → Int) (hc : ∀ i, c i 0 = 1) (S : Nat → Bool) {d e : Nat} (hd : 0 < d) (he : 0 < e)
    (hs : Smooth S d) (hcp : Cop S e) : mulN c (d * e) = mulN c d * mulN c e := by
  have hde : 0 < d * e := Nat.mul_pos hd he
  have hdisj : ∀ i, FactorGraph.exp (ofNat d) i = 0 ∨ FactorGraph.exp (ofNat e) i = 0 := fun i => by
    cases h : S i
    · exact Or.inl (hs i h)
    · exact Or.inr (hcp i h)
  unfold mulN mulV
  have L := zprod_disj c hc (FactorGraph.exp (ofNat d)) (FactorGraph.exp (ofNat e)) hdisj (d * e)
  rw [show (fun i => c i (FactorGraph.exp (ofNat (d * e)) i)) = (fun i => c i (FactorGraph.exp (ofNat d) i + FactorGraph.exp (ofNat e) i))
    from funext fun i => by rw [ofNat_mul' hd he], L]
  have hdle : d ≤ d * e := Nat.le_mul_of_pos_right d he
  have hele : e ≤ d * e := Nat.le_mul_of_pos_left e hd
  have e1 := mulV_len c hc (ofNat_stage hd) hdle
  have e2 := mulV_len c hc (ofNat_stage he) hele
  unfold mulV at e1 e2
  rw [e1, e2]

/-- The support of `ρ` as a prime-index set. -/
abbrev Sρ (ρ : Nat) : Nat → Bool := fun i => decide (0 < FactorGraph.exp (ofNat ρ) i)

theorem Sρ_bound {ρ : Nat} (hρ : 0 < ρ) : ∀ i, ρ ≤ i → Sρ ρ i = false := fun i hi => by
  show decide (0 < FactorGraph.exp (ofNat ρ) i) = false
  rw [ofNat_stage hρ i hi]; rfl

theorem dvd_iff_exp {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    a ∣ b ↔ ∀ i, FactorGraph.exp (ofNat a) i ≤ FactorGraph.exp (ofNat b) i := by
  rw [← eval_ofNat a ha, ← eval_ofNat b hb, ← extends_iff_dvd_eval, eval_ofNat a ha, eval_ofNat b hb]; rfl

/-- **`ρ ∣ (de)(d₁e₁)` iff `ρ ∣ d d₁`** for `S = supp ρ`. -/
theorem rho_dvd_split {ρ d e d1 e1 : Nat} (hρ : 0 < ρ) (hd : 0 < d) (he : 0 < e) (hd1 : 0 < d1) (he1 : 0 < e1)
    (hc : Cop (Sρ ρ) e) (hc1 : Cop (Sρ ρ) e1) : ρ ∣ (d * e) * (d1 * e1) ↔ ρ ∣ d * d1 := by
  have h1 : 0 < (d * e) * (d1 * e1) := Nat.mul_pos (Nat.mul_pos hd he) (Nat.mul_pos hd1 he1)
  have h2 : 0 < d * d1 := Nat.mul_pos hd hd1
  rw [dvd_iff_exp hρ h1, dvd_iff_exp hρ h2]
  have ex1 : ∀ i, FactorGraph.exp (ofNat ((d * e) * (d1 * e1))) i =
      FactorGraph.exp (ofNat d) i + FactorGraph.exp (ofNat e) i + (FactorGraph.exp (ofNat d1) i + FactorGraph.exp (ofNat e1) i) :=
    fun i => by rw [ofNat_mul' (Nat.mul_pos hd he) (Nat.mul_pos hd1 he1), ofNat_mul' hd he, ofNat_mul' hd1 he1]
  have ex2 : ∀ i, FactorGraph.exp (ofNat (d * d1)) i = FactorGraph.exp (ofNat d) i + FactorGraph.exp (ofNat d1) i :=
    fun i => ofNat_mul' hd hd1 i
  constructor
  · intro h i
    rw [ex2]
    by_cases hS : 0 < FactorGraph.exp (ofNat ρ) i
    · have hs : Sρ ρ i = true := by show decide _ = true; exact decide_eq_true hS
      have := h i; rw [ex1, hc i hs, hc1 i hs] at this; omega
    · omega
  · intro h i
    rw [ex1]; have := h i; rw [ex2] at this; omega

theorem rpow_splitde (σ : R) {d e : Nat} (hd : 0 < d) (he : 0 < e) :
    R.Eqv (R.rpowNeg σ (d * e - 1)) (R.rpowNeg σ (d - 1) * R.rpowNeg σ (e - 1)) := by
  refine R.eqv_symm (R.eqv_trans (R.rpow_mul_nat σ (d - 1) (e - 1)) ?_)
  have : d - 1 + (e - 1) + (d - 1) * (e - 1) = d * e - 1 := by
    obtain ⟨a, rfl⟩ : ∃ a, d = a + 1 := ⟨d - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, e = b + 1 := ⟨e - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have e : (a + 1) * (b + 1) = a + b + a * b + 1 := by iring
    rw [e]; generalize a * b = c; omega
  rw [this]; exact R.eqv_refl _

/-! ## The mollifier and `Y_ρ` -/

/-- `α(n)`, the coefficients of `ζ^{−1/2}`. -/
abbrev alR (n : Nat) : R := R.ofQ (ofInt (mulN aLoc n) * invF4 n)

/-- `α_S(n)`. -/
abbrev alSR (S : Nat → Bool) (n : Nat) : R := R.ofQ (ofInt (alC S n) * invF4 n)

/-- The smoothing `1 − (n/(N+1))^η` on `n ≤ N + 1`. -/
def Pmol (η : Q) (N n : Nat) : R :=
  if n ≤ N + 1 then R.ofQ 1 + -R.exp (-(R.ofQ η * (R.lnat N + -R.lnat (n - 1)))) else R.ofQ 0

theorem restr_aLoc_cop (S : Nat → Bool) {n : Nat} (hn : 0 < n) (hc : Cop S n) : alC S n = mulN aLoc n := by
  unfold alC mulN mulV
  exact zprod_congr n fun i _ => by
    unfold restr
    cases h : S i
    · rfl
    · rw [if_pos rfl, hc i h]; rfl

theorem zprod_zero {f : Nat → Int} {i : Nat} (hf : f i = 0) : ∀ n, i < n → zprod f n = 0
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show zprod f n * f n = 0
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rw [zprod_zero hf n h', Int.zero_mul]
    · rw [← h', hf, Int.mul_zero]

theorem restr_aLoc_ncop (S : Nat → Bool) {n : Nat} (hc : ¬ cpB S n) : alC S n = 0 := by
  have : ∃ i, i < n ∧ S i = true ∧ FactorGraph.exp (ofNat n) i ≠ 0 := by
    by_cases h : ∃ i, i < n ∧ S i = true ∧ FactorGraph.exp (ofNat n) i ≠ 0
    · exact h
    · exact absurd (fun i hi hs => by
        by_cases he : FactorGraph.exp (ofNat n) i = 0
        · exact he
        · exact absurd ⟨i, hi, hs, he⟩ h) hc
  obtain ⟨i, hi, hs, he⟩ := this
  unfold alC mulN mulV
  exact zprod_zero (i := i) (by show restr S aLoc i _ = 0; unfold restr; rw [if_pos hs, if_neg he]) n hi

theorem rs_eq_sumR (f : Nat → R) : ∀ K, rs f K = R.sumR f K
  | 0 => rfl
  | K + 1 => by show rs f K + f (K + 1) = R.sumR f K + f (K + 1); rw [rs_eq_sumR f K]

/-- **The inner sum is W480's target**: `Σ_e [e coprime, de ≤ N+1] α(e)e^{−w₀}(1 − (de/(N+1))^η) = alTarget(d−1)`. -/
theorem inner_eq (S : Nat → Bool) (w0 η : Q) (N a : Nat) :
    R.Eqv (R.sumR (fun b => if cpB S (b + 1) ∧ (a + 1) * (b + 1) ≤ N + 1
        then alR (b + 1) * R.rpowNeg (R.ofQ w0) b * Pmol η N ((a + 1) * (b + 1)) else R.ofQ 0) N)
      (alTarget S w0 η N a) := by
  unfold alTarget; rw [rs_eq_sumR]
  refine R.sumR_congr fun b _ => ?_
  show R.Eqv _ (wtA S w0 b * mtA η N a b)
  by_cases hc : cpB S (b + 1)
  · have hcop := (cpB_iff S (Nat.succ_pos b)).mp hc
    have hal : alR (b + 1) = alSR S (b + 1) := by
      show R.ofQ (ofInt (mulN aLoc (b + 1)) * invF4 (b + 1)) = R.ofQ (ofInt (alC S (b + 1)) * invF4 (b + 1))
      rw [restr_aLoc_cop S (Nat.succ_pos b) hcop]
    by_cases hr : (a + 1) * (b + 1) ≤ N + 1
    · rw [if_pos ⟨hc, hr⟩, hal]
      unfold Pmol mtA
      rw [if_pos hr, if_pos (by rw [Nat.mul_comm]; exact hr)]
      refine R.mul_respects (R.eqv_refl _) ?_
      have hl := lnat_add a b
      refine R.add_respects (R.eqv_refl _) (R.neg_respects (R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) ?_))))
      refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm (show R.Eqv (R.lnat a + R.lnat b)
        (R.lnat ((a + 1) * (b + 1) - 1)) from hl)))) ?_
      exact RE.eqv [R.lnat N, R.lnat a, R.lnat b] (e1 := .add (.var 0) (.neg (.add (.var 1) (.var 2))))
        (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) fun _ => by simp only [RE.ev]; qeqA
    · rw [if_neg (fun h => hr h.2)]
      unfold mtA; rw [if_neg (by rw [Nat.mul_comm]; exact hr)]
      exact R.eqv_symm (RE.eqv [wtA S w0 b] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA)
  · rw [if_neg (fun h => hc h.1)]
    have h0 := restr_aLoc_ncop S hc
    show R.Eqv (R.ofQ 0) (R.ofQ (ofInt (alC S (b + 1)) * invF4 (b + 1)) * R.exp (-(R.ofQ w0 * R.lnat b)) * mtA η N a b)
    rw [h0]
    exact R.eqv_symm (RE.eqv [R.exp (-(R.ofQ w0 * R.lnat b)), mtA η N a b]
      (e1 := .mul (.mul (.const (ofInt 0 * invF4 (b + 1))) (.var 0)) (.var 1)) (e2 := .const 0) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv ofInt invF4; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring)

/-! ## The decomposition of `Y_ρ` -/

section
variable (ρ : Nat) (w0 η : Q) (N : Nat)

/-- `A(ν) = α(ν)ν^{−w₀}P(ν)`. -/
abbrev Aν (ν : Nat) : R := alR ν * R.rpowNeg (R.ofQ w0) (ν - 1) * Pmol η N ν

/-- **`Ŷ_ρ = Σ_{ν,κ ≤ N+1, ρ ∣ νκ} α(ν)α(κ)ν^{−w₀}κ^{−1}P(ν)P(κ)`.** -/
def Yhat : R := R.sumR (fun a => R.sumR (fun b => if ρ ∣ (a + 1) * (b + 1)
  then Aν w0 η N (a + 1) * Aν 1 η N (b + 1) else R.ofQ 0) N) N

/-- `Q̃(d, e) = [e coprime, de ≤ N+1] α(e)e^{−w₀}P(de)`. -/
abbrev Qt (w : Q) (a b : Nat) : R :=
  if cpB (Sρ ρ) (b + 1) ∧ (a + 1) * (b + 1) ≤ N + 1 then alR (b + 1) * R.rpowNeg (R.ofQ w) b * Pmol η N ((a + 1) * (b + 1)) else R.ofQ 0

end

theorem factor_sum (C : Prop) [Decidable C] (K : R) (u v : Nat → R) (M M' : Nat) :
    R.Eqv (R.sumR (fun i => R.sumR (fun j => if C then K * u i * v j else R.ofQ 0) M') M)
      (if C then K * R.sumR u M * R.sumR v M' else R.ofQ 0) := by
  by_cases hC : C
  · simp only [if_pos hC]
    refine R.eqv_trans (R.sumR_congr fun i _ => R.eqv_trans (R.sumR_smul (K * u i) v M') (R.eqv_refl _)) ?_
    refine R.eqv_trans (R.sumR_congr fun i _ => R.eqv_refl ((K * u i) * R.sumR v M')) ?_
    refine R.eqv_trans (R.sumR_congr fun i _ => RE.eqv [K, u i, R.sumR v M'] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) fun _ => by simp only [RE.ev]; qeqA) ?_
    refine R.eqv_trans (R.sumR_smul (K * R.sumR v M') u M) ?_
    exact RE.eqv [K, R.sumR v M', R.sumR u M] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) fun _ => by simp only [RE.ev]; qeqA
  · simp only [if_neg hC]
    exact sumR_zero' M fun i _ => sumR_zero' M' fun j _ => R.eqv_refl _

theorem alR_split (S : Nat → Bool) {d e : Nat} (hd : 0 < d) (he : 0 < e) (hs : Smooth S d) (hc : Cop S e) :
    R.Eqv (alR (d * e)) (alR d * alR e) := by
  have h1 := mulN_split aLoc (fun _ => rfl) S hd he hs hc
  obtain ⟨a, rfl⟩ : ∃ a, d = a + 1 := ⟨d - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, e = b + 1 := ⟨e - 1, by omega⟩
  have hprod : (a + 1) * (b + 1) = (a + b + a * b) + 1 := by iring
  have h2 := invF4_mul (d := a) (e := b) (n := a + b + a * b) hprod
  show R.Eqv (R.ofQ (ofInt (mulN aLoc ((a + 1) * (b + 1))) * invF4 ((a + 1) * (b + 1)))) (R.ofQ (ofInt (mulN aLoc (a + 1)) * invF4 (a + 1)) *
    R.ofQ (ofInt (mulN aLoc (b + 1)) * invF4 (b + 1)))
  rw [h1, hprod, ← h2]
  refine R.eqv_trans (R.ofQ_eqv ?_) (ofQ_mulA _ _)
  unfold Q.Eqv ofInt; simp only [mul_num, mul_den]; iring

theorem Anu_split (ρ : Nat) (w η : Q) (N : Nat) {d e : Nat} (hd : 0 < d) (he : 0 < e) (hs : Smooth (Sρ ρ) d) (hc : Cop (Sρ ρ) e) :
    R.Eqv (Aν w η N (d * e)) ((alR d * R.rpowNeg (R.ofQ w) (d - 1)) * (alR e * R.rpowNeg (R.ofQ w) (e - 1) * Pmol η N (d * e))) := by
  refine R.eqv_trans (R.mul_respects (R.mul_respects (alR_split (Sρ ρ) hd he hs hc) (rpow_splitde _ hd he)) (R.eqv_refl _)) ?_
  exact RE.eqv [alR d, alR e, R.rpowNeg (R.ofQ w) (d - 1), R.rpowNeg (R.ofQ w) (e - 1), Pmol η N (d * e)]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (.var 4))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.mul (.var 1) (.var 3)) (.var 4))) fun _ => by simp only [RE.ev]; qeqA

theorem mul4_rearr (P Q P' Q' : R) : R.Eqv ((P * Q) * (P' * Q')) ((P * P') * Q * Q') :=
  RE.eqv [P, Q, P', Q'] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 2)) (.var 1)) (.var 3)) fun _ => by simp only [RE.ev]; qeqA

theorem zero_mul4 (a b c : R) : R.Eqv (a * b * R.ofQ 0 * c) (R.ofQ 0) :=
  RE.eqv [a, b, c] (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.const 0)) (.var 2)) (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA

theorem zero_mul4' (a b c : R) : R.Eqv (a * b * c * R.ofQ 0) (R.ofQ 0) :=
  RE.eqv [a, b, c] (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA

/-- **One term of the decomposition.** -/
theorem term_dec (ρ : Nat) (hρ : 0 < ρ) (w0 η : Q) (N d e0 c e : Nat) :
    R.Eqv (if (smB (Sρ ρ) (d + 1) ∧ cpB (Sρ ρ) (e0 + 1) ∧ (d + 1) * (e0 + 1) ≤ N + 1) ∧
        (smB (Sρ ρ) (c + 1) ∧ cpB (Sρ ρ) (e + 1) ∧ (c + 1) * (e + 1) ≤ N + 1)
      then (if ρ ∣ ((d + 1) * (e0 + 1)) * ((c + 1) * (e + 1)) then Aν w0 η N ((d + 1) * (e0 + 1)) * Aν 1 η N ((c + 1) * (e + 1))
        else R.ofQ 0) else R.ofQ 0)
      (if smB (Sρ ρ) (d + 1) ∧ smB (Sρ ρ) (c + 1) ∧ ρ ∣ (d + 1) * (c + 1)
        then (alR (d + 1) * R.rpowNeg (R.ofQ w0) d) * (alR (c + 1) * R.rpowNeg (R.ofQ 1) c) * Qt ρ η N w0 d e0 * Qt ρ η N 1 c e
        else R.ofQ 0) := by
  by_cases hC : (smB (Sρ ρ) (d + 1) ∧ cpB (Sρ ρ) (e0 + 1) ∧ (d + 1) * (e0 + 1) ≤ N + 1) ∧
      (smB (Sρ ρ) (c + 1) ∧ cpB (Sρ ρ) (e + 1) ∧ (c + 1) * (e + 1) ≤ N + 1)
  · rw [if_pos hC]
    obtain ⟨⟨hsd, hce0, hr1⟩, ⟨hsc, hce, hr2⟩⟩ := hC
    have hcop0 := (cpB_iff _ (Nat.succ_pos e0)).mp hce0
    have hcop := (cpB_iff _ (Nat.succ_pos e)).mp hce
    have hiff := rho_dvd_split hρ (Nat.succ_pos d) (Nat.succ_pos e0) (Nat.succ_pos c) (Nat.succ_pos e) hcop0 hcop
    have hq1 : Qt ρ η N w0 d e0 = alR (e0 + 1) * R.rpowNeg (R.ofQ w0) e0 * Pmol η N ((d + 1) * (e0 + 1)) := by
      show (if _ then _ else _) = _; rw [if_pos ⟨hce0, hr1⟩]
    have hq2 : Qt ρ η N 1 c e = alR (e + 1) * R.rpowNeg (R.ofQ 1) e * Pmol η N ((c + 1) * (e + 1)) := by
      show (if _ then _ else _) = _; rw [if_pos ⟨hce, hr2⟩]
    by_cases hdv : ρ ∣ (d + 1) * (c + 1)
    · rw [if_pos (hiff.mpr hdv), if_pos ⟨hsd, hsc, hdv⟩, hq1, hq2]
      refine R.eqv_trans (R.mul_respects (Anu_split ρ w0 η N (Nat.succ_pos d) (Nat.succ_pos e0)
        ((smB_iff _ (Nat.succ_pos d)).mp hsd) hcop0) (Anu_split ρ 1 η N (Nat.succ_pos c) (Nat.succ_pos e)
          ((smB_iff _ (Nat.succ_pos c)).mp hsc) hcop)) ?_
      exact mul4_rearr _ _ _ _
    · rw [if_neg (fun h => hdv (hiff.mp h)), if_neg (fun h => hdv h.2.2)]; exact R.eqv_refl _
  · rw [if_neg hC]
    by_cases hS : smB (Sρ ρ) (d + 1) ∧ smB (Sρ ρ) (c + 1) ∧ ρ ∣ (d + 1) * (c + 1)
    · rw [if_pos hS]
      by_cases h1 : cpB (Sρ ρ) (e0 + 1) ∧ (d + 1) * (e0 + 1) ≤ N + 1
      · have h2 : ¬ (cpB (Sρ ρ) (e + 1) ∧ (c + 1) * (e + 1) ≤ N + 1) := fun h2 => hC ⟨⟨hS.1, h1⟩, ⟨hS.2.1, h2⟩⟩
        have hq2 : Qt ρ η N 1 c e = R.ofQ 0 := by show (if _ then _ else _) = _; rw [if_neg h2]
        rw [hq2]; exact R.eqv_symm (zero_mul4' _ _ _)
      · have hq1 : Qt ρ η N w0 d e0 = R.ofQ 0 := by show (if _ then _ else _) = _; rw [if_neg h1]
        rw [hq1]; exact R.eqv_symm (zero_mul4 _ _ _)
    · rw [if_neg hS]; exact R.eqv_refl _

theorem ite_sumR (C : Prop) [Decidable C] (f : Nat → R) (n : Nat) :
    R.Eqv (if C then R.sumR f n else R.ofQ 0) (R.sumR (fun i => if C then f i else R.ofQ 0) n) := by
  by_cases h : C
  · simp only [if_pos h]; exact R.eqv_refl _
  · simp only [if_neg h]; exact R.eqv_symm (sumR_zero' n fun _ _ => R.eqv_refl _)

theorem ite_ite (C D : Prop) [Decidable C] [Decidable D] (x : R) :
    R.Eqv (if C then (if D then x else R.ofQ 0) else R.ofQ 0) (if C ∧ D then x else R.ofQ 0) := by
  by_cases h1 : C
  · by_cases h2 : D
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]; exact R.eqv_refl _
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]; exact R.eqv_refl _
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]; exact R.eqv_refl _

/-- **The decomposition of `Y_ρ`**: `Ŷ_ρ = Σ_{d, d₁ S-smooth, ρ ∣ dd₁} α(d)α(d₁)d^{−w₀}d₁^{−1}·T_{w₀}(d)·T₁(d₁)`. -/
theorem Yhat_dec (ρ : Nat) (hρ : 0 < ρ) (w0 η : Q) (N : Nat) :
    R.Eqv (Yhat ρ w0 η N)
      (R.sumR (fun d => R.sumR (fun c => if smB (Sρ ρ) (d + 1) ∧ smB (Sρ ρ) (c + 1) ∧ ρ ∣ (d + 1) * (c + 1)
        then (alR (d + 1) * R.rpowNeg (R.ofQ w0) d) * (alR (c + 1) * R.rpowNeg (R.ofQ 1) c) *
          alTarget (Sρ ρ) w0 η N d * alTarget (Sρ ρ) 1 η N c else R.ofQ 0) N) N) := by
  iset S := Sρ ρ
  let F : Nat → Nat → R := fun ν κ => if ρ ∣ ν * κ then Aν w0 η N ν * Aν 1 η N κ else R.ofQ 0
  -- inner split
  have h1 : R.Eqv (Yhat ρ w0 η N) (R.sumR (fun a => R.sumR (fun c => R.sumR (fun e =>
      if smB S (c + 1) ∧ cpB S (e + 1) ∧ (c + 1) * (e + 1) ≤ N + 1 then F (a + 1) ((c + 1) * (e + 1)) else R.ofQ 0) N) N) N) :=
    R.sumR_congr fun a _ => sum_split S (fun κ => F (a + 1) κ) N
  -- outer split
  have h2 := sum_split S (fun ν => R.sumR (fun c => R.sumR (fun e =>
      if smB S (c + 1) ∧ cpB S (e + 1) ∧ (c + 1) * (e + 1) ≤ N + 1 then F ν ((c + 1) * (e + 1)) else R.ofQ 0) N) N) N
  refine R.eqv_trans h1 (R.eqv_trans h2 ?_)
  -- push the outer condition inside and rewrite each term
  refine R.eqv_trans (R.sumR_congr fun d _ => R.sumR_congr fun e0 _ => R.eqv_trans (ite_sumR _ _ N)
    (R.sumR_congr fun c _ => R.eqv_trans (ite_sumR _ _ N) (R.sumR_congr fun e _ => R.eqv_trans (ite_ite _ _ _)
      (term_dec ρ hρ w0 η N d e0 c e)))) ?_
  -- swap `e₀` and `c`, then factor
  refine R.eqv_trans (R.sumR_congr fun d _ => sumR_swapR (fun e0 c => R.sumR (fun e =>
    if smB S (d + 1) ∧ smB S (c + 1) ∧ ρ ∣ (d + 1) * (c + 1)
      then (alR (d + 1) * R.rpowNeg (R.ofQ w0) d) * (alR (c + 1) * R.rpowNeg (R.ofQ 1) c) * Qt ρ η N w0 d e0 * Qt ρ η N 1 c e
      else R.ofQ 0) N) N N) ?_
  refine R.sumR_congr fun d _ => R.sumR_congr fun c _ => ?_
  refine R.eqv_trans (factor_sum _ _ (fun e0 => Qt ρ η N w0 d e0) (fun e => Qt ρ η N 1 c e) N N) ?_
  by_cases hC : smB S (d + 1) ∧ smB S (c + 1) ∧ ρ ∣ (d + 1) * (c + 1)
  · rw [if_pos hC, if_pos hC]
    exact R.mul_respects (R.mul_respects (R.eqv_refl _) (inner_eq S w0 η N d)) (inner_eq S 1 η N c)
  · rw [if_neg hC, if_neg hC]; exact R.eqv_refl _

end Cx

end TDLean.Constructive
