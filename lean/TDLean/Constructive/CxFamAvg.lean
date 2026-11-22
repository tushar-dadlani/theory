/-
  TDLean.Constructive.CxFamAvg -- **W1293: the family-averaged explicit-formula functional of the Dirichlet
  characters mod q and its lower bound (S1, uniform form)** (family track F1).

  STATEMENTS ABOUT EXPLICIT-FORMULA FUNCTIONALS ON THE ARITHMETIC SIDE, NOT ABOUT ZEROS. RH and GRH are open; nothing
  here proves GRH for any L(s, χ) or says anything about ζ. Units: Lean units = π × Python units; for `f ∈ PWL a`,
  `I₀ = ∫ |f̂|² = 2π‖f‖²` (`Cx.wfI0`), so `π‖f‖² = I₀/2`.

  For a prime `q`, the average over the `q − 2` nontrivial characters of
  `W_χ(f ∗ f̃) = log(q/π)‖f‖² + A_𝔞(f) − Σ_{q∤n} Λ(n)n^{−½}(χ(n) g(log n) + χ̄(n) g(−log n))` (Python units; `𝔞` the parity)
  has the archimedean average `((q−3)A₀ + (q−1)A₁)/(2(q−2))` and the averaged prime coefficients
  `(Σ_{χ≠χ₀} χ(n))/(q−2) = 1` (`n ≡ 1`), `−1/(q−2)` (`n ≢ 0, 1`), `0` (`q | n`) — written here without characters
  (`Cx.famCf`; the link to characters is F2). Definitions (Lean units, `g` via `Cx.famG = 2πg`, cutoff `n ≤ M + 1`):
  * `Cx.famNh d = (d+1)^{−½}`, `Cx.famRS` (finite sums), `Cx.famP`/**`Cx.famPS`** (prime sums
    `Σ_{n ≤ M+1} Λ(n) n^{−½} c(n) Re famG(log n)` for rational weights `c`), `Cx.famES` (their weights `Λ n^{−½}|c|`);
  * `Cx.famCf` (full average), `Cx.famCe` (average over the `(q−3)/2` nontrivial even characters: `1` for `n ≡ ±1`,
    `−2/(q−3)` otherwise, `0` for `q | n`), `Cx.famCo` (average over the `(q−1)/2` odd characters: `±1` for `n ≡ ±1`);
  * **`Cx.famWbar f q M`** `= ½(log q − log π)I₀ + ((q−3)/(2(q−2)))·Re gwPsi + ((q−1)/(2(q−2)))·Re gwPsi3 − famPS(famCf)`,
    `Cx.famWe`, `Cx.famWo` (the even and odd class averages);
  * **`Cx.fam_F1`**: for every `q`, `M` and `f ∈ PWL a`:
    `famWbar ≥ ½·[log q − log π + α(ψ(¼)) + β(ψ(¾)) − 2E]·Re I₀`, `α = (q−3)/(2(q−2))`, `β = (q−1)/(2(q−2))`,
    `ψ(¼) = digS − γ`, `ψ(¾) = dhDig3 − γ`, `E = famES(famCf, M) = Σ_{n ≤ M+1} Λ(n)n^{−½}|c(n)|`;
    in Python units `W̄_q ≥ [log(q/π) + αψ(¼) + βψ(¾) − 2E]‖f‖²` (`= log(q/(8πe^γ)) + π/(2(q−2)) − 2E` classically).
    `Cx.fam_We_lb`, `Cx.fam_Wo_lb`: the same for the two parity classes.
  Faithfulness of the cutoff: for `f ∈ PWL a` the terms with `log n > 2a` vanish (Paley–Wiener); that lemma is not
  proved here, so the statements are for the truncated sums (every `M`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFamG

namespace TDLean.Constructive

open Q

namespace Cx

/-- `n^{−½}` for `n = d + 1`. -/
abbrev famNh (d : Nat) : R := R.exp (-(R.lnat d * R.ofQ (invSucc 1)))

theorem fam_lnat_abs (d : Nat) : R.Le (R.abs (R.lnat d)) (R.ofQ (mq d)) :=
  R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.lnat_nonneg d))) (R.lnat_le_nat d)

/-- Finite real sums `Σ_{d ≤ M} g d`. -/
def famRS (g : Nat → R) : Nat → R
  | 0 => g 0
  | M + 1 => famRS g M + g (M + 1)

/-- The full-average prime coefficient mod `q`: `1` (`n ≡ 1`), `0` (`q | n`), `−1/(q−2)` otherwise. -/
def famCf (q n : Nat) : Q := if n % q = 1 then 1 else if n % q = 0 then 0 else ⟨-1, q - 3 + 1, Nat.succ_pos _⟩

/-- The average over the nontrivial even characters: `1` (`n ≡ ±1`), `0` (`q | n`), `−2/(q−3)` otherwise. -/
def famCe (q n : Nat) : Q :=
  if n % q = 0 then 0 else if n % q = 1 then 1 else if n % q + 1 = q then 1 else ⟨-2, q - 4 + 1, Nat.succ_pos _⟩

/-- The average over the odd characters: `1` (`n ≡ 1`), `−1` (`n ≡ −1`), `0` otherwise. -/
def famCo (q n : Nat) : Q := if n % q = 1 then 1 else if n % q + 1 = q then -1 else 0

/-- The weight `(q−3)/(2(q−2))` of the even class. -/
def famAe (q : Nat) : Q := ⟨((q - 3 : Nat) : Int), 2 * (q - 3 + 1), by omega⟩

/-- The weight `(q−1)/(2(q−2))` of the odd class. -/
def famAo (q : Nat) : Q := ⟨((q - 1 : Nat) : Int), 2 * (q - 3 + 1), by omega⟩

section F
variable {a : Q} (f : PWL a)

/-- The `n`-th prime term `Λ(n) n^{−½} c(n) Re famG(log n)`, `n = d + 1`. -/
def famP (c : Nat → Q) (d : Nat) : R :=
  R.vonM (d + 1) * famNh d * R.ofQ (c (d + 1)) * (famG f.spec.adm (fam_lnat_abs d)).re

/-- **The prime sum** `Σ_{n ≤ M+1} Λ(n) n^{−½} c(n) Re famG(log n)` (Lean units: `= 2π Σ Λ(n)n^{−½}c(n)g(log n)`). -/
def famPS (c : Nat → Q) (M : Nat) : R := famRS (famP f c) M

/-- **The family-averaged functional** (Lean units). -/
def famWbar (q M : Nat) : R :=
  R.ofQ (invSucc 1) * ((R.lg q + -R.lpi) * (wfI0 f).re) +
    (R.ofQ (famAe q) * (gwPsi f.spec.adm).re + R.ofQ (famAo q) * (gwPsi3 f.spec.adm).re) + -famPS f (famCf q) M

/-- The average over the nontrivial even characters (Lean units). -/
def famWe (q M : Nat) : R :=
  R.ofQ (invSucc 1) * ((R.lg q + -R.lpi) * (wfI0 f).re) + (gwPsi f.spec.adm).re + -famPS f (famCe q) M

/-- The average over the odd characters (Lean units). -/
def famWo (q M : Nat) : R :=
  R.ofQ (invSucc 1) * ((R.lg q + -R.lpi) * (wfI0 f).re) + (gwPsi3 f.spec.adm).re + -famPS f (famCo q) M

end F

/-- The error weights `Λ(n) n^{−½} |c(n)|`. -/
def famEw (c : Nat → Q) (d : Nat) : R := R.vonM (d + 1) * famNh d * R.ofQ (Q.abs (c (d + 1)))

/-- **The error sum** `E = Σ_{n ≤ M+1} Λ(n) n^{−½} |c(n)|`. -/
def famES (c : Nat → Q) (M : Nat) : R := famRS (famEw c) M

theorem famEw_nn (c : Nat → Q) (d : Nat) : R.Le (R.ofQ 0) (famEw c d) :=
  R.mul_nonneg (R.mul_nonneg (R.vonM_nonneg _) (R.exp_nonneg _)) (R.ofQ_le (Q.abs_nonneg _))

theorem fam_cg_le (c : Q) (G I : R) (h1 : R.Le G I) (h2 : R.Le (-I) G) : R.Le (R.ofQ c * G) (R.ofQ (Q.abs c) * I) := by
  have hG : R.Le (R.abs G) I := R.abs_le_of_both h1 (R.le_trans (R.neg_le_neg h2) (R.le_of_eqv (RE.eqv [I]
    (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrc)))
  exact R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _))
    (rmul_le2 (R.abs_ofQ_le (Q.le_refl _)) hG (R.ofQ_le (Q.abs_nonneg c)) (R.abs_nonneg G)))

section F2
variable {a : Q} (f : PWL a)

theorem famP_le (c : Nat → Q) (d : Nat) : R.Le (famP f c d) (famEw c d * (wfI0 f).re) := by
  have hV : R.Le (R.ofQ 0) (R.vonM (d + 1) * famNh d) := R.mul_nonneg (R.vonM_nonneg _) (R.exp_nonneg _)
  have hc := fam_cg_le (c (d + 1)) _ _ (famG_le f (fam_lnat_abs d)) (famG_ge f (fam_lnat_abs d))
  have := R.mul_le_mul_left' hV hc
  unfold famP famEw
  generalize R.vonM (d + 1) * famNh d = V at this ⊢
  generalize (famG f.spec.adm (fam_lnat_abs d)).re = G at this ⊢
  generalize (wfI0 f).re = I at this ⊢
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans this (R.le_of_eqv ?_))
  · exact RE.eqv [V, R.ofQ (c (d + 1)), G] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qrc
  · exact RE.eqv [V, R.ofQ (Q.abs (c (d + 1))), I] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qrc

theorem famPS_le (c : Nat → Q) : ∀ M, R.Le (famPS f c M) (famES c M * (wfI0 f).re)
  | 0 => famP_le f c 0
  | M + 1 => by
    have ih := famPS_le c M
    have hk := famP_le f c (M + 1)
    show R.Le (famRS (famP f c) M + famP f c (M + 1)) ((famRS (famEw c) M + famEw c (M + 1)) * (wfI0 f).re)
    refine R.le_trans (R.add_le_add ih hk) (R.le_of_eqv ?_)
    exact RE.eqv [famES c M, famEw c (M + 1), (wfI0 f).re] (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.add (.var 0) (.var 1)) (.var 2)) fun v => by qrc

/-- `w·(2 Re Ψ ≥ ψ·I) ⇒ ½ w ψ I ≤ w Re Ψ` for `w ≥ 0`. -/
theorem fam_half (w : Q) (hw : Q.Le 0 w) (P D I : R) (h : R.Le (D * I) (R.ofQ (qr 2 0) * P)) :
    R.Le (R.ofQ (invSucc 1) * (R.ofQ w * D * I)) (R.ofQ w * P) := by
  have := R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg 1) hw)) h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans this (R.le_of_eqv ?_))
  · exact RE.eqv [D, I] (e1 := .mul (.const (invSucc 1)) (.mul (.mul (.const w) (.var 0)) (.var 1)))
      (e2 := .mul (.const (invSucc 1 * w)) (.mul (.var 0) (.var 1))) fun v => by qrc
  · exact RE.eqv [P] (e1 := .mul (.const (invSucc 1 * w)) (.mul (.const (qr 2 0)) (.var 0)))
      (e2 := .mul (.const w) (.var 0)) fun v => by qrc

theorem fam_F1_alg (L I Pe Po Ae Ao S E : R) (we wo : Q)
    (he : R.Le (R.ofQ (invSucc 1) * (R.ofQ we * Ae * I)) (R.ofQ we * Pe))
    (ho : R.Le (R.ofQ (invSucc 1) * (R.ofQ wo * Ao * I)) (R.ofQ wo * Po)) (hs : R.Le S (E * I)) :
    R.Le (R.ofQ (invSucc 1) * ((L + (R.ofQ we * Ae + R.ofQ wo * Ao) + -(R.ofQ (mq 2) * E)) * I))
      (R.ofQ (invSucc 1) * (L * I) + (R.ofQ we * Pe + R.ofQ wo * Po) + -S) := by
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.add_le_add (R.le_refl (R.ofQ (invSucc 1) * (L * I))) (R.add_le_add he ho))
    (R.neg_le_neg hs))
  exact RE.eqv [L, I, Ae, Ao, E] (e1 := .mul (.const (invSucc 1)) (.mul (.add (.add (.var 0) (.add (.mul (.const we) (.var 2))
      (.mul (.const wo) (.var 3)))) (.neg (.mul (.const (mq 2)) (.var 4)))) (.var 1)))
    (e2 := .add (.add (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 1))) (.add (.mul (.const (invSucc 1)) (.mul (.mul (.const we) (.var 2)) (.var 1)))
      (.mul (.const (invSucc 1)) (.mul (.mul (.const wo) (.var 3)) (.var 1))))) (.neg (.mul (.var 4) (.var 1)))) fun v => by qrc

/-- **S1 (uniform form)**: for every `q`, every cutoff `M` and every `f ∈ PWL a`,
`famWbar f q M ≥ ½·[log q − log π + α·(digS − γ) + β·(dhDig3 − γ) − 2E]·Re I₀`
with `α = (q−3)/(2(q−2))`, `β = (q−1)/(2(q−2))`, `E = Σ_{n ≤ M+1} Λ(n) n^{−½} |famCf q n|`. -/
theorem fam_F1 (q M : Nat) :
    R.Le (R.ofQ (invSucc 1) * (((R.lg q + -R.lpi) + (R.ofQ (famAe q) * (digS + -eulerGamma.re) +
      R.ofQ (famAo q) * (dhDig3 + -eulerGamma.re)) + -(R.ofQ (mq 2) * famES (famCf q) M)) * (wfI0 f).re))
      (famWbar f q M) :=
  fam_F1_alg _ _ _ _ _ _ _ _ _ _
    (fam_half _ (tq_nonneg_of (Int.natCast_nonneg _)) _ _ _ (fam_ae_lb f))
    (fam_half _ (tq_nonneg_of (Int.natCast_nonneg _)) _ _ _ (fam_ao_lb f)) (famPS_le f _ M)

theorem fam_W1_alg (L I P A S E : R)
    (h : R.Le (A * I) (R.ofQ (qr 2 0) * P)) (hs : R.Le S (E * I)) :
    R.Le (R.ofQ (invSucc 1) * ((L + A + -(R.ofQ (mq 2) * E)) * I)) (R.ofQ (invSucc 1) * (L * I) + P + -S) := by
  have h2 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.add_le_add (R.le_refl (R.ofQ (invSucc 1) * (L * I)))
    (R.le_trans h2 (R.le_of_eqv (RE.eqv [P] (e1 := .mul (.const (invSucc 1)) (.mul (.const (qr 2 0)) (.var 0))) (e2 := .var 0)
      fun v => by qrc)))) (R.neg_le_neg hs))
  exact RE.eqv [L, I, A, E] (e1 := .mul (.const (invSucc 1)) (.mul (.add (.add (.var 0) (.var 2)) (.neg (.mul (.const (mq 2)) (.var 3)))) (.var 1)))
    (e2 := .add (.add (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 1))) (.mul (.const (invSucc 1)) (.mul (.var 2) (.var 1))))
      (.neg (.mul (.var 3) (.var 1)))) fun v => by qrc

/-- The even class: `famWe ≥ ½·[log q − log π + (digS − γ) − 2E_e]·Re I₀`. -/
theorem fam_We_lb (q M : Nat) :
    R.Le (R.ofQ (invSucc 1) * (((R.lg q + -R.lpi) + (digS + -eulerGamma.re) + -(R.ofQ (mq 2) * famES (famCe q) M)) * (wfI0 f).re))
      (famWe f q M) :=
  fam_W1_alg _ _ _ _ _ _ (fam_ae_lb f) (famPS_le f _ M)

/-- The odd class: `famWo ≥ ½·[log q − log π + (dhDig3 − γ) − 2E_o]·Re I₀`. -/
theorem fam_Wo_lb (q M : Nat) :
    R.Le (R.ofQ (invSucc 1) * (((R.lg q + -R.lpi) + (dhDig3 + -eulerGamma.re) + -(R.ofQ (mq 2) * famES (famCo q) M)) * (wfI0 f).re))
      (famWo f q M) :=
  fam_W1_alg _ _ _ _ _ _ (fam_ao_lb f) (famPS_le f _ M)

end F2

end Cx

end TDLean.Constructive
