/-
  TDLean.Constructive.CxBSD800Th -- **BSD-800: the theta transformation of `y² = x³ − 25x`** (Cremona 800, the
  quadratic twist of 32a2 by `χ₅ = (·/5)`), choice-free.

  UNCONDITIONAL. Mellin variable `t`, `y = e^t`, `ℓ_n = log(n+1)` (`R.lnat n`). With the one-dimensional series of
  `CxBSDTh7`/`CxBSD800Chi20` (`θ_A = thAt`, `oddT`, `Ψ₁ = psiC4`, `Ψ_χ = psiX5`, `Ψ₂₀ = psiC20`), put
  `θ^χ_A(eˣ) = Σ_n χ₅(n)(−1)ⁿ e^{−πn²eˣ} = −2(Ψ_χ(x) + 2Ψ_χ(x + log 4))` (`Cx.thAX`) and
  `O^χ(y) = Σ_{k≥0} χ₅(2k+1) e^{−π(2k+1)²y} = Ψ_χ(t) + Ψ_χ(t + log 4)` (`Cx.OX`).
  The χ₅-twist `F₈₀₀(y) = Σ_n χ₅(n) aₙ e^{−2πny}` of the 32a2 theta series `F(y) = Σ aₙ e^{−2πny}` is, by the
  residue decomposition of `χ₅(a² + 4c²)` (`CxBSD800Pc`),
    `2F₈₀₀ = −θ_A(8y)Ψ₁(2y) + 3θ_A(8y)·5Ψ₁(50y) + 3θ_A(200y)Ψ₁(2y) − 5θ_A(200y)·5Ψ₁(50y) + θ^χ_A(8y)Ψ₂₀(2y)`
  (`Cx.P800`; `Cx.F800 = P800/2`), and, from the other lattice description `(a, m)` both odd, also
    `2F₈₀₀ = O(y)Ψ₁(y) − 3O(25y)Ψ₁(y) − 3O(y)·5Ψ₁(25y) + 5O(25y)·5Ψ₁(25y) + O^χ(y)Ψ₂₀(y)` (`Cx.Q800`).
  * **`Cx.tw800`**: `Q800 = P800` — the twisted lattice identity (`Cx.lattice_tw` with `φ(N) = χ₅(N/2)`, decomposed by
    `Cx.decG800`/`Cx.decAS`/`Cx.decSA` and folded by the `Cx.ser*` lemmas);
  * the one-dimensional transformations (`Cx.thA_transform`, `Cx.psi1_transform`, `Cx.psi5_transform`,
    `Cx.psi20_transform`) send every product in `P800` at `1/(800y)` to `±800y²` times a product in `Q800`, the
    `χ₅`-piece with the sign `χ₅(2) = −1`;
  * **`Cx.F800_transform`**: **`F₈₀₀(1/(800y)) = −800 y² F₈₀₀(y)`**;
  * **`Cx.Phi800_feq`**: with `Φ₈₀₀(u) = F₈₀₀(eᵘ/√800)` (`Cx.Phi800`), **`Φ₈₀₀(−u) = −e^{2u} Φ₈₀₀(u)`** for every
    real `u` (root number `−1`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD800Pe

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The two descriptions of the twisted theta series -/

/-- `O^χ(e^t) = Ψ_χ(t) + Ψ_χ(t + log 4)`. -/
abbrev OX (t : R) : Cx := psiX5 t + psiX5 (t + R.lnat 3)

/-- `θ^χ_A(eˣ) = −2(Ψ_χ(x) + Ψ_χ(x + log 4) + Ψ_χ(x + log 4))`. -/
abbrev thAX (x : R) : Cx := ofR (R.ofQ 2) * -((psiX5 x + psiX5 (x + R.lnat 3)) + psiX5 (x + R.lnat 3))

/-- **`2F₈₀₀` from the `(a, c)` lattice**: `Σ_{a≡1(4), c} χ₅(a² + 4c²)(−1)^c a q^{a²+4c²}` as products. -/
def P800 (t : R) : Cx :=
  ofZ (-1) * (thAt (t + R.lnat 7) * psiC4 (t + R.lnat 1)) +
    ofZ 3 * (thAt (t + R.lnat 7) * (ofZ 5 * psiC4 (t + R.lnat 49))) +
    ofZ 3 * (thAt (t + R.lnat 199) * psiC4 (t + R.lnat 1)) +
    ofZ (-5) * (thAt (t + R.lnat 199) * (ofZ 5 * psiC4 (t + R.lnat 49))) +
    ofZ 1 * (thAX (t + R.lnat 7) * psiC20 (t + R.lnat 1))

/-- **`2F₈₀₀` from the `(a, m)` lattice** (both odd). -/
def Q800 (t : R) : Cx :=
  ofZ 1 * (oddT t * psiC4 t) + ofZ (-3) * (oddT (t + R.lnat 24) * psiC4 t) +
    ofZ (-3) * (oddT t * (ofZ 5 * psiC4 (t + R.lnat 24))) +
    ofZ 5 * (oddT (t + R.lnat 24) * (ofZ 5 * psiC4 (t + R.lnat 24))) + ofZ 1 * (OX t * psiC20 t)

/-- **The χ₅-twist of the theta series of `y² = x³ − x`**: `F₈₀₀(y) = Σ_n χ₅(n) aₙ e^{−2πny}`, `y = e^t`. -/
def F800 (t : R) : Cx := ofR (R.ofQ (invSucc 1)) * P800 t

theorem four_cancel {X Y : Cx} (h : Eqv (ofR (R.ofQ (mq 4)) * X) (ofR (R.ofQ (mq 4)) * Y)) : Eqv X Y :=
  eqv_trans (CE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (invSucc 3)) (.mul (.const (mq 4)) (.var 0)))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (mul_respects (eqv_refl _) h)
    (CE.eqv [Y] (e1 := .mul (.const (invSucc 3)) (.mul (.const (mq 4)) (.var 0))) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering)))

theorem acX (t : R) {K j : Nat} (h : BZD (latAw w5c (R.exp t)) K j) : Eqv (bzs _ h) (thAX (t + R.lnat 7)) :=
  eqv_trans (serAc t h) (mul_respects (eqv_refl _) (neg_respects (add_respects (add_respects (eqv_refl _)
    (psiX5_respects (R.eqv_symm (l7_3 t)))) (psiX5_respects (R.eqv_symm (l7_3 t))))))

theorem out2 (k A B : Cx) : Eqv (k * (A * (ofR (R.ofQ 2) * B))) (ofR (R.ofQ 2) * (k * (A * B))) :=
  CE.eqv [k, A, B] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.const 2) (.var 2))))
    (e2 := .mul (.const 2) (.mul (.var 0) (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

theorem out2s (k A B : Cx) : Eqv (k * ((ofR (R.ofQ 2) * B) * A)) (ofR (R.ofQ 2) * (k * (A * B))) :=
  CE.eqv [k, A, B] (e1 := .mul (.var 0) (.mul (.mul (.const 2) (.var 2)) (.var 1)))
    (e2 := .mul (.const 2) (.mul (.var 0) (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

theorem dist5 (c x1 x2 x3 x4 x5 : Cx) :
    Eqv (c * x1 + c * x2 + c * x3 + c * x4 + c * x5) (c * (x1 + x2 + x3 + x4 + x5)) :=
  CE.eqv [c, x1, x2, x3, x4, x5] (e1 := .add (.add (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (.mul (.var 0) (.var 3))) (.mul (.var 0) (.var 4))) (.mul (.var 0) (.var 5)))
    (e2 := .mul (.var 0) (.add (.add (.add (.add (.var 1) (.var 2)) (.var 3)) (.var 4)) (.var 5)))
    (fun v => by cering) (fun v => by cering)

/-- **The twisted lattice identity in the Mellin variable**: the two descriptions of `2F₈₀₀` agree. -/
theorem tw800 (t : R) : Eqv (Q800 t) (P800 t) := by
  have hy := mel_hy t
  have LT := lattice_tw phi5 phi5_bd hy
  have eG : Eqv (ofZ 2 * bzs _ (zd_latTwR phi5 phi5_bd hy)) (ofR (R.ofQ (mq 4)) * Q800 t) := by
    refine eqv_trans (decG800 hy) (eqv_trans (add5_respects
      (mul_respects (eqv_refl _) (mul_respects (serH1 t _) (serG1 t _)))
      (mul_respects (eqv_refl _) (mul_respects (serH1 t _) (serGd t _)))
      (mul_respects (eqv_refl _) (mul_respects (serHd t _) (serG1 t _)))
      (mul_respects (eqv_refl _) (mul_respects (serHd t _) (serGd t _)))
      (mul_respects (eqv_refl _) (mul_respects (serHc t _) (serGc t _)))) ?_)
    unfold Q800
    exact CE.eqv [ofZ 1, ofZ (-3), ofZ 5, psiC4 t, oddT t, oddT (t + R.lnat 24), psiC4 (t + R.lnat 24), psiC20 t, OX t]
      (e1 := .add (.add (.add (.add
        (.mul (.var 0) (.mul (.mul (.const 2) (.var 3)) (.mul (.const 2) (.var 4))))
        (.mul (.var 1) (.mul (.mul (.const 2) (.var 3)) (.mul (.const 2) (.var 5)))))
        (.mul (.var 1) (.mul (.mul (.const 2) (.mul (.var 2) (.var 6))) (.mul (.const 2) (.var 4)))))
        (.mul (.var 2) (.mul (.mul (.const 2) (.mul (.var 2) (.var 6))) (.mul (.const 2) (.var 5)))))
        (.mul (.var 0) (.mul (.mul (.const 2) (.var 7)) (.mul (.const 2) (.var 8)))))
      (e2 := .mul (.const (mq 4)) (.add (.add (.add (.add
        (.mul (.var 0) (.mul (.var 4) (.var 3)))
        (.mul (.var 1) (.mul (.var 5) (.var 3))))
        (.mul (.var 1) (.mul (.var 4) (.mul (.var 2) (.var 6)))))
        (.mul (.var 2) (.mul (.var 5) (.mul (.var 2) (.var 6)))))
        (.mul (.var 0) (.mul (.var 8) (.var 7)))))
      (fun v => by cering) (fun v => by cering)
  have eA : Eqv (ofZ 2 * bzs _ (zd_latASwR phi5 phi5_bd hy)) (ofR (R.ofQ 2) * P800 t) := by
    refine eqv_trans (decAS hy) (eqv_trans (add5_respects
      (mul_respects (eqv_refl _) (mul_respects (serA1 t _) (serS1 t _)))
      (mul_respects (eqv_refl _) (mul_respects (serA1 t _) (serSd t _)))
      (mul_respects (eqv_refl _) (mul_respects (serAd t _) (serS1 t _)))
      (mul_respects (eqv_refl _) (mul_respects (serAd t _) (serSd t _)))
      (mul_respects (eqv_refl _) (mul_respects (acX t _) (serSc t _)))) ?_)
    unfold P800
    generalize thAt (t + R.lnat 7) = a7; generalize psiC4 (t + R.lnat 1) = p1
    generalize psiC4 (t + R.lnat 49) = p49; generalize thAt (t + R.lnat 199) = a199
    generalize thAX (t + R.lnat 7) = ax; generalize psiC20 (t + R.lnat 1) = c1
    generalize ofZ (-1) = zm1; generalize ofZ 3 = z3; generalize ofZ (-5) = zm5; generalize ofZ 1 = z1
    generalize ofZ 5 = z5
    exact eqv_trans (add5_respects (out2 _ _ _) (out2 _ _ _) (out2 _ _ _) (out2 _ _ _) (out2 _ _ _)) (dist5 _ _ _ _ _ _)
  have eS : Eqv (ofZ 2 * bzs _ (zd_latSAwR phi5 phi5_bd hy)) (ofR (R.ofQ 2) * P800 t) := by
    refine eqv_trans (decSA hy) (eqv_trans (add5_respects
      (mul_respects (eqv_refl _) (mul_respects (serS1 t _) (serA1 t _)))
      (mul_respects (eqv_refl _) (mul_respects (serSd t _) (serA1 t _)))
      (mul_respects (eqv_refl _) (mul_respects (serS1 t _) (serAd t _)))
      (mul_respects (eqv_refl _) (mul_respects (serSd t _) (serAd t _)))
      (mul_respects (eqv_refl _) (mul_respects (serSc t _) (acX t _)))) ?_)
    unfold P800
    generalize thAt (t + R.lnat 7) = a7; generalize psiC4 (t + R.lnat 1) = p1
    generalize psiC4 (t + R.lnat 49) = p49; generalize thAt (t + R.lnat 199) = a199
    generalize thAX (t + R.lnat 7) = ax; generalize psiC20 (t + R.lnat 1) = c1
    generalize ofZ (-1) = zm1; generalize ofZ 3 = z3; generalize ofZ (-5) = zm5; generalize ofZ 1 = z1
    generalize ofZ 5 = z5
    exact eqv_trans (add5_respects (out2s _ _ _) (out2s _ _ _) (out2s _ _ _) (out2s _ _ _) (out2s _ _ _)) (dist5 _ _ _ _ _ _)
  refine four_cancel (eqv_trans (eqv_symm eG) (eqv_trans (mul_respects (eqv_refl _) LT) ?_))
  refine eqv_trans (CE.eqv [ofZ 2, bzs _ (zd_latASwR phi5 phi5_bd hy), bzs _ (zd_latSAwR phi5 phi5_bd hy)]
    (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (add_respects eA eS) ?_)
  exact CE.eqv [P800 t] (e1 := .add (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 0)))
    (e2 := .mul (.const (mq 4)) (.var 0)) (fun v => by cering) (fun v => by cering)

end Cx

end TDLean.Constructive
