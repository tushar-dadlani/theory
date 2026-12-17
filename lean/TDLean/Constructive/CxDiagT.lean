/-
  TDLean.Constructive.CxDiagT -- **D12 (Selberg): a diagonal term is a θ-term**.

  On the diagonal `U = V` the frequencies agree, `α = α′` (`Cx.alF_eq`, by `lnat`-additivity: no division), so
  `z = 2α cos y` is real.  If `U = (r+1)L` and `e^{ℓ_c} = 2cos y`, then with
  **`ℓ = ℓ_c + 2log L − 2log D`** (`D = (b+1)(b′+1)`): `2α cos y = e^{L_r + ℓ}` (`Cx.alpha_r`), hence
  **`e^{qx}e^{−zeˣ} = e^{qx}·e^{−π(r+1)²e^{x+ℓ}}`** (`Cx.diag_term`): every diagonal term of the pair is the `r`-th
  term of the real theta series at `x + ℓ`, with `ℓ` depending only on the pair of pairs.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDiagR
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem lnat_congr {m m' : Nat} (h : m = m') : R.Eqv (R.lnat m) (R.lnat m') := by rw [h]; exact R.eqv_refl _

/-- `log x + log y + log z = log(xyz)` on `Nat` arguments (`lnat k = log(k+1)`). -/
theorem lnat3 (x y z : Nat) : R.Eqv (R.lnat x + R.lnat y + R.lnat z) (R.lnat ((x + 1) * (y + 1) * (z + 1) - 1)) := by
  refine R.eqv_trans (R.add_respects (lnat_add x y) (R.eqv_refl _)) (R.eqv_trans (lnat_add _ z) (lnat_congr ?_))
  have : 1 ≤ (x + 1) * (y + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [Nat.sub_add_cancel this]

/-- From `(x+1)(y+1)(z+1) = (u+1)(v+1)(w+1)`: equal sums of logs. -/
theorem lnat3_eq {x y z u v w : Nat} (h : (x + 1) * (y + 1) * (z + 1) = (u + 1) * (v + 1) * (w + 1)) :
    R.Eqv (R.lnat x + R.lnat y + R.lnat z) (R.lnat u + R.lnat v + R.lnat w) :=
  R.eqv_trans (lnat3 x y z) (R.eqv_trans (lnat_congr (by rw [h])) (R.eqv_symm (lnat3 u v w)))

/-- **On the diagonal `U = V` the frequencies agree.** -/
theorem alF_eq {n a b n' a' b' : Nat} (h : Uf n a b' = Uf n' a' b) : R.Eqv (alF n (θab a b)) (alF n' (θab a' b')) := by
  have e := lnat3_eq (x := n) (y := a) (z := b') (u := n') (v := a') (w := b) (by unfold Uf at h; exact h)
  refine R.exp_respects ?_
  have s1 : R.Eqv (R.Lm n + -θab a b) (R.lpi + ((R.lnat n + R.lnat a + R.lnat b' + -(R.lnat b' + R.lnat b)) +
      (R.lnat n + R.lnat a + R.lnat b' + -(R.lnat b' + R.lnat b)))) :=
    RE.eqv [R.lpi, R.lnat n, R.lnat a, R.lnat b, R.lnat b']
      (e1 := .add (.add (.var 0) (.add (.var 1) (.var 1))) (.neg (.add (.add (.var 3) (.var 3)) (.neg (.add (.var 2) (.var 2))))))
      (e2 := .add (.var 0) (.add (.add (.add (.add (.var 1) (.var 2)) (.var 4)) (.neg (.add (.var 4) (.var 3))))
        (.add (.add (.add (.var 1) (.var 2)) (.var 4)) (.neg (.add (.var 4) (.var 3)))))) fun _ => by simp only [RE.ev]; qeqA
  have s3 : R.Eqv (R.lpi + ((R.lnat n' + R.lnat a' + R.lnat b + -(R.lnat b' + R.lnat b)) +
      (R.lnat n' + R.lnat a' + R.lnat b + -(R.lnat b' + R.lnat b)))) (R.Lm n' + -θab a' b') :=
    RE.eqv [R.lpi, R.lnat n', R.lnat a', R.lnat b, R.lnat b']
      (e1 := .add (.var 0) (.add (.add (.add (.add (.var 1) (.var 2)) (.var 3)) (.neg (.add (.var 4) (.var 3))))
        (.add (.add (.add (.var 1) (.var 2)) (.var 3)) (.neg (.add (.var 4) (.var 3))))))
      (e2 := .add (.add (.var 0) (.add (.var 1) (.var 1))) (.neg (.add (.add (.var 4) (.var 4)) (.neg (.add (.var 2) (.var 2))))))
      fun _ => by simp only [RE.ev]; qeqA
  refine R.eqv_trans s1 (R.eqv_trans ?_ s3)
  exact R.add_respects (R.eqv_refl _) (R.add_respects (R.add_respects e (R.eqv_refl _)) (R.add_respects e (R.eqv_refl _)))

/-- The pair shift `ℓ = ℓ_c + 2log L − 2log D`. -/
abbrev ellP (ℓc : R) (L D : Nat) : R := ℓc + (R.lnat (L - 1) + R.lnat (L - 1)) + -(R.lnat (D - 1) + R.lnat (D - 1))

/-- **`2α cos y = e^{L_r + ℓ}`** for `U = (r+1)L`, `e^{ℓ_c} = 2cos y`. -/
theorem alpha_r {y ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos y)) {n a b b' r L : Nat}
    (hU : Uf n a b' = (r + 1) * L) :
    R.Eqv ((alF n (θab a b) + alF n (θab a b)) * R.cos y) (R.exp (R.Lm r + ellP ℓc L ((b + 1) * (b' + 1)))) := by
  have hpos : 0 < Uf n a b' := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos a)) (Nat.succ_pos b')
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hU; omega)
  have hD : 1 ≤ (b + 1) * (b' + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have e := lnat3_eq (x := n) (y := a) (z := (b + 1) * (b' + 1) - 1) (u := r) (v := L - 1) (w := b) (by
    rw [Nat.sub_add_cancel hD, Nat.sub_add_cancel hL]
    have : (n + 1) * (a + 1) * (b' + 1) = (r + 1) * L := hU
    calc (n + 1) * (a + 1) * ((b + 1) * (b' + 1)) = (n + 1) * (a + 1) * (b' + 1) * (b + 1) := by iring
      _ = (r + 1) * L * (b + 1) := by rw [this])
  refine R.eqv_trans (RE.eqv [alF n (θab a b), R.cos y] (e1 := .mul (.add (.var 0) (.var 0)) (.var 1))
    (e2 := .mul (.var 0) (.mul (.const (mq 2)) (.var 1))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm hℓc)) (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)))
  have s1 : R.Eqv (R.Lm n + -θab a b + ℓc) (R.lpi + ((R.lnat n + R.lnat a + R.lnat ((b + 1) * (b' + 1) - 1)) +
      (R.lnat n + R.lnat a + R.lnat ((b + 1) * (b' + 1) - 1))) + -((R.lnat ((b + 1) * (b' + 1) - 1) + R.lnat b) +
        (R.lnat ((b + 1) * (b' + 1) - 1) + R.lnat b)) + ℓc) :=
    RE.eqv [R.lpi, R.lnat n, R.lnat a, R.lnat b, R.lnat ((b + 1) * (b' + 1) - 1), ℓc]
      (e1 := .add (.add (.add (.var 0) (.add (.var 1) (.var 1))) (.neg (.add (.add (.var 3) (.var 3)) (.neg (.add (.var 2) (.var 2)))))) (.var 5))
      (e2 := .add (.add (.add (.var 0) (.add (.add (.add (.var 1) (.var 2)) (.var 4)) (.add (.add (.var 1) (.var 2)) (.var 4))))
        (.neg (.add (.add (.var 4) (.var 3)) (.add (.var 4) (.var 3))))) (.var 5)) fun _ => by simp only [RE.ev]; qeqA
  have s3 : R.Eqv (R.lpi + ((R.lnat r + R.lnat (L - 1) + R.lnat b) + (R.lnat r + R.lnat (L - 1) + R.lnat b)) +
      -((R.lnat ((b + 1) * (b' + 1) - 1) + R.lnat b) + (R.lnat ((b + 1) * (b' + 1) - 1) + R.lnat b)) + ℓc)
      (R.Lm r + ellP ℓc L ((b + 1) * (b' + 1))) :=
    RE.eqv [R.lpi, R.lnat r, R.lnat (L - 1), R.lnat b, R.lnat ((b + 1) * (b' + 1) - 1), ℓc]
      (e1 := .add (.add (.add (.var 0) (.add (.add (.add (.var 1) (.var 2)) (.var 3)) (.add (.add (.var 1) (.var 2)) (.var 3))))
        (.neg (.add (.add (.var 4) (.var 3)) (.add (.var 4) (.var 3))))) (.var 5))
      (e2 := .add (.add (.var 0) (.add (.var 1) (.var 1))) (.add (.add (.var 5) (.add (.var 2) (.var 2))) (.neg (.add (.var 4) (.var 4)))))
      fun _ => by simp only [RE.ev]; qeqA
  exact R.eqv_trans s1 (R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _)
    (R.add_respects e e)) (R.eqv_refl _)) (R.eqv_refl _)) s3)

/-- **A diagonal term is a θ-term**: `e^{qx}e^{−zeˣ} = e^{qx}·e^{−π(r+1)²e^{x+ℓ}}`. -/
theorem diag_term (q : Q) {y ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos y)) {n a b n' a' b' r L : Nat}
    (hUV : Uf n a b' = Uf n' a' b) (hU : Uf n a b' = (r + 1) * L) (x : R) :
    Eqv (eE (ofR (R.ofQ q)) (-zPr n n' (θab a b) (θab a' b') y) x)
      (ofR (R.exp (R.ofQ q * x)) * qt (x + ellP ℓc L ((b + 1) * (b' + 1))) r) := by
  have hα := alF_eq hUV
  have hZ := alpha_r hℓc (r := r) (b := b) hU
  generalize hZd : R.exp (R.Lm r + ellP ℓc L ((b + 1) * (b' + 1))) = Z at hZ
  have hz : Eqv (zPr n n' (θab a b) (θab a' b') y) (ofR Z) :=
    ⟨R.eqv_trans (R.mul_respects (R.add_respects (R.eqv_refl _) (R.eqv_symm hα)) (R.eqv_refl _)) hZ,
     R.eqv_trans (R.mul_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hα))) (R.eqv_refl _))
       (RE.eqv [alF n (θab a b), R.sin y] (e1 := .mul (.add (.var 0) (.neg (.var 0))) (.var 1)) (e2 := .const 0) fun _ => by
         simp only [RE.ev]; qeqA)⟩
  refine eqv_trans (exp_respects (add_respects (eqv_refl _) (mul_respects (neg_respects hz) (exp_ofR x)))) ?_
  refine eqv_trans (exp_respects (show Eqv _ (ofR (R.ofQ q * x + -(Z * R.exp x))) from
    ⟨RE.eqv [x, Z, R.exp x] (e1 := .add (.add (.mul (.const q) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
        (.add (.mul (.neg (.var 1)) (.var 2)) (.neg (.mul (.neg (.const 0)) (.const 0)))))
      (e2 := .add (.mul (.const q) (.var 0)) (.neg (.mul (.var 1) (.var 2)))) fun _ => by simp only [RE.ev]; qeqA,
     RE.eqv [x, Z, R.exp x] (e1 := .add (.add (.mul (.const q) (.const 0)) (.mul (.const 0) (.var 0)))
        (.add (.mul (.neg (.var 1)) (.const 0)) (.mul (.neg (.const 0)) (.var 2))))
      (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA⟩)) (eqv_trans (exp_ofR _) ?_)
  refine eqv_trans (ofR_respects' (R.exp_add _ _)) (eqv_trans (eqv_symm ofRmul2) (mul_respects (eqv_refl _) (ofR_respects'
    (R.exp_respects (R.neg_respects ?_)))))
  rw [← hZd]
  exact R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [R.Lm r, ellP ℓc L ((b + 1) * (b' + 1)), x]
    (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 2) (.var 1))) fun _ => by
      simp only [RE.ev]; qeqA)) (R.exp_add _ _))

end Cx

end TDLean.Constructive
