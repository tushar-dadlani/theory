/-
  TDLean.Constructive.CxDBNMonoP -- **W1212: real polynomials are monotone above their zero strip** (de Bruijn plan,
  Part A, third module).

  For a root `a = p + ib` and `u = x + iy`, `|(u − a)(u − ā)|² = f(y²)` with `f(Y) = (X + b² − Y)² + 4XY`,
  `X = (x − p)²` (`Cx.dbn_pair_F`), and

      `f(Y) − f(Y') = (Y − Y')·(2X + (Y − b²) + (Y' − b²))`,

  so `f` does not decrease on `Y ≥ b²` (`Cx.dbn_F_mono`). Hence, for a monic real polynomial `P` whose zeros satisfy
  `(Im z)² ≤ E` (`Cx.PStrip P E`):

  * **`Cx.dbn_monoP`**: `|P(x + iy')|² ≤ |P(x + iy)|²` whenever `E ≤ y'² ≤ y²` (no zeros are data: the roots come from
    `Cx.pfactor` inside the proof);
  * **`Cx.dbn_iter_mono`**: the same for the `k`-fold cosine flow `cos(λD)^k P` (`Cx.dbIter`, W1211) above
    `E' ≥ 0` with `E ≤ E' + kλ²`. With `kλ² = 2t ≥ E` the flow is monotone in `|Im z|` on the whole plane: this is the
    closed (≤) form of de Bruijn's theorem for polynomials, the form that passes to limits (cf. `Cx.jg_Qmono`).

  A statement about polynomials. Nothing here concerns `ζ`; RH is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDBNStep

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `f(Y) = (X + B − Y)² + 4XY`. -/
def dbF (X B Y : R) : R := (X + B + -Y) * (X + B + -Y) + R.ofQ (mq 4) * X * Y

theorem dbn_pair_F (a u : Cx) :
    R.Eqv (normSq (dbPair a u)) (dbF ((u.re + -a.re) * (u.re + -a.re)) (a.im * a.im) (u.im * u.im)) :=
  RE.eqv [u.re, u.im, a.re, a.im] (e1 := (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.neg (.var 2)))) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.neg (.neg (.var 3))))))) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.neg (.var 2)))) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.neg (.neg (.var 3)))))))) (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.neg (.var 3))))) (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 0) (.neg (.var 2))))) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.neg (.var 3))))) (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 0) (.neg (.var 2)))))))) (e2 := (.add (.mul (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.neg (.var 2)))) (.mul (.var 3) (.var 3))) (.neg (.mul (.var 1) (.var 1)))) (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.neg (.var 2)))) (.mul (.var 3) (.var 3))) (.neg (.mul (.var 1) (.var 1))))) (.mul (.mul (.const (mq 4)) (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.neg (.var 2))))) (.mul (.var 1) (.var 1))))) fun v => by dbq

theorem dbF_respX {X X' : R} (h : R.Eqv X X') (B Y : R) : R.Eqv (dbF X B Y) (dbF X' B Y) := by
  have e1 : R.Eqv (X + B + -Y) (X' + B + -Y) := R.add_respects (R.add_respects h (R.eqv_refl _)) (R.eqv_refl _)
  exact R.add_respects (R.mul_respects e1 e1) (R.mul_respects (R.mul_respects (R.eqv_refl _) h) (R.eqv_refl _))

/-- **`f` does not decrease on `Y ≥ B`.** -/
theorem dbn_F_mono {X B Y Y' : R} (hX : R.Le (R.ofQ 0) X) (hB : R.Le B Y') (hY : R.Le Y' Y) :
    R.Le (dbF X B Y') (dbF X B Y) := by
  have h1 : R.Le (R.ofQ 0) (Y + -Y') :=
    R.le_of_eqv_of_le (RE.eqv [Y'] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by dbq)
      (R.add_le_add hY (R.le_refl _))
  have h2 : R.Le (R.ofQ 0) (Y' + -B) :=
    R.le_of_eqv_of_le (RE.eqv [B] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by dbq)
      (R.add_le_add hB (R.le_refl _))
  have h3 : R.Le (R.ofQ 0) (Y + -B) := R.le_trans h2 (R.add_le_add hY (R.le_refl _))
  have h4 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * X + (Y + -B) + (Y' + -B)) :=
    R.add_nonneg' (R.add_nonneg' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hX) h3) h2
  have h5 := R.add_le_add (R.le_refl (dbF X B Y')) (R.mul_nonneg h1 h4)
  refine R.le_of_eqv_of_le (RE.eqv [dbF X B Y'] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by dbq)
    (R.le_of_le_of_eqv h5 ?_)
  exact RE.eqv [X, B, Y, Y'] (e1 := (.add (.add (.mul (.add (.add (.var 0) (.var 1)) (.neg (.var 3))) (.add (.add (.var 0) (.var 1)) (.neg (.var 3)))) (.mul (.mul (.const (mq 4)) (.var 0)) (.var 3))) (.mul (.add (.var 2) (.neg (.var 3))) (.add (.add (.mul (.const (mq 2)) (.var 0)) (.add (.var 2) (.neg (.var 1)))) (.add (.var 3) (.neg (.var 1))))))) (e2 := (.add (.mul (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.add (.add (.var 0) (.var 1)) (.neg (.var 2)))) (.mul (.mul (.const (mq 4)) (.var 0)) (.var 2)))) fun v => by dbq

/-- **One pair is monotone above its root**: `Re u' = Re u` and `b² ≤ (Im u')² ≤ (Im u)²`. -/
theorem dbn_pair_mono {a u u' : Cx} (hre : R.Eqv u'.re u.re) (hb : R.Le (a.im * a.im) (u'.im * u'.im))
    (hY : R.Le (u'.im * u'.im) (u.im * u.im)) : R.Le (normSq (dbPair a u')) (normSq (dbPair a u)) := by
  have eX : R.Eqv ((u'.re + -a.re) * (u'.re + -a.re)) ((u.re + -a.re) * (u.re + -a.re)) :=
    R.mul_respects (R.add_respects hre (R.eqv_refl _)) (R.add_respects hre (R.eqv_refl _))
  refine R.le_of_eqv_of_le (R.eqv_trans (dbn_pair_F a u') (dbF_respX eX _ _))
    (R.le_of_le_of_eqv (dbn_F_mono (R.mul_self_nonneg _) hb hY) (R.eqv_symm (dbn_pair_F a u)))

/-- The product over a root list. -/
theorem dbn_pp_mono {u u' : Cx} {E : R} (hre : R.Eqv u'.re u.re) (hE : R.Le E (u'.im * u'.im))
    (hY : R.Le (u'.im * u'.im) (u.im * u.im)) :
    ∀ zs : List Cx, (∀ a, a ∈ zs → R.Le (a.im * a.im) E) → R.Le (normSq (dbPP zs u')) (normSq (dbPP zs u))
  | [], _ => R.le_refl _
  | a :: zs, hs => by
    have h1 := dbn_pair_mono (a := a) hre (R.le_trans (hs a (List.Mem.head _)) hE) hY
    have h2 := dbn_pp_mono hre hE hY zs (fun b hb => hs b (List.Mem.tail _ hb))
    exact R.le_of_eqv_of_le (normSq_mul _ _) (R.le_of_le_of_eqv (rmul_le2 h1 h2
      (R.le_trans (normSq_nonneg _) h1) (normSq_nonneg _)) (R.eqv_symm (normSq_mul _ _)))

/-- **Square roots are monotone**: `0 ≤ a`, `0 ≤ b`, `a² ≤ b²` give `a ≤ b`. -/
theorem dbn_sqrt_le {a b : R} (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b) (h : R.Le (a * a) (b * b)) :
    R.Le a b := by
  refine R.le_of_not_lt fun hlt => ?_
  obtain ⟨c, hc⟩ := dbn_lt_gap hlt
  have hbc : R.Le (R.ofQ 0) (b + R.ofQ (invSucc c)) := R.add_nonneg' hb (dbn_inv_nn c)
  have s1 := rmul_le2 hc hc ha hbc
  have hcc := dbn_prod_ge (R.le_refl (R.ofQ (invSucc c))) (R.le_refl (R.ofQ (invSucc c)))
  have s2 : R.Le (b * b + R.ofQ (invSucc ((c + 1) * (c + 1))))
      ((b + R.ofQ (invSucc c)) * (b + R.ofQ (invSucc c))) := by
    refine R.le_trans (R.add_le_add (R.le_refl _) hcc) ?_
    have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * b * R.ofQ (invSucc c)) :=
      R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hb) (dbn_inv_nn c)
    refine R.le_of_eqv_of_le (RE.eqv [b * b + R.ofQ (invSucc c) * R.ofQ (invSucc c)] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by dbq) (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) h2) ?_)
    exact RE.eqv [b, R.ofQ (invSucc c)]
      (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.mul (.const (mq 2)) (.var 0)) (.var 1)))
      (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) fun v => by dbq
  exact dbn_absurd (R.le_trans s2 (R.le_trans s1 h))

/-- **Polynomial monotonicity**: for a monic real `p` (degree `n`) with `PStrip p E`, `Re z' = Re z` and
  `E ≤ (Im z')² ≤ (Im z)²` give `|p(z')|² ≤ |p(z)|²`. -/
theorem dbn_monoP {n : Nat} {p : List Cx} (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    (hr : PReal p) {E : R} (hs : PStrip p E) {z z' : Cx} (hre : R.Eqv z'.re z.re)
    (hE : R.Le E (z'.im * z'.im)) (hY : R.Le (z'.im * z'.im) (z.im * z.im)) :
    R.Le (normSq (peval p z')) (normSq (peval p z)) := by
  have hf := (pfactor n p hlen hlead).2.2
  have hR : ∀ w, w ∈ (pfactor n p hlen hlead).1 → R.Le (w.im * w.im) E :=
    fun w hw => hs w (pfactor_root hlen hlead hw)
  have h4 := dbn_pp_mono hre hE hY _ hR
  exact dbn_sqrt_le (normSq_nonneg _) (normSq_nonneg _)
    (R.le_of_eqv_of_le (dbn_sq hf hr z') (R.le_of_le_of_eqv h4 (R.eqv_symm (dbn_sq hf hr z))))

/-- **The cosine flow of a real polynomial is monotone above the shrunk strip**: `PStrip p E`, `λ ≥ 1/(b+1)`,
  `E' ≥ 0`, `E ≤ E' + kλ²`, `Re z' = Re z` and `E' ≤ (Im z')² ≤ (Im z)²` give
  `|cos(λD)^k p (z')|² ≤ |cos(λD)^k p (z)|²`. -/
theorem dbn_iter_mono {n : Nat} {p : List Cx} (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    (hr : PReal p) {E l : R} {b : Nat} (hs : PStrip p E) (hl : R.Le (R.ofQ (invSucc b)) l) (k : Nat) {E' : R}
    (hE0 : R.Le (R.ofQ 0) E') (hEE : R.Le E (E' + R.ofQ (mq k) * (l * l))) {z z' : Cx} (hre : R.Eqv z'.re z.re)
    (hE : R.Le E' (z'.im * z'.im)) (hY : R.Le (z'.im * z'.im) (z.im * z.im)) :
    R.Le (normSq (peval (dbIter l k p) z')) (normSq (peval (dbIter l k p) z)) :=
  dbn_monoP (by rw [dbIter_length]; exact hlen) (dbIter_lead l hlen hlead k) (dbIter_real l hr k)
    (dbn_iter hlen hlead hr hs hl k E' hE0 hEE) hre hE hY

end Cx

end TDLean.Constructive
