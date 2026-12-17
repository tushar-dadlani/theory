/-
  TDLean.Constructive.CxSegPoisson -- **the discrete Poisson bound along a real segment** (W719, sharp Turing sides,
  part 2).

  For `g(u) = Σ_{k≤K} a_k uᵏ` on the real segment `[α, β]` of the model coordinate: `Re g(x) = Σ_k Re a_k xᵏ`
  (`Cx.re_poly_real`), so `∫_α^β Re g = Σ_k Re a_k (β^{k+1} − α^{k+1})/(k+1)` (`Cx.integral_rpP'`), and with the
  segment functional `c_k = q⁻ᵏ (β^{k+1} − α^{k+1})/(k+1)` (`Cx.segc`, `q q⁻¹ = 1`) this is
  `Re Σ_k a_k qᵏ c_k` (`Cx.seg_int_re`). The discrete Schwarz formula (`Cx.schwarz_low`) then gives
  **`Σ_j (Re H_j[c] − D) λ_j ≤ ∫_α^β Re g`** whenever `Re g(qω^j) ≤ λ_j` and `Re H_j[c] ≤ D` (`Cx.seg_poisson`): a lower
  bound for the integral of a harmonic function along the segment from upper bounds at the samples alone. For real
  `c`, `Re H_j[c] ≤ (2/2^m) Σ_{l<K} |c_{l+1}|` (`Cx.swKc_re_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRPolyInt
import TDLean.Constructive.CxSchwarzD
import TDLean.Constructive.CxZetaDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The segment functional `c_k = q⁻ᵏ (β^{k+1} − α^{k+1})/(k+1)`, `qi = q⁻¹`. -/
def segc (qi α β : Q) (k : Nat) : Cx :=
  ofR (R.pw (R.ofQ qi) k * (R.ofQ (invSucc k) * (R.pw (R.ofQ β) (k + 1) + -R.pw (R.ofQ α) (k + 1))))

theorem rpw_unit {q qi : Q} (hq : Q.Eqv (q * qi) 1) : ∀ k, R.Eqv (R.pw (R.ofQ q) k * R.pw (R.ofQ qi) k) (R.ofQ 1)
  | 0 => RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by simp only [RE.ev]; decide
  | k + 1 => by
    have ih := rpw_unit hq k
    have e : R.Eqv (R.pw (R.ofQ q) k * R.ofQ q * (R.pw (R.ofQ qi) k * R.ofQ qi))
        ((R.pw (R.ofQ q) k * R.pw (R.ofQ qi) k) * R.ofQ (q * qi)) :=
      RE.eqv [R.pw (R.ofQ q) k, R.pw (R.ofQ qi) k] (e1 := .mul (.mul (.var 0) (.const q)) (.mul (.var 1) (.const qi)))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.const (q * qi))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring
    exact R.eqv_trans e (R.eqv_trans (R.mul_respects ih (R.ofQ_eqv hq))
      (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by simp only [RE.ev]; decide))

/-- **`Re g(x) = Σ_k Re a_k xᵏ`** on the real axis. -/
theorem re_poly_real (a : Nat → Cx) (x : R) : ∀ n,
    R.Eqv (esum (fun k => a k * pow (ofR x) k) n).re (rpP (fun k => (a k).re) n x)
  | 0 => R.eqv_refl _
  | n + 1 => R.add_respects (re_poly_real a x n) (R.eqv_trans (mul_respects (eqv_refl _) (pow_ofR x n)).1
      (RE.eqv [(a n).re, (a n).im, R.pw x n] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))
        (e2 := .mul (.var 0) (.var 2)) fun v => by qringc))

theorem seg_term (a : Cx) (P Pi c : R) (h : R.Eqv (P * Pi) (R.ofQ 1)) :
    R.Eqv ((a * ofR P) * ofR (Pi * c)).re (a.re * c) := by
  have e : R.Eqv ((a * ofR P) * ofR (Pi * c)).re (a.re * ((P * Pi) * c)) :=
    RE.eqv [a.re, a.im, P, Pi, c]
      (e1 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.mul (.var 3) (.var 4)))
        (.neg (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))) (.const 0))))
      (e2 := .mul (.var 0) (.mul (.mul (.var 2) (.var 3)) (.var 4))) fun v => by qringc
  exact R.eqv_trans e (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects h (R.eqv_refl _))
    (RE.eqv [c] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)))

/-- **`Re Σ_k a_k qᵏ c_k = F(β) − F(α)`**, `F` the primitive of `Σ_k Re a_k xᵏ`. -/
theorem seg_int_re (a : Nat → Cx) {q qi : Q} (hq : Q.Eqv (q * qi) 1) (α β : Q) : ∀ n,
    R.Eqv (esum (fun k => bcc a (R.ofQ q) k * segc qi α β k) n).re
      (rpI (fun k => (a k).re) n (R.ofQ β) + -rpI (fun k => (a k).re) n (R.ofQ α))
  | 0 => RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun v => by simp only [RE.ev]; decide
  | n + 1 => by
    have t1 : R.Eqv (bcc a (R.ofQ q) n * segc qi α β n).re ((a n).re * (R.ofQ (invSucc n) *
        (R.pw (R.ofQ β) (n + 1) + -R.pw (R.ofQ α) (n + 1)))) :=
      R.eqv_trans (mul_respects (mul_respects (eqv_refl _) (pow_ofR _ n)) (eqv_refl _)).1
        (seg_term _ _ _ _ (rpw_unit hq n))
    refine R.eqv_trans (R.add_respects (seg_int_re a hq α β n) t1) ?_
    show R.Eqv _ (rpI (fun k => (a k).re) n (R.ofQ β) + (a n).re * (R.ofQ (invSucc n) * R.pw (R.ofQ β) (n + 1)) +
      -(rpI (fun k => (a k).re) n (R.ofQ α) + (a n).re * (R.ofQ (invSucc n) * R.pw (R.ofQ α) (n + 1))))
    exact RE.eqv [rpI (fun k => (a k).re) n (R.ofQ β), rpI (fun k => (a k).re) n (R.ofQ α), (a n).re,
        R.pw (R.ofQ β) (n + 1), R.pw (R.ofQ α) (n + 1)]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.mul (.var 2) (.mul (.const (invSucc n)) (.add (.var 3) (.neg (.var 4))))))
      (e2 := .add (.add (.var 0) (.mul (.var 2) (.mul (.const (invSucc n)) (.var 3))))
        (.neg (.add (.var 1) (.mul (.var 2) (.mul (.const (invSucc n)) (.var 4)))))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
          Int.natCast_mul]; iring

/-- **The discrete Poisson bound along a real segment**: upper bounds `λ_j` for `Re g` at the samples `qω^j` and a
  bound `D ≥ Re H_j[c]` give `Σ_j (Re H_j[c] − D) λ_j ≤ ∫_α^β h` for any uniformly continuous `h` agreeing with
  `Re g` at the rational points of `[α, β]`. -/
theorem seg_poisson {a : Nat → Cx} {K m : Nat} (ha0 : Eqv (a 0) (ofR (R.ofQ 0))) (hK : 2 * K < 2 ^ m)
    {q qi : Q} (hq : Q.Eqv (q * qi) 1) {α β : Q} (hab : Q.Le α β) {h : R → R} {M : Nat} {ω : Nat → Nat}
    (hh : R.UCOn h M ω) (ha : Q.Le (Q.abs α) (mq M)) (hb : Q.Le (Q.abs β) (mq M))
    (hag : ∀ t : Q, Q.Le α t → Q.Le t β →
      R.Eqv (h (R.ofQ t)) (esum (fun k => a k * pow (ofR (R.ofQ t)) k) (K + 1)).re)
    {D : R} {lam : Nat → R} (hg : ∀ j, j < 2 ^ m → R.Le (bcG a K m (R.ofQ q) j).re (lam j))
    (hD : ∀ j, j < 2 ^ m → R.Le (swKc K m j (segc qi α β)).re D) :
    R.Le (esum (fun j => ofR (((swKc K m j (segc qi α β)).re + -D) * lam j)) (2 ^ m)).re (R.integral hh ha hb) := by
  have hI := integral_rpP' hh hab ha hb (fun k => (a k).re) (K + 1)
    (fun t h1 h2 => R.eqv_trans (hag t h1 h2) (re_poly_real a _ (K + 1)))
  exact R.le_of_le_of_eqv (schwarz_low ha0 hK (segc qi α β) hg hD)
    (R.eqv_trans (seg_int_re a hq α β (K + 1)) (R.eqv_symm hI))

/-- **The kernel against a real functional**: `Re H_j[c] ≤ (2/2^m) Σ_{l<K} |c_{l+1}|` for `c_l = y_l` real. -/
theorem swKc_re_le (K m j : Nat) (y : Nat → R) :
    R.Le (swKc K m j (fun l => ofR (y l))).re
      (R.ofQ (mq 2 * invSucc (2 ^ m - 1)) * (esum (fun l => ofR (R.abs (y (l + 1)))) K).re) := by
  have hs : Q.Le 0 (mq 2 * invSucc (2 ^ m - 1)) := Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg _)
  have e : R.Eqv (swKc K m j (fun l => ofR (y l))).re (R.ofQ (mq 2 * invSucc (2 ^ m - 1)) *
      (esum (fun l => pow (ωm m) ((2 ^ m - (l + 1)) * j) * ofR (y (l + 1))) K).re) :=
    RE.eqv [(esum (fun l => pow (ωm m) ((2 ^ m - (l + 1)) * j) * ofR (y (l + 1))) K).re,
        (esum (fun l => pow (ωm m) ((2 ^ m - (l + 1)) * j) * ofR (y (l + 1))) K).im]
      (e1 := .add (.mul (.const (mq 2 * invSucc (2 ^ m - 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .mul (.const (mq 2 * invSucc (2 ^ m - 1))) (.var 0)) fun v => by qringc
  refine R.le_of_eqv_of_le e (R.mul_le_mul_ofQ hs (esum_re_le (fun l _ => ?_)))
  have h1 : R.Eqv (pow (ωm m) ((2 ^ m - (l + 1)) * j) * ofR (y (l + 1))).re
      ((pow (ωm m) ((2 ^ m - (l + 1)) * j)).re * y (l + 1)) :=
    RE.eqv [(pow (ωm m) ((2 ^ m - (l + 1)) * j)).re, (pow (ωm m) ((2 ^ m - (l + 1)) * j)).im, y (l + 1)]
      (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (e2 := .mul (.var 0) (.var 2))
      fun v => by qringc
  refine R.le_of_eqv_of_le h1 (R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) ?_))
  exact R.le_trans (R.mul_le_mul_nonneg (ωpow_re_le m _) (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv [R.abs (y (l + 1))]
    (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num,
      mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))

end Cx

end TDLean.Constructive
