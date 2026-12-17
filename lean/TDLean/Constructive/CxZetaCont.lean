/-
  TDLean.Constructive.CxZetaCont -- `ζ` continued to `Re s > 0`, with the pole at `1` explicit.

  * **The head of a power series** (`Cx.psum_head`): `Σ aₖ wᵏ = a₀ + w · Σ aₖ₊₁ wᵏ`, so
    `‖Σ aₖ wᵏ − a₀‖ ≤ (B C + 2) ‖w‖` on `‖w‖ ≤ M` (`Cx.psum_head_le`).
  * **`φ(w) = (1 − e^{−w})/w = Σ (−1)ᵏ wᵏ/(k+1)!`** (`Cx.phi`), entire, with `‖φ(w) − 1‖ ≤ C ‖w‖`.
  * With `L = log (n+2) − log (n+1) ∈ [1/(n+2), 1/(n+1)]` (`R.lnat_gap`, `R.lnat_gap_up`), the
    terms `cₙ(s) = (n+1)^{−s} (1 − (n+1) L φ((s−1) L))` (`Cx.cterm`) have
    `‖cₙ(s)‖ ≤ K (n+1)^{−1−Re s}` on `‖s‖ ≤ S`, `K = 2(1 + (C+2)(S+1))` (`Cx.cterm_le`).
    No division by `s − 1` anywhere: the terms are defined at `s = 1` too.
  * **`η(s) = Σ cₙ(s)`** on `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S` (`Cx.eta`), via a generic Dirichlet-type
    summation (`Cx.dSeq`: terms `≤ K (n+1)^{−1−δ}`, modulus `(K(j+1)(k+1)+1)^{j+1}`); and
    **`ζ(s) = 1/(s−1) + η(s)`** for `s` apart from `1` (`Cx.zetaC`). At `s = 1`, `η(1)` is
    Euler's constant `Σ (1/(n+1) − log((n+2)/(n+1)))` (`Cx.eulerGamma`).
  * **Agreement** (`Cx.zeta_eqv_zetaC`): on `Re s ≥ 1 + 1/(j+1)`, `Σ n^{−s} = 1/(s−1) + η(s)`.
    From `w φ(w) = 1 − e^{−w}` (`Cx.phi_identity`, via `exp = Σ` and the head), the terms
    telescope: `cₙ(s) = (n+1)^{−s} − ((n+1)^{1−s} − (n+2)^{1−s})/(s−1)` (`Cx.cterm_identity`),
    and `(N+2)^{1−s} → 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZeta
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The head of a power series -/

theorem head_base (a0 a1 w : Cx) :
    Eqv (a0 * ofR (R.ofQ 1) + a1 * (ofR (R.ofQ 1) * w))
      (a0 * ofR (R.ofQ 1) + w * (a1 * ofR (R.ofQ 1))) :=
  ⟨RE.eqv [a0.re, a0.im, a1.re, a1.im, w.re, w.im]
    (e1 := (.add (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0)))) (.add (.mul
      (.var 2) (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.mul
      (.var 3) (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4))))))))
    (e2 := (.add (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0)))) (.add (.mul
      (.var 4) (.add (.mul (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0))))) (.neg (.mul
      (.var 5) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [a0.re, a0.im, a1.re, a1.im, w.re, w.im]
    (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))) (.add (.mul (.var 2)
      (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4)))) (.mul (.var 3) (.add (.mul
      (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5))))))))
    (e2 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))) (.add (.mul (.var 4)
      (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1)))) (.mul (.var 5) (.add (.mul
      (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem head_step (A w T c P : Cx) : Eqv ((A + w * T) + c * (P * w)) (A + w * (T + c * P)) :=
  ⟨RE.eqv [A.re, A.im, w.re, w.im, T.re, T.im, c.re, c.im, P.re, P.im]
    (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
      (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 2)) (.neg (.mul (.var 9) (.var 3))))) (.neg
      (.mul (.var 7) (.add (.mul (.var 8) (.var 3)) (.mul (.var 9) (.var 2))))))))
    (e2 := (.add (.var 0) (.add (.mul (.var 2) (.add (.var 4) (.add (.mul (.var 6) (.var 8)) (.neg
      (.mul (.var 7) (.var 9)))))) (.neg (.mul (.var 3) (.add (.var 5) (.add (.mul (.var 6) (.var
      9)) (.mul (.var 7) (.var 8)))))))))
    fun v => by qring,
  RE.eqv [A.re, A.im, w.re, w.im, T.re, T.im, c.re, c.im, P.re, P.im]
    (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.add
      (.mul (.var 6) (.add (.mul (.var 8) (.var 3)) (.mul (.var 9) (.var 2)))) (.mul (.var 7)
      (.add (.mul (.var 8) (.var 2)) (.neg (.mul (.var 9) (.var 3))))))))
    (e2 := (.add (.var 1) (.add (.mul (.var 2) (.add (.var 5) (.add (.mul (.var 6) (.var 9)) (.mul
      (.var 7) (.var 8))))) (.mul (.var 3) (.add (.var 4) (.add (.mul (.var 6) (.var 8)) (.neg
      (.mul (.var 7) (.var 9)))))))))
    fun v => by qring⟩

theorem head_lim (F A A2 w G T : Cx) :
    Eqv (F + -(A + w * G)) (-((A2 + w * T) + -F) + ((A2 + -A) + w * (T + -G))) :=
  ⟨RE.eqv [F.re, F.im, A.re, A.im, A2.re, A2.im, w.re, w.im, G.re, G.im, T.re, T.im]
    (e1 := (.add (.var 0) (.neg (.add (.var 2) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7)
      (.var 9))))))))
    (e2 := (.add (.neg (.add (.add (.var 4) (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7)
      (.var 11))))) (.neg (.var 0)))) (.add (.add (.var 4) (.neg (.var 2))) (.add (.mul (.var 6)
      (.add (.var 10) (.neg (.var 8)))) (.neg (.mul (.var 7) (.add (.var 11) (.neg (.var
      9)))))))))
    fun v => by qring,
  RE.eqv [F.re, F.im, A.re, A.im, A2.re, A2.im, w.re, w.im, G.re, G.im, T.re, T.im]
    (e1 := (.add (.var 1) (.neg (.add (.var 3) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var
      8)))))))
    (e2 := (.add (.neg (.add (.add (.var 5) (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var
      10)))) (.neg (.var 1)))) (.add (.add (.var 5) (.neg (.var 3))) (.add (.mul (.var 6) (.add
      (.var 11) (.neg (.var 9)))) (.mul (.var 7) (.add (.var 10) (.neg (.var 8))))))))
    fun v => by qring⟩

theorem add_sub_cancel_left (A X : Cx) : Eqv ((A + X) + -A) X :=
  ⟨RE.eqv [A.re, A.im, X.re, X.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 0))))
    (e2 := (.var 2))
    fun v => by qring,
  RE.eqv [A.re, A.im, X.re, X.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 1))))
    (e2 := (.var 3))
    fun v => by qring⟩

/-- The shifted coefficients `aₖ₊₁`. -/
def shiftC (a : Nat → Cx) (k : Nat) : Cx := a (k + 1)

theorem tm_succ_le (k : Nat) : Q.Le (tm (mq 1) (k + 1)) (tm (mq 1) k) := by
  change Q.Le (tm (mq 1) k * mq 1 * invSucc k) _
  exact Q.le_of_le_of_eqv (Q.mul_le_mul_left' (tm_nonneg 1 k) (show Q.Le (mq 1 * invSucc k) 1 by
    unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega)
      |> Q.le_of_eqv_of_le (Q.eqv_symm (Q.mul_assoc _ _ _)))
    (qmul_one _)

theorem shift_exp {a : Nat → Cx} {B : Nat} (hA : ExpCoeffs a B) : ExpCoeffs (shiftC a) B :=
  fun k => R.le_trans (hA (k + 1)) (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _) (tm_succ_le k)))

theorem psumN_head (a : Nat → Cx) (w : Cx) : ∀ N,
    Eqv (psumN a w (N + 1)) (a 0 * pow w 0 + w * psumN (shiftC a) w N)
  | 0 => head_base _ _ _
  | N + 1 => eqv_trans (add_respects (psumN_head a w N) (eqv_refl _)) (head_step _ _ _ _ _)

theorem sub_self_zero (A : Cx) : Eqv (A + -A) (ofR (R.ofQ 0)) :=
  ⟨R.sub_self_eqv _, R.sub_self_eqv _⟩

/-- **The head**: `Σ aₖ wᵏ = a₀ + w · Σ aₖ₊₁ wᵏ`. -/
theorem psum_head {a : Nat → Cx} {B : Nat} (hA : ExpCoeffs a B) (w : Cx) :
    Eqv (psum a B hA w) (a 0 + w * psum (shiftC a) B (shift_exp hA) w) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 2 + 2 * cxM w) fun k => ?_)
  have e1 := psum_spec hA w k (psumμ B (cxM w) k + 1) (Nat.le_succ _)
  have e2 := psum_spec (shift_exp hA) w k (psumμ B (cxM w) k) (Nat.le_refl _)
  have hd := psumN_head a w (psumμ B (cxM w) k)
  have h0 : R.Le (norm (a 0 * pow w 0 + -a 0)) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (mul_one_eqv _) (eqv_refl _))
      (sub_self_zero _)))
  have hw := norm_le_cxM w
  generalize psumN a w (psumμ B (cxM w) k + 1) = S at e1 hd
  generalize psumN (shiftC a) w (psumμ B (cxM w) k) = T at e2 hd
  generalize psum a B hA w = Fv at e1 ⊢
  generalize psum (shiftC a) B (shift_exp hA) w = G at e2 ⊢
  generalize a 0 * pow w 0 = A2 at hd h0
  refine R.le_of_eqv_of_le (norm_respects (head_lim Fv (a 0) A2 w G T)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_neg _)
      (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm hd) (eqv_refl _))) e1))
      (R.le_trans (norm_add_le _ _) (R.add_le_add h0 (R.le_trans (norm_mul_le_of hw)
        (R.mul_le_mul_ofQ (ofInt_nonneg _) e2))))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k)) (.add (.const 0)
    (.mul (.const (mq (cxM w))) (.const (invSucc k + invSucc k)))))
    (e2 := .add (.const 0) (.const (ofInt ((2 + 2 * cxM w : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- **`‖Σ aₖ wᵏ − a₀‖ ≤ (B C + 2) ‖w‖`** on `‖w‖ ≤ M`, `C = Cbd M`. -/
theorem psum_head_le {a : Nat → Cx} {B : Nat} (hA : ExpCoeffs a B) {M : Nat} {w : Cx}
    (hw : R.Le (norm w) (R.ofQ (mq M))) :
    R.Le (norm (psum a B hA w + -a 0)) (R.ofQ (mq (B * Cbd M + 2)) * norm w) :=
  R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (psum_head hA w) (eqv_refl _))
    (add_sub_cancel_left _ _))) (R.le_trans (norm_mul_le _ _) (R.le_of_eqv_of_le (R.mul_comm _ _)
      (R.mul_le_mul_nonneg (psum_norm (shift_exp hA) hw) (norm_nonneg w))))

/-! ## `φ(w) = (1 − e^{−w})/w` -/

/-- `(−1)ᵏ`. -/
def alt : Nat → Q
  | 0 => 1
  | k + 1 => -alt k

theorem abs_alt : ∀ k, Q.Eqv (Q.abs (alt k)) 1
  | 0 => Q.eqv_refl _
  | k + 1 => Q.eqv_trans (Q.abs_neg _) (abs_alt k)

/-- The coefficients `(−1)ᵏ/(k+1)!`. -/
def phiCoef (k : Nat) : Cx := ofR (R.ofQ (alt k * tm (mq 1) (k + 1)))

theorem phi_exp : ExpCoeffs phiCoef 1 := fun k =>
  R.le_of_eqv_of_le (norm_ofR _) (R.abs_ofQ_le (Q.le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans
    (Q.abs_mul _ _) (Q.eqv_trans (Q.mul_respects (abs_alt k) (Q.abs_of_nonneg (tm_nonneg 1 _)))
      (one_mul' _)))) (Q.le_trans (tm_succ_le k) (Q.le_of_eqv (Q.eqv_symm (one_mul' _))))))

/-- **`φ(w) = Σ (−1)ᵏ wᵏ/(k+1)!`**. -/
def phi (w : Cx) : Cx := psum phiCoef 1 phi_exp w

theorem phi_respects {w w' : Cx} (h : Eqv w w') : Eqv (phi w) (phi w') := psum_respects _ h

/-- **`‖φ(w) − 1‖ ≤ (C + 2) ‖w‖`** on `‖w‖ ≤ M`. -/
theorem phi_sub_one_le {M : Nat} {w : Cx} (hw : R.Le (norm w) (R.ofQ (mq M))) :
    R.Le (norm (phi w + -ofR (R.ofQ 1))) (R.ofQ (mq (Cbd M + 2)) * norm w) := by
  have h := psum_head_le phi_exp hw
  rw [Nat.one_mul] at h
  exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects
    (show Eqv (ofR (R.ofQ 1)) (phiCoef 0) from ⟨R.ofQ_eqv (by
      unfold Q.Eqv; simp only [alt, tm, mul_num, mul_den, invSucc, mq, ofInt,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; decide),
      R.eqv_refl _⟩)))) h

/-! ## `L = log (n+2) − log (n+1)` -/

/-- **`log (n+2) − log (n+1) ≤ 1/(n+1)`**, from `1 + L ≤ e^L = (n+2)/(n+1)`. -/
theorem _root_.TDLean.Constructive.R.lnat_gap_up (n : Nat) :
    R.Le (R.lnat (n + 1) + -R.lnat n) (R.ofQ (invSucc n)) := by
  have hL0 := R.sub_nonneg (R.lnat_le (Nat.le_succ n))
  have h := R.le_of_le_of_eqv (R.one_add_le_exp hL0) (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.exp_lnat (n + 1)) (R.exp_neg_lnat n)))
  generalize R.lnat (n + 1) + -R.lnat n = L at h ⊢
  exact R.le_of_eqv_of_le (RE.eqv [L] (e1 := .var 0)
    (e2 := .add (.add (.const 1) (.var 0)) (.neg (.const 1))) fun v => by qring)
    (R.le_of_le_of_eqv (R.add_le_add h (R.le_refl _)) (RE.eqv []
      (e1 := .add (.mul (.const (mq (n + 1 + 1))) (.const (invSucc n))) (.neg (.const 1)))
      (e2 := .const (invSucc n)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

/-- `L(n) = log (n+2) − log (n+1)`. -/
def lgap (n : Nat) : R := R.lnat (n + 1) + -R.lnat n

/-- `X(n) = (n+1) L(n) ∈ [(n+1)/(n+2), 1]`. -/
def xgap (n : Nat) : R := R.ofQ (mq (n + 1)) * lgap n

theorem lgap_nonneg (n : Nat) : R.Le (R.ofQ 0) (lgap n) := R.sub_nonneg (R.lnat_le (Nat.le_succ n))

theorem xgap_le_one (n : Nat) : R.Le (xgap n) (R.ofQ 1) :=
  R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.lnat_gap_up n)) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq (n + 1))) (.const (invSucc n))) (e2 := .const 1) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      first | iring | (push_cast; iring)))

theorem xgap_nonneg (n : Nat) : R.Le (R.ofQ 0) (xgap n) :=
  R.ofQ_mul_nonneg (ofInt_nonneg _) (lgap_nonneg n)

/-- `|1 − X(n)| ≤ 1/(n+1)`. -/
theorem one_sub_xgap_le (n : Nat) : R.Le (R.abs (R.ofQ 1 + -xgap n)) (R.ofQ (invSucc n)) := by
  refine R.le_of_eqv_of_le (R.abs_of_nonneg (R.sub_nonneg (xgap_le_one n))) (R.le_trans
    (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_le_mul_ofQ (ofInt_nonneg _)
      (R.lnat_gap n)))) (R.le_of_eqv_of_le (RE.eqv []
        (e1 := .add (.const 1) (.neg (.mul (.const (mq (n + 1))) (.const (invSucc (n + 1))))))
        (e2 := .const (invSucc (n + 1))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
            mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
        (R.ofQ_le (invSucc_anti (Nat.le_succ n)))))

/-! ## The terms `cₙ(s)` -/

theorem bracket_alg (X P : Cx) :
    Eqv (ofR (R.ofQ 1) + -(X * P))
      ((ofR (R.ofQ 1) + -X) + -(X * (P + -ofR (R.ofQ 1)))) :=
  ⟨RE.eqv [X.re, X.im, P.re, P.im]
    (e1 := (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var
      3)))))))
    (e2 := (.add (.add (.const 1) (.neg (.var 0))) (.neg (.add (.mul (.var 0) (.add (.var 2) (.neg
      (.const 1)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.const 0)))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [X.re, X.im, P.re, P.im]
    (e1 := (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))
    (e2 := (.add (.add (.const 0) (.neg (.var 1))) (.neg (.add (.mul (.var 0) (.add (.var 3) (.neg
      (.const 0)))) (.mul (.var 1) (.add (.var 2) (.neg (.const 1))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-- `L(n) u`. -/
def wgapU (u : Cx) (n : Nat) : Cx := ofR (lgap n) * u

/-- `w(s, n) = L(n) (s − 1)`. -/
def wgap (s : Cx) (n : Nat) : Cx := wgapU (s + -ofR (R.ofQ 1)) n

/-- The bracket `1 − X(n) φ(w(s, n))`. -/
def bracket (s : Cx) (n : Nat) : Cx := ofR (R.ofQ 1) + -(ofR (xgap n) * phi (wgap s n))

/-- **The term** `cₙ(s) = (n+1)^{−s} (1 − (n+1) L φ((s−1) L))`. -/
def cterm (s : Cx) (n : Nat) : Cx := npow s n * bracket s n

theorem cterm_respects {s s' : Cx} (h : Eqv s s') (n : Nat) : Eqv (cterm s n) (cterm s' n) :=
  mul_respects (npow_respects h n) (add_respects (eqv_refl _) (neg_respects (mul_respects
    (eqv_refl _) (phi_respects (mul_respects (eqv_refl _) (add_respects h (eqv_refl _)))))))

theorem norm_sub_one_le {S : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) :
    R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq (S + 1))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hS (R.le_of_eqv_of_le (norm_neg _)
    norm_one_le)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq S)) (.const (mq 1)))
      (e2 := .const (mq (S + 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt,
          Int.natCast_mul]; first | iring | (push_cast; iring))))

theorem wgap_le {S : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) (n : Nat) :
    R.Le (norm (wgap s n)) (R.ofQ (mq (S + 1)) * R.ofQ (invSucc n)) :=
  R.le_trans (norm_ofR_mul_le (norm_sub_one_le hS)) (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (R.le_of_eqv_of_le (R.abs_of_nonneg (lgap_nonneg n)) (R.lnat_gap_up n)))

theorem wgap_le' {S : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) (n : Nat) :
    R.Le (norm (wgap s n)) (R.ofQ (mq (S + 1))) :=
  R.le_trans (wgap_le hS n) (R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.ofQ_le (invSucc_le_one n))) (RE.eqv [] (e1 := .mul (.const (mq (S + 1))) (.const 1))
      (e2 := .const (mq (S + 1))) fun v => by simp only [RE.ev]; exact qmul_one _))

/-- The bracket constant `1 + (C + 2)(S+1)`, `C = Cbd (S+1)`. -/
def Kb (S : Nat) : Nat := 1 + (Cbd (S + 1) + 2) * (S + 1)

theorem one_sub_ofR (x : R) : Eqv (ofR (R.ofQ 1) + -ofR x) (ofR (R.ofQ 1 + -x)) :=
  ⟨R.eqv_refl _, R.sub_self_eqv _⟩

/-- **`‖1 − X φ(w)‖ ≤ (1 + (C+2)(S+1))/(n+1)`.** -/
theorem bracket_le {S : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) (n : Nat) :
    R.Le (norm (bracket s n)) (R.ofQ (mq (Kb S) * invSucc n)) := by
  have hX : R.Le (norm (ofR (xgap n))) (R.ofQ 1) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (xgap_nonneg n)))
      (xgap_le_one n)
  have hP := R.le_trans (phi_sub_one_le (wgap_le' hS n)) (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (wgap_le hS n))
  have h2 : R.Le (norm (ofR (xgap n) * (phi (wgap s n) + -ofR (R.ofQ 1))))
      (R.ofQ (mq (Cbd (S + 1) + 2)) * (R.ofQ (mq (S + 1)) * R.ofQ (invSucc n))) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hX (norm_nonneg _))
      (R.le_of_eqv_of_le (RE.eqv [norm (phi (wgap s n) + -ofR (R.ofQ 1))]
        (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
          simp only [RE.ev]; exact one_mul' _) hP))
  have h1 : R.Le (norm (ofR (R.ofQ 1) + -ofR (xgap n))) (R.ofQ (invSucc n)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (one_sub_ofR _)) (norm_ofR _))
      (one_sub_xgap_le n)
  refine R.le_of_eqv_of_le (norm_respects (bracket_alg _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add h1 (R.le_of_eqv_of_le (norm_neg _) h2)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc n)) (.mul (.const (mq (Cbd (S + 1) + 2)))
    (.mul (.const (mq (S + 1))) (.const (invSucc n))))) (e2 := .const (mq (Kb S) * invSucc n))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv Kb; simp only [add_num, add_den, mul_num, mul_den, mq,
        ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- `(n+1)^{−σ} / (n+1) = (n+1)^{−1−σ}`. -/
theorem rpow_div_succ (σ : R) (n : Nat) :
    R.Eqv (R.rpowNeg σ n * R.ofQ (invSucc n)) (R.rpowNeg (R.ofQ 1 + σ) n) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_neg_lnat n)))
    (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [σ, R.lnat n]
      (e1 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.var 1)))
      (e2 := .neg (.mul (.add (.const 1) (.var 0)) (.var 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; iring)))

/-- The strip witness `1/(j+1) ≤ Re s`. -/
abbrev ZStrip (j : Nat) (s : Cx) : Prop := R.Le (R.ofQ (invSucc j)) s.re

/-- **`‖cₙ(s)‖ ≤ 2(1 + (C+2)(S+1)) (n+1)^{−1−δ}`** on `Re s ≥ δ = 1/(j+1)`, `‖s‖ ≤ S`. -/
theorem cterm_le {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (n : Nat) :
    R.Le (norm (cterm s n))
      (R.ofQ (mq (2 * Kb S)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) := by
  have hn := R.ofQ_mul_nonneg (ofInt_nonneg 2) (R.rpow_nonneg s.re n)
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (norm_npow_le s n)
    (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left' hn (bracket_le hS n)) ?_))
  have ha := R.rpow_anti (R.add_le_add (R.le_refl (R.ofQ 1)) hs) n
  have e := rpow_div_succ s.re n
  generalize R.rpowNeg s.re n = P at e ⊢
  generalize R.rpowNeg (R.ofQ 1 + s.re) n = P1 at e ha
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [P] (e1 := .mul (.mul (.const (mq 2))
    (.var 0)) (.const (mq (Kb S) * invSucc n))) (e2 := .mul (.const (mq (2 * Kb S)))
      (.mul (.var 0) (.const (invSucc n)))) fun v => by
        simp only [RE.ev]; generalize v 0 = u
        unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))
    (R.mul_respects (R.eqv_refl _) e))) (R.mul_le_mul_ofQ (ofInt_nonneg _) ha)

/-! ## Generic Dirichlet-type summation -/

/-- `Σ_{n ≤ N} f n`. -/
def dsum (f : Nat → Cx) : Nat → Cx
  | 0 => f 0
  | N + 1 => dsum f N + f (N + 1)

theorem dsum_respects {f g : Nat → Cx} (h : ∀ n, Eqv (f n) (g n)) : ∀ N, Eqv (dsum f N) (dsum g N)
  | 0 => h 0
  | N + 1 => add_respects (dsum_respects h N) (h _)

/-- Terms bounded by `K (n+1)^{−1−δ}`, `δ = 1/(j+1)`. -/
abbrev DBound (f : Nat → Cx) (K j : Nat) : Prop :=
  ∀ n, R.Le (norm (f n)) (R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n)

theorem dtail {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (N : Nat) : ∀ d,
    R.Le (norm (dsum f (N + d) + -dsum f N))
      (R.ofQ (mq (K * (j + 1))) * (R.rpowNeg (R.ofQ (invSucc j)) N +
        -R.rpowNeg (R.ofQ (invSucc j)) (N + d)))
  | 0 => by
    rw [Nat.add_zero]
    exact R.le_of_eqv_of_le (norm_zero_eqv ⟨R.sub_self_eqv _, R.sub_self_eqv _⟩) (R.le_of_eqv
      (RE.eqv [R.rpowNeg (R.ofQ (invSucc j)) N] (e1 := .const 0)
        (e2 := .mul (.const (mq (K * (j + 1)))) (.add (.var 0) (.neg (.var 0)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
            mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
            show (0 : Q).den = 1 from rfl]; iring))
  | d + 1 => by
    refine R.le_of_eqv_of_le (norm_respects (psum_step_eqv _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (dtail hf N d) (R.le_trans (hf (N + d + 1))
        (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.rpow_tele' j (N + d))))) (R.le_of_eqv ?_)))
    exact RE.eqv [R.rpowNeg (R.ofQ (invSucc j)) N, R.rpowNeg (R.ofQ (invSucc j)) (N + d),
        R.rpowNeg (R.ofQ (invSucc j)) (N + d + 1)]
      (e1 := .add (.mul (.const (mq (K * (j + 1)))) (.add (.var 0) (.neg (.var 1))))
        (.mul (.const (mq K)) (.mul (.const (mq (j + 1))) (.add (.var 1) (.neg (.var 2))))))
      (e2 := .mul (.const (mq (K * (j + 1)))) (.add (.var 0) (.neg (.var 2)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem dclose {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) {N L : Nat} (hNL : N ≤ L) :
    R.Le (norm (dsum f L + -dsum f N))
      (R.ofQ (mq (K * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) N) := by
  obtain ⟨d, rfl⟩ : ∃ d, L = N + d := ⟨L - N, by omega⟩
  refine R.le_trans (dtail hf N d) (R.mul_le_mul_ofQ (ofInt_nonneg _) ?_)
  have hb := R.rpow_nonneg (R.ofQ (invSucc j)) (N + d)
  generalize R.rpowNeg (R.ofQ (invSucc j)) N = a
  generalize R.rpowNeg (R.ofQ (invSucc j)) (N + d) = b at hb
  exact R.le_of_sub_nonneg (R.le_of_le_of_eqv hb (RE.eqv [a, b] (e1 := .var 1)
    (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qring))

/-- The modulus `(K(j+1)(k+1) + 1)^{j+1}`. -/
def dμ (K j k : Nat) : Nat := (K * (j + 1) * (k + 1) + 1) ^ (j + 1)

theorem derr {K j k N : Nat} (hN : dμ K j k ≤ N) :
    R.Le (R.ofQ (mq (K * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) N) (R.ofQ (invSucc k)) :=
  R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.rpow_small j (K * (j + 1) * (k + 1)) N
    (Nat.le_succ_of_le hN))) (R.le_of_eqv_of_le (RE.eqv []
      (e1 := .mul (.const (mq (K * (j + 1)))) (.const (invSucc (K * (j + 1) * (k + 1)))))
      (e2 := .const (mq (K * (j + 1)) * invSucc (K * (j + 1) * (k + 1)))) fun _ => Q.eqv_refl _)
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))))

/-- **Generic Dirichlet-type sums**: terms `≤ K (n+1)^{−1−δ}` give a Cauchy sequence. -/
def dSeq (f : Nat → Cx) (K j : Nat) (hf : DBound f K j) : CauchySeq where
  zs := dsum f
  μ := dμ K j
  cauchy k a b ha hb := by
    cases Nat.decLe b a with
    | isTrue h => exact R.le_trans (dclose hf h) (derr hb)
    | isFalse h =>
      exact R.le_of_eqv_of_le (norm_sub_comm _ _) (R.le_trans (dclose hf
        (Nat.le_of_lt (Nat.lt_of_not_le h))) (derr ha))

/-! ## Identities for the agreement -/

theorem neg_step_alg (A P w : Cx) : Eqv ((A * P) * -w) (-A * (P * w)) :=
  ⟨RE.eqv [A.re, A.im, P.re, P.im, w.re, w.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var
      4))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var
      5))))))
    (e2 := (.add (.mul (.neg (.var 0)) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var
      5))))) (.neg (.mul (.neg (.var 1)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var
      4)))))))
    fun v => by qring,
  RE.eqv [A.re, A.im, P.re, P.im, w.re, w.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var
      5))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 4)))))
    (e2 := (.add (.mul (.neg (.var 0)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
      (.mul (.neg (.var 1)) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    fun v => by qring⟩

theorem assoc3 (E A P : Cx) : Eqv (E * (A * P)) ((E * A) * P) :=
  ⟨RE.eqv [E.re, E.im, A.re, A.im, P.re, P.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
      (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4))
      (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
    fun v => by qring,
  RE.eqv [E.re, E.im, A.re, A.im, P.re, P.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul
      (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5))
      (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
    fun v => by qring⟩

theorem neg_mul_alg (a p : Cx) : Eqv (-a * p) (-(a * p)) :=
  ⟨RE.eqv [a.re, a.im, p.re, p.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.var 2)) (.neg (.mul (.neg (.var 1)) (.var 3)))))
    (e2 := (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))
    fun v => by qring,
  RE.eqv [a.re, a.im, p.re, p.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.var 3)) (.mul (.neg (.var 1)) (.var 2))))
    (e2 := (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
    fun v => by qring⟩

theorem neg_add_alg (S t : Cx) : Eqv (-S + -t) (-(S + t)) :=
  ⟨RE.eqv [S.re, S.im, t.re, t.im]
    (e1 := (.add (.neg (.var 0)) (.neg (.var 2))))
    (e2 := (.neg (.add (.var 0) (.var 2))))
    fun v => by qring,
  RE.eqv [S.re, S.im, t.re, t.im]
    (e1 := (.add (.neg (.var 1)) (.neg (.var 3))))
    (e2 := (.neg (.add (.var 1) (.var 3))))
    fun v => by qring⟩

theorem neg_lim_alg (F' F S' S : Cx) :
    Eqv (F' + -(-F)) ((-(S' + -F') + (S' + S)) + -(S + -F)) :=
  ⟨RE.eqv [F'.re, F'.im, F.re, F.im, S'.re, S'.im, S.re, S.im]
    (e1 := (.add (.var 0) (.neg (.neg (.var 2)))))
    (e2 := (.add (.add (.neg (.add (.var 4) (.neg (.var 0)))) (.add (.var 4) (.var 6))) (.neg
      (.add (.var 6) (.neg (.var 2))))))
    fun v => by qring,
  RE.eqv [F'.re, F'.im, F.re, F.im, S'.re, S'.im, S.re, S.im]
    (e1 := (.add (.var 1) (.neg (.neg (.var 3)))))
    (e2 := (.add (.add (.neg (.add (.var 5) (.neg (.var 1)))) (.add (.var 5) (.var 7))) (.neg
      (.add (.var 7) (.neg (.var 3))))))
    fun v => by qring⟩

theorem phi_id_alg (w P : Cx) :
    Eqv (ofR (R.ofQ 1) + -(ofR (R.ofQ 1) + w * -P)) (w * P) :=
  ⟨RE.eqv [w.re, w.im, P.re, P.im]
    (e1 := (.add (.const 1) (.neg (.add (.const 1) (.add (.mul (.var 0) (.neg (.var 2))) (.neg
      (.mul (.var 1) (.neg (.var 3)))))))))
    (e2 := (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [w.re, w.im, P.re, P.im]
    (e1 := (.add (.const 0) (.neg (.add (.const 0) (.add (.mul (.var 0) (.neg (.var 3))) (.mul
      (.var 1) (.neg (.var 2))))))))
    (e2 := (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem exp_a_alg (s A : Cx) : Eqv (-(s * A) + A) (-((s + -ofR (R.ofQ 1)) * A)) :=
  ⟨RE.eqv [s.re, s.im, A.re, A.im]
    (e1 := (.add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.var 2)))
    (e2 := (.neg (.add (.mul (.add (.var 0) (.neg (.const 1))) (.var 2)) (.neg (.mul (.add (.var
      1) (.neg (.const 0))) (.var 3))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [s.re, s.im, A.re, A.im]
    (e1 := (.add (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.var 3)))
    (e2 := (.neg (.add (.mul (.add (.var 0) (.neg (.const 1))) (.var 3)) (.mul (.add (.var 1)
      (.neg (.const 0))) (.var 2)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem exp_b_alg (u A B : Cx) : Eqv (-(u * A) + -(B * u)) (-(u * (A + B))) :=
  ⟨RE.eqv [u.re, u.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.neg
      (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))))
    (e2 := (.neg (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var
      3) (.var 5)))))))
    fun v => by qring,
  RE.eqv [u.re, u.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.neg (.add (.mul
      (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))))
    (e2 := (.neg (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2)
      (.var 4))))))
    fun v => by qring⟩

theorem term1_alg (N C Lr P : Cx) :
    Eqv (N * (ofR (R.ofQ 1) + -((C * Lr) * P))) (N + -((N * C) * (Lr * P))) :=
  ⟨RE.eqv [N.re, N.im, C.re, C.im, Lr.re, Lr.im, P.re, P.im]
    (e1 := (.add (.mul (.var 0) (.add (.const 1) (.neg (.add (.mul (.add (.mul (.var 2) (.var 4))
      (.neg (.mul (.var 3) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul
      (.var 3) (.var 4))) (.var 7))))))) (.neg (.mul (.var 1) (.add (.const 0) (.neg (.add (.mul
      (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 7)) (.mul (.add (.mul
      (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 6)))))))))
    (e2 := (.add (.var 0) (.neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1)
      (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul
      (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7))
      (.mul (.var 5) (.var 6)))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [N.re, N.im, C.re, C.im, Lr.re, Lr.im, P.re, P.im]
    (e1 := (.add (.mul (.var 0) (.add (.const 0) (.neg (.add (.mul (.add (.mul (.var 2) (.var 4))
      (.neg (.mul (.var 3) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var
      3) (.var 4))) (.var 6)))))) (.mul (.var 1) (.add (.const 1) (.neg (.add (.mul (.add (.mul
      (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var
      2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 7)))))))))
    (e2 := (.add (.var 1) (.neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1)
      (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul
      (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul
      (.var 5) (.var 7)))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem lphi_alg (Lr u P I : Cx) : Eqv (((Lr * u) * P) * I) ((Lr * P) * (u * I)) :=
  ⟨RE.eqv [Lr.re, Lr.im, u.re, u.im, P.re, P.im, I.re, I.im]
    (e1 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5))))
      (.var 6)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var
      3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)))
      (.var 7)))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul
      (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var
      5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))))
    fun v => by qring,
  RE.eqv [Lr.re, Lr.im, u.re, u.im, P.re, P.im, I.re, I.im]
    (e1 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5))))
      (.var 7)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.var
      6))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul
      (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul
      (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))
    fun v => by qring⟩

theorem term2_alg (U E I : Cx) :
    Eqv (U * ((ofR (R.ofQ 1) + -E) * I)) ((U + -(U * E)) * I) :=
  ⟨RE.eqv [U.re, U.im, E.re, E.im, I.re, I.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 4)) (.neg
      (.mul (.add (.const 0) (.neg (.var 3))) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.add
      (.const 1) (.neg (.var 2))) (.var 5)) (.mul (.add (.const 0) (.neg (.var 3))) (.var 4)))))))
    (e2 := (.add (.mul (.add (.var 0) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1)
      (.var 3)))))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.add (.mul (.var 0) (.var 3))
      (.mul (.var 1) (.var 2))))) (.var 5)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [U.re, U.im, E.re, E.im, I.re, I.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 5)) (.mul
      (.add (.const 0) (.neg (.var 3))) (.var 4)))) (.mul (.var 1) (.add (.mul (.add (.const 1)
      (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.const 0) (.neg (.var 3))) (.var 5)))))))
    (e2 := (.add (.mul (.add (.var 0) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1)
      (.var 3)))))) (.var 5)) (.mul (.add (.var 1) (.neg (.add (.mul (.var 0) (.var 3)) (.mul
      (.var 1) (.var 2))))) (.var 4))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem sum_step_alg (Z O Qn I t Qn1 : Cx) :
    Eqv ((Z + -((O + -Qn) * I)) + (t + -((Qn + -Qn1) * I))) ((Z + t) + -((O + -Qn1) * I)) :=
  ⟨RE.eqv [Z.re, Z.im, O.re, O.im, Qn.re, Qn.im, I.re, I.im, t.re, t.im, Qn1.re, Qn1.im]
    (e1 := (.add (.add (.var 0) (.neg (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 6)) (.neg
      (.mul (.add (.var 3) (.neg (.var 5))) (.var 7)))))) (.add (.var 8) (.neg (.add (.mul (.add
      (.var 4) (.neg (.var 10))) (.var 6)) (.neg (.mul (.add (.var 5) (.neg (.var 11))) (.var
      7))))))))
    (e2 := (.add (.add (.var 0) (.var 8)) (.neg (.add (.mul (.add (.var 2) (.neg (.var 10))) (.var
      6)) (.neg (.mul (.add (.var 3) (.neg (.var 11))) (.var 7)))))))
    fun v => by qring,
  RE.eqv [Z.re, Z.im, O.re, O.im, Qn.re, Qn.im, I.re, I.im, t.re, t.im, Qn1.re, Qn1.im]
    (e1 := (.add (.add (.var 1) (.neg (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 7)) (.mul
      (.add (.var 3) (.neg (.var 5))) (.var 6))))) (.add (.var 9) (.neg (.add (.mul (.add (.var 4)
      (.neg (.var 10))) (.var 7)) (.mul (.add (.var 5) (.neg (.var 11))) (.var 6)))))))
    (e2 := (.add (.add (.var 1) (.var 9)) (.neg (.add (.mul (.add (.var 2) (.neg (.var 10))) (.var
      7)) (.mul (.add (.var 3) (.neg (.var 11))) (.var 6))))))
    fun v => by qring⟩

theorem final_alg (Ze I Et Z O Qn : Cx) :
    Eqv (Ze + -(I + Et)) (-(Z + -Ze) + (((Z + -((O + -Qn) * I)) + -Et) +
      (((O + -ofR (R.ofQ 1)) * I) + -(Qn * I)))) :=
  ⟨RE.eqv [Ze.re, Ze.im, I.re, I.im, Et.re, Et.im, Z.re, Z.im, O.re, O.im, Qn.re, Qn.im]
    (e1 := (.add (.var 0) (.neg (.add (.var 2) (.var 4)))))
    (e2 := (.add (.neg (.add (.var 6) (.neg (.var 0)))) (.add (.add (.add (.var 6) (.neg (.add
      (.mul (.add (.var 8) (.neg (.var 10))) (.var 2)) (.neg (.mul (.add (.var 9) (.neg (.var
      11))) (.var 3)))))) (.neg (.var 4))) (.add (.add (.mul (.add (.var 8) (.neg (.const 1)))
      (.var 2)) (.neg (.mul (.add (.var 9) (.neg (.const 0))) (.var 3)))) (.neg (.add (.mul (.var
      10) (.var 2)) (.neg (.mul (.var 11) (.var 3)))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [Ze.re, Ze.im, I.re, I.im, Et.re, Et.im, Z.re, Z.im, O.re, O.im, Qn.re, Qn.im]
    (e1 := (.add (.var 1) (.neg (.add (.var 3) (.var 5)))))
    (e2 := (.add (.neg (.add (.var 7) (.neg (.var 1)))) (.add (.add (.add (.var 7) (.neg (.add
      (.mul (.add (.var 8) (.neg (.var 10))) (.var 3)) (.mul (.add (.var 9) (.neg (.var 11)))
      (.var 2))))) (.neg (.var 5))) (.add (.add (.mul (.add (.var 8) (.neg (.const 1))) (.var 3))
      (.mul (.add (.var 9) (.neg (.const 0))) (.var 2))) (.neg (.add (.mul (.var 10) (.var 3))
      (.mul (.var 11) (.var 2))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem ofR_neg_q (q : Q) : Eqv (ofR (R.ofQ (-q))) (-ofR (R.ofQ q)) :=
  ⟨RE.eqv [] (e1 := .const (-q)) (e2 := .neg (.const q)) fun _ => Q.eqv_refl _,
    RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide⟩

theorem ofR_mul_q (p q : Q) : Eqv (ofR (R.ofQ p) * ofR (R.ofQ q)) (ofR (R.ofQ (p * q))) :=
  ⟨RE.eqv [] (e1 := .add (.mul (.const p) (.const q)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .const (p * q)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring,
    RE.eqv [] (e1 := .add (.mul (.const p) (.const 0)) (.mul (.const 0) (.const q)))
      (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
          Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring⟩

theorem ofR_mul_real (x y : R) : Eqv (ofR (x * y)) (ofR x * ofR y) :=
  ⟨RE.eqv [x, y] (e1 := .mul (.var 0) (.var 1))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring,
    RE.eqv [x, y] (e1 := .const 0)
      (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
          Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring⟩

/-! ## `w φ(w) = 1 − e^{−w}` -/

/-- The coefficients `(−1)ᵏ/k!` of `e^{−w}`. -/
def ecoefNeg (k : Nat) : Cx := ofR (R.ofQ (alt k * tm (mq 1) k))

theorem ecoefNeg_exp : ExpCoeffs ecoefNeg 1 := fun k =>
  R.le_of_eqv_of_le (norm_ofR _) (R.abs_ofQ_le (Q.le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans
    (Q.abs_mul _ _) (Q.eqv_trans (Q.mul_respects (abs_alt k) (Q.abs_of_nonneg (tm_nonneg 1 _)))
      (one_mul' _)))) (Q.le_of_eqv (Q.eqv_symm (one_mul' _)))))

/-- `(−w)ⁿ = (−1)ⁿ wⁿ`. -/
theorem pow_neg (w : Cx) : ∀ n, Eqv (pow (-w) n) (ofR (R.ofQ (alt n)) * pow w n)
  | 0 => eqv_symm (mul_one_eqv _)
  | n + 1 => eqv_trans (mul_respects (pow_neg w n) (eqv_refl _)) (eqv_trans (neg_step_alg _ _ _)
      (mul_respects (eqv_symm (ofR_neg_q (alt n))) (eqv_refl _)))

/-- **`e^{−w} = Σ (−1)ᵏ wᵏ/k!`.** -/
theorem exp_neg_series (w : Cx) : Eqv (exp (-w)) (psum ecoefNeg 1 ecoefNeg_exp w) :=
  eqv_trans (exp_eqv_expS (-w)) (CauchySeq.lim_eqv _ _ (psumN_terms (fun n =>
    eqv_trans (mul_respects (eqv_refl _) (pow_neg w n)) (eqv_trans (assoc3 _ _ _)
      (mul_respects (eqv_trans (ofR_mul_q _ _) ⟨R.ofQ_eqv (Q.mul_comm _ _), R.eqv_refl _⟩)
        (eqv_refl _))))))

theorem neg_add_self (S : Cx) : Eqv (-S + S) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [S.re] (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring,
    RE.eqv [S.im] (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring⟩

theorem neg_exp {a : Nat → Cx} {B : Nat} (hA : ExpCoeffs a B) : ExpCoeffs (fun k => -a k) B :=
  fun k => R.le_of_eqv_of_le (norm_neg _) (hA k)

theorem psumN_neg (a : Nat → Cx) (w : Cx) : ∀ N,
    Eqv (psumN (fun k => -a k) w N) (-psumN a w N)
  | 0 => neg_mul_alg _ _
  | N + 1 => eqv_trans (add_respects (psumN_neg a w N) (neg_mul_alg _ _)) (neg_add_alg _ _)

/-- **`Σ (−aₖ) wᵏ = −Σ aₖ wᵏ`.** -/
theorem psum_neg_coef {a : Nat → Cx} {B : Nat} (hA : ExpCoeffs a B) (w : Cx) :
    Eqv (psum (fun k => -a k) B (neg_exp hA) w) (-psum a B hA w) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 4) fun k => ?_)
  have e1 := psum_spec (neg_exp hA) w k _ (Nat.le_refl _)
  have e2 := psum_spec hA w k _ (Nat.le_refl _)
  have hn := psumN_neg a w (psumμ B (cxM w) k)
  generalize psumN (fun k => -a k) w (psumμ B (cxM w) k) = S' at e1 hn
  generalize psumN a w (psumμ B (cxM w) k) = S at e2 hn
  generalize psum (fun k => -a k) B (neg_exp hA) w = F' at e1 ⊢
  generalize psum a B hA w = F at e2 ⊢
  have h0 : R.Le (norm (S' + S)) (R.ofQ 0) := R.le_of_eqv (norm_zero_eqv (eqv_trans
    (add_respects hn (eqv_refl _)) (neg_add_self S)))
  refine R.le_of_eqv_of_le (norm_respects (neg_lim_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le
      (norm_neg _) e1) h0)) (R.le_of_eqv_of_le (norm_neg _) e2)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.const (invSucc k + invSucc k)) (.const 0))
    (.const (invSucc k + invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((4 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

theorem shift_ecoefNeg (k : Nat) : Eqv (shiftC ecoefNeg k) (-phiCoef k) :=
  eqv_trans (show Eqv (shiftC ecoefNeg k) (ofR (R.ofQ (-(alt k * tm (mq 1) (k + 1))))) from
    ⟨R.ofQ_eqv (by
      change Q.Eqv (-alt k * tm (mq 1) (k + 1)) _
      generalize alt k = A; generalize tm (mq 1) (k + 1) = T
      unfold Q.Eqv; simp only [neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring),
     R.eqv_refl _⟩) (ofR_neg_q _)

/-- **`w φ(w) = 1 − e^{−w}`.** -/
theorem phi_identity (w : Cx) : Eqv (w * phi w) (ofR (R.ofQ 1) + -exp (-w)) := by
  have h1 := eqv_trans (exp_neg_series w) (psum_head ecoefNeg_exp w)
  have h2 : Eqv (psum (shiftC ecoefNeg) 1 (shift_exp ecoefNeg_exp) w) (-phi w) :=
    eqv_trans (psum_coeff _ (neg_exp phi_exp) shift_ecoefNeg w) (psum_neg_coef phi_exp w)
  have h0 : Eqv (ecoefNeg 0) (ofR (R.ofQ 1)) := ⟨R.ofQ_eqv (by
    unfold Q.Eqv; simp only [alt, tm, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; decide), R.eqv_refl _⟩
  exact eqv_symm (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_trans h1
    (add_respects h0 (mul_respects (eqv_refl _) h2))))) (phi_id_alg _ _))

/-! ## The terms telescope -/

/-- `(n+1)^{−s} (n+1) = (n+1)^{1−s}`. -/
theorem npow_mul_succ (s : Cx) (n : Nat) :
    Eqv (npow s n * ofR (R.ofQ (mq (n + 1)))) (npow (s + -ofR (R.ofQ 1)) n) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_trans (show Eqv (ofR (R.ofQ (mq (n + 1))))
    (ofR (R.exp (R.lnat n))) from ⟨R.eqv_symm (R.exp_lnat n), R.eqv_refl _⟩)
      (eqv_symm (exp_ofR _)))) (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (exp_a_alg _ _)))

/-- `(n+1)^{1−s} e^{−L(s−1)} = (n+2)^{1−s}`. -/
theorem npow_step (u : Cx) (n : Nat) :
    Eqv (npow u n * exp (-wgapU u n)) (npow u (n + 1)) :=
  eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eqv_trans (exp_b_alg _ _ _)
    (neg_respects (mul_respects (eqv_refl u) (eqv_trans (eqv_symm (ofR_add _ _))
      ⟨RE.eqv [R.lnat n, R.lnat (n + 1)] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0))))
          (e2 := .var 1) fun v => by qring, zero_add_zero⟩)))))

/-! ## `η`, the continuation, and Euler's constant -/

/-- **`η(s) = Σ cₙ(s) = ζ(s) − 1/(s−1)`** on `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S` -- including `s = 1`. -/
def eta (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) : Cx :=
  (dSeq (cterm s) (2 * Kb S) j (cterm_le hs hS)).lim

theorem eta_spec {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (k N : Nat) (hN : dμ (2 * Kb S) j k ≤ N) :
    R.Le (norm (dsum (cterm s) N + -eta j S s hs hS)) (R.ofQ (invSucc k + invSucc k)) :=
  (dSeq (cterm s) (2 * Kb S) j (cterm_le hs hS)).lim_spec k N hN

/-- **`η` respects equality, and does not depend on the witnesses or on `j`, `S`.** -/
theorem eta_eqv {j j' S S' : Nat} {s s' : Cx} (hs : ZStrip j s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hs' : ZStrip j' s')
    (hS' : R.Le (norm s') (R.ofQ (mq S'))) (h : Eqv s s') :
    Eqv (eta j S s hs hS) (eta j' S' s' hs' hS') :=
  CauchySeq.lim_eqv _ _ (dsum_respects (fun n => cterm_respects h n))

/-- **`ζ(s) = 1/(s−1) + η(s)`**, continued to `Re s > 0`, `s` apart from `1`. -/
def zetaC (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))) : Cx :=
  inv (s + -ofR (R.ofQ 1)) a + eta j S s hs hS

theorem one_strip : ZStrip 0 (ofR (R.ofQ 1)) := R.ofQ_le (Q.le_refl _)

/-- **Euler's constant** `γ = η(1) = Σ (1/(n+1) − log ((n+2)/(n+1)))`. -/
def eulerGamma : Cx := eta 0 1 (ofR (R.ofQ 1)) one_strip norm_one_le

/-! ## Agreement with `ζ` on `Re s > 1` -/

/-- **`cₙ(s) = (n+1)^{−s} − ((n+1)^{1−s} − (n+2)^{1−s})/(s−1)`**, for `s` apart from `1`. -/
theorem cterm_identity (s : Cx) (a : Apart s (ofR (R.ofQ 1))) (n : Nat) :
    Eqv (cterm s n) (npow s n + -((npow (s + -ofR (R.ofQ 1)) n +
      -npow (s + -ofR (R.ofQ 1)) (n + 1)) * inv (s + -ofR (R.ofQ 1)) a)) := by
  have hX : Eqv (ofR (xgap n)) (ofR (R.ofQ (mq (n + 1))) * ofR (lgap n)) := ofR_mul_real _ _
  have hLP : Eqv (ofR (lgap n) * phi (wgap s n))
      ((ofR (R.ofQ 1) + -exp (-wgap s n)) * inv (s + -ofR (R.ofQ 1)) a) :=
    eqv_trans (eqv_symm (eqv_trans (mul_respects (eqv_refl _) (mul_inv _ a)) (mul_one_eqv _)))
      (eqv_trans (eqv_symm (lphi_alg _ _ _ _)) (mul_respects (phi_identity _) (eqv_refl _)))
  have h1 : Eqv (cterm s n) (npow s n + -((npow s n * ofR (R.ofQ (mq (n + 1)))) *
      (ofR (lgap n) * phi (wgap s n)))) :=
    eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects
      (mul_respects hX (eqv_refl _))))) (term1_alg _ _ _ _)
  have h3 := eqv_trans (term2_alg (npow (s + -ofR (R.ofQ 1)) n) (exp (-wgap s n))
    (inv (s + -ofR (R.ofQ 1)) a)) (mul_respects (add_respects (eqv_refl _)
      (neg_respects (npow_step _ n))) (eqv_refl _))
  exact eqv_trans h1 (add_respects (eqv_refl _) (neg_respects (eqv_trans
    (mul_respects (npow_mul_succ s n) hLP) h3)))

/-- **The partial sums**: `Σ_{n ≤ N} cₙ(s) = Z_N(s) − (1 − (N+2)^{1−s})/(s−1)`. -/
theorem dsum_cterm (s : Cx) (a : Apart s (ofR (R.ofQ 1))) : ∀ N,
    Eqv (dsum (cterm s) N) (zsum s N + -((npow (s + -ofR (R.ofQ 1)) 0 +
      -npow (s + -ofR (R.ofQ 1)) (N + 1)) * inv (s + -ofR (R.ofQ 1)) a))
  | 0 => cterm_identity s a 0
  | N + 1 => eqv_trans (add_respects (dsum_cterm s a N) (cterm_identity s a (N + 1)))
      (sum_step_alg _ _ _ _ _ _)

/-- `1 + 1/(j+1) ≤ Re s` gives `Re (s − 1) ≥ 1/(j+1)`. -/
theorem half_re {j : Nat} {s : Cx} (hs : ZHalf j s) :
    R.Le (R.ofQ (invSucc j)) (s + -ofR (R.ofQ 1)).re :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc j))
    (e2 := .add (.add (.const 1) (.const (invSucc j))) (.neg (.const 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring)
    (R.add_le_add hs (R.le_refl _))

/-- On `Re s ≥ 1 + 1/(j+1)`, `s` is apart from `1`, with the rate `1/(j+1)`. -/
def apart_of_half {j : Nat} {s : Cx} (hs : ZHalf j s) : Apart s (ofR (R.ofQ 1)) :=
  ⟨j, R.le_trans (half_re hs) (R.le_trans (R.le_abs_self' _) (abs_re_le _))⟩

/-- `1 + 1/(j+1) ≤ Re s` gives `1/(j+1) ≤ Re s`. -/
theorem strip_of_half {j : Nat} {s : Cx} (hs : ZHalf j s) : ZStrip j s :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc j))
    (e2 := .add (.const 0) (.const (invSucc j))) fun v => by
      simp only [RE.ev]; exact Q.eqv_symm (Q.zero_add_eqv _))
    (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.le_refl _))) hs

/-- **The continuation agrees with the series**: on `Re s ≥ 1 + 1/(j+1)`,
  `Σ n^{−s} = 1/(s−1) + η(s)`. -/
theorem zeta_eqv_zetaC {j j' S : Nat} {s : Cx} (hs : ZHalf j s) (hs' : ZStrip j' s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))) :
    Eqv (zeta j s hs) (zetaC j' S s hs' hS a) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small
    (c := 4 + 2 * cxM (inv (s + -ofR (R.ofQ 1)) a)) fun k => ?_)
  obtain ⟨N, hN⟩ : ∃ N, N = zμ j k + dμ (2 * Kb S) j' k + (k + 1) ^ (j + 1) := ⟨_, rfl⟩
  have e1 := zeta_spec hs k N (by omega)
  have e2 := eta_spec hs' hS k N (by omega)
  have hd := dsum_cterm s a N
  have hQ : R.Le (norm (npow (s + -ofR (R.ofQ 1)) (N + 1)))
      (R.ofQ (mq 2) * R.ofQ (invSucc k)) :=
    R.le_trans (norm_npow_le _ (N + 1)) (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans
      (R.rpow_anti (half_re hs) (N + 1)) (R.rpow_small j k (N + 1) (by omega))))
  have hO := npow_zero (s + -ofR (R.ofQ 1))
  have hI := norm_le_cxM (inv (s + -ofR (R.ofQ 1)) a)
  unfold zetaC
  generalize inv (s + -ofR (R.ofQ 1)) a = I at hd hI ⊢
  generalize cxM I = MI at hI ⊢
  generalize zsum s N = Z at e1 hd
  generalize dsum (cterm s) N = D at e2 hd
  generalize zeta j s hs = Ze at e1 ⊢
  generalize eta j' S s hs' hS = Et at e2 ⊢
  generalize npow (s + -ofR (R.ofQ 1)) (N + 1) = Qn at hd hQ
  generalize npow (s + -ofR (R.ofQ 1)) 0 = O at hd hO
  have h3 : R.Le (norm ((O + -ofR (R.ofQ 1)) * I)) (R.ofQ 0) := R.le_of_eqv (norm_zero_eqv
    (eqv_trans (mul_respects (eqv_trans (add_respects hO (eqv_refl _)) (sub_self_zero _))
      (eqv_refl _)) (zero_mul_eqv _)))
  have h4 : R.Le (norm (-(Qn * I))) ((R.ofQ (mq 2) * R.ofQ (invSucc k)) * R.ofQ (mq MI)) :=
    R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (R.le_trans
      (R.mul_le_mul_nonneg hQ (norm_nonneg _)) (R.mul_le_mul_left' (R.ofQ_mul_nonneg
        (ofInt_nonneg _) (R.ofQ_le (invSucc_nonneg _))) hI)))
  refine R.le_of_eqv_of_le (norm_respects (final_alg Ze I Et Z O Qn)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) e1)
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_respects
        (add_respects (eqv_symm hd) (eqv_refl _))) e2) (R.le_trans (norm_add_le _ _)
          (R.add_le_add h3 h4))))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k)) (.add (.const (invSucc k +
    invSucc k)) (.add (.const 0) (.mul (.mul (.const (mq 2)) (.const (invSucc k)))
      (.const (mq MI))))))
    (e2 := .add (.const 0) (.const (ofInt ((4 + 2 * MI : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
