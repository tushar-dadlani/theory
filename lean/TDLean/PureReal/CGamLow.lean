/-
  TDLean.PureReal.CGamLow -- **H97: `|Γ|` bounded below at every height, with no axioms at all** (the parts of
  `TDLean.Constructive.CxGamLow`, `CxGamShift` the RH chain uses, with the pieces of `CxStirCont`, `CxBudgetTools`,
  `CxBudgetRest`, `CxKnDesc`, `CxXiGamma`, `CxXiLow` they need).
  * The Lipschitz bound of the Stirling phase `φ_k` (`C.phk_lip`), `e^{−n} ≥ 1/E₁ⁿ` (`C.exp_neg_ge`),
    `|e^w|² = e^{2 Re w}` (`C.normSq_exp`), `|π^{−w}|² ≥ 1/E₁^{8K}` for `0 ≤ Re w ≤ K` (`C.exp_lpi_low`);
  * Stirling relative to `w₀ = 1 + ⋯ + 1` (`C.gpt`, `|Γ(w₀)|² ≥ 1` by the recurrence, `C.gam_gpt`):
    **`|Γ(w)|² ≥ E₁^{−2K}`** for `Re w ≥ 1/(2j+2)`, `Z₀ ≤ n1 w ≤ S` (**`C.gam_low`**);
  * `Γ(w + n) = w(w+1)⋯(w+n−1)Γ(w)` (`C.gam_pp`), so **`|Γ(w)|² ≥ 1/(K+1)`** on `Re w ≥ 1/(2j+2)`,
    `n1 w ≤ S` at every height (**`C.gam_shift_low`**).
  Changed from the original: `E₁ = bound(e) + 1` is a plain `def` (as an `abbrev`, elaborating `1 ≤ E₁` or comparing
  `E₁ⁿ` with `(eN1 + 1)ⁿ` evaluated `bound(e)` and ran out of memory), reached only through `C.E1_eq`;
  `e^{−n} ≥ 1/bⁿ` is proved for an arbitrary `b ≥ 1` with `e ≤ b` (`C.exp_neg_ge_b`) and then instantiated.

  Guards: `TDLean/Audit/PureRealWave137.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXi
import TDLean.PureReal.CStirling
import TDLean.PureReal.CLogHolo2

-- One elaboration task at a time: in parallel, the kernel checks of the `CE` identities reserve more than the
-- 8 GB of address space the compile is capped at (GNU MP then fails to allocate).
set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## Small facts about `normSq`, `exp` and `E₁` -/

theorem normSq_ofR (a : R) : R.Eqv (normSq (ofR a)) (a * a) :=
  RE.eqv [a] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.const 0) (.const 0))) (e2 := .mul (.var 0) (.var 0))
    fun v => by
      show Q.Eqv (v 0 * v 0 + 0 * 0) (v 0 * v 0)
      generalize v 0 = a; pring

theorem normSq_ofR_mul (a : R) (b : C) : R.Eqv (normSq (ofR a * b)) (a * a * normSq b) :=
  R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_ofR a) (R.eqv_refl _))

theorem normSq_exp (w : C) : R.Eqv (normSq (cexp w)) (R.exp (w.re + w.re)) :=
  R.eqv_trans (normSq_mul (ofR (R.exp w.re)) (rot w.im)) (R.eqv_trans (R.mul_respects (normSq_ofR _) (normSq_rot _))
    (R.eqv_trans (RE.eqv [R.exp w.re] (e1 := .mul (.mul (.var 0) (.var 0)) (.const 1)) (e2 := .mul (.var 0) (.var 0))
      fun v => by
        show Q.Eqv (v 0 * v 0 * 1) (v 0 * v 0)
        generalize v 0 = a; pring) (R.eqv_symm (R.exp_add _ _))))

theorem R.pw_exp (x : R) : ∀ m, R.Eqv (R.pw (R.exp x) m) (R.exp (R.ofQ (qn m) * x))
  | 0 => R.eqv_symm (R.eqv_trans (R.exp_respects (RE.eqv [x] (e1 := .mul (.const (qn 0)) (.var 0)) (e2 := .const 0)
      fun v => by
        show Q.Eqv (qn 0 * v 0) 0
        generalize v 0 = a; pring)) R.exp_zero)
  | m + 1 => R.eqv_trans (R.mul_respects (R.pw_exp x m) (R.eqv_refl _)) (R.eqv_trans (R.eqv_symm (R.exp_add _ _))
      (R.exp_respects (RE.eqv [x] (e1 := .add (.mul (.const (qn m)) (.var 0)) (.var 0))
        (e2 := .mul (.const (qn (m + 1))) (.var 0)) fun v => by
          show Q.Eqv (qn m * v 0 + v 0) (qn (m + 1) * v 0)
          generalize v 0 = a; pring)))

theorem mq_pow (a : Nat) : ∀ n, R.Eqv (R.ofQ (qn (a ^ n))) (R.pw (R.ofQ (qn a)) n)
  | 0 => RE.eqv [] (e1 := .const (qn (a ^ 0))) (e2 := .const 1) fun _ => show Q.Eqv (qn 1) 1 by decide
  | n + 1 => R.eqv_trans (R.ofQ_eqv (show Q.Eqv (qn (a ^ n * a)) (qn (a ^ n) * qn a) by generalize a ^ n = P; pring))
      (R.eqv_trans (R.eqv_symm (R.ofQ_mulE _ _)) (R.mul_respects (mq_pow a n) (R.eqv_refl _)))

theorem mqle {a b : Nat} (h : a ≤ b) : R.Le (R.ofQ (qn a)) (R.ofQ (qn b)) := R.ofQ_le (Q.ofZ_le (Z.ofNat_le h))

theorem mq_addR (a b : Nat) : R.Eqv (R.ofQ (qn a) + R.ofQ (qn b)) (R.ofQ (qn (a + b))) :=
  R.eqv_trans (R.eqv_symm (ofQ_add' _ _)) (R.ofQ_eqv (by pring))

/-- `E₁ = bound(e) + 1`, a plain `def`: the elaborator would evaluate `eN1` to compare `E₁ⁿ` with `(eN1 + 1)ⁿ`. -/
def E1 : Nat := eN1 + 1

theorem E1_eq : E1 = eN1 + 1 := rfl

theorem one_le_E1 : 1 ≤ E1 := Eq.mpr (congrArg (fun b => 1 ≤ b) E1_eq) (Nat.le_add_left 1 eN1)

theorem exp_one_le_E1 : R.Le (R.exp (R.ofQ 1)) (R.ofQ (qn E1)) :=
  Eq.mpr (congrArg (fun b => R.Le (R.exp (R.ofQ 1)) (R.ofQ (qn b))) E1_eq) (R.le_trans e_le (mqle (Nat.le_add_right eN1 1)))

theorem exp_mq_eqv (L : Nat) : R.Eqv (R.exp (R.ofQ (qn L))) (R.pw (R.exp (R.ofQ 1)) L) :=
  R.eqv_symm (R.eqv_trans (R.pw_exp _ L) (R.exp_respects (RE.eqv [] (e1 := .mul (.const (qn L)) (.const 1))
    (e2 := .const (qn L)) fun _ => show Q.Eqv (qn L * 1) (qn L) by pring)))

theorem exp_le_E1 (L : Nat) : R.Le (R.exp (R.ofQ (qn L))) (R.pw (R.ofQ (qn E1)) L) :=
  R.le_of_eqv_of_le (exp_mq_eqv L) (R.pw_mono (R.exp_nonneg _) exp_one_le_E1 L)

theorem one_le_pow' {b : Nat} (hb : 1 ≤ b) : ∀ n, 1 ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (one_le_pow' hb n) hb

theorem qn_inv_pred {P : Nat} (h : 1 ≤ P) : Q.Eqv (invSucc (P - 1) * qn P) 1 := by
  have w := TDLean.Factor.Pure.add_sub_of_le' h
  generalize P - 1 = k at w
  subst w
  show Q.Eqv (invSucc k * qn (1 + k)) 1
  pring

theorem exp_neg_ge_b {b : Nat} (hb1 : 1 ≤ b) (hb : R.Le (R.exp (R.ofQ 1)) (R.ofQ (qn b))) (n : Nat) :
    R.Le (R.ofQ (invSucc (b ^ n - 1))) (R.exp (-(R.ofQ (qn n)))) := by
  have hE : 1 ≤ b ^ n := one_le_pow' hb1 n
  have hle : R.Le (R.exp (R.ofQ (qn n))) (R.pw (R.ofQ (qn b)) n) :=
    R.le_of_eqv_of_le (exp_mq_eqv n) (R.pw_mono (R.exp_nonneg _) hb n)
  have h1 : R.Le (R.ofQ (invSucc (b ^ n - 1)) * R.exp (R.ofQ (qn n))) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) (R.le_of_le_of_eqv hle
      (R.eqv_symm (mq_pow b n)))) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (qn_inv_pred hE))))
  have hx := R.exp_nonneg (-(R.ofQ (qn n)))
  have hm : R.Eqv (R.exp (-(R.ofQ (qn n))) * R.exp (R.ofQ (qn n))) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ (qn n)]
      (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) fun v => by
        show Q.Eqv (-v 0 + v 0) 0
        generalize v 0 = a; pring)) R.exp_zero)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left hx h1) (R.le_of_eqv (RE.eqv [R.exp (-(R.ofQ (qn n)))]
    (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 * 1) (v 0)
      generalize v 0 = a; pring)))
  exact R.eqv_trans (RE.eqv [R.ofQ (invSucc (b ^ n - 1))] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
      show Q.Eqv (v 0) (v 0 * 1)
      generalize v 0 = a; pring)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm hm)) (RE.eqv [R.ofQ (invSucc (b ^ n - 1)), R.exp (-(R.ofQ (qn n))),
      R.exp (R.ofQ (qn n))] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
        fun v => by
          show Q.Eqv (v 0 * (v 1 * v 2)) (v 1 * (v 0 * v 2))
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring))

theorem exp_neg_ge (n : Nat) : R.Le (R.ofQ (invSucc (E1 ^ n - 1))) (R.exp (-(R.ofQ (qn n)))) :=
  exp_neg_ge_b one_le_E1 exp_one_le_E1 n

theorem R.lpi_le4 : R.Le R.lpi (R.ofQ (qn 4)) :=
  R.le_of_exp_le (R.le_trans (R.le_of_eqv R.exp_lpi) (R.le_trans R.pi_le_fourM (R.le_trans
    (R.ofQ_le (show Q.Le 4 (qn 4) by decide)) (R.le_exp_self (R.ofQ_le (Q.ofNat_nonneg 4))))))

theorem exp_lpi_low {K : Nat} {w : C} (h0 : R.Le (R.ofQ 0) w.re) (hK : R.Le w.re (R.ofQ (qn K))) :
    R.Le (R.ofQ (invSucc (E1 ^ (8 * K) - 1))) (normSq (cexp (-(w * ofR R.lpi)))) := by
  refine R.le_trans (exp_neg_ge (8 * K)) (R.le_of_le_of_eqv (R.exp_mono ?_) (R.eqv_symm (normSq_exp _)))
  have hp : R.Le (w.re * R.lpi) (R.ofQ (qn K) * R.ofQ (qn 4)) :=
    rmul_le2 hK R.lpi_le4 (R.ofQ_le (Q.ofNat_nonneg _)) R.lpi_nonneg
  have e : R.Eqv ((-(w * ofR R.lpi)).re + (-(w * ofR R.lpi)).re) (-(w.re * R.lpi) + -(w.re * R.lpi)) :=
    RE.eqv [w.re, w.im, R.lpi] (e1 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
        (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))))
      (e2 := .add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 0) (.var 2)))) fun v => by
        show Q.Eqv (-(v 0 * v 2 + -(v 1 * 0)) + -(v 0 * v 2 + -(v 1 * 0))) (-(v 0 * v 2) + -(v 0 * v 2))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.neg_le_neg hp) (R.neg_le_neg hp))
  exact RE.eqv [] (e1 := .neg (.const (qn (8 * K)))) (e2 := .add (.neg (.mul (.const (qn K)) (.const (qn 4))))
      (.neg (.mul (.const (qn K)) (.const (qn 4))))) fun _ =>
    show Q.Eqv (-(qn (8 * K))) (-(qn K * qn 4) + -(qn K * qn 4)) by pring

/-! ## The Lipschitz bound of the Stirling phase (`CxStirCont`) -/

def sc_plip_algL : CE := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))
def sc_plip_algR : CE := .add (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (.mul (.var 1) (.add (.var 2) (.neg (.var 3))))

theorem sc_plip_alg (X X' D D' : C) : Eqv (X * D + -(X' * D')) ((X + -X') * D + X' * (D + -D')) := by
  have e : Eqv (sc_plip_algL.toC [X, X', D, D']) (sc_plip_algR.toC [X, X', D, D']) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def xxn_algL : CE := .add (.add (.add (.var 0) (.var 2)) (.neg (.var 3))) (.neg (.add (.add (.var 1) (.var 2)) (.neg (.var 3))))
def xxn_algR : CE := .add (.var 0) (.neg (.var 1))

theorem xxn_alg (w w' a h : C) : Eqv (((w + a) + -h) + -((w' + a) + -h)) (w + -w') := by
  have e : Eqv (xxn_algL.toC [w, w', a, h]) (xxn_algR.toC [w, w', a, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def sc_shift_algL : CE := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 2)))
def sc_shift_algR : CE := .add (.var 0) (.neg (.var 1))

theorem sc_shift_alg (w w' a : C) : Eqv ((w + a) + -(w' + a)) (w + -w') := by
  have e : Eqv (sc_shift_algL.toC [w, w', a]) (sc_shift_algR.toC [w, w', a]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def sc_ph_algL : CE := .add (.add (.mul (.var 0) (.var 2)) (.neg (.var 4))) (.neg (.add (.mul (.var 1) (.var 3)) (.neg (.var 5))))
def sc_ph_algR : CE := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.var 4) (.neg (.var 5))))

theorem sc_ph_alg (X X' l l' z z' : C) : Eqv ((X * l + -z) + -(X' * l' + -z')) ((X * l + -(X' * l')) + -(z + -z')) := by
  have e : Eqv (sc_ph_algL.toC [X, X', l, l', z, z']) (sc_ph_algR.toC [X, X', l, l', z, z']) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def lsub0_algL : CE := .var 0
def lsub0_algR : CE := .add (.add (.var 0) (.neg (.var 1))) (.var 1)

theorem lsub0_alg (l z : C) : Eqv l ((l + -z) + z) := by
  have e : Eqv (lsub0_algL.toC [l, z]) (lsub0_algR.toC [l, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem wk_LD {j S : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (n1 w) (R.ofQ (qn S))) {k N : Nat} (hk : k ≤ N) : LD (2 * j + 1) (S + N) (wk w k) :=
  ⟨re_shift hd k, R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hS (norm_ofQ_le k))
    (R.le_trans (R.le_of_eqv (mq_addR _ _)) (mqle (Nat.add_le_add_left hk S))))⟩

theorem plip {X X' D D' : C} {BD BX : R} (hD : R.Le (n1 D) BD) (hX : R.Le (n1 X') BX) :
    R.Le (n1 (X * D + -(X' * D'))) (n1 (X + -X') * BD + BX * n1 (D + -D')) :=
  R.le_of_eqv_of_le (n1_respects (sc_plip_alg _ _ _ _)) (R.le_trans (n1_add_le _ _) (R.add_le_add
    (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left (n1_nonneg _) hD))
    (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r hX (n1_nonneg _)))))

theorem norm_half_le : R.Le (n1 (ofR (R.ofQ qhalf))) (R.ofQ (qn 1)) :=
  R.le_trans (n1_ofQ_le (show Q.Le 0 qhalf by decide)) (R.ofQ_le (show Q.Le qhalf (qn 1) by decide))

theorem lgD_norm_le {e T : Nat} {z : C} (hz : LD e T z) (hT : 1 ≤ T) :
    R.Le (n1 (lgD e T z hz)) (R.ofQ (qn (lgK e T)) * (R.ofQ (qn T) + R.ofQ (qn 1))) := by
  have h1 : LD e T (ofR (R.ofQ 1)) := ⟨R.ofQ_le (Q.invSucc_le_one e), R.le_trans one_le_mq1 (mqle hT)⟩
  have hl := lg_lip h1 hz
  have e0 := log_one (R.posBound_of_ge e h1.1)
  refine R.le_of_eqv_of_le (n1_respects (lsub0_alg _ (lgD e T _ h1))) (R.le_trans (n1_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.le_trans hl (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (n1_add_le _ _) (R.add_le_add hz.2 (R.le_of_eqv_of_le (n1_neg _) one_le_mq1)))))
    (R.le_of_eqv (R.eqv_trans (n1_respects e0) (R.eqv_trans (n1_ofR _) R.abs_zero_eqv)))) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (qn (lgK e T)) * (R.ofQ (qn T) + R.ofQ (qn 1))] (e1 := .add (.var 0) (.const 0))
    (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 + 0) (v 0)
      generalize v 0 = a; pring

abbrev phC (j S : Nat) : Nat := lgK (2 * j + 1) (S + 1) * (S + 1 + 1) + (S + 1 + 1) * lgK (2 * j + 1) (S + 1) + 1

theorem phk_lip {j S : Nat} {w w' : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (hS : R.Le (n1 w) (R.ofQ (qn S)))
    (hS' : R.Le (n1 w') (R.ofQ (qn S))) :
    R.Le (n1 (phk w hd 0 + -phk w' hd' 0)) (R.ofQ (qn (phC j S)) * n1 (w + -w')) := by
  have h0 := wk_LD hd hS (k := 0) (N := 1) (Nat.zero_le _)
  have h0' := wk_LD hd' hS' (k := 0) (N := 1) (Nat.zero_le _)
  have hD := lgD_norm_le h0 (Nat.le_add_left 1 S)
  have hX : R.Le (n1 (wk w' 0 + -ofR (R.ofQ qhalf))) (R.ofQ (qn (S + 1)) + R.ofQ (qn 1)) :=
    R.le_trans (n1_add_le _ _) (R.add_le_add h0'.2 (R.le_of_eqv_of_le (n1_neg _) norm_half_le))
  have hl : R.Le (n1 (lzk w hd 0 + -lzk w' hd' 0)) (R.ofQ (qn (lgK (2 * j + 1) (S + 1))) * n1 (w + -w')) :=
    R.le_trans (lg_lip h0' h0) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
      (R.le_of_eqv (n1_respects (sc_shift_alg _ _ _))))
  have hP := plip (X := wk w 0 + -ofR (R.ofQ qhalf)) (D' := lzk w' hd' 0) hD hX
  refine R.le_of_eqv_of_le (n1_respects (sc_ph_alg _ _ _ _ _ _)) (R.le_trans (n1_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.le_trans hP (R.add_le_add (R.le_of_eqv (R.mul_respects (n1_respects (xxn_alg _ _ _ _))
    (R.eqv_refl _))) (R.mul_le_mul_left (R.add_nn (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))) hl)))
    (R.le_of_eqv (R.eqv_trans (n1_neg _) (n1_respects (sc_shift_alg _ _ _))))) (R.le_of_eqv ?_)
  exact RE.eqv [n1 (w + -w')]
    (e1 := .add (.add (.mul (.var 0) (.mul (.const (qn (lgK (2 * j + 1) (S + 1)))) (.add (.const (qn (S + 1))) (.const (qn 1)))))
      (.mul (.add (.const (qn (S + 1))) (.const (qn 1))) (.mul (.const (qn (lgK (2 * j + 1) (S + 1)))) (.var 0)))) (.var 0))
    (e2 := .mul (.const (qn (phC j S))) (.var 0)) fun v => by
      show Q.Eqv (v 0 * (qn (lgK (2 * j + 1) (S + 1)) * (qn (S + 1) + qn 1)) +
          (qn (S + 1) + qn 1) * (qn (lgK (2 * j + 1) (S + 1)) * v 0) + v 0)
        (qn (lgK (2 * j + 1) (S + 1) * (S + 1 + 1) + (S + 1 + 1) * lgK (2 * j + 1) (S + 1) + 1) * v 0)
      generalize v 0 = a; generalize lgK (2 * j + 1) (S + 1) = L; pring

/-! ## `|Γ|` bounded below for `n1 w ≥ Z₀` (`CxGamLow`) -/

/-- `−|x| ≤ x`. -/
theorem R.neg_abs_le_self' (x : R) : R.Le (-R.abs x) x :=
  R.le_trans (R.neg_le_neg (R.le_trans (R.le_abs_self' (-x)) (R.le_of_eqv (R.abs_neg_eqv x))))
    (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by
      show Q.Eqv (-(-v 0)) (v 0)
      generalize v 0 = a; pring))

/-- `w₀ = 1 + 1 + ⋯ + 1` (`n + 1` ones). -/
def gpt : Nat → C
  | 0 => ofR (R.ofQ 1)
  | n + 1 => gpt n + ofR (R.ofQ 1)

theorem gpt_re : ∀ n, R.Eqv (gpt n).re (R.ofQ (qn (n + 1)))
  | 0 => R.ofQ_eqv (show Q.Eqv 1 (qn (0 + 1)) by decide)
  | n + 1 => R.eqv_trans (R.add_respects (gpt_re n) (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const (qn (n + 1))) (.const 1))
      (e2 := .const (qn (n + 1 + 1))) fun _ => show Q.Eqv (qn (n + 1) + 1) (qn (n + 1 + 1)) by pring)

theorem gpt_im : ∀ n, R.Eqv (gpt n).im (R.ofQ 0)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.add_respects (gpt_im n) (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const 0) (.const 0))
      (e2 := .const 0) fun _ => show Q.Eqv (0 + 0) 0 by decide)

theorem gpt_norm_le (n : Nat) : R.Le (n1 (gpt n)) (R.ofQ (qn (n + 1))) :=
  R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_respects (gpt_re n))) (abs_ofQ_mq _))
    (R.le_of_eqv (R.eqv_trans (R.abs_respects (gpt_im n)) R.abs_zero_eqv)))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (qn (n + 1))) (.const 0)) (e2 := .const (qn (n + 1))) fun _ =>
      show Q.Eqv (qn (n + 1) + 0) (qn (n + 1)) by pring))

theorem gpt_norm_ge (n : Nat) : R.Le (R.ofQ (qn (n + 1))) (n1 (gpt n)) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (gpt_re n))) (R.le_trans (R.le_abs_self' _) (abs_re_le _))

theorem gpt_re_ge (j n : Nat) : R.Le (R.ofQ (invSucc j)) (gpt n).re :=
  R.le_of_le_of_eqv (R.ofQ_le (Q.le_trans (Q.invSucc_le_one j)
    (show Q.Le 1 (qn (n + 1)) from Q.ofZ_le (Z.ofNat_le (Nat.le_add_left 1 n))))) (R.eqv_symm (gpt_re n))

theorem gpt_normSq (n : Nat) : R.Le (R.ofQ 1) (normSq (gpt n)) := by
  have hq : Q.Le 1 (qn (n + 1) * qn (n + 1)) :=
    Q.le_of_le_of_eqv (show Q.Le 1 (qn ((n + 1) * (n + 1))) from
      Q.ofZ_le (Z.ofNat_le (le_of_eq_add (c := n * n + 2 * n) (by nring)))) (Q.eqv_symm' (Q.qn_mul _ _))
  have e : R.Eqv (R.ofQ (qn (n + 1) * qn (n + 1))) ((gpt n).re * (gpt n).re) :=
    R.eqv_symm (R.eqv_trans (R.mul_respects (gpt_re n) (gpt_re n)) (R.ofQ_mulE _ _))
  have h1 : R.Le (R.ofQ 1) ((gpt n).re * (gpt n).re) := R.le_of_le_of_eqv (R.ofQ_le hq) e
  exact R.le_trans h1 (R.le_trans (R.le_of_eqv (add_zero_sid _)) (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _)))

/-- `1 ≤ a`, `1 ≤ b` ⇒ `1 ≤ ab`. -/
theorem R.one_le_mul {a b : R} (ha : R.Le (R.ofQ 1) a) (hb : R.Le (R.ofQ 1) b) : R.Le (R.ofQ 1) (a * b) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun _ =>
    show Q.Eqv 1 (1 * 1) by decide)) (rmul_le2 ha hb (R.le_trans (R.ofQ_le (show Q.Le 0 1 by decide)) ha)
      (R.ofQ_le (show Q.Le 0 1 by decide)))

/-- **`|Γ(w₀)|² ≥ 1`** at `w₀ = 1 + ⋯ + 1`, by `Γ(s+1) = sΓ(s)`. -/
theorem gam_gpt (j : Nat) : ∀ n (hs : ZStrip j (gpt n)) (hS : R.Le (n1 (gpt n)) (R.ofQ (qn (n + 1)))),
    R.Le (R.ofQ 1) (normSq (Gam j (n + 1) (gpt n) hs hS))
  | 0, hs, hS => by
    have e1 : R.Eqv (normSq (Gam j (0 + 1) (gpt 0) hs hS)) (normSq (ofR (R.ofQ 1))) := normSq_respects (Gam_one hs hS)
    have e2 : R.Eqv (normSq (ofR (R.ofQ 1))) (R.ofQ 1 * R.ofQ 1) := normSq_ofR _
    exact R.le_of_le_of_eqv (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.ofQ_mulE 1 1) (R.ofQ_eqv (show Q.Eqv (1 * 1) 1 by decide)))))
      (R.eqv_symm (R.eqv_trans e1 e2))
  | n + 1, hs, hS => by
    have hs0 : ZStrip j (gpt n) := gpt_re_ge j n
    have hS0 : R.Le (n1 (gpt n)) (R.ofQ (qn (n + 1))) := gpt_norm_le n
    have e := Gam_succ (S' := n + 1 + 1) hs0 hS0 hs hS
    exact R.le_of_le_of_eqv (R.one_le_mul (gpt_normSq n) (gam_gpt j n hs0 hS0))
      (R.eqv_symm (R.eqv_trans (normSq_respects e) (normSq_mul _ _)))

/-- The exponent bound `K`. -/
abbrev gK2 (j S : Nat) : Nat := phC j (S + Z0 + 1) * (S + Z0 + 1) + 2 * (rhoK j * 2 + 2)

/-- The arithmetic of `gK2`, for free variables (`generalize` inside `phC` misses, and `pring` then unfolds the
closed constants of `lgK`). -/
theorem gk2_alg (P K S Z : Nat) : Q.Eqv (qn P * qn (S + Z + 1) + (qn (K * 2 + 2) + qn (K * 2 + 2)))
    (qn (P * (S + Z + 1) + 2 * (K * 2 + 2))) := by pring

def sx_algL : CE := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3)))
def sx_algR : CE := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))

theorem sx_diff {j S : Nat} {w w0 : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd0 : R.Le (R.ofQ (invSucc (2 * j + 1))) w0.re) (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) (hZ0 : R.Le (R.ofQ (qn Z0)) (n1 w0))
    (hS : R.Le (n1 w) (R.ofQ (qn S))) (hS0 : R.Le (n1 w0) (R.ofQ (qn (Z0 + 1)))) :
    R.Le (n1 (Sx w hd hZ + -Sx w0 hd0 hZ0)) (R.ofQ (qn (gK2 j S))) := by
  have hS2 : R.Le (n1 w) (R.ofQ (qn (S + Z0 + 1))) :=
    R.le_trans hS (mqle (Nat.le_trans (Nat.le_add_right S Z0) (Nat.le_succ _)))
  have hS2' : R.Le (n1 w0) (R.ofQ (qn (S + Z0 + 1))) := R.le_trans hS0 (mqle (Nat.succ_le_succ (Nat.le_add_left Z0 S)))
  have hw : R.Le (n1 (w + -w0)) (R.ofQ (qn (S + Z0 + 1))) :=
    R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hS (R.le_of_eqv_of_le (n1_neg _) hS0)) (R.le_of_eqv
      (RE.eqv [] (e1 := .add (.const (qn S)) (.const (qn (Z0 + 1)))) (e2 := .const (qn (S + Z0 + 1))) fun _ => by
        show Q.Eqv (qn S + qn (Z0 + 1)) (qn (S + Z0 + 1))
        generalize Z0 = Z; pring)))
  have hp := R.le_trans (phk_lip hd hd0 hS2 hS2') (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hw)
  have hr := rhoS_bd hd hZ
  have hr0 := rhoS_bd hd0 hZ0
  have e : Eqv (Sx w hd hZ + -Sx w0 hd0 hZ0) ((phk w hd 0 + -phk w0 hd0 0) + (rhoS w hd hZ + -rhoS w0 hd0 hZ0)) := by
    have e' : Eqv (sx_algL.toC [phk w hd 0, rhoS w hd hZ, phk w0 hd0 0, rhoS w0 hd0 hZ0])
        (sx_algR.toC [phk w hd 0, rhoS w hd hZ, phk w0 hd0 0, rhoS w0 hd0 hZ0]) :=
      CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact e'
  refine R.le_trans (R.le_of_eqv (n1_respects e)) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hp
    (R.le_trans (n1_add_le _ _) (R.add_le_add hr (R.le_of_eqv_of_le (n1_neg _) hr0)))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (qn (phC j (S + Z0 + 1)))) (.const (qn (S + Z0 + 1))))
      (.add (.const (qn (rhoK j * 2 + 2))) (.const (qn (rhoK j * 2 + 2)))))
    (e2 := .const (qn (gK2 j S))) fun _ => gk2_alg _ _ _ _

theorem neg_dbl_alg (G : Nat) : Q.Eqv (-(qn (2 * G))) (-(qn G) + -(qn G)) := by pring

theorem one_mul_alg (x : Q) : Q.Eqv x (1 * x) := by pring

/-- **`|Γ(w)|² ≥ E₁^{−2K}`** for `Re w ≥ 1/(2j+2)`, `Z₀ ≤ n1 w ≤ S`. -/
theorem gam_low {j S : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (n1 w) (R.ofQ (qn S))) (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) :
    R.Le (R.ofQ (invSucc (E1 ^ (2 * gK2 j S) - 1))) (normSq (Gam (2 * j + 1) S w hd hS)) := by
  have hd0 : R.Le (R.ofQ (invSucc (2 * j + 1))) (gpt Z0).re := gpt_re_ge _ _
  have hS0 : R.Le (n1 (gpt Z0)) (R.ofQ (qn (Z0 + 1))) := gpt_norm_le _
  have hZ0 : R.Le (R.ofQ (qn Z0)) (n1 (gpt Z0)) := R.le_trans (mqle (Nat.le_succ _)) (gpt_norm_ge _)
  have st := stirling_exp hd hd0 hS hS0 hZ hZ0
  have g0 := gam_gpt (2 * j + 1) Z0 hd0 hS0
  generalize Gam (2 * j + 1) (Z0 + 1) (gpt Z0) hd0 hS0 = G0 at st g0
  have hdiff := sx_diff hd hd0 hZ hZ0 hS hS0
  generalize Sx w hd hZ = B at st hdiff
  generalize Sx (gpt Z0) hd0 hZ0 = A at st hdiff
  -- `|Γ|² = |Γ₀|² e^{2 Re(B − A)}`
  have eN : R.Eqv (normSq (Gam (2 * j + 1) S w hd hS)) (normSq G0 * R.exp ((B + -A).re + (B + -A).re)) := by
    refine R.eqv_trans (normSq_respects st) (R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects (normSq_mul _ _)
      (R.eqv_refl _)) (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (normSq_exp _)) (normSq_exp _)) ?_)))
    refine R.eqv_trans (RE.eqv [normSq G0, R.exp ((-A).re + (-A).re), R.exp (B.re + B.re)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by
        show Q.Eqv (v 0 * v 1 * v 2) (v 0 * (v 1 * v 2))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)
      (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)))
    exact RE.eqv [A.re, B.re] (e1 := .add (.add (.neg (.var 0)) (.neg (.var 0))) (.add (.var 1) (.var 1)))
      (e2 := .add (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.neg (.var 0)))) fun v => by
        show Q.Eqv (-v 0 + -v 0 + (v 1 + v 1)) (v 1 + -v 0 + (v 1 + -v 0))
        generalize v 0 = a; generalize v 1 = b; pring
  -- `2 Re(B − A) ≥ −2K`
  have hy : R.Le (-R.ofQ (qn (2 * gK2 j S))) ((B + -A).re + (B + -A).re) := by
    have h1 : R.Le (-R.ofQ (qn (gK2 j S))) (B + -A).re :=
      R.le_trans (R.neg_le_neg (R.le_trans (abs_re_le _) hdiff)) (R.neg_abs_le_self' _)
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add h1 h1)
    exact RE.eqv [] (e1 := .neg (.const (qn (2 * gK2 j S)))) (e2 := .add (.neg (.const (qn (gK2 j S)))) (.neg (.const (qn (gK2 j S)))))
      fun _ => neg_dbl_alg (gK2 j S)
  have he := R.le_trans (exp_neg_ge (2 * gK2 j S)) (R.exp_mono hy)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (rmul_le2 g0 he (R.le_trans (R.ofQ_le (show Q.Le 0 1 by decide)) g0)
    (R.ofQ_le (Q.invSucc_nonneg _))) (R.le_of_eqv (R.eqv_symm eN)))
  exact RE.eqv [] (e1 := .const (invSucc (E1 ^ (2 * gK2 j S) - 1))) (e2 := .mul (.const 1) (.const (invSucc (E1 ^ (2 * gK2 j S) - 1))))
    fun _ => one_mul_alg (invSucc (E1 ^ (2 * gK2 j S) - 1))

/-! ## `|Γ|` bounded below at every height (`CxGamShift`) -/

theorem shN_re_ge {j : Nat} {w : C} (hs : ZStrip j w) (n : Nat) : ZStrip j (shN n w) :=
  R.le_trans hs (R.le_trans (R.le_of_eqv (add_zero_sid _)) (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.ofNat_nonneg n))))

theorem norm_shN_le {S : Nat} {w : C} (hS : R.Le (n1 w) (R.ofQ (qn S))) (n : Nat) :
    R.Le (n1 (shN n w)) (R.ofQ (qn (S + n))) :=
  R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hS (norm_ofQ_le n)) (R.le_of_eqv (mq_addR _ _)))

/-- **`Γ(w + n) = w(w+1)⋯(w+n−1) Γ(w)`.** -/
theorem gam_pp {j S : Nat} {w : C} (hs : ZStrip j w) (hS : R.Le (n1 w) (R.ofQ (qn S))) :
    ∀ n (h1 : ZStrip j (shN n w)) (h2 : R.Le (n1 (shN n w)) (R.ofQ (qn (S + n)))),
      Eqv (Gam j (S + n) (shN n w) h1 h2) (Pp n w * Gam j S w hs hS)
  | 0, h1, h2 => eqv_trans (Gam_resp (shN_zero w) _ _ hs hS) (eqv_symm (one_mul_eqv _))
  | n + 1, h1, h2 => by
    have h1' := shN_re_ge hs n
    have h2' := norm_shN_le hS n
    have g1 : ZStrip j (shN n w + ofR (R.ofQ 1)) := R.le_trans h1 (R.le_of_eqv (shN_succ n w).1)
    have g2 : R.Le (n1 (shN n w + ofR (R.ofQ 1))) (R.ofQ (qn (S + (n + 1)))) :=
      R.le_of_eqv_of_le (n1_respects (eqv_symm (shN_succ n w))) h2
    have ih := gam_pp hs hS n h1' h2'
    refine eqv_trans (Gam_resp (shN_succ n w) h1 h2 g1 g2) (eqv_trans (Gam_succ h1' h2' g1 g2) ?_)
    show Eqv (shN n w * Gam j (S + n) (shN n w) h1' h2') ((Pp n w * shN n w) * Gam j S w hs hS)
    exact eqv_trans (mul_respects (eqv_refl _) ih) (eqv_trans (eqv_symm (mul_assoc _ _ _))
      (mul_respects (mul_comm' _ _) (eqv_refl _)))

/-- `n1 (w(w+1)⋯(w+n−1)) ≤ Bⁿ` when every factor is at most `B`. -/
theorem Pp_norm_le {w : C} {B : Nat} : ∀ n, (∀ k, k < n → R.Le (n1 (shN k w)) (R.ofQ (qn B))) →
    R.Le (n1 (Pp n w)) (R.ofQ (qn (B ^ n)))
  | 0, _ => one_le_mq1
  | n + 1, h => bd_mul (Pp_norm_le n fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

/-- The constant of the lower bound. -/
abbrev KG (j S : Nat) : Nat :=
  (E1 ^ (2 * gK2 j (S + Z0)) - 1) * ((S + Z0) ^ Z0 * (S + Z0) ^ Z0 + 1) + (S + Z0) ^ Z0 * (S + Z0) ^ Z0

theorem kg_arith (c P : Nat) : Q.Le (invSucc (c * (P + 1) + P) * qn (P + 1)) (invSucc c) :=
  Q.le_of_eqv (by pring)

theorem norm_shN_ge {w : C} (h0 : R.Le (R.ofQ 0) w.re) (N : Nat) :
    R.Le (R.ofQ (qn N)) (n1 (shN N w)) :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qn N))
    (e2 := .add (.const 0) (.const (qn N))) fun _ => show Q.Eqv (qn N) (0 + qn N) by pring))
      (R.add_le_add h0 (R.le_refl (R.ofQ (qn N)))))
    (R.le_trans (R.le_abs_self' (shN N w).re) (abs_re_le (shN N w)))

theorem normSq_le_P {z : C} {P : Nat} (hb : R.Le (n1 z) (R.ofQ (qn P))) :
    R.Le (normSq z) (R.ofQ (qn (P * P + 1))) :=
  R.le_trans (normSq_le_sq _) (R.le_trans (R.le_trans (R.mul_le_mul_right_r hb (n1_nonneg _))
    (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hb)) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _)
      (R.ofQ_eqv (Q.qn_mul _ _)))) (mqle (Nat.le_succ _))))

/-- **`|Γ(w)|² ≥ 1/(K+1)`** on `Re w ≥ 1/(2j+2)`, `n1 w ≤ S`, at every height. -/
theorem gam_shift_low {j S : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (n1 w) (R.ofQ (qn S))) :
    R.Le (R.ofQ (invSucc (KG j S))) (normSq (Gam (2 * j + 1) S w hd hS)) := by
  have h1 := shN_re_ge hd Z0
  have h2 := norm_shN_le hS Z0
  -- `n1 (w + Z₀) ≥ Re(w + Z₀) ≥ Z₀`
  have hZ : R.Le (R.ofQ (qn Z0)) (n1 (shN Z0 w)) :=
    norm_shN_ge (R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) hd) Z0
  have hl := gam_low h1 h2 hZ
  have e := normSq_respects (gam_pp hd hS Z0 h1 h2)
  have hP : R.Le (normSq (Pp Z0 w)) (R.ofQ (qn ((S + Z0) ^ Z0 * (S + Z0) ^ Z0 + 1))) := by
    have hb := Pp_norm_le (w := w) (B := S + Z0) Z0 fun k hk =>
      R.le_mq (norm_shN_le hS k) (Nat.add_le_add_left (Nat.le_of_lt hk) S)
    exact normSq_le_P hb
  have h3 : R.Le (R.ofQ (invSucc (E1 ^ (2 * gK2 j (S + Z0)) - 1)))
      (R.ofQ (qn ((S + Z0) ^ Z0 * (S + Z0) ^ Z0 + 1)) * normSq (Gam (2 * j + 1) S w hd hS)) :=
    R.le_trans hl (R.le_of_eqv_of_le e (R.le_trans (R.le_of_eqv (normSq_mul _ _))
      (R.mul_le_mul_right_r hP (normSq_nonneg _))))
  exact div_out1 (A := (S + Z0) ^ Z0 * (S + Z0) ^ Z0) (K := KG j S) h3
    (kg_arith (E1 ^ (2 * gK2 j (S + Z0)) - 1) ((S + Z0) ^ Z0 * (S + Z0) ^ Z0))

end C

end TDLean.PureReal
