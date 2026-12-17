/-
  TDLean.Constructive.CxLExpl20 -- **W1388: a Gaussian test function for the explicit formula** (move 21,
  explicit formula, step E7b-i).

  UNCONDITIONAL.
  * **`Cx.Ent.comp`**: the composition of two entire functions is entire, `(F ∘ K)′ = (F′ ∘ K)·K′`, with explicit
    moduli and bounds (the chain rule `Cx.compD` on balls);
  * `Cx.gau d c w = exp(d(w − c)²)` (series form), entire (**`Cx.gauEnt`**: `exp` composed with the quadratic
    `Cx.gauKEnt`);
  * **`Cx.gau_sym`**: `gau(2c − z) = gau(z)`; so `Cx.gau_symE` (centre `1/4`: `h(1/2 − z) = h(z)`) and
    `Cx.gau_symO` (centre `3/4`: `h(3/2 − z) = h(z)`) are exactly the symmetry hypotheses of the explicit formula
    for even and odd `χ` (`Cx.expl_arith`, `Cx.expl_arithO`);
  * `Cx.gau_decay`: `|gau w| ≤ 2/(M+1)` when `Re(d(w − c)²) ≤ −log(M+1)` (`|e^z| ≤ 2e^{Re z}`);
    `Cx.gauK_re`: `Re(δ(w − a)²) = δ((x − a)² − y²)` for real `δ`, `a`;
  * **`Cx.gau_bot`**: on a bottom edge `[x₁, x₂] + i y₁` with `|x − a| ≤ X` there, `δ(X² − y₁²) ≤ −t` and
    `M + 1 ≤ 2ᵗ`: **`|gau(w)| ≤ 2/(M+1)`** all along the edge, so `H_b` in `Cx.expl_arith` is as small as wanted
    once the good height is low enough (`|y₁|² ≥ X² + t/δ`).
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiResA
import TDLean.Constructive.CxQShiftB
import TDLean.Constructive.CxRealPow
import TDLean.Constructive.CxDiagB
import TDLean.Constructive.CxBudgetTools
import TDLean.Constructive.CxClamp
import TDLean.Constructive.CxHurHolo
import TDLean.Constructive.CxOddM3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- **The composition of two entire functions is entire**: `w ↦ F(K w)`, derivative `F'(K w)·K'(w)`. -/
def Ent.comp {F F' K K' : Cx → Cx} (E : Ent F F') (G : Ent K K') : Ent (fun z => F (K z)) (fun z => F' (K z) * K' z) where
  ω S := fun k => G.ω S ((E.B' (G.B S) + G.B' S) * (2 * k + 1 + 1)) +
    (E.B' (G.B S) + G.B' S + 1) * (E.ω (G.B S) ((E.B' (G.B S) + G.B' S + 1) * (2 * k + 1 + 1)) + 1)
  B S := E.B (G.B S)
  B' S := E.B' (G.B S) * G.B' S
  der S := compD (E := Ball (G.B S)) tf_ball_respects (E.der (G.B S)) E.eF (G.der S)
    (fun z hz => G.bF S z hz)
    (fun z hz => R.le_trans (E.bF' _ _ (G.bF S z hz)) (R.ofQ_le (mqw_mono (Nat.le_add_right _ _))))
    (fun z hz => R.le_trans (G.bF' S z hz) (R.ofQ_le (mqw_mono (Nat.le_add_left _ _))))
  bF S w hw := E.bF _ _ (G.bF S w hw)
  bF' S w hw := bd_mul (E.bF' _ _ (G.bF S w hw)) (G.bF' S w hw)
  eF e := E.eF (G.eF e)
  eF' e := mul_respects (E.eF' (G.eF e)) (G.eF' e)


/-- The exponent of the Gaussian test function: `d(w − c)(w − c)`, as `(d w − d c)(1·w − c)`. -/
abbrev gauK (d c w : Cx) : Cx := (d * w + -(d * c)) * (ofR (R.ofQ 1) * w + -c)

/-- **The Gaussian test function** `exp(d(w − c)²)`, in the series form. -/
abbrev gau (d c w : Cx) : Cx := expS (gauK d c w)

def gauKEnt (d c : Cx) {Bd Bc : Nat} (hd : R.Le (norm d) (R.ofQ (mq Bd))) (hc : R.Le (norm c) (R.ofQ (mq Bc))) :
    Ent (gauK d c) (fun w => d * (ofR (R.ofQ 1) * w + -c) + (d * w + -(d * c)) * ofR (R.ofQ 1)) :=
  Ent.mul (qyAffE d (-(d * c)) hd (R.le_of_eqv_of_le (norm_neg _) (bd_mul hd hc)))
    (qyAffE (ofR (R.ofQ 1)) (-c) norm_one_le (R.le_of_eqv_of_le (norm_neg _) hc))

def gauEnt (d c : Cx) {Bd Bc : Nat} (hd : R.Le (norm d) (R.ofQ (mq Bd))) (hc : R.Le (norm c) (R.ofQ (mq Bc))) :
    Ent (gau d c) (fun w => psum (dCoeffs ecoef) 1 (dCoeffs_exp ecoef_exp) (gauK d c w) *
      (d * (ofR (R.ofQ 1) * w + -c) + (d * w + -(d * c)) * ofR (R.ofQ 1))) :=
  have E := Ent.comp (psumEnt ecoef_exp) (gauKEnt d c hd hc)
  E

theorem gauK_sym (d c a z : Cx) (ha : Eqv (c + c) a) : Eqv (gauK d c (a + -z)) (gauK d c z) := by
  have e : Eqv (gauK d c (a + -z)) (gauK d c ((c + c) + -z)) := by
    unfold gauK
    exact mul_respects (add_respects (mul_respects (eqv_refl _) (add_respects (eqv_symm ha) (eqv_refl _))) (eqv_refl _))
      (add_respects (mul_respects (eqv_refl _) (add_respects (eqv_symm ha) (eqv_refl _))) (eqv_refl _))
  refine eqv_trans e (CE.eqv [d, c, z]
    (e1 := .mul (.add (.mul (.var 0) (.add (.add (.var 1) (.var 1)) (.neg (.var 2)))) (.neg (.mul (.var 0) (.var 1))))
      (.add (.mul (.const 1) (.add (.add (.var 1) (.var 1)) (.neg (.var 2)))) (.neg (.var 1))))
    (e2 := .mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 0) (.var 1))))
      (.add (.mul (.const 1) (.var 2)) (.neg (.var 1))))
    (fun v => by cering) (fun v => by cering))

/-- **The Gaussian is symmetric about `c`**: `gau(2c − z) = gau(z)`. -/
theorem gau_sym (d c a z : Cx) (ha : Eqv (c + c) a) : Eqv (gau d c (a + -z)) (gau d c z) :=
  eqv_trans (eqv_symm (exp_eqv_expS _)) (eqv_trans (exp_respects (gauK_sym d c a z ha)) (exp_eqv_expS _))

/-- **The Gaussian is small where its exponent is very negative**: `|gau w| ≤ 2/(M+1)` when
`Re(d(w − c)²) ≤ −log(M+1)`. -/
theorem gau_decay {d c w : Cx} {M : Nat} (h : R.Le (gauK d c w).re (-R.lnat M)) :
    R.Le (norm (gau d c w)) (R.ofQ (mq 2 * invSucc M)) := by
  have h1 : R.Le (R.exp (gauK d c w).re) (R.ofQ (invSucc M)) :=
    R.le_of_le_of_eqv (R.exp_mono h) (exp_neg_lnat M)
  have h2 : R.Le (norm (exp (gauK d c w))) (R.ofQ (mq 2 * invSucc M)) :=
    R.le_trans (norm_exp_le2 _) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (ofInt_nonneg _) h1) (ofQ_mulE _ _))
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm (exp_eqv_expS (gauK d c w)))) h2

theorem gauK_re (δ a : Q) (w : Cx) :
    R.Eqv (gauK (ofR (R.ofQ δ)) (ofR (R.ofQ a)) w).re
      (R.ofQ δ * ((w.re + -R.ofQ a) * (w.re + -R.ofQ a) + -(w.im * w.im))) :=
  RE.eqv [w.re, w.im] (e1 := .add (.mul (.add (.add (.mul (.const δ) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.add (.mul (.const δ) (.const a)) (.neg (.mul (.const 0) (.const 0)))))) (.add (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.const a)))) (.neg (.mul (.add (.add (.mul (.const δ) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.add (.mul (.const δ) (.const 0)) (.mul (.const 0) (.const a))))) (.add (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.const 0))))))
    (e2 := .mul (.const δ) (.add (.mul (.add (.var 0) (.neg (.const a))) (.add (.var 0) (.neg (.const a)))) (.neg (.mul (.var 1) (.var 1))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      push_cast; iring

theorem sq_of_abs {u X : R} (h : R.Le (R.abs u) X) : R.Le (u * u) (X * X) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (abs_sq_eqv u))) (rmul_le2 h h (R.le_trans (R.abs_nonneg _) h) (R.abs_nonneg _))

/-- **The Gaussian is small on a low bottom edge**: on `[x₁, x₂] + i y₁` with `|x − a| ≤ X` and
`δ(X² − y₁²) ≤ −t`, `M + 1 ≤ 2ᵗ`, `|gau(w)| ≤ 2/(M+1)` for the Gaussian `exp(δ(w − a)²)`. -/
theorem gau_bot {δ a X y1 x1 x2 : Q} (hx : Q.Le x1 x2) (hδ : Q.Le 0 δ) (h1 : Q.Le (x2 + -a) X)
    (h2 : Q.Le (a + -x1) X) {M t : Nat} (hM : M + 1 ≤ 2 ^ t) (hq : Q.Le (δ * (X * X + -(y1 * y1))) (-mq t))
    (τ : R) : R.Le (norm (gau (ofR (R.ofQ δ)) (ofR (R.ofQ a)) (hp y1 x1 x2 τ))) (R.ofQ (mq 2 * invSucc M)) := by
  refine gau_decay (R.le_of_eqv_of_le (gauK_re δ a _) ?_)
  have hu1 : R.Le (R.clampQ x1 x2 τ + -R.ofQ a) (R.ofQ X) :=
    R.le_trans (R.add_le_add (R.clampQ_hi hx τ) (R.le_refl _)) (R.le_trans (R.le_of_eqv
      (RE.eqv [] (e1 := .add (.const x2) (.neg (.const a))) (e2 := .const (x2 + -a)) fun _ => Q.eqv_refl _))
      (R.ofQ_le h1))
  have hu2 : R.Le (-(R.clampQ x1 x2 τ + -R.ofQ a)) (R.ofQ X) :=
    R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.clampQ x1 x2 τ] (e1 := .neg (.add (.var 0) (.neg (.const a))))
        (e2 := .add (.const a) (.neg (.var 0))) fun v => by qring)
      (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.clampQ_lo x1 x2 τ))))
      (R.le_trans (R.le_of_eqv
        (RE.eqv [] (e1 := .add (.const a) (.neg (.const x1))) (e2 := .const (a + -x1)) fun _ => Q.eqv_refl _))
        (R.ofQ_le h2))
  have hsq := sq_of_abs (R.abs_le_of_both hu1 hu2)
  have h3 : R.Le (R.ofQ δ * ((R.clampQ x1 x2 τ + -R.ofQ a) * (R.clampQ x1 x2 τ + -R.ofQ a) + -(R.ofQ y1 * R.ofQ y1)))
      (R.ofQ δ * (R.ofQ X * R.ofQ X + -(R.ofQ y1 * R.ofQ y1))) :=
    R.mul_le_mul_left' (R.ofQ_le hδ) (R.add_le_add hsq (R.le_refl _))
  refine R.le_trans h3 (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const δ) (.add (.mul (.const X) (.const X)) (.neg (.mul (.const y1) (.const y1)))))
    (e2 := .const (δ * (X * X + -(y1 * y1)))) fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le hq) ?_))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-mq t)) (e2 := .neg (.const (mq t))) fun _ => Q.eqv_refl _))
    (R.neg_le_neg (lnat_le_pow2 hM))

theorem cc_eqv {q p : Q} (h : Q.Eqv (q + q) p) : Eqv (ofR (R.ofQ q) + ofR (R.ofQ q)) (ofR (R.ofQ p)) :=
  ⟨RE.eqv [] (e1 := .add (.const q) (.const q)) (e2 := .const p) fun _ => h,
   RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => by
     simp only [RE.ev]; unfold Q.Eqv; rfl⟩

/-- **The Gaussian centred at `1/4` is symmetric for the even functional equation**: `gau(1/2 − z) = gau(z)`. -/
theorem gau_symE (d z : Cx) : Eqv (gau d (ofR (R.ofQ (invSucc 3))) (hf + -z)) (gau d (ofR (R.ofQ (invSucc 3))) z) :=
  gau_sym d _ _ z (cc_eqv (by decide))

/-- **The Gaussian centred at `3/4` is symmetric for the odd functional equation**: `gau(3/2 − z) = gau(z)`. -/
theorem gau_symO (d z : Cx) :
    Eqv (gau d (ofR (R.ofQ (mq 3 * invSucc 3))) (hf3 + -z)) (gau d (ofR (R.ofQ (mq 3 * invSucc 3))) z) :=
  gau_sym d _ _ z (cc_eqv (by decide))

end Cx

end TDLean.Constructive
