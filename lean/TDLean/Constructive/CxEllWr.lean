/-
  TDLean.Constructive.CxEllWr -- **C3-2c: derivatives of T1** (A4: `∂_a T1`, the multiplied
  ζ-addition law; A5: the Wronskian `∂_b² T1` at `b = 0`), choice-free.

  With `θ_k' = ellTh_kd`, `θ_k'' = ellTh_kdd` (`CxEllDeriv`) and `c₀ = θ₃(0)²`, for all complex `a, b`:
  * **`Cx.ell_dT1a`** (`∂_a T1`): `c₀(θ₁'(a+b)θ₁(a−b) + θ₁(a+b)θ₁'(a−b))
      = (θ₁'θ₁ + θ₁θ₁')(a)·θ₃(b)² − (θ₃'θ₃ + θ₃θ₃')(a)·θ₁(b)²`;
  * **`Cx.ell_A4m`** (the ζ-addition law multiplied out, `A4 × θ₁(a)⁴θ₁(b)²`):
    `c₀(2θ₁(a)θ₁'(a)·θ₁(a+b)θ₁(a−b) − θ₁(a)²·(θ₁'(a+b)θ₁(a−b) + θ₁(a+b)θ₁'(a−b)))
      = 2θ₁(b)²·θ₁(a)(θ₃(a)θ₃'(a)θ₁(a) − θ₃(a)²θ₁'(a))`,
    i.e. `[Z₁(a+b) + Z₁(a−b) − 2Z₁(a)](P(a) − P(b)) = P′(a)` once `θ₁(a), θ₁(b), θ₁(a±b)` are apart from `0`;
  * **`Cx.ell_dT1b`** (`∂_b T1`), and **`Cx.ell_A5`** (`∂_b² T1` at `b = 0`, the Wronskian):
    `c₀(θ₁(a)θ₁''(a) − θ₁'(a)²) = θ₁(a)²·θ₃(0)θ₃''(0) − θ₃(a)²·θ₁'(0)²`,
    i.e. `Z₁′ = θ₃''(0)/θ₃(0) − (θ₁'(0)/θ₃(0))²·P`.
  Method: both sides of T1 (resp. of `∂_b T1`) are differentiated on a strip `|Im| ≤ B` by the product,
  sum, constant, translation and reflection rules (`Cx.ellHDr_*`, from `mulD`, `addD`, `negD`), and
  derivatives of pointwise-equal functions agree (`Cx.ell_unique`, from `deriv_unique_core`). At `b = 0`,
  `θ₃'(0) = 0` and `θ₁(0) = 0` kill the extra terms.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllDeriv
import TDLean.Constructive.CxDerivRulesD
import TDLean.Constructive.CxZetaDerivAgree
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## A calculus for total functions on strips -/

/-- `F` has the derivative `G` on the strip `|Im x| ≤ B` (some modulus). -/
def ellHDr (B : Nat) (F G : Cx → Cx) : Prop :=
  ∃ ω : Nat → Nat, HasDerivOnD (ImB B) (fun x _ => F x) (fun x _ => G x) ω

/-- `F` is bounded by `M` on the strip `|Im x| ≤ B`. -/
abbrev ellTB (B : Nat) (F : Cx → Cx) (M : Nat) : Prop := ∀ x, ImB B x → R.Le (norm (F x)) (R.ofQ (mq M))

section Calc

variable {B : Nat}

theorem ellHDr_congr {F F2 G G2 : Cx → Cx} (h : ellHDr B F G) (eF : ∀ x, Eqv (F x) (F2 x))
    (eG : ∀ x, Eqv (G x) (G2 x)) : ellHDr B F2 G2 :=
  let ⟨_, d⟩ := h; ⟨_, ell_hdF d eF eG⟩

theorem ellHDr_add {F F' G G' : Cx → Cx} (hF : ellHDr B F F') (hG : ellHDr B G G') :
    ellHDr B (fun x => F x + G x) (fun x => F' x + G' x) :=
  let ⟨_, a⟩ := hF; let ⟨_, b⟩ := hG; ⟨_, addD a b⟩

theorem ellHDr_neg {F F' : Cx → Cx} (hF : ellHDr B F F') : ellHDr B (fun x => -F x) (fun x => -F' x) :=
  let ⟨_, a⟩ := hF; ⟨_, negD a⟩

theorem ellHDr_cmul {F F' : Cx → Cx} (c : Cx) (hF : ellHDr B F F') : ellHDr B (fun x => c * F x) (fun x => c * F' x) :=
  let ⟨_, a⟩ := hF; ⟨_, ell_hdC a c (norm_le_cxM c)⟩

theorem ellHDr_mulc {F F' : Cx → Cx} (c : Cx) (hF : ellHDr B F F') : ellHDr B (fun x => F x * c) (fun x => F' x * c) :=
  ellHDr_congr (ellHDr_cmul c hF) (fun _ => mul_comm _ _) fun _ => mul_comm _ _

theorem ellHDr_mul {F F' G G' : Cx → Cx} {BF BF' BG BG' : Nat} (hF : ellHDr B F F') (hG : ellHDr B G G')
    (hBF : ellTB B F BF) (hBF' : ellTB B F' BF') (hBG : ellTB B G BG) (hBG' : ellTB B G' BG') :
    ellHDr B (fun x => F x * G x) (fun x => F' x * G x + F x * G' x) :=
  let ⟨_, a⟩ := hF; let ⟨_, b⟩ := hG; ⟨_, mulD a b hBF hBF' hBG hBG'⟩

theorem ell_tr_alg (z h c : Cx) : Eqv ((z + h) + c) ((z + c) + h) :=
  CE.eqv [z, h, c] (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.add (.var 0) (.var 2)) (.var 1))
    (fun v => by cering) (fun v => by cering)

theorem ell_rf_alg (c z h : Cx) : Eqv (c + -(z + h)) ((c + -z) + -h) :=
  CE.eqv [c, z, h] (e1 := .add (.var 0) (.neg (.add (.var 1) (.var 2))))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (fun v => by cering) (fun v => by cering)

theorem ell_rf_alg2 (A1 A0 G h : Cx) : Eqv (A1 + -A0 + -((-G) * h)) (A1 + -A0 + -(G * -h)) :=
  CE.eqv [A1, A0, G, h] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.neg (.var 2)) (.var 3))))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.neg (.var 3)))))
    (fun v => by cering) (fun v => by cering)

/-- **Translation**: `x ↦ F(x + c)`. -/
theorem ellHDr_trans {F G : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {B' : Nat}
    (hd : ellHDr B' F G) (c : Cx) (hc : ∀ x, ImB B x → ImB B' (x + c)) :
    ellHDr B (fun x => F (x + c)) (fun x => G (x + c)) := by
  obtain ⟨ω, d⟩ := hd
  refine ⟨ω, fun k z h hz hzh hh => ?_⟩
  have e := d k (z + c) h (hc z hz) (imB_respects (ell_tr_alg z h c) (hc _ hzh)) hh
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hFe (ell_tr_alg z h c)) (eqv_refl _))
    (eqv_refl _))) e

/-- **Translation on the left**: `x ↦ F(c + x)`. -/
theorem ellHDr_transL {F G : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hGe : ∀ {a b : Cx}, Eqv a b → Eqv (G a) (G b)) {B' : Nat}
    (hd : ellHDr B' F G) (c : Cx) (hc : ∀ x, ImB B x → ImB B' (c + x)) :
    ellHDr B (fun x => F (c + x)) (fun x => G (c + x)) :=
  ellHDr_congr (ellHDr_trans hFe hd c fun x hx => imB_respects (mul_comm' c x) (hc x hx))
    (fun x => hFe (mul_comm' x c)) (fun x => hGe (mul_comm' x c))
where mul_comm' (a b : Cx) : Eqv (a + b) (b + a) :=
  CE.eqv [a, b] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) (fun v => by cering) (fun v => by cering)

/-- **Reflection**: `x ↦ F(c − x)` has the derivative `−G(c − x)`. -/
theorem ellHDr_refl {F G : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {B' : Nat}
    (hd : ellHDr B' F G) (c : Cx) (hc : ∀ x, ImB B x → ImB B' (c + -x)) :
    ellHDr B (fun x => F (c + -x)) (fun x => -G (c + -x)) := by
  obtain ⟨ω, d⟩ := hd
  refine ⟨ω, fun k z h hz hzh hh => ?_⟩
  have e := d k (c + -z) (-h) (hc z hz) (imB_respects (ell_rf_alg c z h) (hc _ hzh))
    (R.le_of_eqv_of_le (norm_neg h) hh)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (ell_rf_alg2 _ _ _ _) (add_respects (add_respects
    (hFe (ell_rf_alg c z h)) (eqv_refl _)) (eqv_refl _)))) (R.le_of_le_of_eqv e
      (R.mul_respects (R.eqv_refl _) (norm_neg h)))

theorem ellTB_trans {F : Cx → Cx} {B' M : Nat} (hB : ellTB B' F M) {c : Cx} (hc : ∀ x, ImB B x → ImB B' (x + c)) :
    ellTB B (fun x => F (x + c)) M := fun x hx => hB _ (hc x hx)

theorem ellTB_transL {F : Cx → Cx} {B' M : Nat} (hB : ellTB B' F M) {c : Cx} (hc : ∀ x, ImB B x → ImB B' (c + x)) :
    ellTB B (fun x => F (c + x)) M := fun x hx => hB _ (hc x hx)

theorem ellTB_refl {F : Cx → Cx} {B' M : Nat} (hB : ellTB B' F M) {c : Cx} (hc : ∀ x, ImB B x → ImB B' (c + -x)) :
    ellTB B (fun x => F (c + -x)) M := fun x hx => hB _ (hc x hx)

theorem ellTB_neg {F : Cx → Cx} {M : Nat} (hB : ellTB B F M) : ellTB B (fun x => -F x) M :=
  fun x hx => R.le_of_eqv_of_le (norm_neg _) (hB x hx)

/-- **Derivatives of pointwise-equal functions agree** on a strip. -/
theorem ell_unique {F1 F2 G1 G2 : Cx → Cx} (h1 : ellHDr B F1 G1) (h2 : ellHDr B F2 G2)
    (hF : ∀ x, Eqv (F1 x) (F2 x)) {p : Cx} (hp : ImB B p) : Eqv (G1 p) (G2 p) := by
  obtain ⟨ω1, d1⟩ := h1
  obtain ⟨ω2, d2⟩ := h2
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 2) fun k => ?_)
  have hph := imB_shift hp (ω1 k + ω2 k)
  have hn : ∀ m, m ≤ ω1 k + ω2 k → R.Le (norm (ofR (R.ofQ (invSucc (ω1 k + ω2 k))))) (R.ofQ (invSucc m)) :=
    fun m hm => R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))
      (R.ofQ_le (invSucc_anti hm)))
  have r := deriv_unique_core (d1 k p _ hp hph (hn _ (Nat.le_add_right _ _)))
    (d2 k p _ hp hph (hn _ (Nat.le_add_left _ _))) (hF _) (hF _)
  exact R.le_trans r (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k + invSucc k))
    (e2 := .add (.const 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))

end Calc

/-! ## The theta functions in this calculus -/

theorem hd1 (B : Nat) : ellHDr B ellTh1 ellTh1d := ⟨_, ellTh1_hasDeriv B⟩
theorem hd1d (B : Nat) : ellHDr B ellTh1d ellTh1dd := ⟨_, ellTh1d_hasDeriv B⟩
theorem hd3 (B : Nat) : ellHDr B ellTh3 ellTh3d := ⟨_, ellTh3_hasDeriv B⟩
theorem hd3d (B : Nat) : ellHDr B ellTh3d ellTh3dd := ⟨_, ellTh3d_hasDeriv B⟩

theorem tb1 (B : Nat) : ellTB B ellTh1 (ellDB 0 B) := fun _ hx => ellTh1_bd hx
theorem tb1d (B : Nat) : ellTB B ellTh1d (ellDB 1 B) := fun _ hx => ellTh1d_bd hx
theorem tb1dd (B : Nat) : ellTB B ellTh1dd (ellDB 2 B) := fun _ hx => ellTh1dd_bd hx
theorem tb3 (B : Nat) : ellTB B ellTh3 (ellDB 0 B) := fun _ hx => ellTh3_bd hx
theorem tb3d (B : Nat) : ellTB B ellTh3d (ellDB 1 B) := fun _ hx => ellTh3d_bd hx
theorem tb3dd (B : Nat) : ellTB B ellTh3dd (ellDB 2 B) := fun _ hx => ellTh3dd_bd hx

/-- The square rule `(FF)' = F'F + FF'` for `θ`. -/
theorem ellHDr_sq {F F' : Cx → Cx} {B M0 M1 : Nat} (hF : ellHDr B F F') (hB0 : ellTB B F M0) (hB1 : ellTB B F' M1) :
    ellHDr B (fun x => F x * F x) (fun x => F' x * F x + F x * F' x) :=
  ellHDr_mul hF hF hB0 hB1 hB0 hB1

/-! ## A4: `∂_a T1` -/

/-- **`∂_a T1`**: `θ₃(0)²(θ₁'(a+b)θ₁(a−b) + θ₁(a+b)θ₁'(a−b)) = (θ₁'θ₁ + θ₁θ₁')(a)θ₃(b)² − (θ₃'θ₃ + θ₃θ₃')(a)θ₁(b)²`. -/
theorem ell_dT1a (a b : Cx) :
    Eqv (ellTh3 (ofR (R.ofQ 0)) * ellTh3 (ofR (R.ofQ 0)) *
        (ellTh1d (a + b) * ellTh1 (a + -b) + ellTh1 (a + b) * ellTh1d (a + -b)))
      ((ellTh1d a * ellTh1 a + ellTh1 a * ellTh1d a) * (ellTh3 b * ellTh3 b) +
        -((ellTh3d a * ellTh3 a + ellTh3 a * ellTh3d a) * (ellTh1 b * ellTh1 b))) := by
  have hb : ∀ x, ImB (cxM a) x → ImB (cxM a + cxM b) (x + b) := fun x hx => imB_add hx (imB_cxM b)
  have hb' : ∀ x, ImB (cxM a) x → ImB (cxM a + cxM b) (x + -b) := fun x hx => imB_add hx (imB_neg (imB_cxM b))
  have P := ellHDr_trans ellTh1_congr (hd1 (cxM a + cxM b)) b hb
  have M := ellHDr_trans ellTh1_congr (hd1 (cxM a + cxM b)) (-b) hb'
  have L := ellHDr_cmul (ellTh3 (ofR (R.ofQ 0)) * ellTh3 (ofR (R.ofQ 0)))
    (ellHDr_mul P M (ellTB_trans (tb1 _) hb) (ellTB_trans (tb1d _) hb) (ellTB_trans (tb1 _) hb')
      (ellTB_trans (tb1d _) hb'))
  have R1 := ellHDr_mulc (ellTh3 b * ellTh3 b) (ellHDr_sq (hd1 (cxM a)) (tb1 _) (tb1d _))
  have R3 := ellHDr_neg (ellHDr_mulc (ellTh1 b * ellTh1 b) (ellHDr_sq (hd3 (cxM a)) (tb3 _) (tb3d _)))
  exact ell_unique L (ellHDr_add R1 R3) (fun x => ell_T1 x b) (imB_cxM a)

theorem ell_A4_alg1 (c0 M N u u' : Cx) :
    Eqv (c0 * (ofR (R.ofQ 2) * (u * u') * M + -(u * u * N)))
      (ofR (R.ofQ 2) * (u * u') * (c0 * M) + -(u * u * (c0 * N))) :=
  CE.eqv [c0, M, N, u, u'] (e1 := .mul (.var 0) (.add (.mul (.mul (.const 2) (.mul (.var 3) (.var 4))) (.var 1))
      (.neg (.mul (.mul (.var 3) (.var 3)) (.var 2)))))
    (e2 := .add (.mul (.mul (.const 2) (.mul (.var 3) (.var 4))) (.mul (.var 0) (.var 1)))
      (.neg (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 2))))) (fun v => by cering) (fun v => by cering)

theorem ell_A4_alg2 (u u' v v' s t : Cx) :
    Eqv (ofR (R.ofQ 2) * (u * u') * (u * u * (t * t) + -(v * v * (s * s))) +
        -(u * u * ((u' * u + u * u') * (t * t) + -((v' * v + v * v') * (s * s)))))
      (ofR (R.ofQ 2) * (s * s) * (u * (v * v' * u + -(v * v * u')))) :=
  CE.eqv [u, u', v, v', s, t]
    (e1 := .add (.mul (.mul (.const 2) (.mul (.var 0) (.var 1)))
        (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.var 5) (.var 5))) (.neg (.mul (.mul (.var 2) (.var 2)) (.mul (.var 4) (.var 4))))))
      (.neg (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.add (.mul (.var 1) (.var 0)) (.mul (.var 0) (.var 1))) (.mul (.var 5) (.var 5)))
        (.neg (.mul (.add (.mul (.var 3) (.var 2)) (.mul (.var 2) (.var 3))) (.mul (.var 4) (.var 4))))))))
    (e2 := .mul (.mul (.const 2) (.mul (.var 4) (.var 4))) (.mul (.var 0) (.add (.mul (.mul (.var 2) (.var 3)) (.var 0))
      (.neg (.mul (.mul (.var 2) (.var 2)) (.var 1)))))) (fun v => by cering) (fun v => by cering)

/-- **A4, the ζ-addition law multiplied out**:
`θ₃(0)²(2θ₁(a)θ₁'(a)·θ₁(a+b)θ₁(a−b) − θ₁(a)²(θ₁'(a+b)θ₁(a−b) + θ₁(a+b)θ₁'(a−b)))
  = 2θ₁(b)²·θ₁(a)(θ₃(a)θ₃'(a)θ₁(a) − θ₃(a)²θ₁'(a))`. -/
theorem ell_A4m (a b : Cx) :
    Eqv (ellTh3 (ofR (R.ofQ 0)) * ellTh3 (ofR (R.ofQ 0)) *
        (ofR (R.ofQ 2) * (ellTh1 a * ellTh1d a) * (ellTh1 (a + b) * ellTh1 (a + -b)) +
          -(ellTh1 a * ellTh1 a * (ellTh1d (a + b) * ellTh1 (a + -b) + ellTh1 (a + b) * ellTh1d (a + -b)))))
      (ofR (R.ofQ 2) * (ellTh1 b * ellTh1 b) *
        (ellTh1 a * (ellTh3 a * ellTh3d a * ellTh1 a + -(ellTh3 a * ellTh3 a * ellTh1d a)))) :=
  eqv_trans (ell_A4_alg1 _ _ _ _ _) (eqv_trans (add_respects (mul_respects (eqv_refl _) (ell_T1 a b))
    (neg_respects (mul_respects (eqv_refl _) (ell_dT1a a b)))) (ell_A4_alg2 _ _ _ _ _ _))

/-! ## A5: `∂_b² T1` at `b = 0` -/

/-- **`∂_b T1`**: `θ₃(0)²(θ₁'(a+b)θ₁(a−b) − θ₁(a+b)θ₁'(a−b)) = θ₁(a)²(θ₃'θ₃ + θ₃θ₃')(b) − θ₃(a)²(θ₁'θ₁ + θ₁θ₁')(b)`. -/
theorem ell_dT1b (a y : Cx) :
    Eqv (ellTh3 (ofR (R.ofQ 0)) * ellTh3 (ofR (R.ofQ 0)) *
        (ellTh1d (a + y) * ellTh1 (a + -y) + ellTh1 (a + y) * -ellTh1d (a + -y)))
      (ellTh1 a * ellTh1 a * (ellTh3d y * ellTh3 y + ellTh3 y * ellTh3d y) +
        -(ellTh3 a * ellTh3 a * (ellTh1d y * ellTh1 y + ellTh1 y * ellTh1d y))) := by
  have hp : ∀ x, ImB (cxM y) x → ImB (cxM a + cxM y) (a + x) := fun x hx => imB_add (imB_cxM a) hx
  have hm : ∀ x, ImB (cxM y) x → ImB (cxM a + cxM y) (a + -x) := fun x hx => imB_add (imB_cxM a) (imB_neg hx)
  have P := ellHDr_transL ellTh1_congr ellTh1d_congr (hd1 (cxM a + cxM y)) a hp
  have M := ellHDr_refl ellTh1_congr (hd1 (cxM a + cxM y)) a hm
  have L := ellHDr_cmul (ellTh3 (ofR (R.ofQ 0)) * ellTh3 (ofR (R.ofQ 0)))
    (ellHDr_mul P M (ellTB_transL (tb1 _) hp) (ellTB_transL (tb1d _) hp) (ellTB_refl (tb1 _) hm)
      (ellTB_neg (ellTB_refl (tb1d _) hm)))
  have R3 := ellHDr_cmul (ellTh1 a * ellTh1 a) (ellHDr_sq (hd3 (cxM y)) (tb3 _) (tb3d _))
  have R1 := ellHDr_neg (ellHDr_cmul (ellTh3 a * ellTh3 a) (ellHDr_sq (hd1 (cxM y)) (tb1 _) (tb1d _)))
  exact ell_unique L (ellHDr_add R3 R1) (fun x => ell_T1 a x) (imB_cxM y)

theorem ell_A5_algL (c0 U U1 U2 : Cx) :
    Eqv (c0 * ((U2 * U + U1 * -U1) + (U1 * -U1 + U * -(-U2))))
      (ofR (R.ofQ 2) * (c0 * (U * U2 + -(U1 * U1)))) :=
  CE.eqv [c0, U, U1, U2]
    (e1 := .mul (.var 0) (.add (.add (.mul (.var 3) (.var 1)) (.mul (.var 2) (.neg (.var 2))))
      (.add (.mul (.var 2) (.neg (.var 2))) (.mul (.var 1) (.neg (.neg (.var 3)))))))
    (e2 := .mul (.const 2) (.mul (.var 0) (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.var 2) (.var 2))))))
    (fun v => by cering) (fun v => by cering)

theorem ell_A5_algR (k1 k3 T3 T3d T3dd T1 T1d T1dd : Cx) :
    Eqv (k1 * ((T3dd * T3 + T3d * T3d) + (T3d * T3d + T3 * T3dd)) +
        -(k3 * ((T1dd * T1 + T1d * T1d) + (T1d * T1d + T1 * T1dd))))
      (ofR (R.ofQ 2) * (k1 * (T3 * T3dd) + -(k3 * (T1d * T1d))) +
        ofR (R.ofQ 2) * (k1 * (T3d * T3d) + -(k3 * (T1 * T1dd)))) :=
  CE.eqv [k1, k3, T3, T3d, T3dd, T1, T1d, T1dd]
    (e1 := .add (.mul (.var 0) (.add (.add (.mul (.var 4) (.var 2)) (.mul (.var 3) (.var 3)))
        (.add (.mul (.var 3) (.var 3)) (.mul (.var 2) (.var 4)))))
      (.neg (.mul (.var 1) (.add (.add (.mul (.var 7) (.var 5)) (.mul (.var 6) (.var 6)))
        (.add (.mul (.var 6) (.var 6)) (.mul (.var 5) (.var 7)))))))
    (e2 := .add (.mul (.const 2) (.add (.mul (.var 0) (.mul (.var 2) (.var 4))) (.neg (.mul (.var 1) (.mul (.var 6) (.var 6))))))
      (.mul (.const 2) (.add (.mul (.var 0) (.mul (.var 3) (.var 3))) (.neg (.mul (.var 1) (.mul (.var 5) (.var 7)))))))
    (fun v => by cering) (fun v => by cering)

theorem ell_A5_zero {k1 k3 T3d T1 T1dd : Cx} (h3 : Eqv T3d (ofR (R.ofQ 0))) (h1 : Eqv T1 (ofR (R.ofQ 0))) :
    Eqv (ofR (R.ofQ 2) * (k1 * (T3d * T3d) + -(k3 * (T1 * T1dd)))) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _) (mul_respects h3 h3))
    (neg_respects (mul_respects (eqv_refl _) (mul_respects h1 (eqv_refl _))))))
    (CE.eqv [k1, k3, T1dd] (e1 := .mul (.const 2) (.add (.mul (.var 0) (.mul (.const 0) (.const 0)))
      (.neg (.mul (.var 1) (.mul (.const 0) (.var 2)))))) (e2 := .const 0) (fun v => by cering) (fun v => by cering))

theorem ell_half {X Y : Cx} (h : Eqv (ofR (R.ofQ 2) * X) (ofR (R.ofQ 2) * Y + ofR (R.ofQ 0))) : Eqv X Y := by
  refine eqv_trans (CE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.mul (.const 2) (.var 0)))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (mul_respects (eqv_refl _) h) ?_)
  exact CE.eqv [Y] (e1 := .mul (.const (invSucc 1)) (.add (.mul (.const 2) (.var 0)) (.const 0))) (e2 := .var 0)
    (fun v => by cering) (fun v => by cering)

/-- **A5, the Wronskian** (`∂_b² T1` at `b = 0`):
`θ₃(0)²(θ₁(a)θ₁''(a) − θ₁'(a)²) = θ₁(a)²·θ₃(0)θ₃''(0) − θ₃(a)²·θ₁'(0)²`. -/
theorem ell_A5 (a : Cx) :
    Eqv (ellTh3 (ofR (R.ofQ 0)) * ellTh3 (ofR (R.ofQ 0)) * (ellTh1 a * ellTh1dd a + -(ellTh1d a * ellTh1d a)))
      (ellTh1 a * ellTh1 a * (ellTh3 (ofR (R.ofQ 0)) * ellTh3dd (ofR (R.ofQ 0))) +
        -(ellTh3 a * ellTh3 a * (ellTh1d (ofR (R.ofQ 0)) * ellTh1d (ofR (R.ofQ 0))))) := by
  have hp : ∀ x, ImB (cxM (ofR (R.ofQ 0))) x → ImB (cxM a + cxM (ofR (R.ofQ 0))) (a + x) :=
    fun x hx => imB_add (imB_cxM a) hx
  have hm : ∀ x, ImB (cxM (ofR (R.ofQ 0))) x → ImB (cxM a + cxM (ofR (R.ofQ 0))) (a + -x) :=
    fun x hx => imB_add (imB_cxM a) (imB_neg hx)
  -- the left side of `∂_b T1`, differentiated once more
  have A := ellHDr_transL ellTh1d_congr ellTh1dd_congr (hd1d (cxM a + cxM (ofR (R.ofQ 0)))) a hp
  have Bm := ellHDr_refl ellTh1_congr (hd1 (cxM a + cxM (ofR (R.ofQ 0)))) a hm
  have C := ellHDr_transL ellTh1_congr ellTh1d_congr (hd1 (cxM a + cxM (ofR (R.ofQ 0)))) a hp
  have E := ellHDr_neg (ellHDr_refl ellTh1d_congr (hd1d (cxM a + cxM (ofR (R.ofQ 0)))) a hm)
  have L1 := ellHDr_mul A Bm (ellTB_transL (tb1d _) hp) (ellTB_transL (tb1dd _) hp) (ellTB_refl (tb1 _) hm)
    (ellTB_neg (ellTB_refl (tb1d _) hm))
  have L2 := ellHDr_mul C E (ellTB_transL (tb1 _) hp) (ellTB_transL (tb1d _) hp)
    (ellTB_neg (ellTB_refl (tb1d _) hm)) (ellTB_neg (ellTB_neg (ellTB_refl (tb1dd _) hm)))
  have L := ellHDr_cmul (ellTh3 (ofR (R.ofQ 0)) * ellTh3 (ofR (R.ofQ 0))) (ellHDr_add L1 L2)
  -- the right side
  have R3a := ellHDr_mul (hd3d (cxM (ofR (R.ofQ 0)))) (hd3 _) (tb3d _) (tb3dd _) (tb3 _) (tb3d _)
  have R3b := ellHDr_mul (hd3 (cxM (ofR (R.ofQ 0)))) (hd3d _) (tb3 _) (tb3d _) (tb3d _) (tb3dd _)
  have R1a := ellHDr_mul (hd1d (cxM (ofR (R.ofQ 0)))) (hd1 _) (tb1d _) (tb1dd _) (tb1 _) (tb1d _)
  have R1b := ellHDr_mul (hd1 (cxM (ofR (R.ofQ 0)))) (hd1d _) (tb1 _) (tb1d _) (tb1d _) (tb1dd _)
  have Rr := ellHDr_add (ellHDr_cmul (ellTh1 a * ellTh1 a) (ellHDr_add R3a R3b))
    (ellHDr_neg (ellHDr_cmul (ellTh3 a * ellTh3 a) (ellHDr_add R1a R1b)))
  have U := ell_unique L Rr (fun x => ell_dT1b a x) (imB_cxM (ofR (R.ofQ 0)))
  -- evaluate at `0`
  have ea : Eqv (a + ofR (R.ofQ 0)) a := eqv_symm (add_zero' a)
  have eb : Eqv (a + -ofR (R.ofQ 0)) a := eqv_trans (add_respects (eqv_refl _) neg_zero_eqv) ea
  have eL : Eqv (ellTh3 (ofR (R.ofQ 0)) * ellTh3 (ofR (R.ofQ 0)) *
      ((ellTh1dd (a + ofR (R.ofQ 0)) * ellTh1 (a + -ofR (R.ofQ 0)) +
          ellTh1d (a + ofR (R.ofQ 0)) * -ellTh1d (a + -ofR (R.ofQ 0))) +
        (ellTh1d (a + ofR (R.ofQ 0)) * -ellTh1d (a + -ofR (R.ofQ 0)) +
          ellTh1 (a + ofR (R.ofQ 0)) * -(-ellTh1dd (a + -ofR (R.ofQ 0))))))
      (ofR (R.ofQ 2) * (ellTh3 (ofR (R.ofQ 0)) * ellTh3 (ofR (R.ofQ 0)) *
        (ellTh1 a * ellTh1dd a + -(ellTh1d a * ellTh1d a)))) :=
    eqv_trans (mul_respects (eqv_refl _) (add_respects
      (add_respects (mul_respects (ellTh1dd_congr ea) (ellTh1_congr eb))
        (mul_respects (ellTh1d_congr ea) (neg_respects (ellTh1d_congr eb))))
      (add_respects (mul_respects (ellTh1d_congr ea) (neg_respects (ellTh1d_congr eb)))
        (mul_respects (ellTh1_congr ea) (neg_respects (neg_respects (ellTh1dd_congr eb)))))))
      (ell_A5_algL _ _ _ _)
  have eR := eqv_trans (ell_A5_algR (ellTh1 a * ellTh1 a) (ellTh3 a * ellTh3 a) (ellTh3 (ofR (R.ofQ 0)))
    (ellTh3d (ofR (R.ofQ 0))) (ellTh3dd (ofR (R.ofQ 0))) (ellTh1 (ofR (R.ofQ 0))) (ellTh1d (ofR (R.ofQ 0)))
    (ellTh1dd (ofR (R.ofQ 0)))) (add_respects (eqv_refl _) (ell_A5_zero ellTh3d_zero ellTh1_zero))
  exact ell_half (eqv_trans (eqv_symm eL) (eqv_trans U eR))

end Cx

end TDLean.Constructive
