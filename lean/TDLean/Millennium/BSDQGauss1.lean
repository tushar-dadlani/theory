import TDLean.Millennium.BSDQCont
import TDLean.Constructive.CxDistLabel
import TDLean.Constructive.CxC1Cls
import TDLean.Constructive.CxBSDkFour

/-!
# Quartic twists, Gauss sums I: the finite Fourier transform of a unitary character of `(ℤ[i]/ℓ)ˣ`,
choice-free

For an odd prime `ℓ` and a function `λ : ℤ² → ℤ[i]` that behaves like a character of `(ℤ[i]/ℓ)ˣ`
extended by `0` (periodic mod `ℓ`, multiplicative for the Gaussian product, trivial on rational
integers prime to `ℓ`, unit-valued off `ℓ ∣ N α`, `0` on it) and that is "primitive" in the sense
that every `β` with `ℓ ∣ N β` admits a unit `γ ≡ 1` along `β̄` with `λ(γ) ≠ 1`, the transform

    λ̂(k, l) = Σ_{x,y<ℓ} λ(x, y) e(kx/ℓ) e(ly/ℓ)

is **`λ̂(β) = ℓ · λ(i) · λ(β)`** (`locGauss`). The proof is the classical one, written as finite
sum manipulations:

* for `ℓ ∤ N β`, substituting `α ↦ μα` with `μ = β N(β)⁻¹` (`μβ̄ ≡ 1`) gives `λ̂(β) = λ(β) τ`,
  `τ = λ̂(1, 0)` (a permutation of the box, `bsum_mul`);
* for `ℓ ∣ N β`, substituting `α ↦ γα` gives `λ̂(β) = λ(γ) λ̂(β)`, so `λ̂(β) = 0` (`fix_zero`);
* `τ = Σ_x e(x/ℓ) R(x)` with row sums `R(x) = R(1)` for `x ≢ 0` (a permutation of a row),
  `R(0) = (ℓ − 1) λ(i)` and `Σ_x R(x) = λ̂(0) = 0`, so `τ = ℓ λ(i)`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.QG

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false

/-! ## Gaussian integers as complex numbers -/

/-- `cering` that tolerates goals closed by the simplifier. -/
macro "cering2" : tactic =>
  `(tactic| (simp only [CE.ri, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl] <;> push_cast <;> ring))

/-- `x + iy ↦ x + iy ∈ Cx`. -/
def ofG (z : GaussianInt) : Cx := ofZ z.re + ofZ z.im * I

theorem ofZ_sub' (a b : ℤ) : Eqv (ofZ (a + -b)) (ofZ a + -ofZ b) :=
  eqv_trans (eqv_symm (ofZ_add a (-b))) (add_respects (eqv_refl _) (ofZ_negE b))

theorem ofG_mul (z w : GaussianInt) : Eqv (ofG (z * w)) (ofG z * ofG w) := by
  have e1 : (z * w).re = z.re * w.re + -(z.im * w.im) := by
    rw [Zsqrtd.re_mul]; ring
  have e2 : (z * w).im = z.re * w.im + z.im * w.re := by
    rw [Zsqrtd.im_mul]
  unfold ofG
  rw [e1, e2]
  refine eqv_trans (add_respects (eqv_trans (ofZ_sub' _ _) (add_respects (ofZ_mul _ _)
    (neg_respects (ofZ_mul _ _)))) (mul_respects (eqv_trans (eqv_symm (ofZ_add _ _))
      (add_respects (ofZ_mul _ _) (ofZ_mul _ _))) (eqv_refl _))) ?_
  exact CE.eqv [ofZ z.re, ofZ z.im, ofZ w.re, ofZ w.im]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) .ci))
    (e2 := .mul (.add (.var 0) (.mul (.var 1) .ci)) (.add (.var 2) (.mul (.var 3) .ci)))
    (fun v => by cering2) (fun v => by cering2)

theorem ofG_add (z w : GaussianInt) : Eqv (ofG (z + w)) (ofG z + ofG w) := by
  unfold ofG
  rw [Zsqrtd.re_add, Zsqrtd.im_add]
  refine eqv_trans (add_respects (eqv_symm (ofZ_add _ _)) (mul_respects (eqv_symm (ofZ_add _ _))
    (eqv_refl _))) ?_
  exact CE.eqv [ofZ z.re, ofZ z.im, ofZ w.re, ofZ w.im]
    (e1 := .add (.add (.var 0) (.var 2)) (.mul (.add (.var 1) (.var 3)) .ci))
    (e2 := .add (.add (.var 0) (.mul (.var 1) .ci)) (.add (.var 2) (.mul (.var 3) .ci)))
    (fun v => by cering2) (fun v => by cering2)

theorem ofG_zero : Eqv (ofG 0) (ofR (R.ofQ 0)) :=
  CE.eqv [] (e1 := .add (.const (ofInt 0)) (.mul (.const (ofInt 0)) .ci)) (e2 := .const 0)
    (fun v => by cering2) (fun v => by cering2)

theorem ofG_one : Eqv (ofG 1) (ofR (R.ofQ 1)) :=
  CE.eqv [] (e1 := .add (.const (ofInt 1)) (.mul (.const (ofInt 0)) .ci)) (e2 := .const 1)
    (fun v => by cering2) (fun v => by cering2)

theorem ofG_eq {z w : GaussianInt} (h : z = w) : Eqv (ofG z) (ofG w) := by rw [h]; exact eqv_refl _

/-- A unit `u ≠ 1` fixes only `0`: `u X ≈ X ⇒ X ≈ 0`. -/
theorem fix_zero {c : ℕ} (hc : c < 4) (h1 : c ≠ 0) {X : Cx} (h : Eqv (ofG (iU17 c) * X) X) :
    Eqv X (ofR (R.ofQ 0)) := by
  match c, hc, h1 with
  | 1, _, _ =>
    refine eqv_trans (CE.eqv [X] (e1 := .var 0) (e2 := .mul (.add (.const (-(invSucc 1))) (.mul (.const (-(invSucc 1))) .ci)) (.add (.mul (.add (.const (ofInt 0)) (.mul (.const (ofInt 1)) .ci)) (.var 0)) (.neg (.var 0))))
      (fun v => by cering2) (fun v => by cering2)) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (add_respects h (eqv_refl _))) ?_
    exact CE.eqv [X] (e1 := .mul (.add (.const (-(invSucc 1))) (.mul (.const (-(invSucc 1))) .ci)) (.add (.var 0) (.neg (.var 0)))) (e2 := .const 0)
      (fun v => by cering2) (fun v => by cering2)
  | 2, _, _ =>
    refine eqv_trans (CE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (-(invSucc 1))) (.add (.mul (.add (.const (ofInt (-1))) (.mul (.const (ofInt 0)) .ci)) (.var 0)) (.neg (.var 0))))
      (fun v => by cering2) (fun v => by cering2)) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (add_respects h (eqv_refl _))) ?_
    exact CE.eqv [X] (e1 := .mul (.const (-(invSucc 1))) (.add (.var 0) (.neg (.var 0)))) (e2 := .const 0)
      (fun v => by cering2) (fun v => by cering2)
  | 3, _, _ =>
    refine eqv_trans (CE.eqv [X] (e1 := .var 0) (e2 := .mul (.add (.const (-(invSucc 1))) (.mul (.const (invSucc 1)) .ci)) (.add (.mul (.add (.const (ofInt 0)) (.mul (.const (ofInt (-1))) .ci)) (.var 0)) (.neg (.var 0))))
      (fun v => by cering2) (fun v => by cering2)) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (add_respects h (eqv_refl _))) ?_
    exact CE.eqv [X] (e1 := .mul (.add (.const (-(invSucc 1))) (.mul (.const (invSucc 1)) .ci)) (.add (.var 0) (.neg (.var 0)))) (e2 := .const 0)
      (fun v => by cering2) (fun v => by cering2)

/-- Cancelling a positive integer: `(P'+1) X ≈ 0 ⇒ X ≈ 0`. -/
theorem nat_cancel (P' : ℕ) {X : Cx} (h : Eqv (ofZ ((P' + 1 : ℕ) : ℤ) * X) (ofR (R.ofQ 0))) :
    Eqv X (ofR (R.ofQ 0)) := by
  have hq : Q.Eqv (invSucc P' * ofInt ((P' + 1 : ℕ) : ℤ)) 1 := by
    show (1 * ((P' + 1 : ℕ) : ℤ)) * 1 = 1 * (((P' + 1) * 1 : ℕ) : ℤ)
    push_cast; ring
  have e : Eqv (ofR (R.ofQ (invSucc P')) * ofZ ((P' + 1 : ℕ) : ℤ)) (ofR (R.ofQ 1)) :=
    eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv hq)))
  refine eqv_trans (eqv_symm (one_mul_eqv' X)) (eqv_trans (mul_respects (eqv_symm e) (eqv_refl _)) ?_)
  refine eqv_trans (Cx.mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) h) (mul_zero_eqv _))

/-! ## Box sums and permutations of the box -/

/-- `Σ_{x,y<M} F(x, y)`. -/
def bsum (M : ℕ) (F : ℕ → ℕ → Cx) : Cx := esum (fun x => esum (fun y => F x y) M) M

theorem bsum_respects {M : ℕ} {F G : ℕ → ℕ → Cx} (h : ∀ x, x < M → ∀ y, y < M → Eqv (F x y) (G x y)) :
    Eqv (bsum M F) (bsum M G) :=
  esum_respects' fun x hx => esum_respects' fun y hy => h x hx y hy

/-- **A permutation of the box** `[0, M)²` with an inverse permutes `bsum`. -/
theorem bsum_perm (M : ℕ) (F : ℕ → ℕ → Cx) (s1 s2 t1 t2 : ℕ → ℕ → ℕ)
    (hs : ∀ x y, x < M → y < M → s1 x y < M ∧ s2 x y < M)
    (ht : ∀ x y, x < M → y < M → t1 x y < M ∧ t2 x y < M)
    (hts : ∀ x y, x < M → y < M → t1 (s1 x y) (s2 x y) = x ∧ t2 (s1 x y) (s2 x y) = y)
    (hst : ∀ x y, x < M → y < M → s1 (t1 x y) (t2 x y) = x ∧ s2 (t1 x y) (t2 x y) = y) :
    Eqv (bsum M (fun x y => F (s1 x y) (s2 x y))) (bsum M F) := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; exact eqv_refl _
  unfold bsum
  refine eqv_trans (esum_flat _ M M) (eqv_trans ?_ (eqv_symm (esum_flat _ M M)))
  have hdm : ∀ j, j < M * M → j / M < M ∧ j % M < M := fun j hj =>
    ⟨by rcases Nat.lt_or_ge (j / M) M with h | h
        · exact h
        · exfalso; have h1 := Nat.mul_le_mul_left M h; have h2 := Nat.div_add_mod j M; omega,
      Nat.mod_lt _ hM⟩
  have hdec : ∀ a b, a < M → b < M → (M * a + b) / M = a ∧ (M * a + b) % M = b := fun a b _ hb => by
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hb, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have hlt : ∀ a b, a < M → b < M → M * a + b < M * M := fun a b ha hb => by
    have : M * a + b < M * a + M := by omega
    have h2 : M * a + M = M * (a + 1) := by ring
    have h3 : M * (a + 1) ≤ M * M := Nat.mul_le_mul_left _ ha
    omega
  let σ : ℕ → ℕ := fun j => M * s1 (j / M) (j % M) + s2 (j / M) (j % M)
  have e1 : ∀ j, j < M * M → Eqv (F (s1 (j / M) (j % M)) (s2 (j / M) (j % M)))
      ((fun j => F (j / M) (j % M)) (σ j)) := fun j hj => by
    obtain ⟨h1, h2⟩ := hdm j hj
    obtain ⟨k1, k2⟩ := hs _ _ h1 h2
    obtain ⟨d1, d2⟩ := hdec _ _ k1 k2
    show Eqv _ (F ((M * s1 (j / M) (j % M) + s2 (j / M) (j % M)) / M)
      ((M * s1 (j / M) (j % M) + s2 (j / M) (j % M)) % M))
    rw [d1, d2]; exact eqv_refl _
  refine eqv_trans (esum_respects' e1) (esum_perm (fun j => F (j / M) (j % M)) σ (M * M) ?_ ?_ ?_)
  · intro c hc
    obtain ⟨h1, h2⟩ := hdm c hc
    obtain ⟨k1, k2⟩ := hs _ _ h1 h2
    exact hlt _ _ k1 k2
  · intro x hx
    obtain ⟨h1, h2⟩ := hdm x hx
    obtain ⟨k1, k2⟩ := ht _ _ h1 h2
    refine ⟨M * t1 (x / M) (x % M) + t2 (x / M) (x % M), hlt _ _ k1 k2, ?_⟩
    obtain ⟨d1, d2⟩ := hdec _ _ k1 k2
    show M * s1 ((M * t1 (x / M) (x % M) + t2 (x / M) (x % M)) / M)
      ((M * t1 (x / M) (x % M) + t2 (x / M) (x % M)) % M) +
      s2 ((M * t1 (x / M) (x % M) + t2 (x / M) (x % M)) / M)
      ((M * t1 (x / M) (x % M) + t2 (x / M) (x % M)) % M) = x
    rw [d1, d2, (hst _ _ h1 h2).1, (hst _ _ h1 h2).2]
    exact (Nat.div_add_mod x M)
  · intro c c' hc hc' he
    obtain ⟨h1, h2⟩ := hdm c hc
    obtain ⟨h1', h2'⟩ := hdm c' hc'
    obtain ⟨k1, k2⟩ := hs _ _ h1 h2
    obtain ⟨k1', k2'⟩ := hs _ _ h1' h2'
    have hd := hdec _ _ k1 k2
    have hd' := hdec _ _ k1' k2'
    have he1 : s1 (c / M) (c % M) = s1 (c' / M) (c' % M) := by
      have := congrArg (· / M) he; simp only [σ] at this; rw [hd.1, hd'.1] at this; exact this
    have he2 : s2 (c / M) (c % M) = s2 (c' / M) (c' % M) := by
      have := congrArg (· % M) he; simp only [σ] at this; rw [hd.2, hd'.2] at this; exact this
    have a1 := hts _ _ h1 h2
    have a2 := hts _ _ h1' h2'
    rw [he1, he2] at a1
    have q1 : c / M = c' / M := a1.1.symm.trans a2.1
    have q2 : c % M = c' % M := a1.2.symm.trans a2.2
    rw [← Nat.div_add_mod c M, ← Nat.div_add_mod c' M, q1, q2]

/-! ## Residues -/

theorem md_eq {M : ℕ} {a : ℤ} {x : ℕ} (hx : x < M) (h : (M : ℤ) ∣ a - x) : mdP M a = x := by
  have hM : 0 < M := by omega
  have e : a % (M : ℤ) = (x : ℤ) := by
    obtain ⟨c, hc⟩ := h
    rw [show a = (x : ℤ) + (M : ℤ) * c by linear_combination hc, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  unfold mdP; rw [e]; rfl

theorem md_dvd {M : ℕ} (hM : 0 < M) (a : ℤ) : (M : ℤ) ∣ ((mdP M a : ℕ) : ℤ) - a := by
  rw [mdP_cast hM]
  exact ⟨-(a / (M : ℤ)), by have := Int.emod_add_mul_ediv a (M : ℤ); linear_combination this⟩

theorem md_lt {M : ℕ} (hM : 0 < M) (a : ℤ) : mdP M a < M := mdP_lt hM a

/-- Gaussian multiplication by `(g1, g2)` on residues mod `M`. -/
abbrev gm1 (M : ℕ) (g1 g2 : ℤ) (x y : ℕ) : ℕ := mdP M (g1 * x - g2 * y)
abbrev gm2 (M : ℕ) (g1 g2 : ℤ) (x y : ℕ) : ℕ := mdP M (g1 * y + g2 * x)

/-- **Multiplication by a unit mod `M` permutes the box**: `Σ F(γα) = Σ F(α)` when `γγ' ≡ 1`. -/
theorem bsum_mul {M : ℕ} (hM : 0 < M) (F : ℕ → ℕ → Cx) {g1 g2 h1 h2 : ℤ}
    (e1 : (M : ℤ) ∣ g1 * h1 - g2 * h2 - 1) (e2 : (M : ℤ) ∣ g1 * h2 + g2 * h1) :
    Eqv (bsum M (fun x y => F (gm1 M g1 g2 x y) (gm2 M g1 g2 x y))) (bsum M F) := by
  have key : ∀ (a1 a2 b1 b2 : ℤ), (M : ℤ) ∣ a1 * b1 - a2 * b2 - 1 → (M : ℤ) ∣ a1 * b2 + a2 * b1 →
      ∀ x y, x < M → y < M → gm1 M a1 a2 (gm1 M b1 b2 x y) (gm2 M b1 b2 x y) = x ∧
        gm2 M a1 a2 (gm1 M b1 b2 x y) (gm2 M b1 b2 x y) = y := by
    intro a1 a2 b1 b2 f1 f2 x y hx hy
    obtain ⟨u, hu⟩ := md_dvd hM (b1 * x - b2 * y)
    obtain ⟨v, hv⟩ := md_dvd hM (b1 * y + b2 * x)
    obtain ⟨c1, hc1⟩ := f1
    obtain ⟨c2, hc2⟩ := f2
    constructor
    · refine md_eq hx ⟨a1 * u - a2 * v + c1 * x - c2 * y, ?_⟩
      rw [show ((mdP M (b1 * x - b2 * y) : ℕ) : ℤ) = b1 * x - b2 * y + M * u by linear_combination hu,
        show ((mdP M (b1 * y + b2 * x) : ℕ) : ℤ) = b1 * y + b2 * x + M * v by linear_combination hv]
      linear_combination (x : ℤ) * hc1 - (y : ℤ) * hc2
    · refine md_eq hy ⟨a1 * v + a2 * u + c1 * y + c2 * x, ?_⟩
      rw [show ((mdP M (b1 * x - b2 * y) : ℕ) : ℤ) = b1 * x - b2 * y + M * u by linear_combination hu,
        show ((mdP M (b1 * y + b2 * x) : ℕ) : ℤ) = b1 * y + b2 * x + M * v by linear_combination hv]
      linear_combination (y : ℤ) * hc1 + (x : ℤ) * hc2
  refine bsum_perm M F (gm1 M g1 g2) (gm2 M g1 g2) (gm1 M h1 h2) (gm2 M h1 h2)
    (fun x y _ _ => ⟨md_lt hM _, md_lt hM _⟩) (fun x y _ _ => ⟨md_lt hM _, md_lt hM _⟩)
    (key h1 h2 g1 g2 (by obtain ⟨c, hc⟩ := e1; exact ⟨c, by linear_combination hc⟩)
      (by obtain ⟨c, hc⟩ := e2; exact ⟨c, by linear_combination hc⟩))
    (key g1 g2 h1 h2 e1 e2)

/-- **Multiplication by a unit mod `M` permutes a row**. -/
theorem esum_mulM {M : ℕ} (hM : 0 < M) (F : ℕ → Cx) {g h : ℤ} (e : (M : ℤ) ∣ g * h - 1) :
    Eqv (esum (fun y => F (mdP M (g * y))) M) (esum F M) := by
  refine esum_perm F (fun y => mdP M (g * y)) M (fun _ _ => md_lt hM _) ?_ ?_
  · intro x hx
    refine ⟨mdP M (h * x), md_lt hM _, md_eq hx ?_⟩
    obtain ⟨u, hu⟩ := md_dvd hM (h * x)
    obtain ⟨c, hc⟩ := e
    exact ⟨g * u + c * x, by linear_combination g * hu + (x : ℤ) * hc⟩
  · intro c c' hc hc' he
    have h1 : mdP M (h * (mdP M (g * c) : ℕ)) = c := md_eq hc (by
      obtain ⟨u, hu⟩ := md_dvd hM (g * c)
      obtain ⟨d, hd⟩ := e
      exact ⟨h * u + d * c, by linear_combination h * hu + (c : ℤ) * hd⟩)
    have h2 : mdP M (h * (mdP M (g * c') : ℕ)) = c' := md_eq hc' (by
      obtain ⟨u, hu⟩ := md_dvd hM (g * c')
      obtain ⟨d, hd⟩ := e
      exact ⟨h * u + d * c', by linear_combination h * hu + (c' : ℤ) * hd⟩)
    dsimp only at he
    rw [← h1, ← h2, he]

/-! ## Small algebra -/

theorem esum_constZ (c : Cx) : ∀ n : ℕ, Eqv (esum (fun _ => c) n) (ofZ (n : ℤ) * c)
  | 0 => eqv_trans (eqv_symm (zero_mul_eqv c)) (mul_respects ofZ_zero (eqv_refl _))
  | n + 1 => by
    refine eqv_trans (add_respects (esum_constZ c n) (eqv_refl _)) ?_
    refine eqv_trans ?_ (mul_respects (eqv_trans (ofZ_add _ _) (by push_cast; exact eqv_refl _)) (eqv_refl _))
    exact CE.eqv [ofZ (n : ℤ), c] (e1 := .add (.mul (.var 0) (.var 1)) (.var 1))
      (e2 := .mul (.add (.var 0) (.const (ofInt 1))) (.var 1)) (fun v => by cering2) (fun v => by cering2)

theorem bsum_smul (M : ℕ) (c : Cx) (F : ℕ → ℕ → Cx) :
    Eqv (bsum M (fun x y => c * F x y)) (c * bsum M F) := by
  unfold bsum
  refine eqv_symm (eqv_trans (mul_esum' _ _ _) (esum_respects' fun x _ => mul_esum' _ _ _))

/-- Equal phases: `e(a/ℓ) e(b/ℓ) = e(a'/ℓ) e(b'/ℓ)` when `a + b ≡ a' + b' (mod ℓ)`. -/
theorem eQ_pair {P a b a' b' : ℕ} (h : ((P : ℤ) + 1) ∣ ((a : ℤ) + b) - ((a' : ℤ) + b')) :
    Eqv (eQ P a * eQ P b) (eQ P a' * eQ P b') := by
  refine eqv_trans (eQ_mul41 P a b) (eqv_trans (eQ_mod P _) (eqv_symm (eqv_trans (eQ_mul41 P a' b')
    (eqv_trans (eQ_mod P _) ?_))))
  rw [natmod_of_dvd (P := P) (a := a' + b') (b := a + b) (by
    obtain ⟨c, hc⟩ := h; exact ⟨-c, by push_cast; linear_combination -hc⟩)]
  exact eqv_refl _

theorem tau_alg (P' : ℕ) {L R0 R1 τ : Cx} (h0 : Eqv R0 (ofZ ((P' + 1 : ℕ) : ℤ) * L))
    (hS : Eqv (R0 + ofZ ((P' + 1 : ℕ) : ℤ) * R1) (ofR (R.ofQ 0))) (hτ : Eqv τ (R0 + -R1)) :
    Eqv τ (ofZ ((P' + 2 : ℕ) : ℤ) * L) := by
  have h1 : Eqv (ofZ ((P' + 1 : ℕ) : ℤ) * (L + R1)) (ofR (R.ofQ 0)) := by
    refine eqv_trans ?_ hS
    refine eqv_trans ?_ (add_respects (eqv_symm h0) (eqv_refl _))
    exact CE.eqv [ofZ ((P' + 1 : ℕ) : ℤ), L, R1] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (fun v => by cering2)
      (fun v => by cering2)
  have h2 := nat_cancel P' h1
  refine eqv_trans hτ (eqv_trans (add_respects h0 (eqv_refl _)) ?_)
  have e : Eqv (ofZ ((P' + 2 : ℕ) : ℤ)) (ofZ ((P' + 1 : ℕ) : ℤ) + ofZ 1) :=
    eqv_trans (by push_cast; exact eqv_refl _) (eqv_symm (ofZ_add _ _))
  refine eqv_trans ?_ (mul_respects (eqv_symm e) (eqv_refl _))
  refine eqv_trans (CE.eqv [ofZ ((P' + 1 : ℕ) : ℤ), L, R1] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 2)))
    (e2 := .add (.add (.mul (.var 0) (.var 1)) (.var 1)) (.neg (.add (.var 1) (.var 2))))
    (fun v => by cering2) (fun v => by cering2)) ?_
  have hz : Eqv (-(L + R1)) (ofR (R.ofQ 0)) := eqv_trans (neg_respects h2)
    (CE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) (fun v => by cering2) (fun v => by cering2))
  refine eqv_trans (add_respects (eqv_refl _) hz) ?_
  · exact CE.eqv [ofZ ((P' + 1 : ℕ) : ℤ), L] (e1 := .add (.add (.mul (.var 0) (.var 1)) (.var 1)) (.const 0))
      (e2 := .mul (.add (.var 0) (.const (ofInt 1))) (.var 1)) (fun v => by cering2) (fun v => by cering2)

/-! ## The finite Fourier transform of a character mod `ℓ` -/

/-- `λ̂(k, l) = Σ_{x,y<P+1} λ(x, y) e(kx/(P+1)) e(ly/(P+1))`. -/
def dftG (P : ℕ) (lam : ℤ → ℤ → GaussianInt) (k l : ℕ) : Cx :=
  bsum (P + 1) (fun x y => ofG (lam x y) * (eQ P (k * x) * eQ P (l * y)))

/-- The hypotheses on a character `λ` of `(ℤ[i]/ℓ)ˣ` extended by zero. -/
structure LocChar (l : ℕ) (lam : ℤ → ℤ → GaussianInt) : Prop where
  cong : ∀ x y x' y' : ℤ, (l : ℤ) ∣ x - x' → (l : ℤ) ∣ y - y' → lam x y = lam x' y'
  mul : ∀ x y u v : ℤ, lam (x * u - y * v) (x * v + y * u) = lam x y * lam u v
  rat : ∀ k : ℤ, ¬ (l : ℤ) ∣ k → lam k 0 = 1
  zero : ∀ x y : ℤ, (l : ℤ) ∣ x ^ 2 + y ^ 2 → lam x y = 0
  unit : ∀ x y : ℤ, ¬ (l : ℤ) ∣ x ^ 2 + y ^ 2 → ∃ c, c < 4 ∧ lam x y = iU17 c
  wit : ∀ k m : ℤ, (l : ℤ) ∣ k ^ 2 + m ^ 2 → ∃ g1 g2 : ℤ, ¬ (l : ℤ) ∣ g1 ^ 2 + g2 ^ 2 ∧ lam g1 g2 ≠ 1 ∧
    (l : ℤ) ∣ (g1 - 1) * k + g2 * m ∧ (l : ℤ) ∣ (g1 - 1) * m - g2 * k

theorem dvd_one_false {n : ℕ} (_h3 : 3 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < n) : ¬ (n : ℤ) ∣ (k : ℤ) := by
  intro h
  have := Int.le_of_dvd (by omega) h
  omega

section Loc

variable {P : ℕ} (hp : IsPrime (P + 1)) (h3 : 3 ≤ P + 1) {lam : ℤ → ℤ → GaussianInt}
  (H : LocChar (P + 1) lam)
include hp h3 H

theorem inv_of {g1 g2 : ℤ} (hg : ¬ ((P + 1 : ℕ) : ℤ) ∣ g1 ^ 2 + g2 ^ 2) :
    ∃ h1 h2 : ℤ, ((P + 1 : ℕ) : ℤ) ∣ g1 * h1 - g2 * h2 - 1 ∧ ((P + 1 : ℕ) : ℤ) ∣ g1 * h2 + g2 * h1 := by
  have hl0 : 0 < P + 1 := by omega
  have hn : ¬ ((P + 1 : ℕ) : ℤ) ∣ ((mdP (P + 1) (g1 ^ 2 + g2 ^ 2) : ℕ) : ℤ) := fun h => hg (by
    obtain ⟨u, hu⟩ := md_dvd hl0 (g1 ^ 2 + g2 ^ 2)
    obtain ⟨c, hc⟩ := h
    exact ⟨c - u, by linear_combination hc - hu⟩)
  obtain ⟨t, ht⟩ := invp_mul hp _ hn
  obtain ⟨u, hu⟩ := md_dvd hl0 (g1 ^ 2 + g2 ^ 2)
  refine ⟨g1 * (invp (P + 1) (mdP (P + 1) (g1 ^ 2 + g2 ^ 2)) : ℤ),
    -(g2 * (invp (P + 1) (mdP (P + 1) (g1 ^ 2 + g2 ^ 2)) : ℤ)),
    ⟨t - u * (invp (P + 1) (mdP (P + 1) (g1 ^ 2 + g2 ^ 2)) : ℤ), ?_⟩, ⟨0, by ring⟩⟩
  linear_combination ht - (invp (P + 1) (mdP (P + 1) (g1 ^ 2 + g2 ^ 2)) : ℤ) * hu

/-- A substitution `α ↦ γα` in `λ̂`: the phase of `γα` against `β` is that of `α` against `β'`. -/
theorem dft_sub {k l : ℕ} {g1 g2 : ℤ} (hg : ¬ ((P + 1 : ℕ) : ℤ) ∣ g1 ^ 2 + g2 ^ 2) {k' l' : ℕ}
    (e1 : ((P + 1 : ℕ) : ℤ) ∣ (k : ℤ) * g1 + l * g2 - k') (e2 : ((P + 1 : ℕ) : ℤ) ∣ (l : ℤ) * g1 - k * g2 - l') :
    Eqv (dftG P lam k l) (ofG (lam g1 g2) * dftG P lam k' l') := by
  have hl0 : 0 < P + 1 := by omega
  obtain ⟨h1, h2, f1, f2⟩ := inv_of hp h3 H hg
  refine eqv_trans (eqv_symm (bsum_mul hl0 _ f1 f2)) (eqv_trans ?_ (bsum_smul _ _ _))
  refine bsum_respects fun x _ y _ => ?_
  obtain ⟨u, hu⟩ := md_dvd hl0 (g1 * x - g2 * y)
  obtain ⟨v, hv⟩ := md_dvd hl0 (g1 * y + g2 * x)
  have hlam : lam (gm1 (P + 1) g1 g2 x y) (gm2 (P + 1) g1 g2 x y) = lam g1 g2 * lam x y := by
    rw [H.cong _ _ (g1 * x - g2 * y) (g1 * y + g2 * x) ⟨u, by linear_combination hu⟩
      ⟨v, by linear_combination hv⟩]
    exact H.mul g1 g2 x y
  rw [hlam]
  refine eqv_trans (mul_respects (ofG_mul _ _) (eQ_pair ?_)) (Cx.mul_assoc _ _ _)
  obtain ⟨c1, hc1⟩ := e1
  obtain ⟨c2, hc2⟩ := e2
  refine ⟨k * u + l * v + c1 * x + c2 * y, ?_⟩
  have q1 : ((mdP (P + 1) (g1 * x - g2 * y) : ℕ) : ℤ) = g1 * x - g2 * y + ((P + 1 : ℕ) : ℤ) * u := by
    linear_combination hu
  have q2 : ((mdP (P + 1) (g1 * y + g2 * x) : ℕ) : ℤ) = g1 * y + g2 * x + ((P + 1 : ℕ) : ℤ) * v := by
    linear_combination hv
  push_cast at q1 q2 hc1 hc2 ⊢
  rw [q1, q2]
  linear_combination (x : ℤ) * hc1 + (y : ℤ) * hc2

/-- `λ̂(β) = 0` when `ℓ ∣ N β`. -/
theorem dft_bad {k l : ℕ} (hb : ((P + 1 : ℕ) : ℤ) ∣ (k : ℤ) ^ 2 + (l : ℤ) ^ 2) :
    Eqv (dftG P lam k l) (ofR (R.ofQ 0)) := by
  obtain ⟨g1, g2, hg, hne, d1, d2⟩ := H.wit k l hb
  have hs := dft_sub hp h3 H (k := k) (l := l) hg (k' := k) (l' := l)
    (by obtain ⟨c, hc⟩ := d1; exact ⟨c, by linear_combination hc⟩)
    (by obtain ⟨c, hc⟩ := d2; exact ⟨c, by linear_combination hc⟩)
  obtain ⟨c, hc4, hcv⟩ := H.unit g1 g2 hg
  rw [hcv] at hs hne
  have hc0 : c ≠ 0 := by rintro rfl; exact hne rfl
  exact fix_zero hc4 hc0 (eqv_symm hs)

/-- `λ̂(β) = λ(β) τ` when `ℓ ∤ N β`, `τ = λ̂(1, 0)`. -/
theorem dft_good {k l : ℕ} (hb : ¬ ((P + 1 : ℕ) : ℤ) ∣ (k : ℤ) ^ 2 + (l : ℤ) ^ 2) :
    Eqv (dftG P lam k l) (ofG (lam k l) * dftG P lam 1 0) := by
  have hn : ¬ ((P + 1 : ℕ) : ℤ) ∣ ((k * k + l * l : ℕ) : ℤ) := by
    intro h; apply hb; obtain ⟨c, hc⟩ := h; exact ⟨c, by push_cast at hc ⊢; linear_combination hc⟩
  obtain ⟨t, ht⟩ := invp_mul hp _ hn
  have hm : ¬ ((P + 1 : ℕ) : ℤ) ∣ (invp (P + 1) (k * k + l * l) : ℤ) := fun h => by
    have h1 : ((P + 1 : ℕ) : ℤ) ∣ 1 := by
      obtain ⟨c, hc⟩ := h
      exact ⟨((k * k + l * l : ℕ) : ℤ) * c - t, by rw [hc] at ht; linear_combination -ht⟩
    have := Int.le_of_dvd (by decide) h1
    omega
  have hg : ¬ ((P + 1 : ℕ) : ℤ) ∣ ((k : ℤ) * (invp (P + 1) (k * k + l * l) : ℤ)) ^ 2 +
      ((l : ℤ) * (invp (P + 1) (k * k + l * l) : ℤ)) ^ 2 := fun h => by
    rcases zdvd_mul hp _ _ (show ((P + 1 : ℕ) : ℤ) ∣ ((k : ℤ) ^ 2 + (l : ℤ) ^ 2) *
        ((invp (P + 1) (k * k + l * l) : ℤ) * (invp (P + 1) (k * k + l * l) : ℤ)) by
      obtain ⟨c, hc⟩ := h; exact ⟨c, by linear_combination hc⟩) with h' | h'
    · exact hb h'
    · rcases zdvd_mul hp _ _ h' with h'' | h'' <;> exact hm h''
  have hs := dft_sub hp h3 H (k := k) (l := l) hg (k' := 1) (l' := 0)
    ⟨t, by push_cast at ht ⊢; linear_combination ht⟩ ⟨0, by ring⟩
  refine eqv_trans hs (mul_respects (ofG_eq ?_) (eqv_refl _))
  rw [show (k : ℤ) * (invp (P + 1) (k * k + l * l) : ℤ) =
      (invp (P + 1) (k * k + l * l) : ℤ) * k - 0 * l by ring,
    show (l : ℤ) * (invp (P + 1) (k * k + l * l) : ℤ) =
      (invp (P + 1) (k * k + l * l) : ℤ) * l + 0 * k by ring, H.mul,
    H.rat _ hm, one_mul]

/-- The row sums `R(x) = Σ_y λ(x, y)`. -/
abbrev rowS (P : ℕ) (lam : ℤ → ℤ → GaussianInt) (x : ℕ) : Cx := esum (fun y => ofG (lam x y)) (P + 1)

theorem row_eq {x : ℕ} (hx1 : 1 ≤ x) (hx : x < P + 1) : Eqv (rowS P lam x) (rowS P lam 1) := by
  have hl0 : 0 < P + 1 := by omega
  have hnx : ¬ ((P + 1 : ℕ) : ℤ) ∣ (x : ℤ) := dvd_one_false h3 hx1 hx
  obtain ⟨t, ht⟩ := invp_mul hp x hnx
  refine eqv_symm (eqv_trans (esum_respects' fun y _ => ?_) (esum_mulM hl0 (fun y => ofG (lam x y))
    (g := x) (h := invp (P + 1) x) ⟨t, ht⟩))
  obtain ⟨u, hu⟩ := md_dvd hl0 ((x : ℤ) * y)
  refine ofG_eq ?_
  show lam 1 y = lam x (mdP (P + 1) ((x : ℤ) * y))
  rw [H.cong x (mdP (P + 1) ((x : ℤ) * y)) ((x : ℤ) * 1 - 0 * y) ((x : ℤ) * y + 0 * 1) ⟨0, by ring⟩
    ⟨u, by linear_combination hu⟩, H.mul, H.rat x hnx, one_mul]

theorem row_zero : Eqv (rowS P lam 0) (ofZ (P : ℤ) * ofG (lam 0 1)) := by
  refine eqv_trans (esum_shift1 _ P) ?_
  have h0 : lam ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = 0 := H.zero _ _ ⟨0, by ring⟩
  refine eqv_trans (add_respects (eqv_trans (ofG_eq h0) ofG_zero) (eqv_trans (esum_respects' fun i hi => ofG_eq ?_)
    (esum_constZ _ P))) (zero_add' _)
  show lam 0 ((i + 1 : ℕ) : ℤ) = lam 0 1
  have hn : ¬ ((P + 1 : ℕ) : ℤ) ∣ ((i + 1 : ℕ) : ℤ) := dvd_one_false h3 (by omega) (by omega)
  have e := H.mul ((i + 1 : ℕ) : ℤ) 0 0 1
  rw [show ((i + 1 : ℕ) : ℤ) * 0 - 0 * 1 = 0 by ring, show ((i + 1 : ℕ) : ℤ) * 1 + 0 * 0 = ((i + 1 : ℕ) : ℤ) by ring,
    H.rat _ hn, one_mul] at e
  exact e

theorem dft_row (k : ℕ) : Eqv (dftG P lam k 0) (esum (fun x => eQ P (k * x) * rowS P lam x) (P + 1)) := by
  unfold dftG bsum
  refine esum_respects' fun x _ => eqv_trans (esum_respects' fun y _ => ?_) (eqv_symm (mul_esum' _ _ _))
  show Eqv (ofG (lam x y) * (eQ P (k * x) * eQ P (0 * y))) _
  rw [Nat.zero_mul]
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eQ_zeroP P))) ?_
  exact CE.eqv [ofG (lam x y), eQ P (k * x)] (e1 := .mul (.var 0) (.mul (.var 1) (.const 1)))
    (e2 := .mul (.var 1) (.var 0)) (fun v => by cering2) (fun v => by cering2)

/-- **`τ = λ̂(1, 0) = ℓ λ(i)`.** -/
theorem tau_eq : Eqv (dftG P lam 1 0) (ofZ ((P + 1 : ℕ) : ℤ) * ofG (lam 0 1)) := by
  have hodd := prime_odd hp h3
  obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
  -- `Σ_x R(x) = λ̂(0) = 0`
  have hS0 : Eqv (esum (fun x => rowS (P' + 1) lam x) (P' + 2)) (ofR (R.ofQ 0)) := by
    refine eqv_trans ?_ (dft_bad hp h3 H (k := 0) (l := 0) ⟨0, by ring⟩)
    refine eqv_trans (esum_respects' fun x _ => ?_) (eqv_symm (dft_row hp h3 H 0))
    rw [Nat.zero_mul]
    exact eqv_symm (eqv_trans (mul_respects (eQ_zeroP _) (eqv_refl _)) (one_mul_eqv' _))
  have hR : ∀ i, i < P' + 1 → Eqv (rowS (P' + 1) lam (i + 1)) (rowS (P' + 1) lam 1) := fun i hi =>
    row_eq hp h3 H (by omega) (by omega)
  have hS : Eqv (rowS (P' + 1) lam 0 + ofZ ((P' + 1 : ℕ) : ℤ) * rowS (P' + 1) lam 1) (ofR (R.ofQ 0)) := by
    refine eqv_trans ?_ hS0
    refine eqv_symm (eqv_trans (esum_shift1 _ (P' + 1)) (add_respects (eqv_refl _) ?_))
    exact eqv_trans (esum_respects' hR) (esum_constZ _ _)
  have hE : Eqv (esum (fun i => eQ (P' + 1) (i + 1)) (P' + 1)) (-ofR (R.ofQ 1)) := by
    have h := sum_eP (P' + 1) (by omega)
    have h2 := eqv_trans (eqv_symm (esum_shift1 (eQ (P' + 1)) (P' + 1))) h
    refine eqv_trans (CE.eqv [eQ (P' + 1) 0, esum (fun i => eQ (P' + 1) (i + 1)) (P' + 1)]
      (e1 := .var 1) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0)))
      (fun v => by cering2) (fun v => by cering2)) ?_
    refine eqv_trans (add_respects h2 (eqv_refl _)) ?_
    refine eqv_trans (CE.eqv [eQ (P' + 1) 0] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
      (fun v => by cering2) (fun v => by cering2)) ?_
    exact neg_respects (eQ_zeroP (P' + 1))
  have hτ : Eqv (dftG (P' + 1) lam 1 0) (rowS (P' + 1) lam 0 + -rowS (P' + 1) lam 1) := by
    refine eqv_trans (dft_row hp h3 H 1) (eqv_trans (esum_shift1 _ (P' + 1)) ?_)
    simp only [Nat.one_mul]
    refine eqv_trans (add_respects (eqv_trans (mul_respects (eQ_zeroP _) (eqv_refl _)) (one_mul_eqv' _))
      (eqv_trans (esum_respects' fun i hi => eqv_trans (mul_respects (eqv_refl _) (hR i hi))
        (Cx.mul_comm _ _)) (esum_smul _ _ _))) ?_
    refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) hE)) ?_
    exact CE.eqv [rowS (P' + 1) lam 0, rowS (P' + 1) lam 1] (e1 := .add (.var 0) (.mul (.var 1) (.neg (.const 1))))
      (e2 := .add (.var 0) (.neg (.var 1))) (fun v => by cering2) (fun v => by cering2)
  have h0 := row_zero hp h3 H (P := P' + 1)
  have := tau_alg P' (L := ofG (lam 0 1)) (by push_cast at h0 ⊢; exact h0) hS hτ
  exact this

/-- **The local Gauss sum**: `λ̂(β) = ℓ λ(i) λ(β)` for every `β`. -/
theorem locGauss (k l : ℕ) :
    Eqv (dftG P lam k l) (ofZ ((P + 1 : ℕ) : ℤ) * (ofG (lam 0 1) * ofG (lam k l))) := by
  by_cases hb : ((k : ℤ) ^ 2 + (l : ℤ) ^ 2) % ((P + 1 : ℕ) : ℤ) = 0
  · have hd : ((P + 1 : ℕ) : ℤ) ∣ (k : ℤ) ^ 2 + (l : ℤ) ^ 2 := Int.dvd_of_emod_eq_zero hb
    refine eqv_trans (dft_bad hp h3 H hd) ?_
    rw [H.zero _ _ hd]
    refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) ofG_zero)
      (mul_zero_eqv _))) (mul_zero_eqv _))
  · have hd : ¬ ((P + 1 : ℕ) : ℤ) ∣ (k : ℤ) ^ 2 + (l : ℤ) ^ 2 := fun h => hb (Int.emod_eq_zero_of_dvd h)
    refine eqv_trans (dft_good hp h3 H hd) (eqv_trans (mul_respects (eqv_refl _) (tau_eq hp h3 H)) ?_)
    exact CE.eqv [ofG (lam k l), ofZ ((P + 1 : ℕ) : ℤ), ofG (lam 0 1)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 2) (.var 0)))
      (fun v => by cering2) (fun v => by cering2)

end Loc

end TDLean.Millennium.BSD.QG

/-- info: 'TDLean.Millennium.BSD.QG.ofG_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.ofG_mul

/-- info: 'TDLean.Millennium.BSD.QG.bsum_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.bsum_mul

/-- info: 'TDLean.Millennium.BSD.QG.locGauss' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.locGauss
