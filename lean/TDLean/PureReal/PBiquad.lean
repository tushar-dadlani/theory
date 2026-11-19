/-
  TDLean.PureReal.PBiquad -- **H492: the x-coordinate relation of Manin's proof, its symmetry, the factorisation
  `W = r·L` that produces the next point, and the primitivity of `W`, in any commutative ring, with no axioms at
  all** (move 12).

  For the curve `f(t)Y² = f(X)`, `f = X³ + AX + B`, over `K = F_p(t)` and points written projectively by their
  x-coordinates `x = u/v`, the x-coordinates `x' = u'/v'` of `P ± P₀` (`x(P₀) = t`) are the roots of the
  biquadratic form `Bq(u,v; u',v') = W₀u'² + W₁u'v' + W₂v'²` with `W₀ = (u − tv)²`,
  `W₁ = −2((u + tv)(ut + Av) + 2Bv²)`, `W₂ = (ut − Av)² − 4Bv(u + tv)`. Everything here is a ring identity,
  stated in an arbitrary commutative ring `S` with elements `t, A, B`:
  * **`Manin.bq_symm`**: `Bq(u,v; x,y) = Bq(x,y; u,v)`;
  * **`Manin.step_alg`**: if `a·u₋ + b·v₋ = 1` and `(u₋ : v₋)` is a root of a binary quadratic form
    `w₀X² + w₁XY + w₂Y²`, then the form is `(v₋X − u₋Y)(α'X + β'Y)` with explicit `α'`, `β'` (`alP`, `beP`);
    `next_zero` (`(−β' : α')` is a root again), `next_bez` (a Bezout relation for the coefficients of the form gives
    one for `(−β', α')`);
  * **`Manin.prim`**: if `a·u + b·v = 1`, `r·f + s·f' = 1` and `2h = 1`, then `x·W₀ + y·W₁ + z·W₂ = 1` for explicit
    `x, y, z` (the form `W` is primitive: no common factor), through `κg + λf = 1`, `M = v² + eE` mod `e = u − tv`
    and `1 = (a e + (at + b) v)²`.
  Validated numerically by `/home/dev/pureport/port308/m12/biq.py` and symbolically (sympy) before the build.

  Guards: `TDLean/Audit/PureRealWave592.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PSynth

set_option autoImplicit false

namespace TDLean.PureReal

namespace Manin

variable {α : Type} (S : CR α)

local infixl:65 " ⊞ " => CR.add S
local infixl:65 " ⊟ " => CR.sub S
local infixl:70 " ⊠ " => CR.mul S
local notation "ng" => CR.neg S
local notation "k#" n => CR.nc S n

/-- `f(t) = t³ + At + B`. -/
def fF (t A B : α) : α := t ⊠ t ⊠ t ⊞ A ⊠ t ⊞ B
/-- `f'(t) = 3t² + A`. -/
def fD (t A : α) : α := (k# 3) ⊠ t ⊠ t ⊞ A

def W0 (t u v : α) : α := (u ⊟ t ⊠ v) ⊠ (u ⊟ t ⊠ v)
def W1 (t A B u v : α) : α := ng ((k# 2) ⊠ ((u ⊞ t ⊠ v) ⊠ (u ⊠ t ⊞ A ⊠ v) ⊞ (k# 2) ⊠ B ⊠ v ⊠ v))
def W2 (t A B u v : α) : α := (u ⊠ t ⊟ A ⊠ v) ⊠ (u ⊠ t ⊟ A ⊠ v) ⊟ (k# 4) ⊠ B ⊠ v ⊠ (u ⊞ t ⊠ v)

/-- **The biquadratic relation** between `x(P) = u/v` and `x(P ± P₀) = x/y`. -/
def Bq (t A B u v x y : α) : α :=
  W0 S t u v ⊠ x ⊠ x ⊞ W1 S t A B u v ⊠ x ⊠ y ⊞ W2 S t A B u v ⊠ y ⊠ y

/-- **Symmetry of the relation.** -/
theorem bq_symm (t A B u v x y : α) : S.eqv (Bq S t A B u v x y) (Bq S t A B x y u v) := by
  unfold Bq W0 W1 W2
  cring

/-! ## The step: `W = (v₋X − u₋Y)(α'X + β'Y)` -/

def alP (um vm a b w0 w1 w2 : α) : α :=
  b ⊠ b ⊠ vm ⊠ w0 ⊞ (k# 2) ⊠ a ⊠ b ⊠ um ⊠ w0 ⊟ a ⊠ a ⊠ um ⊠ w1 ⊟ a ⊠ a ⊠ vm ⊠ w2
def beP (um vm a b w0 w1 w2 : α) : α :=
  b ⊠ b ⊠ um ⊠ w0 ⊞ b ⊠ b ⊠ vm ⊠ w1 ⊟ (k# 2) ⊠ a ⊠ b ⊠ vm ⊠ w2 ⊟ a ⊠ a ⊠ um ⊠ w2

theorem step_alg {um vm a b w0 w1 w2 : α} (hD : S.eqv (a ⊠ um ⊞ b ⊠ vm) S.one)
    (hQ : S.eqv (w0 ⊠ um ⊠ um ⊞ w1 ⊠ um ⊠ vm ⊞ w2 ⊠ vm ⊠ vm) S.zero) :
    S.eqv w0 (vm ⊠ alP S um vm a b w0 w1 w2) ∧
    S.eqv w1 (vm ⊠ beP S um vm a b w0 w1 w2 ⊟ um ⊠ alP S um vm a b w0 w1 w2) ∧
    S.eqv w2 (ng (um ⊠ beP S um vm a b w0 w1 w2)) := by
  have h1 := S.sub_zero_of hD
  unfold alP beP
  refine ⟨S.symm (S.eqv_lin2 (k1 := w0 ⊠ (a ⊠ um ⊞ b ⊠ vm ⊞ S.one)) (k2 := ng (a ⊠ a)) ?_ h1 hQ),
    S.symm (S.eqv_lin2 (k1 := w1 ⊠ (a ⊠ um ⊞ b ⊠ vm ⊞ S.one)) (k2 := ng ((k# 2) ⊠ a ⊠ b)) ?_ h1 hQ),
    S.symm (S.eqv_lin2 (k1 := w2 ⊠ (a ⊠ um ⊞ b ⊠ vm ⊞ S.one)) (k2 := ng (b ⊠ b)) ?_ h1 hQ)⟩
  · cring
  · cring
  · cring

/-- The other root `(−β' : α')` is a root. -/
theorem next_zero {um vm w0 w1 w2 al be : α} (e0 : S.eqv w0 (vm ⊠ al)) (e1 : S.eqv w1 (vm ⊠ be ⊟ um ⊠ al))
    (e2 : S.eqv w2 (ng (um ⊠ be))) : S.eqv (w0 ⊠ ng be ⊠ ng be ⊞ w1 ⊠ ng be ⊠ al ⊞ w2 ⊠ al ⊠ al) S.zero := by
  refine S.trans (S.add_resp (S.add_resp (S.mresp_l _ (S.mresp_l _ e0)) (S.mresp_l _ (S.mresp_l _ e1)))
    (S.mresp_l _ (S.mresp_l _ e2))) ?_
  cring

/-- A Bezout relation for `(w₀, w₁, w₂)` gives one for `(−β', α')`. -/
theorem next_bez {um vm w0 w1 w2 al be x y z : α} (e0 : S.eqv w0 (vm ⊠ al))
    (e1 : S.eqv w1 (vm ⊠ be ⊟ um ⊠ al)) (e2 : S.eqv w2 (ng (um ⊠ be)))
    (hb : S.eqv (x ⊠ w0 ⊞ y ⊠ w1 ⊞ z ⊠ w2) S.one) :
    S.eqv ((z ⊠ um ⊟ y ⊠ vm) ⊠ ng be ⊞ (x ⊠ vm ⊟ y ⊠ um) ⊠ al) S.one := by
  refine S.trans ?_ (S.trans (S.symm (S.add_resp (S.add_resp (S.mresp_r _ e0) (S.mresp_r _ e1)) (S.mresp_r _ e2))) hb)
  cring

/-! ## Primitivity of `W` -/

/-- `g = f'² − 8tf`. -/
def gG (t A B : α) : α := fD S t A ⊠ fD S t A ⊟ (k# 8) ⊠ t ⊠ fF S t A B
def kap (s : α) : α := s ⊠ s
def lam (t A B r s : α) : α := (k# 8) ⊠ t ⊠ s ⊠ s ⊞ (k# 2) ⊠ r ⊟ r ⊠ r ⊠ fF S t A B

theorem kap_lam {t A B r s : α} (hrs : S.eqv (r ⊠ fF S t A B ⊞ s ⊠ fD S t A) S.one) :
    S.eqv (kap S s ⊠ gG S t A B ⊞ lam S t A B r s ⊠ fF S t A B) S.one := by
  refine S.eqv_lin1 (k := S.one ⊟ r ⊠ fF S t A B ⊞ s ⊠ fD S t A) ?_ (S.sub_zero_of hrs)
  unfold kap gG lam
  cring

def eE (t A B u v r s h : α) : α :=
  h ⊠ lam S t A B r s ⊠ ((u ⊟ t ⊠ v) ⊠ t ⊞ v ⊠ fD S t A) ⊞
    kap S s ⊠ ((u ⊟ t ⊠ v) ⊠ t ⊠ t ⊞ v ⊠ ((k# 2) ⊠ t ⊠ t ⊠ t ⊟ (k# 2) ⊠ A ⊠ t ⊟ (k# 4) ⊠ B))
def mM (t A B u v r s h : α) : α :=
  ng (h ⊠ h ⊠ lam S t A B r s) ⊠ W1 S t A B u v ⊞ kap S s ⊠ W2 S t A B u v
def zZ (t A B u v h : α) : α :=
  A ⊠ h ⊠ t ⊠ v ⊠ v ⊞ A ⊠ h ⊠ u ⊠ v ⊞ A ⊠ t ⊠ v ⊠ v ⊞ (k# 2) ⊠ B ⊠ h ⊠ v ⊠ v ⊞ B ⊠ v ⊠ v ⊞
    h ⊠ t ⊠ t ⊠ u ⊠ v ⊞ h ⊠ t ⊠ u ⊠ u ⊞ t ⊠ t ⊠ t ⊠ v ⊠ v

theorem m_eq {t A B u v r s h : α} (hrs : S.eqv (r ⊠ fF S t A B ⊞ s ⊠ fD S t A) S.one)
    (hh : S.eqv ((k# 2) ⊠ h) S.one) :
    S.eqv (mM S t A B u v r s h) (v ⊠ v ⊞ (u ⊟ t ⊠ v) ⊠ eE S t A B u v r s h) := by
  have h1 : S.eqv (lam S t A B r s ⊠ fF S t A B ⊞ kap S s ⊠ gG S t A B ⊟ S.one) S.zero :=
    S.sub_zero_of (S.trans (S.add_comm _ _) (kap_lam S hrs))
  refine S.eqv_lin2 (k1 := v ⊠ v) (k2 := lam S t A B r s ⊠ zZ S t A B u v h) ?_ h1 (S.sub_zero_of hh)
  unfold mM eE zZ W1 W2 gG kap
  generalize lam S t A B r s = L
  unfold fF fD
  cring

def iI (t A B u v a b r s h : α) : α :=
  a ⊠ a ⊠ W0 S t u v ⊞ (a ⊠ t ⊞ b) ⊠ (a ⊠ t ⊞ b) ⊠ mM S t A B u v r s h
def kK (t A B u v a b r s h : α) : α :=
  (k# 2) ⊠ a ⊠ (a ⊠ t ⊞ b) ⊠ v ⊟ (a ⊠ t ⊞ b) ⊠ (a ⊠ t ⊞ b) ⊠ eE S t A B u v r s h

/-- **`W` is primitive**: explicit `x, y, z` with `x·W₀ + y·W₁ + z·W₂ = 1`. -/
theorem prim {t A B u v a b r s h : α} (hab : S.eqv (a ⊠ u ⊞ b ⊠ v) S.one)
    (hrs : S.eqv (r ⊠ fF S t A B ⊞ s ⊠ fD S t A) S.one) (hh : S.eqv ((k# 2) ⊠ h) S.one) :
    ∃ x y z : α, S.eqv (x ⊠ W0 S t u v ⊞ y ⊠ W1 S t A B u v ⊞ z ⊠ W2 S t A B u v) S.one := by
  have hm := m_eq S (u := u) (v := v) hrs hh
  -- `1 = i + eK`
  have h4 : S.eqv (iI S t A B u v a b r s h ⊞ (u ⊟ t ⊠ v) ⊠ kK S t A B u v a b r s h) S.one := by
    have hsq : S.eqv ((a ⊠ (u ⊟ t ⊠ v) ⊞ (a ⊠ t ⊞ b) ⊠ v) ⊠ (a ⊠ (u ⊟ t ⊠ v) ⊞ (a ⊠ t ⊞ b) ⊠ v)) S.one := by
      have e : S.eqv (a ⊠ (u ⊟ t ⊠ v) ⊞ (a ⊠ t ⊞ b) ⊠ v) (a ⊠ u ⊞ b ⊠ v) := by cring
      exact S.trans (S.mul_resp (S.trans e hab) (S.trans e hab)) (S.one_mul _)
    refine S.trans ?_ hsq
    refine S.eqv_lin1 (k := (a ⊠ t ⊞ b) ⊠ (a ⊠ t ⊞ b))
      (h := mM S t A B u v r s h ⊟ (v ⊠ v ⊞ (u ⊟ t ⊠ v) ⊠ eE S t A B u v r s h)) ?_ (S.sub_zero_of hm)
    unfold iI kK W0
    generalize mM S t A B u v r s h = M
    generalize eE S t A B u v r s h = E
    cring
  refine ⟨kK S t A B u v a b r s h ⊠ kK S t A B u v a b r s h ⊞
      ((k# 2) ⊟ iI S t A B u v a b r s h) ⊠ a ⊠ a,
    ng (((k# 2) ⊟ iI S t A B u v a b r s h) ⊠ (a ⊠ t ⊞ b) ⊠ (a ⊠ t ⊞ b) ⊠ h ⊠ h ⊠ lam S t A B r s),
    ((k# 2) ⊟ iI S t A B u v a b r s h) ⊠ (a ⊠ t ⊞ b) ⊠ (a ⊠ t ⊞ b) ⊠ kap S s, ?_⟩
  refine S.eqv_lin1 (k := S.one ⊟ iI S t A B u v a b r s h ⊞ (u ⊟ t ⊠ v) ⊠ kK S t A B u v a b r s h)
    (h := iI S t A B u v a b r s h ⊞ (u ⊟ t ⊠ v) ⊠ kK S t A B u v a b r s h ⊟ S.one) ?_ (S.sub_zero_of h4)
  have ei : S.eqv (iI S t A B u v a b r s h) (a ⊠ a ⊠ W0 S t u v ⊞ (a ⊠ t ⊞ b) ⊠ (a ⊠ t ⊞ b) ⊠
      (ng (h ⊠ h ⊠ lam S t A B r s) ⊠ W1 S t A B u v ⊞ kap S s ⊠ W2 S t A B u v)) := S.refl _
  have ew : S.eqv (W0 S t u v) ((u ⊟ t ⊠ v) ⊠ (u ⊟ t ⊠ v)) := S.refl _
  revert ei ew
  generalize iI S t A B u v a b r s h = I
  generalize kK S t A B u v a b r s h = K
  generalize lam S t A B r s = L
  generalize kap S s = Kp
  generalize W1 S t A B u v = w1
  generalize W2 S t A B u v = w2
  generalize W0 S t u v = w0
  intro ei ew
  refine S.eqv_lin2 (k1 := ng ((k# 2) ⊟ I)) (k2 := K ⊠ K) (h1 := I ⊟ (a ⊠ a ⊠ w0 ⊞ (a ⊠ t ⊞ b) ⊠ (a ⊠ t ⊞ b) ⊠
      (ng (h ⊠ h ⊠ L) ⊠ w1 ⊞ Kp ⊠ w2))) (h2 := w0 ⊟ (u ⊟ t ⊠ v) ⊠ (u ⊟ t ⊠ v)) ?_
    (S.sub_zero_of ei) (S.sub_zero_of ew)
  cring

end Manin

end TDLean.PureReal
