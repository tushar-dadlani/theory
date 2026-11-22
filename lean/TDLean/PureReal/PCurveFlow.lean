/-
  TDLean.PureReal.PCurveFlow -- **H499: the Weil flow of an elliptic curve over `F_p` (the lattice Toeplitz form
  of the traces of Frobenius), its rank-2 structure and its sum-of-two-squares identity, with no axioms at all**
  (positive control for move 17; RH for curves is a theorem, RH for ζ is open).

  For integers `a` (the trace `p + 1 − #E(F_p)`) and `p`:
  * `CurveFlow.tr a p`: `s₀ = 2`, `s₁ = a`, `s_{m+2} = a·s_{m+1} − p·s_m`. On paper `s_m = α^m + β^m` with `α, β`
    the roots of `X² − aX + p` (the traces of Frobenius powers). Here it is DEFINED by the recursion: the
    rationality of `Z(E, T)` (that these are the traces for the curve) is not formalised.
  * The normalised Toeplitz entry is `t(m) = s_|m| / p^{|m|/2}` and the curve's Weil pairing on a real vector `c`
    is `⟨c, c⟩_E = Σ_{i,j<n} c_i c_j t(i − j)`. To avoid `√p` we rescale `c_i = p^{i/2} d_i` (a diagonal bijection):
    `c_i c_j p^{−|i−j|/2} = d_i d_j p^{min(i,j)}`, so `⟨c, c⟩_E = Q(d) = Σ d_i d_j K(i, j)` with the kernel
    **`CurveFlow.ker`** `K(i, j) = p^{min(i,j)} s_{|i−j|}` (by recursion; closed forms `ker_diag_r`, `ker_diag_l`)
    and the form **`CurveFlow.fq a p d n`** on integer vectors `d : ℕ → Z` (first `n` entries).
  * Translation `d ↦ (0, d)` multiplies `Q` by `p` (**`fq_shift`**): this is translation invariance of `⟨·,·⟩_E`
    after the rescaling.
  * No roots: `X^i ≡ u_i + v_i X (mod X² − aX + p)` (**`red`**), `U = Σ d_i u_i`, `V = Σ d_i v_i` (`fU`, `fV`), and
    `B((u,v),(u',v')) = 2uu' + a(uv' + vu') + 2pvv'` (`bf`). **`ker_bf`**: `K(i, j) = B(w_i, w_j)`.
  * **`curve_flow_rank2`**: `Q(d) = 2(U² + aUV + pV²)`: the form factors through two linear functionals (rank ≤ 2;
    the curve's form is Manin's quadratic form `n² + an + p` evaluated on the reduction of the test polynomial).
  * **`curve_flow_sos`**: `2Q(d) = (2U + aV)² + (4p − a²)V²`.

  Guards: `TDLean/Audit/PureRealWave599.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PHasse

set_option autoImplicit false

namespace TDLean.PureReal

namespace CurveFlow

/-! ## The sequence, the kernel, the form -/

/-- **The traces** `s_m` (`= α^m + β^m` on paper), defined by the recursion `s₀ = 2`, `s₁ = a`,
`s_{m+2} = a·s_{m+1} − p·s_m`. -/
def tr (a p : Z) : Nat → Z
  | 0 => 2
  | 1 => a
  | m + 2 => a * tr a p (m + 1) - p * tr a p m

/-- `p^i`. -/
def pw (p : Z) : Nat → Z
  | 0 => 1
  | i + 1 => p * pw p i

/-- **The kernel** `K(i, j) = p^{min(i,j)} s_{|i−j|}` (the Toeplitz entry `t(i − j)` after `c_i = p^{i/2} d_i`). -/
def ker (a p : Z) : Nat → Nat → Z
  | 0, j => tr a p j
  | i + 1, 0 => tr a p (i + 1)
  | i + 1, j + 1 => p * ker a p i j

/-- `f 0 + ⋯ + f (n − 1)`. -/
def sumN : Nat → (Nat → Z) → Z
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

/-- **The curve's Weil pairing** `Q(d) = Σ_{i,j<n} d_i d_j K(i, j)` (`= ⟨c, c⟩_E` with `c_i = p^{i/2} d_i`). -/
def fq (a p : Z) (d : Nat → Z) (n : Nat) : Z :=
  sumN n (fun i => sumN n (fun j => d i * d j * ker a p i j))

/-- Translation by one step: `(0, d₀, d₁, …)`. -/
def shift (d : Nat → Z) : Nat → Z
  | 0 => 0
  | i + 1 => d i

/-! ## The kernel is symmetric and has the closed form `p^{min} s_{|i−j|}` -/

theorem ker_symm (a p : Z) : ∀ i j, ker a p i j = ker a p j i
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | i + 1, j + 1 => by
    show p * ker a p i j = p * ker a p j i
    rw [ker_symm a p i j]

theorem ker_diag_r (a p : Z) (k : Nat) : ∀ i, Z.Eqv (ker a p i (k + i)) (pw p i * tr a p k)
  | 0 => by
    show Z.Eqv (tr a p k) (1 * tr a p k)
    zring
  | i + 1 => by
    show Z.Eqv (p * ker a p i (k + i)) (p * pw p i * tr a p k)
    exact Z.eqv_trans (Z.mul_respects (Z.eqv_refl p) (ker_diag_r a p k i)) (by zring)

/-- **Closed form**: `K(i, k + i) = p^i s_k` and (`ker_diag_l`) `K(k + j, j) = p^j s_k`. -/
theorem ker_diag_l (a p : Z) (k j : Nat) : Z.Eqv (ker a p (k + j) j) (pw p j * tr a p k) := by
  rw [ker_symm]; exact ker_diag_r a p k j

/-! ## Reduction modulo `X² − aX + p` -/

/-- `X^i ≡ u_i + v_i X (mod X² − aX + p)`: `(u₀, v₀) = (1, 0)`, `(u_{i+1}, v_{i+1}) = (−p v_i, u_i + a v_i)`. -/
def red (a p : Z) : Nat → Z × Z
  | 0 => (1, 0)
  | i + 1 => (-(p * (red a p i).2), (red a p i).1 + a * (red a p i).2)

/-- The polar form `B((u,v),(u',v')) = 2uu' + a(uv' + vu') + 2pvv'` of `2(u² + auv + pv²)`. -/
def bf (a p u v u' v' : Z) : Z := 2 * u * u' + a * (u * v' + v * u') + 2 * p * v * v'

theorem bf_step (a p u v u' v' : Z) :
    Z.Eqv (bf a p (-(p * v)) (u + a * v) (-(p * v')) (u' + a * v')) (p * bf a p u v u' v') := by
  unfold bf; zring

theorem bf_symm (a p u v u' v' : Z) : Z.Eqv (bf a p u v u' v') (bf a p u' v' u v) := by
  unfold bf; zring

/-- `2u_k + a v_k = s_k`. -/
theorem tr_red (a p : Z) : ∀ k, Z.Eqv (tr a p k) (2 * (red a p k).1 + a * (red a p k).2)
  | 0 => by show Z.Eqv 2 (2 * 1 + a * 0); zring
  | 1 => by show Z.Eqv a (2 * (-(p * 0)) + a * (1 + a * 0)); zring
  | k + 2 => by
    have h1 := tr_red a p (k + 1)
    have h0 := tr_red a p k
    show Z.Eqv (a * tr a p (k + 1) - p * tr a p k) _
    refine Z.eqv_trans (Z.sub_respects (Z.mul_respects (Z.eqv_refl a) h1) (Z.mul_respects (Z.eqv_refl p) h0)) ?_
    show Z.Eqv (a * (2 * (-(p * (red a p k).2)) + a * ((red a p k).1 + a * (red a p k).2))
        - p * (2 * (red a p k).1 + a * (red a p k).2))
      (2 * (-(p * ((red a p k).1 + a * (red a p k).2)))
        + a * (-(p * (red a p k).2) + a * ((red a p k).1 + a * (red a p k).2)))
    zring

/-- **`K(i, j) = B(w_i, w_j)`** with `w_i = (u_i, v_i)` the reduction of `X^i`. -/
theorem ker_bf (a p : Z) : ∀ i j,
    Z.Eqv (ker a p i j) (bf a p (red a p i).1 (red a p i).2 (red a p j).1 (red a p j).2)
  | 0, j => by
    show Z.Eqv (tr a p j) (bf a p 1 0 (red a p j).1 (red a p j).2)
    exact Z.eqv_trans (tr_red a p j) (by unfold bf; zring)
  | i + 1, 0 => by
    show Z.Eqv (tr a p (i + 1)) (bf a p (red a p (i + 1)).1 (red a p (i + 1)).2 1 0)
    exact Z.eqv_trans (tr_red a p (i + 1)) (by unfold bf; zring)
  | i + 1, j + 1 => by
    show Z.Eqv (p * ker a p i j)
      (bf a p (-(p * (red a p i).2)) ((red a p i).1 + a * (red a p i).2)
        (-(p * (red a p j).2)) ((red a p j).1 + a * (red a p j).2))
    exact Z.eqv_trans (Z.mul_respects (Z.eqv_refl p) (ker_bf a p i j)) (Z.eqv_symm (bf_step _ _ _ _ _ _))

/-! ## The form factors through two linear functionals -/

/-- `U(d) = Σ_{i<n} d_i u_i`. -/
def fU (a p : Z) (d : Nat → Z) (n : Nat) : Z := sumN n (fun i => d i * (red a p i).1)

/-- `V(d) = Σ_{i<n} d_i v_i`. -/
def fV (a p : Z) (d : Nat → Z) (n : Nat) : Z := sumN n (fun i => d i * (red a p i).2)

theorem sum_step (a p S c x y SU SV dn un vn : Z) (h : Z.Eqv S (c * bf a p x y SU SV)) :
    Z.Eqv (S + c * dn * bf a p x y un vn) (c * bf a p x y (SU + dn * un) (SV + dn * vn)) := by
  refine Z.eqv_trans (Z.add_respects h (Z.eqv_refl _)) ?_
  unfold bf; zring

/-- The inner sum: `Σ_j c·d_j·B(x, w_j) = c·B(x, W)`. -/
theorem inner_bf (a p c x y : Z) (d : Nat → Z) : ∀ n,
    Z.Eqv (sumN n (fun j => c * d j * bf a p x y (red a p j).1 (red a p j).2))
      (c * bf a p x y (fU a p d n) (fV a p d n))
  | 0 => by
    show Z.Eqv 0 (c * bf a p x y 0 0)
    unfold bf; zring
  | n + 1 => sum_step a p _ c x y _ _ (d n) _ _ (inner_bf a p c x y d n)

theorem sumN_congr (f g : Nat → Z) (h : ∀ i, Z.Eqv (f i) (g i)) : ∀ n, Z.Eqv (sumN n f) (sumN n g)
  | 0 => Z.eqv_refl _
  | n + 1 => Z.add_respects (sumN_congr f g h n) (h n)

theorem outer_step (a p S SU SV U V dn un vn : Z) (h : Z.Eqv S (bf a p SU SV U V)) :
    Z.Eqv (S + dn * bf a p un vn U V) (bf a p (SU + dn * un) (SV + dn * vn) U V) := by
  refine Z.eqv_trans (Z.add_respects h (Z.eqv_refl _)) ?_
  unfold bf; zring

theorem outer_bf (a p U V : Z) (d : Nat → Z) : ∀ n,
    Z.Eqv (sumN n (fun i => d i * bf a p (red a p i).1 (red a p i).2 U V))
      (bf a p (fU a p d n) (fV a p d n) U V)
  | 0 => by
    show Z.Eqv 0 (bf a p 0 0 U V)
    unfold bf; zring
  | n + 1 => outer_step a p _ _ _ U V (d n) _ _ (outer_bf a p U V d n)

/-- **`Q(d) = B(W, W)`**, `W = (U(d), V(d))`. -/
theorem fq_bf (a p : Z) (d : Nat → Z) (n : Nat) :
    Z.Eqv (fq a p d n) (bf a p (fU a p d n) (fV a p d n) (fU a p d n) (fV a p d n)) := by
  have h1 : ∀ i, Z.Eqv (sumN n (fun j => d i * d j * ker a p i j))
      (d i * bf a p (red a p i).1 (red a p i).2 (fU a p d n) (fV a p d n)) := fun i =>
    Z.eqv_trans
      (sumN_congr _ (fun j => d i * d j * bf a p (red a p i).1 (red a p i).2 (red a p j).1 (red a p j).2)
        (fun j => Z.mul_respects (Z.eqv_refl _) (ker_bf a p i j)) n)
      (inner_bf a p (d i) _ _ d n)
  exact Z.eqv_trans (sumN_congr _ _ h1 n) (outer_bf a p _ _ d n)

/-- **Rank ≤ 2**: `Q(d) = 2(U² + aUV + pV²)` with `U, V` linear in `d`. -/
theorem curve_flow_rank2 (a p : Z) (d : Nat → Z) (n : Nat) :
    Z.Eqv (fq a p d n)
      (2 * (fU a p d n * fU a p d n + a * fU a p d n * fV a p d n + p * fV a p d n * fV a p d n)) :=
  Z.eqv_trans (fq_bf a p d n) (by unfold bf; zring)

/-- **Sum of two squares**: `2Q(d) = (2U + aV)² + (4p − a²)V²`. -/
theorem curve_flow_sos (a p : Z) (d : Nat → Z) (n : Nat) :
    Z.Eqv (2 * fq a p d n)
      ((2 * fU a p d n + a * fV a p d n) * (2 * fU a p d n + a * fV a p d n)
        + (4 * p - a * a) * (fV a p d n * fV a p d n)) :=
  Z.eqv_trans (Z.mul_respects (Z.eqv_refl 2) (curve_flow_rank2 a p d n)) (by zring)

/-! ## Translation invariance (after rescaling: the shift multiplies `Q` by `p`) -/

theorem fU_shift (a p : Z) (d : Nat → Z) : ∀ n,
    Z.Eqv (fU a p (shift d) (n + 1)) (-(p * fV a p d n))
  | 0 => by
    show Z.Eqv (0 + 0 * 1) (-(p * 0)); zring
  | n + 1 => by
    have ih := fU_shift a p d n
    show Z.Eqv (fU a p (shift d) (n + 1) + d n * (-(p * (red a p n).2))) (-(p * (fV a p d n + d n * (red a p n).2)))
    exact Z.eqv_trans (Z.add_respects ih (Z.eqv_refl _)) (by zring)

theorem fV_shift (a p : Z) (d : Nat → Z) : ∀ n,
    Z.Eqv (fV a p (shift d) (n + 1)) (fU a p d n + a * fV a p d n)
  | 0 => by
    show Z.Eqv (0 + 0 * 0) (0 + a * 0); zring
  | n + 1 => by
    have ih := fV_shift a p d n
    show Z.Eqv (fV a p (shift d) (n + 1) + d n * ((red a p n).1 + a * (red a p n).2))
      ((fU a p d n + d n * (red a p n).1) + a * (fV a p d n + d n * (red a p n).2))
    exact Z.eqv_trans (Z.add_respects ih (Z.eqv_refl _)) (by zring)

/-- **Translation**: `Q(0, d) = p·Q(d)` (in the `c`-coordinates: `⟨T c, T c⟩_E = ⟨c, c⟩_E`). -/
theorem fq_shift (a p : Z) (d : Nat → Z) (n : Nat) :
    Z.Eqv (fq a p (shift d) (n + 1)) (p * fq a p d n) := by
  refine Z.eqv_trans (fq_bf a p (shift d) (n + 1)) ?_
  have hU := fU_shift a p d n
  have hV := fV_shift a p d n
  have e : Z.Eqv (bf a p (fU a p (shift d) (n + 1)) (fV a p (shift d) (n + 1))
      (fU a p (shift d) (n + 1)) (fV a p (shift d) (n + 1)))
      (bf a p (-(p * fV a p d n)) (fU a p d n + a * fV a p d n)
        (-(p * fV a p d n)) (fU a p d n + a * fV a p d n)) := by
    unfold bf
    exact Z.add_respects (Z.add_respects (Z.mul_respects (Z.mul_respects (Z.eqv_refl _) hU) hU)
      (Z.mul_respects (Z.eqv_refl _) (Z.add_respects (Z.mul_respects hU hV) (Z.mul_respects hV hU))))
      (Z.mul_respects (Z.mul_respects (Z.eqv_refl _) hV) hV)
  refine Z.eqv_trans e (Z.eqv_trans (bf_step _ _ _ _ _ _) ?_)
  exact Z.mul_respects (Z.eqv_refl p) (Z.eqv_symm (fq_bf a p d n))

end CurveFlow

end TDLean.PureReal
