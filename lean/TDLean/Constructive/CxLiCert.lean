/-
  TDLean.Constructive.CxLiCert -- **W1039: an a-posteriori certificate for Li's recursion** (move 14, L2).

  Input: rational balls for the moments `m_k(1/2)`, `m_k(0)` (`k < N`), and a certificate: approximations
  `ĝ_m ≈ λ_{m+1}`, an approximate inverse `ψ̂ ≈ 1/φ` (`ψ̂₀ = 2`), and stored rational lists `c̃, δc, Ē, σ̄, D`.
  The checker `Cx.liCertOK` verifies, by exact rational arithmetic (normalised, `Cx.liN`):

  * `c̃_{k+1} = Σ_j C(k,j) ã_{j+1}`, `δc_{k+1} ≥ Σ_j C(k,j) δa_{j+1}` (`ã, δa` from the moment balls);
  * `Ē_l ≥ |Σ_t c̃_t ψ̂_{l−t}| + Σ_t δc_t |ψ̂_{l−t}|` (`l ≥ 1`);
  * `σ̄_n ≥ |Σ_j ĝ_j c̃_{n−j} − (n+1)c̃_{n+1}| + (n+1)δc_{n+1} + Σ_j |ĝ_j| δc_{n−j}`;
  * `D_m ≥ Σ_k σ̄_k |ψ̂_{m−k}| + Σ_{j<m} D_j Ē_{m−j}` and `D_m < ĝ_m`.

  **Soundness** (`Cx.li_cert_sound`): with `Δ_m = λ_{m+1} − ĝ_m`, the recursion says `(Δ ∗ c)_n = σ_n` with
  `|σ_n| ≤ σ̄_n`; convolving with `ψ̂` and using associativity (`Cx.conv_assoc`), `(c ∗ ψ̂)₀ = 1`, gives
  `Δ_m = (σ ∗ ψ̂)_m − Σ_{j<m} Δ_j (c ∗ ψ̂)_{m−j}`, hence `|Δ_m| ≤ D_m` by induction and `λ_{m+1} ≥ ĝ_m − D_m > 0`.
  Errors are not propagated through the recursion itself (which amplifies them like `(15/14)ⁿ`), only through
  `ψ̂`, whose entries stay below `4`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiConv
import TDLean.Constructive.CxLiBall

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Lists, sums and binomials for the checker -/

abbrev liG (l : List Q) (i : Nat) : Q := l.getD i 0

/-- `Σ_{i<n}` in `Q`, normalised after each step. -/
def qSumN (f : Nat → Q) : Nat → Q
  | 0 => 0
  | n + 1 => liN (qSumN f n + f n)

theorem qSumN_ofQ (f : Nat → Q) : ∀ n, R.Eqv (R.ofQ (qSumN f n)) (liSum (fun i => R.ofQ (f i)) n)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.ofQ_eqv (liN_eqv _)) (R.eqv_trans (RE.eqv [] (e1 := .const (qSumN f n + f n))
      (e2 := .add (.const (qSumN f n)) (.const (f n))) fun _ => Q.eqv_refl _)
      (R.add_respects (qSumN_ofQ f n) (R.eqv_refl _)))

theorem qSumN_le_qSum (f : Nat → Q) : ∀ n, Q.Eqv (qSumN f n) (qSum f n)
  | 0 => Q.eqv_refl _
  | n + 1 => Q.eqv_trans (liN_eqv _) (Q.add_respects (qSumN_le_qSum f n) (Q.eqv_refl _))

/-- Binomials through factorials (fast in the kernel). -/
def liBinF (k j : Nat) : Nat := nfact k / (nfact j * nfact (k - j))

theorem liBinF_eq {k j : Nat} (h : j ≤ k) : liBinF k j = bin k j := by
  have e := bin_mul_fact j (k - j)
  rw [show j + (k - j) = k by omega] at e
  unfold liBinF
  rw [← e, Nat.mul_assoc]
  exact Nat.mul_div_cancel _ (Nat.mul_pos (nfact_pos j) (nfact_pos (k - j)))

/-- `∀ i < n, P i`. -/
def liAllB (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => liAllB P n && P n

theorem liAllB_spec {P : Nat → Bool} : ∀ n, liAllB P n = true → ∀ i, i < n → P i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [liAllB, Bool.and_eq_true] at h
    by_cases e : i = n
    · rw [e]; exact h.2
    · exact liAllB_spec n h.1 i (by omega)

/-! ## The coefficients from the moment balls -/

abbrev liSgQ (k : Nat) (q : Q) : Q := if k % 2 = 0 then q else -q
abbrev liLt (mH m0 : List Q) (k : Nat) : Q := (liG mH k + liSgQ k (liG m0 k)) * ⟨1, liD k, liD_pos k⟩
abbrev liLr (rH r0 : List Q) (k : Nat) : Q := (liG rH k + liG r0 k) * ⟨1, liD k, liD_pos k⟩

def liAt (mH m0 : List Q) : Nat → Q
  | 0 => invSucc 1
  | 1 => liLt mH m0 0 * invSucc 1
  | j + 2 => (liLt mH m0 (j + 1) + liLt mH m0 j) * invSucc 1

def liAr (rH r0 : List Q) : Nat → Q
  | 0 => 0
  | 1 => liLr rH r0 0 * invSucc 1
  | j + 2 => (liLr rH r0 (j + 1) + liLr rH r0 j) * invSucc 1

/-- `c̃_k`, `δc_k` with `c₀ = 1/2` exact. -/
abbrev liCT (ct : List Q) (k : Nat) : Q := if k = 0 then invSucc 1 else liG ct k
abbrev liCR (cr : List Q) (k : Nat) : Q := if k = 0 then 0 else liG cr k

/-! ## The checker -/

/-- **The certificate check** for `λ₁, …, λ_N`. -/
def liCertOK (N : Nat) (mH m0 rH r0 ct cr gh ps E sb D : List Q) : Bool :=
  decide (Q.Eqv (liG ps 0) (mq 2)) &&
  liAllB (fun k => decide (Q.Eqv (qSumN (fun j => mq (liBinF k j) * liAt mH m0 (j + 1)) (k + 1)) (liG ct (k + 1)))) N &&
  liAllB (fun k => decide (Q.Le (qSumN (fun j => mq (liBinF k j) * liAr rH r0 (j + 1)) (k + 1)) (liG cr (k + 1)))) N &&
  liAllB (fun l => decide (l = 0) || decide (Q.Le (Q.abs (qSumN (fun t => liCT ct t * liG ps (l - t)) (l + 1)) +
    qSumN (fun t => liCR cr t * Q.abs (liG ps (l - t))) (l + 1)) (liG E l))) N &&
  liAllB (fun n => decide (Q.Le (Q.abs (qSumN (fun j => liG gh j * liCT ct (n - j)) (n + 1) + -(mq (n + 1) * liCT ct (n + 1))) +
    mq (n + 1) * liCR cr (n + 1) + qSumN (fun j => Q.abs (liG gh j) * liCR cr (n - j)) (n + 1)) (liG sb n))) N &&
  liAllB (fun m => decide (Q.Le (qSumN (fun k => liG sb k * Q.abs (liG ps (m - k))) (m + 1) +
    qSumN (fun j => liG D j * liG E (m - j)) m) (liG D m))) N &&
  liAllB (fun m => decide (Q.Lt (liG D m) (liG gh m))) N

end Cx

end TDLean.Constructive
