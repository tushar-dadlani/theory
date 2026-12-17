/-
  TDLean.Constructive.CxRHKB -- **The explicit band bound under RH, and RH as an explicit Π⁰₁ sentence.**

  The constant of `1/ζ ≪ T^ε` (W741, `Cx.epsCD`) depends on the zero-free half-plane's rate in exactly one place: the
  box `(m₀, 7)` of the cover (`Cx.CovRate`). That box has height `≤ 7`, where `(s−1)ζ(s)` is apart from `0` with an
  explicit index and no hypothesis (`Cx.loc7`'s three cases). So:

  * `Cx.box7_rate : CovRate σ₀ m₀ kb7`, unconditional, `kb7` a closed formula;
  * `Cx.epsCX`, `Cx.zeta_epsX`: the chain of W741 with that index, so its constant is free of every rate; it still uses
    the zero-free half-plane as a proposition (under RH, `Cx.rh_zfhpU`);
  * `Cx.kbX n`, **`Cx.band_of_rh : RiemannHypothesis → ∀ n, BandBound n n (kbX n)`**: the band bound of box `n` as a
    closed formula in `n`;
  * **`Cx.rh_iff_pi01X : RiemannHypothesis ↔ ∀ n, rhTest n (3 * modKbox (kbX n) + 2) = true`**, unconditionally: RH is
    a single Π⁰₁ sentence with an explicit modulus (W752's `Cx.pi01_of_bands` with `kbX`).

  RH itself stays open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHStepBase
import TDLean.Constructive.CxZetaEpsD
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The box `(m₀, 7)` with an explicit index -/


/-- The index of height `≤ 7` for any `p` with `1/(p+1) ≤ δ(7)`. -/
def kb7g (p : Nat) : Nat := nK 7 + stKA (2 * (2 * p + 1) + 1) + CGX 7 9

theorem kb7_low_gen {p : Nat} (hp : Q.Le (invSucc p) (nδ 7)) {j S' : Nat} {s : Cx} (hs : ZStrip j s)
    (hS' : R.Le (norm s) (R.ofQ (mq S'))) (h7 : R.Le (norm s) (R.ofQ (mq 7))) :
    R.Le (R.ofQ (invSucc (kb7g p))) (norm (zeta1 j S' s hs hS')) := by
  have him : R.Le (R.abs s.im) (R.ofQ (mq 7)) := R.le_trans (abs_im_le s) h7
  cases (ltQ_margin p).cotrans (R.abs (s.re + -R.ofQ 1)) with
  | inr h =>
    have hN : NRect 7 s := ⟨R.le_trans (R.le_of_lt h) (R.ofQ_le hp), him⟩
    refine R.le_trans (R.ofQ_le (invSucc_anti (by unfold kb7g; omega))) (R.le_trans (nden_apart 7 s hN)
      (R.le_of_eqv (norm_respects (zeta1_resp (nrect_edom hN).1 (nrect_edom hN).2 hs hS' (eqv_refl _)))))
  | inl h =>
    rcases re_split (R.le_of_lt h) with h1 | h2
    · refine R.le_trans (R.ofQ_le (invSucc_anti (by unfold kb7g; omega))) (st_caseA (q := 2 * (2 * p + 1) + 1) hs hS' ?_)
      exact R.le_trans (R.add_le_add (R.le_refl (R.ofQ 1)) h1) (R.le_of_eqv (RE.eqv [s.re]
        (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0) fun v => by qr2))
    · refine R.le_trans (R.ofQ_le (invSucc_anti (by unfold kb7g; omega)))
        (G_low_cert (E := 2 * (2 * p + 1) + 1) hs ?_ him h7 hs hS')
      refine R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .var 0)
        (e2 := .add (.add (.var 0) (.neg (.const 1))) (.const 1)) fun v => by qr2)) ?_
      refine R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (-invSucc (2 * (2 * p + 1) + 1))) (.const 1))
        (e2 := .const (1 + -invSucc (2 * (2 * p + 1) + 1))) fun v => by qr2))

/-- **The explicit index at height `≤ 7`.** -/
def kb7 : Nat := kb7g (nδ 7).den

/-- **`‖(s−1)ζ(s)‖ ≥ 1/(kb7+1)` on `Re s > 0`, `‖s‖ ≤ 7`**, unconditionally. -/
theorem kb7_low {j S' : Nat} {s : Cx} (hs : ZStrip j s) (hS' : R.Le (norm s) (R.ofQ (mq S')))
    (h7 : R.Le (norm s) (R.ofQ (mq 7))) : R.Le (R.ofQ (invSucc kb7)) (norm (zeta1 j S' s hs hS')) :=
  kb7_low_gen (inv_den_le (nδ_num 7)) hs hS' h7

/-- **The cover's box `(m₀, 7)` with an explicit rate**, for any `σ₀`. -/
theorem box7_rate (σ0 : Q) (m0 : Nat) : CovRate σ0 m0 kb7 :=
  fun _ _ _ hs hS' h7 _ => kb7_low hs hS' h7

/-! ## `1/ζ ≪ T^ε` with a rate-free constant -/

/-- **The constant of `1/ζ ≪ T^ε` with no rate in it.** -/
def epsCX (j m n : Nat) : Nat := epsC j m (1440 * 2 ^ epsZ m (cTe j m (kb7 + 15)) n) (kb7 + 15)

theorem zeta_epsX {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) :
    ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo3 σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (normSq (s + -ofR (R.ofQ 1)))
        (R.ofQ (mq (epsCX j m n * 2 ^ (Nat.log2 (T + 7) / (n + 1)))) * normSq (zeta1 j' S' s hs' hS')) := by
  have hC := zeta_coverP hz hj h0 h1 hm _ (box7_rate σ0 m0)
  have hT := zeta_three_upperP hz hj h0 h1 hm _ hC
  have hU := zeta_eps_upperP hz hj h0 h1 hm n _ hT
  exact zeta_epsP hz hj h0 h1 hm n _ _ hU hC

/-! ## The band bound of box `n` as a closed formula -/

/-- The distance index of `Cx.BandBound` at box `n`. -/
def kbP (n : Nat) : Nat := 4 * (2 * etaB 1 (n + 4)) + 3

/-- The cover index of box `n`: `sLo₃(½, M, M) ≤ ½ + 1/(2n+2)` for `M = 24n + 23`. -/
def kbM (n : Nat) : Nat := 24 * n + 23

/-- The constant of `1/ζ` on box `n` (exponent parameter `0`). -/
def kbC (n : Nat) : Nat := epsCX 1 (kbM n) 0 * 2 ^ (Nat.log2 (n + 4 + 7) / (0 + 1))

/-- **The explicit band bound of box `n`.** -/
def kbX (n : Nat) : Nat := (2 * (kbP n + 1) * (kbP n + 1) + 1) * kbC n

theorem kb_sLo (n : Nat) : Q.Le (sLo3 (invSucc 1) (kbM n) (kbM n)) (invSucc 1 + invSucc (2 * n + 1)) := by
  refine Q.le_trans (sLo3_le12 _ _) (Q.add_le_add (Q.le_refl _) ?_)
  unfold kbM Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem kbC_pos (n : Nat) : 1 ≤ kbC n := by
  unfold kbC epsCX epsC
  exact Nat.mul_pos (Nat.le_trans (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.le_add_left _ _))
    (Nat.two_pow_pos _)

/-- **Under RH, every box has the explicit band bound `kbX n`.** -/
theorem band_of_rh (hRH : RiemannHypothesis) (n : Nat) : BandBound n n (kbX n) := by
  intro s hs hS hre hre2 hk
  have hz := rh_zfhpU hRH
  have hj : Q.Le (invSucc 1) (invSucc 1 + invSucc (kbM n)) := le_add_of_nonneg_right (invSucc_nonneg _)
  have h0 : Q.Le 0 (invSucc 1 + invSucc (kbM n)) := Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)
  have h1 : Q.Le (invSucc 1 + invSucc (kbM n)) 1 := by
    unfold kbM Q.Le invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  have hm : Q.Le (mq 4 * rho (kbM n)) 1 := by
    unfold kbM Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  have hlo : R.Le (R.ofQ (sLo3 (invSucc 1) (kbM n) (kbM n))) s.re :=
    R.le_trans (R.ofQ_le (kb_sLo n)) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) hre)
  have hre2' : R.Le s.re (R.ofQ 2) := R.le_trans hre2 (R.ofQ_le (by unfold Q.Le; decide))
  have hT : R.Le (R.abs s.im) (R.ofQ (mq (n + 4))) := R.le_trans (abs_im_le s) hS
  have he := zeta_epsX hz hj h0 h1 hm 0 (n + 4) hs hS hlo hre2' hT
  have hk' := one_le_nsq hk
  have hC0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 * (kbP n + 1) * (kbP n + 1) + 1))) := R.ofQ_le (ofInt_nonneg _)
  have b : R.Le (R.ofQ 1) (R.ofQ (mq (2 * (kbP n + 1) * (kbP n + 1) + 1)) *
      (R.ofQ (mq (kbC n)) * normSq (zeta1 2 (n + 4) s hs hS))) :=
    R.le_trans hk' (R.mul_le_mul_left' hC0 (by unfold kbC; exact he))
  have b' : R.Le (R.ofQ 1) (R.ofQ (mq (kbX n)) * normSq (zeta1 2 (n + 4) s hs hS)) :=
    R.le_trans b (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _))
      (R.mul_respects (by unfold kbX; exact mq_mul _ _) (R.eqv_refl _))))
  exact pfx_inv_norm (Nat.mul_pos (Nat.succ_pos _) (kbC_pos n)) b'

/-- **RH as a single Π⁰₁ sentence with an explicit modulus**, unconditionally. -/
theorem rh_iff_pi01X : RiemannHypothesis ↔ ∀ n, rhTest n (3 * modKbox (kbX n) + 2) = true :=
  pi01_of_bands kbX band_of_rh

end Cx

end TDLean.Constructive
