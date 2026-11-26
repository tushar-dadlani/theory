/-
  TDLean.Constructive.CxLExpl23 -- **W1391: the explicit formula for an abstract system, and which inputs need the
  integers** (move 21, explicit formula, step E7d).

  UNCONDITIONAL. `Cx.ExplSys` lists exactly what the contour form of the explicit formula (W1390) uses about the
  function `F`, sorted by where it comes from:
  * **continuation and functional equation** (for `L(s, χ)`: the additive structure of `ℤ`, via Poisson summation
    and theta): `G` (`F` entire), `refl`, `refl'` (`F(c − w) = F(w)`, `F′(c − w) = −F′(w)`);
  * **Euler product** (true for any system of generalized primes on its half-plane of absolute convergence):
    `low` (`|F| ≥ 1/(K+1)` on `Re w ≥ σ`), and `arith`: `F′/F = Gm − κ·Σ_d T(w, d)` there, with entire terms `TE`
    and a uniform tail `Tb` (`DBound`; for generalized integers this needs only their counting function to grow
    polynomially);
  * **good heights** of the bottom edge are a hypothesis of the theorem, not a field (for `L(s, χ)` they come from
    a growth bound of finite order and Jensen's formula, so from the continuation and the functional equation).
  Results:
  * `Cx.Ent.congrF`: an entire function stays entire under pointwise equality of values;
  * `Cx.ExplSys.bdlow` (boundary lower bound from the bottom edge: right edge by `low`, left edge and top edge by
    `refl`), `Cx.ExplSys.windh_symA` (`∮ = 2(bottom + right)` by `refl`, `refl'`), `Cx.ExplSys.rt_ptA`
    (the right edge pointwise by `arith`), `Cx.ExplSys.rt_interA` (series and integral interchanged with tail
    `2·C_k·|y₂ − y₁|` by `TE`, `Tb`);
  * **`Cx.ExplSys.expl_contA`**: for every system, `‖∮ h F′/F − 2(∫ h Gm i − Σ_{d ≤ N} ∫ h κ T_d i)‖
    ≤ 2(2 H_b (64/L) M_q |x₂ − x₁| + 2 C_k |y₂ − y₁|)`, with `|F| ≥ 1/(c+1)` on the whole boundary;
  * **`Cx.lamSys`**, **`Cx.lamSysO`**: `Λ(s, χ)` for a real character, even (`c = 1/2`, `T = 2χΛ n^{−2w}`) and odd
    (`c = 3/2`, `T = 2χΛ n^{−(2w−1)}`), is such a system, with `Gm = log(N/π) + ψ` (`Cx.lamGm`, `Cx.lamGmO`).
  For a Beurling system of generalized primes the Euler-product fields hold; the continuation and functional
  equation fields are exactly what can fail (Diamond–Montgomery–Vorhauer 2006: Beurling systems where the prime
  number theorem holds and RH fails). Nothing about where the zeros are.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl22

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **An entire function stays entire under pointwise equality of values.** -/
def Ent.congrF {F F' G : Cx → Cx} (E : Ent F F') (e : ∀ w, Eqv (F w) (G w)) : Ent G F' where
  ω := E.ω
  B := E.B
  B' := E.B'
  der S := by
    intro k z h hz hzh hs
    have d0 : R.Le (norm (F (z + h) + -F z + -(F' z * h))) (R.ofQ (invSucc k) * norm h) := E.der S k z h hz hzh hs
    have e0 : Eqv (F (z + h) + -F z + -(F' z * h)) (G (z + h) + -G z + -(F' z * h)) :=
      add_respects (add_respects (e (z + h)) (neg_respects (e z))) (eqv_refl _)
    exact R.le_of_eqv_of_le (norm_respects (eqv_symm e0)) d0
  bF S w hw := R.le_of_eqv_of_le (norm_respects (eqv_symm (e w))) (E.bF S w hw)
  bF' := E.bF'
  eF h := eqv_trans (eqv_symm (e _)) (eqv_trans (E.eF h) (e _))
  eF' := E.eF'

/-- **An abstract explicit-formula system**: exactly what the contour form of the explicit formula uses about the
function `F` (for `L(s, χ)`: the completed `Λ`). The fields fall in three groups:
* *continuation and functional equation* (for `L(s, χ)` these come from the additive structure of `ℤ`, Poisson
  summation and theta): `G` (`F` entire), `refl`, `refl'` (`F(c − w) = F(w)`);
* *Euler product* (true for any system of generalized primes on its half-plane of absolute convergence): `low`
  (`F` bounded below on `Re w ≥ σ`), `T`, `TE`, `Tb`, `κ`, `Gm`, `arith`
  (`F′/F = Gm − κ·Σ_d T(w, d)` there, with entire terms and a uniform tail);
* the good heights of the bottom edge are not a field: they enter the theorem as a hypothesis. -/
structure ExplSys where
  F : Cx → Cx
  F' : Cx → Cx
  G : Ent F F'
  c : Q
  cB : Nat
  hcB : Q.Le (Q.abs c) (mq cB)
  refl : ∀ z, Eqv (F (ofR (R.ofQ c) + -z)) (F z)
  refl' : ∀ z, Eqv (F' (ofR (R.ofQ c) + -z)) (-F' z)
  σ : Q
  lowK : Nat → Nat
  low : ∀ S w, R.Le (R.ofQ σ) w.re → R.Le (norm w) (R.ofQ (mq S)) →
    R.Le (R.ofQ (invSucc (lowK S))) (norm (F w))
  K : Nat
  j : Nat
  T : Cx → Nat → Cx
  T' : Nat → Cx → Cx
  TE : ∀ d, Ent (fun w => T w d) (T' d)
  Tb : ∀ w, R.Le (R.ofQ σ) w.re → DBound (T w) K j
  κ : Cx
  Gm : (w : Cx) → R.Le (R.ofQ σ) w.re → Cx
  arith : ∀ w (hw : R.Le (R.ofQ σ) w.re) (ap : Apart0 (F w)),
    Eqv (F' w * inv (F w) ap) (Gm w hw + -(dLim (T w) (Tb w hw) * κ))

namespace ExplSys

variable (X : ExplSys)

/-- **Every partial sum of the arithmetic series is entire.** -/
def sE : (N : Nat) → (F' : Cx → Cx) × Ent (fun w => dsum (fun d => X.T w d) N) F'
  | 0 => ⟨_, X.TE 0⟩
  | N + 1 => ⟨_, (sE N).2.add (X.TE (N + 1))⟩

/-- The rectangle radius used for the lower bound: `cxM(c) + 2M`. -/
abbrev rad (M : Nat) : Nat := cxM (ofR (R.ofQ X.c)) + (M + M)

/-- The arithmetic part of the right-edge integrand: `h(w)·(κ Σ_d T(w, d))·i`. -/
abbrev dRA (h : Cx → Cx) (r : Rct) (hx2 : Q.Le X.σ r.x2) (t : R) : Cx :=
  h (vp r.x2 r.y1 r.y2 t) * (dLim (X.T (vp r.x2 r.y1 r.y2 t)) (X.Tb _ (R.ofQ_le hx2)) * X.κ) * cI

/-- Its `d`-th term. -/
abbrev tRA (h : Cx → Cx) (r : Rct) (d : Nat) (t : R) : Cx :=
  h (vp r.x2 r.y1 r.y2 t) * (X.T (vp r.x2 r.y1 r.y2 t) d * X.κ) * cI

/-- The archimedean part of the right-edge integrand: `h(w)·Gm(w)·i`. -/
abbrev gRA (h : Cx → Cx) (r : Rct) (hx2 : Q.Le X.σ r.x2) (t : R) : Cx :=
  h (vp r.x2 r.y1 r.y2 t) * X.Gm (vp r.x2 r.y1 r.y2 t) (R.ofQ_le hx2) * cI

theorem vpR {r : Rct} {M : Nat} (hM : r.Bd M) (t : R) :
    R.Le (norm (vp r.x2 r.y1 r.y2 t)) (R.ofQ (mq (X.rad M))) :=
  R.le_mq_up (in_norm_le hM (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t)) (Nat.le_add_left _ _)

/-- **The right edge**: `|F| ≥ 1/(c+1)` along `Re w = x₂ ≥ σ`. -/
theorem low_rt {r : Rct} {M c : Nat} (hM : r.Bd M) (hx2 : Q.Le X.σ r.x2) (hc : X.lowK (X.rad M) ≤ c) (t : R) :
    R.Le (R.ofQ (invSucc c)) (norm (X.F (vp r.x2 r.y1 r.y2 t))) :=
  R.le_trans (R.ofQ_le (invSucc_anti hc)) (X.low _ _ (R.ofQ_le hx2) (X.vpR hM t))

/-- **The left edge**, by the functional equation. -/
theorem low_lf {r : Rct} {M c : Nat} (hM : r.Bd M) (hxs' : Q.Eqv (X.c - r.x1) r.x2) (hx2 : Q.Le X.σ r.x2)
    (hc : X.lowK (X.rad M) ≤ c) (t : R) :
    R.Le (R.ofQ (invSucc c)) (norm (X.F (vp r.x1 r.y1 r.y2 t))) :=
  R.le_trans (R.ofQ_le (invSucc_anti hc)) (R.le_of_le_of_eqv (X.low _ (ofR (R.ofQ X.c) + -vp r.x1 r.y1 r.y2 t)
    (R.le_trans (R.ofQ_le hx2) (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm hxs')) (ofQ_subL _ _))))
    (ball_refl _ (in_norm_le hM (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t))))
    (norm_respects (X.refl _)))

/-- **The boundary lower bound from the bottom edge alone.** -/
theorem bdlow {r : Rct} {M c : Nat} (hM : r.Bd M) (hxs : Q.Eqv (X.c - r.x2) r.x1) (hxs' : Q.Eqv (X.c - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hx2 : Q.Le X.σ r.x2) (hc : X.lowK (X.rad M) ≤ c)
    (hbot : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (X.F (hp r.y1 r.x1 r.x2 t)))) :
    BdLowF r X.F c := fun t =>
  ⟨hbot t, top_of_bot X.G.eF X.c X.refl hxs hxs' hys hbot t, X.low_lf hM hxs' hx2 hc t, X.low_rt hM hx2 hc t⟩

/-- **`h F′ kern(F)` is odd about `c/2`** when `h` is even about it. -/
theorem wFh_odd {h : Cx → Cx} (hh : ∀ z, Eqv (h (ofR (R.ofQ X.c) + -z)) (h z)) (m : Nat) (z : Cx) :
    Eqv (wFh h X.F X.F' m (ofR (R.ofQ X.c) + -z)) (-wFh h X.F X.F' m z) := by
  show Eqv (h (ofR (R.ofQ X.c) + -z) * (X.F' (ofR (R.ofQ X.c) + -z) * kern 0 0 m (X.F (ofR (R.ofQ X.c) + -z))))
    (-(h z * (X.F' z * kern 0 0 m (X.F z))))
  refine eqv_trans (mul_respects (hh z) (mul_respects (X.refl' z) (kern_respects 0 0 m (X.refl z)))) ?_
  exact CE.eqv [h z, X.F' z, kern 0 0 m (X.F z)] (e1 := .mul (.var 0) (.mul (.neg (.var 1)) (.var 2)))
    (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

/-- **The contour symmetry**: `∮ h F′ kern(F) = 2·(bottom + right)` on a rectangle symmetric about `c/2`. -/
theorem windh_symA {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (ofR (R.ofQ X.c) + -z)) (h z)) {r : Rct}
    (hxs : Q.Eqv (X.c - r.x2) r.x1) (hxs' : Q.Eqv (X.c - r.x1) r.x2) (hys : Q.Eqv (0 - r.y2) r.y1)
    (hys' : Q.Eqv (0 - r.y1) r.y2) {M : Nat} (hM : r.Bd M) (m : Nat) :
    Eqv (windh (E.holo hM) (X.G.holo hM) m hM)
      ((edgeBot E X.G hM m + edgeRt E X.G hM m) + (edgeBot E X.G hM m + edgeRt E X.G hM m)) :=
  rint_oddC (fun e => mul_respects (E.eF e) (mul_respects (X.G.eF' e) (kern_respects 0 0 m (X.G.eF e))))
    X.c X.hcB (X.wFh_odd hh m) hxs hxs' hys hys' _ hM

/-- **The right-edge integrand, pointwise**: `h F′ kern(F) i = h Gm i − h κ Σ T i`. -/
theorem rt_ptA {h : Cx → Cx} {r : Rct} {M c : Nat} (hM : r.Bd M) (hx2 : Q.Le X.σ r.x2)
    (hc : X.lowK (X.rad M) ≤ c) (t : R) :
    Eqv (wFh h X.F X.F' (2 * (2 * c + 1) + 1 + 1) (vp r.x2 r.y1 r.y2 t) * cI)
      (X.gRA h r hx2 t + -X.dRA h r hx2 t) := by
  have low := X.low_rt hM hx2 hc t
  have ek := kern0_inv (E' := 2 * (2 * c + 1) + 1) (Nat.le_refl _) low
  have eL := X.arith _ (R.ofQ_le hx2) ⟨c, low⟩
  exact eqv_trans (mul_respects (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) ek) eL))
    (eqv_refl _)) (rtsplit_alg _ _ _ _)

/-- **The arithmetic part is uniformly continuous** (a `DBound` series with entire partial sums). -/
theorem dRA_uci {h h' : Cx → Cx} (E : Ent h h') {r : Rct} {M : Nat} (hM : r.Bd M) (hx2 : Q.Le X.σ r.x2) :
    ∃ ω, UCI (X.dRA h r hx2) M ω := by
  have u := uci_dLim (f := fun t => X.T (vp r.x2 r.y1 r.y2 t)) (fun t => X.Tb _ (R.ofQ_le hx2))
    (Sn := fun N t => dsum (fun d => X.T (vp r.x2 r.y1 r.y2 t) d) N) (ω := fun N => (X.sE N).2.ωu (M + M))
    (fun _ _ => eqv_refl _) (fun N => uci_vpEnt (X.sE N).2 (vpB hM) M)
  exact ⟨_, uci_mulc (uci_mulB (uci_vpEnt E (vpB hM) M) (uci_mulc u X.κ)) cI⟩

/-- Each term is uniformly continuous. -/
def tRAU {h h' : Cx → Cx} (E : Ent h h') {r : Rct} {M : Nat} (hM : r.Bd M) (d : Nat) :
    (ω : Nat → Nat) ×' UCI (X.tRA h r d) M ω :=
  ⟨_, uci_mulc (uci_mulB (uci_vpEnt E (vpB hM) M) (uci_mulc (uci_vpEnt (X.TE d) (vpB hM) M) X.κ)) cI⟩

/-- **The archimedean part is uniformly continuous.** -/
theorem gRA_uci {h h' : Cx → Cx} (E : Ent h h') {r : Rct} {M c : Nat} (hM : r.Bd M) (hx2 : Q.Le X.σ r.x2)
    (hc : X.lowK (X.rad M) ≤ c) : ∃ ω, UCI (X.gRA h r hx2) M ω := by
  obtain ⟨_, ud⟩ := X.dRA_uci E hM hx2
  have u0 := vp_uci (ucs_wFh (E.holo hM) (X.G.holo hM) (2 * (2 * c + 1) + 1 + 1)).2 (Q.le_of_lt r.hx) (Q.le_refl _) M
  refine ⟨_, uci_congr (uci_add u0 ud) fun t => ?_⟩
  refine eqv_trans (add_respects (X.rt_ptA (h := h) hM hx2 hc t) (eqv_refl _)) ?_
  exact CE.eqv [X.gRA h r hx2 t, X.dRA h r hx2 t] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (e2 := .var 0) (fun v => by cering) (fun v => by cering)

theorem rtdiffA (H D S κ : Cx) :
    Eqv (H * (D * κ) * cI + -(H * (S * κ) * cI)) (H * ((S + -D) * (κ * -cI))) :=
  CE.eqv [H, D, S, κ] (e1 := .add (.mul (.mul (.var 0) (.mul (.var 1) (.var 3))) .ci)
      (.neg (.mul (.mul (.var 0) (.mul (.var 2) (.var 3))) .ci)))
    (e2 := .mul (.var 0) (.mul (.add (.var 2) (.neg (.var 1))) (.mul (.var 3) (.neg .ci))))
    (fun v => by cering) (fun v => by cering)

/-- The constant of the tail bound: `|h| ≤ B`, tail `≤ 2/(k+1)`, `‖κ·(−i)‖ ≤ cxM`. -/
abbrev rtCA (B : Nat) (κ : Cx) (k : Nat) : Q := mq B * ((invSucc k + invSucc k) * mq (cxM (κ * -cI)))

/-- **The series and the integral interchanged**, with an explicit tail past `dμ(k)`. -/
theorem rt_interA {h h' : Cx → Cx} (E : Ent h h') {r : Rct} {M : Nat} (hM : r.Bd M) (hx2 : Q.Le X.σ r.x2)
    {ω : Nat → Nat} (ud : UCI (X.dRA h r hx2) M ω) (k N : Nat) (hN : dμ X.K X.j k ≤ N) :
    R.Le (norm (intI _ ud hM.y1 hM.y2 + -dsum (fun d => intI _ (X.tRAU E hM d).2 hM.y1 hM.y2) N))
      (R.ofQ (rtCA (E.B (M + M)) X.κ k) * R.ofQ (Q.abs (r.y2 - r.y1)) +
        R.ofQ (rtCA (E.B (M + M)) X.κ k) * R.ofQ (Q.abs (r.y2 - r.y1))) := by
  have hF : ∀ d, UCI (X.tRA h r d) M ((X.tRAU E hM d).1) := fun d => (X.tRAU E hM d).2
  have eS := intI_dsum hF hM.y1 hM.y2 N
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm eS)))) ?_
  refine intI_sub_bd ud (uci_dsum hF N) hM.y1 hM.y2 (Q.le_of_lt r.hy)
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
      (ofInt_nonneg _)))) (fun y _ _ => ?_)
  have e1 := rtsum_alg (h (vp r.x2 r.y1 r.y2 y)) (ofR (R.ofQ 0)) X.κ (X.T (vp r.x2 r.y1 r.y2 y)) N
  have e2 := rtdiffA (h (vp r.x2 r.y1 r.y2 y)) (dLim (X.T (vp r.x2 r.y1 r.y2 y)) (X.Tb (vp r.x2 r.y1 r.y2 y) (R.ofQ_le hx2)))
    (dsum (X.T (vp r.x2 r.y1 r.y2 y)) N) X.κ
  have hd := dLim_spec (X.Tb (vp r.x2 r.y1 r.y2 y) (R.ofQ_le hx2)) k N hN
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects e1)) e2))
    (R.le_trans (norm_mul_le_of (E.bF (M + M) _ (vpB hM y))) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (norm_mul_le _ _) (rmul_le2 hd (norm_le_cxM (X.κ * -cI))
        (R.ofQ_le (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))) (norm_nonneg _)))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.const (mq (E.B (M + M)))) (.mul (.const (invSucc k + invSucc k))
      (.const (mq (cxM (X.κ * -cI))))))
    (e2 := .const (rtCA (E.B (M + M)) X.κ k)) fun _ => Q.eqv_refl _

/-- **The explicit formula in contour form for an abstract system.** For an entire `h` even about `c/2`, a rectangle
symmetric about `c/2` reaching `Re w ≥ σ`, a bottom edge where `|F| ≥ 1/(c+1)` and `(L/64)‖F′/F‖ ≤ M_q`, and
`|h| ≤ H_b` there: `|F| ≥ 1/(c+1)` on the whole boundary, and for every `k`, `N ≥ dμ(k)`,
`‖∮ h F′/F − 2(∫ h Gm i − Σ_{d ≤ N} ∫ h κ T_d i)‖ ≤ 2(2 H_b (64/L) M_q |x₂ − x₁| + 2 C_k |y₂ − y₁|)`. -/
theorem expl_contA {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (ofR (R.ofQ X.c) + -z)) (h z)) (r : Rct)
    (hxs : Q.Eqv (X.c - r.x2) r.x1) (hxs' : Q.Eqv (X.c - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) (hx2 : Q.Le X.σ r.x2)
    {M c : Nat} (hM : r.Bd M) (hc : X.lowK (X.rad M) ≤ c)
    (hbot : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (X.F (hp r.y1 r.x1 r.x2 t))))
    {Lp : Nat} {Mq : Q} (hMq0 : Q.Le 0 Mq)
    (hlog : ∀ t (a : Apart0 (X.F (hp r.y1 r.x1 r.x2 t))),
      R.Le (R.ofQ (invSucc (16 * 3 + 15) * mq (Lp + 1)) * norm (X.F' (hp r.y1 r.x1 r.x2 t) * inv _ a)) (R.ofQ Mq))
    {Hb : Q} (hHb0 : Q.Le 0 Hb) (hHb : ∀ t, R.Le (norm (h (hp r.y1 r.x1 r.x2 t))) (R.ofQ Hb)) :
    BdLowF r X.F c ∧ ∃ ω, ∃ ug : UCI (X.gRA h r hx2) M ω, ∀ k N, dμ X.K X.j k ≤ N →
      R.Le (norm (windh (E.holo hM) (X.G.holo hM) (2 * (2 * c + 1) + 1 + 1) hM +
          -((intI _ ug hM.y1 hM.y2 + -dsum (fun d => intI _ (X.tRAU E hM d).2 hM.y1 hM.y2) N) +
            (intI _ ug hM.y1 hM.y2 + -dsum (fun d => intI _ (X.tRAU E hM d).2 hM.y1 hM.y2) N))))
        ((R.ofQ (Hb * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1) + Hb * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1)) +
          (R.ofQ (rtCA (E.B (M + M)) X.κ k) * R.ofQ (Q.abs (r.y2 - r.y1)) +
            R.ofQ (rtCA (E.B (M + M)) X.κ k) * R.ofQ (Q.abs (r.y2 - r.y1)))) +
         (R.ofQ (Hb * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1) + Hb * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1)) +
          (R.ofQ (rtCA (E.B (M + M)) X.κ k) * R.ofQ (Q.abs (r.y2 - r.y1)) +
            R.ofQ (rtCA (E.B (M + M)) X.κ k) * R.ofQ (Q.abs (r.y2 - r.y1))))) := by
  have hb := edgeBot_bdH E X.G hM hMq0 hHb0 hHb hbot hlog
  obtain ⟨_, ug⟩ := X.gRA_uci E hM hx2 hc
  obtain ⟨_, ud⟩ := X.dRA_uci E hM hx2
  refine ⟨X.bdlow hM hxs hxs' hys hx2 hc hbot, _, ug,
    fun k N hN => explc_bd (X.windh_symA E hh hxs hxs' hys hys' hM _) hb ?_⟩
  have es : Eqv (edgeRt E X.G hM (2 * (2 * c + 1) + 1 + 1)) (intI _ ug hM.y1 hM.y2 + -intI _ ud hM.y1 hM.y2) :=
    eqv_trans (intI_congr _ (uci_add ug (uci_neg ud)) _ _ _ _ (X.rt_ptA hM hx2 hc))
      (eqv_trans (intI_add ug (uci_neg ud) _ _ _) (add_respects (eqv_refl _) (intI_neg ud (uci_neg ud) _ _)))
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (rtcomb_alg _ _ _ _ es)) (norm_neg _))
    (X.rt_interA E hM hx2 ud k N hN)

end ExplSys

section LamEven

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsT P v) (ofR (R.ofQ 1)))

theorem LDr_cx {j : Nat} {w : Cx} (hw : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) :
    LDr j (cxM w + 1) w :=
  ⟨hw, R.le_mq_up (norm_le_cxM w) (Nat.le_succ _)⟩

/-- The archimedean part of `Λ′/Λ` for even `χ`: `log(N/π) + ψ(w)`, written as `−cPN + Γ′/Γ`. -/
abbrev lamGm (j : Nat) (w : Cx) (hw : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) : Cx :=
  -(ofR (R.ofQ 1) * cPN P) + GamD 1 (cxM w + 1) w (LDr_gd (LDr_cx hw)).1 (LDr_gd (LDr_cx hw)).2 *
    inv _ (lamWG (LDr_cx hw))

include h0 hz hev hfib hneg hcm h1 hε in
/-- **`Λ(s, χ)` for an even real character is an explicit-formula system**, with the arithmetic terms
`2·χ(d+1)Λ(d+1)(d+1)^{−2w}` on `Re w ≥ σ_j`. -/
def lamSys (j : Nat) : ExplSys where
  F := LamE P v hb
  F' := LamE' P v hb
  G := lamEnt P v hb
  c := invSucc 1
  cB := 1
  hcB := hfQ_absL
  refl := lamE_refl P v hb hε
  refl' := lamE'_refl P v hb hε
  σ := sigP j + invSucc (2 * j + 1)
  lowK S := lamKu P j S
  low S _ hre hn := lamE_low P v hb h0 hz hev hfib hneg hcm h1 (S := S) ⟨hre, R.le_mq_up hn (Nat.le_succ _)⟩
  K := 2 * (8 * j + 8)
  j := 2 * j + 1
  T w d := lamTa (aN P v) (w + w) d
  T' _ := _
  TE d := (tEnt (cEv (aN P v)) d).congrF fun w => tE_lam (aN P v) w d
  Tb _ hw := lamTa_bound (aN_bd P v hb) (zhalf_of hw)
  κ := ofR (R.ofQ 2)
  Gm := lamGm P j
  arith w hw _ := eqv_trans (mul_respects (eqv_refl _) (inv_resp (eqv_refl _) _ _))
    (lam_logd_unc P v hb h0 hz hev hfib hneg hcm h1 (LDr_cx hw) (norm_le_cxM w))

end LamEven

section LamOdd

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsO P v) (ofR (R.ofQ 1)))

theorem LDo_cx {j : Nat} {w : Cx} (hw : R.Le (R.ofQ (SigO j)) w.re) :
    LDo j (cxM w + 1) w :=
  ⟨hw, R.le_mq_up (norm_le_cxM w) (Nat.le_succ _)⟩

/-- The archimedean part of `Λ′/Λ` for odd `χ`: `log(N/π) + ψ(w)`, written as `−cPN + Γ′/Γ`. -/
abbrev lamGmO (j : Nat) (w : Cx) (hw : R.Le (R.ofQ (SigO j)) w.re) : Cx :=
  -(ofR (R.ofQ 1) * cPN P) + GamD 1 (cxM w + 1) w (LDo_gd (LDo_cx hw)).1 (LDo_gd (LDo_cx hw)).2 *
    inv _ (lamWGo (LDo_cx hw))

include h0 hodd hfib hnegO hcm h1 hε in
/-- **`Λ(s, χ)` for an odd real character is an explicit-formula system**, with the arithmetic terms
`2·χ(d+1)Λ(d+1)(d+1)^{−(2w−1)}` on `Re w ≥ σ_j`. -/
def lamSysO (j : Nat) : ExplSys where
  F := LamOE P v hb
  F' := LamOE' P v hb
  G := lamOEnt P v hb
  c := mq 3 * invSucc 1
  cB := 2
  hcB := hf3Q_abs
  refl := lamOE_refl P v hb hε
  refl' := lamOE'_refl P v hb hε
  σ := SigO j
  lowK S := lamKu P j S
  low S _ hre hn := lamOE_low P v hb h0 hodd hfib hnegO hcm h1 (S := S) ⟨hre, R.le_mq_up hn (Nat.le_succ _)⟩
  K := 2 * (8 * j + 8)
  j := 2 * j + 1
  T w d := lamTa (aN P v) (w + w + m1c) d
  T' _ := _
  TE d := (tEnt (cOd (aN P v)) d).congrF fun w => tEo_lam (aN P v) w d
  Tb _ hw := lamTa_bound (aN_bd P v hb) (zhalf_odd hw)
  κ := ofR (R.ofQ 2)
  Gm := lamGmO P j
  arith w hw _ := eqv_trans (mul_respects (eqv_refl _) (inv_resp (eqv_refl _) _ _))
    (lamO_logd_unc P v hb h0 hodd hfib hnegO hcm h1 (LDo_cx hw) (norm_le_cxM w))

end LamOdd

end Cx

end TDLean.Constructive
