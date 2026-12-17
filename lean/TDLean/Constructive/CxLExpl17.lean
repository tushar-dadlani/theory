/-
  TDLean.Constructive.CxLExpl17 -- **W1385: the right edge of the explicit formula split into its `Γ` part and its
  arithmetic part** (move 21, explicit formula, step E5f).

  UNCONDITIONAL. The right edge of the explicit-formula contour carries `h(w)·Λ′/Λ(w)` with
  `Λ′/Λ = log(N/π) + ψ(w) − 2 Σ χ(n)Λ(n)n^{−2w}` (W1369; `n^{−(2w−1)}` for odd `χ`, W1370). To integrate the two
  parts separately each must be uniformly continuous in the height `t` of `w = x₂ + it`. Here:
  * **`Cx.uci_dLim`**: a `DBound` series `Σ fₙ(t)` (bound uniform in `t`) is uniformly continuous in `t` as soon as
    its partial sums are, with an explicit modulus: the tail is `≤ 2/(k+1)` past `dμ K j k` for every `t`;
  * `Cx.tE`/`Cx.tEnt`/**`Cx.sEnt`**: the terms `c(d)·e^{(−2 log(d+1)) w}` and every partial sum are entire
    (`Cx.paEEnt`, `Cx.Ent.add`); with `c = a·Λ` they are the terms at `s = 2w` (`Cx.tE_lam`), with `c = a·Λ·(d+1)`
    those at `s = 2w − 1` (`Cx.tEo_lam`);
  * **`Cx.uci_dEdge`**, **`Cx.uci_dEdgeO`**: `t ↦ Σ a(n)Λ(n)n^{−s(x₂+it)}` is uniformly continuous on the edge;
  * `Cx.gRt`, `Cx.dRt` (odd: `Cx.gRtO`, `Cx.dRtO`): the `Γ` part `h(w)(log(N/π) + ψ(w))·i` and the arithmetic part
    `h(w)·2Σ χ(n)Λ(n)n^{−s}·i` of the integrand; `Cx.rt_pt`: the edge integrand `h·Λ′·kern(Λ)·i` is their
    difference (the kernel is `1/Λ` there by the uniform lower bound of W1380); both parts are uniformly continuous
    (`Cx.dRt_uci`, and `Cx.gRt_uci` as the difference of two uniformly continuous functions, so no continuity of
    the digamma function is needed separately);
  * **`Cx.rt_split`**, **`Cx.rt_splitO`**: **`∫_right h Λ′/Λ = ∫ h(w)(log(N/π) + ψ(w)) i dt − ∫ h(w)·2Σ χ(n)Λ(n)n^{−s} i dt`**.
  The interchange of the series and the integral in the second term is the next step.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl16
import TDLean.Constructive.CxPsiResA
import TDLean.Constructive.CxSpecWt
import TDLean.Constructive.CxUciBd
import TDLean.Constructive.CxRectCIF
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `5/(5k+5) = 1/(k+1)`. -/
theorem inv5_eqv (k : Nat) :
    Q.Eqv (invSucc (5 * k + 4) + invSucc (5 * k + 4) + invSucc (5 * k + 4) + invSucc (5 * k + 4) + invSucc (5 * k + 4))
      (invSucc k) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring

/-- **A uniformly bounded Dirichlet-type series with uniformly continuous partial sums is uniformly continuous.** -/
theorem uci_dLim {f : R → Nat → Cx} {K j M : Nat} (hf : ∀ t, DBound (f t) K j) {Sn : Nat → R → Cx}
    {ω : Nat → Nat → Nat} (hS : ∀ N t, Eqv (Sn N t) (dsum (f t) N)) (hSu : ∀ N, UCI (Sn N) M (ω N)) :
    UCI (fun t => dLim (f t) (hf t)) M (fun k => ω (dμ K j (5 * k + 4)) (5 * k + 4)) := by
  intro k x y hx hy hxy
  obtain ⟨N, hN⟩ : ∃ N, N = dμ K j (5 * k + 4) := ⟨_, rfl⟩
  have ex := dLim_spec (hf x) (5 * k + 4) N (by omega)
  have ey := dLim_spec (hf y) (5 * k + 4) N (by omega)
  have es := hSu N (5 * k + 4) x y hx hy (by rw [hN]; exact hxy)
  have es' : R.Le (norm (dsum (f x) N + -dsum (f y) N)) (R.ofQ (invSucc (5 * k + 4))) :=
    R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (hS N x)) (neg_respects (eqv_symm (hS N y))))) es
  have e : Eqv (dLim (f x) (hf x) + -dLim (f y) (hf y))
      (-(dsum (f x) N + -dLim (f x) (hf x)) + (dsum (f x) N + -dsum (f y) N) +
        (dsum (f y) N + -dLim (f y) (hf y))) :=
    CE.eqv [dLim (f x) (hf x), dLim (f y) (hf y), dsum (f x) N, dsum (f y) N]
      (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 3))))
        (.add (.var 3) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering)
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) ex) es')) ey) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.const (invSucc (5 * k + 4) + invSucc (5 * k + 4))) (.const (invSucc (5 * k + 4))))
      (.const (invSucc (5 * k + 4) + invSucc (5 * k + 4)))) (e2 := .const (invSucc k)) fun _ => by
    simp only [RE.ev]; exact Q.eqv_trans (by unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring)
      (inv5_eqv k)

/-! ## The terms and the partial sums as entire functions of `w` -/

/-- The exponent `−2 log(d+1)` of `(d+1)^{−2w} = e^{cw}`. -/
abbrev gwcL (d : Nat) : Cx := ofR (R.ofQ (-mq 2)) * ofR (R.lnat d)

/-- `c(d)·e^{(−2 log(d+1)) w}`. -/
abbrev tE (c : Nat → Cx) (d : Nat) (w : Cx) : Cx := c d * paE (gwcL d) w

/-- The term is entire. -/
def tEnt (c : Nat → Cx) (d : Nat) :=
  Ent.mul (Ent.cst (c d) (norm_le_cxM _)) (paEEnt (gwcL d) (norm_le_cxM (gwcL d)))

/-- **Every partial sum is entire.** -/
def sEnt (c : Nat → Cx) : (N : Nat) → (F' : Cx → Cx) × Ent (fun w => dsum (fun d => tE c d w) N) F'
  | 0 => ⟨_, tEnt c 0⟩
  | N + 1 => ⟨_, (sEnt c N).2.add (tEnt c (N + 1))⟩

/-- The coefficients for `s = 2w`: `a(d)Λ(d+1)`. -/
abbrev cEv (a : Nat → Cx) (d : Nat) : Cx := a d * ofR (R.vonM (d + 1))

/-- The coefficients for `s = 2w − 1`: `a(d)Λ(d+1)(d+1)`. -/
abbrev cOd (a : Nat → Cx) (d : Nat) : Cx := a d * ofR (R.vonM (d + 1)) * npow m1c d

theorem npow2w_alg (w L : Cx) : Eqv (-((w + w) * L)) (ofR (R.ofQ (-mq 2)) * L * w) :=
  CE.eqv [w, L] (e1 := .neg (.mul (.add (.var 0) (.var 0)) (.var 1))) (e2 := .mul (.mul (.const (-mq 2)) (.var 1)) (.var 0))
    (fun v => by cering) (fun v => by cering)

/-- `(d+1)^{−2w} = e^{(−2 log(d+1)) w}`. -/
theorem npow2_paE (w : Cx) (d : Nat) : Eqv (npow (w + w) d) (paE (gwcL d) w) :=
  eqv_trans (exp_respects (npow2w_alg w _)) (paE_eqv _ _)

/-- **The entire term is the twisted von Mangoldt term at `s = 2w`.** -/
theorem tE_lam (a : Nat → Cx) (w : Cx) (d : Nat) : Eqv (tE (cEv a) d w) (lamTa a (w + w) d) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_symm (npow2_paE w d))) (mul_assoc _ _ _)

theorem npowo_alg (w c L : Cx) : Eqv (-((w + w + c) * L)) (-((w + w) * L) + -(c * L)) :=
  CE.eqv [w, c, L] (e1 := .neg (.mul (.add (.add (.var 0) (.var 0)) (.var 1)) (.var 2)))
    (e2 := .add (.neg (.mul (.add (.var 0) (.var 0)) (.var 2))) (.neg (.mul (.var 1) (.var 2))))
    (fun v => by cering) (fun v => by cering)

theorem tEo_alg (A V Q P : Cx) : Eqv (A * V * Q * P) (A * (V * (P * Q))) :=
  CE.eqv [A, V, Q, P] (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
    (e2 := .mul (.var 0) (.mul (.var 1) (.mul (.var 3) (.var 2)))) (fun v => by cering) (fun v => by cering)

/-- **The entire term is the twisted von Mangoldt term at `s = 2w − 1`.** -/
theorem tEo_lam (a : Nat → Cx) (w : Cx) (d : Nat) : Eqv (tE (cOd a) d w) (lamTa a (w + w + m1c) d) := by
  have e : Eqv (npow (w + w + m1c) d) (paE (gwcL d) w * npow m1c d) :=
    eqv_trans (exp_respects (npowo_alg w m1c _)) (eqv_trans (exp_add _ _) (mul_respects (npow2_paE w d) (eqv_refl _)))
  exact eqv_trans (tEo_alg _ _ _ _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm e)))

/-! ## Along a vertical edge -/

/-- **An entire function is uniformly continuous along a vertical segment in a disk.** -/
theorem uci_vpEnt {F F' : Cx → Cx} (E : Ent F F') {S : Nat} {x a b : Q} (hB : ∀ t, Ball S (vp x a b t)) (M : Nat) :
    UCI (fun t => F (vp x a b t)) M (E.ωu S) := fun k t t' _ _ h =>
  E.uc S k _ _ (hB t) (hB t') (R.le_trans (norm_vp_sub _ _ _ t t') h)

/-- The modulus of the series along the edge. -/
abbrev ωDe (c : Nat → Cx) (j S : Nat) (k : Nat) : Nat :=
  (sEnt c (dμ (2 * (8 * j + 8)) (2 * j + 1) (5 * k + 4))).2.ωu S (5 * k + 4)

/-- **`t ↦ Σ a(n)Λ(n)n^{−s(x + it)}` is uniformly continuous** along a vertical segment in a disk, for any
`s(w)` in `Re s ≥ 1 + 1/(j+1)` whose terms are those of an entire partial sum with coefficients `c`. -/
theorem uci_dEdgeG {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) {j S : Nat} {x y1 y2 : Q}
    (c : Nat → Cx) (sw : Cx → Cx) (hT : ∀ d w, Eqv (tE c d w) (lamTa a (sw w) d))
    (hz : ∀ t, ZHalf j (sw (vp x y1 y2 t))) (hB : ∀ t, Ball S (vp x y1 y2 t)) (M : Nat) :
    UCI (fun t => dLim (lamTa a (sw (vp x y1 y2 t))) (lamTa_bound ha (hz t))) M (ωDe c j S) := by
  have hS : ∀ N t, Eqv (dsum (fun d => tE c d (vp x y1 y2 t)) N) (dsum (lamTa a (sw (vp x y1 y2 t))) N) :=
    fun N _ => dsum_respects (fun d => hT d _) N
  have hSu : ∀ N, UCI (fun t => dsum (fun d => tE c d (vp x y1 y2 t)) N) M ((sEnt c N).2.ωu S) :=
    fun N => uci_vpEnt (sEnt c N).2 hB M
  exact uci_dLim (f := fun t => lamTa a (sw (vp x y1 y2 t))) (fun t => lamTa_bound ha (hz t))
    (Sn := fun N t => dsum (fun d => tE c d (vp x y1 y2 t)) N) (ω := fun N => (sEnt c N).2.ωu S) hS hSu

/-- **`t ↦ Σ a(n)Λ(n)n^{−2(x + it)}` is uniformly continuous** on `Re w = x ≥ σ_j` (within a disk). -/
theorem uci_dEdge {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) {j S : Nat} {x y1 y2 : Q}
    (hx : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) (R.ofQ x)) (hB : ∀ t, Ball S (vp x y1 y2 t)) (M : Nat) :
    UCI (fun t => dLim (lamTa a (vp x y1 y2 t + vp x y1 y2 t)) (lamTa_bound ha (zhalf_of (w := vp x y1 y2 t) hx)))
      M (ωDe (cEv a) j S) :=
  uci_dEdgeG ha (cEv a) (fun w => w + w) (fun d w => tE_lam a w d) (fun t => zhalf_of (w := vp x y1 y2 t) hx) hB M

/-- **`t ↦ Σ a(n)Λ(n)n^{−(2(x + it) − 1)}` is uniformly continuous** on `Re w = x ≥ σ°_j`. -/
theorem uci_dEdgeO {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) {j S : Nat} {x y1 y2 : Q}
    (hx : R.Le (R.ofQ (SigO j)) (R.ofQ x)) (hB : ∀ t, Ball S (vp x y1 y2 t)) (M : Nat) :
    UCI (fun t => dLim (lamTa a (vp x y1 y2 t + vp x y1 y2 t + m1c)) (lamTa_bound ha (zhalf_odd (w := vp x y1 y2 t) hx)))
      M (ωDe (cOd a) j S) :=
  uci_dEdgeG ha (cOd a) (fun w => w + w + m1c) (fun d w => tEo_lam a w d) (fun t => zhalf_odd (w := vp x y1 y2 t) hx) hB M

/-- A constant factor on the right keeps uniform continuity. -/
theorem uci_mulc {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) (c : Cx) :
    UCI (fun t => f t * c) M (fun k => ω (cxM c * (k + 1))) :=
  uci_congr (uci_cmul c hf) fun t => mul_comm _ _

/-! ## The right edge split into its `Γ` part and its arithmetic part (even `χ`) -/

/-- The right edge lies in `LDr j (S₀ + 1)`, `S₀ = cxM(1/2) + 2M`. -/
theorem vpLD {r : Rct} {M j : Nat} (hM : r.Bd M) (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2) (t : R) :
    LDr j (cxM hf + (M + M) + 1) (vp r.x2 r.y1 r.y2 t) :=
  ⟨R.ofQ_le hx2, R.le_mq_up (in_norm_le hM (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t)) (by omega)⟩

theorem vpS {r : Rct} {M : Nat} (hM : r.Bd M) (t : R) : R.Le (norm (vp r.x2 r.y1 r.y2 t)) (R.ofQ (mq (cxM hf + (M + M)))) :=
  R.le_mq_up (in_norm_le hM (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t)) (by omega)

theorem vpB {r : Rct} {M : Nat} (hM : r.Bd M) (t : R) : Ball (M + M) (vp r.x2 r.y1 r.y2 t) :=
  in_norm_le hM (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t)

/-- **The `Γ` part of the right-edge integrand**: `h(w)·(log(N/π) + ψ(w))·i` at `w = x₂ + it`. -/
abbrev gRt (P : Nat) (h : Cx → Cx) {r : Rct} {M j : Nat} (hM : r.Bd M)
    (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2) (t : R) : Cx :=
  h (vp r.x2 r.y1 r.y2 t) * (-(ofR (R.ofQ 1) * cPN P) +
    GamD 1 (cxM hf + (M + M) + 1) (vp r.x2 r.y1 r.y2 t) (LDr_gd (vpLD hM hx2 t)).1 (LDr_gd (vpLD hM hx2 t)).2 *
      inv _ (lamWG (vpLD hM hx2 t))) * cI

/-- **The arithmetic part of the right-edge integrand**: `h(w)·2 Σ a(n)Λ(n)n^{−2w}·i`. -/
abbrev dRt {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (h : Cx → Cx) (r : Rct) {j : Nat}
    (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2) (t : R) : Cx :=
  h (vp r.x2 r.y1 r.y2 t) *
    (dLim (lamTa a (vp r.x2 r.y1 r.y2 t + vp r.x2 r.y1 r.y2 t))
      (lamTa_bound ha (zhalf_of (w := vp r.x2 r.y1 r.y2 t) (R.ofQ_le hx2))) * ofR (R.ofQ 2)) * cI

/-- **The arithmetic part is uniformly continuous.** -/
theorem dRt_uci {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) {h h' : Cx → Cx} (E : Ent h h')
    {r : Rct} {M j : Nat} (hM : r.Bd M) (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2) :
    ∃ ω, UCI (dRt ha h r hx2) M ω :=
  ⟨_, uci_mulc (uci_mulB (uci_vpEnt E (vpB hM) M)
    (uci_mulc (uci_dEdge ha (R.ofQ_le hx2) (vpB hM) M) (ofR (R.ofQ 2)))) cI⟩

theorem rtsplit_alg (H Y Z c : Cx) : Eqv (H * (Y + -Z) * c) (H * Y * c + -(H * Z * c)) :=
  CE.eqv [H, Y, Z, c] (e1 := .mul (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (.var 3))
    (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.neg (.mul (.mul (.var 0) (.var 2)) (.var 3))))
    (fun v => by cering) (fun v => by cering)

section Even

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1)))

include h0 hz hev hfib hneg hcm h1 in
/-- **The right-edge integrand, pointwise**: `h·Λ′·kern(Λ)·i = h(log(N/π) + ψ)·i − h·2Σχ(n)Λ(n)n^{−2w}·i`. -/
theorem rt_pt {h : Cx → Cx} {r : Rct} {M j c : Nat} (hM : r.Bd M)
    (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2) (hc : lamKu P j (cxM hf + (M + M)) ≤ c) (t : R) :
    Eqv (wFh h (LamE P v hb) (LamE' P v hb) (2 * (2 * c + 1) + 1 + 1) (vp r.x2 r.y1 r.y2 t) * cI)
      (gRt P h hM hx2 t + -dRt (aN_bd P v hb) h r hx2 t) := by
  have hw := vpLD (j := j) hM hx2 t
  have low : R.Le (R.ofQ (invSucc c)) (norm (LamE P v hb (vp r.x2 r.y1 r.y2 t))) :=
    R.le_trans (R.ofQ_le (invSucc_anti hc)) (lamE_low_rt P v hb h0 hz hev hfib hneg hcm h1 hM hx2 t)
  have ek := kern0_inv (E' := 2 * (2 * c + 1) + 1) (Nat.le_refl _) low
  have eL := lam_logd_unc P v hb h0 hz hev hfib hneg hcm h1 hw (vpS hM t)
  have e1 : Eqv (LamE' P v hb (vp r.x2 r.y1 r.y2 t) * kern 0 0 (2 * (2 * c + 1) + 1 + 1) (LamE P v hb (vp r.x2 r.y1 r.y2 t)))
      (LamE' P v hb (vp r.x2 r.y1 r.y2 t) * inv _ (lamE_apart P v hb h0 hz hev hfib hneg hcm h1 hw)) :=
    mul_respects (eqv_refl _) (eqv_trans ek (inv_resp (eqv_refl _) _ _))
  exact eqv_trans (mul_respects (mul_respects (eqv_refl _) (eqv_trans e1 eL)) (eqv_refl _)) (rtsplit_alg _ _ _ _)

include h0 hz hev hfib hneg hcm h1 in
/-- **E5f: the right edge in arithmetic form.** For any uniform-continuity data of the two parts,
`∫_right h Λ′/Λ = ∫ h(w)(log(N/π) + ψ(w)) i dt − ∫ h(w)·2Σ χ(n)Λ(n)n^{−2w} i dt`. -/
theorem rt_split {h h' : Cx → Cx} (E : Ent h h') {r : Rct} {M j c : Nat} (hM : r.Bd M)
    (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2) (hc : lamKu P j (cxM hf + (M + M)) ≤ c)
    {ω1 ω2 : Nat → Nat} (ug : UCI (gRt P h hM hx2) M ω1) (ud : UCI (dRt (aN_bd P v hb) h r hx2) M ω2) :
    Eqv (edgeRt E (lamEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1))
      (intI _ ug hM.y1 hM.y2 + -intI _ ud hM.y1 hM.y2) :=
  eqv_trans (intI_congr _ (uci_add ug (uci_neg ud)) _ _ _ _
      (rt_pt P v hb h0 hz hev hfib hneg hcm h1 hM hx2 hc))
    (eqv_trans (intI_add ug (uci_neg ud) _ _ _) (add_respects (eqv_refl _) (intI_neg ud (uci_neg ud) _ _)))

include v hb h0 hz hev hfib hneg hcm h1 in
/-- **The `Γ` part is uniformly continuous** (it differs from the edge integrand by the arithmetic part). -/
theorem gRt_uci {h h' : Cx → Cx} (E : Ent h h') {r : Rct} {M j c : Nat} (hM : r.Bd M)
    (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2) (hc : lamKu P j (cxM hf + (M + M)) ≤ c) :
    ∃ ω, UCI (gRt P h hM hx2) M ω := by
  obtain ⟨_, ud⟩ := dRt_uci (aN_bd P v hb) E hM hx2
  have u0 := vp_uci (ucs_wFh (E.holo hM) ((lamEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1)).2
    (Q.le_of_lt r.hx) (Q.le_refl _) M
  refine ⟨_, uci_congr (uci_add u0 ud) fun t => ?_⟩
  have e := rt_pt P v hb h0 hz hev hfib hneg hcm h1 (h := h) hM hx2 hc t
  refine eqv_trans (add_respects e (eqv_refl _)) ?_
  exact CE.eqv [gRt P h hM hx2 t, dRt (aN_bd P v hb) h r hx2 t] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (e2 := .var 0) (fun v => by cering) (fun v => by cering)

end Even


/-! ## The right edge split (odd `χ`, `s = 2w − 1`) -/

theorem vpLDo {r : Rct} {M j : Nat} (hM : r.Bd M) (hx2 : Q.Le (SigO j) r.x2) (t : R) :
    LDo j (cxM hf3 + (M + M) + 1) (vp r.x2 r.y1 r.y2 t) :=
  ⟨R.ofQ_le hx2, R.le_mq_up (in_norm_le hM (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t)) (by omega)⟩

theorem vpSo {r : Rct} {M : Nat} (hM : r.Bd M) (t : R) :
    R.Le (norm (vp r.x2 r.y1 r.y2 t)) (R.ofQ (mq (cxM hf3 + (M + M)))) :=
  R.le_mq_up (in_norm_le hM (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t)) (by omega)

/-- The `Γ` part of the right-edge integrand (odd `χ`). -/
abbrev gRtO (P : Nat) (h : Cx → Cx) {r : Rct} {M j : Nat} (hM : r.Bd M) (hx2 : Q.Le (SigO j) r.x2) (t : R) : Cx :=
  h (vp r.x2 r.y1 r.y2 t) * (-(ofR (R.ofQ 1) * cPN P) +
    GamD 1 (cxM hf3 + (M + M) + 1) (vp r.x2 r.y1 r.y2 t) (LDo_gd (vpLDo hM hx2 t)).1 (LDo_gd (vpLDo hM hx2 t)).2 *
      inv _ (lamWGo (vpLDo hM hx2 t))) * cI

/-- The arithmetic part of the right-edge integrand (odd `χ`): `h(w)·2 Σ a(n)Λ(n)n^{−(2w−1)}·i`. -/
abbrev dRtO {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (h : Cx → Cx) (r : Rct) {j : Nat}
    (hx2 : Q.Le (SigO j) r.x2) (t : R) : Cx :=
  h (vp r.x2 r.y1 r.y2 t) *
    (dLim (lamTa a (vp r.x2 r.y1 r.y2 t + vp r.x2 r.y1 r.y2 t + m1c))
      (lamTa_bound ha (zhalf_odd (w := vp r.x2 r.y1 r.y2 t) (R.ofQ_le hx2))) * ofR (R.ofQ 2)) * cI

theorem dRtO_uci {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) {h h' : Cx → Cx} (E : Ent h h')
    {r : Rct} {M j : Nat} (hM : r.Bd M) (hx2 : Q.Le (SigO j) r.x2) :
    ∃ ω, UCI (dRtO ha h r hx2) M ω :=
  ⟨_, uci_mulc (uci_mulB (uci_vpEnt E (vpB hM) M)
    (uci_mulc (uci_dEdgeO ha (R.ofQ_le hx2) (vpB hM) M) (ofR (R.ofQ 2)))) cI⟩

section Odd

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1)))

include h0 hodd hfib hnegO hcm h1 in
theorem rt_ptO {h : Cx → Cx} {r : Rct} {M j c : Nat} (hM : r.Bd M)
    (hx2 : Q.Le (SigO j) r.x2) (hc : lamKu P j (cxM hf3 + (M + M)) ≤ c) (t : R) :
    Eqv (wFh h (LamOE P v hb) (LamOE' P v hb) (2 * (2 * c + 1) + 1 + 1) (vp r.x2 r.y1 r.y2 t) * cI)
      (gRtO P h hM hx2 t + -dRtO (aN_bd P v hb) h r hx2 t) := by
  have hw := vpLDo (j := j) hM hx2 t
  have low : R.Le (R.ofQ (invSucc c)) (norm (LamOE P v hb (vp r.x2 r.y1 r.y2 t))) :=
    R.le_trans (R.ofQ_le (invSucc_anti hc)) (lamOE_low_rt P v hb h0 hodd hfib hnegO hcm h1 hM hx2 t)
  have ek := kern0_inv (E' := 2 * (2 * c + 1) + 1) (Nat.le_refl _) low
  have eL := lamO_logd_unc P v hb h0 hodd hfib hnegO hcm h1 hw (vpSo hM t)
  have e1 : Eqv (LamOE' P v hb (vp r.x2 r.y1 r.y2 t) *
        kern 0 0 (2 * (2 * c + 1) + 1 + 1) (LamOE P v hb (vp r.x2 r.y1 r.y2 t)))
      (LamOE' P v hb (vp r.x2 r.y1 r.y2 t) * inv _ (lamOE_apart P v hb h0 hodd hfib hnegO hcm h1 hw)) :=
    mul_respects (eqv_refl _) (eqv_trans ek (inv_resp (eqv_refl _) _ _))
  exact eqv_trans (mul_respects (mul_respects (eqv_refl _) (eqv_trans e1 eL)) (eqv_refl _)) (rtsplit_alg _ _ _ _)

include h0 hodd hfib hnegO hcm h1 in
/-- **E5f (odd `χ`)**: `∫_right h Λ′/Λ = ∫ h(log(N/π) + ψ) i dt − ∫ h·2Σ χ(n)Λ(n)n^{−(2w−1)} i dt`. -/
theorem rt_splitO {h h' : Cx → Cx} (E : Ent h h') {r : Rct} {M j c : Nat} (hM : r.Bd M)
    (hx2 : Q.Le (SigO j) r.x2) (hc : lamKu P j (cxM hf3 + (M + M)) ≤ c)
    {ω1 ω2 : Nat → Nat} (ug : UCI (gRtO P h hM hx2) M ω1) (ud : UCI (dRtO (aN_bd P v hb) h r hx2) M ω2) :
    Eqv (edgeRt E (lamOEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1))
      (intI _ ug hM.y1 hM.y2 + -intI _ ud hM.y1 hM.y2) :=
  eqv_trans (intI_congr _ (uci_add ug (uci_neg ud)) _ _ _ _
      (rt_ptO P v hb h0 hodd hfib hnegO hcm h1 hM hx2 hc))
    (eqv_trans (intI_add ug (uci_neg ud) _ _ _) (add_respects (eqv_refl _) (intI_neg ud (uci_neg ud) _ _)))

include v hb h0 hodd hfib hnegO hcm h1 in
theorem gRtO_uci {h h' : Cx → Cx} (E : Ent h h') {r : Rct} {M j c : Nat} (hM : r.Bd M)
    (hx2 : Q.Le (SigO j) r.x2) (hc : lamKu P j (cxM hf3 + (M + M)) ≤ c) :
    ∃ ω, UCI (gRtO P h hM hx2) M ω := by
  obtain ⟨_, ud⟩ := dRtO_uci (aN_bd P v hb) E hM hx2
  have u0 := vp_uci (ucs_wFh (E.holo hM) ((lamOEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1)).2
    (Q.le_of_lt r.hx) (Q.le_refl _) M
  refine ⟨_, uci_congr (uci_add u0 ud) fun t => ?_⟩
  have e := rt_ptO P v hb h0 hodd hfib hnegO hcm h1 (h := h) hM hx2 hc t
  refine eqv_trans (add_respects e (eqv_refl _)) ?_
  exact CE.eqv [gRtO P h hM hx2 t, dRtO (aN_bd P v hb) h r hx2 t] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (e2 := .var 0) (fun v => by cering) (fun v => by cering)

end Odd

end Cx

end TDLean.Constructive
