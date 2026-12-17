/-
  TDLean.Constructive.CxFubini -- **G2 (Hardy): Fubini on a rectangle**.

  For `F` jointly uniformly continuous on `[−M, M]²`,
  `∫ₐᵇ ∫_c^d F(t, v) dv dt = ∫_c^d ∫ₐᵇ F(t, v) dt dv` (`Cx.fubini_rect`): both iterated integrals are within
  `O(1/k)` of the same double Riemann sum.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGaussReal
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ### Complex Riemann sums -/

/-- The left Riemann sum of `g` on `N + 1` equal steps. -/
abbrev RSc (g : R → Cx) (a b : Q) (N : Nat) : Cx :=
  dsum (fun i => g (R.ofQ (R.pt a b N i)) * ofR (R.ofQ (R.step a b N))) N

theorem dsum_re (f : Nat → Cx) : ∀ N, R.Eqv (dsum f N).re (R.sumR (fun i => (f i).re) N)
  | 0 => R.eqv_refl _
  | N + 1 => R.add_respects (dsum_re f N) (R.eqv_refl _)

theorem dsum_im (f : Nat → Cx) : ∀ N, R.Eqv (dsum f N).im (R.sumR (fun i => (f i).im) N)
  | 0 => R.eqv_refl _
  | N + 1 => R.add_respects (dsum_im f N) (R.eqv_refl _)

theorem RSc_re (g : R → Cx) (a b : Q) (N : Nat) : R.Eqv (RSc g a b N).re (R.RS (fun x => (g x).re) a b N) :=
  R.eqv_trans (dsum_re _ N) (R.sumR_congr fun i _ => RE.eqv [(g (R.ofQ (R.pt a b N i))).re, (g (R.ofQ (R.pt a b N i))).im]
    (e1 := .add (.mul (.var 0) (.const (R.step a b N))) (.neg (.mul (.var 1) (.const 0))))
    (e2 := .mul (.var 0) (.const (R.step a b N))) fun v => by qr2)

theorem RSc_im (g : R → Cx) (a b : Q) (N : Nat) : R.Eqv (RSc g a b N).im (R.RS (fun x => (g x).im) a b N) :=
  R.eqv_trans (dsum_im _ N) (R.sumR_congr fun i _ => RE.eqv [(g (R.ofQ (R.pt a b N i))).re, (g (R.ofQ (R.pt a b N i))).im]
    (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const (R.step a b N))))
    (e2 := .mul (.var 1) (.const (R.step a b N))) fun v => by qr2)

/-- **Riemann sums approximate the integral.** -/
theorem intI_RS {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (k N : Nat) (hN : Q.Le (Q.abs (R.step a b N)) (invSucc (ω (2 * k + 1)))) :
    R.Le (norm (intI g hg ha hb + -RSc g a b N))
      (R.ofQ (invSucc k * Q.abs (b - a)) + R.ofQ (invSucc k * Q.abs (b - a))) := by
  have h1 := R.integral_spec (reUCI hg) ha hb k N hN
  have h2 := R.integral_spec (imUCI hg) ha hb k N hN
  change R.Le (R.abs (R.integral (reUCI hg) ha hb + -(RSc g a b N).re) + R.abs (R.integral (imUCI hg) ha hb + -(RSc g a b N).im)) _
  exact R.add_le_add (R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (RSc_re g a b N)))) h1)
    (R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (RSc_im g a b N)))) h2)

/-! ### Finite double sums -/

theorem dsum_swap (G : Nat → Nat → Cx) (M : Nat) : ∀ N,
    Eqv (dsum (fun i => dsum (fun j => G i j) M) N) (dsum (fun j => dsum (fun i => G i j) N) M)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (dsum_swap G M N) (eqv_refl _))
      (eqv_symm (dsum_add' (fun j => dsum (fun i => G i j) N) (fun j => G (N + 1) j) M))

theorem add_mulC (a b s : Cx) : Eqv ((a + b) * s) (a * s + b * s) :=
  eqv_trans (mul_comm _ _) (eqv_trans (mul_add _ _ _) (add_respects (mul_comm _ _) (mul_comm _ _)))

theorem dsum_mulr (f : Nat → Cx) (s : Cx) : ∀ N, Eqv (dsum (fun i => f i * s) N) (dsum f N * s)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (dsum_mulr f s N) (eqv_refl _)) (eqv_symm (add_mulC _ _ _))

theorem dsum_close {f g : Nat → Cx} {c : R} : ∀ N, (∀ i, i ≤ N → R.Le (norm (f i + -g i)) c) →
    R.Le (norm (dsum f N + -dsum g N)) (R.ofQ (mq (N + 1)) * c)
  | 0, h => R.le_trans (h 0 (Nat.le_refl _)) (R.le_of_eqv (RE.eqv [c] (e1 := .var 0) (e2 := .mul (.const (mq (0 + 1))) (.var 0))
      fun v => by qr2))
  | N + 1, h => by
    have ih := dsum_close N (fun i hi => h i (Nat.le_succ_of_le hi))
    refine R.le_of_eqv_of_le (norm_respects (addsub4_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add ih (h (N + 1) (Nat.le_refl _))) (R.le_of_eqv ?_)))
    exact RE.eqv [c] (e1 := .add (.mul (.const (mq (N + 1))) (.var 0)) (.var 0)) (e2 := .mul (.const (mq (N + 1 + 1))) (.var 0))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

/-! ### Joint uniform continuity, and the two iterated integrals -/

/-- **`F` is jointly uniformly continuous on `[−M, M]²`.** -/
def UC2 (F : R → R → Cx) (M : Nat) (ω : Nat → Nat) : Prop :=
  ∀ k t t' v v', R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.abs t') (R.ofQ (mq M)) →
    R.Le (R.abs v) (R.ofQ (mq M)) → R.Le (R.abs v') (R.ofQ (mq M)) →
    R.Le (R.abs (t + -t')) (R.ofQ (invSucc (ω k))) → R.Le (R.abs (v + -v')) (R.ofQ (invSucc (ω k))) →
    R.Le (norm (F t v + -F t' v')) (R.ofQ (invSucc k))

theorem fb_negabs_le (t : R) : R.Le (-R.abs t) t :=
  R.le_trans (R.neg_le_neg (R.le_trans (R.le_abs_self' (-t)) (R.le_of_eqv (R.abs_neg_eqv t))))
    (R.le_of_eqv (RE.eqv [t] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qring))

/-- Clamp onto `[−M, M]`. -/
abbrev clM (M : Nat) (t : R) : R := R.clampQ (-(mq M)) (mq M) t

theorem clM_abs (M : Nat) (t : R) : R.Le (R.abs (clM M t)) (R.ofQ (mq M)) :=
  R.abs_le_of_both (R.clampQ_hi (by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega) _) (R.le_trans (R.neg_le_neg (R.clampQ_lo _ _ _))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(mq M)))) (e2 := .const (mq M)) fun v => by qr2)))

theorem clM_fix {M : Nat} {t : R} (h : R.Le (R.abs t) (R.ofQ (mq M))) : R.Eqv (clM M t) t :=
  R.clampQ_eqv (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq M))) (e2 := .neg (.const (mq M))) fun _ => Q.eqv_refl _))
    (R.le_trans (R.neg_le_neg h) (fb_negabs_le t))) (R.le_trans (R.le_abs_self' t) h)

theorem rabs_zero_le (t : R) (c : Q) (hc : Q.Le 0 c) : R.Le (R.abs (t + -t)) (R.ofQ c) :=
  R.le_trans (R.le_of_eqv (rabs_self_sub t)) (R.ofQ_le hc)

section UC2
variable {F : R → R → Cx} {M : Nat} {ω : Nat → Nat} (hF : UC2 F M ω)

include hF in
theorem uc2_v (t : R) : UCI (fun v => F (clM M t) v) M ω := fun k x y hx hy hxy =>
  hF k _ _ x y (clM_abs M t) (clM_abs M t) hx hy (rabs_zero_le _ _ (invSucc_nonneg _)) hxy

include hF in
theorem uc2_t (v : R) : UCI (fun t => F t (clM M v)) M ω := fun k x y hx hy hxy =>
  hF k x y _ _ hx hy (clM_abs M v) (clM_abs M v) hxy (rabs_zero_le _ _ (invSucc_nonneg _))

include hF in
/-- `F` respects equality on the square. -/
theorem uc2_resp {t t' v v' : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) (ht' : R.Le (R.abs t') (R.ofQ (mq M)))
    (hv : R.Le (R.abs v) (R.ofQ (mq M))) (hv' : R.Le (R.abs v') (R.ofQ (mq M))) (et : R.Eqv t t') (ev : R.Eqv v v') :
    Eqv (F t v) (F t' v') :=
  eqv_of_norm_sub (R.le_of_le_add_small (c := 1) fun k => R.le_trans (hF k t t' v v' ht ht' hv hv'
    (R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects et (R.eqv_refl _)))) (rabs_zero_le _ _ (invSucc_nonneg _)))
    (R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects ev (R.eqv_refl _)))) (rabs_zero_le _ _ (invSucc_nonneg _))))
    (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k)) (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) * invSucc k)))
      fun v => by qr2)))

end UC2

theorem fb_absdiff_le {c d : Q} {M : Nat} (hc : Q.Le (Q.abs c) (mq M)) (hd : Q.Le (Q.abs d) (mq M)) :
    Q.Le (Q.abs (d - c)) (mq M + mq M) :=
  Q.le_trans (abs_add_le d (-c)) (Q.add_le_add hd (Q.le_trans (Q.le_of_eqv (abs_neg c)) hc))

theorem fub_q (M k : Nat) {X : Q} (hX0 : Q.Le 0 X) (hX : Q.Le X (mq M + mq M)) :
    Q.Le (invSucc (4 * (M + 1) * (k + 1)) * X + invSucc (4 * (M + 1) * (k + 1)) * X) (invSucc k) := by
  have h1 : Q.Le (invSucc (4 * (M + 1) * (k + 1)) * X) (invSucc (4 * (M + 1) * (k + 1)) * (mq M + mq M)) :=
    Q.mul_le_mul (invSucc_nonneg _) (Q.le_refl _) hX0 hX
  refine Q.le_trans (Q.add_le_add h1 h1) ?_
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast
  iring_nf
  have p1 : (0 : Int) ≤ (M : Int) * (k : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have p2 : (0 : Int) ≤ ((k ^ 2 : Nat) : Int) := Int.natCast_nonneg _
  push_cast at p2
  have p3 : (0 : Int) ≤ (M : Int) * (k : Int) ^ 2 := Int.mul_nonneg (Int.natCast_nonneg _) p2
  omega

section Iter
variable {F : R → R → Cx} {M : Nat} {ω : Nat → Nat} (hF : UC2 F M ω) {a b c d : Q}
  (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hc : Q.Le (Q.abs c) (mq M)) (hd : Q.Le (Q.abs d) (mq M))

/-- `Φ(t) = ∫_c^d F(t, v) dv`. -/
abbrev PhiF (t : R) : Cx := intI (fun v => F (clM M t) v) (uc2_v hF t) hc hd

/-- `Ψ(v) = ∫ₐᵇ F(t, v) dt`. -/
abbrev PsiF (v : R) : Cx := intI (fun t => F t (clM M v)) (uc2_t hF v) ha hb

include hF hc hd in
theorem PhiF_uci : UCI (PhiF hF hc hd) M (fun k => ω (4 * (M + 1) * (k + 1))) := fun k x y _ _ hxy => by
  have cl := R.le_trans (R.abs_clampQ_sub (-(mq M)) (mq M) x y) hxy
  refine R.le_trans (intI_close (uc2_v hF x) (uc2_v hF y) hc hd (invSucc_nonneg (4 * (M + 1) * (k + 1)))
    (fun v hv => hF _ _ _ v v (clM_abs M x) (clM_abs M y) hv hv cl (rabs_zero_le _ _ (invSucc_nonneg _))))
    (R.ofQ_le (fub_q M k (abs_nonneg _) (fb_absdiff_le hc hd)))

include hF ha hb in
theorem PsiF_uci : UCI (PsiF hF ha hb) M (fun k => ω (4 * (M + 1) * (k + 1))) := fun k x y _ _ hxy => by
  have cl := R.le_trans (R.abs_clampQ_sub (-(mq M)) (mq M) x y) hxy
  refine R.le_trans (intI_close (uc2_t hF x) (uc2_t hF y) ha hb (invSucc_nonneg (4 * (M + 1) * (k + 1)))
    (fun t ht => hF _ t t _ _ ht ht (clM_abs M x) (clM_abs M y) (rabs_zero_le _ _ (invSucc_nonneg _)) cl))
    (R.ofQ_le (fub_q M k (abs_nonneg _) (fb_absdiff_le ha hb)))

end Iter

/-! ### Riemann sums of close families -/

theorem fq_mul (a b : Q) : R.Eqv (R.ofQ a * R.ofQ b) (R.ofQ (a * b)) :=
  RE.eqv [] (e1 := .mul (.const a) (.const b)) (e2 := .const (a * b)) fun _ => Q.eqv_refl _

theorem dsum_congr_le {f g : Nat → Cx} : ∀ N, (∀ i, i ≤ N → Eqv (f i) (g i)) → Eqv (dsum f N) (dsum g N)
  | 0, h => h 0 (Nat.le_refl _)
  | N + 1, h => add_respects (dsum_congr_le N (fun i hi => h i (Nat.le_succ_of_le hi))) (h _ (Nat.le_refl _))

theorem mulsub_alg (x y s : Cx) : Eqv (x * s + -(y * s)) ((x + -y) * s) :=
  ⟨RE.eqv [x.re, x.im, y.re, y.im, s.re, s.im]
      (e1 := .add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))) fun v => by qring,
    RE.eqv [x.re, x.im, y.re, y.im, s.re, s.im]
      (e1 := .add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) fun v => by qring⟩

theorem step_total (a b : Q) (N : Nat) (e : Q) :
    Q.Eqv (mq (N + 1) * (e * Q.abs (R.step a b N))) (e * Q.abs (b - a)) := by
  have h : Q.Eqv (Q.abs (R.step a b N)) (Q.abs (b - a) * invSucc N) :=
    Q.eqv_trans (abs_mul _ _) (Q.mul_respects (Q.eqv_refl _) (abs_invSucc N))
  refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _) h)) ?_
  generalize Q.abs (b - a) = X
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)

/-- **Close values, close Riemann sums**: `|gᵢ − hᵢ| ≤ e` gives `|Σ gᵢ s − Σ hᵢ s| ≤ e |b − a|`. -/
theorem riem_close (g h : Nat → Cx) (a b : Q) (N : Nat) {e : Q} (he : Q.Le 0 e)
    (H : ∀ i, i ≤ N → R.Le (norm (g i + -h i)) (R.ofQ e)) :
    R.Le (norm (dsum (fun i => g i * ofR (R.ofQ (R.step a b N))) N +
      -dsum (fun i => h i * ofR (R.ofQ (R.step a b N))) N)) (R.ofQ (e * Q.abs (b - a))) := by
  have hs : R.Eqv (norm (ofR (R.ofQ (R.step a b N)))) (R.ofQ (Q.abs (R.step a b N))) :=
    R.eqv_trans (norm_ofR _) (RE.eqv [] (e1 := .abs (.const (R.step a b N))) (e2 := .const (Q.abs (R.step a b N))) fun _ => Q.eqv_refl _)
  refine R.le_trans (dsum_close (c := R.ofQ e * R.ofQ (Q.abs (R.step a b N))) N fun i hi => ?_) (R.le_of_eqv ?_)
  · exact R.le_of_eqv_of_le (norm_respects (mulsub_alg _ _ _)) (R.le_trans (norm_mul_le _ _)
      (rmul_le2 (H i hi) (R.le_of_eqv hs) (R.ofQ_le he) (norm_nonneg _)))
  · exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (fq_mul _ _)) (R.eqv_trans (fq_mul _ _)
      (R.ofQ_eqv (step_total a b N e)))

theorem fub_tot (M k : Nat) {X Y : Q} (hX0 : Q.Le 0 X) (hX : Q.Le X (mq M + mq M)) (hY0 : Q.Le 0 Y)
    (hY : Q.Le Y (mq M + mq M)) :
    Q.Le ((invSucc k * X + invSucc k * X) + (((invSucc k * Y + invSucc k * Y) * X) +
      (((invSucc k * X + invSucc k * X) * Y) + (invSucc k * Y + invSucc k * Y))))
      (ofInt ((8 * M + 16 * (M * M) + 8 : Nat) : Int) * invSucc k) := by
  have i0 := invSucc_nonneg k
  have A0 : Q.Le 0 (mq M + mq M) := Q.le_trans hX0 hX
  have m1 : ∀ {Z : Q}, Q.Le 0 Z → Q.Le Z (mq M + mq M) → Q.Le (invSucc k * Z) (invSucc k * (mq M + mq M)) :=
    fun h0 h => Q.mul_le_mul i0 (Q.le_refl _) h0 h
  have s0 : ∀ {Z : Q}, Q.Le 0 Z → Q.Le 0 (invSucc k * Z + invSucc k * Z) := fun h0 =>
    Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.zero_add_eqv 0))) (Q.add_le_add (Q.mul_nonneg i0 h0) (Q.mul_nonneg i0 h0))
  have m2 : ∀ {Z W : Q}, Q.Le 0 Z → Q.Le Z (mq M + mq M) → Q.Le 0 W → Q.Le W (mq M + mq M) →
      Q.Le ((invSucc k * Z + invSucc k * Z) * W) ((invSucc k * (mq M + mq M) + invSucc k * (mq M + mq M)) * (mq M + mq M)) :=
    fun hZ0 hZ hW0 hW => Q.mul_le_mul (s0 hZ0) (Q.add_le_add (m1 hZ0 hZ) (m1 hZ0 hZ)) hW0 hW
  refine Q.le_trans (Q.add_le_add (Q.add_le_add (m1 hX0 hX) (m1 hX0 hX)) (Q.add_le_add (m2 hY0 hY hX0 hX)
    (Q.add_le_add (m2 hX0 hX hY0 hY) (Q.add_le_add (m1 hY0 hY) (m1 hY0 hY))))) ?_
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast
  iring_nf
  have p1 : (0 : Int) ≤ (M : Int) * (k : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have p2 : (0 : Int) ≤ ((M ^ 2 : Nat) : Int) := Int.natCast_nonneg _
  push_cast at p2
  have p3 : (0 : Int) ≤ (M : Int) ^ 2 * (k : Int) := Int.mul_nonneg p2 (Int.natCast_nonneg _)
  have k2 : (0 : Int) ≤ ((k ^ 2 : Nat) : Int) := Int.natCast_nonneg _
  push_cast at k2
  have k3 : (0 : Int) ≤ ((k ^ 3 : Nat) : Int) := Int.natCast_nonneg _
  push_cast at k3
  have k4 : (0 : Int) ≤ ((k ^ 4 : Nat) : Int) := Int.natCast_nonneg _
  push_cast at k4
  have k5 : (0 : Int) ≤ ((k ^ 5 : Nat) : Int) := Int.natCast_nonneg _
  push_cast at k5
  have k6 : (0 : Int) ≤ ((k ^ 6 : Nat) : Int) := Int.natCast_nonneg _
  push_cast at k6
  have k7 : (0 : Int) ≤ ((k ^ 7 : Nat) : Int) := Int.natCast_nonneg _
  push_cast at k7
  have k8 : (0 : Int) ≤ ((k ^ 8 : Nat) : Int) := Int.natCast_nonneg _
  push_cast at k8
  omega

theorem fub5_alg (X A C D Y : Cx) :
    Eqv (X + -Y) ((X + -A) + ((A + -C) + (-(D + -C) + -(Y + -D)))) :=
  ⟨RE.eqv [X.re, A.re, C.re, D.re, Y.re] (e1 := .add (.var 0) (.neg (.var 4)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.add (.var 1) (.neg (.var 2)))
        (.add (.neg (.add (.var 3) (.neg (.var 2)))) (.neg (.add (.var 4) (.neg (.var 3))))))) fun v => by qring,
    RE.eqv [X.im, A.im, C.im, D.im, Y.im] (e1 := .add (.var 0) (.neg (.var 4)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.add (.var 1) (.neg (.var 2)))
        (.add (.neg (.add (.var 3) (.neg (.var 2)))) (.neg (.add (.var 4) (.neg (.var 3))))))) fun v => by qring⟩

theorem swap_mul3 (X s t : Cx) : Eqv ((X * s) * t) ((X * t) * s) :=
  eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_comm _ _)) (eqv_symm (mul_assoc _ _ _)))

section Fub
variable {F : R → R → Cx} {M : Nat} {ω : Nat → Nat} (hF : UC2 F M ω) {a b c d : Q}
  (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hc : Q.Le (Q.abs c) (mq M)) (hd : Q.Le (Q.abs d) (mq M))

include hF ha hb hc hd in
/-- **Fubini on a rectangle**: `∫ₐᵇ ∫_c^d F = ∫_c^d ∫ₐᵇ F`. -/
theorem fubini_rect : Eqv (intI (PhiF hF hc hd) (PhiF_uci hF hc hd) ha hb) (intI (PsiF hF ha hb) (PsiF_uci hF ha hb) hc hd) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 8 * M + 16 * (M * M) + 8) fun k => ?_)
  obtain ⟨dd, hdd⟩ : ∃ dd, dd = ω (4 * (M + 1) * (2 * k + 1 + 1)) + ω (2 * k + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ceilQ (Q.abs (b - a)) * (dd + 1) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ceilQ (Q.abs (d - c)) * (dd + 1) := ⟨_, rfl⟩
  have mN : Q.Le (Q.abs (R.step a b N)) (invSucc dd) := mesh_le a b (by rw [hN]; omega)
  have mL : Q.Le (Q.abs (R.step c d L)) (invSucc dd) := mesh_le c d (by rw [hL]; omega)
  have mN1 := Q.le_trans mN (invSucc_anti (show ω (4 * (M + 1) * (2 * k + 1 + 1)) ≤ dd by omega))
  have mN2 := Q.le_trans mN (invSucc_anti (show ω (2 * k + 1) ≤ dd by omega))
  have mL1 := Q.le_trans mL (invSucc_anti (show ω (4 * (M + 1) * (2 * k + 1 + 1)) ≤ dd by omega))
  have mL2 := Q.le_trans mL (invSucc_anti (show ω (2 * k + 1) ≤ dd by omega))
  have E1 := intI_RS (PhiF_uci hF hc hd) ha hb k N mN1
  have E4 := intI_RS (PsiF_uci hF ha hb) hc hd k L mL1
  have i0 := invSucc_nonneg k
  have e0 : ∀ Z : Q, Q.Le 0 (invSucc k * Q.abs Z + invSucc k * Q.abs Z) := fun Z =>
    Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.zero_add_eqv 0))) (Q.add_le_add (Q.mul_nonneg i0 (abs_nonneg _))
      (Q.mul_nonneg i0 (abs_nonneg _)))
  have E2 := riem_close (fun i => PhiF hF hc hd (R.ofQ (R.pt a b N i)))
    (fun i => RSc (fun v => F (clM M (R.ofQ (R.pt a b N i))) v) c d L) a b N (e0 (d - c))
    (fun i _ => R.le_trans (intI_RS (uc2_v hF _) hc hd k L mL2) (R.le_of_eqv R.ofQ_add))
  have E3 := riem_close (fun j => PsiF hF ha hb (R.ofQ (R.pt c d L j)))
    (fun j => RSc (fun t => F t (clM M (R.ofQ (R.pt c d L j)))) a b N) c d L (e0 (b - a))
    (fun j _ => R.le_trans (intI_RS (uc2_t hF _) ha hb k N mN2) (R.le_of_eqv R.ofQ_add))
  -- the two double Riemann sums agree
  have D : Eqv (dsum (fun i => RSc (fun v => F (clM M (R.ofQ (R.pt a b N i))) v) c d L * ofR (R.ofQ (R.step a b N))) N)
      (dsum (fun j => RSc (fun t => F t (clM M (R.ofQ (R.pt c d L j)))) a b N * ofR (R.ofQ (R.step c d L))) L) := by
    refine eqv_trans (dsum_respects (fun i => eqv_symm (dsum_mulr _ _ L)) N) (eqv_trans (dsum_swap _ L N)
      (eqv_trans (dsum_congr_le L (fun j hj => dsum_congr_le N (fun i hi => ?_)))
        (dsum_respects (fun j => dsum_mulr _ _ N) L)))
    have ht := R.abs_ofQ_le (pt_le ha hb (Nat.le_succ_of_le hi))
    have hv := R.abs_ofQ_le (pt_le hc hd (Nat.le_succ_of_le hj))
    exact eqv_trans (mul_respects (mul_respects (uc2_resp hF (clM_abs M _) ht hv (clM_abs M _) (clM_fix ht)
      (R.eqv_symm (clM_fix hv))) (eqv_refl _)) (eqv_refl _)) (swap_mul3 _ _ _)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (fub5_alg _ (RSc (PhiF hF hc hd) a b N)
    (dsum (fun j => RSc (fun t => F t (clM M (R.ofQ (R.pt c d L j)))) a b N * ofR (R.ofQ (R.step c d L))) L)
    (RSc (PsiF hF ha hb) c d L) _) (add_respects (eqv_refl _)
    (add_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm D))) (eqv_refl _))))) ?_
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add E1 (R.le_trans (norm_add_le _ _) (R.add_le_add E2
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) E3) (R.le_of_eqv_of_le (norm_neg _) E4))))))
    ?_)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.ofQ_le (fub_tot M k (abs_nonneg (b - a)) (fb_absdiff_le ha hb)
    (abs_nonneg (d - c)) (fb_absdiff_le hc hd))) (R.le_of_eqv (RE.eqv []
      (e1 := .const (ofInt ((8 * M + 16 * (M * M) + 8 : Nat) : Int) * invSucc k))
      (e2 := .add (.const 0) (.const (ofInt ((8 * M + 16 * (M * M) + 8 : Nat) : Int) * invSucc k))) fun v => by qr2)))
  exact RE.eqv [] (e1 := .add (.add (.const (invSucc k * Q.abs (b - a))) (.const (invSucc k * Q.abs (b - a))))
      (.add (.const ((invSucc k * Q.abs (d - c) + invSucc k * Q.abs (d - c)) * Q.abs (b - a)))
        (.add (.const ((invSucc k * Q.abs (b - a) + invSucc k * Q.abs (b - a)) * Q.abs (d - c)))
          (.add (.const (invSucc k * Q.abs (d - c))) (.const (invSucc k * Q.abs (d - c)))))))
    (e2 := .const ((invSucc k * Q.abs (b - a) + invSucc k * Q.abs (b - a)) + (((invSucc k * Q.abs (d - c) +
      invSucc k * Q.abs (d - c)) * Q.abs (b - a)) + (((invSucc k * Q.abs (b - a) + invSucc k * Q.abs (b - a)) *
        Q.abs (d - c)) + (invSucc k * Q.abs (d - c) + invSucc k * Q.abs (d - c)))))) fun _ => Q.eqv_refl _

end Fub

end Cx

end TDLean.Constructive
