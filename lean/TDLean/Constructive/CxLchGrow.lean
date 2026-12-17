/-
  TDLean.Constructive.CxLchGrow -- **W1332: approximation of `L(s, a)` by partial sums, and polynomial growth in the
  strip** (Dirichlet L-function layer, rung L1c).

  UNCONDITIONAL STATEMENTS ABOUT DIRICHLET SERIES WITH COEFFICIENT DATA (`Cx.lchL`, W1330). RH and GRH are open; nothing
  here is about zeros. The crude bound `Cx.lchL_bd` carries `dKm S ≈ e^S`, because `φ(w) = (1 − e^{−w})/w` is bounded
  on `|w| ≤ S`. Here `φ` is only evaluated on `|w| ≤ 1`:
  * **`Cx.delT_sharp`**: for `‖s‖ ≤ S ≤ n + 1`, `‖Δₙ(s)‖ ≤ dK1·S·(n+1)^{−Re s−1}`, `dK1 = 2((C₁+2)+1)` an absolute
    constant (`C₁ = Cbd 1`);
  * `Cx.lch_tele_sum`: termwise `‖gᵢ‖ ≤ c (N'+2+i)^{−1−δ}` gives `‖Σ_{i≤M} gᵢ‖ ≤ c(j+1)(N'+1)^{−δ}`;
  * **`Cx.lch_tail`**: `‖Σ_{n > N'} A(n)Δₙ(s)‖ ≤ C·dK1·S·(j+1)·(N'+1)^{−δ}` once `S ≤ N' + 2`;
  * **`Cx.lch_approx`**: `‖L(s, a) − Σ_{n ≤ N'+1} a n (n+1)^{−s}‖ ≤ C(dK1·S(j+1) + 2)·(N'+1)^{−δ}` once `S ≤ N' + 2`
    (`δ = 1/(j+1) ≤ Re s − σ₀`): the partial sums approximate the continuation in the whole region;
  * **`Cx.lch_grow`**: for bounded partial sums (`σ₀ = 0`, e.g. periodic data of mean zero, `C = qB`):
    `‖L(s, a)‖ ≤ C·(4(S+1) + dK1·S·(j+1))` on `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S` — linear in `|s|` and in `1/δ`
    (the classical trivial bound `L(σ+it, χ) ≪ q|t|/σ`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLchPer
import TDLean.Constructive.CxPoisson3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- The absolute constant of `Cx.delT_sharp`. -/
def dK1 : Nat := 2 * ((Cbd 1 + 2) * 1 + 1)

/-- **`‖Δₙ(s)‖ ≤ dK1·S·(n+1)^{−σ−1}`** for `‖s‖ ≤ S ≤ n + 1`. -/
theorem delT_sharp {S : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) {n : Nat} (hn : S ≤ n + 1) :
    R.Le (norm (delT s n)) (R.ofQ (mq (dK1 * S)) * R.rpowNeg (s.re + R.ofQ 1) n) := by
  have hw : R.Le (norm (wgapU s n)) (R.ofQ (invSucc n) * R.ofQ (mq S)) :=
    R.le_trans (norm_wgap s n) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg n)) hS)
  have hw1 : R.Le (norm (wgapU s n)) (R.ofQ (mq 1)) :=
    R.le_trans hw (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc n)) (.const (mq S)))
      (e2 := .const (ofInt (S : Int) * invSucc n)) fun v => by qringc))
      (R.le_trans (R.ofQ_le (ofInt_mul_invSucc_le (m := 0) (by rw [Nat.mul_one]; exact hn)))
        (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide))))
  have hP := norm_phi_le hw1
  have h1 := R.le_trans (norm_mul_le (wgapU s n) (phi (wgapU s n))) (R.mul_le_mul_nonneg hw (norm_nonneg (phi (wgapU s n))))
  have h2 := R.le_trans h1 (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (invSucc_nonneg n)) (R.ofQ_le (ofInt_nonneg S))) hP)
  have h3 := R.le_trans (norm_mul_le (npow s n) (wgapU s n * phi (wgapU s n))) (rmul_le2 (norm_npow_le s n) h2
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.rpow_nonneg _ _)) (norm_nonneg _))
  have eR : R.Eqv (R.rpowNeg s.re n * R.ofQ (invSucc n)) (R.rpowNeg (s.re + R.ofQ 1) n) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow_one_eqv n))) (rpow_mul_eqv s.re (R.ofQ 1) n)
  have eC : R.Eqv (R.ofQ (mq 2) * R.rpowNeg s.re n * (R.ofQ (invSucc n) * R.ofQ (mq S) *
      R.ofQ (mq ((Cbd 1 + 2) * 1 + 1)))) (R.ofQ (mq (dK1 * S)) * (R.rpowNeg s.re n * R.ofQ (invSucc n))) :=
    RE.eqv [R.rpowNeg s.re n] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.mul (.const (invSucc n))
        (.const (mq S))) (.const (mq ((Cbd 1 + 2) * 1 + 1)))))
      (e2 := .mul (.const (mq (dK1 * S))) (.mul (.var 0) (.const (invSucc n)))) fun v => by
        simp only [RE.ev, dK1]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring
  exact R.le_trans (R.le_of_eqv (norm_respects (delT_eq s n))) (R.le_trans h3 (R.le_of_eqv (R.eqv_trans eC
    (R.mul_respects (R.eqv_refl _) eR))))

/-! ## Telescoping tails -/

/-- **Shifted telescoping**: `‖gᵢ‖ ≤ c (N'+2+i)^{−1−δ}` gives `‖Σ_{i≤M} gᵢ‖ ≤ c(j+1)((N'+1)^{−δ} − (N'+2+M)^{−δ})`. -/
theorem lch_tele_sum {g : Nat → Cx} {c : R} {j N' : Nat} (hc : R.Le (R.ofQ 0) c)
    (hg : ∀ i, R.Le (norm (g i)) (c * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) (N' + 1 + i))) : ∀ M,
    R.Le (norm (dsum g M)) (c * (R.ofQ (mq (j + 1)) * (R.rpowNeg (R.ofQ (invSucc j)) N' +
      -R.rpowNeg (R.ofQ (invSucc j)) (N' + 1 + M))))
  | 0 => R.le_trans (hg 0) (R.mul_le_mul_left' hc (R.rpow_tele' j N'))
  | M + 1 => by
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (lch_tele_sum hc hg M)
      (R.le_trans (hg (M + 1)) (R.mul_le_mul_left' hc (R.rpow_tele' j (N' + 1 + M))))) (R.le_of_eqv ?_))
    exact RE.eqv [c, R.rpowNeg (R.ofQ (invSucc j)) N', R.rpowNeg (R.ofQ (invSucc j)) (N' + 1 + M),
        R.rpowNeg (R.ofQ (invSucc j)) (N' + 1 + M + 1)]
      (e1 := .add (.mul (.var 0) (.mul (.const (mq (j + 1))) (.add (.var 1) (.neg (.var 2)))))
        (.mul (.var 0) (.mul (.const (mq (j + 1))) (.add (.var 2) (.neg (.var 3))))))
      (e2 := .mul (.var 0) (.mul (.const (mq (j + 1))) (.add (.var 1) (.neg (.var 3))))) fun v => by qringc

/-- `c(j+1)(P − P') ≤ c(j+1)P` for `P' ≥ 0`. -/
theorem lch_drop {c P P' : R} {j : Nat} (hc : R.Le (R.ofQ 0) c) (hP' : R.Le (R.ofQ 0) P') :
    R.Le (c * (R.ofQ (mq (j + 1)) * (P + -P'))) (c * (R.ofQ (mq (j + 1)) * P)) :=
  R.mul_le_mul_left' hc (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_sub_nonneg
    (R.le_of_le_of_eqv hP' (RE.eqv [P, P'] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
      fun v => by qringc))))

/-- A limit of partial sums bounded by `G` is bounded by `G` (as `Cx.dLim_le_part`). -/
theorem lch_dLim_le {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) {G : R} (h : ∀ M, R.Le (norm (dsum f M)) G) :
    R.Le (norm (dLim f hf)) G := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dLim_spec hf k (dμ K j k) (Nat.le_refl _)
  refine R.le_of_eqv_of_le (norm_respects (dlsub_alg (dsum f (dμ K j k)) _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (h _) (R.le_of_eqv_of_le (norm_neg _) e))
      (R.le_of_eqv (R.add_respects (R.eqv_refl _) (two_k_eqv k)))))

/-- The exponent bookkeeping: `(n+1)^{σ₀}(n+1)^{−σ−1} ≤ (n+1)^{−1−δ}` for `σ ≥ σ₀ + δ`. -/
theorem lch_rpow_shift {σ0 : R} {j : Nat} {s : Cx} (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) (n : Nat) :
    R.Le (R.rpowNeg (-σ0) n * R.rpowNeg (s.re + R.ofQ 1) n) (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) :=
  R.le_of_eqv_of_le (rpow_mul_eqv _ _ n) (R.rpow_anti (R.le_trans
    (R.le_of_eqv (RE.eqv [σ0] (e1 := .add (.const 1) (.const (invSucc j)))
      (e2 := .add (.neg (.var 0)) (.add (.add (.var 0) (.const (invSucc j))) (.const 1))) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.add_le_add hσ (R.le_refl _)))) n)

/-- **The tail**: `‖Σ_{i} A(N'+1+i)Δ_{N'+1+i}(s)‖ ≤ C·dK1·S·(j+1)·(N'+1)^{−δ}` once `S ≤ N' + 2`. -/
theorem lch_tail {a : Nat → Cx} {σ0 : R} {C S j N' : Nat} (hA : LchPSB a σ0 C) {s : Cx}
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) (hN : S ≤ N' + 2) :
    R.Le (norm (dLim (fun i => lchV a s (N' + 1 + i)) (DBound_shift (lchV_dbound hA hS hσ) (N' + 1))))
      (R.ofQ (mq (C * (dK1 * S))) * (R.ofQ (mq (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) N')) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq (C * (dK1 * S)))) := R.ofQ_le (ofInt_nonneg _)
  have hg : ∀ i, R.Le (norm (lchV a s (N' + 1 + i)))
      (R.ofQ (mq (C * (dK1 * S))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) (N' + 1 + i)) := fun i => by
    have h := R.le_trans (norm_mul_le _ _) (rmul_le2 (hA (N' + 1 + i)) (delT_sharp hS (n := N' + 1 + i) (by omega))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _))
    refine R.le_trans h (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' hc (lch_rpow_shift hσ (N' + 1 + i))))
    exact RE.eqv [R.rpowNeg (-σ0) (N' + 1 + i), R.rpowNeg (s.re + R.ofQ 1) (N' + 1 + i)]
      (e1 := .mul (.mul (.const (mq C)) (.var 0)) (.mul (.const (mq (dK1 * S))) (.var 1)))
      (e2 := .mul (.const (mq (C * (dK1 * S)))) (.mul (.var 0) (.var 1))) fun v => by qringc
  exact lch_dLim_le _ fun M => R.le_trans (lch_tele_sum hc hg M) (lch_drop hc (R.rpow_nonneg _ _))

theorem lch_apx_alg (L E T Ab D : Cx) (hL : Eqv L (E + T)) (hD : Eqv D (Ab + E)) :
    Eqv (L + -D) (T + -Ab) := by
  refine eqv_trans (add_respects hL (neg_respects hD)) ?_
  exact ⟨RE.eqv [E.re, T.re, Ab.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 0))))
      (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qringc,
    RE.eqv [E.im, T.im, Ab.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 0))))
      (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qringc⟩

/-- **Partial sums approximate the continuation**: once `S ≤ N' + 2`,
  `‖L(s, a) − Σ_{n ≤ N'+1} a n (n+1)^{−s}‖ ≤ C(dK1·S(j+1) + 2)(N'+1)^{−δ}`, `δ = 1/(j+1) ≤ Re s − σ₀`. -/
theorem lch_approx {a : Nat → Cx} {σ0 : R} {C S j N' : Nat} (hA : LchPSB a σ0 C) {s : Cx}
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) (hN : S ≤ N' + 2) :
    R.Le (norm (lchL hA hS hσ + -esum (lchT a s) (N' + 2)))
      (R.ofQ (mq (C * (dK1 * S * (j + 1) + 2))) * R.rpowNeg (R.ofQ (invSucc j)) N') := by
  have hsplit := dLim_shiftM (lchV_dbound hA hS hσ) (N' + 1)
  have habel := lch_abel a s (N' + 1)
  have hT := lch_tail hA hS hσ hN
  -- the boundary term `A(N'+1)(N'+2)^{−s}`
  have hB : R.Le (norm (lchA a (N' + 1) * npow s (N' + 1)))
      (R.ofQ (mq (2 * C)) * R.rpowNeg (R.ofQ (invSucc j)) N') := by
    have h := R.le_trans (norm_mul_le _ _) (rmul_le2 (hA (N' + 1)) (norm_npow_le s (N' + 1))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _))
    have hr : R.Le (R.rpowNeg (-σ0 + s.re) (N' + 1)) (R.rpowNeg (R.ofQ (invSucc j)) N') :=
      R.le_trans (R.rpow_anti (R.le_trans (R.le_of_eqv (RE.eqv [σ0] (e1 := .const (invSucc j))
        (e2 := .add (.neg (.var 0)) (.add (.var 0) (.const (invSucc j)))) fun v => by qringc))
          (R.add_le_add (R.le_refl _) hσ)) (N' + 1))
        (R.rpow_mono_n (R.ofQ_le (invSucc_nonneg j)) (Nat.le_succ N'))
    refine R.le_trans h (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hr))
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (rpow_mul_eqv (-σ0) s.re (N' + 1)))
    exact RE.eqv [R.rpowNeg (-σ0) (N' + 1), R.rpowNeg s.re (N' + 1)]
      (e1 := .mul (.mul (.const (mq C)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
      (e2 := .mul (.const (mq (2 * C))) (.mul (.var 0) (.var 1))) fun v => by qringc
  refine R.le_trans (R.le_of_eqv (norm_respects (lch_apx_alg _ _ _ _ _ hsplit habel))) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add hT (R.le_of_eqv_of_le (norm_neg _) hB)) (R.le_of_eqv ?_)))
  exact RE.eqv [R.rpowNeg (R.ofQ (invSucc j)) N']
    (e1 := .add (.mul (.const (mq (C * (dK1 * S)))) (.mul (.const (mq (j + 1))) (.var 0)))
      (.mul (.const (mq (2 * C))) (.var 0)))
    (e2 := .mul (.const (mq (C * (dK1 * S * (j + 1) + 2)))) (.var 0)) fun v => by qringc

/-! ## Polynomial growth for bounded partial sums -/

/-- `‖Δₙ(s)‖ ≤ 4` on `Re s ≥ 0`. -/
theorem delT_le4 {s : Cx} (hσ : R.Le (R.ofQ 0) s.re) (n : Nat) : R.Le (norm (delT s n)) (R.ofQ (mq 4)) := by
  have h1 : ∀ m, R.Le (norm (npow s m)) (R.ofQ (mq 2) * R.ofQ 1) := fun m =>
    R.le_trans (norm_npow_le s m) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rpow_le_one _ hσ m))
  exact R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (h1 n) (R.le_of_eqv_of_le (norm_neg _) (h1 (n + 1))))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (mq 2)) (.const 1)) (.mul (.const (mq 2)) (.const 1)))
      (e2 := .const (mq 4)) fun v => by first | qringc | (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; decide) | (simp only [RE.ev]; rfl))))

theorem lch_sigma_nonneg {j : Nat} {s : Cx} (hσ : R.Le (R.ofQ 0 + R.ofQ (invSucc j)) s.re) :
    R.Le (R.ofQ 0) s.re :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by first | qringc | (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den]; decide) | (simp only [RE.ev]; rfl))
    (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg j)))) hσ

/-- **Polynomial growth**: for `‖A(N)‖ ≤ C` (`σ₀ = 0`), on `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S`:
  `‖L(s, a)‖ ≤ C·(4(S+1) + dK1·S·(j+1))`. -/
theorem lch_grow {a : Nat → Cx} {C S j : Nat} (hA : LchPSB a (R.ofQ 0) C) {s : Cx}
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hσ : R.Le (R.ofQ 0 + R.ofQ (invSucc j)) s.re) :
    R.Le (norm (lchL hA hS hσ)) (R.ofQ (mq (C * (4 * (S + 1) + dK1 * S * (j + 1))))) := by
  have hsplit := dLim_shiftM (lchV_dbound hA hS hσ) (S + 1)
  have hT := lch_tail (N' := S) hA hS hσ (by omega)
  have hσ0 := lch_sigma_nonneg hσ
  have hterm : ∀ n, n < S + 1 → R.Le (norm (lchV a s n)) (R.ofQ (mq (C * 4))) := fun n _ =>
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_of_le_of_eqv (hA n) (R.eqv_trans (R.mul_respects
      (R.eqv_refl _) (rpow_neg0_eqv n)) (RE.eqv [] (e1 := .mul (.const (mq C)) (.const 1)) (e2 := .const (mq C))
        fun v => by qringc))) (delT_le4 hσ0 n) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq C)) (.const (mq 4))) (e2 := .const (mq (C * 4)))
        fun v => by qringc)))
  have hE := lch_esum_le (S + 1) hterm
  have hP : R.Le (R.rpowNeg (R.ofQ (invSucc j)) S) (R.ofQ 1) := rpow_le_one _ (R.ofQ_le (invSucc_nonneg j)) S
  refine R.le_trans (R.le_of_eqv (norm_respects hsplit)) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add hE (R.le_trans hT (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hP)))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (mq ((S + 1) * (C * 4))))
      (.mul (.const (mq (C * (dK1 * S)))) (.mul (.const (mq (j + 1))) (.const 1))))
    (e2 := .const (mq (C * (4 * (S + 1) + dK1 * S * (j + 1))))) fun v => by qringc

end Cx

end TDLean.Constructive
