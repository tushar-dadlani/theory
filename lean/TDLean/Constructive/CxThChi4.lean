/-
  TDLean.Constructive.CxThChi4 -- **W1343: the theta transformation of an even character at real arguments**
  (Dirichlet L-function layer, rung L2h).

  UNCONDITIONAL. For a modulus `N = P + 1`, an even separable character table `v` (the hypotheses of
  `Cx.theta_chi_rat`), `w(n) = v(n mod N)`, and real `y ∈ [1/(L+1), L+1]` with `z = 1/y`:

    **`Cx.theta_chi_real`**: `y Ψ_w(y²/N²) = τ Ψ_w(z²)`,

  where `Ψ_w(s) = Σ_{m≥1} w(m) e^{−πm²s}` and `τ = Σ_{t<N} v(t) e(t/N)`. In the classical normalisation
  `θ_χ(t) = Σ_{n∈ℤ} χ(n) e^{−πn²t/N}` this is `θ_χ(t) = τ(χ) t^{−1/2} θ_χ(1/t)/√N` (with `t = y²/N`).
  The proof approximates `y` by rationals `r`, uses the rational identity, and the continuity of `Ψ_w`
  (`Cx.psiw_close`) on both sides; `‖τ‖ ≤ 2N` (`Cx.tauG_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThChi3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Small estimates -/

theorem tauG_bd (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1) :
    R.Le (norm (tauGc P v)) (R.ofQ (mq (2 * (P + 1)))) := by
  refine R.le_trans (esum_le_const (c := mq 2) (P + 1) fun t ht => ?_) (R.le_of_eqv (RE.eqv []
    (e1 := .const (mq (P + 1) * mq 2)) (e2 := .const (mq (2 * (P + 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))
  exact R.le_trans (norm_mul_le_of (ofZ_le1 (hb t ht).1 (hb t ht).2)) (R.le_trans
    (R.mul_le_mul_ofQ (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))) (norm_ee_le _))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 1)) (.const (mq 2))) (e2 := .const (mq 2))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast)))

/-- `|a c| ≤ A` from `|a| ≤ A`, `0 ≤ c ≤ 1`. -/
theorem abs_scale_le {a : R} {c A : Q} (hc0 : Q.Le 0 c) (hc1 : Q.Le c 1) (ha : R.Le (R.abs a) (R.ofQ A)) :
    R.Le (R.abs (a * R.ofQ c)) (R.ofQ A) :=
  R.le_of_eqv_of_le (R.abs_respects (R.mul_comm _ _)) (R.le_trans (R.abs_mul_le_of hc0
    (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hc0)))) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hc1)
      (R.abs_nonneg _)) (R.le_trans (R.mul_le_mul_ofQ (by unfold Q.Le; decide) ha)
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const A)) (e2 := .const A) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)))))

/-- The error split `y A_y − τ B_z` around the rational identity `r A_r = τ B_r`. -/
theorem theta_err_chi (y r : R) (t AY AR BP BZ : Cx) (hrat : Eqv (ofR r * AR) (t * BP)) :
    R.Le (norm (ofR y * AY + -(t * BZ))) (R.abs (y + -r) * norm AY +
      (R.abs r * norm (AY + -AR) + norm t * norm (BP + -BZ))) := by
  have alg : Eqv (ofR y * AY + -(t * BZ)) (ofR (y + -r) * AY + (ofR r * (AY + -AR) +
      ((ofR r * AR + -(t * BP)) + t * (BP + -BZ)))) := ⟨
    RE.eqv [y, r, AY.re, AY.im, AR.re, AR.im, t.re, t.im, BP.re, BP.im, BZ.re, BZ.im]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.const 0) (.var 3))))
        (.neg (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11))))))
      (e2 := .add (.add (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (.neg (.mul (.const 0) (.var 3))))
        (.add (.add (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))
            (.neg (.mul (.const 0) (.add (.var 3) (.neg (.var 5))))))
          (.add (.add (.add (.mul (.var 1) (.var 4)) (.neg (.mul (.const 0) (.var 5))))
              (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))))
            (.add (.mul (.var 6) (.add (.var 8) (.neg (.var 10))))
              (.neg (.mul (.var 7) (.add (.var 9) (.neg (.var 11))))))))) fun v => by qringc,
    RE.eqv [y, r, AY.re, AY.im, AR.re, AR.im, t.re, t.im, BP.re, BP.im, BZ.re, BZ.im]
      (e1 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.const 0) (.var 2)))
        (.neg (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10)))))
      (e2 := .add (.add (.mul (.add (.var 0) (.neg (.var 1))) (.var 3)) (.mul (.const 0) (.var 2)))
        (.add (.add (.mul (.var 1) (.add (.var 3) (.neg (.var 5))))
            (.mul (.const 0) (.add (.var 2) (.neg (.var 4)))))
          (.add (.add (.add (.mul (.var 1) (.var 5)) (.mul (.const 0) (.var 4)))
              (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))))
            (.add (.mul (.var 6) (.add (.var 9) (.neg (.var 11))))
              (.mul (.var 7) (.add (.var 8) (.neg (.var 10)))))))) fun v => by qringc⟩
  have h0 : R.Le (norm (ofR r * AR + -(t * BP))) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects hrat (eqv_refl _)) (sub_self_zero _)))
  refine R.le_of_eqv_of_le (norm_respects alg) (R.le_trans (norm_add_le _ _) (R.add_le_add
    (R.le_of_eqv (norm_ofR_mul _ _)) (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_of_eqv (norm_ofR_mul _ _)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h0
        (norm_mul_le _ _)) (R.le_of_eqv (RE.eqv [norm t * norm (BP + -BZ)]
          (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qringc))))))))

/-- `a d ≤ 5/(k+1)` from `a ≤ A`, `d ≤ 5/(A(k+1)+1)`. -/
theorem prod5 {A k : Nat} {a d : R} (ha : R.Le a (R.ofQ (mq A))) (hd0 : R.Le (R.ofQ 0) d)
    (hd : R.Le d (R.ofQ (mq 5 * invSucc (A * (k + 1))))) : R.Le (a * d) (R.ofQ (mq 5 * invSucc k)) :=
  R.le_trans (R.mul_le_mul_nonneg ha hd0) (R.le_trans (R.mul_le_mul_ofQ
    (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))) hd) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq A)) (.const (mq 5 * invSucc (A * (k + 1)))))
      (e2 := .mul (.const (mq 5)) (.const (mq A * invSucc (A * (k + 1))))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring))
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))) (R.ofQ_le (qsmall _ k)))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 5)) (.const (invSucc k)))
        (e2 := .const (mq 5 * invSucc k)) fun v => Q.eqv_refl _)))))

theorem sum11 {a b c : R} {k : Nat} (ha : R.Le a (R.ofQ (invSucc k)))
    (hb : R.Le b (R.ofQ (mq 5 * invSucc k))) (hc : R.Le c (R.ofQ (mq 5 * invSucc k))) :
    R.Le (a + (b + c)) (R.ofQ 0 + R.ofQ (ofInt ((11 : Nat) : Int) * invSucc k)) :=
  R.le_trans (R.add_le_add ha (R.add_le_add hb hc)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (invSucc k)) (.add (.const (mq 5 * invSucc k)) (.const (mq 5 * invSucc k))))
    (e2 := .add (.const 0) (.const (ofInt ((11 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring))

/-- Squares of numbers in `[1/B, B]`, `B = 2L + 2`. -/
theorem sqbL (L : Nat) {x : R} (hx0 : R.Le (R.ofQ (invSucc (2 * L + 1))) x) (hx1 : R.Le x (R.ofQ (mq (thBL L)))) :
    R.Le (R.ofQ (gx 0 (thL0 L))) (x * x) ∧ R.Le (R.abs (x * x)) (R.ofQ (mq (thBL L * thBL L))) ∧
      R.Le (R.abs x) (R.ofQ (mq (thBL L))) := by
  have hc0 : Q.Le 0 (invSucc (2 * L + 1)) := invSucc_nonneg _
  have hxn : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le hc0) hx0
  have ax : R.Le (R.abs x) (R.ofQ (mq (thBL L))) := R.le_of_eqv_of_le (R.abs_of_nonneg hxn) hx1
  refine ⟨?_, R.le_trans (R.abs_mul_le_sq ax ax) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq (thBL L))) (.const (mq (thBL L)))) (e2 := .const (mq (thBL L * thBL L)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)), ax⟩
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (gx 0 (thL0 L)))
    (e2 := .mul (.const (invSucc (2 * L + 1))) (.const (invSucc (2 * L + 1)))) fun v => by
      simp only [RE.ev]; unfold gx qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]
      push_cast; iring)) ?_
  exact R.le_trans (R.mul_le_mul_nonneg hx0 (R.ofQ_le hc0)) (R.mul_le_mul_left' hxn hx0)

/-! ## Constants -/

/-- Lower cut for `y²/N²`: `1/(chL0 + 1) = 1/(B²N²)`. -/
abbrev chL0 (L P : Nat) : Nat := thL0 L * (P + 1) * (P + 1) + P * (P + 2)
abbrev chKy (L P : Nat) : Nat := gHK (4 * (0 + 1)) 0 (chL0 L P)
abbrev chTB (L P : Nat) : Nat := chKy L P * (0 + 2) + 2
abbrev chD (L P k : Nat) : Nat :=
  psD (chKy L P) 0 (thBL L * thBL L) (thBL L * (k + 1)) + psD (thK0 L) 0 (thBL L * thBL L) (2 * (P + 1) * (k + 1))
/-- `E = 2B³(D+1)(T+1)(k+1)M`. -/
abbrev eF (B D T k M : Nat) : Nat := 2 * B * B * B * (D + 1) * (T + 1) * (k + 1) * M

section
variable {B D T k M : Nat} (hB : 0 < B) (hM : 0 < M)
include hB hM

theorem eF_pos : 0 < eF B D T k M := by
  unfold eF
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by omega) hB) hB) hB) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _)) hM

theorem eF_a : (B + B) * (D + 1) ≤ eF B D T k M :=
  Nat.le_of_dvd (eF_pos hB hM) ⟨B * B * (T + 1) * (k + 1) * M, by unfold eF; iring⟩

theorem eF_b : (B + B) * B * B * (D + 1) ≤ eF B D T k M :=
  Nat.le_of_dvd (eF_pos hB hM) ⟨(T + 1) * (k + 1) * M, by unfold eF; iring⟩

theorem eF_c : T * (k + 1) ≤ eF B D T k M :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    (Nat.le_of_dvd (eF_pos hB hM) (show (T + 1) * (k + 1) ∣ eF B D T k M from
      ⟨2 * B * B * B * (D + 1) * M, by unfold eF; iring⟩))

theorem eF_d : M ≤ eF B D T k M :=
  Nat.le_of_dvd (eF_pos hB hM) ⟨2 * B * B * B * (D + 1) * (T + 1) * (k + 1), by unfold eF; iring⟩

end

/-- `|y² − r²| ≤ 1/(D+1)` from `|y − r| ≤ 1/(E+1)`, `|y|, |r| ≤ B`, `2B(D+1) ≤ E`. -/
theorem sq_near {y r : R} {B E D : Nat} (ay : R.Le (R.abs y) (R.ofQ (mq B))) (ar : R.Le (R.abs r) (R.ofQ (mq B)))
    (hρ : R.Le (R.abs (y + -r)) (R.ofQ (invSucc E))) (hE : (B + B) * (D + 1) ≤ E) :
    R.Le (R.abs (y * y + -(r * r))) (R.ofQ (invSucc D)) := by
  have hB0 : Q.Le 0 (mq B) := ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))
  exact R.le_trans (sq_close hB0 ay ar) (R.le_trans (R.mul_le_mul_ofQ (add_nonneg hB0 hB0) hρ)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq B + mq B)) (.const (invSucc E)))
      (e2 := .const (mq (B + B) * invSucc E)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
        simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring))
      (R.ofQ_le (qsmall' hE))))

/-- The same for the inverses `z = 1/y`, `r' = 1/r`. -/
theorem sq_near_inv {y z r r' : R} {B E D : Nat} (hzy : R.Eqv (z * y) (R.ofQ 1)) (hrr : R.Eqv (r * r') (R.ofQ 1))
    (az : R.Le (R.abs z) (R.ofQ (mq B))) (ar' : R.Le (R.abs r') (R.ofQ (mq B)))
    (hρ : R.Le (R.abs (y + -r)) (R.ofQ (invSucc E))) (hE : (B + B) * B * B * (D + 1) ≤ E) :
    R.Le (R.abs (r' * r' + -(z * z))) (R.ofQ (invSucc D)) := by
  have hB0 : Q.Le 0 (mq B) := ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))
  have ic := inv_close hB0 hzy hrr az ar'
  exact R.le_trans (sq_close hB0 ar' az) (R.le_trans (R.mul_le_mul_ofQ (add_nonneg hB0 hB0)
    (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) (R.le_trans ic (R.mul_le_mul_ofQ hB0
      (R.mul_le_mul_ofQ hB0 hρ))))) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq B + mq B)) (.mul (.const (mq B)) (.mul (.const (mq B)) (.const (invSucc E)))))
        (e2 := .const (mq ((B + B) * B * B) * invSucc E)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
          simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring))
      (R.ofQ_le (qsmall' hE))))

theorem lin_near {a T : R} {E TB k : Nat} (ha : R.Le a (R.ofQ (invSucc E))) (hT0 : R.Le (R.ofQ 0) T)
    (hT : R.Le T (R.ofQ (mq TB))) (hE : TB * (k + 1) ≤ E) : R.Le (a * T) (R.ofQ (invSucc k)) :=
  R.le_trans (R.mul_le_mul_nonneg ha hT0) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _) hT)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc E)) (.const (mq TB)))
      (e2 := .const (mq TB * invSucc E)) fun v => by simp only [RE.ev]; exact Q.mul_comm _ _))
      (R.ofQ_le (qsmall' hE))))

abbrev chE (L P k : Nat) : Nat := eF (thBL L) (chD L P k) (chTB L P) k (2 * L + 2)

theorem thBL_pos (L : Nat) : 0 < thBL L := by unfold thBL; omega

theorem gx_chL0 (L P : Nat) :
    Q.Eqv (gx 0 (chL0 L P)) (gx 0 (thL0 L) * (invSucc P * invSucc P)) := by
  unfold gx qr chL0 thL0 Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem cq_nonneg (P : Nat) : Q.Le 0 (invSucc P * invSucc P) := Q.mul_nonneg (invSucc_nonneg P) (invSucc_nonneg P)

theorem cq_le1 (P : Nat) : Q.Le (invSucc P * invSucc P) 1 := by
  unfold Q.Le invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]
  have h : 1 ≤ (P + 1) * (P + 1) := Nat.mul_pos (Nat.succ_pos P) (Nat.succ_pos P)
  have h' := Int.ofNat_le.2 h
  push_cast at h' ⊢
  rw [Int.one_mul]; exact h'

/-- Lower bound for `x² c` from that of `x²`. -/
theorem low_scale (L P : Nat) {u : R} (hu : R.Le (R.ofQ (gx 0 (thL0 L))) u) :
    R.Le (R.ofQ (gx 0 (chL0 L P))) (u * R.ofQ (invSucc P * invSucc P)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (gx_chL0 L P)) (RE.eqv []
    (e1 := .const (gx 0 (thL0 L) * (invSucc P * invSucc P)))
    (e2 := .mul (.const (gx 0 (thL0 L))) (.const (invSucc P * invSucc P))) fun _ => Q.eqv_refl _)))
    (R.mul_le_mul_nonneg hu (R.ofQ_le (cq_nonneg P)))

theorem qr_nonneg' (T S : Nat) : R.Le (R.ofQ 0) (R.ofQ (qr (T + 1) S)) := R.ofQ_le (by
  unfold Q.Le qr mq ofInt invSucc; simp only [mul_num, mul_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)

/-! ## The real identity -/

/-- **The theta transformation of an even character at a real point**: `y Ψ_w(y²/N²) = τ Ψ_w(1/y²)` for
`y ∈ [1/(L+1), L+1]`, `z = 1/y`. -/
theorem theta_chi_real (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
    (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
    (hev : ∀ r, r < P → v (P - r) = v (r + 1))
    (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
    (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
    (L : Nat) {y z : R} (hzy : R.Eqv (z * y) (R.ofQ 1)) (hz0 : R.Le (R.ofQ 0) z)
    (hy0 : R.Le (R.ofQ (invSucc L)) y) (hy1 : R.Le y (R.ofQ (mq (L + 1))))
    {K j K' j' : Nat} (h1 : DBound (ptw (vN P v) (y * y * R.ofQ (invSucc P * invSucc P))) K j)
    (h2 : DBound (ptw (vN P v) (z * z)) K' j') :
    Eqv (ofR y * dLim _ h1) (tauGc P v * dLim _ h2) := by
  have hw := vN_bd' P v hb
  have hBL0 : Q.Le 0 (mq (thBL L)) := ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))
  have hc0 : Q.Le 0 (invSucc (2 * L + 1)) := invSucc_nonneg _
  have hcB : R.Eqv (R.ofQ (invSucc (2 * L + 1)) * R.ofQ (mq (thBL L))) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (invSucc (2 * L + 1))) (.const (mq (thBL L)))) (e2 := .const 1)
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc thBL; simp only [mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have hcL : Q.Le (invSucc (2 * L + 1)) (invSucc L) := invSucc_anti (by omega)
  have hLB : Q.Le (mq (L + 1)) (mq (thBL L)) := ofInt_le (Int.ofNat_le.2 (by unfold thBL; omega))
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 11) fun k => ?_)
  obtain ⟨S, T, hρ⟩ := rat_near L (chE L P k) (R.le_trans (R.ofQ_le (invSucc_nonneg L)) hy0) hy1
  have hrr : R.Eqv (R.ofQ (qr (S + 1) T) * R.ofQ (qr (T + 1) S)) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (qr (S + 1) T)) (.const (qr (T + 1) S))) (e2 := .const 1)
      fun v => by
        simp only [RE.ev]; unfold qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have hη := R.le_trans hρ (R.ofQ_le (invSucc_anti (show 2 * L + 1 ≤ chE L P k from
    Nat.le_trans (Nat.le_succ _) (eF_d (thBL_pos L) (Nat.succ_pos _)))))
  -- bounds on `y, r, z, r'`
  have by0 : R.Le (R.ofQ (invSucc (2 * L + 1))) y := R.le_trans (R.ofQ_le hcL) hy0
  have by1 : R.Le y (R.ofQ (mq (thBL L))) := R.le_trans hy1 (R.ofQ_le hLB)
  have br0 : R.Le (R.ofQ (invSucc (2 * L + 1))) (R.ofQ (qr (S + 1) T)) :=
    R.le_trans (R.le_of_eqv (R.ofQ_eqv (show Q.Eqv (invSucc (2 * L + 1))
      (invSucc L + -invSucc (2 * L + 1)) by
        unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring)))
      (near_lo hy0 hη)
  have br1 : R.Le (R.ofQ (qr (S + 1) T)) (R.ofQ (mq (thBL L))) :=
    R.le_trans (near_hi hy1 hη) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _)
      (Q.le_trans (invSucc_le_one _) (ofInt_le (Int.ofNat_le.2 (show 1 ≤ L + 1 by omega)))))
      (Q.le_of_eqv (show Q.Eqv (mq (L + 1) + mq (L + 1)) (mq (thBL L)) by
        unfold Q.Eqv mq ofInt thBL; simp only [add_num, add_den]; push_cast; iring))))
  have hyz : R.Eqv (y * z) (R.ofQ 1) := R.eqv_trans (R.mul_comm _ _) hzy
  obtain ⟨bz0, bz1⟩ := inv_bounds hyz hcB (R.ofQ_le hc0) (R.ofQ_le hBL0) hz0 by0 by1
  have hr'0 := qr_nonneg' T S
  obtain ⟨br'0, br'1⟩ := inv_bounds hrr hcB (R.ofQ_le hc0) (R.ofQ_le hBL0) hr'0 br0 br1
  obtain ⟨sy0, sy1, ay⟩ := sqbL L by0 by1
  obtain ⟨sr0, sr1, ar⟩ := sqbL L br0 br1
  obtain ⟨sz0, sz1, az⟩ := sqbL L bz0 bz1
  obtain ⟨sr'0, sr'1, ar'⟩ := sqbL L br'0 br'1
  -- the scaled squares
  have hsq1 : R.Eqv (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P)))
      (R.ofQ (qr (S + 1) T) * R.ofQ (qr (S + 1) T) * R.ofQ (invSucc P * invSucc P)) :=
    RE.eqv [] (e1 := .const (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P)))
      (e2 := .mul (.mul (.const (qr (S + 1) T)) (.const (qr (S + 1) T))) (.const (invSucc P * invSucc P)))
      fun _ => Q.eqv_refl _
  have hsq2 : R.Eqv (R.ofQ (qr (T + 1) S * qr (T + 1) S)) (R.ofQ (qr (T + 1) S) * R.ofQ (qr (T + 1) S)) :=
    RE.eqv [] (e1 := .const (qr (T + 1) S * qr (T + 1) S))
      (e2 := .mul (.const (qr (T + 1) S)) (.const (qr (T + 1) S))) fun _ => Q.eqv_refl _
  -- dominations and the rational identity
  have hY := ptw_dbound hw (pt_dbound (chL0 L P) (low_scale L P sy0))
  have hR1 := ptw_dbound hw (pt_dbound (chL0 L P) (R.le_of_le_of_eqv (low_scale L P sr0) (R.eqv_symm hsq1)))
  have hZ := ptw_dbound hw (pt_dbound (thL0 L) sz0)
  have hR2 := ptw_dbound hw (pt_dbound (thL0 L) (R.le_of_le_of_eqv sr'0 (R.eqv_symm hsq2)))
  have hrat := theta_chi_rat S T P v hb h0 hz hev hfib hneg hR1 hR2
  have c1 : Eqv (dLim _ h1) (dLim _ hY) := dLim_congr _ _ fun n => eqv_refl _
  have c2 : Eqv (dLim _ h2) (dLim _ hZ) := dLim_congr _ _ fun n => eqv_refl _
  -- closeness of the arguments
  have hsq_y : R.Le (R.abs (y * y + -(R.ofQ (qr (S + 1) T) * R.ofQ (qr (S + 1) T)))) (R.ofQ (invSucc (chD L P k))) :=
    sq_near ay ar hρ (eF_a (thBL_pos L) (Nat.succ_pos _))
  have hsq_z : R.Le (R.abs (R.ofQ (qr (T + 1) S) * R.ofQ (qr (T + 1) S) + -(z * z))) (R.ofQ (invSucc (chD L P k))) :=
    sq_near_inv hzy hrr az ar' hρ (eF_b (thBL_pos L) (Nat.succ_pos _))
  have hD1 : R.Le (R.abs (y * y * R.ofQ (invSucc P * invSucc P) +
      -R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))))
      (R.ofQ (invSucc (psD (chKy L P) 0 (thBL L * thBL L) (thBL L * (k + 1))))) := by
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _)
      (R.neg_respects hsq1)) (RE.eqv [y, R.ofQ (qr (S + 1) T)]
        (e1 := .add (.mul (.mul (.var 0) (.var 0)) (.const (invSucc P * invSucc P)))
          (.neg (.mul (.mul (.var 1) (.var 1)) (.const (invSucc P * invSucc P)))))
        (e2 := .mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
          (.const (invSucc P * invSucc P))) fun v => by qring)))
      (abs_scale_le (cq_nonneg P) (cq_le1 P) hsq_y)) (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have hD2 : R.Le (R.abs (R.ofQ (qr (T + 1) S * qr (T + 1) S) + -(z * z)))
      (R.ofQ (invSucc (psD (thK0 L) 0 (thBL L * thBL L) (2 * (P + 1) * (k + 1))))) :=
    R.le_trans (R.le_of_eqv_of_le (R.abs_respects (R.add_respects hsq2 (R.eqv_refl _))) hsq_z)
      (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
  have hs1 : R.Le (R.abs (y * y * R.ofQ (invSucc P * invSucc P))) (R.ofQ (mq (thBL L * thBL L))) :=
    abs_scale_le (cq_nonneg P) (cq_le1 P) sy1
  have hs2 : R.Le (R.abs (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))))
      (R.ofQ (mq (thBL L * thBL L))) :=
    R.le_of_eqv_of_le (R.abs_respects hsq1) (abs_scale_le (cq_nonneg P) (cq_le1 P) sr1)
  have d1 := psiw_close hw hY hR1 hs1 hs2 hD1
  have d2 := psiw_close hw hR2 hZ (R.le_of_eqv_of_le (R.abs_respects hsq2) sr'1) sz1 hD2
  -- assemble
  have n1 : R.Le (R.abs (y + -R.ofQ (qr (S + 1) T)) * norm (dLim _ hY)) (R.ofQ (invSucc k)) :=
    lin_near hρ (norm_nonneg _) (dLim_bd hY) (eF_c (thBL_pos L) (Nat.succ_pos _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (eqv_refl _) c1)
    (neg_respects (mul_respects (eqv_refl _) c2)))) (R.le_trans (theta_err_chi y _ _ _ _ _ _ hrat) ?_)
  exact sum11 n1 (prod5 ar (norm_nonneg _) d1) (prod5 (tauG_bd P v hb) (norm_nonneg _) d2)

end Cx

end TDLean.Constructive
