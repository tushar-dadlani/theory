/-
  TDLean.Constructive.CxZeroFree -- **a zero-free region `σ ≥ 1 − c/log⁹ t`**.

  With `N = 2^a − 1` (so `log(N+1) ≤ a`), the bounds of `Cx.zeta_log_bound` and `Cx.zeta_shift`
  become `|ζ| ≤ D(a) = O(a)` and `|ζ(s+h) − ζ(s)| ≤ L(a) h + small`, `L(a) = O(a²)`. With
  `X = 16 L⁴ (B+2)³ D = O(a⁹)` and `h = 1/(X+1)`: **if `1 ≤ |t| ≤ T` and
  `1 − h/4 ≤ σ ≤ 1` then `|ζ(σ+it)| ≥ L h/4`** (`Cx.zero_free`), whenever `a` is admissible
  (`Cx.zGood`, a decidable condition, satisfied by `a ≈ C log T`). If `|ζ(σ+it)|` were smaller,
  the shift bound would make `|ζ(1+h+it)| ≤ 2Lh`, contradicting 3–4–1 (`Cx.contra341`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaLip
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The constants -/

/-- The disk radius for `|t| ≤ T`. -/
abbrev zS (T : Nat) : Nat := 2 * T + 3
/-- The Lipschitz constant, `O(a²)`. -/
abbrev zL (a : Nat) : Nat := eN1 * (2 * a * (a + 1) + 4 * (a + 1) + 8)
/-- The bound of `ζ`, `O(a)`. -/
abbrev zD (a : Nat) : Nat := eN1 * (2 * (1 + a) + 4) + 1
/-- The bound of `η` near `1` on the real axis. -/
abbrev zB : Nat := etaB 0 (lineS 0)
/-- `X = 16 L⁴ (B+2)³ D = O(a⁹)`; the region has width `h = 1/(X+1)`. -/
abbrev zX (a : Nat) : Nat := lX zB (zL a) (zD a)
/-- The precision of the tails. -/
abbrev zk (a : Nat) : Nat := 4 * (zX a + 1)

/-- **Admissible bit lengths** `a` for `|t| ≤ T` (decidable). -/
def zGood (T a : Nat) : Prop :=
  zS T ≤ 2 ^ a - 1 ∧ (4 * Kb1 (zS T) * (zk a + 1) + 1) ^ (1 + 1) ≤ 2 ^ a - 1 + 1 ∧
    a + 1 ≤ 4 * zX a + 4 ∧ 1 ≤ zL a

instance (T a : Nat) : Decidable (zGood T a) := by unfold zGood; infer_instance

/-! ## Numerical bounds -/

theorem lnat_bits_le (a : Nat) : R.Le (R.lnat (2 ^ a - 1)) (R.ofQ (mq a)) :=
  R.le_trans (R.le_of_eqv (lnat_pow2 a)) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) (R.lnat_le_nat 1)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq a)) (.const (mq 1))) (e2 := .const (mq a)) fun v => by qr2)))

theorem lnat_bits_le1 (a : Nat) : R.Le (R.lnat (2 ^ a - 1 + 1)) (R.ofQ (mq (a + 1))) := by
  have h := Nat.one_le_two_pow (n := a)
  have h2 : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [Nat.pow_succ]; omega
  refine R.le_trans (lnat_le_bits (a := a + 1) (by omega)) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) (R.lnat_le_nat 1)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (a + 1))) (.const (mq 1))) (e2 := .const (mq (a + 1)))
      fun v => by qr2)))

theorem mq_mul (a b : Nat) : R.Eqv (R.ofQ (mq a) * R.ofQ (mq b)) (R.ofQ (mq (a * b))) :=
  RE.eqv [] (e1 := .mul (.const (mq a)) (.const (mq b))) (e2 := .const (mq (a * b))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]
    first | iring | (push_cast; iring)

theorem mq_add (a b : Nat) : R.Eqv (R.ofQ (mq a) + R.ofQ (mq b)) (R.ofQ (mq (a + b))) :=
  RE.eqv [] (e1 := .add (.const (mq a)) (.const (mq b))) (e2 := .const (mq (a + b))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, Int.natCast_mul]
    first | iring | (push_cast; iring)

/-- **The Lipschitz constant of `Cx.zeta_shift` is `≤ L(a)`.** -/
theorem lip_le (a : Nat) :
    R.Le (R.ofQ (mq 2) * R.exp (R.ofQ 1) * R.lnat (2 ^ a - 1) * (R.ofQ 1 + R.lnat (2 ^ a - 1)) +
        R.ofQ (mq 4) * R.exp (R.ofQ 1) * R.lnat (2 ^ a - 1 + 1) + R.ofQ (mq 8) * R.exp (R.ofQ 1))
      (R.ofQ (mq (zL a))) := by
  have he := R.exp_nonneg (R.ofQ 1)
  have hl := R.lnat_nonneg (2 ^ a - 1)
  have hl1 := R.lnat_nonneg (2 ^ a - 1 + 1)
  have q := fun n => R.ofQ_le (ofInt_nonneg n)
  have h2e : R.Le (R.ofQ (mq 2) * R.exp (R.ofQ 1)) (R.ofQ (mq 2) * R.ofQ (mq eN1)) :=
    R.mul_le_mul_left' (q 2) e_le
  have t1 := rmul_le2 (rmul_le2 h2e (lnat_bits_le a) (R.mul_nonneg (q 2) (q _)) (hl))
    (R.add_le_add (R.le_refl (R.ofQ 1)) (lnat_bits_le a))
    (R.mul_nonneg (R.mul_nonneg (q 2) (q _)) (q _)) (R.add_nonneg' (R.ofQ_le (by
      unfold Q.Le; decide)) hl)
  have t2 := rmul_le2 (R.mul_le_mul_left' (q 4) e_le) (lnat_bits_le1 a)
    (R.mul_nonneg (q 4) (q _)) hl1
  have t3 := R.mul_le_mul_left' (q 8) e_le
  refine R.le_trans (R.add_le_add (R.add_le_add t1 t2) t3) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.mul (.mul (.mul (.const (mq 2)) (.const (mq eN1)))
      (.const (mq a))) (.add (.const 1) (.const (mq a))))
      (.mul (.mul (.const (mq 4)) (.const (mq eN1))) (.const (mq (a + 1)))))
      (.mul (.const (mq 8)) (.const (mq eN1))))
    (e2 := .const (mq (zL a))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
      first | iring | (push_cast; iring)

/-- **The bound of `Cx.zeta_log_bound` is `≤ D(a)`.** -/
theorem logb_le (a : Nat) :
    R.Le (R.ofQ (mq 2) * R.exp (R.ofQ 1) * (R.ofQ 1 + R.lnat (2 ^ a - 1)) +
        R.ofQ (mq 4) * R.exp (R.ofQ 1) + R.ofQ 1) (R.ofQ (mq (zD a))) := by
  have hl := R.lnat_nonneg (2 ^ a - 1)
  have q := fun n => R.ofQ_le (ofInt_nonneg n)
  have t1 := rmul_le2 (R.mul_le_mul_left' (q 2) e_le) (R.add_le_add (R.le_refl (R.ofQ 1))
    (lnat_bits_le a)) (R.mul_nonneg (q 2) (q _)) (R.add_nonneg' (R.ofQ_le (by
      unfold Q.Le; decide)) hl)
  have t2 := R.mul_le_mul_left' (q 4) e_le
  refine R.le_trans (R.add_le_add (R.add_le_add t1 t2) (R.le_refl _)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.mul (.mul (.const (mq 2)) (.const (mq eN1)))
      (.add (.const 1) (.const (mq a)))) (.mul (.const (mq 4)) (.const (mq eN1)))) (.const 1))
    (e2 := .const (mq (zD a))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
      first | iring | (push_cast; iring)

/-- The rational identity `1/(4X+4) + 5/(4X+4) + 2/(4X+4) = 2/(X+1)`. -/
theorem width_eqv (X : Nat) :
    Q.Eqv (invSucc (4 * X + 3) + (invSucc X + invSucc (4 * X + 3)) + invSucc (2 * X + 1))
      (mq 2 * invSucc X) := by
  unfold Q.Eqv invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]
  first | iring | (push_cast; iring)

theorem tail_q (X : Nat) :
    Q.Le (invSucc (4 * (X + 1)) + invSucc (4 * (X + 1))) (invSucc (2 * X + 1)) := by
  unfold Q.Le invSucc; simp only [add_num, add_den, Int.natCast_mul]; push_cast; iring_nf; omega

/-! ## The region -/

/-- **The core of the zero-free region**, over generic constants. For admissible `a`, `1 ≤ |t| ≤ T` and `1 − h/4 ≤ σ ≤ 1`
  (`h = 1/(X+1)`, `X = O(a⁹)`), `|ζ(σ+it)| ≥ L h/4`. -/
theorem zero_free_core {T S N A L D X k B : Nat} (hSN : S ≤ N)
    (hNK : (4 * Kb1 S * (k + 1) + 1) ^ (1 + 1) ≤ N + 1) (hk : k = 4 * (X + 1))
    (hXd : X = lX B L D) (hB : etaB 0 (lineS 0) = B) (hL1 : 1 ≤ L) (hA : A ≤ 4 * X + 4)
    (hST : 2 + (T + T) ≤ S)
    (hlog1 : R.Le (R.lnat (N + 1)) (R.ofQ (mq A)))
    (hLip : R.Le (R.ofQ (mq 2) * R.exp (R.ofQ 1) * R.lnat N * (R.ofQ 1 + R.lnat N) +
        R.ofQ (mq 4) * R.exp (R.ofQ 1) * R.lnat (N + 1) + R.ofQ (mq 8) * R.exp (R.ofQ 1))
      (R.ofQ (mq L)))
    (hDb : R.Le (R.ofQ (mq 2) * R.exp (R.ofQ 1) * (R.ofQ 1 + R.lnat N) +
        R.ofQ (mq 4) * R.exp (R.ofQ 1) + R.ofQ 1) (R.ofQ (mq D))) {σ t : R}
    (ht1 : R.Le (R.ofQ 1) (R.abs t)) (htT : R.Le (R.abs t) (R.ofQ (mq T)))
    (hσ1 : R.Le (R.ofQ 1 + -R.ofQ (invSucc (4 * X + 3))) σ) (hσ2 : R.Le σ (R.ofQ 1 + R.ofQ (invSucc X)))
    (hs : ZStrip 1 ⟨σ, t⟩) (hS : R.Le (norm (⟨σ, t⟩ : Cx)) (R.ofQ (mq S))) :
    R.Le (R.ofQ (mq L * invSucc (4 * X + 3)))
      (norm (zetaC 1 S ⟨σ, t⟩ hs hS (apart1 ht1))) := by
  subst hk
  refine R.le_of_le_imp fun hx => False.elim ?_
  have q := fun n => R.ofQ_le (ofInt_nonneg n)
  -- the shift `d = 1 + h − σ ∈ [0, h + h/4]`
  have d0 : R.Le (R.ofQ 0) ((R.ofQ 1 + R.ofQ (invSucc (X))) + -σ) := R.sub_nonneg hσ2
  have dle : R.Le ((R.ofQ 1 + R.ofQ (invSucc (X))) + -σ)
      (R.ofQ (invSucc (X) + invSucc (4 * X + 3))) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hσ1)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.add (.const 1) (.const (invSucc (X)))) (.neg (.add (.const 1)
        (.neg (.const (invSucc (4 * X + 3)))))))
      (e2 := .const (invSucc (X) + invSucc (4 * X + 3))) fun v => by qringc))
  -- the shifted point `1 + h + it`
  have es' : Eqv ((⟨σ, t⟩ : Cx) + ofR ((R.ofQ 1 + R.ofQ (invSucc (X))) + -σ))
      ⟨R.ofQ 1 + R.ofQ (invSucc (X)), t⟩ :=
    ⟨RE.eqv [σ] (e1 := .add (.var 0) (.add (.add (.const 1) (.const (invSucc (X))))
        (.neg (.var 0)))) (e2 := .add (.const 1) (.const (invSucc (X)))) fun v => by qringc,
     RE.eqv [t] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qr2⟩
  have hσX : R.Le (R.ofQ 1 + R.ofQ (invSucc (X))) (R.ofQ 1 + R.ofQ (invSucc (X))) :=
    R.le_refl _
  have hs' : ZStrip 1 ((⟨σ, t⟩ : Cx) + ofR ((R.ofQ 1 + R.ofQ (invSucc (X))) + -σ)) :=
    R.le_trans (R.le_trans (R.ofQ_le (invSucc_le_one 1)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) fun v => by qr2)) (R.add_le_add
        (R.le_refl _) (R.ofQ_le (invSucc_nonneg _))))) (R.le_of_eqv (R.eqv_symm es'.1))
  have hnorm1 : R.Le (norm (⟨R.ofQ 1 + R.ofQ (invSucc (X)), t⟩ : Cx)) (R.ofQ (mq (S))) :=
    R.le_mq_up (norm_mk_le (abs_sigma_le (invSucc_nonneg _) (invSucc_le_one _)) htT) (by omega)
  have hS' : R.Le (norm ((⟨σ, t⟩ : Cx) + ofR ((R.ofQ 1 + R.ofQ (invSucc (X))) + -σ)))
      (R.ofQ (mq (S))) := R.le_of_eqv_of_le (norm_respects es') hnorm1
  have ht' : R.Le (R.ofQ 1)
      (R.abs ((⟨σ, t⟩ : Cx) + ofR ((R.ofQ 1 + R.ofQ (invSucc (X))) + -σ)).im) :=
    R.le_trans ht1 (R.le_of_eqv (R.abs_respects (R.eqv_symm es'.2)))
  have hy0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (4 * X + 3))) := R.ofQ_le (invSucc_nonneg _)
  have hyL : R.Le (R.ofQ (invSucc (4 * X + 3)) * R.lnat (N + 1)) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left' hy0 hlog1) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (invSucc (4 * X + 3))) (.const (mq A)))
      (e2 := .const (ofInt ((A : Nat) : Int) * invSucc (4 * X + 3))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
          Int.natCast_mul]; first | iring | (push_cast; iring))) (R.ofQ_le (Q.le_trans (ofInt_mul_invSucc_le
            (m := 0) (by omega)) (by unfold Q.Le invSucc; decide))))
  have sh := zeta_shift d0 hs hS hs' hS' hSN hNK ht1 ht' hy0 hσ1 hyL
  -- `|ζ(1+h+it)| ≤ 2 L h`
  have hkt : R.Le (R.ofQ (invSucc (4 * (X + 1))) + R.ofQ (invSucc (4 * (X + 1))))
      (R.ofQ (mq (L)) * R.ofQ (invSucc (2 * X + 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (4 * (X + 1))))
      (.const (invSucc (4 * (X + 1))))) (e2 := .const (invSucc (4 * (X + 1)) + invSucc (4 * (X + 1))))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le (tail_q (X))) (R.le_trans
        (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * X + 1)))
          (e2 := .mul (.const 1) (.const (invSucc (2 * X + 1)))) fun v => by qr2))
        (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (show Q.Le 1 (mq 1) by
          unfold Q.Le mq ofInt; decide)) (R.ofQ_le (invSucc_nonneg _))) (R.mul_le_mul_nonneg
            (R.ofQ_le (ofInt_le (Int.ofNat_le.2 hL1))) (R.ofQ_le (invSucc_nonneg _))))))
  have n1' : R.Le (norm (zetaC 1 (S) ((⟨σ, t⟩ : Cx) +
      ofR ((R.ofQ 1 + R.ofQ (invSucc (X))) + -σ)) hs' hS' (apart1 ht')))
      (R.ofQ (mq (2 * L) * invSucc (X))) := by
    have ec := add_sub_cancel'' (zetaC 1 S ((⟨σ, t⟩ : Cx) +
      ofR ((R.ofQ 1 + R.ofQ (invSucc X)) + -σ)) hs' hS' (apart1 ht'))
      (zetaC 1 S ⟨σ, t⟩ hs hS (apart1 ht1))
    have hs2 := R.le_trans (norm_add_le _ _) (R.add_le_add sh hx)
    have hlip := R.le_trans (R.mul_le_mul_left' d0 hLip) (R.mul_le_mul_nonneg dle
      (R.ofQ_le (ofInt_nonneg L)))
    refine R.le_of_eqv_of_le (norm_respects ec) (R.le_trans hs2 (R.le_trans (R.add_le_add
      (R.add_le_add hlip hkt) (R.le_refl _)) (R.le_of_eqv ?_)))
    refine R.eqv_trans (RE.eqv [] (e1 := .add (.add (.mul (.const (invSucc (X) +
        invSucc (4 * X + 3))) (.const (mq (L)))) (.mul (.const (mq (L)))
        (.const (invSucc (2 * X + 1))))) (.const (mq (L) * invSucc (4 * X + 3))))
      (e2 := .const (mq (L) * (invSucc (4 * X + 3) + (invSucc (X) +
        invSucc (4 * X + 3)) + invSucc (2 * X + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq,
          ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)) (R.ofQ_eqv ?_)
    refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (width_eqv _)) ?_
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)
  have hZs' : ZHalf (X) ((⟨σ, t⟩ : Cx) + ofR ((R.ofQ 1 + R.ofQ (invSucc (X))) + -σ)) :=
    R.le_of_eqv (R.eqv_symm es'.1)
  have n1 : R.Le (norm (zeta (X) ⟨R.ofQ 1 + R.ofQ (invSucc (X)), t⟩ hσX))
      (R.ofQ (mq (2 * L) * invSucc (X))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (zeta_eqv hσX hZs' (eqv_symm es'))
      (zeta_eqv_zetaC hZs' hs' hS' (apart1 ht')))) n1'
  -- `|ζ(1+h)|` and `|ζ(1+h+2it)|`
  have W3 := W_sigma 0 (X)
  have b0 := normSq_le_of_norm (R.le_of_eqv_of_le (norm_respects (zeta_eqv_zetaC hσX W3.1.1
    W3.1.2 ⟨X, W3.2⟩)) (hB ▸ zetaC_norm_le W3))
  have hs2 : ZStrip 1 ⟨R.ofQ 1 + R.ofQ (invSucc (X)), t + t⟩ :=
    R.le_trans (R.ofQ_le (invSucc_le_one 1)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) fun v => by qr2)) (R.add_le_add
        (R.le_refl _) (R.ofQ_le (invSucc_nonneg _))))
  have hS2 : R.Le (norm (⟨R.ofQ 1 + R.ofQ (invSucc (X)), t + t⟩ : Cx)) (R.ofQ (mq (S))) :=
    R.le_mq_up (norm_mk_le (abs_sigma_le (invSucc_nonneg _) (invSucc_le_one _))
      (R.le_trans (R.abs_add_le _ _) (RE.le_mq_sum htT htT))) (by omega)
  have ht2 : R.Le (R.ofQ 1) (R.abs (⟨R.ofQ 1 + R.ofQ (invSucc (X)), t + t⟩ : Cx).im) :=
    R.le_trans ht1 (abs_add_self_ge t)
  have hNK2 : (4 * Kb1 (S) + 1) ^ (1 + 1) ≤ N + 1 :=
    Nat.le_trans (Nat.pow_le_pow_left (by
      have := Nat.mul_le_mul_left (4 * Kb1 (S)) (show 1 ≤ 4 * (X + 1) + 1 by omega)
      rw [Nat.mul_one] at this; omega) _) hNK
  have lb := zeta_log_bound hs2 hS2 hSN hNK2 ht2 (y := R.ofQ 0) (R.le_refl _)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 0)))
      (e2 := .add (.const 1) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _)
        (R.ofQ_le (invSucc_nonneg _))))
    (R.le_trans (R.le_of_eqv (RE.eqv [R.lnat (N + 1)] (e1 := .mul (.const 0) (.var 0))
      (e2 := .const 0) fun v => by qr2)) (R.ofQ_le (by unfold Q.Le; decide)))
  have e2 : Eqv (zeta X ⟨R.ofQ 1 + R.ofQ (invSucc X), t + t⟩ hσX)
      (zetaC 1 S ⟨R.ofQ 1 + R.ofQ (invSucc X), t + t⟩ hs2 hS2 (apart1 ht2)) :=
    zeta_eqv_zetaC (s := ⟨R.ofQ 1 + R.ofQ (invSucc X), t + t⟩) hσX hs2 hS2 (apart1 ht2)
  have n2 : R.Le (norm (zeta X ⟨R.ofQ 1 + R.ofQ (invSucc X), t + t⟩ hσX)) (R.ofQ (mq D)) :=
    R.le_of_eqv_of_le (norm_respects e2) (R.le_trans lb hDb)
  have b2 := normSq_le_of_norm n2
  exact contra341 (B := B) (L := L) (D := D) (X := X) hXd (normSq_nonneg _)
    (normSq_nonneg _) (normSq_nonneg _) b0 (normSq_le_of_norm n1) b2 (zeta_341 hσX t)

/-- **The region continued to `σ ≤ 1 + h`.** -/
theorem zero_free' {T a : Nat} (hg : zGood T a) {σ t : R}
    (ht1 : R.Le (R.ofQ 1) (R.abs t)) (htT : R.Le (R.abs t) (R.ofQ (mq T)))
    (hσ1 : R.Le (R.ofQ 1 + -R.ofQ (invSucc (4 * zX a + 3))) σ) (hσ2 : R.Le σ (R.ofQ 1 + R.ofQ (invSucc (zX a))))
    (hs : ZStrip 1 ⟨σ, t⟩) (hS : R.Le (norm (⟨σ, t⟩ : Cx)) (R.ofQ (mq (zS T)))) :
    R.Le (R.ofQ (mq (zL a) * invSucc (4 * zX a + 3)))
      (norm (zetaC 1 (zS T) ⟨σ, t⟩ hs hS (apart1 ht1))) := by
  obtain ⟨hSN, hNK, hXa, hL1⟩ := hg
  have hNK' : (4 * Kb1 (zS T) * (zk a + 1) + 1) ^ (1 + 1) ≤ 2 ^ a - 1 + 1 := hNK
  exact zero_free_core (A := a + 1) hSN hNK' rfl rfl rfl hL1 (by omega) (by unfold zS; omega)
    (lnat_bits_le1 a) (lip_le a) (logb_le a) ht1 htT hσ1 hσ2 hs hS

theorem le_one_add {σ : R} {q : Q} (hq : Q.Le 0 q) (h : R.Le σ (R.ofQ 1)) : R.Le σ (R.ofQ 1 + R.ofQ q) :=
  R.le_trans h (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0))
    fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.ofQ_le hq)))

/-- **A zero-free region**: for admissible `a`, `1 ≤ |t| ≤ T` and `1 − h/4 ≤ σ ≤ 1`
  (`h = 1/(X+1)`, `X = O(a⁹)`), `|ζ(σ+it)| ≥ L h/4`. -/
theorem zero_free {T a : Nat} (hg : zGood T a) {σ t : R}
    (ht1 : R.Le (R.ofQ 1) (R.abs t)) (htT : R.Le (R.abs t) (R.ofQ (mq T)))
    (hσ1 : R.Le (R.ofQ 1 + -R.ofQ (invSucc (4 * zX a + 3))) σ) (hσ2 : R.Le σ (R.ofQ 1))
    (hs : ZStrip 1 ⟨σ, t⟩) (hS : R.Le (norm (⟨σ, t⟩ : Cx)) (R.ofQ (mq (zS T)))) :
    R.Le (R.ofQ (mq (zL a) * invSucc (4 * zX a + 3)))
      (norm (zetaC 1 (zS T) ⟨σ, t⟩ hs hS (apart1 ht1))) :=
  zero_free' hg ht1 htT hσ1 (le_one_add (invSucc_nonneg _) hσ2) hs hS

/-! ## An explicit admissible bit length -/

theorem eN1_ge2 : 2 ≤ eN1 := by
  have h1 := R.one_add_le_exp (t := R.ofQ 1) (R.ofQ_le (by unfold Q.Le; decide))
  have h2 : R.Le (R.ofQ (mq 2)) (R.ofQ (mq eN1)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 2)) (e2 := .add (.const 1) (.const 1))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)) (R.le_trans h1 e_le)
  have h3 := R.ofQ_le_reflect h2
  unfold Q.Le mq ofInt at h3; simp only at h3; omega

/-- The constant of `X ≤ M a⁹`. -/
abbrev zM : Nat := 16 * 20 ^ 4 * 9 * eN1 ^ 5 * (zB + 2) ^ 3

theorem zL_le {a : Nat} (ha : 1 ≤ a) : zL a ≤ 20 * eN1 * (a * a) := by
  have h : 2 * a * (a + 1) + 4 * (a + 1) + 8 ≤ 20 * (a * a) := by
    have h1 : a ≤ a * a := Nat.le_mul_self a
    have e : 2 * a * (a + 1) = 2 * (a * a) + 2 * a := by iring
    omega
  have := Nat.mul_le_mul_left eN1 h
  have e : eN1 * (20 * (a * a)) = 20 * eN1 * (a * a) := by iring
  unfold zL; omega

theorem zD_le {a : Nat} (ha : 1 ≤ a) : zD a ≤ 9 * eN1 * a := by
  have h2 := eN1_ge2
  have h : eN1 * (2 * (1 + a) + 4) = 2 * (eN1 * a) + 6 * eN1 := by iring
  have h3 : eN1 ≤ eN1 * a := Nat.le_mul_of_pos_right _ ha
  have e : 9 * eN1 * a = 9 * (eN1 * a) := by iring
  unfold zD; omega

theorem zX_le {a : Nat} (ha : 1 ≤ a) : zX a ≤ zM * a ^ 9 := by
  have hL := Nat.pow_le_pow_left (zL_le ha) 4
  have hD := zD_le ha
  have h1 : zX a ≤ 16 * (20 * eN1 * (a * a)) ^ 4 * (zB + 2) ^ 3 * (9 * eN1 * a) := by
    unfold zX lX
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hL) (Nat.le_refl _)) hD
  have e : 16 * (20 * eN1 * (a * a)) ^ 4 * (zB + 2) ^ 3 * (9 * eN1 * a) = zM * a ^ 9 := by
    unfold zM; iring
  omega

theorem zL_pos (a : Nat) : 1 ≤ zL a := by
  have := eN1_ge2
  have h : 8 ≤ 2 * a * (a + 1) + 4 * (a + 1) + 8 := by omega
  have := Nat.mul_le_mul this h
  unfold zL; omega

theorem a_le_zX {a : Nat} (ha : 1 ≤ a) : a + 1 ≤ 4 * zX a + 4 := by
  have hL : a ≤ zL a := by
    have := eN1_ge2
    have h : a ≤ 2 * a * (a + 1) + 4 * (a + 1) + 8 := by
      have : a ≤ a * (a + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have e : 2 * a * (a + 1) = 2 * (a * (a + 1)) := by iring
      omega
    have := Nat.mul_le_mul (show 1 ≤ eN1 by omega) h
    unfold zL; omega
  have hp := zL_pos a
  have h4 : zL a ≤ zL a ^ 4 := by
    have : zL a ^ 4 = zL a * zL a ^ 3 := by iring
    rw [this]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)
  have hD : 1 ≤ zD a := by unfold zD; omega
  have hB : 1 ≤ (zB + 2) ^ 3 := Nat.pow_pos (by omega)
  have hX : zL a ^ 4 ≤ zX a := by
    unfold zX lX
    have e : 16 * zL a ^ 4 * (zB + 2) ^ 3 * zD a = zL a ^ 4 * (16 * (zB + 2) ^ 3 * zD a) := by
      iring
    rw [e]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (by omega) hB) hD)
  omega

/-- The constant of `(4 K₁ (k+1) + 1)² ≤ Q² a¹⁸`. -/
abbrev zQ (T : Nat) : Nat := 40 * Kb1 (zS T) * zM

/-- `G` with `Q² · S < 2^G`. -/
abbrev zG (T : Nat) : Nat := Nat.log2 (zQ T * zQ T * zS T) + 1

/-- **The explicit admissible bit length** `a = 128 (G + 8)`, `G ≈ log₂(Q² S) = O(log T)`:
  so `a = O(log T)` and the region has width `1/(X+1)` with `X = O(a⁹) = O(log⁹ T)`. -/
abbrev zA (T : Nat) : Nat := 128 * (zG T + 8)

theorem pow_two_ge (c : Nat) : c ≤ 2 ^ c := Nat.le_of_lt (Nat.lt_two_pow_self)

/-- `128 z ≤ 2^{7z}` for `z ≥ 1`. -/
theorem lin_le_pow {z : Nat} (hz : 1 ≤ z) : 128 * z ≤ 2 ^ (7 * z) := by
  have h1 : z ≤ 2 ^ (z - 1) := by have := @Nat.lt_two_pow_self (z - 1); omega
  have h2 : 2 ^ (z - 1) ≤ 2 ^ (7 * z - 7) := Nat.pow_le_pow_right (by omega) (by omega)
  have e : 2 ^ (7 * z) = 2 ^ 7 * 2 ^ (7 * z - 7) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [e]; have : 2 ^ 7 = 128 := rfl; rw [this]
  exact Nat.mul_le_mul_left 128 (Nat.le_trans h1 h2)

theorem zA_good (T : Nat) : zGood T (zA T) := by
  obtain ⟨z, hz⟩ : ∃ z, z = zG T + 8 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 128 * z := ⟨_, rfl⟩
  have hzA : zA T = a := by rw [ha, hz]
  rw [hzA]
  have hz1 : 1 ≤ z := by omega
  have ha1 : 1 ≤ a := by omega
  have hQ1 : 1 ≤ zQ T := by
    unfold zQ zM
    have := eN1_ge2
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by unfold Kb1; omega))
      (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega)))
  have hS0 : 1 ≤ zS T := by unfold zS; omega
  have hQS : zQ T * zQ T * zS T < 2 ^ zG T := Nat.lt_log2_self
  have hGz : 2 ^ zG T ≤ 2 ^ z := Nat.pow_le_pow_right (by omega) (by omega)
  -- `a¹⁸ ≤ 2^{126 z}`
  have h18 : a ^ 18 ≤ 2 ^ (126 * z) := by
    have := Nat.pow_le_pow_left (ha ▸ lin_le_pow hz1) 18
    rw [← Nat.pow_mul] at this
    have e : 7 * z * 18 = 126 * z := by iring
    rw [e] at this; exact this
  have hfin : 2 ^ z * 2 ^ (126 * z) ≤ 2 ^ a := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hS1 : zS T ≤ zQ T * zQ T * zS T := Nat.le_mul_of_pos_left _ (Nat.mul_pos hQ1 hQ1)
  have hza : 2 ^ z ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, ?_, a_le_zX ha1, zL_pos a⟩
  · omega
  · have hX := zX_le ha1
    have hK : 1 ≤ Kb1 (zS T) := by unfold Kb1; omega
    have hM : 1 ≤ zM := by
      unfold zM; have := eN1_ge2
      exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
    have ha9 : 1 ≤ a ^ 9 := Nat.one_le_pow _ _ ha1
    have hbase : 4 * Kb1 (zS T) * (zk a + 1) + 1 ≤ zQ T * a ^ 9 := by
      have hMa : 1 ≤ zM * a ^ 9 := Nat.mul_pos hM ha9
      have h1 : zk a + 1 ≤ 9 * (zM * a ^ 9) := by unfold zk; omega
      have h2 := Nat.mul_le_mul_left (Kb1 (zS T)) h1
      have hP : 1 ≤ Kb1 (zS T) * (zM * a ^ 9) := Nat.mul_pos hK hMa
      have e1 : Kb1 (zS T) * (9 * (zM * a ^ 9)) = 9 * (Kb1 (zS T) * (zM * a ^ 9)) :=
        Nat.mul_left_comm _ _ _
      have e2 : 4 * Kb1 (zS T) * (zk a + 1) = 4 * (Kb1 (zS T) * (zk a + 1)) := Nat.mul_assoc _ _ _
      have e3 : zQ T * a ^ 9 = 40 * (Kb1 (zS T) * (zM * a ^ 9)) := by
        unfold zQ; rw [Nat.mul_assoc, Nat.mul_assoc]
      rw [e2, e3]; omega
    have hsq := Nat.pow_le_pow_left hbase (1 + 1)
    have e : (zQ T * a ^ 9) ^ (1 + 1) = zQ T * zQ T * a ^ 18 := by iring
    have hQQ : zQ T * zQ T ≤ 2 ^ z := by
      have : zQ T * zQ T ≤ zQ T * zQ T * zS T := Nat.le_mul_of_pos_right _ hS0
      omega
    have hm := Nat.mul_le_mul hQQ h18
    have := Nat.one_le_two_pow (n := a)
    omega

/-- **The zero-free region, explicit**: for `1 ≤ |t| ≤ T` and
  `1 − 1/(4X+4) ≤ σ ≤ 1` with `X = zX (zA T) = O(log⁹ T)`, `|ζ(σ+it)| ≥ L/(4X+4)`. -/
theorem zero_free_explicit {T : Nat} {σ t : R}
    (ht1 : R.Le (R.ofQ 1) (R.abs t)) (htT : R.Le (R.abs t) (R.ofQ (mq T)))
    (hσ1 : R.Le (R.ofQ 1 + -R.ofQ (invSucc (4 * zX (zA T) + 3))) σ) (hσ2 : R.Le σ (R.ofQ 1))
    (hs : ZStrip 1 ⟨σ, t⟩) (hS : R.Le (norm (⟨σ, t⟩ : Cx)) (R.ofQ (mq (zS T)))) :
    R.Le (R.ofQ (mq (zL (zA T)) * invSucc (4 * zX (zA T) + 3)))
      (norm (zetaC 1 (zS T) ⟨σ, t⟩ hs hS (apart1 ht1))) :=
  zero_free (zA_good T) ht1 htT hσ1 hσ2 hs hS

/-- **The explicit region continued to `σ ≤ 1 + h`.** -/
theorem zero_free_explicit' {T : Nat} {σ t : R}
    (ht1 : R.Le (R.ofQ 1) (R.abs t)) (htT : R.Le (R.abs t) (R.ofQ (mq T)))
    (hσ1 : R.Le (R.ofQ 1 + -R.ofQ (invSucc (4 * zX (zA T) + 3))) σ)
    (hσ2 : R.Le σ (R.ofQ 1 + R.ofQ (invSucc (zX (zA T)))))
    (hs : ZStrip 1 ⟨σ, t⟩) (hS : R.Le (norm (⟨σ, t⟩ : Cx)) (R.ofQ (mq (zS T)))) :
    R.Le (R.ofQ (mq (zL (zA T)) * invSucc (4 * zX (zA T) + 3)))
      (norm (zetaC 1 (zS T) ⟨σ, t⟩ hs hS (apart1 ht1))) :=
  zero_free' (zA_good T) ht1 htT hσ1 hσ2 hs hS

end Cx

end TDLean.Constructive
