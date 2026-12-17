/-
  TDLean.Constructive.CxQShiftQ -- **W1120: `𝒢 = 0` on a rectangle reaching every height** (move 16, option B, step 2,
  T7 of route T, part 3).

  The zeros of `𝒢` near `w = 1/2` (`Cx.qnG_disk`, W1119) spread along a chain of boxes (`Cx.chain_spread`) whose centres
  run on the straight segment from `(1/2, 0)` to a rational approximant `p` of the target point
  (`Cx.qchP`: `1/2 + (p − 1/2)·qᵢ`, `qᵢ = min(i, N+1)/(N+1)`; convex combinations stay in the safe rectangle):
  * **`Cx.qch_zero`**: `𝒢(w) = 0` for `1/4 + 1/(2K+2) + 2/(64K+64) ≤ Re w ≤ 9/16`, `|Im w| ≤ T`, when `3 ≤ K` and `T + 2 ≤ S`.

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftP
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The weights `qᵢ` -/

/-- `qᵢ = i/(N+1)` for `i ≤ N+1`, else `1`. -/
def qchq (N i : Nat) : Q := if i ≤ N + 1 then mq i * invSucc N else 1

theorem qch_q_end (N : Nat) : Q.Eqv (mq (N + 1) * invSucc N) 1 := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; iring

theorem qch_q_nonneg (N i : Nat) : Q.Le 0 (qchq N i) := by
  unfold qchq; split
  · exact Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  · decide

theorem qch_q_le1 (N i : Nat) : Q.Le (qchq N i) 1 := by
  unfold qchq; split
  · next h => exact Q.le_trans (Q.mul_le_mul (ofInt_nonneg _) (show Q.Le (mq i) (mq (N + 1)) by
      unfold Q.Le mq ofInt; simp only; push_cast; omega) (invSucc_nonneg _) (Q.le_refl _)) (Q.le_of_eqv (qch_q_end N))
  · exact Q.le_refl _

theorem qch_q_last (N : Nat) : Q.Eqv (qchq N (N + 1)) 1 := by
  unfold qchq; rw [if_pos (Nat.le_refl _)]; exact qch_q_end N

/-- `0 ≤ q_{i+1} − q_i ≤ 1/(N+1)`. -/
theorem qch_q_step (N i : Nat) : Q.Le 0 (qchq N (i + 1) + -qchq N i) ∧ Q.Le (qchq N (i + 1) + -qchq N i) (invSucc N) := by
  by_cases h : i + 1 ≤ N + 1
  · have h' : i ≤ N + 1 := by omega
    unfold qchq; rw [if_pos h, if_pos h']
    have e : Q.Eqv (mq (i + 1) * invSucc N + -(mq i * invSucc N)) (invSucc N) := by
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast; iring
    exact ⟨Q.le_trans (invSucc_nonneg N) (Q.le_of_eqv (Q.eqv_symm e)), Q.le_of_eqv e⟩
  · have e : Q.Eqv (qchq N (i + 1) + -qchq N i) 0 := by
      unfold qchq; rw [if_neg h]
      by_cases h2 : i ≤ N + 1
      · have hi : i = N + 1 := by omega
        rw [if_pos h2]; subst hi
        have e1 := qch_q_end N
        generalize mq (N + 1) * invSucc N = a at e1 ⊢
        unfold Q.Eqv at e1 ⊢; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at e1 ⊢
        push_cast at e1 ⊢; omega
      · rw [if_neg h2]; decide
    exact ⟨Q.le_of_eqv (Q.eqv_symm e), Q.le_trans (Q.le_of_eqv e) (invSucc_nonneg N)⟩

/-! ## The centres -/

/-- **The centres** `1/2 + (p − 1/2)·qᵢ` on the segment from `(1/2, 0)` to `p = (a, b)`. -/
def qchP (a b : Q) (N i : Nat) : Q × Q := (invSucc 1 + (a + -invSucc 1) * qchq N i, b * qchq N i)

/-- `L ≤ u, L ≤ a, 0 ≤ L` ⇒ `L ≤ u + (a − u)q` for `q ∈ [0, 1]`. -/
theorem qch_cvx_lo {L u a q : Q} (hL : Q.Le 0 L) (hu : Q.Le L u) (ha : Q.Le L a) (q0 : Q.Le 0 q) (q1 : Q.Le q 1) :
    Q.Le L (u + (a + -u) * q) := by
  have h1 : Q.Le 0 (1 + -q) := by
    have := Q.add_neg_le (c := 1) q1
    exact Q.le_trans (by decide : Q.Le 0 (1 + -1)) this
  have e1 : Q.Eqv ((1 + -q) * L + q * L) L := by
    generalize q = x; generalize L = y; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have e2 : Q.Eqv ((1 + -q) * u + q * a) (u + (a + -u) * q) := by
    generalize q = x; generalize u = y; generalize a = z; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
      neg_num, neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm e1)) (Q.le_trans (Q.add_le_add (Q.mul_le_mul h1 (Q.le_refl _) hL hu)
    (Q.mul_le_mul q0 (Q.le_refl _) hL ha)) (Q.le_of_eqv e2))

theorem qch_cvx_hi {U u a q : Q} (hu0 : Q.Le 0 u) (ha0 : Q.Le 0 a) (hu : Q.Le u U) (ha : Q.Le a U) (q0 : Q.Le 0 q)
    (q1 : Q.Le q 1) : Q.Le (u + (a + -u) * q) U := by
  have h1 : Q.Le 0 (1 + -q) := Q.le_trans (by decide : Q.Le 0 (1 + -1)) (Q.add_neg_le (c := 1) q1)
  have e1 : Q.Eqv ((1 + -q) * U + q * U) U := by
    generalize q = x; generalize U = y; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have e2 : Q.Eqv ((1 + -q) * u + q * a) (u + (a + -u) * q) := by
    generalize q = x; generalize u = y; generalize a = z; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
      neg_num, neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm e2)) (Q.le_trans (Q.add_le_add (Q.mul_le_mul h1 (Q.le_refl _) hu0 hu)
    (Q.mul_le_mul q0 (Q.le_refl _) ha0 ha)) (Q.le_of_eqv e1))

theorem qch_absq_le {x c : Q} (h1 : Q.Le (-c) x) (h2 : Q.Le x c) : R.Le (R.abs (R.ofQ x)) (R.ofQ c) :=
  R.abs_le_of_both (R.ofQ_le h2) (R.le_trans (R.neg_le_neg (R.ofQ_le h1)) (R.le_of_eqv (RE.eqv []
    (e1 := .neg (.const (-c))) (e2 := .const c) fun v => by simp only [RE.ev]; qk_ring)))

theorem qch_imb {b B q : Q} (hb : R.Le (R.abs (R.ofQ b)) (R.ofQ B)) (q0 : Q.Le 0 q) (q1 : Q.Le q 1) :
    R.Le (R.abs (R.ofQ (b * q))) (R.ofQ B) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_symm (ofQ_mulE b q))) (R.abs_mul_eqv _ _)))
    (R.le_trans (rmul_le2 hb (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le q0))) (R.ofQ_le q1)) (R.le_trans
      (R.abs_nonneg _) hb) (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const B) (.const 1)) (e2 := .const B)
        fun v => by simp only [RE.ev]; try qk_ring)))

/-! ## Boxes inside the domain -/

/-- The box half-width `1/(64(K+1))`. -/
abbrev qchE (K : Nat) : Q := invSucc (64 * K + 63)

/-- **A shifted box point lies in `Dw`** (box half-width `W ≤ 1/64`). -/
theorem qch_box_in {j S T : Nat} (hS : T + 2 ≤ S) {qchW : Q} (hW : Q.Le qchW (invSucc 63)) {X Y : Q}
    (hX1 : Q.Le (invSucc 3 + invSucc (2 * j + 1) + qchW) X) (hX2 : Q.Le X (mq 19 * invSucc 31))
    (hY : R.Le (R.abs (R.ofQ Y)) (R.ofQ (mq (T + 1)))) {s : Cx} (hs : Box X Y qchW s) {ε : Q} (hε0 : Q.Le 0 ε)
    (hε1 : Q.Le ε (invSucc 64)) : qnD j S (s + ofR (R.ofQ ε)) := by
  have hre : R.Eqv (s + ofR (R.ofQ ε)).re (s.re + R.ofQ ε) := R.eqv_refl _
  have lo : R.Le (R.ofQ X + -R.ofQ qchW) s.re := by
    have h := R.le_trans (R.neg_le_abs _) hs.1
    refine R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .add (.const X) (.neg (.const qchW)))
      (e2 := .add (.var 0) (.neg (.add (.const qchW) (.neg (.neg (.add (.var 0) (.neg (.const X)))))))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; qk_ring)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg
          (R.add_le_add (R.le_refl _) (R.neg_le_neg h)))) (R.le_of_eqv (RE.eqv [s.re]
            (e1 := .add (.var 0) (.neg (.add (.const qchW) (.neg (.const qchW))))) (e2 := .var 0) fun v => by
              simp only [RE.ev]; generalize v 0 = a; qk_ring)))
  have hi : R.Le s.re (R.ofQ X + R.ofQ qchW) := by
    have h := R.le_trans (R.le_abs_self' _) hs.1
    exact R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .var 0) (e2 := .add (.const X) (.add (.var 0) (.neg (.const X))))
      fun v => by simp only [RE.ev]; generalize v 0 = a; qk_ring)) (R.add_le_add (R.le_refl _) h)
  have imb : R.Le (R.abs s.im) (R.ofQ (mq (T + 1)) + R.ofQ qchW) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [s.im] (e1 := .var 0)
      (e2 := .add (.const Y) (.add (.var 0) (.neg (.const Y)))) fun v => by simp only [RE.ev]; generalize v 0 = a; qk_ring)))
      (R.le_trans (R.abs_add_le _ _) (R.add_le_add hY hs.2))
  have hlo : R.Le (R.ofQ (invSucc 3 + invSucc (2 * j + 1))) (s + ofR (R.ofQ ε)).re :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3 + invSucc (2 * j + 1)))
      (e2 := .add (.add (.const (invSucc 3 + invSucc (2 * j + 1) + qchW)) (.neg (.const qchW))) (.const 0)) fun v => by
        simp only [RE.ev]; generalize invSucc (2 * j + 1) = a; qk_ring))
      (R.add_le_add (R.add_le_add (R.ofQ_le hX1) (R.le_refl _)) (R.ofQ_le hε0))) (R.add_le_add lo (R.le_refl _))
  have hhi : R.Le (s + ofR (R.ofQ ε)).re (R.ofQ (mq 5 * invSucc 7)) :=
    R.le_trans (R.add_le_add hi (R.ofQ_le hε1)) (R.le_trans (R.add_le_add (R.add_le_add (R.ofQ_le hX2) (R.le_refl _))
      (R.le_refl _)) (R.le_of_eqv_of_le (RE.eqv []
        (e1 := .add (.add (.const (mq 19 * invSucc 31)) (.const qchW)) (.const (invSucc 64)))
        (e2 := .const (mq 19 * invSucc 31 + qchW + invSucc 64)) fun v => by
          simp only [RE.ev]; exact Q.eqv_refl _) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.add_le_add (Q.le_refl _) hW)
            (Q.le_refl _)) (by decide)))))
  refine ⟨hlo, hhi, ?_⟩
  have a1 : R.Le (R.abs (s + ofR (R.ofQ ε)).re) (R.ofQ (mq 5 * invSucc 7)) :=
    R.abs_le_of_both hhi (R.le_trans (R.neg_le_neg (R.le_trans (R.ofQ_le
      (Q.le_trans (by decide : Q.Le (-(mq 5 * invSucc 7)) 0) (Q.add_nonneg (invSucc_nonneg 3) (invSucc_nonneg _)))) hlo))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(mq 5 * invSucc 7)))) (e2 := .const (mq 5 * invSucc 7)) fun v => by
        simp only [RE.ev]; decide)))
  have a2 : R.Le (R.abs (s + ofR (R.ofQ ε)).im) (R.ofQ (mq (T + 1)) + R.ofQ qchW) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [s.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by
      qrc))) imb
  refine R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq 5 * invSucc 7)) (.add (.const (mq (T + 1))) (.const qchW)))
    (e2 := .const (mq 5 * invSucc 7 + (mq (T + 1) + qchW)))
    fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _)
      (Q.add_le_add (Q.le_refl _) hW)) ?_)))
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; omega

/-! ## The steps -/

theorem qch_dlin (u q1 q0 : Q) (c : Q) :
    R.Eqv (R.ofQ (c + u * q1) + -R.ofQ (c + u * q0)) (R.ofQ u * R.ofQ (q1 + -q0)) :=
  RE.eqv [] (e1 := .add (.const (c + u * q1)) (.neg (.const (c + u * q0)))) (e2 := .mul (.const u) (.const (q1 + -q0)))
    fun v => by simp only [RE.ev]; generalize u = a; generalize q1 = b; generalize q0 = d; generalize c = e; qk_ring

theorem qch_dlin0 (u q1 q0 : Q) : R.Eqv (R.ofQ (u * q1) + -R.ofQ (u * q0)) (R.ofQ u * R.ofQ (q1 + -q0)) :=
  RE.eqv [] (e1 := .add (.const (u * q1)) (.neg (.const (u * q0)))) (e2 := .mul (.const u) (.const (q1 + -q0)))
    fun v => by simp only [RE.ev]; generalize u = a; generalize q1 = b; generalize q0 = d; qk_ring

theorem qch_abs_mul {u δ : Q} {U : R} {c : Q} (hu : R.Le (R.abs (R.ofQ u)) U) (h0 : Q.Le 0 δ) (h1 : Q.Le δ c) :
    R.Le (R.abs (R.ofQ u * R.ofQ δ)) (U * R.ofQ c) :=
  R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (rmul_le2 hu (qch_absq_le (Q.le_trans (by
    have := Q.neg_le_neg' (Q.le_trans h0 h1); exact Q.le_trans this (Q.le_of_eqv (by decide))) h0) h1)
    (R.le_trans (R.abs_nonneg _) hu) (R.abs_nonneg _))

/-- **`‖Pᵢ₊₁ − Pᵢ‖ ≤ 1/(D+1)`** for `N = (T + 2)(D + 1)`. -/
theorem qch_step {a b : Q} {T D : Nat} (ha : R.Le (R.abs (R.ofQ (a + -invSucc 1))) (R.ofQ (mq 1)))
    (hb : R.Le (R.abs (R.ofQ b)) (R.ofQ (mq (T + 1)))) (i : Nat) :
    R.Le (norm (ctr (qchP a b ((T + 2) * (D + 1)) (i + 1)).1 (qchP a b ((T + 2) * (D + 1)) (i + 1)).2 +
      -ctr (qchP a b ((T + 2) * (D + 1)) i).1 (qchP a b ((T + 2) * (D + 1)) i).2)) (R.ofQ (invSucc D)) := by
  have hs := qch_q_step ((T + 2) * (D + 1)) i
  show R.Le (R.abs (R.ofQ (invSucc 1 + (a + -invSucc 1) * qchq ((T + 2) * (D + 1)) (i + 1)) +
      -R.ofQ (invSucc 1 + (a + -invSucc 1) * qchq ((T + 2) * (D + 1)) i)) +
    R.abs (R.ofQ (b * qchq ((T + 2) * (D + 1)) (i + 1)) + -R.ofQ (b * qchq ((T + 2) * (D + 1)) i))) _
  refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_respects (qch_dlin _ _ _ _)) (qch_abs_mul ha hs.1 hs.2))
    (R.le_of_eqv_of_le (R.abs_respects (qch_dlin0 _ _ _)) (qch_abs_mul hb hs.1 hs.2))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (mq 1)) (.const (invSucc ((T + 2) * (D + 1)))))
    (.mul (.const (mq (T + 1))) (.const (invSucc ((T + 2) * (D + 1))))))
    (e2 := .const (ofInt ((T + 2 : Nat) : Int) * invSucc ((T + 2) * (D + 1)))) fun v => by
      simp only [RE.ev]; generalize invSucc ((T + 2) * (D + 1)) = q; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))

/-! ## Every point of the rectangle -/

theorem qch_reflect_lo {x : R} {a : Q} {L d : Q} (hx : R.Le (R.ofQ L) x)
    (hd : R.Le (R.abs (x + -R.ofQ a)) (R.ofQ d)) : Q.Le (L + -d) a :=
  R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (L + -d)) (e2 := .add (.const L) (.neg (.const d)))
    fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.le_trans (R.add_le_add hx (R.neg_le_neg hd))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_abs_self' _))) (R.le_of_eqv (RE.eqv [x]
        (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const a))))) (e2 := .const a) fun v => by
          simp only [RE.ev]; generalize v 0 = p; generalize a = q; qk_ring)))))

theorem qch_reflect_hi {x : R} {a : Q} {U d : Q} (hx : R.Le x (R.ofQ U))
    (hd : R.Le (R.abs (x + -R.ofQ a)) (R.ofQ d)) : Q.Le a (U + d) :=
  R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .const a)
    (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const a))))) fun v => by
      simp only [RE.ev]; generalize v 0 = p; generalize a = q; qk_ring)) (R.le_trans (R.add_le_add hx
        (R.le_trans (R.neg_le_abs _) (R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_refl _))) hd)))
        (R.le_of_eqv (RE.eqv [] (e1 := .add (.const U) (.const d)) (e2 := .const (U + d)) fun v => by
          simp only [RE.ev]; exact Q.eqv_refl _))))

theorem qch_q_shift {L W r : Q} (h : Q.Le r W) : Q.Le (L + W) ((L + (W + W)) + -r) := by
  have e1 : Q.Eqv ((L + (W + W)) + -r) ((L + W) + (W + -r)) := by
    generalize L = x; generalize W = y; generalize r = z; unfold Q.Eqv
    simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  have h0 : Q.Le 0 (W + -r) := Q.le_trans (Q.le_of_eqv (by
    generalize W = y; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; iring)) (Q.add_neg_le (c := W) h)
  have e2 : Q.Eqv (L + W + 0) (L + W) := by
    generalize L + W = x; unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; iring
  exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm e2)) (Q.le_trans (Q.add_le_add (Q.le_refl _) h0) (Q.le_of_eqv (Q.eqv_symm e1)))

theorem qch_E_le (K : Nat) : Q.Le (qchE K) (invSucc 63) := invSucc_anti (by omega)

theorem qch_half_ok {K : Nat} (hK : 3 ≤ K) : Q.Le (invSucc 3 + invSucc (2 * K + 1) + qchE K) (invSucc 1) :=
  Q.le_trans (Q.add_le_add (Q.add_le_add (Q.le_refl _) (invSucc_anti (by omega : 7 ≤ 2 * K + 1)))
    (invSucc_anti (by omega : 255 ≤ 64 * K + 63))) (by decide)

theorem qch_lo_nonneg (K : Nat) : Q.Le 0 (invSucc 3 + invSucc (2 * K + 1) + qchE K) :=
  Q.add_nonneg (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _)

/-- **`𝒢 = 0` on `1/4 + 1/(2K+2) + 2/(64K+64) ≤ Re w ≤ 9/16`, `|Im w| ≤ T`** (`3 ≤ K`, `T + 2 ≤ S`). -/
theorem qch_zero (H : QsH) {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {K S T : Nat}
    (hK : 3 ≤ K) (hS : T + 2 ≤ S) {w : Cx}
    (hα : R.Le (R.ofQ (invSucc 3 + invSucc (2 * K + 1) + (qchE K + qchE K))) w.re)
    (h916 : R.Le w.re (R.ofQ (mq 9 * invSucc 15))) (hT : R.Le (R.abs w.im) (R.ofQ (mq T))) (hwE : qnD K S w) :
    Eqv (qnG H K S w hwE) (ofR (R.ofQ 0)) := by
  have hR0 : Q.Le (invSucc (2 * (4 * (256 * K + 255) + 3) + 1) + invSucc (2 * (4 * (256 * K + 255) + 3) + 1))
      (invSucc (4 * (256 * K + 255) + 3)) := Q.le_of_eqv (invSucc_double _)
  have hn := hq_near w (2 * (4 * (256 * K + 255) + 3) + 1)
  have hdr : R.Le (R.abs (w.re + -R.ofQ (w.re.seq (2 * (4 * (256 * K + 255) + 3) + 1)))) (R.ofQ (invSucc (2 * (4 * (256 * K + 255) + 3) + 1) + invSucc (2 * (4 * (256 * K + 255) + 3) + 1))) :=
    R.le_trans (Cx.abs_re_le (w + -ctr (w.re.seq (2 * (4 * (256 * K + 255) + 3) + 1)) (w.im.seq (2 * (4 * (256 * K + 255) + 3) + 1)))) hn
  have hdi : R.Le (R.abs (w.im + -R.ofQ (w.im.seq (2 * (4 * (256 * K + 255) + 3) + 1)))) (R.ofQ (invSucc (2 * (4 * (256 * K + 255) + 3) + 1) + invSucc (2 * (4 * (256 * K + 255) + 3) + 1))) :=
    R.le_trans (Cx.abs_im_le (w + -ctr (w.re.seq (2 * (4 * (256 * K + 255) + 3) + 1)) (w.im.seq (2 * (4 * (256 * K + 255) + 3) + 1)))) hn
  generalize ha : w.re.seq (2 * (4 * (256 * K + 255) + 3) + 1) = a at hdr hdi hn
  generalize hb : w.im.seq (2 * (4 * (256 * K + 255) + 3) + 1) = b at hdr hdi hn
  have hA1 : Q.Le (invSucc 3 + invSucc (2 * K + 1) + qchE K) a :=
    Q.le_trans (qch_q_shift (Q.le_trans hR0 (invSucc_anti (by omega)))) (qch_reflect_lo hα hdr)
  have hA2 : Q.Le a (mq 19 * invSucc 31) := Q.le_trans (qch_reflect_hi h916 hdr)
    (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_trans hR0 (invSucc_anti (by omega : 31 ≤ 4 * (256 * K + 255) + 3))))
      (by decide))
  have ha0 : Q.Le 0 a := Q.le_trans (qch_lo_nonneg K) hA1
  have hA3 : R.Le (R.abs (R.ofQ (a + -invSucc 1))) (R.ofQ (mq 1)) :=
    qch_absq_le (Q.le_trans (by decide : Q.Le (-mq 1) (0 + -invSucc 1)) (Q.add_le_add ha0 (Q.le_refl _)))
      (Q.le_trans (Q.add_le_add hA2 (Q.le_refl _)) (by decide))
  have hB1 : R.Le (R.abs (R.ofQ b)) (R.ofQ (mq (T + 1))) := by
    have e : R.Eqv (R.ofQ b) (w.im + -(w.im + -R.ofQ b)) := RE.eqv [w.im] (e1 := .const b)
      (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const b))))) fun v => by
        simp only [RE.ev]; generalize v 0 = p; generalize b = q; qk_ring
    refine R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hT
      (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) hdi)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq T)) (.const (invSucc (2 * (4 * (256 * K + 255) + 3) + 1) + invSucc (2 * (4 * (256 * K + 255) + 3) + 1)))) (e2 := .const (mq T + (invSucc (2 * (4 * (256 * K + 255) + 3) + 1) + invSucc (2 * (4 * (256 * K + 255) + 3) + 1))))
        fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _)
          (Q.le_trans hR0 (invSucc_le_one _))) ?_)))))
    unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  have hS1 : 1 ≤ S := by omega
  have hX : ∀ i, Q.Le (invSucc 3 + invSucc (2 * K + 1) + qchE K) (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) i).1 ∧
      Q.Le (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) i).1 (mq 19 * invSucc 31) := fun i =>
    ⟨qch_cvx_lo (qch_lo_nonneg K) (qch_half_ok hK) hA1 (qch_q_nonneg _ _) (qch_q_le1 _ _),
     qch_cvx_hi (invSucc_nonneg 1) ha0 (by decide) hA2 (qch_q_nonneg _ _) (qch_q_le1 _ _)⟩
  have hY : ∀ i, R.Le (R.abs (R.ofQ (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) i).2)) (R.ofQ (mq (T + 1))) := fun i =>
    qch_imb hB1 (qch_q_nonneg _ _) (qch_q_le1 _ _)
  have e0 : Eqv (ctr (invSucc 1) 0 + -ctr (invSucc 1) 0) (ofR (R.ofQ 0)) :=
    CE.eqv [ctr (invSucc 1) 0] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) (fun v => by cering) (fun v => by cering)
  have hq0 : Q.Eqv (qchq ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0) 0 := by
    unfold qchq; rw [if_pos (Nat.zero_le _)]; unfold Q.Eqv mq ofInt invSucc
    simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
  have eP0 : Eqv (ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2) (ctr (invSucc 1) 0) := by
    refine ⟨R.ofQ_eqv ?_, R.ofQ_eqv ?_⟩
    · show Q.Eqv (invSucc 1 + (a + -invSucc 1) * qchq ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0) (invSucc 1)
      have := Q.add_respects (Q.eqv_refl (invSucc 1)) (Q.mul_respects (Q.eqv_refl (a + -invSucc 1)) hq0)
      refine Q.eqv_trans this ?_
      generalize a = x; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
    · show Q.Eqv (b * qchq ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0) 0
      refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl b) hq0) ?_
      generalize b = x; unfold Q.Eqv; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring
  have hlast : Eqv (ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1) + 1)).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1) + 1)).2)
      (ctr a b) := by
    refine ⟨R.ofQ_eqv ?_, R.ofQ_eqv ?_⟩
    · show Q.Eqv (invSucc 1 + (a + -invSucc 1) * qchq ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1) + 1)) a
      refine Q.eqv_trans (Q.add_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _) (qch_q_last _))) ?_
      generalize a = x; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
    · show Q.Eqv (b * qchq ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1) + 1)) b
      refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (qch_q_last _)) ?_
      generalize b = x; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring
  have chain := chain_spread (E := qnD K S) (fun e h => qnD_resp e h) (qnG_resp H K S) (qnG_holo H K S)
    (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1))) (wb := qchE K) (d := invSucc (2 * (4 * (256 * K + 255) + 3) + 1)) (invSucc_nonneg _)
    (fun i s hs => qnD_resp (CE.eqv [s] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (fun v => by cering)
      (fun v => by cering)) (qch_box_in hS (qch_E_le K) (hX i).1 (hX i).2 (hY i) hs (Q.le_refl _) (by decide)))
    (M0 := 64) (fun i s hs M hM => qch_box_in hS (qch_E_le K) (hX i).1 (hX i).2 (hY i) hs (invSucc_nonneg M) (invSucc_anti hM))
    (m := 256 * K + 255) (M := 4 * (4 * (256 * K + 255) + 3) + 3)
    (Q.le_of_eqv (by unfold Q.Eqv qchE rho mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring))
    (Q.le_of_eqv (by unfold Q.Eqv rho mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring))
    (invSucc_nonneg _) (qch_step hA3 hB1)
    (fun t ht => qnG_disk H hl hK hS1 ht (by
      have hc := norm_cpath_sub (ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2) (rho (4 * (4 * (256 * K + 255) + 3) + 3))
        (invSucc_nonneg _) t
      have e : Eqv (cpath (ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2) (R.ofQ (rho (4 * (4 * (256 * K + 255) + 3) + 3))) t +
          -ctr (invSucc 1) 0)
          ((cpath (ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2) (R.ofQ (rho (4 * (4 * (256 * K + 255) + 3) + 3))) t +
            -ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2) +
            (ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2 + -ctr (invSucc 1) 0)) :=
        CE.eqv [cpath (ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2) (R.ofQ (rho (4 * (4 * (256 * K + 255) + 3) + 3))) t,
            ctr (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).1 (qchP a b ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1)) 0).2, ctr (invSucc 1) 0]
          (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
          (fun v => by cering) (fun v => by cering)
      refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hc
        (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects eP0 (eqv_refl _)) e0)))) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (rho (4 * (4 * (256 * K + 255) + 3) + 3) * mq 2)) (.const 0))
          (e2 := .const (rho (4 * (4 * (256 * K + 255) + 3) + 3) * mq 2 + 0)) fun v => by
            simp only [RE.ev]; exact Q.eqv_refl _)) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.mul_le_mul (invSucc_nonneg _)
              (invSucc_anti (by omega : 4095 ≤ 4 * (4 * (256 * K + 255) + 3) + 3)) (by decide) (Q.le_refl _)) (Q.le_refl _))
              (by decide))))))))
  refine chain ((T + 2) * (2 * (4 * (256 * K + 255) + 3) + 1 + 1) + 1) w ?_ hwE
  refine R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_refl _) (neg_respects hlast)))) (R.le_trans hn
    (R.ofQ_le hR0))

end Cx

end TDLean.Constructive
