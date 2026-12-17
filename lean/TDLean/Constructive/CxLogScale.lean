/-
  TDLean.Constructive.CxLogScale -- **the logarithm on the log scale** (W611, Turing's bound TB4, part 1).

  `R.logC_bound` bounds `|log y|` on `|y| ≤ M` by `isqrt(2M + …)`; Turing's bound needs `O(log T)` for `y` polynomial in
  `T`. Here, with `lg n = ⌊log₂ n⌋ + 1`:
  * `log 2 ≤ 1` (`R.log_two_le_one`, from `1 + t ≤ eᵗ`) and `log 2ᴷ ≤ K` (`R.log_pow2_le`, from `R.log_mul`);
  * **`log y ≤ lg n`** for `y ≤ n` (`R.log_le_lg`), **`−log y ≤ lg (c+1)`** for `y ≥ 1/(c+1)` (`R.neg_log_le_lg`), so
    `|log y| ≤ lg n + lg (c+1)` (`R.abs_log_le_lg`);
  * along a horizontal side with `1/(c+1) ≤ |F| ≤ B`: `|log |F(t + iy)|| ≤ lg (B²) + lg (c₂ + 1)` (`Cx.sideUs_bd_lg`), and
    **`|∫_{x₁}^{x₂} log |F(t + iy)| dt| ≤ (lg (B²) + lg (c₂ + 1)) (x₂ − x₁)`** (`Cx.sideUs_int_bd`) -- `O(log T)` when `B` and
    `c` are polynomial in `T`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSideV
import TDLean.Constructive.CxNTLog
import TDLean.Constructive.CxNTLogT
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `⌊log₂ n⌋ + 1`. -/
abbrev lg2N (n : Nat) : Nat := Nat.log2 n + 1

theorem one_le_mq_pow2 (K : Nat) : Q.Le (invSucc 0) (mq (2 ^ K)) := by
  have h : ((1 : Nat) : Int) ≤ ((2 ^ K : Nat) : Int) := Int.ofNat_le.2 Nat.one_le_two_pow
  unfold Q.Le; simp only [invSucc, mq, ofInt]; omega

def R.pb2 (K : Nat) : R.PosBound (R.ofQ (mq (2 ^ K))) := R.posBound_of_ge 0 (R.ofQ_le (one_le_mq_pow2 K))

theorem R.log_two_le_one (h2 : R.PosBound (R.ofQ (mq 2))) : R.Le (R.log (R.ofQ (mq 2)) h2) (R.ofQ (mq 1)) := by
  refine R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_log _ _) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 2)) (e2 := .add (.const 1) (.const 1)) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv; decide)) ?_
  refine R.le_trans (R.one_add_le_exp (R.ofQ_le (by unfold Q.Le; decide))) ?_
  exact R.le_of_eqv (R.exp_respects (RE.eqv [] (e1 := .const 1) (e2 := .const (mq 1)) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv; decide))

/-- **`log 2ᴷ ≤ K`.** -/
theorem R.log_pow2_le : ∀ K : Nat, R.Le (R.log (R.ofQ (mq (2 ^ K))) (R.pb2 K)) (R.ofQ (mq K))
  | 0 => by
    refine R.le_of_eqv_of_le (R.eqv_trans (R.log_respects _ (R.posBound_of_ge 0 (R.ofQ_le (Q.le_refl _)))
      (RE.eqv [] (e1 := .const (mq (2 ^ 0))) (e2 := .const (invSucc 0)) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; decide))
      (R.eqv_trans (R.log_respects _ (R.posBound_of_ge 0 (R.ofQ_le (by unfold Q.Le; decide)))
        (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .const 1) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))
        (R.log_one _))) (R.ofQ_le (ofInt_nonneg 0))
  | K + 1 => by
    have e : R.Eqv (R.ofQ (mq (2 ^ (K + 1)))) (R.ofQ (mq (2 ^ K)) * R.ofQ (mq 2)) :=
      R.eqv_trans (R.ofQ_eqv (show Q.Eqv (mq (2 ^ K * 2)) (mq (2 ^ K) * mq 2) from Q.eqv_symm (mq_mul (2 ^ K) 2)))
        (R.eqv_symm (Cx.ofQ_mul2 _ _))
    have h2 : R.PosBound (R.ofQ (mq 2)) := R.posBound_of_ge 0 (R.ofQ_le (by unfold Q.Le; decide))
    refine R.le_of_eqv_of_le (R.eqv_trans (R.log_respects _ ((R.pb2 K).mul h2) e) (R.log_mul (R.pb2 K) h2)) ?_
    refine R.le_trans (R.add_le_add (R.log_pow2_le K) (R.log_two_le_one h2)) (R.le_of_eqv (R.eqv_trans R.ofQ_add
      (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring))))

/-- **`log y ≤ ⌊log₂ n⌋ + 1`** for `y ≤ n`. -/
theorem R.log_le_lg {y : R} (hy : R.PosBound y) {n : Nat} (h : R.Le y (R.ofQ (mq n))) :
    R.Le (R.log y hy) (R.ofQ (mq (lg2N n))) := by
  have hn := Nat.lt_log2_self (n := n)
  have hle : R.Le y (R.ofQ (mq (2 ^ (Nat.log2 n + 1)))) := R.le_trans h (R.ofQ_le (ofInt_le (by omega)))
  exact R.le_trans (Cx.R.log_mono (R.pb2 _) hy hle) (R.log_pow2_le _)

theorem R.log_invSucc (c : Nat) (h : R.PosBound (R.ofQ (invSucc c))) :
    R.Eqv (R.log (R.ofQ (invSucc c)) h) (-R.lnat c) := by
  have e : R.Eqv (R.ofQ (mq (c + 1)) * R.ofQ (invSucc c)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (Cx.ofQ_mul2 _ _)) (R.ofQ_eqv (by
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring))
  have h0 := R.eqv_trans (R.eqv_symm (R.log_mul (R.natPB c) h)) (R.eqv_trans (R.log_respects _ (R.posBound_of_ge 0
    (R.ofQ_le (by unfold Q.Le; decide))) e) (R.log_one _))
  exact R.eqv_trans (RE.eqv [R.lnat c, R.log (R.ofQ (invSucc c)) h] (e1 := .var 1)
    (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)
    (R.eqv_trans (R.add_respects h0 (R.eqv_refl _)) (RE.eqv [R.lnat c] (e1 := .add (.const 0) (.neg (.var 0)))
      (e2 := .neg (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring))

/-- **`−log y ≤ ⌊log₂ (c+1)⌋ + 1`** for `y ≥ 1/(c+1)`. -/
theorem R.neg_log_le_lg {y : R} (hy : R.PosBound y) {c : Nat} (h : R.Le (R.ofQ (invSucc c)) y) :
    R.Le (-R.log y hy) (R.ofQ (mq (lg2N (c + 1)))) := by
  have hc : R.PosBound (R.ofQ (invSucc c)) := R.posBound_of_ge c (R.le_refl _)
  have h1 := Cx.R.log_mono hy hc h
  refine R.le_trans (R.neg_le_neg h1) (R.le_of_eqv_of_le (R.neg_respects (R.log_invSucc c hc)) ?_)
  refine R.le_of_eqv_of_le (RE.eqv [R.lnat c] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring) ?_
  exact R.log_le_lg _ (R.le_refl _)

/-- `|log y| ≤ lg n + lg (c+1)` for `1/(c+1) ≤ y ≤ n`. -/
theorem R.abs_log_le_lg {y : R} (hy : R.PosBound y) {c n : Nat} (h1 : R.Le (R.ofQ (invSucc c)) y)
    (h2 : R.Le y (R.ofQ (mq n))) : R.Le (R.abs (R.log y hy)) (R.ofQ (mq (lg2N n + lg2N (c + 1)))) := by
  have e : R.Eqv (R.ofQ (mq (lg2N n + lg2N (c + 1)))) (R.ofQ (mq (lg2N n)) + R.ofQ (mq (lg2N (c + 1)))) :=
    R.eqv_symm (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring)))
  refine R.abs_le_of_both ?_ ?_
  · exact R.le_trans (R.log_le_lg hy h2) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (lg2N n)))
      (e2 := .add (.const (mq (lg2N n))) (.const 0)) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv (R.eqv_symm e))))
  · exact R.le_trans (R.neg_log_le_lg hy h1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (lg2N (c + 1))))
      (e2 := .add (.const 0) (.const (mq (lg2N (c + 1))))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring))
      (R.le_trans (R.add_le_add (R.ofQ_le (ofInt_nonneg _)) (R.le_refl _)) (R.le_of_eqv (R.eqv_symm e))))


/-- `lg (a b) ≤ lg a + lg b`. -/
theorem lg2N_mul (a b : Nat) : lg2N (a * b) ≤ lg2N a + lg2N b := by
  have ha := Nat.lt_log2_self (n := a)
  have hb := Nat.lt_log2_self (n := b)
  have h : a * b < 2 ^ ((Nat.log2 a + Nat.log2 b + 1) + 1) := by
    have e : 2 ^ ((Nat.log2 a + Nat.log2 b + 1) + 1) = 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [e]; exact Nat.mul_lt_mul'' ha hb
  have := Cx.log2_le_of_lt h
  show Nat.log2 (a * b) + 1 ≤ (Nat.log2 a + 1) + (Nat.log2 b + 1)
  omega

/-- `lg (aᵉ) ≤ e · lg a + 1`. -/
theorem lg2N_pow (a : Nat) : ∀ e : Nat, lg2N (a ^ e) ≤ e * lg2N a + 1
  | 0 => by
    have : Nat.log2 1 ≤ 0 := Cx.log2_le_of_lt (by decide)
    show Nat.log2 1 + 1 ≤ 0 * lg2N a + 1
    omega
  | e + 1 => by
    have h1 := lg2N_mul (a ^ e) a
    have h2 := lg2N_pow a e
    rw [Nat.pow_succ]
    have : (e + 1) * lg2N a = e * lg2N a + lg2N a := by iring
    omega

theorem lg2N_mono {a b : Nat} (h : a ≤ b) : lg2N a ≤ lg2N b := by
  show Nat.log2 a + 1 ≤ Nat.log2 b + 1
  have hb := Nat.lt_log2_self (n := b)
  have := Cx.log2_le_of_lt (Nat.lt_of_le_of_lt h hb)
  omega

namespace Cx

section Side
variable {r : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') {y : Q} (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2)

/-- The log-scale bound of `log |F|` along the side. -/
abbrev sideLg (B c : Nat) : Nat := lg2N (B * B) + lg2N (c2i c + 1)

include hF hy1 hy2 in
/-- **`|log |F(t + iy)|| ≤ lg (B²) + lg (c₂ + 1)`.** -/
theorem sideUs_bd_lg {c : Nat} (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (hp y r.x1 r.x2 t)))) (x : R) :
    R.Le (R.abs (sideUs F r y c x)) (R.ofQ (mq (sideLg hF.B c))) := by
  have hK := normSq_low (hlow x)
  have hKB : R.Le (sideKs F r y x) (R.ofQ (mq (hF.B * hF.B))) :=
    R.le_trans (R.le_abs_self' _) (sideKs_bd hF hy1 hy2 x)
  have hq : Q.Le 0 qhalf := by unfold qhalf Q.Le; decide
  have e : R.Eqv (R.logC (c2i c) (sideKs F r y x)) (R.log (sideKs F r y x) (R.posBound_of_ge _ hK)) :=
    R.log_respects _ _ (R.clamp_eqv hK)
  refine R.le_trans (R.abs_mul_le_of hq (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hq)))) ?_
  refine R.le_trans (R.mul_le_mul_ofQ hq (R.le_of_eqv_of_le (R.abs_respects e) (R.abs_log_le_lg _ hK hKB))) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (Cx.ofQ_mul2 _ _))) (R.ofQ_le ?_)
  exact Q.le_trans (Q.mul_le_mul hq (by unfold qhalf Q.Le; decide : Q.Le qhalf 1) (ofInt_nonneg _) (Q.le_refl _))
    (Q.le_of_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; iring))

include hF hy1 hy2 in
/-- **`|∫_{x₁}^{x₂} log |F(t + iy)| dt| ≤ (lg (B²) + lg (c₂ + 1)) (x₂ − x₁)`.** -/
theorem sideUs_int_bd {c : Nat} (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (hp y r.x1 r.x2 t)))) {M : Nat}
    (hM : r.Bd M) {ω : Nat → Nat} (hU : R.UCOn (sideUs F r y c) M ω) :
    R.Le (R.abs (R.integral hU hM.x1 hM.x2)) (R.ofQ (mq (sideLg hF.B c) * Q.abs (r.x2 - r.x1))) :=
  R.integral_abs_le hU (fun x _ => sideUs_bd_lg hF hy1 hy2 hlow x) hM.x1 hM.x2

end Side

end Cx

end TDLean.Constructive
