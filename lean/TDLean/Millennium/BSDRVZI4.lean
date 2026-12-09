import TDLean.Millennium.BSDRVZI2

/-!
# Route T, M1 (piece J4), part 4: index arithmetic of the rows of `jV`, block sums, and the strip, choice-free

* **`ie_ind_pos`**, **`ie_ind_neg`**: in the block `j = nQ + i` (`i < Q`) the row indicator `[σ(j+1) ≡ b (Q)]` is
  `[i + 1 = b]` (sign `+`) resp. `[i + 1 = Q − b]` (sign `−`).
* **`ie_r0_pos`**, **`ie_r0_neg`**: the dual phase row `r₀(σ(v)) ≡ 2a ∓ v (mod 2Q)`.
* **`ie_blocks`**, **`ie_blocks'`**: block sums of a sequence carried by one residue class mod `Q`.
* **`ie_strip`**: every `z_{ab}` lies in the strip `|Im z| ≤ Im ω / 2`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-! ## 1. The row indicator -/

theorem ie_jInd {Q b s : Nat} (hQ : 0 < Q) (x k : Int) (hs : (s : Int) - b = x + Q * k) (h1 : -(Q : Int) < x)
    (h2 : x < Q) : jInd Q b s = if x = 0 then 1 else 0 := by
  unfold jInd
  rw [hs, Int.add_mul_emod_self_left]
  by_cases hx : x = 0
  · subst hx
    rw [if_pos rfl, if_pos (Int.zero_emod _)]
  · rw [if_neg hx, if_neg]
    intro h
    have e := Int.mul_ediv_add_emod x (Q : Int)
    rw [h] at e
    generalize x / (Q : Int) = t at e
    have l1 : -(Q : Int) < Q * t := by omega
    have l2 : -(Q : Int) < Q * (-t) := by rw [Int.mul_neg]; omega
    have t1 := jwin_lo (by omega) l1
    have t2 := jwin_lo (by omega) l2
    have t0 : t = 0 := by omega
    subst t0
    apply hx
    omega

theorem ie_ind_pos {Q b : Nat} (hQ : 0 < Q) (hb0 : 0 < b) (hbQ : b < Q) (n i : Nat) (hi : i < Q) :
    jInd Q b (jS Q true (n * Q + i + 1)) = if ((i : Int) + 1 - b) = 0 then 1 else 0 := by
  refine ie_jInd hQ ((i : Int) + 1 - b) ((n : Int) - 2 * ((n * Q + i + 1) / (Q * 2 * 1) : Nat)) ?_ (by omega) (by omega)
  have hm := Nat.mod_add_div (n * Q + i + 1) (Q * 2 * 1)
  unfold jS
  simp only [if_true]
  generalize (n * Q + i + 1) / (Q * 2 * 1) = d at hm ⊢
  generalize (n * Q + i + 1) % (Q * 2 * 1) = s at hm ⊢
  have hz : (s : Int) + (Q : Int) * 2 * 1 * d = n * Q + i + 1 := by exact_mod_cast hm
  linear_combination hz

theorem ie_ind_neg {Q b : Nat} (hQ : 0 < Q) (hb0 : 0 < b) (hbQ : b < Q) (n i : Nat) (hi : i < Q) :
    jInd Q b (jS Q false (n * Q + i + 1)) = if ((Q : Int) - (i + 1) - b) = 0 then 1 else 0 := by
  have hm := Nat.mod_add_div (n * Q + i + 1) (Q * 2 * 1)
  have hw := Nat.mod_lt (n * Q + i + 1) (show 0 < Q * 2 * 1 by omega)
  unfold jS
  simp only [Bool.false_eq_true, if_false]
  rw [jmod_sub hw]
  generalize (n * Q + i + 1) / (Q * 2 * 1) = d at hm ⊢
  generalize (n * Q + i + 1) % (Q * 2 * 1) = w at hm hw ⊢
  have hz : (w : Int) + (Q : Int) * 2 * 1 * d = n * Q + i + 1 := by exact_mod_cast hm
  by_cases h0 : w = 0
  · rw [if_pos h0]
    subst h0
    refine ie_jInd hQ ((Q : Int) - (i + 1) - b) (2 * d - n - 1) ?_ (by omega) (by omega)
    push_cast
    linear_combination -hz
  · rw [if_neg h0]
    refine ie_jInd hQ ((Q : Int) - (i + 1) - b) (2 * d - n + 1) ?_ (by omega) (by omega)
    have e : (((Q * 2 * 1 - w : Nat)) : Int) = (Q : Int) * 2 * 1 - w := by omega
    rw [e]
    linear_combination -hz

/-! ## 2. The dual phase row -/

theorem ie_r0_pos {Q : Nat} (hQ : 0 < Q) (a v : Nat) :
    ∃ T : Int, ((jR0 Q a (jS Q true v) : Nat) : Int) = 2 * a - v + (Q : Int) * 2 * T := by
  have hm := Nat.mod_add_div v (Q * 2 * 1)
  have hw := Nat.mod_lt v (show 0 < Q * 2 * 1 by omega)
  unfold jS jR0
  simp only [if_true]
  generalize v / (Q * 2 * 1) = d at hm ⊢
  generalize v % (Q * 2 * 1) = s at hm hw ⊢
  have hz : (s : Int) + (Q : Int) * 2 * 1 * d = v := by exact_mod_cast hm
  by_cases hs : s ≤ 2 * a
  · rw [if_pos hs]
    refine ⟨d, ?_⟩
    have e : ((2 * a - s : Nat) : Int) = 2 * a - s := by omega
    rw [e]
    linear_combination -hz
  · rw [if_neg hs]
    refine ⟨d + 1, ?_⟩
    have e : ((2 * a + Q * 2 * 1 - s : Nat) : Int) = 2 * a + (Q : Int) * 2 * 1 - s := by omega
    rw [e]
    linear_combination -hz

theorem ie_r0_neg {Q : Nat} (hQ : 0 < Q) (a v : Nat) :
    ∃ T : Int, ((jR0 Q a (jS Q false v) : Nat) : Int) = 2 * a + v + (Q : Int) * 2 * T := by
  have hm := Nat.mod_add_div v (Q * 2 * 1)
  have hw := Nat.mod_lt v (show 0 < Q * 2 * 1 by omega)
  unfold jS
  simp only [Bool.false_eq_true, if_false]
  rw [jmod_sub hw]
  generalize v / (Q * 2 * 1) = d at hm ⊢
  generalize v % (Q * 2 * 1) = w at hm hw ⊢
  have hz : (w : Int) + (Q : Int) * 2 * 1 * d = v := by exact_mod_cast hm
  by_cases h0 : w = 0
  · rw [if_pos h0]
    subst h0
    unfold jR0
    rw [if_pos (Nat.zero_le _)]
    refine ⟨-d, ?_⟩
    rw [Nat.sub_zero]
    push_cast at hz ⊢
    linear_combination hz
  · rw [if_neg h0]
    unfold jR0
    by_cases hs : Q * 2 * 1 - w ≤ 2 * a
    · rw [if_pos hs]
      refine ⟨-d - 1, ?_⟩
      have e : ((2 * a - (Q * 2 * 1 - w) : Nat) : Int) = 2 * a - ((Q : Int) * 2 * 1 - w) := by omega
      rw [e]
      linear_combination hz
    · rw [if_neg hs]
      refine ⟨-d, ?_⟩
      have e : ((2 * a + Q * 2 * 1 - (Q * 2 * 1 - w) : Nat) : Int) = 2 * a + w := by omega
      rw [e]
      linear_combination hz

/-! ## 3. Block sums -/

theorem ie_blk (g : Nat → Cx) (c0 : Nat) : ∀ L, (∀ i, i < L → i ≠ c0 → Eqv (g i) (ofR (R.ofQ 0))) →
    Eqv (esum g L) (if c0 < L then g c0 else ofR (R.ofQ 0))
  | 0, _ => by rw [if_neg (Nat.not_lt_zero _)]; exact eqv_refl _
  | L + 1, h => by
    have ih := ie_blk g c0 L fun i hi hne => h i (by omega) hne
    show Eqv (esum g L + g L) _
    by_cases hL : L = c0
    · subst hL
      rw [if_neg (Nat.lt_irrefl _)] at ih
      rw [if_pos (Nat.lt_succ_self _)]
      exact eqv_trans (add_respects ih (eqv_refl _)) (CE.eqv [g L] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
        (fun _ => by hkce) (fun _ => by hkce))
    · have hg := h L (Nat.lt_succ_self _) hL
      by_cases hc : c0 < L
      · rw [if_pos hc] at ih
        rw [if_pos (by omega)]
        exact eqv_trans (add_respects ih hg) (CE.eqv [g c0] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
          (fun _ => by hkce) (fun _ => by hkce))
      · rw [if_neg hc] at ih
        rw [if_neg (by omega)]
        exact eqv_trans (add_respects ih hg) (CE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
          (fun _ => by hkce) (fun _ => by hkce))

/-- **Blocks**: `Σ_{j < NQ} f j = Σ_{n < N} f(nQ + c₀)` for `f` carried by `j ≡ c₀ (Q)`. -/
theorem ie_blocks (f : Nat → Cx) (Q c0 : Nat) (hc : c0 < Q)
    (h0 : ∀ n i, i < Q → i ≠ c0 → Eqv (f (n * Q + i)) (ofR (R.ofQ 0))) :
    ∀ N, Eqv (esum f (N * Q)) (esum (fun n => f (n * Q + c0)) N)
  | 0 => by rw [Nat.zero_mul]; exact eqv_refl _
  | N + 1 => by
    rw [Nat.succ_mul]
    have b := ie_blk (fun t => f (N * Q + t)) c0 Q fun i hi hne => h0 N i hi hne
    rw [if_pos hc] at b
    exact eqv_trans (esum_add f (N * Q) Q) (add_respects (ie_blocks f Q c0 hc h0 N) b)

theorem ie_blocks' (f : Nat → Cx) (Q c0 : Nat) (hc : c0 < Q)
    (h0 : ∀ n i, i < Q → i ≠ c0 → Eqv (f (n * Q + i)) (ofR (R.ofQ 0))) (N : Nat) :
    Eqv (esum f (N * Q + (c0 + 1))) (esum (fun n => f (n * Q + c0)) (N + 1)) := by
  have b := ie_blk (fun t => f (N * Q + t)) c0 (c0 + 1) fun i hi hne => h0 N i (by omega) hne
  rw [if_pos (Nat.lt_succ_self _)] at b
  exact eqv_trans (esum_add f (N * Q) (c0 + 1)) (add_respects (ie_blocks f Q c0 hc h0 N) b)

/-! ## 4. The strip -/

theorem ie_qb (q b : Nat) (hb : b < q + 1) :
    Q.Le 0 (qOver (q + 1) (repZ (q + 1) b) + qhalf) ∧ Q.Le 0 (qhalf + -qOver (q + 1) (repZ (q + 1) b)) := by
  unfold repZ qOver
  rw [show q + 1 - 1 = q by omega]
  by_cases h : 2 * b ≤ q + 1
  · rw [if_pos h]
    constructor
    · unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt, invSucc, qhalf,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
    · unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt, invSucc, qhalf,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  · rw [if_neg h]
    constructor
    · unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt, invSucc, qhalf,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
    · unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt, invSucc, qhalf,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

/-- **Every `z_{ab}` lies in the strip** `|Im z| ≤ Im ω / 2`. -/
theorem ie_strip {Q a b : Nat} (hb : b < Q) : hkStrip (zAB Q a b) := by
  obtain ⟨q, rfl⟩ : ∃ q, Q = q + 1 := ⟨Q - 1, by omega⟩
  have hq := ie_qb q b hb
  have hW : R.Le (R.ofQ 0) Wc.im := R.le_trans (R.ofQ_le (by unfold Q.Le qthird; decide)) hk_Wc_im
  have him := hk_zAB_im (q + 1) a b
  generalize qOver (q + 1) (repZ (q + 1) b) = x at hq him
  constructor
  · refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.mul_nonneg (R.ofQ_le hq.1) hW) ?_)
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_symm him) (R.eqv_refl _))
    exact RE.eqv [Wc.im] (e1 := .mul (.const (x + qhalf)) (.var 0))
      (e2 := .add (.mul (.const x) (.var 0)) (.neg (.neg (.mul (.const qhalf) (.var 0))))) fun _ => by hkq
  · refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.mul_nonneg (R.ofQ_le hq.2) hW) ?_)
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm him)))
    exact RE.eqv [Wc.im] (e1 := .mul (.const (qhalf + -x)) (.var 0))
      (e2 := .add (.mul (.const qhalf) (.var 0)) (.neg (.mul (.const x) (.var 0)))) fun _ => by hkq

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_jInd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_jInd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_ind_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_ind_pos

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_ind_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_ind_neg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_r0_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_r0_pos

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_r0_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_r0_neg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_blk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_blk

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_blocks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_blocks

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_blocks'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_blocks'

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_qb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_qb

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_strip
