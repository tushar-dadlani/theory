/-
  TDLean.Constructive.CxAvgReal -- **averaging over heights: from indices to distances**.

  Round `q` to `r = ⌊q + ½⌋`; for an integer `i ≠ r`, `|q − i| ≥ ½|r − i|` (`Cx.qround_far2`).  Indices are clipped
  into `[−K, 2K]` (`Cx.clip`), which can only bring them closer to `i ∈ [0, K]`.  At an unexcluded candidate,
  `|Im a − y_i| ≥ (s/4) max(|i − c_a|, 1)` (`Cx.root_dist`, `Cx.prod_dist`).  With `Cx.nat_avg`, `K^K ≤ K! e^K`
  (`Cx.pw_le_fact_exp`) and the growth condition `W(3K+1)^ℓ ≤ 2^K` (`Cx.growth_ok`) for `K = 4E₁·2^{B+4E₁+10}`:
  **some height `y_i` in a window of length ½ has `Π_{a ∈ L} |Im a − y_i| ≥ (1/(32E₁))^{|L|}`** (`Cx.height_avg`),
  a constant to the power `|L|` rather than the `(1/|L|)^{|L|}` of a plain pigeonhole.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxAvgNat

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **Rounding with the gap**: for integers `i ≠ r = ⌊q + ½⌋`, `|q − i| ≥ ½|r − i|`. -/
theorem qround_far2 (q : Q) (i : Int) (h : i ≠ qround q) :
    R.Le (R.ofQ (invSucc 1) * R.ofQ (ofInt ((qround q - i).natAbs : Int))) (R.abs (R.ofQ q + -R.ofQ (ofInt i))) := by
  have hd : (0 : Int) < q.den := Int.ofNat_lt.mpr q.den_pos
  have hD : (0 : Int) < 2 * (q.den : Int) := by omega
  have e1 := Int.ediv_mul_le (2 * q.num + (q.den : Int)) (b := 2 * (q.den : Int)) (by omega)
  have e2 := Int.lt_ediv_add_one_mul_self (2 * q.num + (q.den : Int)) hD
  have hr : qround q = (2 * q.num + (q.den : Int)) / (2 * (q.den : Int)) := rfl
  generalize qround q = r at h hr ⊢
  rw [← hr] at e1 e2
  have hm : R.Eqv (R.ofQ (invSucc 1) * R.ofQ (ofInt ((r - i).natAbs : Int))) (R.ofQ (invSucc 1 * ofInt ((r - i).natAbs : Int))) :=
    ofQ_mulE _ _
  rcases Int.lt_or_gt_of_ne h with hi | hi
  · have hn : ((r - i).natAbs : Int) = r - i := by omega
    have hq : Q.Le (invSucc 1 * ofInt ((r - i).natAbs : Int)) (q + -ofInt i) := by
      rw [hn]
      unfold Q.Le invSucc ofInt
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
      push_cast
      rw [show 1 * (r - i) * ((q.den : Int) * 1) = (q.den : Int) * r - (q.den : Int) * i by iring,
        show (q.num * 1 + -i * (q.den : Int)) * 2 = 2 * q.num - 2 * ((q.den : Int) * i) by iring]
      have h1 : r * (2 * (q.den : Int)) = 2 * ((q.den : Int) * r) := by iring
      have hm2 := Int.mul_le_mul_of_nonneg_left (show i ≤ r - 1 by omega) (Int.le_of_lt hd)
      have h3 : (q.den : Int) * (r - 1) = (q.den : Int) * r - q.den := by iring
      rw [h1] at e1; rw [h3] at hm2
      generalize (q.den : Int) * r = A at *
      generalize (q.den : Int) * i = Bi at *
      omega
    exact R.le_of_eqv_of_le hm (R.le_trans (R.le_of_le_of_eqv (R.ofQ_le hq) (RE.eqv [] (e1 := .const (q + -ofInt i))
      (e2 := .add (.const q) (.neg (.const (ofInt i)))) fun _ => Q.eqv_refl _)) (R.le_abs_self' _))
  · have hn : ((r - i).natAbs : Int) = i - r := by omega
    have hq : Q.Le (invSucc 1 * ofInt ((r - i).natAbs : Int)) (ofInt i + -q) := by
      rw [hn]
      unfold Q.Le invSucc ofInt
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
      push_cast
      rw [show 1 * (i - r) * (1 * (q.den : Int)) = (q.den : Int) * i - (q.den : Int) * r by iring,
        show (i * (q.den : Int) + -q.num * 1) * 2 = 2 * ((q.den : Int) * i) - 2 * q.num by iring]
      have h1 : (r + 1) * (2 * (q.den : Int)) = 2 * ((q.den : Int) * r) + 2 * q.den := by iring
      have hm2 := Int.mul_le_mul_of_nonneg_left (show r + 1 ≤ i by omega) (Int.le_of_lt hd)
      have h3 : (q.den : Int) * (r + 1) = (q.den : Int) * r + q.den := by iring
      rw [h1] at e2; rw [h3] at hm2
      generalize (q.den : Int) * r = A at *
      generalize (q.den : Int) * i = Bi at *
      omega
    exact R.le_of_eqv_of_le hm (R.le_trans (R.le_of_le_of_eqv (R.ofQ_le hq) (RE.eqv [] (e1 := .const (ofInt i + -q))
      (e2 := .neg (.add (.const q) (.neg (.const (ofInt i))))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
      (R.neg_le_abs _))

/-- Clip an index into `[−K, 2K]`. -/
def clip (K : Nat) (r : Int) : Int := max (-(K : Int)) (min r (2 * K))

theorem clip_closer {K i : Nat} (hi : i ≤ K) (r : Int) :
    ((i : Int) - clip K r).natAbs ≤ ((i : Int) - r).natAbs := by unfold clip; omega

theorem fd_clip_le {K i : Nat} (hi : i ≤ K) (r : Int) : fd (clip K r) i ≤ 3 * K + 1 := by unfold fd clip; omega

/-- `fd(clip r, i) ≤ |r − i|` when `i ≠ clip r`. -/
theorem fd_clip_gap {K i : Nat} (hi : i ≤ K) {r : Int} (h : (i : Int) ≠ clip K r) :
    fd (clip K r) i ≤ (r - i).natAbs ∧ (i : Int) ≠ r := by
  have := clip_closer hi r
  refine ⟨?_, ?_⟩
  · unfold fd; unfold clip at h this ⊢; omega
  · intro e; apply h; unfold clip; omega

/-- The scaled offset `(Im a − y₀)(S+1)`, rational. -/
abbrev qa (N : Nat) (y0 : Q) (S : Nat) (a : Cx) : Q := (a.im.seq N + -y0) * mq (S + 1)

/-- The clipped grid index of a root. -/
abbrev ca (K N : Nat) (y0 : Q) (S : Nat) (a : Cx) : Int := clip K (qround (qa N y0 S a))

/-- The candidate heights `y₀ + i/(S+1)`. -/
abbrev yC (y0 : Q) (S i : Nat) : Q := y0 + mq i * invSucc S

theorem mq_le_of {a b : Nat} (h : a ≤ b) : Q.Le (mq a) (mq b) := by
  unfold Q.Le mq ofInt; simp only [show ((1 : Nat) : Int) = 1 from rfl]; push_cast; omega

/-- **One root**: at an unexcluded candidate `i`, `|Im a − y_i| ≥ (1/4)(1/(S+1)) max(|i − c_a|, 1)`. -/
theorem root_dist {K N S i : Nat} {y0 : Q} {a : Cx} (hi : i ≤ K) (hne : (i : Int) ≠ ca K N y0 S a)
    (hN : R.Le (R.ofQ (invSucc N)) (R.ofQ (invSucc 3) * R.ofQ (invSucc S))) :
    R.Le (R.ofQ (invSucc 3) * R.ofQ (invSucc S) * R.ofQ (mq (fd (ca K N y0 S a) i)))
      (R.abs (a.im + -R.ofQ (yC y0 S i))) := by
  obtain ⟨hfd, hne'⟩ := fd_clip_gap hi hne
  have hf := qround_far2 (qa N y0 S a) i hne'
  have hS0 := R.ofQ_le (invSucc_nonneg S)
  have hsc : R.Le (R.ofQ (invSucc 1) * R.ofQ (ofInt (((qround (qa N y0 S a)) - i).natAbs : Int)) * R.ofQ (invSucc S))
      (R.abs (R.ofQ (a.im.seq N) + -R.ofQ (yC y0 S i))) := by
    refine R.le_trans (R.mul_le_mul_nonneg hf hS0) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.abs_of_nonneg hS0)))
      (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_respects ?_))
    exact RE.eqv [] (e1 := .mul (.add (.const (qa N y0 S a)) (.neg (.const (ofInt i)))) (.const (invSucc S)))
      (e2 := .add (.const (a.im.seq N)) (.neg (.const (yC y0 S i)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
          invSucc]; push_cast; iring
  have ht : R.Le (R.abs (R.ofQ (a.im.seq N) + -R.ofQ (yC y0 S i))) (R.ofQ (invSucc N) + R.abs (a.im + -R.ofQ (yC y0 S i))) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [a.im] (e1 := .add (.const (a.im.seq N)) (.neg (.const (yC y0 S i))))
      (e2 := .add (.add (.const (a.im.seq N)) (.neg (.var 0))) (.add (.var 0) (.neg (.const (yC y0 S i)))))
      fun v => by qringc)) (R.le_trans (R.abs_add_le _ _) (R.add_le_add (abs_seq_le _ N) (R.le_refl _)))
  -- `½ fd s ≤ ½ |r − i| s` and `1/(N+1) ≤ ¼ s ≤ ¼ fd s`
  have hfd1 := R.ofQ_le (mq_le_of (fd_pos (ca K N y0 S a) i))
  have h1 : R.Le (R.ofQ (invSucc 1) * R.ofQ (mq (fd (ca K N y0 S a) i)) * R.ofQ (invSucc S))
      (R.ofQ (invSucc 1) * R.ofQ (ofInt (((qround (qa N y0 S a)) - i).natAbs : Int)) * R.ofQ (invSucc S)) :=
    R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.ofQ_le (mq_le_of hfd))) hS0
  have h2 : R.Le (R.ofQ (invSucc N)) (R.ofQ (invSucc 3) * R.ofQ (invSucc S) * R.ofQ (mq (fd (ca K N y0 S a) i))) :=
    R.le_trans hN (R.le_of_le_of_eqv (R.le_of_eqv_of_le (RE.eqv [R.ofQ (invSucc 3) * R.ofQ (invSucc S)] (e1 := .var 0)
      (e2 := .mul (.var 0) (.const (mq 1))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring) (R.mul_le_mul_left'
          (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) hS0) hfd1)) (R.eqv_refl _))
  have h3 := R.le_trans h1 (R.le_trans hsc ht)
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans (R.add_le_add h3 (R.le_refl _))
    (R.add_le_add (R.le_refl _) (R.neg_le_neg h2)))) ?_)
  exact RE.eqv [R.ofQ (mq (fd (ca K N y0 S a) i)), R.abs (a.im + -R.ofQ (yC y0 S i))]
    (e1 := .add (.add (.add (.const (invSucc N)) (.var 1)) (.neg (.const (invSucc N))))
      (.neg (.add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const (invSucc S)))
        (.neg (.mul (.mul (.const (invSucc 3)) (.const (invSucc S))) (.var 0))))))
    (e2 := .add (.var 1) (.neg (.mul (.mul (.const (invSucc 3)) (.const (invSucc S))) (.var 0)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc]; push_cast; iring

/-- Product of a real function over a list. -/
def rprod (g : Cx → R) : List Cx → R
  | [] => R.ofQ 1
  | a :: L => g a * rprod g L

theorem rprod_nonneg {g : Cx → R} (hg : ∀ a, R.Le (R.ofQ 0) (g a)) : ∀ L, R.Le (R.ofQ 0) (rprod g L)
  | [] => R.ofQ_le (by unfold Q.Le; decide)
  | a :: L => R.mul_nonneg (hg a) (rprod_nonneg hg L)

/-- **All near roots**: `Π_a |Im a − y_i| ≥ (s/4)^{|L|} · Π_a max(|i − c_a|, 1)`. -/
theorem prod_dist {K N S i : Nat} {y0 : Q} (hi : i ≤ K)
    (hN : R.Le (R.ofQ (invSucc N)) (R.ofQ (invSucc 3) * R.ofQ (invSucc S))) : ∀ L : List Cx,
    inL (L.map (ca K N y0 S)) i = false →
    R.Le (R.pw (R.ofQ (invSucc 3) * R.ofQ (invSucc S)) L.length * R.ofQ (mq (cprod (L.map (ca K N y0 S)) i)))
      (rprod (fun a => R.abs (a.im + -R.ofQ (yC y0 S i))) L)
  | [], _ => R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (mq 1))) (e2 := .const 1) fun v => by
      first | qr2 | qrh2 | (simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring))
  | a :: L, h => by
    simp only [List.map, inL, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have ih := prod_dist hi hN L h.2
    have hr := root_dist (a := a) hi h.1 hN
    have hs0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 3) * R.ofQ (invSucc S)) :=
      R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.ofQ_le (invSucc_nonneg S))
    show R.Le (R.pw _ L.length * _ * R.ofQ (mq (fd (ca K N y0 S a) i * cprod (L.map (ca K N y0 S)) i))) _
    refine R.le_trans (R.le_of_eqv ?_) (rmul_le2 hr ih (R.abs_nonneg _)
      (R.mul_nonneg (R.pw_nonneg hs0 _) (R.ofQ_le (ofInt_nonneg _))))
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (lq_mul_eqv _ _))) ?_
    exact RE.eqv [R.pw (R.ofQ (invSucc 3) * R.ofQ (invSucc S)) L.length, R.ofQ (mq (fd (ca K N y0 S a) i)),
      R.ofQ (mq (cprod (L.map (ca K N y0 S)) i))]
      (e1 := .mul (.mul (.var 0) (.mul (.const (invSucc 3)) (.const (invSucc S)))) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.mul (.const (invSucc 3)) (.const (invSucc S))) (.var 1)) (.mul (.var 0) (.var 2))) fun v => by qringc

/-- Induction from `m` upwards (Mathlib's `Nat.le_induction`, from core `Nat.le` induction). -/
private theorem le_induction' {m : Nat} {P : ∀ n, m ≤ n → Prop} (base : P m (Nat.le_refl m))
    (succ : ∀ n hmn, P n hmn → P (n + 1) (Nat.le_succ_of_le hmn)) : ∀ n hmn, P n hmn := by
  intro n hmn
  induction hmn with
  | refl => exact base
  | step h ih => exact succ _ h ih

theorem pow_ge_sq : ∀ u, 10 ≤ u → 4 * ((u + 1) * (u + 1)) ≤ 2 ^ u := by
  intro u hu
  induction u, hu using le_induction' with
  | base => decide
  | succ u hu ih =>
    rw [Nat.pow_succ]
    have e1 : (u + 1 + 1) * (u + 1 + 1) = (u + 1) * (u + 1) + 2 * u + 3 := by iring
    have e2 : (u + 1) * (u + 1) = u * u + 2 * u + 1 := by iring
    have hu2 : 10 * u ≤ u * u := Nat.mul_le_mul_right u hu
    rw [e1]; rw [e2] at ih ⊢
    generalize u * u = P at *
    omega

theorem pow_ge_lin : ∀ n, 12 * n + 1 ≤ 2 ^ (4 * n)
  | 0 => by decide
  | n + 1 => by
    have ih := pow_ge_lin n
    rw [show 4 * (n + 1) = 4 * n + 4 by iring, Nat.pow_add]
    have : 2 ^ 4 = 16 := by decide
    rw [this]; omega

/-- **The growth condition** `W(3K + 1)^ℓ ≤ 2^K` for `W = 2^u`, `K = 4E₁W`, `u = B + 4E₁ + 10`, `ℓ ≤ B`. -/
theorem growth_ok (B E1 l : Nat) (hE1 : 1 ≤ E1) (hl : l ≤ B) :
    2 ^ (B + 4 * E1 + 10) * (3 * (4 * E1 * 2 ^ (B + 4 * E1 + 10)) + 1) ^ l ≤ 2 ^ (4 * E1 * 2 ^ (B + 4 * E1 + 10)) := by
  have hBu : B ≤ B + 4 * E1 + 10 := by omega
  have hEu : 4 * E1 ≤ B + 4 * E1 + 10 := by omega
  have h10 : 10 ≤ B + 4 * E1 + 10 := by omega
  generalize B + 4 * E1 + 10 = u at hBu hEu h10 ⊢
  have hP : 1 ≤ 2 ^ u := Nat.one_le_two_pow
  have h1 : 3 * (4 * E1 * 2 ^ u) + 1 ≤ 2 ^ (u + 4 * E1) := by
    rw [Nat.pow_add]
    have hl4 := pow_ge_lin E1
    have e1 : 3 * (4 * E1 * 2 ^ u) = 12 * E1 * 2 ^ u := by iring
    have e2 : (12 * E1 + 1) * 2 ^ u = 12 * E1 * 2 ^ u + 2 ^ u := by iring
    calc 3 * (4 * E1 * 2 ^ u) + 1 ≤ (12 * E1 + 1) * 2 ^ u := by rw [e1, e2]; omega
      _ ≤ 2 ^ (4 * E1) * 2 ^ u := Nat.mul_le_mul_right _ hl4
      _ = 2 ^ u * 2 ^ (4 * E1) := Nat.mul_comm _ _
  have h2 : (3 * (4 * E1 * 2 ^ u) + 1) ^ l ≤ 2 ^ ((u + 4 * E1) * B) := by
    refine Nat.le_trans (Nat.pow_le_pow_left h1 l) ?_
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hl)
  have h4 : u + (u + 4 * E1) * B ≤ 4 * E1 * 2 ^ u := by
    have m1 : (u + 4 * E1) * B ≤ (2 * u) * u := Nat.mul_le_mul (by omega) hBu
    have m2 := pow_ge_sq u h10
    have e3 : (u + 1) * (u + 1) = u * u + 2 * u + 1 := by iring
    have e4 : (2 * u) * u = 2 * (u * u) := by iring
    have m3 : 2 ^ u ≤ 4 * E1 * 2 ^ u := Nat.le_mul_of_pos_left _ (by omega)
    rw [e3] at m2; rw [e4] at m1
    generalize u * u = P at *
    omega
  calc 2 ^ u * (3 * (4 * E1 * 2 ^ u) + 1) ^ l ≤ 2 ^ u * 2 ^ ((u + 4 * E1) * B) := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (u + (u + 4 * E1) * B) := (Nat.pow_add _ _ _).symm
    _ ≤ 2 ^ (4 * E1 * 2 ^ u) := Nat.pow_le_pow_right (by decide) h4

theorem cprod_le {K N S i : Nat} {y0 : Q} (hi : i ≤ K) : ∀ L : List Cx,
    cprod (L.map (ca K N y0 S)) i ≤ (3 * K + 1) ^ L.length
  | [] => Nat.le_refl _
  | a :: L => by
    show fd (ca K N y0 S a) i * cprod (L.map (ca K N y0 S)) i ≤ (3 * K + 1) ^ (L.length + 1)
    rw [Nat.pow_succ, Nat.mul_comm ((3 * K + 1) ^ _)]
    exact Nat.mul_le_mul (fd_clip_le hi _) (cprod_le hi L)

theorem cprod_pos (i : Nat) : ∀ cs : List Int, 1 ≤ cprod cs i
  | [] => Nat.le_refl _
  | c :: cs => by
    show 1 ≤ fd c i * cprod cs i
    exact Nat.le_trans (by decide) (Nat.mul_le_mul (fd_pos c i) (cprod_pos i cs))

theorem mq_pow (a : Nat) : ∀ n, R.Eqv (R.ofQ (mq (a ^ n))) (R.pw (R.ofQ (mq a)) n)
  | 0 => RE.eqv [] (e1 := .const (mq (a ^ 0))) (e2 := .const 1) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [Nat.pow_zero, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl] <;> (try push_cast) <;> (try iring)
  | n + 1 => R.eqv_trans (by rw [Nat.pow_succ]; exact R.eqv_symm (lq_mul_eqv _ _)) (R.mul_respects (mq_pow a n) (R.eqv_refl _))

theorem mq_cast_le {a b : Nat} (h : a ≤ b) : R.Le (R.ofQ (mq a)) (R.ofQ (mq b)) := R.ofQ_le (mq_le_of h)

theorem mq_pos_num {a : Nat} (h : 1 ≤ a) : 0 < (mq a).num := by unfold mq ofInt; simp only; omega

/-- **Averaging over heights**: some candidate `y_i = y₀ + i/(S+1)`, `i ≤ K`, has
  `Π_{a ∈ L} |Im a − y_i| ≥ (1/(32E₁))^{|L|}`, `E₁ = eN1 + 1 ≥ e`. -/
theorem height_avg (B : Nat) (y0 : Q) (L : List Cx) (hL : L.length ≤ B) {K S N : Nat}
    (hK : K = 4 * (eN1 + 1) * 2 ^ (B + 4 * (eN1 + 1) + 10)) (hS : S + 1 = 2 * K) (hN : N = 4 * (S + 1)) :
    ∃ i, i ≤ K ∧ R.Le (R.pw (R.ofQ (invSucc (32 * (eN1 + 1) - 1))) L.length)
      (rprod (fun a => R.abs (a.im + -R.ofQ (yC y0 S i))) L) := by
  have e_le' : R.Le (R.exp (R.ofQ 1)) (R.ofQ (mq (eN1 + 1))) := R.le_trans e_le (mq_cast_le (Nat.le_succ _))
  generalize hE : eN1 + 1 = E1 at hK e_le' ⊢
  have hE1 : 1 ≤ E1 := by rw [← hE]; omega
  generalize hW : 2 ^ (B + 4 * E1 + 10) = W at hK
  have hW1 : 1 ≤ W := by rw [← hW]; exact Nat.one_le_two_pow
  have hBW : B < W := by rw [← hW]; exact Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (by omega))
  have hKW : B < K := by rw [hK]; exact Nat.lt_of_lt_of_le hBW (Nat.le_mul_of_pos_left _ (by omega))
  have hNle : R.Le (R.ofQ (invSucc N)) (R.ofQ (invSucc 3) * R.ofQ (invSucc S)) :=
    R.le_of_le_of_eqv (R.ofQ_le (by subst hN; unfold Q.Le invSucc; simp only [mul_num, mul_den]; push_cast; omega))
      (R.eqv_symm (ofQ_mulE _ _))
  have hcs : (L.map (ca K N y0 S)).length < K + 1 := by rw [List.length_map]; omega
  obtain ⟨i, hi, hinL, hnat⟩ := nat_avg K (L.map (ca K N y0 S)) hcs (X := (3 * K + 1) ^ L.length)
    (Nat.one_le_pow L.length (3 * K + 1) (Nat.succ_pos _)) (fun j hj => cprod_le hj L)
  rw [List.length_map] at hnat
  refine ⟨i, hi, ?_⟩
  generalize hF : cprod (L.map (ca K N y0 S)) i = F at hnat
  generalize hg : ((List.range (K + 1)).filter (fun (i : Nat) => !inL (L.map (ca K N y0 S)) i)).length = g at hnat
  have hgK : g ≤ K + 1 := by rw [← hg]; exact Nat.le_trans (filter_len_le _ _) (by rw [List.length_range])
  have hg1 : 1 ≤ g := by
    have hEx := excl_len (K + 1) (L.map (ca K N y0 S))
    have hp := len_filter_part (fun (i : Nat) => inL (L.map (ca K N y0 S)) i) (List.range (K + 1))
    rw [List.length_range, List.length_map] at *; omega
  have pd := prod_dist hi hNle L hinL
  rw [hF] at pd
  -- (A) `2^K W^K ≤ gHalf K` in the reals
  have hA : R.Le (R.ofQ (mq (2 ^ K * W ^ K))) (R.ofQ (mq (gHalf K))) := by
    have a1 := pw_le_fact_exp (R.ofQ_le (ofInt_nonneg K)) K
    have a2 : R.Le (R.exp (R.ofQ (mq K))) (R.pw (R.ofQ (mq E1)) K) := by
      refine R.le_of_eqv_of_le (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .const (mq K))
        (e2 := .mul (.const (mq K)) (.const 1)) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))
        (R.eqv_symm (R.pw_exp _ K))) (R.pw_mono (R.exp_nonneg _) e_le' K)
    have a3 := mq_cast_le (gHalf_fact K)
    have hK4 : K ^ K = (2 ^ K * E1 ^ K) * (2 ^ K * W ^ K) := by
      rw [hK, Nat.mul_pow, Nat.mul_pow, show (4 : Nat) = 2 * 2 by rfl, Nat.mul_pow]; iring
    have c1 : R.Le (R.ofQ (mq (2 ^ K * E1 ^ K)) * R.ofQ (mq (2 ^ K * W ^ K)))
        (R.ofQ (mq (2 ^ K * E1 ^ K)) * R.ofQ (mq (gHalf K))) := by
      refine R.le_of_eqv_of_le (R.eqv_trans (lq_mul_eqv _ _) (by rw [← hK4]; exact mq_pow K K))
        (R.le_trans a1 (R.le_trans (rmul_le2 a3 a2 (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (R.le_of_eqv ?_)))
      refine R.eqv_trans (R.mul_respects (R.eqv_symm (lq_mul_eqv _ _)) (R.eqv_symm (mq_pow E1 K))) ?_
      refine R.eqv_trans (lq_mul_eqv _ _) (R.eqv_trans ?_ (R.eqv_symm (lq_mul_eqv _ _)))
      rw [show 2 ^ K * gHalf K * E1 ^ K = 2 ^ K * E1 ^ K * gHalf K by iring]; exact R.eqv_refl _
    exact cancel_qmul (mq_pos_num (Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul Nat.one_le_two_pow
      (Nat.one_le_pow _ _ (by omega))))) c1
  -- (B) `W^{K+1} X ≤ 2^K W^K`
  have hG := growth_ok B E1 L.length hE1 hL
  rw [hW, ← hK] at hG
  have hB' : W ^ (K + 1) * (3 * K + 1) ^ L.length ≤ 2 ^ K * W ^ K := by
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ K)]; exact Nat.mul_le_mul_left _ hG
  -- (C)–(E) `W^{(K+1)ℓ} ≤ F^g`
  have hC := R.le_trans (mq_cast_le hB') hA
  have hD : R.Le (R.ofQ (mq ((W ^ (K + 1) * (3 * K + 1) ^ L.length) ^ L.length))) (R.ofQ (mq (F ^ g * ((3 * K + 1) ^ L.length) ^ L.length))) :=
    R.le_trans (R.le_of_eqv_of_le (mq_pow _ _) (R.le_of_le_of_eqv (R.pw_mono (R.ofQ_le (ofInt_nonneg _)) hC _)
      (R.eqv_symm (mq_pow _ _)))) (mq_cast_le hnat)
  have hE' : R.Le (R.ofQ (mq (((3 * K + 1) ^ L.length) ^ L.length)) * R.ofQ (mq (W ^ ((K + 1) * L.length))))
      (R.ofQ (mq (((3 * K + 1) ^ L.length) ^ L.length)) * R.ofQ (mq (F ^ g))) := by
    have e1 : ((3 * K + 1) ^ L.length) ^ L.length * W ^ ((K + 1) * L.length) =
        (W ^ (K + 1) * (3 * K + 1) ^ L.length) ^ L.length := by rw [Nat.mul_pow, ← Nat.pow_mul W]; iring
    have e2 : F ^ g * ((3 * K + 1) ^ L.length) ^ L.length = ((3 * K + 1) ^ L.length) ^ L.length * F ^ g := Nat.mul_comm _ _
    refine R.le_of_eqv_of_le (R.eqv_trans (lq_mul_eqv _ _) (R.ofQ_eqv (by rw [e1]; exact Q.eqv_refl _)))
      (R.le_of_le_of_eqv hD (R.eqv_trans (R.ofQ_eqv (by rw [e2]; exact Q.eqv_refl _)) (R.eqv_symm (lq_mul_eqv _ _))))
  have hE2 := cancel_qmul (mq_pos_num (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega)))) hE'
  -- (F)–(G) `W^ℓ ≤ F`
  have hF2 : R.Le (R.pw (R.ofQ (mq (W ^ L.length))) g) (R.pw (R.ofQ (mq F)) g) := by
    refine R.le_of_eqv_of_le (R.eqv_symm (mq_pow _ _)) (R.le_trans (mq_cast_le ?_) (R.le_of_le_of_eqv hE2 (mq_pow _ _)))
    rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right hW1 (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hgK)
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have hF1 : 1 ≤ F := by rw [← hF]; exact cprod_pos i _
  have hWF := R.le_of_pw_le (R.ofQ_le (ofInt_nonneg _)) (R.posBound_of_ge 0 (R.le_trans (R.ofQ_le (invSucc_le_one 0))
    (R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (mq_cast_le hF1)))) g' hF2
  have hs0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 3) * R.ofQ (invSucc S)) :=
    R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.ofQ_le (invSucc_nonneg S))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.pw_nonneg hs0 _) hWF) pd)
  refine R.eqv_trans ?_ (R.eqv_trans (R.pw_mul _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (mq_pow _ _))))
  refine R.pw_respects ?_ _
  have hS8 : S + 1 = 8 * E1 * W := by rw [hS, hK]; iring
  refine R.eqv_trans (R.ofQ_eqv ?_) (R.eqv_symm (R.eqv_trans (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _)) (ofQ_mulE _ _)))
  unfold Q.Eqv invSucc mq ofInt
  simp only [mul_num, mul_den]
  have h32 : 32 * E1 - 1 + 1 = 32 * E1 := by omega
  push_cast
  rw [show ((S : Int) + 1) = 8 * E1 * W by exact_mod_cast hS8, show ((32 * E1 - 1 : Nat) : Int) + 1 = 32 * E1 by omega]
  iring

end Cx

end TDLean.Constructive
