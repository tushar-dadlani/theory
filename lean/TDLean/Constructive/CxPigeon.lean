/-
  TDLean.Constructive.CxPigeon -- **choosing a height away from finitely many roots**.

  * `l.length ≤ B ⇒ ∃ i ≤ B, i ∉ l` (`Cx.exists_not_mem`), by a filter that drops `B`.
  * `Π_{zs}(x − a) = Π_{zs.filter f} · Π_{zs.filter ¬f}` (`Cx.prodLin_filter`).
  * Rounding: for `r = ⌊q + ½⌋` and any integer `i ≠ r`, `|q − i| ≥ ½` (`Cx.qround_far`).
  * **`Cx.height_pigeon`**: for `|L| ≤ B` points there is `i ≤ B` with
    `|Im a − (y₀ + i/(S+1))| ≥ 1/(2(S+1)) − 1/(N+1)` for every `a ∈ L`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPolyLowAsm
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem filter_len_le {α : Type} (p : α → Bool) : ∀ l : List α, (l.filter p).length ≤ l.length
  | [] => Nat.le_refl _
  | a :: t => by
    unfold List.filter
    cases p a
    · exact Nat.le_succ_of_le (filter_len_le p t)
    · exact Nat.succ_le_succ (filter_len_le p t)

theorem filter_len_lt {α : Type} (p : α → Bool) : ∀ (l : List α) (x : α), x ∈ l → p x = false →
    (l.filter p).length < l.length
  | [], _, h, _ => absurd h List.not_mem_nil
  | a :: t, x, h, hx => by
    rcases List.mem_cons.mp h with e | e
    · subst e; unfold List.filter; rw [hx]; exact Nat.lt_succ_of_le (filter_len_le p t)
    · unfold List.filter
      cases p a
      · exact Nat.lt_succ_of_lt (filter_len_lt p t x e hx)
      · exact Nat.succ_lt_succ (filter_len_lt p t x e hx)

theorem mem_filter_of {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α}, x ∈ l → p x = true → x ∈ l.filter p
  | [], _, h, _ => absurd h List.not_mem_nil
  | a :: t, x, h, hx => by
    unfold List.filter
    rcases List.mem_cons.mp h with e | e
    · subst e; rw [hx]; exact List.mem_cons_self
    · cases p a
      · exact mem_filter_of e hx
      · exact List.mem_cons_of_mem _ (mem_filter_of e hx)

theorem mem_of_mem_filter {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α}, x ∈ l.filter p → x ∈ l ∧ p x = true
  | [], _, h => absurd h List.not_mem_nil
  | a :: t, x, h => by
    unfold List.filter at h
    cases hpa : p a
    · rw [hpa] at h; exact ⟨List.mem_cons_of_mem _ (mem_of_mem_filter h).1, (mem_of_mem_filter h).2⟩
    · rw [hpa] at h
      rcases List.mem_cons.mp h with e | e
      · subst e; exact ⟨List.mem_cons_self, hpa⟩
      · exact ⟨List.mem_cons_of_mem _ (mem_of_mem_filter e).1, (mem_of_mem_filter e).2⟩

/-- **Pigeonhole**: a list of at most `B` naturals misses some `i ≤ B`. -/
theorem exists_not_mem : ∀ (B : Nat) (l : List Nat), l.length ≤ B → ∃ i, i ≤ B ∧ i ∉ l
  | 0, l, h => ⟨0, Nat.le_refl _, fun hm => by
      cases l with
      | nil => exact List.not_mem_nil hm
      | cons a t => exact absurd h (by simp)⟩
  | B + 1, l, h => by
    by_cases hB : B + 1 ∈ l
    · have hlt := filter_len_lt (fun j => !(decide (j = B + 1))) l (B + 1) hB (by simp)
      obtain ⟨i, hi, hni⟩ := exists_not_mem B (l.filter (fun j => !(decide (j = B + 1)))) (by omega)
      exact ⟨i, Nat.le_succ_of_le hi, fun hm => hni (mem_filter_of hm (by simp; omega))⟩
    · exact ⟨B + 1, Nat.le_refl _, hB⟩

theorem prodLin_filter (f : Cx → Bool) (x : Cx) : ∀ zs : List Cx,
    Eqv (prodLin zs x) (prodLin (zs.filter f) x * prodLin (zs.filter (fun a => !f a)) x)
  | [] => eqv_symm (mul_one_eqv _)
  | a :: zs => by
    have ih := prodLin_filter f x zs
    unfold List.filter
    cases f a
    · exact eqv_trans (mul_respects (eqv_refl _) ih) (jl1 x a _ _)
    · exact eqv_trans (mul_respects (eqv_refl _) ih) (jl2 x a _ _)

/-- `⌊q + ½⌋`. -/
def qround (q : Q) : Int := (2 * q.num + (q.den : Int)) / (2 * (q.den : Int))

theorem qround_far (q : Q) (i : Int) (h : i ≠ qround q) :
    R.Le (R.ofQ (invSucc 1)) (R.abs (R.ofQ q + -R.ofQ (ofInt i))) := by
  have hd : (0 : Int) < q.den := Int.ofNat_lt.mpr q.den_pos
  have hD : (0 : Int) < 2 * (q.den : Int) := by omega
  have e1 := Int.ediv_mul_le (2 * q.num + (q.den : Int)) (b := 2 * (q.den : Int)) (by omega)
  have e2 := Int.lt_ediv_add_one_mul_self (2 * q.num + (q.den : Int)) hD
  have hr : qround q = (2 * q.num + (q.den : Int)) / (2 * (q.den : Int)) := rfl
  generalize qround q = r at h hr
  rw [← hr] at e1 e2
  rcases Int.lt_or_gt_of_ne h with hi | hi
  · -- `i ≤ r − 1`: `q − i ≥ ½`
    have hm := Int.mul_le_mul_of_nonneg_left (show i ≤ r - 1 by omega) (Int.le_of_lt hd)
    have hq : Q.Le (invSucc 1) (q + -ofInt i) := by
      unfold Q.Le invSucc ofInt
      simp only [add_num, add_den, neg_num, neg_den]
      push_cast
      have : r * (2 * (q.den : Int)) = 2 * ((q.den : Int) * r) := by iring
      have : (r + 1) * (2 * (q.den : Int)) = 2 * ((q.den : Int) * r) + 2 * q.den := by iring
      have : (q.den : Int) * (r - 1) = (q.den : Int) * r - q.den := by iring
      rw [show (1 : Int) * ((q.den : Int) * 1) = q.den by iring,
        show (q.num * 1 + -i * (q.den : Int)) * 2 = 2 * q.num - 2 * ((q.den : Int) * i) by iring]
      generalize (q.den : Int) * r = A at *
      generalize (q.den : Int) * i = Bi at *
      omega
    exact R.le_trans (R.le_of_le_of_eqv (R.ofQ_le hq) (RE.eqv [] (e1 := .const (q + -ofInt i))
      (e2 := .add (.const q) (.neg (.const (ofInt i)))) fun _ => Q.eqv_refl _)) (R.le_abs_self' _)
  · -- `i ≥ r + 1`: `i − q ≥ ½`
    have hm := Int.mul_le_mul_of_nonneg_left (show r + 1 ≤ i by omega) (Int.le_of_lt hd)
    have hq : Q.Le (invSucc 1) (ofInt i + -q) := by
      unfold Q.Le invSucc ofInt
      simp only [add_num, add_den, neg_num, neg_den]
      push_cast
      have : (r + 1) * (2 * (q.den : Int)) = 2 * ((q.den : Int) * r) + 2 * q.den := by iring
      have : (q.den : Int) * (r + 1) = (q.den : Int) * r + q.den := by iring
      rw [show (1 : Int) * (1 * (q.den : Int)) = q.den by iring,
        show (i * (q.den : Int) + -q.num * 1) * 2 = 2 * ((q.den : Int) * i) - 2 * q.num by iring]
      have : r * (2 * (q.den : Int)) = 2 * ((q.den : Int) * r) := by iring
      generalize (q.den : Int) * r = A at *
      generalize (q.den : Int) * i = Bi at *
      omega
    exact R.le_trans (R.le_of_le_of_eqv (R.ofQ_le hq) (RE.eqv [] (e1 := .const (ofInt i + -q))
      (e2 := .neg (.add (.const q) (.neg (.const (ofInt i))))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
      (R.neg_le_abs _)

theorem abs_seq_le (x : R) (N : Nat) : R.Le (R.abs (R.ofQ (x.seq N) + -x)) (R.ofQ (invSucc N)) :=
  R.abs_le_of_both
    (R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg (R.lower_seq x N)) (RE.eqv [x]
      (e1 := .add (.var 0) (.neg (.add (.const (x.seq N)) (.neg (.const (invSucc N))))))
      (e2 := .add (.const (invSucc N)) (.neg (.add (.const (x.seq N)) (.neg (.var 0))))) fun v => by qringc)))
    (R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg (R.upper_seq x N)) (RE.eqv [x]
      (e1 := .add (.add (.const (x.seq N)) (.const (invSucc N))) (.neg (.var 0)))
      (e2 := .add (.const (invSucc N)) (.neg (.neg (.add (.const (x.seq N)) (.neg (.var 0)))))) fun v => by qringc)))

/-- **Choosing a height**: at most `B` points leave some `y_i = y₀ + i/(S+1)`, `i ≤ B`, at distance
  `≥ 1/(2(S+1)) − 1/(N+1)` from all their imaginary parts. -/
theorem height_pigeon {B S N : Nat} (y0 : Q) (L : List Cx) (hL : L.length ≤ B) :
    ∃ i, i ≤ B ∧ ∀ a, a ∈ L → R.Le (R.ofQ (invSucc 1 * invSucc S) + -R.ofQ (invSucc N))
      (R.abs (a.im + -R.ofQ (y0 + mq i * invSucc S))) := by
  obtain ⟨i, hi, hni⟩ := exists_not_mem B (L.map (fun a => (qround ((a.im.seq N + -y0) * mq (S + 1))).toNat))
    (by rw [List.length_map]; exact hL)
  refine ⟨i, hi, fun a ha => ?_⟩
  have hne : (i : Int) ≠ qround ((a.im.seq N + -y0) * mq (S + 1)) := by
    intro e; apply hni
    have : (qround ((a.im.seq N + -y0) * mq (S + 1))).toNat = i := by omega
    rw [← this]; exact List.mem_map_of_mem ha
  have hf := qround_far _ _ hne
  have hsc : R.Le (R.ofQ (invSucc 1) * R.ofQ (invSucc S)) (R.abs (R.ofQ (a.im.seq N) + -R.ofQ (y0 + mq i * invSucc S))) := by
    refine R.le_trans (R.mul_le_mul_nonneg hf (R.ofQ_le (invSucc_nonneg S))) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg S)))))
      (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_respects ?_))
    exact RE.eqv [] (e1 := .mul (.add (.const ((a.im.seq N + -y0) * mq (S + 1))) (.neg (.const (ofInt (i : Int)))))
      (.const (invSucc S))) (e2 := .add (.const (a.im.seq N)) (.neg (.const (y0 + mq i * invSucc S)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
          invSucc]; push_cast; iring
  have ht : R.Le (R.abs (R.ofQ (a.im.seq N) + -R.ofQ (y0 + mq i * invSucc S)))
      (R.ofQ (invSucc N) + R.abs (a.im + -R.ofQ (y0 + mq i * invSucc S))) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [a.im] (e1 := .add (.const (a.im.seq N)) (.neg (.const (y0 + mq i * invSucc S))))
      (e2 := .add (.add (.const (a.im.seq N)) (.neg (.var 0))) (.add (.var 0) (.neg (.const (y0 + mq i * invSucc S)))))
      fun v => by qringc)) (R.le_trans (R.abs_add_le _ _) (R.add_le_add (abs_seq_le _ N) (R.le_refl _)))
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans hsc ht)) ?_)
  exact RE.eqv [R.abs (a.im + -R.ofQ (y0 + mq i * invSucc S))]
    (e1 := .add (.add (.const (invSucc N)) (.var 0)) (.neg (.mul (.const (invSucc 1)) (.const (invSucc S)))))
    (e2 := .add (.var 0) (.neg (.add (.const (invSucc 1 * invSucc S)) (.neg (.const (invSucc N)))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

end Cx

end TDLean.Constructive
