/-
  TDLean.PureReal.PNbDartLink308 -- **H468: tr Bᵐ counts tailless closed walks, with no axioms at all**
  (move 9 of `docs/rh_status.md`; part (a) of the tail correction: closed `B`-walks are tailless closed walks).

  The darts of `dartS N` are numbered block by block: dart number `dOff N x + p` is `x → N(x)[p]`
  (`NB.dartS_lat`). For a good graph:
  * **`NB.bpw_nbe`**: `bpw (dartS N) k (dOff x + p) (dOff b + p') = nbe N k x N(x)[p] b N(b)[p']` — `B`-walks between
    darts are non-backtracking walks with prescribed first and last dart;
  * **`NB.trB_closed`**: `trB N m = Σ_x Σ_{a∼x} nbe N m x a x a` (closed `B`-walks), and
  * **`NB.trB_Pv`**: `trB N (k+1) = Pv N k`: `N_{k+1}` is the number of closed non-backtracking walks of length `k+1`
    whose last step does not reverse the first.

  Guards: every declaration "does not depend on any axioms".
-/
import TDLean.PureReal.PNbPeel308

set_option autoImplicit false

namespace TDLean.PureReal

namespace NB

open Ram (countN getRow)
open TDLean.Factor.Pure (add_left_cancel')

/-! ## Lists -/

theorem lat_app_lo {α : Type} (d : α) : ∀ (A B : List α) (r : Nat), r < A.length → lat d (A ++ B) r = lat d A r
  | [], _, r, h => absurd h (Nat.not_lt_zero r)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, r + 1, h => lat_app_lo d A B r (Nat.lt_of_succ_lt_succ h)

theorem lat_app_hi {α : Type} (d : α) : ∀ (A B : List α) (r : Nat), lat d (A ++ B) (A.length + r) = lat d B r
  | [], B, r => by show lat d B (0 + r) = lat d B r; rw [Nat.zero_add]
  | _ :: A, B, r => by
    show lat d (_ :: (A ++ B)) (A.length + 1 + r) = lat d B r
    rw [Nat.add_right_comm]; exact lat_app_hi d A B r

theorem len_app {α : Type} : ∀ (A B : List α), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by show (A ++ B).length + 1 = A.length + 1 + B.length; rw [len_app A B, Nat.add_right_comm]

theorem lat_mem : ∀ (l : List Nat) (p : Nat), p < l.length → lat 0 l p ∈ l
  | [], p, h => absurd h (Nat.not_lt_zero p)
  | a :: l, 0, _ => List.Mem.head l
  | a :: l, p + 1, h => List.Mem.tail a (lat_mem l p (Nat.lt_of_succ_lt_succ h))

theorem dl_self (a : Nat) : dl a a = 1 := by unfold dl; rw [beq_self]

theorem dl_true {a b : Nat} (h : Nat.beq a b = true) : dl a b = 1 := by unfold dl; rw [h]

/-- Distinct entries: equal entries sit at equal positions. -/
theorem lat_inj : ∀ (l : List Nat), (∀ v, v ∈ l → countN v l = 1) → ∀ p p', p < l.length → p' < l.length →
    lat 0 l p = lat 0 l p' → p = p'
  | [], _, p, _, h, _, _ => absurd h (Nat.not_lt_zero p)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | a :: l, hd, 0, p' + 1, _, h', e => by
    have m : a ∈ l := by
      have := lat_mem l p' (Nat.lt_of_succ_lt_succ h')
      have e' : a = lat 0 l p' := e
      rw [e']; exact this
    have c := hd a (List.Mem.head l)
    revert c
    show (match Nat.beq a a with | true => 1 | false => 0) + countN a l = 1 → _
    rw [beq_self]
    intro c
    have c2 := Nat.le_of_ble_eq_true (countN_pos m)
    have : 1 + countN a l ≥ 1 + 1 := Nat.add_le_add_left c2 1
    rw [c] at this; exact absurd this (Nat.not_succ_le_self 1)
  | a :: l, hd, p + 1, 0, h, _, e => by
    have m : a ∈ l := by
      have := lat_mem l p (Nat.lt_of_succ_lt_succ h)
      have e' : lat 0 l p = a := e
      rw [← e']; exact this
    have c := hd a (List.Mem.head l)
    revert c
    show (match Nat.beq a a with | true => 1 | false => 0) + countN a l = 1 → _
    rw [beq_self]
    intro c
    have c2 := Nat.le_of_ble_eq_true (countN_pos m)
    have : 1 + countN a l ≥ 1 + 1 := Nat.add_le_add_left c2 1
    rw [c] at this; exact absurd this (Nat.not_succ_le_self 1)
  | a :: l, hd, p + 1, p' + 1, h, h', e => by
    have hd' : ∀ v, v ∈ l → countN v l = 1 := by
      intro v hv
      have c := hd v (List.Mem.tail a hv)
      have c2 := Nat.le_of_ble_eq_true (countN_pos hv)
      revert c
      show (match Nat.beq v a with | true => 1 | false => 0) + countN v l = 1 → _
      cases Nat.beq v a with
      | false => intro c; rw [Nat.zero_add] at c; exact c
      | true =>
        intro c
        have : 1 + countN v l ≥ 1 + 1 := Nat.add_le_add_left c2 1
        rw [c] at this; exact absurd this (Nat.not_succ_le_self 1)
    exact congrArg (· + 1) (lat_inj l hd' p p' (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h') e)

/-! ## The dart numbering -/

/-- `Σ_{s<t} |N(i+s)|`. -/
def offR (N : List (List Nat)) (i : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => (getRow N i).length + offR N (i + 1) t

theorem offR_back (N : List (List Nat)) : ∀ (t i : Nat), offR N i (t + 1) = offR N i t + (getRow N (i + t)).length
  | 0, i => by show (getRow N i).length + 0 = 0 + (getRow N (i + 0)).length; rw [Nat.add_zero, Nat.zero_add]; rfl
  | t + 1, i => by
    show (getRow N i).length + offR N (i + 1) (t + 1) = (getRow N i).length + offR N (i + 1) t + _
    rw [offR_back N t (i + 1), show i + 1 + t = i + (t + 1) from Nat.succ_add i t, Nat.add_assoc]

theorem dOff_offR (N : List (List Nat)) : ∀ j, dOff N j = offR N 0 j
  | 0 => rfl
  | j + 1 => by
    show dOff N j + (getRow N j).length = _
    rw [offR_back, dOff_offR N j, Nat.zero_add]

theorem dartsFrom_len (N : List (List Nat)) (i : Nat) : ∀ l, (dartsFrom N i l).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (dartsFrom_len N i l)

theorem dartsFrom_lat (N : List (List Nat)) (i : Nat) : ∀ (l : List Nat) (p : Nat), p < l.length →
    lat [] (dartsFrom N i l) p = succL (dOff N (lat 0 l p)) i (getRow N (lat 0 l p)) 0
  | [], p, h => absurd h (Nat.not_lt_zero p)
  | _ :: _, 0, _ => rfl
  | _ :: l, p + 1, h => dartsFrom_lat N i l p (Nat.lt_of_succ_lt_succ h)

theorem dartsAll_len (N : List (List Nat)) : ∀ (k i : Nat), (dartsAll N i k).length = offR N i k
  | 0, _ => rfl
  | k + 1, i => by
    show (dartsFrom N i (getRow N i) ++ dartsAll N (i + 1) k).length = _
    rw [len_app, dartsFrom_len, dartsAll_len N k (i + 1)]; rfl

theorem dartsAll_lat (N : List (List Nat)) : ∀ (k i t p : Nat), t < k → p < (getRow N (i + t)).length →
    lat [] (dartsAll N i k) (offR N i t + p) = lat [] (dartsFrom N (i + t) (getRow N (i + t))) p
  | 0, _, t, _, h, _ => absurd h (Nat.not_lt_zero t)
  | k + 1, i, 0, p, _, hp => by
    show lat [] (dartsFrom N i (getRow N i) ++ dartsAll N (i + 1) k) (0 + p) = _
    rw [Nat.zero_add, lat_app_lo _ _ _ p (by rw [dartsFrom_len]; exact hp)]; rfl
  | k + 1, i, t + 1, p, ht, hp => by
    show lat [] (dartsFrom N i (getRow N i) ++ dartsAll N (i + 1) k) ((getRow N i).length + offR N (i + 1) t + p) = _
    have e : (getRow N i).length = (dartsFrom N i (getRow N i)).length := (dartsFrom_len N i _).symm
    rw [Nat.add_assoc, e, lat_app_hi]
    have e2 : i + (t + 1) = i + 1 + t := (Nat.succ_add i t).symm
    rw [e2] at hp ⊢
    exact dartsAll_lat N k (i + 1) t p (Nat.lt_of_succ_lt_succ ht) hp

theorem dartS_len (N : List (List Nat)) : (dartS N).length = dOff N N.length := by
  unfold dartS; rw [dartsAll_len, dOff_offR]

/-- **Dart `dOff x + p` is `x → N(x)[p]`**, with successors the darts `N(x)[p] → k`, `k ≠ x`. -/
theorem dartS_lat (N : List (List Nat)) {x p : Nat} (hx : x < N.length) (hp : p < (getRow N x).length) :
    lat [] (dartS N) (dOff N x + p) =
      succL (dOff N (lat 0 (getRow N x) p)) x (getRow N (lat 0 (getRow N x) p)) 0 := by
  unfold dartS
  rw [dOff_offR, dartsAll_lat N N.length 0 x p hx (by rw [Nat.zero_add]; exact hp), Nat.zero_add]
  exact dartsFrom_lat N x _ p hp

theorem dOff_mono (N : List (List Nat)) (j : Nat) : ∀ t, dOff N j ≤ dOff N (j + t)
  | 0 => Nat.le_refl _
  | t + 1 => Nat.le_trans (dOff_mono N j t) (Nat.le_add_right _ _)

theorem dOff_block (N : List (List Nat)) {x p : Nat} (hp : p < (getRow N x).length) :
    dOff N x + p < dOff N (x + 1) := Nat.add_lt_add_left hp _

theorem block_lt {N : List (List Nat)} {b x pb : Nat} (h : b < x) (hpb : pb < (getRow N b).length) (p : Nat) :
    dOff N b + pb < dOff N x + p := by
  have e : x = b + 1 + (x - (b + 1)) := (add_sub_of_le'' h).symm
  refine Nat.lt_of_lt_of_le (dOff_block N hpb) (Nat.le_trans ?_ (Nat.le_add_right _ _))
  rw [e]; exact dOff_mono N (b + 1) _
where
  add_sub_of_le'' {a c : Nat} (h : a < c) : a + 1 + (c - (a + 1)) = c := TDLean.Factor.Pure.add_sub_of_le' h

theorem block_inj {N : List (List Nat)} {b x pb p : Nat} (hpb : pb < (getRow N b).length)
    (hp : p < (getRow N x).length) (h : dOff N b + pb = dOff N x + p) : b = x ∧ pb = p := by
  cases Nat.lt_or_ge b x with
  | inl hlt => have := block_lt hlt hpb p; rw [h] at this; exact absurd this (Nat.lt_irrefl _)
  | inr hge =>
    cases Nat.lt_or_ge x b with
    | inl hlt => have := block_lt hlt hp pb; rw [h] at this; exact absurd this (Nat.lt_irrefl _)
    | inr hge2 =>
      have e : b = x := Nat.le_antisymm hge2 hge
      subst e
      exact ⟨rfl, add_left_cancel' h⟩

/-! ## Sums over successor lists and over blocks -/

theorem succL_sum (G F : Nat → Nat) (off i : Nat) : ∀ (ks : List Nat) (p0 : Nat),
    (∀ t, t < ks.length → G (off + p0 + t) = F (lat 0 ks t)) → sumL G (succL off i ks p0) = sumL F (dropV i ks)
  | [], _, _ => rfl
  | k :: ks, p0, h => by
    have ih := succL_sum G F off i ks (p0 + 1) fun t ht => by
      rw [show off + (p0 + 1) + t = off + p0 + (t + 1) by nring]
      exact h (t + 1) (Nat.succ_lt_succ ht)
    show sumL G (match Nat.beq k i with | true => succL off i ks (p0 + 1) | false => (off + p0) :: succL off i ks (p0 + 1))
      = sumL F (match Nat.beq i k with | true => dropV i ks | false => k :: dropV i ks)
    rw [beq_comm i k]
    cases Nat.beq k i with
    | true => exact ih
    | false =>
      show G (off + p0) + sumL G (succL off i ks (p0 + 1)) = F k + sumL F (dropV i ks)
      rw [ih, show off + p0 = off + p0 + 0 from rfl, h 0 (Nat.zero_lt_succ _)]; rfl

theorem nsumF_congr' : ∀ {k : Nat} {f g : Nat → Nat}, (∀ t, t < k → f t = g t) → nsumF f k = nsumF g k
  | 0, _, _, _ => rfl
  | k + 1, _, _, h => by
    show _ + _ = _ + _
    rw [h 0 (Nat.zero_lt_succ k), nsumF_congr' fun t ht => h (t + 1) (Nat.succ_lt_succ ht)]

theorem nsumF_app : ∀ (a b : Nat) (g : Nat → Nat), nsumF g (a + b) = nsumF g a + nsumF (fun t => g (a + t)) b
  | 0, b, g => by
    show nsumF g (0 + b) = 0 + nsumF (fun t => g (0 + t)) b
    rw [Nat.zero_add, Nat.zero_add]; exact nsumF_congr' fun t _ => by rw [Nat.zero_add]
  | a + 1, b, g => by
    rw [Nat.succ_add]
    show g 0 + nsumF (fun t => g (t + 1)) (a + b) = (g 0 + nsumF (fun t => g (t + 1)) a) + _
    rw [nsumF_app a b, Nat.add_assoc]
    exact congrArg (fun z => g 0 + (nsumF (fun t => g (t + 1)) a + z))
      (nsumF_congr' fun t _ => by rw [show a + 1 + t = a + t + 1 from Nat.succ_add a t])

theorem nsumF_blocks (N : List (List Nat)) : ∀ (k i : Nat) (g : Nat → Nat),
    nsumF g (offR N i k) = nsumF (fun t => nsumF (fun p => g (offR N i t + p)) (getRow N (i + t)).length) k
  | 0, _, _ => rfl
  | k + 1, i, g => by
    show nsumF g ((getRow N i).length + offR N (i + 1) k) =
      nsumF (fun p => g (0 + p)) (getRow N (i + 0)).length + _
    rw [nsumF_app, nsumF_blocks N k (i + 1)]
    refine congr (congrArg HAdd.hAdd (nsumF_congr' fun t _ => by rw [Nat.zero_add])) (nsumF_congr' fun t _ => ?_)
    show _ = nsumF (fun p => g ((getRow N i).length + offR N (i + 1) t + p)) (getRow N (i + (t + 1))).length
    rw [show i + (t + 1) = i + 1 + t from (Nat.succ_add i t).symm]
    exact nsumF_congr' fun p _ => by rw [Nat.add_assoc]

theorem nsumF_lat (F : Nat → Nat) : ∀ l : List Nat, nsumF (fun p => F (lat 0 l p)) l.length = sumL F l
  | [] => rfl
  | a :: l => by show F a + nsumF (fun p => F (lat 0 l p)) l.length = F a + sumL F l; rw [nsumF_lat F l]

/-! ## `B`-walks are non-backtracking walks between darts -/

theorem base_dl {N : List (List Nat)} {q : Nat} (hG : Good N q) {x p b pb : Nat} (hx : x < N.length)
    (hp : p < (getRow N x).length) (hb : b < N.length) (hpb : pb < (getRow N b).length) :
    dl (dOff N b + pb) (dOff N x + p) = dl b x * dl (lat 0 (getRow N b) pb) (lat 0 (getRow N x) p) := by
  cases h : Nat.beq (dOff N b + pb) (dOff N x + p) with
  | true =>
    obtain ⟨e1, e2⟩ := block_inj hpb hp (Nat.eq_of_beq_eq_true h)
    subst e1; subst e2
    rw [dl_self, dl_self, dl_self]
  | false =>
    rw [dl_false h]
    cases hbx : Nat.beq b x with
    | false => rw [dl_false hbx]; exact (Nat.zero_mul _).symm
    | true =>
      have e1 : b = x := Nat.eq_of_beq_eq_true hbx
      subst e1
      cases hy : Nat.beq (lat 0 (getRow N b) pb) (lat 0 (getRow N b) p) with
      | false => rw [dl_false hy]; exact (Nat.mul_zero _).symm
      | true =>
        have e2 := lat_inj _ (fun v hv => ((hG b hb).2 v hv).2.2) pb p hpb hp (Nat.eq_of_beq_eq_true hy)
        subst e2
        rw [beq_self] at h; exact Bool.noConfusion h

/-- **`B`-walks between darts are non-backtracking walks with prescribed first and last dart.** -/
theorem bpw_nbe {N : List (List Nat)} {q : Nat} (hG : Good N q) : ∀ (k x p b pb : Nat), x < N.length →
    p < (getRow N x).length → b < N.length → pb < (getRow N b).length →
    bpw (dartS N) k (dOff N x + p) (dOff N b + pb) =
      nbe N k x (lat 0 (getRow N x) p) b (lat 0 (getRow N b) pb)
  | 0, x, p, b, pb, hx, hp, hb, hpb => by
    have hlt : dOff N x + p < (dartS N).length := by
      rw [dartS_len]
      refine Nat.lt_of_lt_of_le (dOff_block N hp) ?_
      have e : N.length = x + 1 + (N.length - (x + 1)) := (block_lt.add_sub_of_le'' hx).symm
      rw [e]; exact dOff_mono N (x + 1) _
    show (match Nat.blt (dOff N x + p) (dartS N).length with
      | true => dl (dOff N b + pb) (dOff N x + p) | false => 0) = _
    rw [show Nat.blt (dOff N x + p) (dartS N).length = true from Nat.ble_eq_true_of_le hlt]
    exact base_dl hG hx hp hb hpb
  | k + 1, x, p, b, pb, hx, hp, hb, hpb => by
    show sumL (fun c => bpw (dartS N) k c (dOff N b + pb)) (getRow (dartS N) (dOff N x + p)) = _
    rw [getRow_eq, dartS_lat N hx hp]
    have hj := (hG x hx).2 _ (lat_mem _ p hp)
    exact succL_sum _ _ _ _ _ 0 fun t ht => by
      rw [Nat.add_zero]; exact bpw_nbe hG k _ t b pb hj.1 ht hb hpb

/-- **`N_m` as closed `B`-walks**: `trB N m = Σ_x Σ_{a∼x} nbe N m x a x a`. -/
theorem trB_closed {N : List (List Nat)} {q : Nat} (hG : Good N q) (m : Nat) :
    trB N m = nsumR (fun x => sumL (fun a => nbe N m x a x a) (getRow N x)) N.length := by
  rw [trB_eq, show (dartS N).length = offR N 0 N.length by unfold dartS; rw [dartsAll_len], nsumF_blocks,
    nsumF_R]
  refine nsumR_congr fun x hx => ?_
  rw [Nat.zero_add, ← nsumF_lat]
  refine nsumF_congr' fun p hp => ?_
  rw [← dOff_offR]
  exact bpw_nbe hG m x p x p hx hp hx hp

/-- `Σ_{x∈l} Σ_{z∈l∖x} F z x = Σ_{z∈l} Σ_{x∈l∖z} F z x` for distinct entries. -/
theorem excl_swap (F : Nat → Nat → Nat) (l : List Nat) (hd : ∀ v, v ∈ l → countN v l = 1) :
    sumL (fun x => sumL (fun z => F z x) (dropV x l)) l = sumL (fun z => sumL (fun x => F z x) (dropV z l)) l := by
  have h1 : sumL (fun x => sumL (fun z => F z x) (dropV x l)) l + sumL (fun x => F x x) l =
      sumL (fun x => sumL (fun z => F z x) l) l := by
    rw [← sumL_add]
    exact sumL_congr fun x hx => by rw [sumL_split x (fun z => F z x) l, hd x hx, Nat.one_mul]
  have h2 : sumL (fun z => sumL (fun x => F z x) (dropV z l)) l + sumL (fun x => F x x) l =
      sumL (fun z => sumL (fun x => F z x) l) l := by
    rw [← sumL_add]
    exact sumL_congr fun z hz => by rw [sumL_split z (fun x => F z x) l, hd z hz, Nat.one_mul]
  rw [sumL_swap] at h2
  have e := h1.trans h2.symm
  rw [Nat.add_comm _ (sumL (fun x => F x x) l), Nat.add_comm _ (sumL (fun x => F x x) l)] at e
  exact add_left_cancel' e

/-- **`N_{k+1}` = tailless closed walks of length `k+1`.** -/
theorem trB_Pv {N : List (List Nat)} {q : Nat} (hG : Good N q) (k : Nat) : trB N (k + 1) = Pv N k := by
  rw [trB_closed hG]
  show nsumR (fun x => sumL (fun a => sumL (fun z => nbe N k a z x a) (dropV x (getRow N a))) (getRow N x))
    N.length = _
  rw [sym_swap hG (fun x a => sumL (fun z => nbe N k a z x a) (dropV x (getRow N a)))]
  unfold Pv
  exact nsumR_congr fun a ha => excl_swap (fun z x => nbe N k a z x a) (getRow N a)
    (fun v hv => ((hG a ha).2 v hv).2.2)

end NB

end TDLean.PureReal
