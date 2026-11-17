/-
  TDLean.PureReal.PNbLink308 -- **H465: the list computations of `PNbDart308` are the walk counts, with no axioms at
  all** (move 9 of `docs/rh_status.md`).

  * `NB.lat d l k`: the entry `l[k]` (default `d`), `= (l.drop k).headD d` (`NB.lat_eq`); `NB.ent X x y` for list
    matrices. `NB.ent_mulS`: `(S·X)_{xy} = Σ_{z ∈ S[x]} X_{zy}` for every `x, y`.
  * **`NB.aPair_walk`**: for a good graph, the rows of `(NB.aPair N q m).1` (the Nat list recursion behind `NB.trAL`)
    are the walk counts: entry `(x, y)` is `walkC N m x y` for `x < n`. **`NB.trAL_eq`**:
    `Z.ofNat (trAL N q m) = trNb N q n m` (the trace of the function form `NB.nbA`).
  * `NB.bpw S m a b`: the number of `B`-walks of length `m` from dart `a` to dart `b` (sum over successor choices, as
    for vertices; base `δ` on the `|S|` darts). **`NB.bPow_ent`**: `bPow S m` has these entries, and
    **`NB.trB_eq`**: `trB N m = Σ_{d < |darts|} bpw (dartS N) m d d`.

  Guards: every declaration "does not depend on any axioms".
-/
import TDLean.PureReal.PNbBridge308

set_option autoImplicit false

namespace TDLean.PureReal

namespace NB

open Ram (countN getRow)
open TDLean.Factor.Pure (add_left_cancel' add_sub_of_le')

/-! ## Indexing -/

/-- `l[k]`, default `d`. -/
def lat {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, k + 1 => lat d l k

theorem lat_eq {α : Type} (d : α) : ∀ (l : List α) (k : Nat), (l.drop k).headD d = lat d l k
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => lat_eq d l k

theorem lat_map {α β : Type} (d : α) (d' : β) (f : α → β) (hf : f d = d') :
    ∀ (l : List α) (k : Nat), lat d' (l.map f) k = f (lat d l k)
  | [], _ => hf.symm
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => lat_map d d' f hf l k

theorem len_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_map f l)

/-- The entry `X_{xy}` of a list matrix. -/
def ent (X : List (List Nat)) (x y : Nat) : Nat := lat 0 (lat [] X x) y

theorem rowN_eq (X : List (List Nat)) (x : Nat) : rowN X x = lat [] X x := lat_eq [] X x

theorem getRow_eq (N : List (List Nat)) (x : Nat) : getRow N x = lat [] N x := lat_eq [] N x

theorem nadd_lat : ∀ (p r : List Nat) (y : Nat), lat 0 (nadd p r) y = lat 0 p y + lat 0 r y
  | [], r, y => by show lat 0 r y = lat 0 [] y + lat 0 r y; cases y <;> exact (Nat.zero_add _).symm
  | _ :: _, [], y => by show _ = _ + lat 0 [] y; cases y <;> rfl
  | _ :: _, _ :: _, 0 => rfl
  | _ :: p, _ :: r, y + 1 => nadd_lat p r y

theorem vsumN_lat (h : Nat → List Nat) (y : Nat) : ∀ ks : List Nat,
    lat 0 (vsumN (ks.map h)) y = sumL (fun k => lat 0 (h k) y) ks
  | [] => by show lat 0 [] y = 0; cases y <;> rfl
  | k :: ks => by
    show lat 0 (nadd (h k) (vsumN (ks.map h))) y = _
    rw [nadd_lat, vsumN_lat h y ks]; rfl

/-- **`(S·X)_{xy} = Σ_{z ∈ S[x]} X_{zy}`.** -/
theorem ent_mulS (S X : List (List Nat)) (x y : Nat) :
    ent (mulS S X) x y = sumL (fun z => ent X z y) (getRow S x) := by
  unfold ent mulS
  rw [lat_map [] [] (fun ks => vsumN (ks.map fun k => rowN X k)) rfl S x, vsumN_lat, getRow_eq]
  exact sumL_congr fun z _ => by rw [rowN_eq]

theorem mulS_len (S X : List (List Nat)) : (mulS S X).length = S.length := len_map _ S

theorem nsub_lat : ∀ (p r : List Nat) (y : Nat), lat 0 (nsub p r) y = lat 0 p y - lat 0 r y
  | [], r, y => by show lat 0 [] y = 0 - lat 0 r y; rw [Nat.zero_sub]; cases y <;> rfl
  | _ :: _, [], y => by show _ = _ - lat 0 [] y; cases y <;> rfl
  | _ :: _, _ :: _, 0 => rfl
  | _ :: p, _ :: r, y + 1 => nsub_lat p r y

theorem nscale_lat (c : Nat) : ∀ (p : List Nat) (y : Nat), lat 0 (nscale c p) y = c * lat 0 p y
  | [], y => by show lat 0 [] y = c * lat 0 [] y; cases y <;> exact (Nat.mul_zero c).symm
  | _ :: _, 0 => rfl
  | _ :: p, y + 1 => nscale_lat c p y

theorem unitN_lat (c : Nat) : ∀ (i y : Nat), lat 0 (unitN c i) y = c * dl y i
  | 0, 0 => (Nat.mul_one c).symm
  | 0, y + 1 => by show lat 0 [] y = c * 0; rw [Nat.mul_zero]; cases y <;> rfl
  | _ + 1, 0 => (Nat.mul_zero c).symm
  | i + 1, y + 1 => unitN_lat c i y

/-! ## `List.range` -/

theorem loop_lat_hi : ∀ (n : Nat) (acc : List Nat) (d j : Nat), lat d (List.range.loop n acc) (n + j) = lat d acc j
  | 0, acc, d, j => by rw [Nat.zero_add]; rfl
  | n + 1, acc, d, j => by
    show lat d (List.range.loop n (n :: acc)) (n + 1 + j) = lat d acc j
    rw [Nat.add_assoc, Nat.add_comm 1 j, loop_lat_hi n (n :: acc) d (j + 1)]; rfl

theorem loop_lat_lo : ∀ (n : Nat) (acc : List Nat) (d x : Nat), x < n → lat d (List.range.loop n acc) x = x
  | 0, _, _, x, h => absurd h (Nat.not_lt_zero x)
  | n + 1, acc, d, x, h => by
    show lat d (List.range.loop n (n :: acc)) x = x
    cases Nat.lt_or_ge x n with
    | inl hlt => exact loop_lat_lo n (n :: acc) d x hlt
    | inr hge =>
      have e : x = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      subst e
      have := loop_lat_hi x (x :: acc) d 0
      rw [Nat.add_zero] at this; rw [this]; rfl

theorem loop_len : ∀ (n : Nat) (acc : List Nat), (List.range.loop n acc).length = n + acc.length
  | 0, acc => (Nat.zero_add _).symm
  | n + 1, acc => by
    show (List.range.loop n (n :: acc)).length = _
    rw [loop_len n (n :: acc)]; show n + (acc.length + 1) = n + 1 + acc.length; nring

theorem range_lat (d : Nat) (n x : Nat) (h : x < n) : lat d (List.range n) x = x := loop_lat_lo n [] d x h

theorem range_len (n : Nat) : (List.range n).length = n := loop_len n []

theorem lat_map_lt {α β : Type} (d : α) (d' : β) (f : α → β) :
    ∀ (l : List α) (k : Nat), k < l.length → lat d' (l.map f) k = f (lat d l k)
  | [], k, h => absurd h (Nat.not_lt_zero k)
  | _ :: _, 0, _ => rfl
  | _ :: l, k + 1, h => lat_map_lt d d' f l k (Nat.lt_of_succ_lt_succ h)

theorem lat_out {α : Type} (d : α) : ∀ (l : List α) (x : Nat), l.length ≤ x → lat d l x = d
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, x + 1, h => lat_out d l x (Nat.le_of_succ_le_succ h)

theorem rangeMap_lo (f : Nat → List Nat) {n x : Nat} (hx : x < n) : lat [] ((List.range n).map f) x = f x := by
  rw [lat_map_lt 0 [] f (List.range n) x (by rw [range_len]; exact hx), range_lat 0 n x hx]

theorem rangeMap_hi (f : Nat → List Nat) {n x : Nat} (hx : n ≤ x) : lat [] ((List.range n).map f) x = [] :=
  lat_out [] _ x (by rw [len_map, range_len]; exact hx)

/-! ## Identity, differences, traces -/

theorem ent_idN_lo {n x : Nat} (hx : x < n) (y : Nat) : ent (idN n) x y = dl y x := by
  unfold ent idN; rw [rangeMap_lo _ hx, unitN_lat, Nat.one_mul]

theorem ent_idN_hi {n x : Nat} (hx : n ≤ x) (y : Nat) : ent (idN n) x y = 0 := by
  unfold ent idN; rw [rangeMap_hi _ hx]; cases y <;> rfl

theorem idN_len (n : Nat) : (idN n).length = n := by unfold idN; rw [len_map, range_len]

theorem zipsub_lat : ∀ (L M : List (List Nat)) (x : Nat), x < L.length → x < M.length →
    lat [] ((L.zip M).map (fun r => nsub r.1 r.2)) x = nsub (lat [] L x) (lat [] M x)
  | [], _, x, h, _ => absurd h (Nat.not_lt_zero x)
  | _ :: _, [], x, _, h => absurd h (Nat.not_lt_zero x)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: L, _ :: M, x + 1, h1, h2 => zipsub_lat L M x (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem zipsub_len : ∀ (L M : List (List Nat)) (n : Nat), L.length = n → M.length = n →
    ((L.zip M).map (fun r => nsub r.1 r.2)).length = n
  | [], [], _, h, _ => h
  | [], _ :: _, _, h1, h2 => by rw [← h1] at h2; exact Nat.noConfusion h2
  | _ :: _, [], _, h1, h2 => by rw [← h2] at h1; exact Nat.noConfusion h1
  | _ :: L, _ :: M, n, h1, h2 => by
    cases n with
    | zero => exact Nat.noConfusion h1
    | succ n =>
      show ((L.zip M).map (fun r => nsub r.1 r.2)).length + 1 = n + 1
      rw [zipsub_len L M n (Nat.succ.inj h1) (Nat.succ.inj h2)]

theorem sub_cancel' (a b : Nat) : a + b - b = a := by
  have h := add_sub_of_le' (Nat.le_add_left b a)
  exact add_left_cancel' (h.trans (Nat.add_comm a b))

theorem aPair_len (N : List (List Nat)) (q : Nat) : ∀ m,
    (aPair N q m).1.length = N.length ∧ (aPair N q m).2.length = N.length
  | 0 => ⟨idN_len _, mulS_len _ _⟩
  | 1 => ⟨mulS_len _ _, zipsub_len _ _ _ (mulS_len _ _) (by rw [len_map, range_len])⟩
  | m + 2 => by
    have ih := aPair_len N q (m + 1)
    exact ⟨ih.2, zipsub_len _ _ _ (mulS_len _ _) (by rw [len_map]; exact ih.1)⟩

/-- **The Nat list recursion computes the walk counts.** -/
theorem aPair_walk {N : List (List Nat)} {q : Nat} (hG : Good N q) : ∀ m,
    (∀ x, x < N.length → ∀ y, ent (aPair N q m).1 x y = walkC N m x y) ∧
    (∀ x, x < N.length → ∀ y, ent (aPair N q m).2 x y = walkC N (m + 1) x y)
  | 0 => by
    have h1 : ∀ x, x < N.length → ∀ y, ent (mulS N (idN N.length)) x y = walkC N 1 x y := fun x hx y => by
      rw [ent_mulS]
      exact sumL_congr fun z hz => ent_idN_lo (((hG x hx).2 z hz).1) y
    exact ⟨fun x hx y => ent_idN_lo hx y, h1⟩
  | 1 => by
    have h0 := (aPair_walk hG 0).2
    refine ⟨h0, fun x hx y => ?_⟩
    have hl := aPair_len N q 1
    show lat 0 (lat [] (((mulS N (mulS N (idN N.length))).zip ((List.range N.length).map (unitN (q + 1)))).map
      fun r => nsub r.1 r.2) x) y = _
    rw [zipsub_lat _ _ x (by rw [mulS_len]; exact hx) (by rw [len_map, range_len]; exact hx), nsub_lat,
      rangeMap_lo _ hx, unitN_lat]
    have e1 : lat 0 (lat [] (mulS N (mulS N (idN N.length))) x) y = walkC N 2 x y + (q + 1) * dl y x := by
      show ent (mulS N (mulS N (idN N.length))) x y = _
      rw [ent_mulS, ← rec2 hG hx y]
      exact sumL_congr fun z hz => h0 z (((hG x hx).2 z hz).1) y
    rw [e1, sub_cancel']
  | m + 2 => by
    have ih := aPair_walk hG (m + 1)
    have hl := aPair_len N q (m + 1)
    refine ⟨ih.2, fun x hx y => ?_⟩
    show lat 0 (lat [] (((mulS N (aPair N q (m + 1)).2).zip ((aPair N q (m + 1)).1.map (nscale q))).map
      fun r => nsub r.1 r.2) x) y = _
    rw [zipsub_lat _ _ x (by rw [mulS_len]; exact hx) (by rw [len_map, hl.1]; exact hx), nsub_lat,
      lat_map_lt [] [] (nscale q) _ x (by rw [hl.1]; exact hx), nscale_lat]
    have e1 : lat 0 (lat [] (mulS N (aPair N q (m + 1)).2) x) y = walkC N (m + 3) x y + q * walkC N (m + 1) x y := by
      show ent (mulS N (aPair N q (m + 1)).2) x y = _
      rw [ent_mulS, ← rec3 hG hx m y]
      exact sumL_congr fun z hz => ih.2 z (((hG x hx).2 z hz).1) y
    have e2 : lat 0 (lat [] (aPair N q (m + 1)).1 x) y = walkC N (m + 1) x y := ih.1 x hx y
    rw [e1, e2, sub_cancel']

/-- `Σ_{t<k} f t` in `Nat`, peeling the first term. -/
def nsumF (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => f 0 + nsumF (fun t => f (t + 1)) k

theorem diagSum_eq (X : List (List Nat)) : ∀ (k i : Nat), diagSum X i k = nsumF (fun t => ent X (i + t) (i + t)) k
  | 0, _ => rfl
  | k + 1, i => by
    show ((rowN X i).drop i).headD 0 + diagSum X (i + 1) k = ent X (i + 0) (i + 0) + _
    rw [diagSum_eq X k (i + 1), lat_eq, rowN_eq]
    exact congrArg (ent X i i + ·) (nsumF_congr fun t _ => by rw [Nat.succ_add]; rfl)
where
  nsumF_congr : ∀ {k : Nat} {f g : Nat → Nat}, (∀ t, t < k → f t = g t) → nsumF f k = nsumF g k
    | 0, _, _, _ => rfl
    | k + 1, _, _, h => by
      show _ + _ = _ + _
      rw [h 0 (Nat.zero_lt_succ k), nsumF_congr fun t ht => h (t + 1) (Nat.succ_lt_succ ht)]

theorem trN_eq (X : List (List Nat)) : trN X = nsumF (fun t => ent X t t) X.length := by
  unfold trN; rw [diagSum_eq]
  exact diagSum_eq.nsumF_congr fun t _ => by rw [Nat.zero_add]

theorem nsumF_ofNat : ∀ (k : Nat) (f : Nat → Nat), Z.Eqv (Z.ofNat (nsumF f k)) (zsumF (fun t => Z.ofNat (f t)) k)
  | 0, _ => Z.eqv_refl _
  | k + 1, f => Z.eqv_trans (Z.ofNat_add _ _) (Z.add_respects (Z.eqv_refl _) (nsumF_ofNat k _))

/-- **`tr A_m` from the list recursion = the trace of `NB.nbA`.** -/
theorem trAL_eq {N : List (List Nat)} {q : Nat} (hG : Good N q) (m : Nat) :
    Z.Eqv (Z.ofNat (trAL N q m)) (trNb N q N.length m) := by
  unfold trAL trNb
  rw [trN_eq, (aPair_len N q m).1]
  refine Z.eqv_trans (nsumF_ofNat _ _) (Z.eqv_trans (zsumF_congr fun t ht => ?_) (zsumF_R _ _))
  rw [(aPair_walk hG m).1 t ht t]
  exact Z.eqv_symm (nbA_walk hG m ht t)

/-! ## Dart walks -/

/-- **The number of `B`-walks of length `m` from dart `a` to dart `b`** (successor lists `S`). -/
def bpw (S : List (List Nat)) : Nat → Nat → Nat → Nat
  | 0, a, b => match Nat.blt a S.length with
    | true => dl b a
    | false => 0
  | m + 1, a, b => sumL (fun c => bpw S m c b) (getRow S a)

theorem bPow_ent (S : List (List Nat)) : ∀ (m a b : Nat), ent (bPow S m) a b = bpw S m a b
  | 0, a, b => by
    show ent (idN S.length) a b = (match Nat.blt a S.length with | true => dl b a | false => 0)
    cases Nat.lt_or_ge a S.length with
    | inl h => rw [ent_idN_lo h, show Nat.blt a S.length = true from Nat.ble_eq_true_of_le h]
    | inr h =>
      rw [ent_idN_hi h]
      cases e : Nat.blt a S.length with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_lt_of_le h)
  | m + 1, a, b => by
    show ent (mulS S (bPow S m)) a b = _
    rw [ent_mulS]; exact sumL_congr fun c _ => bPow_ent S m c b

theorem bPow_len (S : List (List Nat)) : ∀ m, (bPow S m).length = S.length
  | 0 => idN_len _
  | _ + 1 => mulS_len _ _

/-- **`N_m = trB N m` is the number of closed `B`-walks**: `Σ_{d} bpw (dartS N) m d d`. -/
theorem trB_eq (N : List (List Nat)) (m : Nat) :
    trB N m = nsumF (fun d => bpw (dartS N) m d d) (dartS N).length := by
  unfold trB; rw [trN_eq, bPow_len]
  exact diagSum_eq.nsumF_congr fun d _ => bPow_ent _ m d d

end NB

end TDLean.PureReal
