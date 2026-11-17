/-
  TDLean.PureReal.PNbPeel308 -- **H467: the peeling recursion for closed walks, with no axioms at all**
  (move 9 of `docs/rh_status.md`; part (b) of the tail correction: closed non-backtracking walks).

  * `NB.nbe N m p c b y`: the non-backtracking continuations of length `m` from the dart `p → c` whose last dart is
    `b → y` (`m = 0`: the dart itself).
  * `NB.nbc_lastE`: `nbc m p c y = Σ_{b ∼ y} nbe m p c b y`; `NB.nbe_back`: the last step can be peeled,
    `nbe (k+1) p c b y = [y ∼ b] · Σ_{w ∼ b, w ≠ y} nbe k p c w b`.
  * For a closed walk of length `k + 1` at `x` with first dart `x → a` and last dart `b → x`: tailless iff `a ≠ b`.
    `NB.Pv N k` counts the tailless ones (`Σ_x Σ_{a∼x} Σ_{b∼x, b≠a}`), `NB.Ev N k` the others (`b = a`).
    **`NB.closed_split`**: `closedC N (k+1) = Pv N k + Ev N k`.
  * **`NB.peel`**: `Ev N (k+2) = (q − 1)·closedC N (k+1) + Ev N k` (for `q ≥ 1` and no loops): strip the first and
    last step; the inner closed walk at `a` extends back to `x ∼ a` in `q − 1` ways (tailless) or `q` ways.
  * **`NB.peelRec`**: `PeelRec1 (closedC N) (Pv' N) q`, hence **`NB.tail_vertex`**:
    `Pv' N m + (q − 1)·ts (closedC N) m = closedC N m` for every `m ≥ 1`.

  Guards: every declaration "does not depend on any axioms".
-/
import TDLean.PureReal.PNbTail308

set_option autoImplicit false

namespace TDLean.PureReal

namespace NB

open Ram (countN getRow)
open TDLean.Factor.Pure (add_left_cancel')

/-! ## Small lemmas -/

theorem beq_comm : ∀ a b : Nat, Nat.beq a b = Nat.beq b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => beq_comm a b

theorem dl_comm (a b : Nat) : dl a b = dl b a := by unfold dl; rw [beq_comm]

theorem dl_false {a b : Nat} (h : Nat.beq a b = false) : dl a b = 0 := by unfold dl; rw [h]

theorem sumL_dl (y : Nat) : ∀ l : List Nat, sumL (fun z => dl y z) l = countN y l
  | [] => rfl
  | k :: l => by show dl y k + sumL (fun z => dl y z) l = _ + countN y l; rw [sumL_dl y l]; rfl

theorem sumL_mul (c : Nat) (f : Nat → Nat) : ∀ l : List Nat, sumL (fun z => c * f z) l = c * sumL f l
  | [] => by show 0 = c * 0; nring
  | k :: l => by show c * f k + sumL (fun z => c * f z) l = c * (f k + sumL f l); rw [sumL_mul c f l]; nring

theorem sumL_mulR (c : Nat) (f : Nat → Nat) (l : List Nat) : sumL (fun z => f z * c) l = sumL f l * c := by
  rw [sumL_congr (g := fun z => c * f z) fun z _ => Nat.mul_comm _ _, sumL_mul, Nat.mul_comm]

theorem sumL_zero : ∀ l : List Nat, sumL (fun _ => 0) l = 0
  | [] => rfl
  | _ :: l => by show 0 + sumL (fun _ => 0) l = 0; rw [sumL_zero l]

theorem sumL_swap (F : Nat → Nat → Nat) (l2 : List Nat) : ∀ l1 : List Nat,
    sumL (fun a => sumL (fun b => F a b) l2) l1 = sumL (fun b => sumL (fun a => F a b) l1) l2
  | [] => (sumL_zero l2).symm
  | a :: l1 => by
    show sumL (fun b => F a b) l2 + sumL (fun a => sumL (fun b => F a b) l2) l1 = _
    rw [sumL_swap F l2 l1, ← sumL_add]; rfl

theorem countN_dropV_self (y : Nat) : ∀ l : List Nat, countN y (dropV y l) = 0
  | [] => rfl
  | k :: l => by
    show countN y (match Nat.beq y k with | true => dropV y l | false => k :: dropV y l) = 0
    cases h : Nat.beq y k with
    | true => exact countN_dropV_self y l
    | false =>
      show (match Nat.beq y k with | true => 1 | false => 0) + countN y (dropV y l) = 0
      rw [h, countN_dropV_self y l]

theorem countN_dropV_ne {y p : Nat} (hyp : Nat.beq y p = false) : ∀ l : List Nat, countN y (dropV p l) = countN y l
  | [] => rfl
  | k :: l => by
    show countN y (match Nat.beq p k with | true => dropV p l | false => k :: dropV p l) = _
    cases h : Nat.beq p k with
    | true =>
      have e : p = k := Nat.eq_of_beq_eq_true h
      subst e
      show countN y (dropV p l) = (match Nat.beq y p with | true => 1 | false => 0) + countN y l
      rw [hyp, countN_dropV_ne hyp l]; show countN y l = 0 + countN y l; nring
    | false => show _ + countN y (dropV p l) = _ + countN y l; rw [countN_dropV_ne hyp l]

theorem mem_of_countN {a : Nat} : ∀ {l : List Nat} {k : Nat}, countN a l = k + 1 → a ∈ l
  | [], _, h => Nat.noConfusion h
  | b :: l, k, h => by
    revert h
    show (match Nat.beq a b with | true => 1 | false => 0) + countN a l = k + 1 → a ∈ b :: l
    cases e : Nat.beq a b with
    | true => intro _; rw [Nat.eq_of_beq_eq_true e]; exact List.Mem.head l
    | false =>
      intro h
      rw [Nat.zero_add] at h
      exact List.Mem.tail b (mem_of_countN h)

theorem mem_of_dropV {v z : Nat} {l : List Nat} (h : z ∈ dropV v l) : z ∈ l := (mem_dropV h).1

/-- No vertex is its own neighbour. -/
def NoLoop (N : List (List Nat)) : Prop := ∀ v, v < N.length → countN v (getRow N v) = 0

/-- The decidable check of `NoLoop`. -/
def noLoopChk (N : List (List Nat)) : Bool := allR (fun v => Nat.beq (countN v (getRow N v)) 0) N.length

theorem noLoopChk_sound {N : List (List Nat)} (h : noLoopChk N = true) : NoLoop N :=
  fun v hv => Nat.eq_of_beq_eq_true (allR_sound h v hv)

theorem ne_of_adj {N : List (List Nat)} {q : Nat} (hG : Good N q) (hL : NoLoop N) {x a : Nat} (hx : x < N.length)
    (ha : a ∈ getRow N x) : Nat.beq a x = false := by
  cases e : Nat.beq a x with
  | false => rfl
  | true =>
    have e1 : a = x := Nat.eq_of_beq_eq_true e
    rw [e1] at ha
    have h1 := ((hG x hx).2 x ha).2.2
    rw [hL x hx] at h1; exact Nat.noConfusion h1

/-- `countN a N(x) = countN x N(a)`. -/
theorem count_symm {N : List (List Nat)} {q : Nat} (hG : Good N q) {x a : Nat} (hx : x < N.length)
    (ha : a < N.length) : countN a (getRow N x) = countN x (getRow N a) := by
  cases h1 : countN a (getRow N x) with
  | zero =>
    cases h2 : countN x (getRow N a) with
    | zero => rfl
    | succ k =>
      have m := mem_of_countN h2
      rw [((hG a ha).2 x m).2.1] at h1; exact Nat.noConfusion h1
  | succ k =>
    have m := mem_of_countN h1
    rw [← h1, ((hG x hx).2 a m).2.2, ((hG x hx).2 a m).2.1]

/-! ## Sums over the vertex range -/

/-- `Σ_{j<n} f j`. -/
def nsumR (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => nsumR f n + f n

theorem nsumR_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ j, j < n → f j = g j) → nsumR f n = nsumR g n
  | 0, _ => rfl
  | n + 1, h => by
    show nsumR f n + f n = nsumR g n + g n
    rw [nsumR_congr fun j hj => h j (Nat.lt_succ_of_lt hj), h n (Nat.lt_succ_self n)]

theorem nsumR_add (f g : Nat → Nat) : ∀ n, nsumR (fun j => f j + g j) n = nsumR f n + nsumR g n
  | 0 => rfl
  | n + 1 => by
    show nsumR (fun j => f j + g j) n + (f n + g n) = (nsumR f n + f n) + (nsumR g n + g n)
    rw [nsumR_add f g n]; nring

theorem nsumR_mul (c : Nat) (f : Nat → Nat) : ∀ n, nsumR (fun j => c * f j) n = c * nsumR f n
  | 0 => by show 0 = c * 0; nring
  | n + 1 => by show nsumR (fun j => c * f j) n + c * f n = c * (nsumR f n + f n); rw [nsumR_mul c f n]; nring

theorem nsumR_zero : ∀ n, nsumR (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by show nsumR (fun _ => 0) n + 0 = 0; rw [nsumR_zero n]

theorem nsumR_swap (F : Nat → Nat → Nat) (m : Nat) : ∀ n,
    nsumR (fun a => nsumR (fun b => F a b) m) n = nsumR (fun b => nsumR (fun a => F a b) n) m
  | 0 => (nsumR_zero m).symm
  | n + 1 => by
    show nsumR (fun a => nsumR (fun b => F a b) m) n + nsumR (fun b => F n b) m = _
    rw [nsumR_swap F m n, ← nsumR_add]; rfl

theorem nsumR_front (f : Nat → Nat) : ∀ n, nsumR f (n + 1) = f 0 + nsumR (fun t => f (t + 1)) n
  | 0 => by show 0 + f 0 = f 0 + 0; nring
  | n + 1 => by
    show nsumR f (n + 1) + f (n + 1) = f 0 + (nsumR (fun t => f (t + 1)) n + f (n + 1))
    rw [nsumR_front f n]; nring

theorem nsumF_R : ∀ (n : Nat) (f : Nat → Nat), nsumF f n = nsumR f n
  | 0, _ => rfl
  | n + 1, f => by show f 0 + nsumF (fun t => f (t + 1)) n = _; rw [nsumF_R n, nsumR_front]

theorem nsumR_delta (f : Nat → Nat) (k : Nat) : ∀ n, k < n →
    nsumR (fun j => (match Nat.beq j k with | true => 1 | false => 0) * f j) n = f k
  | 0, h => absurd h (Nat.not_lt_zero k)
  | n + 1, h => by
    cases Nat.lt_or_ge k n with
    | inl hlt =>
      show nsumR _ n + (match Nat.beq n k with | true => 1 | false => 0) * f n = f k
      rw [nsumR_delta f k n hlt, beq_false_of_gt hlt]; show f k + 0 * f n = f k; nring
    | inr hge =>
      have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      subst e
      show nsumR _ k + (match Nat.beq k k with | true => 1 | false => 0) * f k = f k
      rw [nsumR_congr (g := fun _ => 0) fun j hj => by
        show (match Nat.beq j k with | true => 1 | false => 0) * f j = 0
        rw [beq_false_of_lt hj]; show 0 * f j = 0; nring, nsumR_zero, beq_self]; show 0 + 1 * f k = f k; nring

/-- **The bridge in `Nat`**: `Σ_{z ∈ nb} f z = Σ_{j<n} countN j nb · f j`. -/
theorem nb_bridgeN (f : Nat → Nat) (n : Nat) : ∀ nb : List Nat, (∀ z, z ∈ nb → z < n) →
    sumL f nb = nsumR (fun j => countN j nb * f j) n
  | [], _ => by rw [nsumR_congr (g := fun _ => 0) fun j _ => by show 0 * f j = 0; nring, nsumR_zero]; rfl
  | k :: l, h => by
    have ih := nb_bridgeN f n l fun z hz => h z (List.Mem.tail k hz)
    show f k + sumL f l = _
    rw [ih, ← nsumR_delta f k n (h k (List.Mem.head l)), ← nsumR_add]
    exact nsumR_congr fun j _ => by
      show _ = ((match Nat.beq j k with | true => 1 | false => 0) + countN j l) * f j; nring

/-- **The symmetric swap**: `Σ_x Σ_{a∼x} F x a = Σ_a Σ_{x∼a} F x a`. -/
theorem sym_swap {N : List (List Nat)} {q : Nat} (hG : Good N q) (F : Nat → Nat → Nat) :
    nsumR (fun x => sumL (fun a => F x a) (getRow N x)) N.length =
      nsumR (fun a => sumL (fun x => F x a) (getRow N a)) N.length := by
  have hb : ∀ x, x < N.length → sumL (fun a => F x a) (getRow N x) =
      nsumR (fun a => countN a (getRow N x) * F x a) N.length :=
    fun x hx => nb_bridgeN _ _ _ fun z hz => ((hG x hx).2 z hz).1
  have hb' : ∀ a, a < N.length → sumL (fun x => F x a) (getRow N a) =
      nsumR (fun x => countN x (getRow N a) * F x a) N.length :=
    fun a ha => nb_bridgeN _ _ _ fun z hz => ((hG a ha).2 z hz).1
  rw [nsumR_congr hb, nsumR_congr hb', nsumR_swap]
  exact nsumR_congr fun a ha => nsumR_congr fun x hx => by rw [count_symm hG hx ha]

/-! ## Walks with a prescribed last dart -/

/-- Continuations of length `m` from the dart `p → c` whose last dart is `b → y`. -/
def nbe (N : List (List Nat)) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, p, c, b, y => dl b p * dl y c
  | m + 1, p, c, b, y => sumL (fun z => nbe N m c z b y) (dropV p (getRow N c))

/-- `nbc m p c y = Σ_{b ∼ y} nbe m p c b y` (for a real dart `p → c`). -/
theorem nbc_lastE {N : List (List Nat)} {q : Nat} (hG : Good N q) : ∀ (m p c y : Nat), c < N.length →
    countN p (getRow N c) = 1 → nbc N m p c y = sumL (fun b => nbe N m p c b y) (getRow N y)
  | 0, p, c, y, _, hp => by
    show dl y c = sumL (fun b => dl b p * dl y c) (getRow N y)
    rw [sumL_mulR, sumL_congr (g := fun b => dl p b) fun b _ => dl_comm b p, sumL_dl]
    cases e : Nat.beq y c with
    | false => rw [dl_false e]; nring
    | true => rw [Nat.eq_of_beq_eq_true e, hp]; nring
  | m + 1, p, c, y, hc, _ => by
    show sumL (fun z => nbc N m c z y) (dropV p (getRow N c)) = sumL (fun b => sumL (fun z => nbe N m c z b y)
      (dropV p (getRow N c))) (getRow N y)
    rw [← sumL_swap]
    exact sumL_congr fun z hz => by
      have hz' := mem_of_dropV hz
      exact nbc_lastE hG m c z y ((hG c hc).2 z hz').1 ((hG c hc).2 z hz').2.1

/-- **Peeling the last step**: `nbe (k+1) p c b y = [y ∼ b] · Σ_{w ∼ b, w ≠ y} nbe k p c w b`. -/
theorem nbe_back {N : List (List Nat)} {q : Nat} (hG : Good N q) : ∀ (k p c b y : Nat), c < N.length →
    countN p (getRow N c) = 1 →
      nbe N (k + 1) p c b y = countN y (getRow N b) * sumL (fun w => nbe N k p c w b) (dropV y (getRow N b))
  | 0, p, c, b, y, _, hp => by
    show sumL (fun z => dl b c * dl y z) (dropV p (getRow N c)) =
      countN y (getRow N b) * sumL (fun w => dl w p * dl b c) (dropV y (getRow N b))
    rw [sumL_mul, sumL_dl, sumL_mulR, sumL_congr (g := fun w => dl p w) fun w _ => dl_comm w p, sumL_dl]
    cases eb : Nat.beq b c with
    | false => rw [dl_false eb]; nring
    | true =>
      have e1 : b = c := Nat.eq_of_beq_eq_true eb
      subst e1
      cases ey : Nat.beq y p with
      | true =>
        have e2 : y = p := Nat.eq_of_beq_eq_true ey
        subst e2
        show dl b b * countN y (dropV y (getRow N b)) = countN y (getRow N b) * (countN y (dropV y (getRow N b)) * dl b b)
        rw [countN_dropV_self]
        show dl b b * 0 = countN y (getRow N b) * (0 * dl b b); nring
      | false =>
        rw [countN_dropV_ne ey, countN_dropV_ne (beq_false_symm ey), hp]
        show dl b b * countN y (getRow N b) = countN y (getRow N b) * (1 * dl b b); nring
  | k + 1, p, c, b, y, hc, _ => by
    show sumL (fun z => nbe N (k + 1) c z b y) (dropV p (getRow N c)) =
      countN y (getRow N b) * sumL (fun w => sumL (fun z => nbe N k c z w b) (dropV p (getRow N c)))
        (dropV y (getRow N b))
    rw [sumL_congr fun z hz => by
      have hz' := mem_of_dropV hz
      exact nbe_back hG k c z b y ((hG c hc).2 z hz').1 ((hG c hc).2 z hz').2.1, sumL_mul, sumL_swap]

/-! ## Tailless and tailed closed walks -/

/-- Closed walks of length `k + 1` that are tailless: last dart `b → x` with `b ≠ a`, `a` the first step. -/
def Pv (N : List (List Nat)) (k : Nat) : Nat :=
  nsumR (fun x => sumL (fun a => sumL (fun b => nbe N k x a b x) (dropV a (getRow N x))) (getRow N x)) N.length

/-- Closed walks of length `k + 1` whose last step reverses the first. -/
def Ev (N : List (List Nat)) (k : Nat) : Nat :=
  nsumR (fun x => sumL (fun a => nbe N k x a a x) (getRow N x)) N.length

theorem walk_closed_split {N : List (List Nat)} {q : Nat} (hG : Good N q) (k : Nat) {x : Nat} (hx : x < N.length) :
    walkC N (k + 1) x x = sumL (fun a => sumL (fun b => nbe N k x a b x) (dropV a (getRow N x))) (getRow N x) +
      sumL (fun a => nbe N k x a a x) (getRow N x) := by
  show sumL (fun a => nbc N k x a x) (getRow N x) = _
  rw [← sumL_add]
  exact sumL_congr fun a ha => by
    rw [nbc_lastE hG k x a x ((hG x hx).2 a ha).1 ((hG x hx).2 a ha).2.1,
      sumL_split a _ (getRow N x), ((hG x hx).2 a ha).2.2, Nat.one_mul]

/-- **`C_{k+1} = P_{k+1} + E_{k+1}`.** -/
theorem closed_split {N : List (List Nat)} {q : Nat} (hG : Good N q) (k : Nat) :
    closedC N (k + 1) = Pv N k + Ev N k := by
  unfold closedC Pv Ev
  rw [nsumF_R, ← nsumR_add]
  exact nsumR_congr fun x hx => walk_closed_split hG k hx

/-- The counting identity: for a list `l` of `q + 1` distinct entries,
  `Σ_{x∈l} Σ_{z∈l∖x} Σ_{w∈l∖x} R z w = (q−1)·Σ_{z,w ∈ l} R z w + Σ_{z∈l} R z z`. -/
theorem count_excl (R : Nat → Nat → Nat) (l : List Nat) (hd : ∀ v, v ∈ l → countN v l = 1) (q : Nat)
    (hq : 1 ≤ q) (hlen : l.length = q + 1) :
    sumL (fun x => sumL (fun z => sumL (fun w => R z w) (dropV x l)) (dropV x l)) l =
      (q - 1) * sumL (fun z => sumL (fun w => R z w) l) l + sumL (fun z => R z z) l := by
  have pt : ∀ x, x ∈ l → sumL (fun z => sumL (fun w => R z w) (dropV x l)) (dropV x l) +
      sumL (fun w => R x w) l + sumL (fun z => R z x) l = sumL (fun z => sumL (fun w => R z w) l) l + R x x := by
    intro x hx
    have s1 : ∀ z, sumL (fun w => R z w) l = sumL (fun w => R z w) (dropV x l) + R z x := fun z => by
      rw [sumL_split x (fun w => R z w) l, hd x hx, Nat.one_mul]
    have s2 := sumL_split x (fun z => sumL (fun w => R z w) (dropV x l)) l
    rw [hd x hx, Nat.one_mul] at s2
    rw [sumL_congr (g := fun z => sumL (fun w => R z w) (dropV x l) + R z x) fun z _ => s1 z, sumL_add, s2, s1 x]
    generalize sumL (fun z => sumL (fun w => R z w) (dropV x l)) (dropV x l) = T
    generalize sumL (fun w => R x w) (dropV x l) = U
    generalize sumL (fun z => R z x) l = C'
    show T + (U + R x x) + C' = T + U + C' + R x x; nring
  have tot := sumL_congr pt
  rw [sumL_add, sumL_add, sumL_add, sumL_const, hlen] at tot
  rw [show sumL (fun x => sumL (fun z => R z x) l) l = sumL (fun z => sumL (fun w => R z w) l) l from
    (sumL_swap (fun x z => R z x) l l).trans rfl] at tot
  generalize sumL (fun x => sumL (fun z => sumL (fun w => R z w) (dropV x l)) (dropV x l)) l = T at tot ⊢
  generalize sumL (fun z => sumL (fun w => R z w) l) l = S at tot ⊢
  generalize sumL (fun z => R z z) l = D at tot ⊢
  cases q with
  | zero => exact absurd hq (Nat.not_succ_le_zero 0)
  | succ q =>
    show T = q * S + D
    have e : S + S + T = S + S + (q * S + D) := by
      rw [show S + S + T = T + S + S by nring, tot]; nring
    exact add_left_cancel' e

/-- **The peeling recursion**: `E_{k+3} = (q−1)·C_{k+1} + E_{k+1}`. -/
theorem peel {N : List (List Nat)} {q : Nat} (hG : Good N q) (hL : NoLoop N) (hq : 1 ≤ q) (k : Nat) :
    Ev N (k + 2) = (q - 1) * closedC N (k + 1) + Ev N k := by
  have h1 : ∀ x, x < N.length → sumL (fun a => nbe N (k + 2) x a a x) (getRow N x) =
      sumL (fun a => sumL (fun z => sumL (fun w => nbe N k a z w a) (dropV x (getRow N a)))
        (dropV x (getRow N a))) (getRow N x) := by
    intro x hx
    refine sumL_congr fun a ha => ?_
    have haN := ((hG x hx).2 a ha).1
    show sumL (fun z => nbe N (k + 1) a z a x) (dropV x (getRow N a)) = _
    refine sumL_congr fun z hz => ?_
    have hz' := mem_of_dropV hz
    rw [nbe_back hG k a z a x ((hG a haN).2 z hz').1 ((hG a haN).2 z hz').2.1, ((hG x hx).2 a ha).2.1, Nat.one_mul]
  unfold Ev
  rw [nsumR_congr h1, sym_swap hG (fun x a => sumL (fun z => sumL (fun w => nbe N k a z w a)
    (dropV x (getRow N a))) (dropV x (getRow N a)))]
  have h2 : ∀ a, a < N.length → sumL (fun x => sumL (fun z => sumL (fun w => nbe N k a z w a)
      (dropV x (getRow N a))) (dropV x (getRow N a))) (getRow N a) =
      (q - 1) * walkC N (k + 1) a a + sumL (fun z => nbe N k a z z a) (getRow N a) := by
    intro a ha
    rw [count_excl (fun z w => nbe N k a z w a) (getRow N a) (fun v hv => ((hG a ha).2 v hv).2.2) q hq (hG a ha).1]
    congr 2
    show _ = sumL (fun z => nbc N k a z a) (getRow N a)
    exact sumL_congr fun z hz => (nbc_lastE hG k a z a ((hG a ha).2 z hz).1 ((hG a ha).2 z hz).2.1).symm
  rw [nsumR_congr h2, nsumR_add, nsumR_mul]
  unfold closedC; rw [nsumF_R]

theorem ev0 {N : List (List Nat)} {q : Nat} (hG : Good N q) (hL : NoLoop N) : Ev N 0 = 0 := by
  unfold Ev
  rw [nsumR_congr (g := fun _ => 0) fun x hx => ?_, nsumR_zero]
  rw [sumL_congr (g := fun _ => 0) fun a ha => ?_, sumL_zero]
  show dl a x * dl x a = 0
  rw [dl_false (ne_of_adj hG hL hx ha), dl_false (beq_false_symm (ne_of_adj hG hL hx ha))]

theorem ev1 (N : List (List Nat)) : Ev N 1 = 0 := by
  unfold Ev
  rw [nsumR_congr (g := fun _ => 0) fun x _ => ?_, nsumR_zero]
  rw [sumL_congr (g := fun _ => 0) fun a _ => ?_, sumL_zero]
  show sumL (fun z => dl a a * dl x z) (dropV x (getRow N a)) = 0
  rw [sumL_mul, sumL_dl, countN_dropV_self]; nring

/-! ## The recursion in the form of `tail_alg` -/

/-- `P` and `E` indexed by the walk length. -/
def Pv' (N : List (List Nat)) : Nat → Nat
  | 0 => 0
  | k + 1 => Pv N k

def Ev' (N : List (List Nat)) : Nat → Nat
  | 0 => 0
  | k + 1 => Ev N k

/-- The peeling recursion for lengths `≥ 1`. -/
def PeelRec1 (C P : Nat → Nat) (q : Nat) : Prop :=
  ∃ E : Nat → Nat, (∀ m, 1 ≤ m → C m = P m + E m) ∧ E 1 = 0 ∧ E 2 = 0 ∧
    ∀ m, 1 ≤ m → E (m + 2) = (q - 1) * C m + E m

theorem tail_alg1 (C P : Nat → Nat) (q : Nat) (h : PeelRec1 C P q) : ∀ m, 1 ≤ m → P m + (q - 1) * ts C m = C m := by
  obtain ⟨E, hC, h1, h2, hrec⟩ := h
  have hE : ∀ m, 1 ≤ m → E m = (q - 1) * ts C m := by
    intro m hm
    induction m using Nat.strongRecOn with
    | _ m ih =>
      match m, hm with
      | 1, _ => rw [h1]; show 0 = (q - 1) * 0; nring
      | 2, _ => rw [h2]; show 0 = (q - 1) * 0; nring
      | k + 3, _ =>
        have ih1 := ih (k + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)) (Nat.succ_le_succ (Nat.zero_le k))
        rw [hrec (k + 1) (Nat.succ_le_succ (Nat.zero_le k)), ih1]
        show (q - 1) * C (k + 1) + (q - 1) * ts C (k + 1) = (q - 1) * (C (k + 1) + ts C (k + 1))
        nring
  intro m hm
  rw [← hE m hm, ← hC m hm]

/-- **`PeelRec1` for closed walks** (vertex form of the tailless count). -/
theorem peelRec {N : List (List Nat)} {q : Nat} (hG : Good N q) (hL : NoLoop N) (hq : 1 ≤ q) :
    PeelRec1 (closedC N) (Pv' N) q := by
  refine ⟨Ev' N, fun m hm => ?_, ev0 hG hL, ev1 N, fun m hm => ?_⟩
  · cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero 0)
    | succ k => exact closed_split hG k
  · cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero 0)
    | succ k => exact peel hG hL hq k

/-- **The tail correction, vertex form**: `P_m + (q−1)·Σ_{1≤k,2k<m} C_{m−2k} = C_m` for `m ≥ 1`. -/
theorem tail_vertex {N : List (List Nat)} {q : Nat} (hG : Good N q) (hL : NoLoop N) (hq : 1 ≤ q) (m : Nat)
    (hm : 1 ≤ m) : Pv' N m + (q - 1) * ts (closedC N) m = closedC N m :=
  tail_alg1 _ _ q (peelRec hG hL hq) m hm

end NB

end TDLean.PureReal
