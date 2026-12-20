/-
  TDLean.Constructive.CxWeilBudget -- **W872: Landau's line constant `qLL T` is `O(T²)`**
  (move 7, stage 3, item 5, the growth estimate).

  The bound `TopB T` of `Cx.top_line_logd` (for `G′/G` on the Landau line at height `T`) is built from the budget
  constants of W657 through `Cx.qLL T`. Classically `qLL T = O(log² T)`; here a crude but sufficient form:

  * `Cx.blen_addW`, `Cx.blen_mulW`, `Cx.blen_powW`: `blen (a+b), blen (a·b) ≤ blen a + blen b`,
    `blen (aⁿ) ≤ n·blen a + 1`;
  * `Cx.LBw f` (`f S ≤ c·(S+2)`) and `Cx.QBw f` (`f S ≤ c·(S+2)²`), with the constants as data, closed under sums,
    constant multiples and (`LB·LB → QB`) products; `blen` of a `PolyB` function is `LB` (`Cx.LBw.blenP`);
  * every budget parameter in turn (`bpB`, `FL`, `bpL1`, `blen bqA0`, `blen bqC`, `bqm`, `bqL0`, `bqr`, `bqD`);
  * **`Cx.qLL_quad`**: `qLL T ≤ cQ·(T+8)²`, `cQ = (qLL_QB).c` an explicit (astronomical) natural number.

  Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilGood
import TDLean.Constructive.CxZetaLogdL
import TDLean.Constructive.CxASize

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## `blen` arithmetic -/

theorem blen_addW (a b : Nat) : blen (a + b) ≤ blen a + blen b := by
  have ha := lt_blen a
  have hb := lt_blen b
  have h1 : 1 ≤ blen a := blen_pos a
  have h2 : 1 ≤ blen b := blen_pos b
  refine blen_le_of_lt (by omega) ?_
  have e : 2 ^ (blen a + blen b) = 2 ^ blen a * 2 ^ blen b := Nat.pow_add 2 _ _
  have p1 : 2 ≤ 2 ^ blen a := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) h1)
  have p2 : 2 ≤ 2 ^ blen b := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) h2)
  rw [e]
  generalize 2 ^ blen a = x at ha p1
  generalize 2 ^ blen b = y at hb p2
  have : x + y ≤ x * y := by
    have q1 : x * 2 ≤ x * y := Nat.mul_le_mul_left x p2
    have q2 : 2 * y ≤ x * y := Nat.mul_le_mul_right y p1
    omega
  omega

theorem blen_mulW (a b : Nat) : blen (a * b) ≤ blen a + blen b := by
  refine blen_le_of_lt (by have := blen_pos a; omega) ?_
  rw [Nat.pow_add]
  have ha := lt_blen a
  have hb := lt_blen b
  calc a * b ≤ a * 2 ^ blen b := Nat.mul_le_mul_left a (Nat.le_of_lt hb)
    _ < 2 ^ blen a * 2 ^ blen b := Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (by decide))

theorem blen_powW (a n : Nat) : blen (a ^ n) ≤ n * blen a + 1 := by
  refine blen_le_of_lt (Nat.le_add_left 1 _) ?_
  calc a ^ n ≤ (2 ^ blen a) ^ n := Nat.pow_le_pow_left (Nat.le_of_lt (lt_blen a)) n
    _ = 2 ^ (n * blen a) := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ < 2 ^ (n * blen a + 1) := by
      rw [Nat.pow_succ]
      have : 0 < 2 ^ (n * blen a) := Nat.pow_pos (by decide)
      omega

/-! ## Linear and quadratic bounds -/

/-- `f S ≤ c·(S+2)`. -/
structure LBw (f : Nat → Nat) : Type where
  c : Nat
  le : ∀ S, f S ≤ c * (S + 2)

/-- `f S ≤ c·(S+2)²`. -/
structure QBw (f : Nat → Nat) : Type where
  c : Nat
  le : ∀ S, f S ≤ c * ((S + 2) * (S + 2))

theorem s2_pos (S : Nat) : 1 ≤ S + 2 := Nat.le_add_left 1 (S + 1)

def LBw.mono {f g : Nat → Nat} (P : LBw g) (h : ∀ S, f S ≤ g S) : LBw f := ⟨P.c, fun S => Nat.le_trans (h S) (P.le S)⟩

def LBw.const (k : Nat) : LBw (fun _ => k) := ⟨k, fun S => Nat.le_mul_of_pos_right k (s2_pos S)⟩

def LBw.add {f g : Nat → Nat} (P : LBw f) (Q : LBw g) : LBw (fun S => f S + g S) :=
  ⟨P.c + Q.c, fun S => by rw [Nat.add_mul]; exact Nat.add_le_add (P.le S) (Q.le S)⟩

def LBw.cmul (k : Nat) {f : Nat → Nat} (P : LBw f) : LBw (fun S => k * f S) :=
  ⟨k * P.c, fun S => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k (P.le S)⟩

/-- `blen` of a polynomially bounded function is linear. -/
def LBw.blenP {f : Nat → Nat} (P : PolyB f) : LBw (fun S => blen (f S)) :=
  ⟨blen P.c + P.e, fun S => by
    have h := blen_polyB P S
    have hl := blen_le_self (s2_pos S)
    have h1 : P.e * blen (S + 2) ≤ P.e * (S + 2) := Nat.mul_le_mul_left _ hl
    have h2 : blen P.c ≤ blen P.c * (S + 2) := Nat.le_mul_of_pos_right _ (s2_pos S)
    rw [Nat.add_mul]; omega⟩

def LBw.lin : LBw (fun S => S + 2) := ⟨1, fun S => by rw [Nat.one_mul]⟩

def QBw.mono {f g : Nat → Nat} (P : QBw g) (h : ∀ S, f S ≤ g S) : QBw f := ⟨P.c, fun S => Nat.le_trans (h S) (P.le S)⟩

def QBw.ofL {f : Nat → Nat} (P : LBw f) : QBw f :=
  ⟨P.c, fun S => Nat.le_trans (P.le S) (by rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (s2_pos S))⟩

def QBw.add {f g : Nat → Nat} (P : QBw f) (Q : QBw g) : QBw (fun S => f S + g S) :=
  ⟨P.c + Q.c, fun S => by rw [Nat.add_mul]; exact Nat.add_le_add (P.le S) (Q.le S)⟩

def QBw.cmul (k : Nat) {f : Nat → Nat} (P : QBw f) : QBw (fun S => k * f S) :=
  ⟨k * P.c, fun S => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k (P.le S)⟩

def QBw.mul {f g : Nat → Nat} (P : LBw f) (Q : LBw g) : QBw (fun S => f S * g S) :=
  ⟨P.c * Q.c, fun S => by
    refine Nat.le_trans (Nat.mul_le_mul (P.le S) (Q.le S)) (Nat.le_of_eq ?_)
    generalize S + 2 = u; iring⟩

def QBw.const (k : Nat) : QBw (fun _ => k) := QBw.ofL (LBw.const k)

/-! ## The budget parameters -/

section
variable (z : Nat)

def lb_bpB : LBw (bpB z) :=
  (LBw.cmul 5 (LBw.blenP (pb_Z z))).mono fun S => by unfold bpB bpb; omega

/-- The gap factor as a function of the box size: `FL T = fF (T+6)`. -/
abbrev fF (S : Nat) : Nat := 4 * (2 * bpB z S + 1) + 3

def lb_F : LBw (fF z) :=
  ((LBw.cmul 8 (lb_bpB z)).add (LBw.const 7)).mono fun S => by
    show 4 * (2 * bpB z S + 1) + 3 ≤ 8 * bpB z S + 7; omega

def lb_L1 : LBw (bpL1 z) := (LBw.blenP (pb_Y z)).mono fun S => by unfold bpL1; exact Nat.le_refl _

def lb_F1 : LBw (fun S => blen (fF z S + 1)) :=
  ((lb_F z).add (LBw.const 2)).mono fun S => by have := blen_le (fF z S + 1); omega

def qb_A0 : QBw (fun S => blen (bqA0 (fF z S) z S)) :=
  (((((QBw.const (blen 4 + 1 + blen (8 * (2 * z + 2) * (2 * z + 2)) + 2 + blen 32)).add
    (QBw.ofL (LBw.cmul (blen 3) (lb_bpB z)))).add (QBw.mul (lb_bpB z) (lb_F1 z))).add (QBw.mul (lb_bpB z) (lb_F1 z)))).mono
    fun S => by
      unfold bqA0
      generalize bpB z S = B
      generalize fF z S = F
      have a1 := blen_mulW (4 * 3 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) * ((F + 1) ^ B * (F + 1) ^ B)) 32
      have a2 := blen_mulW (4 * 3 ^ B * (8 * (2 * z + 2) * (2 * z + 2))) ((F + 1) ^ B * (F + 1) ^ B)
      have a3 := blen_mulW (4 * 3 ^ B) (8 * (2 * z + 2) * (2 * z + 2))
      have a4 := blen_mulW 4 (3 ^ B)
      have a5 := blen_mulW ((F + 1) ^ B) ((F + 1) ^ B)
      have p1 := blen_powW 3 B
      have p2 := blen_powW (F + 1) B
      rw [Nat.mul_comm (blen 3) B]
      omega

def lb_EL : LBw (fun S => blen (E1 ^ (80 * (bpL1 z S + 2)))) :=
  ((LBw.cmul (80 * blen E1) (lb_L1 z)).add (LBw.const (160 * blen E1 + 1))).mono fun S => by
    have h := blen_powW E1 (80 * (bpL1 z S + 2))
    have e : 80 * (bpL1 z S + 2) * blen E1 = 80 * blen E1 * bpL1 z S + 160 * blen E1 := by iring
    omega

def qb_C : QBw (fun S => blen (bqC (fF z S) z S)) :=
  ((((QBw.ofL ((((LBw.blenP pb_S1).add (LBw.blenP pb_emK)).add (LBw.const (blen 17 + blen 4 + blen 4 + blen 2))).add
    (((lb_EL z).add (lb_EL z)).add (LBw.blenP pb_S)))).add (qb_A0 z)).add (qb_A0 z))).mono fun S => by
      unfold bqC
      generalize bqA0 (fF z S) z S = A
      generalize E1 ^ (80 * (bpL1 z S + 2)) = E
      have b1 := blen_addW ((S + 1) * emK S 0 * 17 * 4 * A * E + 4 * A * E + S) 2
      have b2 := blen_addW ((S + 1) * emK S 0 * 17 * 4 * A * E + 4 * A * E) S
      have b3 := blen_addW ((S + 1) * emK S 0 * 17 * 4 * A * E) (4 * A * E)
      have m1 := blen_mulW ((S + 1) * emK S 0 * 17 * 4 * A) E
      have m2 := blen_mulW ((S + 1) * emK S 0 * 17 * 4) A
      have m3 := blen_mulW ((S + 1) * emK S 0 * 17) 4
      have m4 := blen_mulW ((S + 1) * emK S 0) 17
      have m5 := blen_mulW (S + 1) (emK S 0)
      have m6 := blen_mulW (4 * A) E
      have m7 := blen_mulW 4 A
      omega

theorem bqm_eq (F S : Nat) : bqm F z S = bpa + ((168 * eB (9 + 1) + 1) * ((8 * E1 + 7) * 16 * blen (bqC F z S) + 5) + 14) + 10 :=
  rfl

def qb_m : QBw (fun S => bqm (fF z S) z S) :=
  (((QBw.const (bpa + (168 * eB (9 + 1) + 1) * 5 + 14 + 10)).add
    (QBw.cmul ((168 * eB (9 + 1) + 1) * ((8 * E1 + 7) * 16)) (qb_C z)))).mono fun S => by
      rw [bqm_eq]
      generalize blen (bqC (fF z S) z S) = b
      generalize bpa = A
      generalize eB (9 + 1) = e
      generalize E1 = E
      exact Nat.le_of_eq (by as_aux_lemma => iring)

def qb_L0 : QBw (fun S => bqL0 (fF z S) z S) :=
  ((qb_m z).add (QBw.ofL (lb_L1 z))).mono fun S => Nat.le_refl _

theorem bqr_eq (F S : Nat) : bqr F z S = 16 * (blen (bqC F z S) + 80 * bE * bqm F z S) := rfl

def qb_r : QBw (fun S => bqr (fF z S) z S) :=
  (QBw.cmul 16 ((qb_C z).add (QBw.cmul (80 * bE) (qb_m z)))).mono fun S => Nat.le_of_eq (bqr_eq z _ _)

def qb_D : QBw (fun S => bqD (fF z S) z S) :=
  ((QBw.cmul (8 * E1 + 7) (qb_r z)).add (QBw.const 2)).mono fun S => Nat.le_refl _

end

/-- The quadratic bound of Landau's line constant, in the box size. -/
def qb_qLL : QBw (fun S => bpB (zK 7) S * (2 * (fF (zK 7) S + 1)) + 400 * (bqL0 (fF (zK 7) S) (zK 7) S + 2) +
    40 * (bqD (fF (zK 7) S) (zK 7) S + 3)) :=
  ((QBw.mul (lb_bpB (zK 7)) ((LBw.cmul 2 (lb_F (zK 7))).add (LBw.const 2))).add
    ((QBw.cmul 400 ((qb_L0 (zK 7)).add (QBw.const 2))).add (QBw.cmul 40 ((qb_D (zK 7)).add (QBw.const 3))))).mono
    fun S => by
      generalize bpB (zK 7) S = B
      generalize fF (zK 7) S = F
      have : B * (2 * (F + 1)) = B * (2 * F + 2) := by iring
      omega

theorem fF_FL (T : Nat) : FL T = fF (zK 7) (T + 6) := rfl

/-- **`qLL T ≤ cQ·(T+8)²`.** -/
theorem qLL_quad (T : Nat) : qLL T ≤ qb_qLL.c * ((T + 8) * (T + 8)) := by
  have h := qb_qLL.le (T + 6)
  unfold qLL
  rw [gpoly_length, fF_FL]
  exact h

end Cx

end TDLean.Constructive
