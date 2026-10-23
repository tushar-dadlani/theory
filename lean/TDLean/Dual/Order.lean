/-
  TDLean.Dual.Order -- **Dual boundary emergence, the order route**.

  `OGrp`: a group with a decidable total order compatible with multiplication on both sides. `p > 1`.
  * `inf_order_of_ne_one`: an ordered group is torsion-free, so phase A applies (`no_finite_orbit`).
  * **Theorem A** (`no_lub_fwd`, `no_glb_bwd`): the forward path `{pⁿ}` has **no least upper bound in `G`**
    (any upper bound `u` gives a smaller one `u·p⁻¹`), and `{p⁻ⁿ}` no greatest lower bound. A limit of either
    path is never an element of `G`: it must be a new point.
  * `Ext G` = `G∞` = `G ∪ {z, ω}` (`z` below, `ω` above everything), with order convergence `OTends`
    (eventually inside every open interval), unique limits (`otends_unique`), and the extension `eD` of
    inversion (`z ↔ ω`).
  * **Theorem B, joint emergence** (`fwd_tends_iff`, `bwd_tends_iff`, `joint_emergence`): in `G∞`,
    `pⁿ → ω` **iff** `⟨p⟩` is cofinal in `G` **iff** `p⁻ⁿ → z`. The two boundaries are reached together or
    not at all; `archimedean_iff`: for every `p > 1` exactly when `G` is Archimedean.
  * **Theorem C, forced exchange** (`anti_invol_swaps`, `ext_inv_unique`): every order-reversing involution of
    `G∞` swaps `z` and `ω`; the only one that agrees with inversion on `G` is `eD`.
  * Models: `intO` (`ℤ`, `p = 1`): both ends emerge (`int_emerges`). `lexO` (`ℤ × ℤ` lexicographic,
    `p = (0,1)`): `⟨p⟩` is bounded by `(1,0)`, so **neither** boundary of `G∞` is reached
    (`lex_no_emergence`), while by Theorem A the orbit still has no supremum in `G`: its ends are gaps inside
    `G`, not `z` and `ω`.

  Not claimed: anything about completions other than `G∞` (e.g. the Dedekind completion of `G`, where the
  lexicographic gaps would become points), or about partially ordered or non-group structures.
-/
import TDLean.Dual.Ends

namespace TDLean.Dual

/-- An **ordered group**: decidable total order, multiplication monotone on both sides. -/
structure OGrp (G : Type) extends Grp G where
  le : G → G → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  le_dec : ∀ a b, Decidable (le a b)
  mul_le_left : ∀ a b c, le a b → le (mul c a) (mul c b)
  mul_le_right : ∀ a b c, le a b → le (mul a c) (mul b c)

namespace OGrp

variable {G : Type} (o : OGrp G)

def lt (a b : G) : Prop := o.le a b ∧ ¬ o.le b a

theorem lt_irrefl (a : G) : ¬ o.lt a a := fun h => h.2 (o.le_refl a)

theorem lt_of_lt_of_le {a b c : G} (h1 : o.lt a b) (h2 : o.le b c) : o.lt a c :=
  ⟨o.le_trans _ _ _ h1.1 h2, fun h => h1.2 (o.le_trans _ _ _ h2 h)⟩

theorem lt_of_le_of_lt {a b c : G} (h1 : o.le a b) (h2 : o.lt b c) : o.lt a c :=
  ⟨o.le_trans _ _ _ h1 h2.1, fun h => h2.2 (o.le_trans _ _ _ h h1)⟩

theorem lt_trans {a b c : G} (h1 : o.lt a b) (h2 : o.lt b c) : o.lt a c := o.lt_of_lt_of_le h1 h2.1

theorem lt_of_not_le {a b : G} (h : ¬ o.le a b) : o.lt b a :=
  ⟨(o.le_total a b).resolve_left h, h⟩

theorem cancel_l (c x : G) : o.mul (o.inv c) (o.mul c x) = x := by
  rw [← o.mul_assoc, o.inv_mul, o.one_mul]

theorem cancel_r (x c : G) : o.mul (o.mul x c) (o.inv c) = x := by
  rw [o.mul_assoc, o.mul_inv, o.mul_one]

theorem le_of_mul_le_left {a b c : G} (h : o.le (o.mul c a) (o.mul c b)) : o.le a b := by
  have := o.mul_le_left _ _ (o.inv c) h; rwa [cancel_l, cancel_l] at this

theorem le_of_mul_le_right {a b c : G} (h : o.le (o.mul a c) (o.mul b c)) : o.le a b := by
  have := o.mul_le_right _ _ (o.inv c) h; rwa [cancel_r, cancel_r] at this

theorem mul_lt_left {a b : G} (c : G) (h : o.lt a b) : o.lt (o.mul c a) (o.mul c b) :=
  ⟨o.mul_le_left _ _ _ h.1, fun h' => h.2 (o.le_of_mul_le_left h')⟩

theorem mul_lt_right {a b : G} (c : G) (h : o.lt a b) : o.lt (o.mul a c) (o.mul b c) :=
  ⟨o.mul_le_right _ _ _ h.1, fun h' => h.2 (o.le_of_mul_le_right h')⟩

/-- Inversion reverses the order. -/
theorem inv_anti {a b : G} (h : o.le a b) : o.le (o.inv b) (o.inv a) := by
  have h1 := o.mul_le_left _ _ (o.inv a) h
  have h2 := o.mul_le_right _ _ (o.inv b) h1
  rw [o.inv_mul, o.one_mul, o.mul_assoc, o.mul_inv, o.mul_one] at h2
  exact h2

theorem inv_lt_anti {a b : G} (h : o.lt a b) : o.lt (o.inv b) (o.inv a) :=
  ⟨o.inv_anti h.1, fun h' => h.2 (by have := o.inv_anti h'; rwa [o.inv_inv, o.inv_inv] at this)⟩

theorem inv_lt_one {p : G} (hp : o.lt o.one p) : o.lt (o.inv p) o.one := by
  have := o.inv_lt_anti hp; rwa [o.inv_one] at this

/-! ### Powers -/

theorem npow_lt_succ {p : G} (hp : o.lt o.one p) (n : Nat) : o.lt (o.npow p n) (o.npow p (n + 1)) := by
  have := o.mul_lt_right (o.npow p n) hp
  rw [o.one_mul] at this; exact this

theorem npow_le_mono {p : G} (hp : o.lt o.one p) {m n : Nat} (h : m ≤ n) : o.le (o.npow p m) (o.npow p n) := by
  induction n with
  | zero => have : m = 0 := by omega
            subst this; exact o.le_refl _
  | succ n ih =>
    cases Nat.lt_or_ge m (n + 1) with
    | inl hl => exact o.le_trans _ _ _ (ih (by omega)) (o.npow_lt_succ hp n).1
    | inr hg => have : m = n + 1 := by omega
                subst this; exact o.le_refl _

theorem one_lt_npow {p : G} (hp : o.lt o.one p) (n : Nat) : o.lt o.one (o.npow p (n + 1)) :=
  o.lt_of_le_of_lt (o.npow_le_mono hp (Nat.zero_le n)) (o.npow_lt_succ hp n)

theorem npow_lt_one {p : G} (hp : o.lt p o.one) (n : Nat) : o.lt (o.npow p (n + 1)) o.one := by
  induction n with
  | zero => show o.lt (o.mul p o.one) o.one; rw [o.mul_one]; exact hp
  | succ n ih =>
    have := o.mul_lt_left p ih
    rw [o.mul_one] at this
    exact o.lt_trans this hp

/-- **Ordered groups are torsion-free**: `p ≠ 1` has infinite order. -/
theorem inf_order_of_ne_one {p : G} (hp : p ≠ o.one) : o.InfOrder p := fun n h => by
  cases o.le_dec p o.one with
  | isTrue hle =>
    have hlt : o.lt p o.one := ⟨hle, fun h' => hp (o.le_antisymm _ _ hle h')⟩
    have := o.npow_lt_one hlt n; rw [h] at this; exact o.lt_irrefl _ this
  | isFalse hnle =>
    have := o.one_lt_npow (o.lt_of_not_le hnle) n; rw [h] at this; exact o.lt_irrefl _ this

/-! ### Theorem A: no supremum inside `G` -/

/-- The forward path and the inverse path. -/
def fwd (p : G) (n : Nat) : G := o.npow p n
def bwd (p : G) (n : Nat) : G := o.inv (o.npow p n)

/-- An upper bound `u` of the forward path gives a strictly smaller one, `u·p⁻¹`. -/
theorem smaller_ub {p u : G} (hp : o.lt o.one p) (hu : ∀ n, o.le (o.fwd p n) u) :
    (∀ n, o.le (o.fwd p n) (o.mul u (o.inv p))) ∧ o.lt (o.mul u (o.inv p)) u := by
  refine ⟨fun n => ?_, ?_⟩
  · have h := o.mul_le_right _ _ (o.inv p) (hu (n + 1))
    unfold fwd at h ⊢
    rw [o.npow_succ', cancel_r] at h; exact h
  · have := o.mul_lt_left u (o.inv_lt_one hp); rwa [o.mul_one] at this

/-- **Theorem A**: the forward path of `p > 1` has no least upper bound in `G`. -/
theorem no_lub_fwd {p : G} (hp : o.lt o.one p) (u : G) (hu : ∀ n, o.le (o.fwd p n) u)
    (hleast : ∀ v, (∀ n, o.le (o.fwd p n) v) → o.le u v) : False := by
  obtain ⟨h1, h2⟩ := o.smaller_ub hp hu
  exact h2.2 (hleast _ h1)

/-- A lower bound `l` of the inverse path gives a strictly larger one, `p·l`. -/
theorem larger_lb {p l : G} (hp : o.lt o.one p) (hl : ∀ n, o.le l (o.bwd p n)) :
    (∀ n, o.le (o.mul p l) (o.bwd p n)) ∧ o.lt l (o.mul p l) := by
  refine ⟨fun n => ?_, ?_⟩
  · have h := o.mul_le_left _ _ p (hl (n + 1))
    unfold bwd at h ⊢
    rw [o.npow_succ', o.inv_mul_rev, ← o.mul_assoc, o.mul_inv, o.one_mul] at h; exact h
  · have := o.mul_lt_right l hp; rwa [o.one_mul] at this

/-- **Theorem A, dual**: the inverse path of `p > 1` has no greatest lower bound in `G`. -/
theorem no_glb_bwd {p : G} (hp : o.lt o.one p) (l : G) (hl : ∀ n, o.le l (o.bwd p n))
    (hgreatest : ∀ v, (∀ n, o.le v (o.bwd p n)) → o.le v l) : False := by
  obtain ⟨h1, h2⟩ := o.larger_lb hp hl
  exact h2.2 (hgreatest _ h1)

end OGrp

/-! ### `G∞` and order convergence -/

/-- **`G∞`** = `G ∪ {z, ω}`. -/
inductive Ext (G : Type) where
  | z
  | fin (g : G)
  | ω

namespace OGrp

variable {G : Type} (o : OGrp G)

def eLe : Ext G → Ext G → Prop
  | .z, _ => True
  | .fin a, .fin b => o.le a b
  | .fin _, .ω => True
  | .fin _, .z => False
  | .ω, .ω => True
  | .ω, .z => False
  | .ω, .fin _ => False

def eLt (x y : Ext G) : Prop := o.eLe x y ∧ ¬ o.eLe y x

theorem eLe_refl : ∀ x, o.eLe x x
  | .z => trivial
  | .fin a => o.le_refl a
  | .ω => trivial

theorem eLe_trans : ∀ x y w, o.eLe x y → o.eLe y w → o.eLe x w
  | .z, _, _, _, _ => trivial
  | .fin _, .fin _, .fin _, h1, h2 => o.le_trans _ _ _ h1 h2
  | .fin _, _, .ω, _, _ => trivial
  | .fin _, .z, _, h1, _ => h1.elim
  | .fin _, .ω, .fin _, _, h2 => h2.elim
  | .fin _, .ω, .z, _, h2 => h2.elim
  | .fin _, .fin _, .z, _, h2 => h2.elim
  | .ω, .ω, .ω, _, _ => trivial
  | .ω, .z, _, h1, _ => h1.elim
  | .ω, .fin _, _, h1, _ => h1.elim
  | .ω, .ω, .z, _, h2 => h2.elim
  | .ω, .ω, .fin _, _, h2 => h2.elim

theorem eLe_antisymm : ∀ x y, o.eLe x y → o.eLe y x → x = y
  | .z, .z, _, _ => rfl
  | .fin a, .fin b, h1, h2 => congrArg Ext.fin (o.le_antisymm _ _ h1 h2)
  | .ω, .ω, _, _ => rfl
  | .z, .fin _, _, h2 => h2.elim
  | .z, .ω, _, h2 => h2.elim
  | .fin _, .z, h1, _ => h1.elim
  | .fin _, .ω, _, h2 => h2.elim
  | .ω, .z, h1, _ => h1.elim
  | .ω, .fin _, h1, _ => h1.elim

def eLe_dec : ∀ x y, Decidable (o.eLe x y)
  | .z, _ => isTrue trivial
  | .fin a, .fin b => o.le_dec a b
  | .fin _, .ω => isTrue trivial
  | .fin _, .z => isFalse id
  | .ω, .ω => isTrue trivial
  | .ω, .z => isFalse id
  | .ω, .fin _ => isFalse id

theorem eLe_total : ∀ x y, o.eLe x y ∨ o.eLe y x
  | .z, _ => .inl trivial
  | .fin _, .z => .inr trivial
  | .ω, .z => .inr trivial
  | .fin _, .ω => .inl trivial
  | .ω, .ω => .inl trivial
  | .ω, .fin _ => .inr trivial
  | .fin a, .fin b => o.le_total a b

theorem eLt_trans {x y w : Ext G} (h1 : o.eLt x y) (h2 : o.eLt y w) : o.eLt x w :=
  ⟨o.eLe_trans _ _ _ h1.1 h2.1, fun h => h1.2 (o.eLe_trans _ _ _ h2.1 h)⟩

theorem eLt_irrefl (x : Ext G) : ¬ o.eLt x x := fun h => h.2 (o.eLe_refl x)

theorem z_lt_fin (g : G) : o.eLt .z (.fin g) := ⟨trivial, id⟩
theorem fin_lt_ω (g : G) : o.eLt (.fin g) .ω := ⟨trivial, id⟩
theorem z_lt_ω : o.eLt (G := G) .z .ω := ⟨trivial, id⟩

/-- **Order convergence**: eventually inside every open interval around `c`. -/
def OTends (s : Nat → Ext G) (c : Ext G) : Prop :=
  (∀ a, o.eLt a c → ∃ N, ∀ n, N ≤ n → o.eLt a (s n)) ∧ (∀ b, o.eLt c b → ∃ N, ∀ n, N ≤ n → o.eLt (s n) b)

/-- **Order limits are unique.** -/
theorem otends_unique {s : Nat → Ext G} {c c' : Ext G} (h : o.OTends s c) (h' : o.OTends s c') : c = c' := by
  have key : ∀ {c c' : Ext G}, o.OTends s c → o.OTends s c' → o.eLt c c' → False := by
    intro c c' h h' hlt
    obtain ⟨N1, h1⟩ := h'.1 c hlt
    obtain ⟨N2, h2⟩ := h.2 c' hlt
    have hm1 := h1 (N1 + N2) (by omega)
    have hm2 := h2 (N1 + N2) (by omega)
    obtain ⟨N3, h3⟩ := h.2 (s (N1 + N2)) hm1
    obtain ⟨N4, h4⟩ := h'.1 (s (N1 + N2)) hm2
    exact o.eLt_irrefl _ (o.eLt_trans (h4 (N3 + N4) (by omega)) (h3 (N3 + N4) (by omega)))
  cases o.eLe_dec c c' with
  | isTrue h1 =>
    cases o.eLe_dec c' c with
    | isTrue h2 => exact o.eLe_antisymm _ _ h1 h2
    | isFalse h2 => exact (key h h' ⟨h1, h2⟩).elim
  | isFalse h1 =>
    exact (key h' h ⟨(o.eLe_total c c').resolve_left h1, h1⟩).elim

/-! ### The extension of inversion -/

def eD : Ext G → Ext G
  | .z => .ω
  | .fin g => .fin (o.inv g)
  | .ω => .z

theorem eD_invol : ∀ x, o.eD (o.eD x) = x
  | .z => rfl
  | .fin g => congrArg Ext.fin (o.inv_inv g)
  | .ω => rfl

theorem eD_anti : ∀ x y, o.eLe x y → o.eLe (o.eD y) (o.eD x)
  | .z, .z, _ => trivial
  | .z, .fin _, _ => trivial
  | .z, .ω, _ => trivial
  | .fin _, .fin _, h => o.inv_anti h
  | .fin _, .ω, _ => trivial
  | .ω, .ω, _ => trivial
  | .fin _, .z, h => h.elim
  | .ω, .z, h => h.elim
  | .ω, .fin _, h => h.elim

theorem eD_lt_anti {x y : Ext G} (h : o.eLt x y) : o.eLt (o.eD y) (o.eD x) :=
  ⟨o.eD_anti _ _ h.1, fun h' => h.2 (by have := o.eD_anti _ _ h'; rwa [o.eD_invol, o.eD_invol] at this)⟩

/-- Inversion carries order limits to order limits. -/
theorem otends_eD {s : Nat → Ext G} {c : Ext G} (h : o.OTends s c) : o.OTends (fun n => o.eD (s n)) (o.eD c) := by
  constructor
  · intro a ha
    have hb : o.eLt c (o.eD a) := by have := o.eD_lt_anti ha; rwa [o.eD_invol] at this
    obtain ⟨N, hN⟩ := h.2 _ hb
    exact ⟨N, fun n hn => by have := o.eD_lt_anti (hN n hn); rwa [o.eD_invol] at this⟩
  · intro b hb
    have ha : o.eLt (o.eD b) c := by have := o.eD_lt_anti hb; rwa [o.eD_invol] at this
    obtain ⟨N, hN⟩ := h.1 _ ha
    exact ⟨N, fun n hn => by have := o.eD_lt_anti (hN n hn); rwa [o.eD_invol] at this⟩

/-! ### Theorem B: joint emergence -/

/-- `⟨p⟩` is **cofinal** in `G`. -/
def Cofinal (p : G) : Prop := ∀ g, ∃ n, o.lt g (o.npow p n)

/-- **Archimedean**: every `p > 1` is cofinal. -/
def Archimedean : Prop := ∀ p, o.lt o.one p → o.Cofinal p

theorem nothing_above_ω (b : Ext G) (h : o.eLt .ω b) : False := by
  cases b with
  | z => exact h.1
  | fin _ => exact h.1
  | ω => exact o.eLt_irrefl _ h

/-- **The forward path reaches `ω` iff `⟨p⟩` is cofinal.** -/
theorem fwd_tends_iff {p : G} (hp : o.lt o.one p) :
    o.OTends (fun n => .fin (o.fwd p n)) .ω ↔ o.Cofinal p := by
  constructor
  · intro h g
    obtain ⟨N, hN⟩ := h.1 (.fin g) (o.fin_lt_ω g)
    exact ⟨N, hN N (Nat.le_refl _)⟩
  · intro hc
    refine ⟨fun a ha => ?_, fun b hb => (o.nothing_above_ω b hb).elim⟩
    cases a with
    | z => exact ⟨0, fun n _ => o.z_lt_fin _⟩
    | fin g =>
      obtain ⟨N, hN⟩ := hc g
      exact ⟨N, fun n hn => o.lt_of_lt_of_le hN (o.npow_le_mono hp hn)⟩
    | ω => exact (o.eLt_irrefl _ ha).elim

/-- **The inverse path reaches `z` iff the forward path reaches `ω`** (inversion carries one to the other). -/
theorem joint_emergence (p : G) :
    o.OTends (fun n => .fin (o.bwd p n)) .z ↔ o.OTends (fun n => .fin (o.fwd p n)) .ω := by
  constructor
  · intro h
    have := o.otends_eD h
    simp only [eD, bwd, o.inv_inv] at this; exact this
  · intro h
    exact o.otends_eD h

/-- **The inverse path reaches `z` iff `⟨p⟩` is cofinal.** -/
theorem bwd_tends_iff {p : G} (hp : o.lt o.one p) :
    o.OTends (fun n => .fin (o.bwd p n)) .z ↔ o.Cofinal p :=
  (o.joint_emergence p).trans (o.fwd_tends_iff hp)

/-- **For every `p > 1`, both boundaries emerge exactly when `G` is Archimedean.** -/
theorem archimedean_iff :
    o.Archimedean ↔ ∀ p, o.lt o.one p →
      o.OTends (fun n => .fin (o.fwd p n)) .ω ∧ o.OTends (fun n => .fin (o.bwd p n)) .z := by
  constructor
  · intro h p hp
    exact ⟨(o.fwd_tends_iff hp).2 (h p hp), (o.bwd_tends_iff hp).2 (h p hp)⟩
  · intro h p hp
    exact (o.fwd_tends_iff hp).1 (h p hp).1

/-- A bound on the forward path rules out both boundaries. -/
theorem no_emergence_of_bound {p : G} (hp : o.lt o.one p) (u : G) (hu : ∀ n, o.le (o.fwd p n) u) :
    ¬ o.OTends (fun n => .fin (o.fwd p n)) .ω ∧ ¬ o.OTends (fun n => .fin (o.bwd p n)) .z := by
  have nc : ¬ o.Cofinal p := fun hc => by
    obtain ⟨n, hn⟩ := hc u
    exact hn.2 (hu n)
  exact ⟨fun h => nc ((o.fwd_tends_iff hp).1 h), fun h => nc ((o.bwd_tends_iff hp).1 h)⟩

/-! ### Theorem C: the exchange is forced -/

/-- **Every order-reversing involution of `G∞` swaps `z` and `ω`.** -/
theorem anti_invol_swaps (E : Ext G → Ext G) (hanti : ∀ x y, o.eLe x y → o.eLe (E y) (E x))
    (hinv : ∀ x, E (E x) = x) : E .z = .ω ∧ E .ω = .z := by
  constructor
  · have top : ∀ y, o.eLe y (E .z) := fun y => by
      have := hanti _ _ (show o.eLe .z (E y) from trivial); rwa [hinv] at this
    exact o.eLe_antisymm _ _ (by cases h : E .z <;> simp_all [eLe] <;> exact (top .ω)) (top .ω)
  · have bot : ∀ y, o.eLe (E .ω) y := fun y => by
      have := hanti _ _ (show o.eLe (E y) .ω from by cases E y <;> trivial); rwa [hinv] at this
    exact o.eLe_antisymm _ _ (bot .z) trivial

/-- **The extension of inversion is unique** among order-reversing involutions agreeing with it on `G`. -/
theorem ext_inv_unique (E : Ext G → Ext G) (hanti : ∀ x y, o.eLe x y → o.eLe (E y) (E x))
    (hinv : ∀ x, E (E x) = x) (hG : ∀ g, E (.fin g) = .fin (o.inv g)) : ∀ x, E x = o.eD x
  | .z => (o.anti_invol_swaps E hanti hinv).1
  | .fin g => hG g
  | .ω => (o.anti_invol_swaps E hanti hinv).2

end OGrp

/-! ### Models -/

/-- `ℤ`, additively. -/
def intO : OGrp Int where
  mul := (· + ·)
  one := 0
  inv := (- ·)
  mul_assoc := fun a b c => Int.add_assoc a b c
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv_mul := Int.add_left_neg
  mul_inv := Int.add_right_neg
  le := (· ≤ ·)
  le_refl := Int.le_refl
  le_trans := fun _ _ _ => Int.le_trans
  le_antisymm := fun _ _ => Int.le_antisymm
  le_total := Int.le_total
  le_dec := fun a b => Int.decLe a b
  mul_le_left := fun _ _ c h => Int.add_le_add_left h c
  mul_le_right := fun _ _ c h => Int.add_le_add_right h c

theorem int_npow (n : Nat) : intO.npow 1 n = n := by
  induction n with
  | zero => rfl
  | succ n ih => show 1 + intO.npow 1 n = _; rw [ih]; omega

/-- **In `ℤ`, both boundaries emerge** from `p = 1`. -/
theorem int_emerges :
    intO.OTends (fun n => .fin (intO.fwd 1 n)) .ω ∧ intO.OTends (fun n => .fin (intO.bwd 1 n)) .z := by
  have hp : intO.lt intO.one 1 := ⟨(by decide : (0 : Int) ≤ 1), (by decide : ¬ (1 : Int) ≤ 0)⟩
  have hc : intO.Cofinal 1 := fun g => ⟨g.toNat + 1, by
    rw [int_npow]
    exact ⟨by show g ≤ ((g.toNat + 1 : Nat) : Int); omega, by show ¬ ((g.toNat + 1 : Nat) : Int) ≤ g; omega⟩⟩
  exact ⟨(intO.fwd_tends_iff hp).2 hc, (intO.bwd_tends_iff hp).2 hc⟩

/-- Lexicographic order on `ℤ × ℤ`. -/
def lexLe (a b : Int × Int) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

instance (a b : Int × Int) : Decidable (lexLe a b) := instDecidableOr

/-- `ℤ × ℤ`, lexicographically ordered: a non-Archimedean ordered group. -/
def lexO : OGrp (Int × Int) where
  mul := fun a b => (a.1 + b.1, a.2 + b.2)
  one := (0, 0)
  inv := fun a => (-a.1, -a.2)
  mul_assoc := fun a b c => by simp only [Int.add_assoc]
  one_mul := fun a => by simp only [Int.zero_add]
  mul_one := fun a => by simp only [Int.add_zero]
  inv_mul := fun a => by simp only [Int.add_left_neg]
  mul_inv := fun a => by simp only [Int.add_right_neg]
  le := lexLe
  le_refl := fun a => .inr ⟨rfl, Int.le_refl _⟩
  le_trans := fun a b c h1 h2 => by
    unfold lexLe at *
    cases h1 with
    | inl h1 => cases h2 with
      | inl h2 => exact .inl (by omega)
      | inr h2 => exact .inl (by omega)
    | inr h1 => cases h2 with
      | inl h2 => exact .inl (by omega)
      | inr h2 => exact .inr ⟨by omega, by omega⟩
  le_antisymm := fun a b h1 h2 => by
    unfold lexLe at *
    cases h1 with
    | inl h1 => cases h2 with
      | inl h2 => exact (show False by omega).elim
      | inr h2 => exact (show False by omega).elim
    | inr h1 => cases h2 with
      | inl h2 => exact (show False by omega).elim
      | inr h2 => exact Prod.ext (by omega) (by omega)
  le_total := fun a b => by
    unfold lexLe
    cases Int.decLt a.1 b.1 with
    | isTrue h => exact .inl (.inl h)
    | isFalse h =>
      cases Int.decLt b.1 a.1 with
      | isTrue h' => exact .inr (.inl h')
      | isFalse h' =>
        cases Int.le_total a.2 b.2 with
        | inl h2 => exact .inl (.inr ⟨by omega, h2⟩)
        | inr h2 => exact .inr (.inr ⟨by omega, h2⟩)
  le_dec := fun a b => inferInstanceAs (Decidable (lexLe a b))
  mul_le_left := fun a b c h => by
    unfold lexLe at *
    cases h with
    | inl h => exact .inl (show c.1 + a.1 < c.1 + b.1 by omega)
    | inr h => exact .inr ⟨show c.1 + a.1 = c.1 + b.1 by omega, show c.2 + a.2 ≤ c.2 + b.2 by omega⟩
  mul_le_right := fun a b c h => by
    unfold lexLe at *
    cases h with
    | inl h => exact .inl (show a.1 + c.1 < b.1 + c.1 by omega)
    | inr h => exact .inr ⟨show a.1 + c.1 = b.1 + c.1 by omega, show a.2 + c.2 ≤ b.2 + c.2 by omega⟩

theorem lex_npow (n : Nat) : lexO.npow (0, 1) n = (0, (n : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((0 : Int) + (lexO.npow (0, 1) n).1, (1 : Int) + (lexO.npow (0, 1) n).2) = _
    rw [ih]; simp only [Int.zero_add]; congr 1; omega

/-- **In `ℤ × ℤ` lexicographic, `p = (0,1) > 1` but neither boundary of `G∞` is reached**: the orbit is
bounded by `(1, 0)`. By Theorem A it still has no supremum in `G`: its ends are gaps inside `G`. -/
theorem lex_no_emergence :
    lexO.lt lexO.one (0, 1) ∧
    ¬ lexO.OTends (fun n => .fin (lexO.fwd (0, 1) n)) .ω ∧ ¬ lexO.OTends (fun n => .fin (lexO.bwd (0, 1) n)) .z := by
  have hp : lexO.lt lexO.one (0, 1) := ⟨.inr ⟨rfl, by decide⟩, by
    intro h; cases h with
    | inl h => exact absurd h (by decide)
    | inr h => exact absurd h.2 (by decide)⟩
  refine ⟨hp, lexO.no_emergence_of_bound hp (1, 0) fun n => ?_⟩
  show lexLe (lexO.npow (0, 1) n) (1, 0)
  rw [lex_npow]; exact .inl (show (0 : Int) < 1 by decide)

end TDLean.Dual
