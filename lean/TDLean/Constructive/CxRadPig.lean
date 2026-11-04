/-
  TDLean.Constructive.CxRadPig -- **a Poisson circle away from the roots** (W729, sharp Turing sides, part 12: the `ζ`
  instance, step 2).

  `Cx.pj_side` needs every root of the model either inside the circle `|a| ≤ q R₁` or outside `|a| ≥ R₁/q`, `q < 1`.
  The radius is chosen by pigeonhole on a grid `R₁ = r/K`, without square roots of reals:
  * `v(a) = isqrt ⌊M q_a⌋` for a rational approximation `q_a` of `|a|²`, `M = K²` (`Cx.vQ`, `Cx.isqrt` of
    `CxReal`): `M q_a < (v + 1)²` always and `v² ≤ M q_a` once `v ≥ 1` (`Cx.vQ_up`, `Cx.vQ_lo`);
  * **`|a|² ≤ w²/M + 1/(N+1)`** for `v + 1 ≤ w`, **`w²/M − 1/(N+1) ≤ |a|²`** for `w ≤ v`, `w ≥ 1` (`Cx.ns_le_vQ`,
    `Cx.ns_ge_vQ`);
  * **pigeonhole** (`Cx.rad_pig`): for at most `n` roots there is `i ≤ 2n` with `v(a) ≠ c₀ + i` and `v(a) + 1 ≠ c₀ + i`
    for every root, from the list of the `2n` values `v(a) − c₀`, `v(a) + 1 − c₀`; so each root has
    `v(a) + 2 ≤ r` or `r + 1 ≤ v(a)` at `r = c₀ + i` (`Cx.rad_split`): **`|a| ≤ (r − 1)/K` or `|a| ≥ (r + 1)/K`**, up
    to `1/(N+1)` in `|a|²` (`Cx.inR_le`, `Cx.inR_ge`);
  * the three classes for `Cx.pj_side`: inner (inside and `|a|² ≲ τ`, `Cx.fIn`), outer (inside, not inner), far
    (outside), with **`Π_L = Π_{inner} · Π_{outer ++ far}`** (`Cx.rcl_prod`) and the membership facts
    (`Cx.mem_rLi`, `Cx.mem_rLo`, `Cx.mem_rLf`, `Cx.mem_blI`, `Cx.mem_invL`);
  * the factors at the samples `u = R₁ω^j`: `|u ā/R₁²|² = |a|²/R₁²` and `|u/a|² = R₁²/|a|²` (`Cx.blI_samp`,
    `Cx.invL_samp`), so both are `≤ q²` with `q = 1 − O(1/r)`.
  Pitfall: `exact_mod_cast` and `simpa` pull in `Classical.choice`; cast with `Int.ofNat_lt.mpr`/`Int.ofNat_le.mpr`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPigeon
import TDLean.Constructive.Real
import TDLean.Constructive.CxPolyLine
import TDLean.Constructive.CxBlaschkeLow

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `isqrt ⌊M q⌋` (`0` for `q < 0`). -/
def vQ (M : Nat) (q : Q) : Nat := isqrt (q.num.toNat * M / q.den)

theorem isqrt_zero : isqrt 0 = 0 := isqrt_eq_of (by decide) (by decide)

/-- `M q < (v + 1)²`. -/
theorem vQ_up (M : Nat) (q : Q) : q.num * (M : Int) < ((vQ M q + 1) * (vQ M q + 1) : Nat) * (q.den : Int) := by
  have hd := q.den_pos
  rcases Int.lt_or_le q.num 0 with hn | hn
  · have e : q.num.toNat = 0 := Int.toNat_of_nonpos (Int.le_of_lt hn)
    have hv : vQ M q = 0 := by unfold vQ; rw [e, Nat.zero_mul, Nat.zero_div]; exact isqrt_zero
    rw [hv]
    have h1 : q.num * (M : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hn) (Int.natCast_nonneg _)
    have h2 : (0 : Int) < ((0 + 1) * (0 + 1) : Nat) * (q.den : Int) := by
      have : (0 : Int) < (q.den : Int) := Int.ofNat_lt.mpr hd
      rw [show ((0 + 1) * (0 + 1) : Nat) = 1 from rfl, Int.natCast_one, Int.one_mul]; exact this
    exact Int.lt_of_le_of_lt h1 h2
  · have e : ((q.num.toNat : Nat) : Int) = q.num := Int.toNat_of_nonneg hn
    generalize hA : q.num.toNat * M = A
    have hdm := Nat.div_add_mod A q.den
    have hml := Nat.mod_lt A hd
    have hs := (isqrt_spec (A / q.den)).2
    have hv : vQ M q = isqrt (A / q.den) := by unfold vQ; rw [hA]
    rw [hv]
    generalize isqrt (A / q.den) = v at hs ⊢
    generalize A / q.den = n at hdm hs
    have k1 : A < q.den * (n + 1) := by rw [Nat.mul_succ]; omega
    have k2 : q.den * (n + 1) ≤ q.den * ((v + 1) * (v + 1)) := Nat.mul_le_mul_left _ hs
    have k3 : A < (v + 1) * (v + 1) * q.den := by rw [Nat.mul_comm ((v + 1) * (v + 1))]; exact Nat.lt_of_lt_of_le k1 k2
    have k4 : ((A : Nat) : Int) < (((v + 1) * (v + 1) * q.den : Nat) : Int) := Int.ofNat_lt.mpr k3
    rw [← hA] at k4
    push_cast at k4 ⊢
    rw [e] at k4
    exact k4

/-- `v² ≤ M q` once `v ≥ 1`. -/
theorem vQ_lo {M : Nat} {q : Q} (h : 1 ≤ vQ M q) : ((vQ M q * vQ M q : Nat) : Int) * (q.den : Int) ≤ q.num * (M : Int) := by
  rcases Int.lt_or_le q.num 0 with hn | hn
  · have e : q.num.toNat = 0 := Int.toNat_of_nonpos (Int.le_of_lt hn)
    have hv : vQ M q = 0 := by unfold vQ; rw [e, Nat.zero_mul, Nat.zero_div]; exact isqrt_zero
    omega
  · have e : ((q.num.toNat : Nat) : Int) = q.num := Int.toNat_of_nonneg hn
    generalize hA : q.num.toNat * M = A
    have hdm := Nat.div_add_mod A q.den
    have hs := (isqrt_spec (A / q.den)).1
    have hv : vQ M q = isqrt (A / q.den) := by unfold vQ; rw [hA]
    rw [hv]
    generalize isqrt (A / q.den) = v at hs ⊢
    generalize A / q.den = n at hdm hs
    have k1 : q.den * n ≤ A := by omega
    have k2 : v * v * q.den ≤ A := Nat.le_trans (by rw [Nat.mul_comm (v * v)]; exact Nat.mul_le_mul_left _ hs) k1
    have k4 : (((v * v * q.den : Nat)) : Int) ≤ ((A : Nat) : Int) := Int.ofNat_le.mpr k2
    rw [← hA] at k4
    push_cast at k4 ⊢
    rw [e] at k4
    exact k4

/-- `|a|² ≤ w²/M + 1/(N+1)` when `v(a) + 1 ≤ w`. -/
theorem ns_le_vQ {M N w : Nat} (hM : 1 ≤ M) {a : Cx} (hw : vQ M ((normSq a).seq N) + 1 ≤ w) :
    R.Le (normSq a) (R.ofQ (mq (w * w) * invSucc (M - 1)) + R.ofQ (invSucc N)) := by
  refine R.le_trans (R.upper_seq _ N) (R.add_le_add (R.ofQ_le ?_) (R.le_refl _))
  have hu := vQ_up M ((normSq a).seq N)
  generalize (normSq a).seq N = q at hu hw
  generalize vQ M q = v at hu hw
  have hww : (v + 1) * (v + 1) ≤ w * w := Nat.mul_le_mul hw hw
  have h2 : (((v + 1) * (v + 1) : Nat) : Int) * (q.den : Int) ≤ ((w * w : Nat) : Int) * (q.den : Int) :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hww) (Int.natCast_nonneg _)
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]
  rw [Nat.sub_add_cancel hM]
  push_cast at h2 hu ⊢
  have := Int.le_of_lt (Int.lt_of_lt_of_le hu h2)
  rw [Int.one_mul, Int.mul_one]; exact this

/-- `w²/M − 1/(N+1) ≤ |a|²` when `1 ≤ w ≤ v(a)`. -/
theorem ns_ge_vQ {M N w : Nat} (hM : 1 ≤ M) {a : Cx} (hw1 : 1 ≤ w) (hw : w ≤ vQ M ((normSq a).seq N)) :
    R.Le (R.ofQ (mq (w * w) * invSucc (M - 1)) + -R.ofQ (invSucc N)) (normSq a) := by
  refine R.le_trans (R.add_le_add (R.ofQ_le ?_) (R.le_refl _)) (R.lower_seq _ N)
  have hl := vQ_lo (M := M) (q := (normSq a).seq N) (Nat.le_trans hw1 hw)
  generalize (normSq a).seq N = q at hl hw
  generalize vQ M q = v at hl hw
  have hww : w * w ≤ v * v := Nat.mul_le_mul hw hw
  have h2 : ((w * w : Nat) : Int) * (q.den : Int) ≤ ((v * v : Nat) : Int) * (q.den : Int) :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hww) (Int.natCast_nonneg _)
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]
  rw [Nat.sub_add_cancel hM]
  push_cast at h2 hl ⊢
  have := Int.le_trans h2 hl
  rw [Int.one_mul, Int.mul_one]; exact this

/-- **Pigeonhole for the radius**: at most `n` roots leave some `r = c₀ + i`, `i ≤ 2n`, with `v(a) ≠ r` and
  `v(a) + 1 ≠ r` for all of them. -/
theorem rad_pig (M N c0 : Nat) {n : Nat} (L : List Cx) (hL : L.length ≤ n) :
    ∃ i, i ≤ 2 * n ∧ ∀ a, a ∈ L → vQ M ((normSq a).seq N) ≠ c0 + i ∧ vQ M ((normSq a).seq N) + 1 ≠ c0 + i := by
  obtain ⟨i, hi, hni⟩ := exists_not_mem (2 * n)
    (L.map (fun a => vQ M ((normSq a).seq N) - c0) ++ L.map (fun a => vQ M ((normSq a).seq N) + 1 - c0))
    (by rw [List.length_append, List.length_map, List.length_map]; omega)
  refine ⟨i, hi, fun a ha => ⟨fun e => hni (List.mem_append_left _ ?_), fun e => hni (List.mem_append_right _ ?_)⟩⟩
  · have : vQ M ((normSq a).seq N) - c0 = i := by omega
    rw [← this]; exact List.mem_map_of_mem ha
  · have : vQ M ((normSq a).seq N) + 1 - c0 = i := by omega
    rw [← this]; exact List.mem_map_of_mem ha

/-- The inside test `v(a) + 2 ≤ r`. -/
def inR (M N r : Nat) (a : Cx) : Bool := decide (vQ M ((normSq a).seq N) + 2 ≤ r)

/-- **Inside the circle**: `|a|² ≤ (r − 1)²/M + 1/(N+1)`. -/
theorem inR_le {M N r : Nat} (hM : 1 ≤ M) {a : Cx} (h : inR M N r a = true) :
    R.Le (normSq a) (R.ofQ (mq ((r - 1) * (r - 1)) * invSucc (M - 1)) + R.ofQ (invSucc N)) :=
  ns_le_vQ hM (by have := of_decide_eq_true h; omega)

/-- **Outside the circle**: `(r + 1)²/M − 1/(N+1) ≤ |a|²` for a root that is not inside and avoids `r`. -/
theorem inR_ge {M N r : Nat} (hM : 1 ≤ M) {a : Cx} (h : inR M N r a = false)
    (h1 : vQ M ((normSq a).seq N) ≠ r) (h2 : vQ M ((normSq a).seq N) + 1 ≠ r) :
    R.Le (R.ofQ (mq ((r + 1) * (r + 1)) * invSucc (M - 1)) + -R.ofQ (invSucc N)) (normSq a) := by
  have h' : ¬ (vQ M ((normSq a).seq N) + 2 ≤ r) := by
    intro hc; unfold inR at h; rw [decide_eq_true hc] at h; exact Bool.noConfusion h
  exact ns_ge_vQ hM (by omega) (by omega)

/-! ## The three classes of roots -/

/-- Inner roots: inside the circle and `|a|² ≤ τ` (approximately). -/
def fIn (M N r : Nat) (τ : Q) (a : Cx) : Bool := inR M N r a && nearB N τ a

/-- The inner roots. -/
abbrev rLi (M N r : Nat) (τ : Q) (L : List Cx) : List Cx := L.filter (fIn M N r τ)
/-- The outer roots: inside the circle, not inner. -/
abbrev rLo (M N r : Nat) (τ : Q) (L : List Cx) : List Cx := (L.filter (fun a => !fIn M N r τ a)).filter (inR M N r)
/-- The far roots: outside the circle. -/
abbrev rLf (M N r : Nat) (τ : Q) (L : List Cx) : List Cx :=
  (L.filter (fun a => !fIn M N r τ a)).filter (fun a => !inR M N r a)

/-- **`Π_L = Π_{inner} · Π_{outer ++ far}`.** -/
theorem rcl_prod (M N r : Nat) (τ : Q) (L : List Cx) (x : Cx) :
    Eqv (prodLin L x) (prodLin (rLi M N r τ L) x * prodLin (rLo M N r τ L ++ rLf M N r τ L) x) :=
  eqv_trans (prodLin_filter (fIn M N r τ) x L) (mul_respects (eqv_refl _)
    (eqv_trans (prodLin_filter (inR M N r) x _) (eqv_symm (prodLin_append _ _ x))))

theorem filter_len_split {α : Type} (f : α → Bool) : ∀ L : List α,
    (L.filter f).length + (L.filter (fun a => !f a)).length = L.length
  | [] => rfl
  | a :: L => by
    have ih := filter_len_split f L
    unfold List.filter
    cases f a
    · show (L.filter f).length + ((L.filter (fun a => !f a)).length + 1) = L.length + 1; omega
    · show ((L.filter f).length + 1) + (L.filter (fun a => !f a)).length = L.length + 1; omega

theorem rcl_len (M N r : Nat) (τ : Q) (L : List Cx) :
    (rLi M N r τ L).length + ((rLo M N r τ L).length + (rLf M N r τ L).length) = L.length := by
  have h1 := filter_len_split (fIn M N r τ) L
  have h2 := filter_len_split (inR M N r) (L.filter (fun a => !fIn M N r τ a))
  unfold rLi rLo rLf
  omega

theorem mem_rLi {M N r : Nat} {τ : Q} {L : List Cx} {a : Cx} (h : a ∈ rLi M N r τ L) :
    a ∈ L ∧ inR M N r a = true ∧ nearB N τ a = true := by
  have h1 := mem_of_mem_filter h
  have h2 : (inR M N r a && nearB N τ a) = true := h1.2
  revert h2; cases inR M N r a <;> cases nearB N τ a <;> intro h2
  all_goals first | exact absurd h2 (by decide) | exact ⟨h1.1, rfl, rfl⟩

theorem mem_rLo {M N r : Nat} {τ : Q} {L : List Cx} {a : Cx} (h : a ∈ rLo M N r τ L) :
    a ∈ L ∧ inR M N r a = true ∧ nearB N τ a = false := by
  have h1 := mem_of_mem_filter h
  have h0 := mem_of_mem_filter h1.1
  have h2 : (!(inR M N r a && nearB N τ a)) = true := h0.2
  have h3 : inR M N r a = true := h1.2
  revert h2; rw [h3]; cases nearB N τ a <;> intro h2
  · exact ⟨h0.1, rfl, rfl⟩
  · exact absurd h2 (by decide)

theorem mem_rLf {M N r : Nat} {τ : Q} {L : List Cx} {a : Cx} (h : a ∈ rLf M N r τ L) :
    a ∈ L ∧ inR M N r a = false := by
  have h1 := mem_of_mem_filter h
  have h0 := mem_of_mem_filter h1.1
  have h3 : (!inR M N r a) = true := h1.2
  revert h3; cases inR M N r a <;> intro h3
  · exact ⟨h0.1, rfl⟩
  · exact absurd h3 (by decide)

theorem mem_blI {iR : Q} : ∀ {L : List Cx} {b : Cx}, b ∈ blI iR L → ∃ a, a ∈ L ∧ b = conj a * ofR (R.ofQ iR)
  | [], _, h => absurd h List.not_mem_nil
  | a :: L, b, h => by
    rcases List.mem_cons.mp h with e | e
    · exact ⟨a, List.mem_cons_self, e⟩
    · obtain ⟨a', ha', e'⟩ := mem_blI e
      exact ⟨a', List.mem_cons_of_mem _ ha', e'⟩

theorem mem_invL {k : Nat} : ∀ {L : List Cx} {hL : ∀ a, a ∈ L → R.Le (R.ofQ (invSucc k)) (normSq a)} {b : Cx},
    b ∈ invL k L hL → ∃ a, ∃ ha : a ∈ L, b = inv a (apart_of_normSq (hL a ha))
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: L, hL, b, h => by
    rcases List.mem_cons.mp h with e | e
    · exact ⟨a, List.mem_cons_self, e⟩
    · obtain ⟨a', ha', e'⟩ := mem_invL e
      exact ⟨a', List.mem_cons_of_mem _ ha', e'⟩

theorem normSq_conj (a : Cx) : R.Eqv (normSq (conj a)) (normSq a) :=
  RE.eqv [a.re, a.im] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.neg (.var 1)) (.neg (.var 1))))
    (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qringc

theorem normSq_samp (R1 : Q) (m j : Nat) : R.Eqv (normSq (ofR (R.ofQ R1) * pow (ωm m) j)) (R.ofQ R1 * R.ofQ R1) :=
  R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects (normSq_ofR _) (normSq_ωpow j))
    (RE.eqv [R.ofQ R1 * R.ofQ R1] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc))

/-- **A Blaschke factor at the samples**: `|R₁ω^j · ā/R₁²|² = |a|²/R₁² ≤ q²` from `|a|² ≤ Y`, `Y/R₁² ≤ q²`. -/
theorem blI_samp {R1 iR q Y : Q} (hiR : Q.Eqv (R1 * R1 * iR) 1) (hiR0 : Q.Le 0 iR) {a : Cx}
    (ha : R.Le (normSq a) (R.ofQ Y)) (hY : Q.Le (iR * Y) (q * q)) (m j : Nat) :
    R.Le (normSq (ofR (R.ofQ R1) * pow (ωm m) j * (conj a * ofR (R.ofQ iR)))) (R.ofQ q * R.ofQ q) := by
  have e : R.Eqv (normSq (ofR (R.ofQ R1) * pow (ωm m) j * (conj a * ofR (R.ofQ iR))))
      (R.ofQ (R1 * R1 * iR) * (R.ofQ iR * normSq a)) := by
    refine R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects (normSq_samp R1 m j)
      (R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_conj a) (normSq_ofR _)))) ?_)
    exact RE.eqv [normSq a] (e1 := .mul (.mul (.const R1) (.const R1)) (.mul (.var 0) (.mul (.const iR) (.const iR))))
      (e2 := .mul (.const (R1 * R1 * iR)) (.mul (.const iR) (.var 0))) fun v => by qringc
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.le_of_eqv (R.mul_respects (R.ofQ_eqv hiR) (R.eqv_refl _)))
    (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ iR * normSq a] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
      fun v => by qringc)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hiR0) ha) ?_)))
  exact R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.le_trans (R.ofQ_le hY) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))))

/-- **A far factor at the samples**: `|R₁ω^j/a|² = R₁²/|a|² ≤ q²` from `|a|² ≥ Y'`, `R₁² ≤ q² Y'`. -/
theorem invL_samp {R1 q Y : Q} (hY0 : 0 < Y.num) {a : Cx} (ap : Apart0 a) (ha : R.Le (R.ofQ Y) (normSq a))
    (hY : Q.Le (R1 * R1) (q * q * Y)) (m j : Nat) :
    R.Le (normSq (ofR (R.ofQ R1) * pow (ωm m) j * inv a ap)) (R.ofQ q * R.ofQ q) := by
  have e1 : R.Eqv (normSq a * normSq (inv a ap)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (normSq_mul a (inv a ap))) (R.eqv_trans (normSq_respects (mul_inv a ap)) normSq_one)
  have hi0 := normSq_nonneg (inv a ap)
  -- `Y |1/a|² ≤ |a|²|1/a|² = 1`
  have h1 : R.Le (R.ofQ Y * normSq (inv a ap)) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_nonneg ha hi0) (R.le_of_eqv e1)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_samp R1 m j) (R.eqv_refl _)))) ?_
  refine cancel_qmul (q := Y) hY0 ?_
  have hR : R.Le (R.ofQ 0) (R.ofQ R1 * R.ofQ R1) := R.mul_self_nonneg _
  refine R.le_trans (R.le_of_eqv (RE.eqv [normSq (inv a ap)]
    (e1 := .mul (.const Y) (.mul (.mul (.const R1) (.const R1)) (.var 0)))
    (e2 := .mul (.mul (.const R1) (.const R1)) (.mul (.const Y) (.var 0))) fun v => by qringc))
    (R.le_trans (R.mul_le_mul_left' hR h1) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const R1) (.const R1)) (.const 1))
    (e2 := .const (R1 * R1)) fun v => by qringc)) (R.le_trans (R.ofQ_le hY) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (q * q * Y)) (e2 := .mul (.const Y) (.mul (.const q) (.const q))) fun v => by qringc

end Cx

end TDLean.Constructive
