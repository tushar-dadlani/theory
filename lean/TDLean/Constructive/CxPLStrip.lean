/-
Constructive analysis, wave 787: **the Phragmén–Lindelöf principle for a vertical strip** (unconditional tool).

Let `F` be holomorphic on every rectangle `[a, X] × [−(T+1), T+1]` (`plRct`), with `|F|² ≤ 1` on the two
vertical lines `Re z = a` and `Re z = X`. If `|F|²` grows at most like `exp (A·k + B)` on `|Im z| ≤ k`
(exponential type), then `|F|² ≤ 1` on the whole strip (`Cx.strip_pl`). The general form (`Cx.strip_pl_gen`)
asks only for a growth function `g` with `|F|² ≤ exp (g k)` on `|Im z| ≤ k` and, for every `e` and `m`, a
height `T + 1 ≥ m` with `g (T+1) ≤ (2/(e+1))·(T+1)²`.

Route: the maximum modulus principle on a rectangle (`max_mod_rect`, wave 786) for `F(z)·exp(ε z²)`, whose
modulus squared is `|F|²·exp(2ε(x² − y²))`: on the horizontal sides the Gaussian factor beats the growth, on the
vertical sides it is at most `exp(2εM²)`. At a fixed point this gives `|F|² ≤ exp(2ε(M² + m²))` for every
`ε = 1/(N+1)`, and the comparison of powers `plRoot` (no logarithm, no case distinction) gives `|F|² ≤ 1`.

* `Cx.plRct` — the rectangle `[a, X] × [−(T+1), T+1]`.
* `Cx.plCore` — one rectangle, one `ε`.
* `Cx.strip_pl_gen` — **the strip principle**, general growth.
* `Cx.strip_pl` — **the strip principle**, growth of exponential type.

Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPLMax
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The rectangles and the Gaussian weight -/

/-- The rectangle `[a, X] × [−(T+1), T+1]`. -/
abbrev plRct (a X : Q) (h : Q.Lt a X) (T : Nat) : Rct :=
  ⟨a, X, -mq (T + 1), mq (T + 1), h, by
    unfold Q.Lt; simp only [neg_num, neg_den, mq, ofInt]; push_cast; omega⟩

/-- Twice the real part of `ε z²`. -/
theorem plWre (ε : R) (z : Cx) : R.Eqv ((ofR ε * (z * z)).re + (ofR ε * (z * z)).re)
    ((ε + ε) * (z.re * z.re) + -((ε + ε) * (z.im * z.im))) := by
  change R.Eqv ((ε * (z.re * z.re + -(z.im * z.im)) + -(R.ofQ 0 * (z.re * z.im + z.im * z.re))) +
    (ε * (z.re * z.re + -(z.im * z.im)) + -(R.ofQ 0 * (z.re * z.im + z.im * z.re)))) _
  exact RE.eqv [ε, z.re, z.im]
    (e1 := .add (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 1))))))
      (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 1)))))))
    (e2 := .add (.mul (.add (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (.neg (.mul (.add (.var 0) (.var 0)) (.mul (.var 2) (.var 2))))) fun v => by qr2

/-- `|u · exp(ε z²)|² = |u|² · exp(2ε(x² − y²))`. -/
theorem plWns (u : Cx) (ε : R) (z : Cx) : R.Eqv (normSq (u * exp (ofR ε * (z * z))))
    (normSq u * R.exp ((ε + ε) * (z.re * z.re) + -((ε + ε) * (z.im * z.im)))) :=
  R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _)
    (R.eqv_trans (normSq_exp _) (R.exp_respects (plWre ε z))))

/-- A bound `n ≤ exp g` times a weight `exp E`. -/
theorem plSide {n g E c : R} (hn : R.Le n (R.exp g)) (hE : R.Le (g + E) c) :
    R.Le (n * R.exp E) (R.exp c) :=
  R.le_trans (R.mul_le_mul_nonneg hn (R.exp_nonneg E))
    (R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add g E))) (R.exp_mono hE))

/-- Removing the weight: `n · exp E ≤ exp c` gives `n ≤ exp (c − E)`. -/
theorem plUnw {n E c : R} (h : R.Le (n * R.exp E) (R.exp c)) : R.Le n (R.exp (c + -E)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans
      (RE.eqv [n] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qr2)
      (R.eqv_trans (R.mul_respects (R.eqv_refl n) (R.eqv_symm (R.exp_mul_exp_neg E)))
        (RE.eqv [n, R.exp E, R.exp (-E)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
          (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qring))))
    (R.le_trans (R.mul_le_mul_nonneg h (R.exp_nonneg (-E))) (R.le_of_eqv (R.eqv_symm (R.exp_add c (-E)))))

/-- `x² ≤ m²` from `−m ≤ x ≤ m`. -/
theorem plSqLe {x : R} {m : Nat} (h1 : R.Le x (R.ofQ (mq m))) (h2 : R.Le (-x) (R.ofQ (mq m))) :
    R.Le (x * x) (R.ofQ (mq (m * m))) :=
  R.le_trans (R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.mul_nonneg (R.sub_nonneg h1) (R.sub_nonneg h2))
    (RE.eqv [x]
      (e1 := .mul (.add (.const (mq m)) (.neg (.var 0))) (.add (.const (mq m)) (.neg (.neg (.var 0)))))
      (e2 := .add (.mul (.const (mq m)) (.const (mq m))) (.neg (.mul (.var 0) (.var 0)))) fun v => by qr2)))
    (R.le_of_eqv (mq_mul m m))

theorem plAbsPos (n : Nat) : R.Le (R.abs (R.ofQ (mq n))) (R.ofQ (mq n)) :=
  R.abs_le_of_both (R.le_refl _) (R.le_of_sub_nonneg (R.le_of_le_of_eqv
    (R.add_nonneg' (R.ofQ_le (ofInt_nonneg n)) (R.ofQ_le (ofInt_nonneg n)))
    (RE.eqv [] (e1 := .add (.const (mq n)) (.const (mq n)))
      (e2 := .add (.const (mq n)) (.neg (.neg (.const (mq n))))) fun v => by qr2)))

theorem plAbsNeg (n : Nat) : R.Le (R.abs (R.ofQ (-mq n))) (R.ofQ (mq n)) :=
  R.abs_le_of_both
    (R.le_of_sub_nonneg (R.le_of_le_of_eqv
      (R.add_nonneg' (R.ofQ_le (ofInt_nonneg n)) (R.ofQ_le (ofInt_nonneg n)))
      (RE.eqv [] (e1 := .add (.const (mq n)) (.const (mq n)))
        (e2 := .add (.const (mq n)) (.neg (.const (-mq n)))) fun v => by qr2)))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-mq n))) (e2 := .const (mq n)) fun v => by qr2))

theorem plSqNeg (n : Nat) : R.Eqv (R.ofQ (-mq n) * R.ofQ (-mq n)) (R.ofQ (mq (n * n))) :=
  R.eqv_trans (RE.eqv [] (e1 := .mul (.const (-mq n)) (.const (-mq n)))
    (e2 := .mul (.const (mq n)) (.const (mq n))) fun v => by qr2) (mq_mul n n)

/-- The exponent on a side: `g + (δ s − δ t) ≤ δ S` from `s ≤ S`, `g ≤ δ τ`, `τ ≤ t`. -/
theorem plEle2 {δ s t S g τ : R} (hδ : R.Le (R.ofQ 0) δ) (hs : R.Le s S) (hg : R.Le g (δ * τ))
    (hτ : R.Le τ t) : R.Le (g + (δ * s + -(δ * t))) (δ * S) :=
  R.le_of_sub_nonneg (R.le_of_le_of_eqv
    (R.add_nonneg' (R.add_nonneg' (R.mul_nonneg hδ (R.sub_nonneg hs)) (R.sub_nonneg hg))
      (R.mul_nonneg hδ (R.sub_nonneg hτ)))
    (RE.eqv [δ, s, t, S, g, τ]
      (e1 := .add (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 1))))
          (.add (.mul (.var 0) (.var 5)) (.neg (.var 4))))
        (.mul (.var 0) (.add (.var 2) (.neg (.var 5)))))
      (e2 := .add (.mul (.var 0) (.var 3))
        (.neg (.add (.var 4) (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))))))
      fun v => by qring))

/-! ## One rectangle, one `ε` -/

/-- **One rectangle, one weight**: with `|F|² ≤ 1` on the vertical lines and `|F|² ≤ exp gT` up to height
`T + 1`, where `gT ≤ 2ε(T+1)²`, the weighted function `F(z) exp(ε z²)` is at most `exp(2εM²)` in modulus
squared on the rectangle `[a, X] × [−(T+1), T+1]` (`|a|, |X| ≤ M`). -/
theorem plCore {a X : Q} (haX : Q.Lt a X) {F : Cx → Cx} (hFe : ∀ {u v : Cx}, Eqv u v → Eqv (F u) (F v))
    {T : Nat} (hH : HoloOn (plRct a X haX T).In (fun z _ => F z))
    (hL : ∀ y : R, R.Le (normSq (F ⟨R.ofQ a, y⟩)) (R.ofQ 1))
    (hR : ∀ y : R, R.Le (normSq (F ⟨R.ofQ X, y⟩)) (R.ofQ 1))
    {M : Nat} (hMa : Q.Le (Q.abs a) (mq M)) (hMX : Q.Le (Q.abs X) (mq M))
    {ε : R} (hε : R.Le (R.ofQ 0) ε) {gT : R}
    (hg : ∀ z : Cx, R.Le (R.ofQ a) z.re → R.Le z.re (R.ofQ X) → R.Le (R.abs z.im) (R.ofQ (mq (T + 1))) →
      R.Le (normSq (F z)) (R.exp gT))
    (hgs : R.Le gT ((ε + ε) * R.ofQ (mq ((T + 1) * (T + 1))))) :
    ∀ z, (plRct a X haX T).In z →
      R.Le (normSq (F z) * R.exp ((ε + ε) * (z.re * z.re) + -((ε + ε) * (z.im * z.im))))
        (R.exp ((ε + ε) * R.ofQ (mq (M * M)))) := by
  have hδ : R.Le (R.ofQ 0) (ε + ε) := R.add_nonneg' hε hε
  have hXa : R.Le (R.abs (R.ofQ X)) (R.ofQ (mq M)) := R.ofQ_le hMX
  have haa : R.Le (R.abs (R.ofQ a)) (R.ofQ (mq M)) := R.ofQ_le hMa
  have hx : ∀ x : R, R.Le (R.ofQ a) x → R.Le x (R.ofQ X) → R.Le (x * x) (R.ofQ (mq (M * M))) :=
    fun x h1 h2 => plSqLe (R.le_trans h2 (R.le_trans (R.le_abs_self' (R.ofQ X)) hXa))
      (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.neg_le_abs (R.ofQ a)) haa))
  have hGe : ∀ {u v : Cx}, Eqv u v → Eqv (F u * exp (ofR ε * (u * u))) (F v * exp (ofR ε * (v * v))) :=
    fun h => mul_respects (hFe h) (exp_respects (mul_respects (eqv_refl _) (mul_respects h h)))
  obtain ⟨Mr, hMr, _⟩ := plBd (plRct a X haX T)
  have hball : ∀ z, (plRct a X haX T).In z → R.Le (norm z) (R.ofQ (mq (Mr + Mr))) :=
    fun z hz => in_ball hMr hz
  have hGH : HoloOn (plRct a X haX T).In (fun z _ => F z * exp (ofR ε * (z * z))) :=
    holo_mul hH (holo_exp (holo_mul (holo_const (ofR ε) (norm_le_cxM _))
      (holo_mul (holo_id hball) (holo_id hball))))
  have hB : ∀ x : R, R.Le (R.ofQ a) x → R.Le x (R.ofQ X) →
      R.Le (normSq (F ⟨x, R.ofQ (-mq (T + 1))⟩ *
        exp (ofR ε * ((⟨x, R.ofQ (-mq (T + 1))⟩ : Cx) * ⟨x, R.ofQ (-mq (T + 1))⟩))))
        (R.exp ((ε + ε) * R.ofQ (mq (M * M)))) := fun x h1 h2 =>
    R.le_of_eqv_of_le (plWns _ ε _) (plSide (hg ⟨x, R.ofQ (-mq (T + 1))⟩ h1 h2 (plAbsNeg (T + 1)))
      (plEle2 hδ (hx x h1 h2) hgs (R.le_of_eqv (R.eqv_symm (plSqNeg (T + 1))))))
  have hT : ∀ x : R, R.Le (R.ofQ a) x → R.Le x (R.ofQ X) →
      R.Le (normSq (F ⟨x, R.ofQ (mq (T + 1))⟩ *
        exp (ofR ε * ((⟨x, R.ofQ (mq (T + 1))⟩ : Cx) * ⟨x, R.ofQ (mq (T + 1))⟩))))
        (R.exp ((ε + ε) * R.ofQ (mq (M * M)))) := fun x h1 h2 =>
    R.le_of_eqv_of_le (plWns _ ε _) (plSide (hg ⟨x, R.ofQ (mq (T + 1))⟩ h1 h2 (plAbsPos (T + 1)))
      (plEle2 hδ (hx x h1 h2) hgs (R.le_of_eqv (R.eqv_symm (mq_mul (T + 1) (T + 1))))))
  have hLs : ∀ y : R, R.Le (normSq (F ⟨R.ofQ a, y⟩ *
        exp (ofR ε * ((⟨R.ofQ a, y⟩ : Cx) * ⟨R.ofQ a, y⟩))))
        (R.exp ((ε + ε) * R.ofQ (mq (M * M)))) := fun y =>
    R.le_of_eqv_of_le (plWns _ ε _) (plSide (R.le_of_le_of_eqv (hL y) (R.eqv_symm R.exp_zero))
      (plEle2 hδ (hx (R.ofQ a) (R.le_refl _) (R.ofQ_le (Q.le_of_lt haX)))
        (R.mul_nonneg hδ (R.le_refl _)) (R.mul_self_nonneg y)))
  have hRs : ∀ y : R, R.Le (normSq (F ⟨R.ofQ X, y⟩ *
        exp (ofR ε * ((⟨R.ofQ X, y⟩ : Cx) * ⟨R.ofQ X, y⟩))))
        (R.exp ((ε + ε) * R.ofQ (mq (M * M)))) := fun y =>
    R.le_of_eqv_of_le (plWns _ ε _) (plSide (R.le_of_le_of_eqv (hR y) (R.eqv_symm R.exp_zero))
      (plEle2 hδ (hx (R.ofQ X) (R.ofQ_le (Q.le_of_lt haX)) (R.le_refl _))
        (R.mul_nonneg hδ (R.le_refl _)) (R.mul_self_nonneg y)))
  have key : ∀ z, (plRct a X haX T).In z →
      R.Le (normSq (F z * exp (ofR ε * (z * z)))) (R.exp ((ε + ε) * R.ofQ (mq (M * M)))) :=
    max_mod_rect (F := fun z => F z * exp (ofR ε * (z * z))) hGe hGH hB hT
      (fun y _ _ => hLs y) (fun y _ _ => hRs y)
  intro z hz
  exact R.le_of_eqv_of_le (R.eqv_symm (plWns (F z) ε z)) (key z hz)

/-! ## The strip principle -/

/-- The exponent at an interior point: `δ p − (δ s − δ t) ≤ δ (p + q)` from `s ≥ 0`, `t ≤ q`. -/
theorem plEle3 {δ s t : R} {p q : Nat} (hδ : R.Le (R.ofQ 0) δ) (hs : R.Le (R.ofQ 0) s)
    (ht : R.Le t (R.ofQ (mq q))) :
    R.Le (δ * R.ofQ (mq p) + -(δ * s + -(δ * t))) (δ * R.ofQ (mq (p + q))) :=
  R.le_of_sub_nonneg (R.le_of_le_of_eqv
    (R.add_nonneg' (R.mul_nonneg hδ hs) (R.mul_nonneg hδ (R.sub_nonneg ht)))
    (RE.eqv [δ, s, t]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.add (.const (mq q)) (.neg (.var 2)))))
      (e2 := .add (.mul (.var 0) (.const (mq (p + q))))
        (.neg (.add (.mul (.var 0) (.const (mq p)))
          (.neg (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))))))
      fun v => by qr2))

theorem plUnitQ (N : Nat) (k : Q) : Q.Eqv (mq (N + 1) * ((invSucc N + invSucc N) * k)) (k + k) := by
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
  push_cast; iring

/-- **The limit `ε → 0` without logarithms**: `n ≤ exp ((2/(N+1)) K)` for every `N` gives `n ≤ 1`. -/
theorem plFinal {n K : R} (hn : R.Le (R.ofQ 0) n)
    (h : ∀ N : Nat, R.Le n (R.exp ((R.ofQ (invSucc N) + R.ofQ (invSucc N)) * K))) : R.Le n (R.ofQ 1) :=
  plRoot (c := R.exp (K + K)) (R.ofQ_le (show Q.Le 0 1 by unfold Q.Le; decide)) fun N =>
    R.le_trans (R.pw_mono hn (h N) (N + 1))
      (R.le_trans (R.le_of_eqv (R.eqv_trans (R.pw_exp _ (N + 1)) (R.exp_respects (RE.eqv [K]
          (e1 := .mul (.const (mq (N + 1))) (.mul (.add (.const (invSucc N)) (.const (invSucc N))) (.var 0)))
          (e2 := .add (.var 0) (.var 0)) fun v => by simp only [RE.ev]; exact plUnitQ N _))))
        (R.le_of_eqv (R.eqv_trans
          (RE.eqv [R.exp (K + K)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qr2)
          (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.pw_one (N + 1)))))))

/-- **The Phragmén–Lindelöf principle for a vertical strip**, general growth: `F` holomorphic on every
rectangle `[a, X] × [−(T+1), T+1]`, `|F|² ≤ 1` on the lines `Re z = a` and `Re z = X`, `|F|² ≤ exp (g k)` on
`|Im z| ≤ k`, and for every `e`, `m` a height `T + 1 ≥ m` with `g (T+1) ≤ (2/(e+1)) (T+1)²`. Then `|F|² ≤ 1`
on the strip. -/
theorem strip_pl_gen {a X : Q} (haX : Q.Lt a X) {F : Cx → Cx}
    (hFe : ∀ {u v : Cx}, Eqv u v → Eqv (F u) (F v))
    (hH : ∀ T : Nat, HoloOn (plRct a X haX T).In (fun z _ => F z))
    (hL : ∀ y : R, R.Le (normSq (F ⟨R.ofQ a, y⟩)) (R.ofQ 1))
    (hR : ∀ y : R, R.Le (normSq (F ⟨R.ofQ X, y⟩)) (R.ofQ 1))
    {g : Nat → R}
    (hg : ∀ (k : Nat) (z : Cx), R.Le (R.ofQ a) z.re → R.Le z.re (R.ofQ X) →
      R.Le (R.abs z.im) (R.ofQ (mq k)) → R.Le (normSq (F z)) (R.exp (g k)))
    (hgs : ∀ e m : Nat, ∃ T : Nat, m ≤ T + 1 ∧
      R.Le (g (T + 1)) ((R.ofQ (invSucc e) + R.ofQ (invSucc e)) * R.ofQ (mq ((T + 1) * (T + 1))))) :
    ∀ z : Cx, R.Le (R.ofQ a) z.re → R.Le z.re (R.ofQ X) → R.Le (normSq (F z)) (R.ofQ 1) := by
  intro z hz1 hz2
  obtain ⟨M, hM, _⟩ := plBd (plRct a X haX 0)
  have hMa : Q.Le (Q.abs a) (mq M) := hM.x1
  have hMX : Q.Le (Q.abs X) (mq M) := hM.x2
  have hm : R.Le (R.abs z.im) (R.ofQ (mq (R.bound z.im))) := R.abs_le_bound z.im
  generalize R.bound z.im = m at hm
  refine plFinal (K := R.ofQ (mq (M * M + m * m))) (normSq_nonneg _) fun N => ?_
  obtain ⟨T, hT1, hT2⟩ := hgs N m
  have hmT : R.Le (R.abs z.im) (R.ofQ (mq (T + 1))) := R.le_trans hm (R.ofQ_le (mq_le_of hT1))
  have hlo : R.Le (R.ofQ (-mq (T + 1))) z.im :=
    R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans (R.neg_le_abs z.im) hmT))
      (RE.eqv [z.im] (e1 := .add (.const (mq (T + 1))) (.neg (.neg (.var 0))))
        (e2 := .add (.var 0) (.neg (.const (-mq (T + 1))))) fun v => by qr2))
  have hin : (plRct a X haX T).In z := ⟨⟨hz1, hz2⟩, ⟨hlo, R.le_trans (R.le_abs_self' z.im) hmT⟩⟩
  have hδ : R.Le (R.ofQ 0) (R.ofQ (invSucc N) + R.ofQ (invSucc N)) :=
    R.add_nonneg' (R.ofQ_le (invSucc_nonneg N)) (R.ofQ_le (invSucc_nonneg N))
  have hc : R.Le (normSq (F z) * R.exp ((R.ofQ (invSucc N) + R.ofQ (invSucc N)) * (z.re * z.re) +
      -((R.ofQ (invSucc N) + R.ofQ (invSucc N)) * (z.im * z.im))))
      (R.exp ((R.ofQ (invSucc N) + R.ofQ (invSucc N)) * R.ofQ (mq (M * M)))) :=
    plCore haX hFe (hH T) hL hR hMa hMX (ε := R.ofQ (invSucc N)) (R.ofQ_le (invSucc_nonneg N))
      (gT := g (T + 1)) (hg (T + 1)) hT2 z hin
  exact R.le_trans (plUnw hc) (R.exp_mono (plEle3 hδ (R.mul_self_nonneg z.re)
    (plSqLe (R.le_trans (R.le_abs_self' z.im) hm) (R.le_trans (R.neg_le_abs z.im) hm))))

/-- `A ≤ B/(m+1)` when `A(m+1) ≤ B`. -/
theorem plMqInv {A B m : Nat} (h : A * (m + 1) ≤ B) : Q.Le (mq A) (mq B * invSucc m) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
  have hZ := Int.ofNat_le.mpr h; push_cast at hZ ⊢; simp only [Int.mul_one, Int.one_mul]; exact hZ

/-- A quadratic beats a linear function: with `k = (e+1)(A+B) + m + 1`, `(A k + B)(e+1) ≤ k²`. -/
theorem plGrowNat (A B e m : Nat) : (A * ((e + 1) * (A + B) + m + 1) + B) * (e + 1) ≤
    ((e + 1) * (A + B) + m + 1) * ((e + 1) * (A + B) + m + 1) := by
  generalize hk : (e + 1) * (A + B) + m + 1 = k
  have h1 : (e + 1) * (A + B) ≤ k := by
    rw [← hk]; exact Nat.le_trans (Nat.le_add_right _ m) (Nat.le_add_right _ 1)
  have hk1 : 1 ≤ k := by rw [← hk]; exact Nat.le_add_left 1 _
  have h2 : A * k + B ≤ (A + B) * k := by
    rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right B hk1) _
  calc (A * k + B) * (e + 1) ≤ ((A + B) * k) * (e + 1) := Nat.mul_le_mul_right _ h2
    _ = ((e + 1) * (A + B)) * k := by rw [Nat.mul_comm ((A + B) * k) (e + 1), Nat.mul_assoc]
    _ ≤ k * k := Nat.mul_le_mul_right _ h1

/-- **The Phragmén–Lindelöf principle for a vertical strip**, growth of exponential type: `F` holomorphic on
every rectangle `[a, X] × [−(T+1), T+1]`, `|F|² ≤ 1` on the lines `Re z = a` and `Re z = X`, and
`|F|² ≤ exp (A k + B)` on `|Im z| ≤ k`. Then `|F|² ≤ 1` on the strip. -/
theorem strip_pl {a X : Q} (haX : Q.Lt a X) {F : Cx → Cx} (hFe : ∀ {u v : Cx}, Eqv u v → Eqv (F u) (F v))
    (hH : ∀ T : Nat, HoloOn (plRct a X haX T).In (fun z _ => F z))
    (hL : ∀ y : R, R.Le (normSq (F ⟨R.ofQ a, y⟩)) (R.ofQ 1))
    (hR : ∀ y : R, R.Le (normSq (F ⟨R.ofQ X, y⟩)) (R.ofQ 1))
    {A B : Nat} (hg : ∀ (k : Nat) (z : Cx), R.Le (R.ofQ a) z.re → R.Le z.re (R.ofQ X) →
      R.Le (R.abs z.im) (R.ofQ (mq k)) → R.Le (normSq (F z)) (R.exp (R.ofQ (mq (A * k + B))))) :
    ∀ z : Cx, R.Le (R.ofQ a) z.re → R.Le z.re (R.ofQ X) → R.Le (normSq (F z)) (R.ofQ 1) :=
  strip_pl_gen haX hFe hH hL hR (g := fun k => R.ofQ (mq (A * k + B))) hg fun e m => by
    refine ⟨(e + 1) * (A + B) + m, Nat.le_trans (Nat.le_add_left m _) (Nat.le_add_right _ 1), ?_⟩
    have hQ : Q.Le (mq (A * ((e + 1) * (A + B) + m + 1) + B))
        (mq (((e + 1) * (A + B) + m + 1) * ((e + 1) * (A + B) + m + 1)) * invSucc e) :=
      plMqInv (plGrowNat A B e m)
    have hpos : R.Le (R.ofQ 0)
        (R.ofQ (invSucc e) * R.ofQ (mq (((e + 1) * (A + B) + m + 1) * ((e + 1) * (A + B) + m + 1)))) :=
      R.mul_nonneg (R.ofQ_le (invSucc_nonneg e)) (R.ofQ_le (ofInt_nonneg _))
    exact R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.add_nonneg' (R.sub_nonneg (R.ofQ_le hQ)) hpos)
      (RE.eqv []
        (e1 := .add (.add (.const (mq (((e + 1) * (A + B) + m + 1) * ((e + 1) * (A + B) + m + 1)) * invSucc e))
            (.neg (.const (mq (A * ((e + 1) * (A + B) + m + 1) + B)))))
          (.mul (.const (invSucc e))
            (.const (mq (((e + 1) * (A + B) + m + 1) * ((e + 1) * (A + B) + m + 1))))))
        (e2 := .add (.mul (.add (.const (invSucc e)) (.const (invSucc e)))
            (.const (mq (((e + 1) * (A + B) + m + 1) * ((e + 1) * (A + B) + m + 1)))))
          (.neg (.const (mq (A * ((e + 1) * (A + B) + m + 1) + B))))) fun v => by qr2))

end Cx

end TDLean.Constructive
