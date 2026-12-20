/-
  TDLean.Constructive.CxLenRH -- **W1180: RH indexed by length: the window form on a lattice of centres
  (a reformulation)** (move 18, length form).

  The window form `Cx.rh_iff_window` (W1162) quantifies over every real centre `u ≥ 0`. Here the centres are restricted
  to explicit rationals grouped by length `L` (in nats):
  * `Cx.WinAt C u`: the window inequality at the single centre `u` (the body of `Cx.WinBd`);
  * `Cx.lenQ D N = N/(D+1)`; at length `L` with mesh `1/(D+1)` the centres are `lenQ D (L(D+1) + j)`, `j ≤ D`, i.e.
    `u = L + j/(D+1)` in `[L, L+1)`.
  * `Cx.len_qsh` / `Cx.len_of_qsh`: at `u ≥ 0`, `WinAt C u ↔ qSh u ≤ 2C`.
  * **`Cx.rh_length_nat`**: RH ⇒ `∃ C, ∀ L : ℕ, WinAt C L` (integer centres; the cheap direction only).
  * **`Cx.len_rh`**: if `D L ≥ lenΩ L` for all `L` (`lenΩ L = qcω K_G (L+1) 0`, the modulus of `u ↦ q(u)` on
    `[−(L+1), L+1]` at accuracy 1, from `Cx.qsQ_locuc`) and the window inequality holds with one `C` at every centre
    `L + j/(D L + 1)`, `j ≤ D L`, then RH. The real centres are reached through the lattice by local uniform
    continuity: each `u ∈ [L, L+1]` is within `1/(D L+1)` of a centre (found under `¬¬`, the conclusion `qSh u ≤ 2C+1`
    being `¬¬`-stable), so `qSh u ≤ 2C + 1` and `Cx.qshift_rh` applies.
  * **`Cx.rh_iff_lengthD`**, **`Cx.rh_iff_length`** (with `D = lenΩ`):
    `RiemannHypothesis ↔ ∃ C, ∀ L j, j ≤ lenΩ L → WinAt C (L + j/(lenΩ L + 1))`.

  The converse over integer centres alone is not proved (see /home/dev/pureport/port308/length_form.md: a Landau
  argument on a fixed lattice would have to exclude cancellation between off-line zeros whose ordinates differ by
  multiples of 2π/step, and the known modulus of `q` grows with `u`). A reformulation of RH; it is not progress on RH. RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinRH
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "lq" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-- The window inequality at one centre `u` with constant `C` (the body of `WinBd C` at `u`). -/
def WinAt (C u : R) : Prop :=
  ∀ a b : Nat, (∀ m, m < a → R.Le (R.lnat m + R.ofQ (mq 2)) u) →
    R.Le (u + R.ofQ (mq 2)) (R.lnat (a + b)) →
    R.Le (R.ofQ (invSucc 1) * (poleW u + archW u) + -C) (winW u a b)

/-- The rational `N/(D+1)`. -/
def lenQ (D N : Nat) : Q := ⟨(N : Int), D + 1, Nat.succ_pos D⟩

/-- The mesh needed at length `L`: the modulus of `u ↦ q(u)` on `[−(L+1), L+1]` at accuracy `1`. -/
def lenΩ (L : Nat) : Nat := qcω (gedgeF_dec S0.adm).1 (L + 1) 0

theorem len_stable {x y : R} (h : ¬¬ R.Le x y) : R.Le x y :=
  R.le_of_not_lt fun hlt => h fun hle => R.not_lt_of_le hle hlt

theorem len_total (x y : R) : ¬¬ (R.Le x y ∨ R.Le y x) := fun h =>
  h (Or.inr (R.le_of_not_lt fun hlt => h (Or.inl (R.le_of_lt hlt))))

theorem lenQ_nonneg (D N : Nat) : R.Le (R.ofQ 0) (R.ofQ (lenQ D N)) :=
  R.ofQ_le (by unfold Q.Le lenQ; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)

theorem lenQ_le {D N D' N' : Nat} (h : N * (D' + 1) ≤ N' * (D + 1)) : R.Le (R.ofQ (lenQ D N)) (R.ofQ (lenQ D' N')) :=
  R.ofQ_le (by unfold Q.Le lenQ; simp only; rw [← Int.natCast_mul, ← Int.natCast_mul]; exact Int.ofNat_le.mpr h)

/-- **The `¬¬`-cover of `[N0/(D+1), (N0+n+1)/(D+1)]` by mesh cells.** -/
theorem len_grid (u : R) (D N0 : Nat) : ∀ n : Nat, R.Le (R.ofQ (lenQ D N0)) u →
    R.Le u (R.ofQ (lenQ D (N0 + n + 1))) →
    ¬¬ ∃ j, j ≤ n ∧ R.Le (R.ofQ (lenQ D (N0 + j))) u ∧ R.Le u (R.ofQ (lenQ D (N0 + j + 1)))
  | 0, h1, h2 => fun hn => hn ⟨0, Nat.le_refl 0, h1, h2⟩
  | n + 1, h1, h2 => fun hn => len_total u (R.ofQ (lenQ D (N0 + n + 1))) fun hc => hc.elim
      (fun hle => len_grid u D N0 n h1 hle fun ⟨j, hj, a, b⟩ => hn ⟨j, Nat.le_succ_of_le hj, a, b⟩)
      (fun hge => hn ⟨n + 1, Nat.le_refl _, by rw [← Nat.add_assoc]; exact hge, h2⟩)

/-- **The window inequality at `u ≥ 0` gives `qSh u ≤ 2C`.** -/
theorem len_qsh {C u : R} (hu : R.Le (R.ofQ 0) u) (h : WinAt C u) : R.Le (qSh u) (R.ofQ (mq 2) * C) := by
  have hhi := win_cover u
  have hlo : ∀ m, m < 0 → R.Le (R.lnat m + R.ofQ (mq 2)) u := fun m hm => absurd hm (Nat.not_lt_zero m)
  have hb := h 0 _ hlo hhi
  have hw := qSh_window u hu 0 _ hlo hhi
  refine R.le_of_eqv_of_le hw ?_
  generalize poleW u + archW u = P at hb ⊢
  generalize winW u 0 (2 ^ (2 * (R.bound u + 2))) = W at hb ⊢
  have h2 : R.Le (R.ofQ 2 * (R.ofQ (invSucc 1) * P + -C)) (R.ofQ 2 * W) :=
    R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hb
  refine R.le_trans (R.add_le_add (R.le_refl P) (R.neg_le_neg h2)) (R.le_of_eqv ?_)
  exact RE.eqv [P, C] (e1 := .add (.var 0) (.neg (.mul (.const 2) (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.var 1))))))
    (e2 := .mul (.const (mq 2)) (.var 1)) fun v => by lq

/-- **Conversely, `qSh u ≤ 2C` at `u ≥ 0` gives the window inequality at `u`** (for every covering range). -/
theorem len_of_qsh {C u : R} (hu : R.Le (R.ofQ 0) u) (h : R.Le (qSh u) (R.ofQ (mq 2) * C)) : WinAt C u := by
  intro a b hlo hhi
  have hq := R.le_of_eqv_of_le (R.eqv_symm (qSh_window u hu a b hlo hhi)) h
  generalize poleW u + archW u = P at hq ⊢
  generalize winW u a b = W at hq ⊢
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hq)
    (R.le_refl (W + -C))) (R.le_of_eqv ?_))
  · exact RE.eqv [P, W, C] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.var 2)))
      (e2 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.neg (.mul (.const 2) (.var 1))))) (.add (.var 1) (.neg (.var 2))))
      fun v => by lq
  · exact RE.eqv [W, C] (e1 := .add (.mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 1))) (.add (.var 0) (.neg (.var 1))))
      (e2 := .var 0) fun v => by lq

/-- `|u − p| ≤ 1/(D+1)` from `N/(D+1) ≤ u ≤ (N+1)/(D+1)`. -/
theorem len_dist {u : R} {D N : Nat} (h1 : R.Le (R.ofQ (lenQ D N)) u) (h2 : R.Le u (R.ofQ (lenQ D (N + 1)))) :
    R.Le (R.abs (u + -R.ofQ (lenQ D N))) (R.ofQ (invSucc D)) := by
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const (lenQ D (N + 1))) (.neg (.const (lenQ D N)))) (e2 := .const (invSucc D))
      fun v => by simp only [RE.ev]; unfold Q.Eqv lenQ; simp only [add_num, add_den, neg_num, neg_den, invSucc]; push_cast; iring
  · refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ (lenQ D N))) (R.neg_le_neg h1))
      (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (invSucc_nonneg D))))
    · exact RE.eqv [u] (e1 := .neg (.add (.var 0) (.neg (.const (lenQ D N)))))
        (e2 := .add (.const (lenQ D N)) (.neg (.var 0))) fun v => by lq
    · exact RE.eqv [] (e1 := .add (.const (lenQ D N)) (.neg (.const (lenQ D N)))) (e2 := .const 0) fun v => by lq

/-- `|x| ≤ A` from `0 ≤ x ≤ A`. -/
theorem len_abs {x : R} {A : Nat} (h0 : R.Le (R.ofQ 0) x) (h1 : R.Le x (R.ofQ (mq A))) : R.Le (R.abs x) (R.ofQ (mq A)) :=
  R.abs_le_of_both h1 (R.le_trans (R.neg_le_neg h0) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0))
    (e2 := .const 0) fun v => by lq)) (R.ofQ_le (ofInt_nonneg A))))

/-- **Near a centre `p`, `qSh u ≤ qSh p + 1`** (local uniform continuity, `qsQ_locuc` at accuracy 1). -/
theorem len_near {u p C : R} {L : Nat} (hu : R.Le (R.ofQ 0) u) (hp : R.Le (R.ofQ 0) p) (huL : R.Le u (R.ofQ (mq (L + 1))))
    (hpL : R.Le p (R.ofQ (mq (L + 1)))) (hd : R.Le (R.abs (u + -p)) (R.ofQ (invSucc (lenΩ L))))
    (hq : R.Le (qSh p) C) : R.Le (qSh u) (C + R.ofQ (invSucc 0)) := by
  have hc : R.Le (norm (gWArith (qAdm u) + -gWArith (qAdm p))) (R.ofQ (invSucc 0)) :=
    qsQ_locuc (L + 1) 0 u p (len_abs hu huL) (len_abs hp hpL) hd
  have hre : R.Le (gWArith (qAdm u) + -gWArith (qAdm p)).re (R.ofQ (invSucc 0)) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) hc)
  have hre' : R.Le (qSh u + -qSh p) (R.ofQ (invSucc 0)) := hre
  generalize qSh u = qu at hre' ⊢
  generalize qSh p = qp at hre' hq
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add hq hre')
  exact RE.eqv [qu, qp] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by lq

/-- **Window inequalities on the length lattice ⇒ RH.** At length `L` the centres are `L + j/(D L + 1)`, `j ≤ D L`,
  with `D L ≥ lenΩ L`. -/
theorem len_rh (D : Nat → Nat) (hD : ∀ L, lenΩ L ≤ D L) {C : R}
    (h : ∀ L j, j ≤ D L → WinAt C (R.ofQ (lenQ (D L) (L * (D L + 1) + j)))) : RiemannHypothesis := by
  refine qshift_rh ⟨R.ofQ (mq 2) * C + R.ofQ (invSucc 0), fun u hu => len_stable fun hneg => ?_⟩
  have hB : R.Le u (R.ofQ (lenQ 0 (0 + R.bound u + 1))) :=
    R.le_trans (R.le_trans (R.le_abs_self' u) (R.abs_le_bound u))
      (R.ofQ_le (by unfold Q.Le lenQ mq ofInt; simp only; push_cast; omega))
  have h00 : R.Le (R.ofQ (lenQ 0 0)) u :=
    R.le_trans (R.ofQ_le (by unfold Q.Le lenQ; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; all_goals omega)) hu
  refine len_grid u 0 0 (R.bound u) h00 hB fun ⟨L, _, hL1, hL2⟩ => ?_
  rw [Nat.zero_add] at hL1 hL2
  have hs1 : R.Le (R.ofQ (lenQ (D L) (L * (D L + 1)))) u :=
    R.le_trans (lenQ_le (by rw [Nat.mul_one])) hL1
  have hs2 : R.Le u (R.ofQ (lenQ (D L) (L * (D L + 1) + D L + 1))) :=
    R.le_trans hL2 (lenQ_le (by rw [Nat.add_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_one]))
  refine len_grid u (D L) (L * (D L + 1)) (D L) hs1 hs2 fun ⟨j, hj, hp1, hp2⟩ => hneg ?_
  have hp0 := lenQ_nonneg (D L) (L * (D L + 1) + j)
  have hpL : R.Le (R.ofQ (lenQ (D L) (L * (D L + 1) + j))) (R.ofQ (mq (L + 1))) :=
    lenQ_le (D' := 0) (by rw [Nat.mul_one, Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left (Nat.le_succ_of_le hj) _)
  have huL : R.Le u (R.ofQ (mq (L + 1))) :=
    R.le_trans hs2 (lenQ_le (D' := 0) (by rw [Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.add_assoc]))
  have hd : R.Le (R.abs (u + -R.ofQ (lenQ (D L) (L * (D L + 1) + j)))) (R.ofQ (invSucc (lenΩ L))) :=
    R.le_trans (len_dist hp1 hp2) (R.ofQ_le (invSucc_anti (hD L)))
  exact len_near hu hp0 huL hpL hd (len_qsh hp0 (h L j hj))

/-- **Under RH the window inequality holds at every integer length** (RH assumed, not proved). -/
theorem rh_length_nat (hRH : RiemannHypothesis) : ∃ C : R, ∀ L : Nat, WinAt C (R.ofQ (mq L)) :=
  ⟨_, fun L => rh_window hRH _ (R.ofQ_le (ofInt_nonneg L))⟩

/-- Under RH the window inequality holds at every lattice centre (RH assumed, not proved). -/
theorem rh_lengthD (D : Nat → Nat) (hRH : RiemannHypothesis) :
    ∃ C : R, ∀ L j, j ≤ D L → WinAt C (R.ofQ (lenQ (D L) (L * (D L + 1) + j))) :=
  ⟨_, fun L j _ => rh_window hRH _ (lenQ_nonneg _ _)⟩

/-- **RH on any length lattice at least as fine as `lenΩ`** (a reformulation; RH stays open). -/
theorem rh_iff_lengthD (D : Nat → Nat) (hD : ∀ L, lenΩ L ≤ D L) : RiemannHypothesis ↔
    ∃ C : R, ∀ L j, j ≤ D L → WinAt C (R.ofQ (lenQ (D L) (L * (D L + 1) + j))) :=
  ⟨rh_lengthD D, fun ⟨_, h⟩ => len_rh D hD h⟩

/-- **RH indexed by length** (a reformulation; RH stays open): for every length `L` (nats) the window inequality at the
  centres `u = L + j/(lenΩ L + 1)`, `j ≤ lenΩ L`, with one constant `C`. -/
theorem rh_iff_length : RiemannHypothesis ↔
    ∃ C : R, ∀ L j, j ≤ lenΩ L → WinAt C (R.ofQ (lenQ (lenΩ L) (L * (lenΩ L + 1) + j))) :=
  rh_iff_lengthD lenΩ fun _ => Nat.le_refl _

end Cx

end TDLean.Constructive
