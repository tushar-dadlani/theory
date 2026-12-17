/-
  TDLean.Constructive.CxLiRun -- **W1035: runs of certified pieces** (move 14, L2).

  A run is a list of stored pieces with consecutive ends, each passing `Cx.liPieceOK` (`Cx.liRun`). Each piece's
  contribution to the `k`-th moment is rounded to the scale `2⁻¹²⁰` (`Cx.liRnd`, the rounding error moved into the
  radius) and summed as integers (`Cx.liAcc`). **`Cx.li_run_ball`**: for every `k`,

      ∫_{s/4096}^{e/4096} xᵏ g_v(x) dx ∈ ball(liAcc·2⁻¹²⁰),

  `e` the end of the run. Runs concatenate (`Cx.liRun_append`, `Cx.liAcc_append`), and a stored table of the
  accumulated values of a chunk is checked by `Cx.liChunkOK` (`Cx.liChunk_get`), so that the certificate files can
  be checked one chunk at a time.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiBall
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The end of a run starting at `s`. -/
def liEnd : List LP → Nat → Nat
  | [], s => s
  | p :: ps, _ => liEnd ps p.2.1

/-- **A run**: consecutive ends, each piece checked. -/
def liRun (v0 : Q) : List LP → Nat → Bool
  | [], _ => true
  | p :: ps, s => decide (p.1 = s) && liPieceOK v0 p && liRun v0 ps p.2.1

/-- The rounded contribution of a piece. -/
def liRnd (p : LP) (k : Nat) : Int × Int :=
  ((rdn liP (liCenN p k)).num, (rup liP (liRadN p k + (liCenN p k + -rdn liP (liCenN p k)))).num)

/-- **The accumulated moment**: centre (`liAccC`) and radius (`liAccR`), scale `2⁻¹²⁰`; each sum uses its
recursive call once, so that the kernel evaluates it in linear time. -/
def liAccC : List LP → Nat → Int
  | [], _ => 0
  | p :: ps, k => (liRnd p k).1 + liAccC ps k
def liAccR : List LP → Nat → Int
  | [], _ => 0
  | p :: ps, k => (liRnd p k).2 + liAccR ps k
abbrev liAcc (ps : List LP) (k : Nat) : Int × Int := (liAccC ps k, liAccR ps k)

theorem liRun_append (v0 : Q) : ∀ (l1 l2 : List LP) (s : Nat),
    liRun v0 (l1 ++ l2) s = (liRun v0 l1 s && liRun v0 l2 (liEnd l1 s))
  | [], _, _ => by simp [liRun, liEnd]
  | p :: ps, l2, s => by
    show (decide (p.1 = s) && liPieceOK v0 p && liRun v0 (ps ++ l2) p.2.1) =
      ((decide (p.1 = s) && liPieceOK v0 p && liRun v0 ps p.2.1) && liRun v0 l2 (liEnd ps p.2.1))
    rw [liRun_append v0 ps l2 p.2.1]; simp only [Bool.and_assoc]

theorem liEnd_append : ∀ (l1 l2 : List LP) (s : Nat), liEnd (l1 ++ l2) s = liEnd l2 (liEnd l1 s)
  | [], _, _ => rfl
  | _ :: ps, l2, _ => liEnd_append ps l2 _

theorem liAccC_append : ∀ (l1 l2 : List LP) (k : Nat), liAccC (l1 ++ l2) k = liAccC l1 k + liAccC l2 k
  | [], l2, k => by show liAccC l2 k = 0 + liAccC l2 k; rw [Int.zero_add]
  | p :: ps, l2, k => by
    show (liRnd p k).1 + liAccC (ps ++ l2) k = (liRnd p k).1 + liAccC ps k + liAccC l2 k
    rw [liAccC_append ps l2 k, Int.add_assoc]

theorem liAccR_append : ∀ (l1 l2 : List LP) (k : Nat), liAccR (l1 ++ l2) k = liAccR l1 k + liAccR l2 k
  | [], l2, k => by show liAccR l2 k = 0 + liAccR l2 k; rw [Int.zero_add]
  | p :: ps, l2, k => by
    show (liRnd p k).2 + liAccR (ps ++ l2) k = (liRnd p k).2 + liAccR ps k + liAccR l2 k
    rw [liAccR_append ps l2 k, Int.add_assoc]

/-! ## Rounding and adding balls -/

theorem li_InB_shift {z : Cx} {a b r : Q} (h : InB z a b r) (a' : Q) : InB z a' b (r + Q.abs (a + -a')) := by
  have e : Eqv (z + -cq a' b) ((z + -cq a b) + cq (a + -a') (b + -b)) :=
    ⟨RE.eqv [(z).re, (z).im] (e1 := (.add (.var 0) (.neg (.const a'))))
      (e2 := (.add (.add (.var 0) (.neg (.const a))) (.const (a + -a')))) fun v => by qrc,
    RE.eqv [(z).re, (z).im] (e1 := (.add (.var 1) (.neg (.const b))))
      (e2 := (.add (.add (.var 1) (.neg (.const b))) (.const (b + -b)))) fun v => by qrc⟩
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (normAddB h (norm_cq _ _)) (R.ofQ_le ?_))
  refine Q.add_le_add (Q.le_refl r) (Q.le_of_eqv ?_)
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Q.abs, Int.natCast_mul]
  have e0 : (b.num * ↑b.den + -b.num * ↑b.den) = 0 := by iring
  rw [e0, Int.natAbs_zero]; simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero, Int.natCast_mul]; iring

theorem li_rnd_ball {z : Cx} {c r : Q} (h : InB z c 0 r) :
    InB z (liSc (rdn liP c).num) 0 (liSc (rup liP (r + (c + -rdn liP c))).num) := by
  have h1 := li_InB_shift h (rdn liP c)
  have hn : Q.Le 0 (c + -rdn liP c) := by
    have := rdn_le liP c
    unfold Q.Le at this ⊢; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at this ⊢
    rw [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul, ← Int.sub_eq_add_neg]; exact Int.sub_nonneg_of_le this
  exact li_InB_mono (Q.eqv_refl _) (Q.eqv_refl _) (Q.le_trans (Q.add_le_add (Q.le_refl r)
    (Q.le_of_eqv (Q.abs_of_nonneg hn))) (rup_ge liP _)) h1

theorem liSc_add (a b : Int) : Q.Eqv (liSc a + liSc b) (liSc (a + b)) := by
  unfold Q.Eqv liSc; simp only [add_num, add_den, Int.natCast_mul]; iring

/-! ## The run theorem -/

theorem liEnd_gt {v0 : Q} : ∀ (p : LP) (ps : List LP) (s : Nat), liRun v0 (p :: ps) s = true →
    s < liEnd (p :: ps) s ∧ liEnd (p :: ps) s ≤ 3 * 4096
  | p, [], s, h => by
    simp only [liRun, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, _⟩ := h
    unfold liPieceOK at h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨by rw [← h1]; exact h2.1.1.1.1.1.1.1.1.1.1, h2.1.1.1.1.1.1.1.1.1.2⟩
  | p, q :: qs, s, h => by
    have h' : (decide (p.1 = s) && liPieceOK v0 p && liRun v0 (q :: qs) p.2.1) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    unfold liPieceOK at h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have ih := liEnd_gt q qs p.2.1 h3
    exact ⟨Nat.lt_trans (by rw [← h1]; exact h2.1.1.1.1.1.1.1.1.1.1) ih.1, ih.2⟩

/-- **The certified moments of a run.** -/
theorem li_run_ball {v0 : Q} (hv0 : Q.Le 0 v0) (hv1 : Q.Le v0 (invSucc 1)) :
    ∀ (p : LP) (ps : List LP) (s : Nat) (h : liRun v0 (p :: ps) s = true)
      (ha : Q.Le (Q.abs ⟨(s : Int), 4096, by decide⟩) (mq 3))
      (hb : Q.Le (Q.abs ⟨(liEnd (p :: ps) s : Int), 4096, by decide⟩) (mq 3)) (k : Nat),
      InB (intI (fun x => ofR (R.pw x k) * gT (ofR (R.ofQ v0)) x) (li_uci_kgT (v := ofR (R.ofQ v0)) (R.ofQ_le hv1) k) ha hb)
        (liSc (liAcc (p :: ps) k).1) 0 (liSc (liAcc (p :: ps) k).2)
  | p, [], s, h, ha, hb, k => by
    have h' := h
    simp only [liRun, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨h1, h2⟩, _⟩ := h'
    subst h1
    have b := li_rnd_ball (li_piece_ballN hv0 hv1 h2 ha hb k)
    refine li_InB_mono ?_ (Q.eqv_refl _) ?_ b
    · show Q.Eqv (liSc (liRnd p k).1) (liSc ((liRnd p k).1 + 0))
      rw [Int.add_zero]; exact Q.eqv_refl _
    · show Q.Le (liSc (liRnd p k).2) (liSc ((liRnd p k).2 + 0))
      rw [Int.add_zero]; exact Q.le_refl _
  | p, q :: qs, s, h, ha, hb, k => by
    have h' : (decide (p.1 = s) && liPieceOK v0 p && liRun v0 (q :: qs) p.2.1) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    subst h1
    have hlt : p.1 < p.2.1 := by
      have h2' := h2; unfold liPieceOK at h2'; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2'
      exact h2'.1.1.1.1.1.1.1.1.1.1
    obtain ⟨hgt, hle⟩ := liEnd_gt q qs p.2.1 h3
    have hm : Q.Le (Q.abs ⟨(p.2.1 : Int), 4096, by decide⟩) (mq 3) := li_abs_lp (Nat.le_trans (Nat.le_of_lt hgt) hle)
    have b1 := li_rnd_ball (li_piece_ballN hv0 hv1 h2 ha hm k)
    have b2 := li_run_ball hv0 hv1 q qs p.2.1 h3 hm hb k
    have sp := intI_split (li_uci_kgT (v := ofR (R.ofQ v0)) (R.ofQ_le hv1) k)
      (fun x y hxy => mul_respects (ofR_respects' (R.pw_respects hxy k)) (gT_respT _ hxy)) ha hm hb
      (show Q.Lt ⟨(p.1 : Int), 4096, by decide⟩ ⟨(p.2.1 : Int), 4096, by decide⟩ by
        show ((p.1 : Nat) : Int) * ((4096 : Nat) : Int) < ((p.2.1 : Nat) : Int) * ((4096 : Nat) : Int)
        push_cast; omega)
      (show Q.Lt ⟨(p.2.1 : Int), 4096, by decide⟩ ⟨(liEnd (q :: qs) p.2.1 : Int), 4096, by decide⟩ by
        show ((p.2.1 : Nat) : Int) * ((4096 : Nat) : Int) < ((liEnd (q :: qs) p.2.1 : Nat) : Int) * ((4096 : Nat) : Int)
        push_cast; omega)
    have bs := li_InB_congr (eqv_symm sp) (ball_add b1 b2)
    refine li_InB_mono ?_ ?_ (Q.le_of_eqv (liSc_add _ _)) bs
    · exact liSc_add _ _
    · unfold Q.Eqv; decide

/-! ## Stored chunk tables -/

/-- `liAcc ps k, liAcc ps (k+1), …` (`n` entries). -/
def liAccFrom (ps : List LP) : Nat → Nat → List (Int × Int)
  | _, 0 => []
  | k, n + 1 => liAcc ps k :: liAccFrom ps (k + 1) n

/-- **A checked chunk**: a run from `s` whose accumulated moments `k < st.length` are the stored table. -/
def liChunkOK (v0 : Q) (ps : List LP) (s : Nat) (st : List (Int × Int)) : Bool :=
  liRun v0 ps s && decide (liAccFrom ps 0 st.length = st)

theorem liAccFrom_get (ps : List LP) : ∀ (n k : Nat) (st : List (Int × Int)), liAccFrom ps k n = st →
    ∀ j, j < n → liAcc ps (k + j) = st.getD j (0, 0)
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, k, st, h, j, hj => by
    cases st with
    | nil => exact absurd h (by simp [liAccFrom])
    | cons a st =>
      simp only [liAccFrom, List.cons.injEq] at h
      cases j with
      | zero => rw [Nat.add_zero]; exact h.1
      | succ j =>
        have r := liAccFrom_get ps n (k + 1) st h.2 j (by omega)
        rw [show k + (j + 1) = k + 1 + j by omega]; exact r

theorem liChunk_get {v0 : Q} {ps : List LP} {s : Nat} {st : List (Int × Int)} (h : liChunkOK v0 ps s st = true) :
    liRun v0 ps s = true ∧ ∀ k, k < st.length → liAcc ps k = st.getD k (0, 0) := by
  unfold liChunkOK at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun k hk => by have := liAccFrom_get ps st.length 0 st h.2 k hk; rwa [Nat.zero_add] at this⟩

end Cx

end TDLean.Constructive
