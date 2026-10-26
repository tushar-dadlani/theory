/-
  TDLean.Constructive.CxDirMVT -- **S2 (Selberg): the mean value theorem for Dirichlet polynomials**.

  `|∫_0^T |Σ_{k≤N} a_k(k+1)^{−it}|² dt − T Σ|a_k|²| ≤ 8(N+1)(1 + log(N+1))·Σ‖a_k‖²` (`Cx.dp_mvt`): diagonal terms give `T`,
  off-diagonal ones `≤ 4(N+1)/|l−k|` (`offdiag_bd`), summed with `Σ_{l≠k} 1/|l−k| ≤ 2H_N` (`wHsum_le`) and AM–GM.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDirPoly

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `H_m = Σ_{d=1}^{m} 1/d`. -/
def Hh : Nat → R
  | 0 => R.ofQ 0
  | m + 1 => Hh m + R.ofQ (invSucc m)

theorem Hh_nonneg : ∀ m, R.Le (R.ofQ 0) (Hh m)
  | 0 => R.le_refl _
  | m + 1 => R.add_nonneg' (Hh_nonneg m) (R.ofQ_le (invSucc_nonneg m))

theorem Hh_mono {m n : Nat} (h : m ≤ n) : R.Le (Hh m) (Hh n) := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]; exact R.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h1 | h1
    · exact R.le_trans (ih (Nat.le_of_lt_succ h1)) (R.le_trans (R.le_of_eqv (RE.eqv [Hh n] (e1 := .var 0)
        (e2 := .add (.var 0) (.const 0)) fun v => by simp only [RE.ev]; qeq)) (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg n))))
    · rw [h1]; exact R.le_refl _

theorem Hh_succ_le : ∀ m, R.Le (Hh (m + 1)) (R.ofQ 1 + R.lnat m)
  | 0 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const (invSucc 0))) (e2 := .add (.const 1) (.const 0))
      fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) (R.lnat_nonneg 0))
  | m + 1 => by
    have ih := Hh_succ_le m
    have g := R.lnat_gap m
    show R.Le (Hh (m + 1) + R.ofQ (invSucc (m + 1))) (R.ofQ 1 + R.lnat (m + 1))
    refine R.le_trans (R.add_le_add ih g) (R.le_of_eqv ?_)
    exact RE.eqv [R.lnat m, R.lnat (m + 1)] (e1 := .add (.add (.const 1) (.var 0)) (.add (.var 1) (.neg (.var 0))))
      (e2 := .add (.const 1) (.var 1)) fun v => by qring

/-- **`H_m ≤ 1 + log(m+1)`**. -/
theorem Hh_le (m : Nat) : R.Le (Hh m) (R.ofQ 1 + R.lnat m) := R.le_trans (Hh_mono (Nat.le_succ m)) (Hh_succ_le m)

/-- The weight `1/|l − k|` (zero on the diagonal). -/
def wHk (l k : Nat) : R :=
  if l < k then R.ofQ (invSucc (k - l - 1)) else if k < l then R.ofQ (invSucc (l - k - 1)) else R.ofQ 0


/-- `Σ_{l≤N} w(l, k)`. -/
abbrev fS (N k : Nat) : R := R.sumR (fun l => wHk l k) N

theorem wHk_lt {l k : Nat} (h : l < k) : wHk l k = R.ofQ (invSucc (k - l - 1)) := by unfold wHk; rw [if_pos h]
theorem wHk_gt {l k : Nat} (h : k < l) : wHk l k = R.ofQ (invSucc (l - k - 1)) := by
  unfold wHk; rw [if_neg (by omega), if_pos h]
theorem wHk_eq (k : Nat) : wHk k k = R.ofQ 0 := by unfold wHk; rw [if_neg (Nat.lt_irrefl k), if_neg (Nat.lt_irrefl k)]

theorem Hh_succ' {m n : Nat} (h : m = n + 1) : R.Eqv (Hh m) (Hh n + R.ofQ (invSucc n)) := by subst h; exact R.eqv_refl _

/-- **The left tail**: `H_{k−N−1} + Σ_{l≤N} 1/(k−l) = H_k` for `N < k`. -/
theorem left_tail : ∀ N k : Nat, N < k → R.Eqv (Hh (k - N - 1) + fS N k) (Hh k)
  | 0, k, h => by
    show R.Eqv (Hh (k - 0 - 1) + wHk 0 k) (Hh k)
    rw [wHk_lt h]; exact R.eqv_symm (Hh_succ' (by omega))
  | N + 1, k, h => by
    have ih := left_tail N k (by omega)
    show R.Eqv (Hh (k - (N + 1) - 1) + (fS N k + wHk (N + 1) k)) (Hh k)
    rw [wHk_lt h]
    have e := Hh_succ' (m := k - N - 1) (n := k - (N + 1) - 1) (by omega)
    refine R.eqv_trans ?_ ih
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_symm e) (R.eqv_refl _))
    have hk : k - (N + 1) - 1 = k - (N + 1) - 1 := rfl
    exact RE.eqv [Hh (k - (N + 1) - 1), fS N k, R.ofQ (invSucc (k - (N + 1) - 1))]
      (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.add (.var 0) (.var 2)) (.var 1)) fun v => by qring

/-- **`Σ_{l≤N, l≠k} 1/|l−k| ≤ H_k + H_{N−k}`**. -/
theorem fS_le : ∀ N k : Nat, k ≤ N → R.Le (fS N k) (Hh k + Hh (N - k))
  | 0, k, h => by
    have hk : k = 0 := by omega
    subst hk; show R.Le (wHk 0 0) (Hh 0 + Hh (0 - 0)); rw [wHk_eq]
    exact R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide)
  | N + 1, k, h => by
    show R.Le (fS N k + wHk (N + 1) k) (Hh k + Hh (N + 1 - k))
    rcases Nat.lt_or_eq_of_le h with h1 | h1
    · have ih := fS_le N k (by omega)
      rw [wHk_gt h1]
      have e := Hh_succ' (m := N + 1 - k) (n := N - k) (by omega)
      have e2 : N + 1 - k - 1 = N - k := by omega
      rw [e2]
      refine R.le_trans (R.add_le_add ih (R.le_refl _)) (R.le_of_eqv ?_)
      refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.eqv_symm e))
      exact RE.eqv [Hh k, Hh (N - k), R.ofQ (invSucc (N - k))] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
        (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qring
    · subst h1
      rw [wHk_eq]
      have lt := left_tail N (N + 1) (Nat.lt_succ_self N)
      have e3 : N + 1 - N - 1 = 0 := by omega
      rw [e3] at lt
      refine R.le_trans (R.le_of_eqv (RE.eqv [fS N (N + 1)] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by
        simp only [RE.ev]; qeq)) (R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [fS N (N + 1)] (e1 := .var 0)
          (e2 := .add (.const 0) (.var 0)) fun v => by simp only [RE.ev]; qeq) lt)) (R.le_trans (R.le_of_eqv (RE.eqv [Hh (N + 1)]
            (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by simp only [RE.ev]; qeq)) (R.add_le_add (R.le_refl _)
              (Hh_nonneg _))))

/-- **`Σ_{l≤N, l≠k} 1/|l−k| ≤ 2(1 + log(N+1))`**. -/
theorem wHsum_le {N k : Nat} (h : k ≤ N) : R.Le (fS N k) (R.ofQ (mq 2) * (R.ofQ 1 + R.lnat N)) :=
  R.le_trans (fS_le N k h) (R.le_trans (R.add_le_add (R.le_trans (Hh_mono h) (Hh_le N))
    (R.le_trans (Hh_mono (Nat.sub_le N k)) (Hh_le N))) (R.le_of_eqv (RE.eqv [R.ofQ 1 + R.lnat N]
      (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by simp only [RE.ev]; qeq)))

theorem wHk_symm (l k : Nat) : wHk l k = wHk k l := by
  unfold wHk
  by_cases h1 : l < k
  · rw [if_pos h1, if_neg (by omega), if_pos h1]
  · by_cases h2 : k < l
    · rw [if_neg h1, if_pos h2, if_pos h2]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]

theorem wHk_nonneg (l k : Nat) : R.Le (R.ofQ 0) (wHk l k) := by
  unfold wHk
  by_cases h1 : l < k
  · rw [if_pos h1]; exact R.ofQ_le (invSucc_nonneg _)
  · rw [if_neg h1]; by_cases h2 : k < l
    · rw [if_pos h2]; exact R.ofQ_le (invSucc_nonneg _)
    · rw [if_neg h2]; exact R.le_refl _

theorem sumR_swap (G : Nat → Nat → R) (M : Nat) : ∀ N,
    R.Eqv (R.sumR (fun i => R.sumR (fun j => G i j) M) N) (R.sumR (fun j => R.sumR (fun i => G i j) N) M)
  | 0 => R.eqv_refl _
  | N + 1 => R.eqv_trans (R.add_respects (sumR_swap G M N) (R.eqv_refl _)) (R.eqv_symm (R.sumR_add _ _ M))

theorem norm_dsum_le (f : Nat → Cx) : ∀ N, R.Le (norm (dsum f N)) (R.sumR (fun k => norm (f k)) N)
  | 0 => R.le_refl _
  | N + 1 => R.le_trans (norm_add_le _ _) (R.add_le_add (norm_dsum_le f N) (R.le_refl _))

/-- Splitting off the diagonal term of a finite sum. -/
theorem dsum_diag (f : Nat → Cx) (k : Nat) : ∀ N, k ≤ N →
    Eqv (dsum f N) (f k + dsum (fun l => if l = k then ofR (R.ofQ 0) else f l) N)
  | 0, h => by
    have hk : k = 0 := by omega
    subst hk; show Eqv (f 0) (f 0 + (if (0 : Nat) = 0 then ofR (R.ofQ 0) else f 0)); rw [if_pos rfl]
    exact add_zero' _
  | N + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h1 | h1
    · have ih := dsum_diag f k N (by omega)
      show Eqv (dsum f N + f (N + 1)) (f k + (dsum (fun l => if l = k then ofR (R.ofQ 0) else f l) N +
        (if N + 1 = k then ofR (R.ofQ 0) else f (N + 1))))
      rw [if_neg (by omega)]
      exact eqv_trans (add_respects ih (eqv_refl _)) (add_assoc' _ _ _)
    · subst h1
      have ze : ∀ l, l ≤ N → Eqv (if l = N + 1 then ofR (R.ofQ 0) else f l) (f l) := fun l hl => by
        rw [if_neg (by omega)]; exact eqv_refl _
      show Eqv (dsum f N + f (N + 1)) (f (N + 1) + (dsum (fun l => if l = N + 1 then ofR (R.ofQ 0) else f l) N +
        (if N + 1 = N + 1 then ofR (R.ofQ 0) else f (N + 1))))
      rw [if_pos rfl]
      refine eqv_trans (add_comm' _ _) (add_respects (eqv_refl _) (eqv_trans (eqv_symm (dsum_congr_le N ze))
        (add_zero' _)))

theorem amgm2 (x y : R) : R.Le (x * y) (R.ofQ (invSucc 1) * (x * x + y * y)) := by
  have sq := R.mul_self_nonneg (x + -y)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (x * y)) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) sq))
    (R.le_of_eqv ?_))
  · exact RE.eqv [x, y] (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.const (invSucc 1)) (.const 0))) fun v => by
      simp only [RE.ev]; qeq
  · exact RE.eqv [x, y] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.const (invSucc 1)) (.mul (.add (.var 0) (.neg (.var 1)))
      (.add (.var 0) (.neg (.var 1)))))) (e2 := .mul (.const (invSucc 1)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
      fun v => by simp only [RE.ev]; qeq

/-- **AM–GM and symmetry**: `Σ_k Σ_l n_k n_l W w(l,k) ≤ W·2(1 + log(N+1))·Σ n_k²`. -/
theorem amgm_sum (n : Nat → R) (hn : ∀ k, R.Le (R.ofQ 0) (n k)) {W : R} (hW : R.Le (R.ofQ 0) W) (N : Nat) :
    R.Le (R.sumR (fun k => R.sumR (fun l => (n k * n l) * (W * wHk l k)) N) N)
      ((W * (R.ofQ (mq 2) * (R.ofQ 1 + R.lnat N))) * R.sumR (fun k => n k * n k) N) := by
  let h2 := R.ofQ (invSucc 1)
  have h20 : R.Le (R.ofQ 0) h2 := R.ofQ_le (invSucc_nonneg 1)
  -- termwise AM–GM
  have step1 : R.Le (R.sumR (fun k => R.sumR (fun l => (n k * n l) * (W * wHk l k)) N) N)
      (R.sumR (fun k => R.sumR (fun l => (h2 * W) * (n k * n k * wHk l k) + (h2 * W) * (n l * n l * wHk l k)) N) N) :=
    R.sumR_le fun k _ => R.sumR_le fun l _ => R.le_trans (R.mul_le_mul_nonneg (amgm2 (n k) (n l))
      (R.mul_nonneg hW (wHk_nonneg l k))) (R.le_of_eqv (RE.eqv [n k, n l, W, wHk l k]
        (e1 := .mul (.mul (.const (invSucc 1)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (.mul (.var 2) (.var 3)))
        (e2 := .add (.mul (.mul (.const (invSucc 1)) (.var 2)) (.mul (.mul (.var 0) (.var 0)) (.var 3)))
          (.mul (.mul (.const (invSucc 1)) (.var 2)) (.mul (.mul (.var 1) (.var 1)) (.var 3)))) fun v => by simp only [RE.ev]; qeq))
  -- the two halves
  have P1 : R.Eqv (R.sumR (fun k => R.sumR (fun l => n k * n k * wHk l k) N) N) (R.sumR (fun k => n k * n k * fS N k) N) :=
    R.sumR_congr fun k _ => R.sumR_smul _ _ N
  have P2 : R.Eqv (R.sumR (fun k => R.sumR (fun l => n l * n l * wHk l k) N) N) (R.sumR (fun l => n l * n l * fS N l) N) := by
    refine R.eqv_trans (sumR_swap (fun k l => n l * n l * wHk l k) N N) (R.sumR_congr fun l _ => ?_)
    refine R.eqv_trans (R.sumR_smul _ (fun k => wHk l k) N) (R.mul_respects (R.eqv_refl _) ?_)
    exact R.sumR_congr fun k _ => by rw [wHk_symm]; exact R.eqv_refl _
  have split : R.Eqv (R.sumR (fun k => R.sumR (fun l => (h2 * W) * (n k * n k * wHk l k) + (h2 * W) * (n l * n l * wHk l k)) N) N)
      ((h2 * W) * R.sumR (fun k => R.sumR (fun l => n k * n k * wHk l k) N) N +
        (h2 * W) * R.sumR (fun k => R.sumR (fun l => n l * n l * wHk l k) N) N) := by
    refine R.eqv_trans (R.sumR_congr fun k _ => R.eqv_trans (R.sumR_add _ _ N) (R.add_respects (R.sumR_smul _ _ N)
      (R.sumR_smul _ _ N))) ?_
    exact R.eqv_trans (R.sumR_add _ _ N) (R.add_respects (R.sumR_smul _ _ N) (R.sumR_smul _ _ N))
  have bnd : R.Le (R.sumR (fun k => n k * n k * fS N k) N)
      (R.sumR (fun k => n k * n k * (R.ofQ (mq 2) * (R.ofQ 1 + R.lnat N))) N) :=
    R.sumR_le fun k hk => R.mul_le_mul_left' (R.mul_self_nonneg _) (wHsum_le hk)
  have bnd' : R.Eqv (R.sumR (fun k => n k * n k * (R.ofQ (mq 2) * (R.ofQ 1 + R.lnat N))) N)
      ((R.ofQ (mq 2) * (R.ofQ 1 + R.lnat N)) * R.sumR (fun k => n k * n k) N) :=
    R.eqv_trans (R.sumR_congr fun k _ => RE.eqv [n k * n k, R.ofQ (mq 2) * (R.ofQ 1 + R.lnat N)]
      (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun v => by qring) (R.sumR_smul _ _ N)
  have hpos : R.Le (R.ofQ 0) (h2 * W) := R.mul_nonneg h20 hW
  refine R.le_trans step1 (R.le_of_eqv_of_le split (R.le_trans (R.add_le_add
    (R.mul_le_mul_left' hpos (R.le_of_eqv_of_le P1 (R.le_trans bnd (R.le_of_eqv bnd'))))
    (R.mul_le_mul_left' hpos (R.le_of_eqv_of_le P2 (R.le_trans bnd (R.le_of_eqv bnd'))))) (R.le_of_eqv ?_)))
  exact RE.eqv [W, R.ofQ (mq 2) * (R.ofQ 1 + R.lnat N), R.sumR (fun k => n k * n k) N]
    (e1 := .add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.var 1) (.var 2)))
      (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by simp only [RE.ev]; qeq

/-- `‖z w‖ ≤ B C` from `‖z‖ ≤ B`, `‖w‖ ≤ C`. -/
theorem norm_mul_le2 {z w : Cx} {B C : R} (hz : R.Le (norm z) B) (hw : R.Le (norm w) C) : R.Le (norm (z * w)) (B * C) :=
  R.le_trans (norm_mul_le z w) (R.le_trans (R.mul_le_mul_nonneg hz (norm_nonneg w))
    (R.mul_le_mul_left' (R.le_trans (norm_nonneg z) hz) hw))

theorem nat_sub3 (k e : Nat) : k + e + 1 - k - 1 = e := by omega

/-- **Per-term off-diagonal bound**: `‖c_{kl} ∫ e^{i(λ_l − λ_k)t}‖ ≤ ‖a_k‖‖a_l‖·4(N+1)·w(l,k)` for `l ≠ k ≤ N`. -/
theorem off_bd (a : Nat → Cx) {M : Nat} (hM : 1 ≤ M) {a0 b0 : Q} (ha : Q.Le (Q.abs a0) (mq M)) (hb : Q.Le (Q.abs b0) (mq M))
    {N k l : Nat} (hk : k ≤ N) (hl : l ≤ N) :
    R.Le (norm (if l = k then ofR (R.ofQ 0) else
        (a k * conj (a l)) * intI (phs (R.lnat l + -R.lnat k)) (uci_phs (gap_bd k l) hM) ha hb))
      ((norm (a k) * norm (a l)) * (R.ofQ (mq (4 * (N + 1))) * wHk l k)) := by
  have hc : R.Le (norm (a k * conj (a l))) (norm (a k) * norm (a l)) :=
    R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) (R.le_of_eqv (norm_conj _)))
  by_cases hlk : l = k
  · rw [if_pos hlk]
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const 0)) (.abs (.const 0))) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide)) (R.mul_nonneg (R.mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (wHk_nonneg l k)))
  · rw [if_neg hlk]
    rcases Nat.lt_or_gt_of_ne hlk with h | h
    · obtain ⟨e, rfl⟩ : ∃ e, k = l + e + 1 := ⟨k - l - 1, by omega⟩
      have hw : wHk l (l + e + 1) = R.ofQ (invSucc e) := by rw [wHk_lt h, nat_sub3]
      rw [hw]
      exact R.le_trans (norm_mul_le2 hc (offdiag_bd (gap_bd (l + e + 1) l) (gap_lo' hk) hM ha hb))
        (R.mul_le_mul_left' (R.mul_nonneg (norm_nonneg _) (norm_nonneg _)) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))))
    · obtain ⟨e, rfl⟩ : ∃ e, l = k + e + 1 := ⟨l - k - 1, by omega⟩
      have hw : wHk (k + e + 1) k = R.ofQ (invSucc e) := by rw [wHk_gt h, nat_sub3]
      rw [hw]
      exact R.le_trans (norm_mul_le2 hc (offdiag_bd (gap_bd k (k + e + 1)) (gap_lo hl) hM ha hb))
        (R.mul_le_mul_left' (R.mul_nonneg (norm_nonneg _) (norm_nonneg _)) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))))

theorem addneg_cancel (x y : Cx) : Eqv ((x + y) + -x) y :=
  ⟨RE.eqv [x.re, y.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qring,
   RE.eqv [x.im, y.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qring⟩

/-- **Mean value theorem for Dirichlet polynomials**:
`‖∫_{a}^{b} |Σ_{k≤N} a_k (k+1)^{−it}|² dt − (b − a)Σ|a_k|²‖ ≤ 8(N+1)(1 + log(N+1))·Σ‖a_k‖²`. -/
theorem dp_mvt (a : Nat → Cx) {M : Nat} (hM : 1 ≤ M) {a0 b0 : Q} (ha : Q.Le (Q.abs a0) (mq M)) (hb : Q.Le (Q.abs b0) (mq M))
    (N : Nat) {ω : Nat → Nat} (h : UCI (fun t => DP a N t * conj (DP a N t)) M ω) :
    R.Le (norm (intI _ h ha hb + -(ofR (R.ofQ b0 + -R.ofQ a0) * dsum (fun k => a k * conj (a k)) N)))
      ((R.ofQ (mq (4 * (N + 1))) * (R.ofQ (mq 2) * (R.ofQ 1 + R.lnat N))) * R.sumR (fun k => norm (a k) * norm (a k)) N) := by
  let D := ofR (R.ofQ b0 + -R.ofQ a0)
  let F : Nat → Nat → Cx := fun k l =>
    (a k * conj (a l)) * intI (phs (R.lnat l + -R.lnat k)) (uci_phs (gap_bd k l) hM) ha hb
  let off : Nat → Nat → Cx := fun k l => if l = k then ofR (R.ofQ 0) else F k l
  have E1 := intI_DP_sq a hM N ha hb h
  have E2 : Eqv (dsum (fun k => dsum (fun l => F k l) N) N)
      (D * dsum (fun k => a k * conj (a k)) N + dsum (fun k => dsum (fun l => off k l) N) N) := by
    refine eqv_trans (dsum_congr_le N fun k hk => eqv_trans (dsum_diag (F k) k N hk)
      (add_respects (eqv_trans (mul_respects (eqv_refl _) (diag_int k hM ha hb)) (mul_comm' _ _)) (eqv_refl _))) ?_
    exact eqv_trans (dsum_add' _ _ N) (add_respects (dsum_cmul _ _ N) (eqv_refl _))
  have E3 : Eqv (intI _ h ha hb + -(D * dsum (fun k => a k * conj (a k)) N)) (dsum (fun k => dsum (fun l => off k l) N) N) :=
    eqv_trans (add_respects (eqv_trans E1 E2) (eqv_refl _)) (addneg_cancel _ _)
  have B1 : R.Le (norm (dsum (fun k => dsum (fun l => off k l) N) N))
      (R.sumR (fun k => R.sumR (fun l => norm (off k l)) N) N) :=
    R.le_trans (norm_dsum_le _ N) (R.sumR_le fun k _ => norm_dsum_le (fun l => off k l) N)
  have B2 : R.Le (R.sumR (fun k => R.sumR (fun l => norm (off k l)) N) N)
      (R.sumR (fun k => R.sumR (fun l => (norm (a k) * norm (a l)) * (R.ofQ (mq (4 * (N + 1))) * wHk l k)) N) N) :=
    R.sumR_le fun k hk => R.sumR_le fun l hl => by
      have := off_bd a hM ha hb hk hl
      exact this
  have B3 := amgm_sum (fun k => norm (a k)) (fun k => norm_nonneg _) (W := R.ofQ (mq (4 * (N + 1)))) (R.ofQ_le (ofInt_nonneg _)) N
  have B4 : R.Le (norm (intI _ h ha hb + -(D * dsum (fun k => a k * conj (a k)) N)))
      (norm (dsum (fun k => dsum (fun l => off k l) N) N)) := R.le_of_eqv (norm_respects E3)
  exact R.le_trans B4 (R.le_trans B1 (R.le_trans B2 B3))

end Cx

end TDLean.Constructive
