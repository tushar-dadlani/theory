/-
  TDLean.Constructive.CxZetaT -- **`ζ` bounded below on a well-chosen line at every height `T ≥ 5`**.

  `Cx.zeta_belowA` with every hypothesis discharged: the constants `σ = 9/8`, `R₁ = 2`, `ρ = 33/20`,
  `τ = 21/8`, `c_f = 5/2`, `q = θ = 9/10`, `y₀ = −1/4`, and the parameters of `Cx.bpA` … `Cx.bpm`
  (`TDLean.Constructive.CxBudgetNat`) at `z = z_K` and `S = T + 6`.

  * `Cx.zeta_lowT`: for every Nat `T ≥ 5` there is a height index `i_y ≤ K_c` such that along the line
    `Im s = T + y_C(i_y)` (`|y_C| ≤ 1/4`), for every admissible `x` near the centre `9/8 + iT`,
    `1/A ≤ (T+7)·|ζ_E(9/8 + iT + x)|`, with `A = Cx.bpA z_K (T+6)` explicit.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaAvg
import TDLean.Constructive.CxBudgetNat
import TDLean.Constructive.CxZetaLowMu

namespace TDLean.Constructive

open Q

namespace Cx

/-- A constant comparison: both sides are definitionally constant sequences. -/
theorem cle {x y : R} {a b : Q} (hx : ∀ n, x.seq n = a) (hy : ∀ n, y.seq n = b) (h : Q.Le a b) : R.Le x y := by
  intro n; rw [hx, hy]; exact Q.le_trans h (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

def σc : Q := ⟨9, 8, by decide⟩
def τc : Q := ⟨21, 8, by decide⟩
def cfc : Q := ⟨5, 2, by decide⟩
def y0c : Q := ⟨-1, 4, by decide⟩

theorem m0c_pos (z Kη : Nat) : 0 < (m0c z Kη).num := by
  have : 0 < (Kη + 1) * (Kη + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h := Int.ofNat_lt.mpr this; push_cast at h
  unfold m0c; simp only [mul_num, mq, ofInt, invSucc]; push_cast; omega

/-- `K_c`, the number of candidate heights. -/
def zKc (T : Nat) : Nat := 4 * (eN1 + 1) * 2 ^ (bpB (zK 7) (T + 6) + 4 * (eN1 + 1) + 10)

theorem zKc_pos (T : Nat) : 1 ≤ zKc T := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.pow_pos (by decide))

/-- **`ζ` bounded below on a well-chosen line at height `T`**, with `1/A` explicit. -/
theorem zeta_lowT (T : Nat) (hT : 5 ≤ T) :
    ∃ iy, iy ≤ zKc T ∧ ∀ x : Cx, R.Eqv x.im (R.ofQ (yC y0c (2 * zKc T - 1) iy)) → R.Le (norm x) (R.ofQ q910 * R.ofQ 1) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      ∀ (hS' : R.Le (norm (ctr σc (mq T) + x)) (R.ofQ (mq (T + 6))))
        (hk' : R.Le (R.ofQ (invSucc 0)) (norm (ctr σc (mq T) + x + -ofR (R.ofQ 1))))
        (hσx : R.Le (R.ofQ 1 + R.ofQ (invSucc 15)) ((ctr σc (mq T) + x).re + R.ofQ (mq 4))),
        R.Le (R.ofQ (invSucc (bpA (zK 7) (T + 6) - 1))) (R.ofQ (mq (T + 6 + 1)) * norm (zetaE (bpN0 (zK 7) (T + 6))
          (ctr σc (mq T) + x) ⟨0, hk'⟩ (emtail_dbound hS' hk' (Nat.add_le_add_right (bp_hN0 (zK 7) (T + 6)) 2) hσx))) := by
  have hX : (T + 6 + 1) * zEB (T + 6) 0 15 (T + 6) + 1 ≤ bpX (T + 6) := Nat.le_refl _
  have hlen : (gpoly (ctr σc (mq T)) (bpN0 (zK 7) (T + 6)) (bpD (zK 7) (T + 6))).length = bpD (zK 7) (T + 6) + 3 :=
    gpoly_length _ _ _
  refine zeta_belowA (σ := σc) (T0 := mq T) (Rr := 4) (N0 := bpN0 (zK 7) (T + 6)) (D := bpD (zK 7) (T + 6))
    (Kη := bpKη (zK 7) (T + 6)) (S := T + 6) (j := 15) (i := 15) (k' := bpk (zK 7) (T + 6)) (R1 := mq 2)
    (e := invSucc (bpA (zK 7) (T + 6) - 1)) (m := bpm (zK 7) (T + 6)) (K := bpK (zK 7) (T + 6)) (nθ := 9) (mq_ := 9)
    (k := 0) (N := 15) (B := bpB (zK 7) (T + 6)) (Kc := zKc T) (Sh := 2 * zKc T - 1) (Nc := 4 * (2 * zKc T - 1 + 1))
    (τ := τc) (ρn := ρc) (Rs := 1) (q := q910) (θ := q910) (cf := cfc) (m0 := m0c (zK 7) (bpKη (zK 7) (T + 6))) (y0 := y0c)
    (lam0 := R.ofQ (mq (bpL0 (zK 7) (T + 6))))
    (cle (a := 1 + invSucc 7) (b := σc) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    (R.ofQ_le (by unfold Q.Le; simp only [mq, ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega))
    (cle (a := 0) (b := σc) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    (cle (a := 0) (b := σc + -1) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    (cle (a := 0) (b := σc + 1) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    (by unfold Q.Le mq ofInt; decide) (by show (0 : Int) < 1; decide)
    (cle (a := mq 2 * mq 2) (b := mq 4) (fun _ => rfl) (fun _ => rfl) (by unfold Q.Le mq ofInt; decide))
    (R.le_trans (R.add_le_add (R.add_le_add (abs_ofQ_le (M := 2) (by unfold σc Q.abs Q.Le mq ofInt; decide)) (abs_ofQ_mq T)) (R.le_refl _))
      (cle (a := mq 2 + mq T + mq 2 * mq 2) (b := mq (T + 6)) (fun _ => rfl) (fun _ => rfl) (by
        unfold Q.Le; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; omega)))
    (cle (a := 1 + mq 2 * mq 2) (b := mq T) (fun _ => rfl) (fun _ => rfl) (by
      unfold Q.Le; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; omega))
    (cle (a := 1 + invSucc 15 + invSucc 15) (b := σc + -(mq 2 * mq 2) + mq 4) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    (bp_hN0 _ _)
    (by rw [hlen]; exact zErr_le (Nat.le_of_eq (bp_hr _ _)) (bp_hD _ _) (bp_hD2 _ _) (bp_hr1 _ _) (bp_hT5 _ _) (bp_hk _ _) (bp_hKη _ _))
    (hge_ok _ (bp_hge _ _))
    (by rw [hlen]; exact bp_hM _ _)
    (by unfold mq ofInt; decide) (by unfold ρc; decide)
    (R.ofQ_le (by unfold ρc Q.Le mq ofInt; decide))
    (by unfold ρc; simp only [add_num, mul_num, neg_num, neg_den, mq, ofInt]; decide)
    (R.ofQ_le (by unfold ρc Q.Le; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, mq, ofInt]; decide))
    (cle (a := 1) (b := ρc * ρc) (fun _ => rfl) (fun _ => rfl) (by unfold ρc Q.Le; decide))
    (cle (a := τc + invSucc 15) (b := ρc * ρc) (fun _ => rfl) (fun _ => rfl) (by unfold τc ρc Q.Le; decide))
    (cle (a := cfc) (b := τc + -invSucc 15) (fun _ => rfl) (fun _ => rfl) (by unfold τc cfc Q.Le; decide))
    (by unfold Q.Le; decide)
    (cle (a := 1 * 1) (b := mq 2 * mq 2) (fun _ => rfl) (fun _ => rfl) (by unfold Q.Le mq ofInt; decide))
    (by unfold cfc; decide) (by unfold q910; decide)
    (R.ofQ_le (by unfold cfc Q.Le invSucc; decide))
    (m0c_pos _ _)
    (hm0r_ok _ (bp_hge _ _))
    (hB_ok _ hX (bp_hB _ _))
    (by unfold q910 Q.Le; decide)
    (cle (a := q910 + invSucc 9) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold q910 Q.Le; decide))
    (by rw [hlen]; exact heps_ok (bp_hKw _ _) (bp_hw _ _))
    (bp_hK _ _)
    (by unfold q910 Q.Le; decide)
    (cle (a := q910 + invSucc 9) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold q910 Q.Le; decide))
    (cle (a := mq 2 * (1 * 1)) (b := q910 * q910 * cfc) (fun _ => rfl) (fun _ => rfl) (by unfold q910 cfc Q.Le; decide))
    (R.ofQ_le (ofInt_nonneg _))
    (hlam_ok _ hX (bp_hlam _ _))
    rfl (Nat.sub_add_cancel (Nat.le_trans (zKc_pos T) (by omega))) rfl
    (cle (a := q910 * 1) (b := mq 2 * mq 2) (fun _ => rfl) (fun _ => rfl) (by unfold q910 Q.Le mq ofInt; decide))
    (hdom_ok _ (bp_hdom _ _))

end Cx

end TDLean.Constructive
