/-
  TDLean.Constructive.CxDist1 -- **(Dist), part 1: block regrouping and sparse reindexing of two-sided
  series over `ℤ`; finite linearity**, choice-free.

  UNCONDITIONAL, generic (dominated two-sided series `Cx.bzs`, `CxBSDTh2`):
  * **`Cx.bzs_block`**: `Σ_{z∈ℤ} h(z) = Σ_{r<m} Σ_{n∈ℤ} h(mn + r)` for `m = P + 1`;
  * **`Cx.bzs_negate`**: `Σ_n g(−n) = Σ_n g(n)`;
  * the divisibility indicator **`Cx.dvI m n = [m ∣ n]`** (`n % m = 0`);
  * **`Cx.bzs_sparse`**: `Σ_n g(mn + c) = Σ_z [m ∣ z − c] g(z)` for every integer `m ≠ 0` and `c`
    (block regrouping, the single surviving residue, and a shift);
  * **`Cx.bzs_esum`**: `Σ_{c<k} Σ_n g_c(n) = Σ_n Σ_{c<k} g_c(n)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxClassLimit8
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Block regrouping -/

theorem zi_block (P r : Nat) (hr : r ≤ P) (n : Int) : zi n ≤ zi (((P : Int) + 1) * n + (r : Int)) := by
  have a := zi_spec n
  have b := zi_spec (((P : Int) + 1) * n + (r : Int))
  have hP : (0 : Int) ≤ (P : Int) := Int.natCast_nonneg P
  rcases a with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : (0 : Int) ≤ (P : Int) * n := Int.mul_nonneg hP h1
    have e : ((P : Int) + 1) * n = (P : Int) * n + n := by iring
    rcases b with ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega
  · have : (P : Int) * n ≤ -(P : Int) := by
      have := Int.mul_le_mul_of_nonneg_left (show n ≤ -1 by omega) hP
      rw [show (P : Int) * -1 = -(P : Int) by iring] at this; exact this
    have e : ((P : Int) + 1) * n = (P : Int) * n + n := by iring
    rcases b with ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega

theorem modP_le (P r : Nat) : r % (P + 1) ≤ P := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos P))

theorem zd_block {h : Int → Cx} {K j : Nat} (hh : BZD h K j) (P r : Nat) :
    BZD (fun n => h (((P : Int) + 1) * n + ((r % (P + 1) : Nat) : Int))) K j :=
  zd_comp hh (fun n => ((P : Int) + 1) * n + ((r % (P + 1) : Nat) : Int)) (zi_block P _ (modP_le P r))

theorem blk_neg_idx (P k i : Nat) (hi : i < P + 1) :
    ((P : Int) + 1) * Int.negSucc k + (((P + 1 - 1 - i) % (P + 1) : Nat) : Int) =
      Int.negSucc ((P + 1) * k + i) := by
  rw [Nat.mod_eq_of_lt (show P + 1 - 1 - i < P + 1 by omega)]
  have h1 : ((P + 1 - 1 - i : Nat) : Int) = (P : Int) - i := by omega
  rw [h1, Int.negSucc_eq, Int.negSucc_eq]; push_cast; iring

theorem blk_pos_idx (P k r : Nat) (hr : r < P + 1) :
    ((P : Int) + 1) * ((k : Nat) : Int) + ((r % (P + 1) : Nat) : Int) = (((P + 1) * k + r : Nat) : Int) := by
  rw [Nat.mod_eq_of_lt hr]; push_cast; iring

/-- The paired terms of a block, regrouped. -/
theorem blk_term (h : Int → Cx) (P k : Nat) :
    Eqv (esum (fun r => bzt (fun n => h (((P : Int) + 1) * n + ((r % (P + 1) : Nat) : Int))) k) (P + 1))
      (esum (fun ρ => bzt h ((P + 1) * k + ρ)) (P + 1)) := by
  refine eqv_trans (esum_add2 _ _ _) (eqv_trans ?_ (eqv_symm (esum_add2 _ _ _)))
  refine add_respects (esum_respects' fun r hr => geq h (blk_pos_idx P k r hr)) ?_
  refine eqv_trans (esum_rev (P + 1) _) (esum_respects' fun i hi => ?_)
  exact geq h (blk_neg_idx P k i hi)

/-- **Block regrouping**: `Σ_{z∈ℤ} h(z) = Σ_{r<m} Σ_n h(mn + r)`, `m = P + 1` (`r % m = r` in the range). -/
theorem bzs_block {h : Int → Cx} {K j : Nat} (hh : BZD h K j) (P : Nat) :
    Eqv (bzs h hh) (esum (fun r => bzs (fun n => h (((P : Int) + 1) * n + ((r % (P + 1) : Nat) : Int)))
      (zd_block hh P r)) (P + 1)) := by
  have r1 := dLim_regroup (zd_bzt hh) P
  have r2 := esum_dLim (f := fun ρ k => bzt h ((P + 1) * k + ρ)) (fun ρ => dbound_res (zd_bzt hh) P ρ) (P + 1)
  have hb : ∀ r, DBound (bzt (fun n => h (((P : Int) + 1) * n + ((r % (P + 1) : Nat) : Int)))) (K + K) j :=
    fun r => zd_bzt (zd_block hh P r)
  have r3 := esum_dLim (f := fun r => bzt (fun n => h (((P : Int) + 1) * n + ((r % (P + 1) : Nat) : Int)))) hb (P + 1)
  unfold bzs
  refine eqv_trans r1 (eqv_trans r2 (eqv_trans ?_ (eqv_symm r3)))
  exact dLim_congr _ _ fun k => eqv_symm (blk_term h P k)

/-! ## Negation -/

/-- **`Σ_n g(−n) = Σ_n g(n)`**. -/
theorem bzs_negate {g : Int → Cx} {K j K' j' : Nat} (hg : BZD g K j) (h' : BZD (fun n => g (-n)) K' j') :
    Eqv (bzs _ h') (bzs g hg) := by
  have h1 : BZD (fun n => g (-(-n - 1))) K' j' := zd_refl (g := fun n => g (-n)) h'
  have h2 : BZD (fun n => g (n + 1)) K' j' := zd_of_eqv h1 fun n => geq g (by omega)
  have s1 : Eqv (bzs _ h1) (bzs _ h') := bzs_refl (g := fun n => g (-n)) h' h1
  have s2 : Eqv (bzs _ h1) (bzs _ h2) := bzs_congr h1 h2 fun n => geq g (by omega)
  have s3 : Eqv (bzs _ h2) (bzs g hg) := bzs_shift hg 1 h2
  exact eqv_trans (eqv_symm s1) (eqv_trans s2 s3)

/-! ## The divisibility indicator -/

/-- **`[m ∣ n]`** (`n % m = 0`). -/
def dvI (m n : Int) : Cx := if n % m = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)

theorem dvI_pos {m n : Int} (h : n % m = 0) (X : Cx) : Eqv (dvI m n * X) X := by
  unfold dvI; rw [if_pos h]; exact one_mul_eqv' X

theorem dvI_neg {m n : Int} (h : ¬ n % m = 0) (X : Cx) : Eqv (dvI m n * X) (ofR (R.ofQ 0)) := by
  unfold dvI; rw [if_neg h]; exact zero_mul_eqv X

theorem dvI_congr {m m' n n' : Int} (h : n % m = 0 ↔ n' % m' = 0) : Eqv (dvI m n) (dvI m' n') := by
  unfold dvI
  by_cases h1 : n % m = 0
  · rw [if_pos h1, if_pos (h.1 h1)]; exact eqv_refl _
  · rw [if_neg h1, if_neg (fun h2 => h1 (h.2 h2))]; exact eqv_refl _

theorem dvI_mul_le (m n : Int) (X : Cx) : R.Le (norm (dvI m n * X)) (norm X) := by
  by_cases h : n % m = 0
  · exact R.le_of_eqv (norm_respects (dvI_pos h X))
  · exact R.le_trans (R.le_of_eqv (norm_zero_eqv (dvI_neg h X))) (norm_nonneg X)

theorem zd_dvI (m : Int) (c : Int → Int) {g : Int → Cx} {K j : Nat} (h : BZD g K j) :
    BZD (fun n => dvI m (c n) * g n) K j := fun n => R.le_trans (dvI_mul_le m (c n) _) (h n)

/-! ## Residue arithmetic -/

theorem mod_small_zero {M x : Int} (_hM : 0 < M) (h1 : -M < x) (h2 : x < M) (h : x % M = 0) : x = 0 := by
  rcases Int.lt_or_le x 0 with hx | hx
  · have e : (x + M * 1) % M = x % M := Int.add_mul_emod_self_left x M 1
    rw [h, Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega
  · rw [Int.emod_eq_of_lt hx h2] at h; exact h

/-- In a block `(P+1)n + r` (`r ≤ P`), `[P+1 ∣ (P+1)n + r − c]` holds exactly at `r = c mod (P+1)`. -/
theorem blk_dvd_iff (P r : Nat) (hr : r ≤ P) (c n : Int) :
    (((P : Int) + 1) * n + (r : Int) - c) % ((P : Int) + 1) = 0 ↔ (r : Int) = c % ((P : Int) + 1) := by
  have hM : (0 : Int) < (P : Int) + 1 := by omega
  have e1 : (((P : Int) + 1) * n + (r : Int) - c) = ((r : Int) - c % ((P : Int) + 1)) +
      ((P : Int) + 1) * (n - c / ((P : Int) + 1)) := by
    have := Int.emod_add_mul_ediv c ((P : Int) + 1)
    rw [Int.mul_sub]; omega
  rw [e1, Int.add_mul_emod_self_left]
  have c1 := Int.emod_nonneg c (show ((P : Int) + 1) ≠ 0 by omega)
  have c2 := Int.emod_lt_of_pos c hM
  constructor
  · intro h
    have := mod_small_zero hM (by omega) (by omega) h
    omega
  · intro h; rw [h, Int.sub_self]; exact Int.zero_emod _

theorem toNat_mod_lt (c : Int) (P : Nat) : (c % ((P : Int) + 1)).toNat < P + 1 := by
  have c2 := Int.emod_lt_of_pos c (show (0 : Int) < (P : Int) + 1 by omega)
  omega

theorem toNat_mod_eq (c : Int) (P : Nat) : (((c % ((P : Int) + 1)).toNat : Nat) : Int) = c % ((P : Int) + 1) := by
  have c1 := Int.emod_nonneg c (show ((P : Int) + 1) ≠ 0 by omega)
  exact Int.toNat_of_nonneg c1

theorem esum_one_term {F : Nat → Cx} {l : Nat} : ∀ {N : Nat}, l < N →
    (∀ k, k < N → k ≠ l → Eqv (F k) (ofR (R.ofQ 0))) → Eqv (esum F N) (F l)
  | 0, hl, _ => absurd hl (Nat.not_lt_zero _)
  | N + 1, hl, h => by
    rcases Nat.lt_or_ge l N with hlN | hlN
    · refine eqv_trans (add_respects (esum_one_term hlN (fun k hk hkl => h k (by omega) hkl))
        (h N (by omega) (by omega))) (eqv_symm (add_zero' _))
    · have e : l = N := by omega
      subst e
      exact eqv_trans (add_respects (esum_zeroN _ (fun k hk => h k (by omega) (by omega))) (eqv_refl _))
        (zero_add' _)

/-! ## Sparse reindexing -/

/-- **Sparse reindexing, positive modulus** `m = P + 1`: `Σ_n g(mn + c) = Σ_z [m ∣ z − c] g(z)`. -/
theorem bzs_sparseN (P : Nat) (c : Int) {g : Int → Cx} {K j K1 j1 : Nat}
    (hg : BZD (fun n => g (((P : Int) + 1) * n + c)) K1 j1)
    (hI : BZD (fun z => dvI ((P : Int) + 1) (z - c) * g z) K j) :
    Eqv (bzs _ hg) (bzs _ hI) := by
  generalize hr0 : (c % ((P : Int) + 1)).toNat = r0
  have hr0lt : r0 < P + 1 := hr0 ▸ toNat_mod_lt c P
  have hr0eq : (r0 : Int) = c % ((P : Int) + 1) := by rw [← hr0]; exact toNat_mod_eq c P
  have B := bzs_block hI P
  -- the surviving block
  have hb0 : ∀ n, Eqv (dvI ((P : Int) + 1) (((P : Int) + 1) * n + ((r0 % (P + 1) : Nat) : Int) - c) *
      g (((P : Int) + 1) * n + ((r0 % (P + 1) : Nat) : Int))) (g (((P : Int) + 1) * n + (r0 : Int))) := fun n => by
    rw [Nat.mod_eq_of_lt hr0lt]
    exact dvI_pos ((blk_dvd_iff P r0 (by omega) c n).2 hr0eq) _
  have hg0 : BZD (fun n => g (((P : Int) + 1) * n + (r0 : Int))) K j :=
    zd_of_eqv (zd_block hI P r0) fun n => eqv_symm (hb0 n)
  have S0 : Eqv (bzs _ (zd_block hI P r0)) (bzs _ hg0) := bzs_congr _ _ hb0
  have Z : ∀ r, r < P + 1 → r ≠ r0 → Eqv (bzs _ (zd_block hI P r)) (ofR (R.ofQ 0)) := fun r hr hne => by
    refine bzs_zero _ fun m => ?_
    have hz : ∀ n, Eqv (dvI ((P : Int) + 1) (((P : Int) + 1) * n + ((r % (P + 1) : Nat) : Int) - c) *
        g (((P : Int) + 1) * n + ((r % (P + 1) : Nat) : Int))) (ofR (R.ofQ 0)) := fun n => by
      rw [Nat.mod_eq_of_lt hr]
      refine dvI_neg (fun h => hne ?_) _
      have := (blk_dvd_iff P r (by omega) c n).1 h
      omega
    exact eqv_trans (add_respects (hz _) (hz _)) (zero_add' _)
  have E := esum_one_term (F := fun r => bzs _ (zd_block hI P r)) hr0lt Z
  -- the shift
  have hcq : c = ((P : Int) + 1) * (c / ((P : Int) + 1)) + (r0 : Int) := by
    have := Int.mul_ediv_add_emod c ((P : Int) + 1); omega
  have ei : ∀ n, ((P : Int) + 1) * n + c = ((P : Int) + 1) * (n + c / ((P : Int) + 1)) + (r0 : Int) := fun n => by
    rw [Int.mul_add]; omega
  have hsh : BZD (fun n => (fun n => g (((P : Int) + 1) * n + (r0 : Int))) (n + c / ((P : Int) + 1))) K1 j1 :=
    zd_of_eqv hg fun n => geq g (ei n).symm
  have T := bzs_shift hg0 (c / ((P : Int) + 1)) hsh
  have C1 : Eqv (bzs _ hg) (bzs _ hsh) := bzs_congr hg hsh fun n => geq g (ei n)
  exact eqv_trans C1 (eqv_trans T (eqv_trans (eqv_symm S0) (eqv_trans (eqv_symm E) (eqv_symm B))))

theorem dvI_shift_neg (P : Nat) (x : Int) :
    Eqv (dvI ((P : Int) + 1) (x - ((P : Int) + 1))) (dvI (-((P : Int) + 1)) x) := by
  refine dvI_congr ?_
  rw [Int.emod_neg, show x - ((P : Int) + 1) = x + ((P : Int) + 1) * (-1) by iring, Int.add_mul_emod_self_left]

/-- **Sparse reindexing**: `Σ_n g(mn + c) = Σ_z [m ∣ z − c] g(z)` for every integer `m ≠ 0`. -/
theorem bzs_sparse (m c : Int) (hm : m ≠ 0) {g : Int → Cx} {K j K1 j1 : Nat}
    (hg : BZD (fun n => g (m * n + c)) K1 j1) (hI : BZD (fun z => dvI m (z - c) * g z) K j) :
    Eqv (bzs _ hg) (bzs _ hI) := by
  rcases Int.lt_or_le 0 m with hpos | hneg
  · have hP : m = ((m.toNat - 1 : Nat) : Int) + 1 := by omega
    generalize m.toNat - 1 = P at hP
    subst hP
    exact bzs_sparseN P c hg hI
  · have hP : m = -(((-m).toNat - 1 : Nat) : Int) - 1 := by omega
    generalize (-m).toNat - 1 = P at hP
    subst hP
    have h1 : BZD (fun n => g ((-((P : Int)) - 1) * (-n - 1) + c)) K1 j1 :=
      zd_refl (g := fun n => g ((-((P : Int)) - 1) * n + c)) hg
    have ei : ∀ n, (-((P : Int)) - 1) * (-n - 1) + c = ((P : Int) + 1) * n + (c + ((P : Int) + 1)) := fun n => by
      iring
    have h2 : BZD (fun n => g (((P : Int) + 1) * n + (c + ((P : Int) + 1)))) K1 j1 :=
      zd_of_eqv h1 fun n => geq g (ei n).symm
    have ed : ∀ z, Eqv (dvI ((P : Int) + 1) (z - (c + ((P : Int) + 1))) * g z) (dvI (-((P : Int)) - 1) (z - c) * g z) :=
      fun z => mul_respects (eqv_trans (dvI_congr (by rw [show z - (c + ((P : Int) + 1)) = (z - c) - ((P : Int) + 1) by
        iring])) (eqv_trans (dvI_shift_neg P (z - c)) (dvI_congr (by rw [show -((P : Int) + 1) = -((P : Int)) - 1 by
          iring])))) (eqv_refl _)
    have h3 : BZD (fun z => dvI ((P : Int) + 1) (z - (c + ((P : Int) + 1))) * g z) K j := zd_of_eqv hI ed
    have s1 : Eqv (bzs _ h1) (bzs _ hg) := bzs_refl (g := fun n => g ((-((P : Int)) - 1) * n + c)) hg h1
    have s2 : Eqv (bzs _ h1) (bzs _ h2) := bzs_congr h1 h2 fun n => geq g (ei n)
    have s3 := bzs_sparseN P (c + ((P : Int) + 1)) h2 h3
    have s4 := bzs_congr h3 hI ed
    have fin := eqv_trans (eqv_symm s1) (eqv_trans s2 (eqv_trans s3 s4))
    exact fin

/-! ## Finite linearity -/

/-- **`Σ_{c<k} Σ_n g_c(n) = Σ_n Σ_{c<k} g_c(n)`**. -/
theorem bzs_esum {g : Nat → Int → Cx} {K j K' j' : Nat} (hc : ∀ c, BZD (g c) K j) (k : Nat)
    (hS : BZD (fun n => esum (fun c => g c n) k) K' j') :
    Eqv (esum (fun c => bzs (g c) (hc c)) k) (bzs _ hS) := by
  have hb : ∀ c, DBound (bzt (g c)) (K + K) j := fun c => zd_bzt (hc c)
  have r := esum_dLim (f := fun c => bzt (g c)) hb k
  have e2 : ∀ i, Eqv (esum (fun c => bzt (g c) i) k) (bzt (fun n => esum (fun c => g c n) k) i) := fun i =>
    esum_add2 (fun c => g c (i : Int)) (fun c => g c (Int.negSucc i)) k
  have c2 := dLim_congr (dbound_esum hb k) (zd_bzt hS) e2
  have fin := eqv_trans r c2
  exact fin

end Cx

end TDLean.Constructive

/-! ## Axiom audit -/

/-- info: 'TDLean.Constructive.Cx.bzs_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs_block

/-- info: 'TDLean.Constructive.Cx.bzs_sparse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs_sparse

/-- info: 'TDLean.Constructive.Cx.bzs_esum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs_esum

/-- info: 'TDLean.Constructive.Cx.bzs_negate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs_negate
