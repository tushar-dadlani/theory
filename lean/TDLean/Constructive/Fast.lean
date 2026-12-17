/-
  TDLean.Constructive.Fast -- practical evaluation: gcd-normalised rationals, and fast versions of
  `exp` and `log` that are provably the same reals.

  The rationals `Q` are never normalised, so in `T_K(q)` the denominators multiply term by term.
  Here:

  * **`Q.norm`** divides numerator and denominator by their gcd, `norm q = q` (`Q.norm_eqv`);
  * **`tmN`, `tayN`**: the Taylor terms and sums, normalised at every step, equal to `tm`, `tay`;
  * **`R.expN x`**: `exp` evaluated through `tayN`, `R.expN x = R.exp x`;
  * **`R.logN`**: `log` with the fast test inside the bisection — the same decisions, hence the
    same grid points, `R.logN y = R.log y`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.Tagged
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Normalising a rational -/

/-- The gcd of `|num|` and `den`. -/
def Q.g (q : Q) : Nat := Nat.gcd q.num.natAbs q.den

theorem Q.g_pos (q : Q) : 0 < q.g := Nat.gcd_pos_of_pos_right _ q.den_pos

/-- **`q` in lowest terms.** -/
def Q.norm (q : Q) : Q :=
  ⟨q.num / (q.g : Int), q.den / q.g,
    Nat.div_pos (Nat.le_of_dvd q.den_pos (Nat.gcd_dvd_right _ _)) q.g_pos⟩

theorem Q.norm_eqv (q : Q) : Q.Eqv (Q.norm q) q := by
  have hg : (q.g : Int) ∣ q.num := Int.ofNat_dvd_left.2 (Nat.gcd_dvd_left _ _)
  have hgd : q.g ∣ q.den := Nat.gcd_dvd_right _ _
  have h1 : q.num = q.num / (q.g : Int) * (q.g : Int) := (Int.ediv_mul_cancel hg).symm
  have h2 : (q.den : Int) = ((q.den / q.g : Nat) : Int) * (q.g : Int) := by
    rw [← Int.natCast_mul, Nat.div_mul_cancel hgd]
  unfold Q.Eqv
  change q.num / (q.g : Int) * (q.den : Int) = q.num * ((q.den / q.g : Nat) : Int)
  rw [h2]
  conv => rhs; rw [h1]
  generalize q.num / (q.g : Int) = A
  generalize ((q.den / q.g : Nat) : Int) = B
  iring

/-! ## Fast Taylor polynomials -/

/-- `q^k/k!`, normalised at every step. -/
def tmN (q : Q) : Nat → Q
  | 0 => 1
  | k + 1 => Q.norm (tmN q k * q * invSucc k)

/-- `Σ_{k ≤ K} q^k/k!`, normalised at every step. -/
def tayN (q : Q) : Nat → Q
  | 0 => 1
  | K + 1 => Q.norm (tayN q K + tmN q (K + 1))

theorem tmN_eqv (q : Q) : ∀ k, Q.Eqv (tmN q k) (tm q k)
  | 0 => Q.eqv_refl _
  | k + 1 => Q.eqv_trans (Q.norm_eqv _)
      (Q.mul_respects (Q.mul_respects (tmN_eqv q k) (Q.eqv_refl _)) (Q.eqv_refl _))

theorem tayN_eqv (q : Q) : ∀ K, Q.Eqv (tayN q K) (tay q K)
  | 0 => Q.eqv_refl _
  | K + 1 => Q.eqv_trans (Q.norm_eqv _) (Q.add_respects (tayN_eqv q K) (tmN_eqv q _))

/-! ## Fast `exp` -/

theorem expN_pt (x : R) (n : Nat) :
    Q.Eqv (tayN (Q.norm (x.seq (expIdx (R.bound x) n))) (deg (R.bound x) n)) ((R.exp x).seq n) :=
  Q.eqv_trans (tayN_eqv _ _) (tay_respects (Q.norm_eqv _) _)

/-- **`exp`, evaluated through normalised Taylor sums.** -/
def R.expN (x : R) : R where
  seq n := tayN (Q.norm (x.seq (expIdx (R.bound x) n))) (deg (R.bound x) n)
  reg m n := Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm (expN_pt x m))
    (Q.neg_respects (Q.eqv_symm (expN_pt x n))))) ((R.exp x).reg m n)

/-- **`expN x = exp x`.** -/
theorem R.expN_eqv (x : R) : R.Eqv (R.expN x) (R.exp x) := fun n =>
  Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm (expN_pt x n)) (Q.eqv_refl _)))
    (abs_sub_self_le (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-! ## Fast `log` -/

/-- The fast test: is `T_K(grid i) ≤ τ`, through normalised Taylor sums? -/
def lgPN (A k : Nat) (τ : Q) (i : Nat) : Bool :=
  decide (Le (tayN (Q.norm (grid A (lgD A k) i)) (lgK A k)) τ)

/-- **The fast test makes the same decisions.** -/
theorem lgPN_eq (A k : Nat) (τ : Q) : lgPN A k τ = lgP A k τ := by
  funext i
  unfold lgPN lgP
  have e : Q.Eqv (tayN (Q.norm (grid A (lgD A k) i)) (lgK A k))
      (tay (grid A (lgD A k) i) (lgK A k)) :=
    Q.eqv_trans (tayN_eqv _ _) (tay_respects (Q.norm_eqv _) _)
  exact decide_eq_decide.2 ⟨fun h => Q.le_of_eqv_of_le e h,
    fun h => Q.le_of_eqv_of_le (Q.eqv_symm e) h⟩

/-- The level-`k` approximation of `log y`, through the fast test. -/
def R.logSeqN (y : R) (hy : R.PosBound y) (k : Nat) : Q :=
  grid (lgA (R.bound y) hy.c) (lgD (lgA (R.bound y) hy.c) k)
    (bis (lgPN (lgA (R.bound y) hy.c) k (y.seq (hy.K + lgU (lgA (R.bound y) hy.c) k))) 0
      (lgN (lgA (R.bound y) hy.c) k) (Nat.log2 (lgN (lgA (R.bound y) hy.c) k) + 1)).1

theorem R.logSeqN_eq (y : R) (hy : R.PosBound y) (k : Nat) :
    R.logSeqN y hy k = R.logSeq y hy k := by
  unfold R.logSeqN R.logSeq lgIdx
  rw [lgPN_eq]

/-- **`log`, evaluated through the fast test**: literally the same sequence as `R.log`. -/
def R.logN (y : R) (hy : R.PosBound y) : R where
  seq := R.logSeqN y hy
  reg m n := by rw [R.logSeqN_eq, R.logSeqN_eq]; exact (R.log y hy).reg m n

theorem R.logN_eqv (y : R) (hy : R.PosBound y) : R.Eqv (R.logN y hy) (R.log y hy) := fun n => by
  change Q.Le (Q.abs (R.logSeqN y hy n - R.logSeq y hy n)) _
  rw [R.logSeqN_eq]
  exact abs_sub_self_le (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n))

end TDLean.Constructive
