/-
  TDLean.Constructive.TrigAdd -- the addition formulas
  `cos (x + y) = cos x cos y − sin x sin y`, `sin (x + y) = sin x cos y + cos x sin y`.

  As in `Pyth`, `cosT` and `sinT` are the `exp` terms weighted by `re n = Re(iⁿ)`, `im n = Im(iⁿ)`.
  The weight identities `re i re j − im i im j = re (i+j)` and `im i re j + re i im j = im (i+j)`
  (sixteen residue cases each) turn the Cauchy triangle of the right side into
  `Σ w n · Σᵢ (aⁱ/i!)(bⁿ⁻ⁱ/(n−i)!) = Σ w n (a+b)ⁿ/n!` (the binomial `tm_add`), which is the left
  side at `a + b`; the rest is the product error `dom_prod_err`. On the reals one theorem,
  `R.ofSeries_add`, handles any five series with such a rational formula: a tail, a Lipschitz
  step (`(x+y)ᵣ ≈ xₘ + yₘ`), the rational formula, four tails, and `RE.approx` for the right side.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.Pyth
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## The weight identities -/

/-- `−Im(iⁿ)`. -/
def nim (n : Nat) : Q := -(im n)

/-- `Re(iⁱ)Re(iʲ) − Im(iⁱ)Im(iʲ) = Re(i^{i+j})`. -/
theorem re_add_w (i j : Nat) : Eqv (re i * re j + nim i * im j) (re (i + j)) := by
  unfold nim re im
  have hij : (i + j) % 4 = (i % 4 + j % 4) % 4 := Nat.add_mod _ _ _
  rw [hij]
  have hi : i % 4 < 4 := Nat.mod_lt _ (by decide)
  have hj : j % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize i % 4 = a at hi ⊢
  generalize j % 4 = b at hj ⊢
  match a, b, hi, hj with
  | 0, 0, _, _ => unfold Eqv; decide
  | 0, 1, _, _ => unfold Eqv; decide
  | 0, 2, _, _ => unfold Eqv; decide
  | 0, 3, _, _ => unfold Eqv; decide
  | 1, 0, _, _ => unfold Eqv; decide
  | 1, 1, _, _ => unfold Eqv; decide
  | 1, 2, _, _ => unfold Eqv; decide
  | 1, 3, _, _ => unfold Eqv; decide
  | 2, 0, _, _ => unfold Eqv; decide
  | 2, 1, _, _ => unfold Eqv; decide
  | 2, 2, _, _ => unfold Eqv; decide
  | 2, 3, _, _ => unfold Eqv; decide
  | 3, 0, _, _ => unfold Eqv; decide
  | 3, 1, _, _ => unfold Eqv; decide
  | 3, 2, _, _ => unfold Eqv; decide
  | 3, 3, _, _ => unfold Eqv; decide

/-- `Im(iⁱ)Re(iʲ) + Re(iⁱ)Im(iʲ) = Im(i^{i+j})`. -/
theorem im_add_w (i j : Nat) : Eqv (im i * re j + re i * im j) (im (i + j)) := by
  unfold re im
  have hij : (i + j) % 4 = (i % 4 + j % 4) % 4 := Nat.add_mod _ _ _
  rw [hij]
  have hi : i % 4 < 4 := Nat.mod_lt _ (by decide)
  have hj : j % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize i % 4 = a at hi ⊢
  generalize j % 4 = b at hj ⊢
  match a, b, hi, hj with
  | 0, 0, _, _ => unfold Eqv; decide
  | 0, 1, _, _ => unfold Eqv; decide
  | 0, 2, _, _ => unfold Eqv; decide
  | 0, 3, _, _ => unfold Eqv; decide
  | 1, 0, _, _ => unfold Eqv; decide
  | 1, 1, _, _ => unfold Eqv; decide
  | 1, 2, _, _ => unfold Eqv; decide
  | 1, 3, _, _ => unfold Eqv; decide
  | 2, 0, _, _ => unfold Eqv; decide
  | 2, 1, _, _ => unfold Eqv; decide
  | 2, 2, _, _ => unfold Eqv; decide
  | 2, 3, _, _ => unfold Eqv; decide
  | 3, 0, _, _ => unfold Eqv; decide
  | 3, 1, _, _ => unfold Eqv; decide
  | 3, 2, _, _ => unfold Eqv; decide
  | 3, 3, _, _ => unfold Eqv; decide

theorem abs_re_le (n : Nat) : Le (abs (re n)) 1 := abs_reR_le _ (Nat.mod_lt _ (by decide))
theorem abs_im_le (n : Nat) : Le (abs (im n)) 1 := abs_imR_le _ (Nat.mod_lt _ (by decide))
theorem abs_nim_le (n : Nat) : Le (abs (nim n)) 1 :=
  le_of_eqv_of_le (Q.eqv_symm (abs_neg _)) (abs_im_le n)

/-! ## The weighted Cauchy triangle -/

/-- **The triangle of two weighted products** is the weighted sum at `a + b`, when
  `f i g j + h i k j = w (i + j)`. -/
theorem add_tri {f g h k w : Nat → Q} (hw : ∀ i j, Eqv (f i * g j + h i * k j) (w (i + j)))
    (a b : Q) (N : Nat) :
    Eqv (sumTo (fun n => sumTo (fun i => f i * tm a i * (g (n - i) * tm b (n - i))) n) N +
        sumTo (fun n => sumTo (fun i => h i * tm a i * (k (n - i) * tm b (n - i))) n) N)
      (sumTo (fun n => w n * tm (a + b) n) N) := by
  refine Q.eqv_trans (Q.eqv_symm (sumTo_add _ _ _)) (sumTo_congr fun n _ => ?_)
  refine Q.eqv_trans (Q.eqv_symm (sumTo_add _ _ _)) ?_
  refine Q.eqv_trans (sumTo_congr (g := fun i => w n * (tm a i * tm b (n - i)))
    fun i hi => ?_) ?_
  · refine Q.eqv_trans (pt_alg _ _ _ _ _ _) (Q.mul_respects ?_ (Q.eqv_refl _))
    have := hw i (n - i)
    rw [show i + (n - i) = n by omega] at this
    exact this
  · exact Q.eqv_trans (Q.eqv_symm (mul_sumTo _ _ n))
      (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm (tm_add a b n)))

theorem two_prod_split (X1 Y1 X2 Y2 T1 T2 : Q) :
    Eqv ((X1 * Y1 + X2 * Y2) - (T1 + T2)) ((X1 * Y1 - T1) + (X2 * Y2 - T2)) :=
  sub_add_sub _ _ _ _

/-- **The rational addition formula, up to the product errors**: for weights bounded by `1` with
  `f i g j + h i k j = w (i + j)`, `|ΣfA·ΣgB + ΣhA·ΣkB − Σw(a+b)| ≤ E + E`. -/
theorem add_rat {f g h k w : Nat → Q} (hf : ∀ n, Le (abs (f n)) 1) (hg : ∀ n, Le (abs (g n)) 1)
    (hh : ∀ n, Le (abs (h n)) 1) (hk : ∀ n, Le (abs (k n)) 1)
    (hw : ∀ i j, Eqv (f i * g j + h i * k j) (w (i + j))) {a b : Q} {M : Nat}
    (ha : Le (abs a) (mq M)) (hb : Le (abs b) (mq M)) {d K : Nat} (hd : 2 * M ≤ d)
    (hK : 2 * d ≤ 2 * K + 1) :
    Le (abs ((sumTo (fun n => f n * tm a n) (2 * K + 1) *
          sumTo (fun n => g n * tm b n) (2 * K + 1) +
        sumTo (fun n => h n * tm a n) (2 * K + 1) * sumTo (fun n => k n * tm b n) (2 * K + 1)) -
        sumTo (fun n => w n * tm (a + b) n) (2 * K + 1)))
      (ofInt ((2 * K + 1 + 1 : Nat) : Int) *
          ((ofInt (Cbd M : Int) + ofInt (Cbd M : Int)) * tm (mq M) d) +
        ofInt ((2 * K + 1 + 1 : Nat) : Int) *
          ((ofInt (Cbd M : Int) + ofInt (Cbd M : Int)) * tm (mq M) d)) := by
  have E1 := dom_prod_err (fun n => weighted_le (hf n) (abs_tm_le ha n))
    (fun n => weighted_le (hg n) (abs_tm_le hb n)) hd hK
  have E2 := dom_prod_err (fun n => weighted_le (hh n) (abs_tm_le ha n))
    (fun n => weighted_le (hk n) (abs_tm_le hb n)) hd hK
  refine le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_refl _)
    (Q.neg_respects (add_tri hw a b _)))) ?_
  exact le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects (two_prod_split _ _ _ _ _ _)))
    (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add E1 E2))

/-- The product errors at `K = 2M + 2e`, `e ≥ pyE M j`, are at most `1/(j+1)` (as in
  `pyth_small`). -/
theorem two_err_small (M : Nat) {j e : Nat} (he : pyE M j ≤ e) :
    Le (ofInt ((2 * (2 * M + 2 * e) + 1 + 1 : Nat) : Int) *
          ((ofInt (Cbd M : Int) + ofInt (Cbd M : Int)) * tm (mq M) (2 * M + 2 * e)) +
        ofInt ((2 * (2 * M + 2 * e) + 1 + 1 : Nat) : Int) *
          ((ofInt (Cbd M : Int) + ofInt (Cbd M : Int)) * tm (mq M) (2 * M + 2 * e)))
      (invSucc j) := by
  refine Q.le_trans (Q.le_of_eqv (two_err_W _ _ _)) ?_
  generalize hW : 2 * (2 * (2 * M + 2 * e) + 1 + 1) * (2 * Cbd M) = W
  have hW1 : 1 ≤ W * (j + 1) := by
    rw [← hW]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by decide) (ceilQ_pos _)))
      (Nat.succ_pos _)
  have ht : Le (tm (mq M) (2 * M + 2 * e)) (invSucc (W * (j + 1) - 1)) := by
    refine le_invSucc_of (tm_nonneg M _) (ceilQ_pos _)
      (Q.le_trans (tm_pow_le (Nat.le_refl _) (2 * e)) (Q.le_ceil _)) ?_
    have := pyE_arith he
    rw [hW] at this
    rw [Nat.sub_add_cancel hW1]
    exact this
  exact Q.le_trans (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (tm_nonneg M _) ht)
    (ofInt_mul_invSucc_le (by omega))

theorem sumTo_neg (f : Nat → Q) : ∀ n, Eqv (sumTo (fun i => -(f i)) n) (-(sumTo f n))
  | 0 => Q.eqv_refl _
  | n + 1 => by
    change Eqv (sumTo (fun i => -(f i)) n + -(f (n + 1))) (-(sumTo f n + f (n + 1)))
    refine Q.eqv_trans (Q.add_respects (sumTo_neg f n) (Q.eqv_refl _)) ?_
    unfold Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

theorem nim_mul (n : Nat) (t : Q) : Eqv (nim n * t) (-(im n * t)) := by
  unfold nim Eqv; simp only [mul_num, mul_den, neg_num, neg_den, Int.natCast_mul]; iring

theorem nsinT_sum (q : Q) (K : Nat) :
    Eqv (-(sinT q K)) (sumTo (fun n => nim n * tm q n) (2 * K + 1)) :=
  Q.eqv_trans (Q.neg_respects (sinT_sum q K)) (Q.eqv_symm (Q.eqv_trans
    (sumTo_congr fun n _ => nim_mul n _) (sumTo_neg _ _)))

/-- **`cosT (a+b) ≈ cosT a cosT b − sinT a sinT b`** within `1/(j+1)`, at `K = 2M + 2e`. -/
theorem cos_add_small {a b : Q} {M : Nat} (ha : Le (abs a) (mq M)) (hb : Le (abs b) (mq M))
    {j e : Nat} (he : pyE M j ≤ e) :
    Le (abs (cosT (a + b) (2 * M + 2 * e) - (cosT a (2 * M + 2 * e) * cosT b (2 * M + 2 * e) +
      -(sinT a (2 * M + 2 * e)) * sinT b (2 * M + 2 * e)))) (invSucc j) := by
  have p := add_rat abs_re_le abs_re_le abs_nim_le abs_im_le re_add_w ha hb
    (d := 2 * M + 2 * e) (K := 2 * M + 2 * e) (Nat.le_add_right _ _) (by omega)
  refine Q.le_trans (le_of_eqv_of_le ?_ p) (two_err_small M he)
  exact Q.eqv_trans (Q.abs_sub_comm' _ _) (Q.abs_respects (Q.add_respects
    (Q.eqv_symm (cosT_sum _ _)) (Q.neg_respects (Q.eqv_symm
      (Q.add_respects (Q.mul_respects (cosT_sum _ _) (cosT_sum _ _))
        (Q.mul_respects (nsinT_sum _ _) (sinT_sum _ _)))))))

/-- **`sinT (a+b) ≈ sinT a cosT b + cosT a sinT b`** within `1/(j+1)`, at `K = 2M + 2e`. -/
theorem sin_add_small {a b : Q} {M : Nat} (ha : Le (abs a) (mq M)) (hb : Le (abs b) (mq M))
    {j e : Nat} (he : pyE M j ≤ e) :
    Le (abs (sinT (a + b) (2 * M + 2 * e) - (sinT a (2 * M + 2 * e) * cosT b (2 * M + 2 * e) +
      cosT a (2 * M + 2 * e) * sinT b (2 * M + 2 * e)))) (invSucc j) := by
  have p := add_rat abs_im_le abs_re_le abs_re_le abs_im_le im_add_w ha hb
    (d := 2 * M + 2 * e) (K := 2 * M + 2 * e) (Nat.le_add_right _ _) (by omega)
  refine Q.le_trans (le_of_eqv_of_le ?_ p) (two_err_small M he)
  exact Q.eqv_trans (Q.abs_sub_comm' _ _) (Q.abs_respects (Q.add_respects
    (Q.eqv_symm (sinT_sum _ _)) (Q.neg_respects (Q.eqv_symm
      (Q.add_respects (Q.mul_respects (sinT_sum _ _) (cosT_sum _ _))
        (Q.mul_respects (cosT_sum _ _) (sinT_sum _ _)))))))

/-! ## Addition formulas for series functions on the reals -/

theorem sub_split5 (a b c d e f : Q) :
    Eqv (a - f) ((a - b) + ((b - c) + ((c - d) + ((d - e) + (e - f))))) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- A series bounded by `Cbd M` on `|q| ≤ M`. -/
def Series.Bdd (S : Series) : Prop :=
  ∀ {q : Q} {M : Nat}, Q.Le (Q.abs q) (mq M) → ∀ K, Q.Le (Q.abs (S.P q K)) (ofInt (Cbd M : Int))

/-- The right side `v₀ v₁ + v₂ v₃`. -/
def addE : RE := .add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))

/-- **An addition formula for series functions**: if `S₀ (a+b) ≈ S₁ a S₂ b + S₃ a S₄ b` on the
  rationals at the degrees `2M + 2e`, `e ≥ pyE M j`, and `S₁, …, S₄` are bounded by `Cbd M`, then
  `f₀ (x + y) = f₁ x f₂ y + f₃ x f₄ y` on the reals. -/
theorem R.ofSeries_add {S0 S1 S2 S3 S4 : Series}
    (b1 : S1.Bdd)
    (b2 : S2.Bdd)
    (b3 : S3.Bdd)
    (b4 : S4.Bdd)
    (hf : ∀ {a b : Q} {M : Nat}, Q.Le (Q.abs a) (mq M) → Q.Le (Q.abs b) (mq M) → ∀ {j e : Nat},
      pyE M j ≤ e → Q.Le (Q.abs (S0.P (a + b) (2 * M + 2 * e) -
        (S1.P a (2 * M + 2 * e) * S2.P b (2 * M + 2 * e) +
          S3.P a (2 * M + 2 * e) * S4.P b (2 * M + 2 * e)))) (invSucc j))
    (x y : R) :
    R.Eqv (R.ofSeries S0 (x + y))
      (R.ofSeries S1 x * R.ofSeries S2 y + R.ofSeries S3 x * R.ofSeries S4 y) :=
  R.eqv_of_eventually _ _ (fun j => (addE.err (RE.envB [R.ofSeries S1 x, R.ofSeries S2 y,
    R.ofSeries S3 x, R.ofSeries S4 y]) + 8 * Cbd (R.bound (x + y) + R.bound x + R.bound y) + 2) *
      (j + 1)) fun j m hm => by
    dsimp only at hm
    have ap := RE.approx (RE.env_bound [R.ofSeries S1 x, R.ofSeries S2 y, R.ofSeries S3 x,
      R.ofSeries S4 y]) addE m
    change Q.Le (Q.abs ((R.ofSeries S1 x * R.ofSeries S2 y +
        R.ofSeries S3 x * R.ofSeries S4 y).seq m -
      (S1.P (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m) *
          S2.P (y.seq (expIdx (R.bound y) m)) (deg (R.bound y) m) +
        S3.P (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m) *
          S4.P (y.seq (expIdx (R.bound y) m)) (deg (R.bound y) m))))
      (ofInt ((addE.err (RE.envB [R.ofSeries S1 x, R.ofSeries S2 y, R.ofSeries S3 x,
        R.ofSeries S4 y]) : Nat) : Int) * invSucc m) at ap
    change Q.Le (Q.abs (S0.P (x.seq (2 * expIdx (R.bound (x + y)) m + 1) +
        y.seq (2 * expIdx (R.bound (x + y)) m + 1)) (deg (R.bound (x + y)) m) -
      (R.ofSeries S1 x * R.ofSeries S2 y + R.ofSeries S3 x * R.ofSeries S4 y).seq m)) (invSucc j)
    have hs : Q.Le (Q.abs (x.seq (2 * expIdx (R.bound (x + y)) m + 1) +
        y.seq (2 * expIdx (R.bound (x + y)) m + 1))) (mq (R.bound (x + y))) :=
      R.bound_spec (x + y) (expIdx (R.bound (x + y)) m)
    have hu := R.bound_spec x (expIdx (R.bound x) m)
    have hv := R.bound_spec y (expIdx (R.bound y) m)
    -- the reading of `x + y` is close to the sum of the readings
    have hr := le_expIdx (R.bound (x + y)) m
    have bx := Q.le_trans (x.reg (2 * expIdx (R.bound (x + y)) m + 1) (expIdx (R.bound x) m))
      (Q.add_le_add (invSucc_anti (i := m) (by omega)) (invSucc_anti (le_expIdx _ m)))
    have by' := Q.le_trans (y.reg (2 * expIdx (R.bound (x + y)) m + 1) (expIdx (R.bound y) m))
      (Q.add_le_add (invSucc_anti (i := m) (by omega)) (invSucc_anti (le_expIdx _ m)))
    have hsd : Q.Le (Q.abs ((x.seq (2 * expIdx (R.bound (x + y)) m + 1) +
        y.seq (2 * expIdx (R.bound (x + y)) m + 1)) -
        (x.seq (expIdx (R.bound x) m) + y.seq (expIdx (R.bound y) m)))) (R.err4 m) :=
      Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects (sub_add_sub _ _ _ _)))
        (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add bx by'))
    -- all bounds lifted to `M = bound (x+y) + bound x + bound y`
    obtain ⟨M, hM⟩ : ∃ M, M = R.bound (x + y) + R.bound x + R.bound y := ⟨_, rfl⟩
    rw [← hM] at hm
    have up : ∀ {w : Q} {k : Nat}, k ≤ M → Q.Le (Q.abs w) (mq k) → Q.Le (Q.abs w) (mq M) :=
      fun hk hw => Q.le_trans hw (ofInt_le (Int.ofNat_le.2 hk))
    have hs' := up (by omega) hs
    have hu' := up (by omega) hu
    have hv' := up (by omega) hv
    have huv : Q.Le (Q.abs (x.seq (expIdx (R.bound x) m) + y.seq (expIdx (R.bound y) m)))
        (mq M) := by
      have hxy : Q.Le (ofInt ((R.bound x : Int) + (R.bound y : Int))) (mq M) := by
        refine ofInt_le ?_
        have h' := Int.ofNat_le.2 (show R.bound x + R.bound y ≤ M by omega)
        simp only [Int.natCast_add] at h' ⊢
        omega
      exact Q.le_trans (Q.abs_add_le _ _)
        (Q.le_trans (Q.le_of_le_of_eqv (Q.add_le_add hu hv) (ofInt_add _ _)) hxy)
    generalize x.seq (2 * expIdx (R.bound (x + y)) m + 1) +
      y.seq (2 * expIdx (R.bound (x + y)) m + 1) = s at hs hs' hsd ⊢
    generalize x.seq (expIdx (R.bound x) m) = u at hu hu' huv hsd ap ⊢
    generalize y.seq (expIdx (R.bound y) m) = v at hv hv' huv hsd ap ⊢
    generalize (R.ofSeries S1 x * R.ofSeries S2 y + R.ofSeries S3 x * R.ofSeries S4 y).seq m = X
      at ap ⊢
    generalize addE.err (RE.envB [R.ofSeries S1 x, R.ofSeries S2 y, R.ofSeries S3 x,
      R.ofSeries S4 y]) = E at ap hm
    -- the common degree
    obtain ⟨e, he⟩ : ∃ e, e = pyE M m + deg (R.bound (x + y)) m + deg (R.bound x) m +
      deg (R.bound y) m := ⟨_, rfl⟩
    have hK0 : deg (R.bound (x + y)) m ≤ 2 * M + 2 * e := by omega
    have hK1 : deg (R.bound x) m ≤ 2 * M + 2 * e := by omega
    have hK2 : deg (R.bound y) m ≤ 2 * M + 2 * e := by omega
    have p2 := hf hu' hv' (j := m) (e := e) (by omega)
    generalize 2 * M + 2 * e = L at hK0 hK1 hK2 p2
    have hm1 : m ≤ 2 * m + 1 := by omega
    -- (0) a tail at `x + y`
    have p0 := Q.le_trans (Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (S0.tail hs (le_deg _ m) hK0)) (tm_deg_le _ m)) (invSucc_anti hm1)
    -- (1) the Lipschitz step `s ≈ u + v`
    have p1 := Q.le_trans (Q.le_trans (S0.lip hs' huv L) (Q.mul_le_mul (ofInt_nonneg _)
      (Q.le_refl _) (abs_nonneg _) hsd)) (Q.le_of_le_of_eqv (Q.le_refl _) (err4_eqv _ m))
    -- (3) four tails on the right
    have t1 := Q.le_trans (Q.le_trans (S1.tail hu (le_deg _ m) hK1) (tm_deg_le _ m))
      (invSucc_anti hm1)
    have t2 := Q.le_trans (Q.le_trans (S2.tail hv (le_deg _ m) hK2) (tm_deg_le _ m))
      (invSucc_anti hm1)
    have t3 := Q.le_trans (Q.le_trans (S3.tail hu (le_deg _ m) hK1) (tm_deg_le _ m))
      (invSucc_anti hm1)
    have t4 := Q.le_trans (Q.le_trans (S4.tail hv (le_deg _ m) hK2) (tm_deg_le _ m))
      (invSucc_anti hm1)
    have pr : ∀ {A A' B B' : Q}, Q.Le (Q.abs A) (ofInt (Cbd M : Int)) →
        Q.Le (Q.abs B') (ofInt (Cbd M : Int)) → Q.Le (Q.abs (A - A')) (invSucc m) →
        Q.Le (Q.abs (B - B')) (invSucc m) →
        Q.Le (Q.abs (A * B - A' * B')) (ofInt (Cbd M : Int) * invSucc m +
          ofInt (Cbd M : Int) * invSucc m) := fun hA hB' tA tB =>
      Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects (mul_sub_mul _ _ _ _)))
        (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add
          (Q.le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
            (Q.mul_le_mul (abs_nonneg _) hA (abs_nonneg _) tB))
          (Q.le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
            (Q.mul_le_mul (abs_nonneg _) hB' (abs_nonneg _) tA))))
    have p3 := Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects (sub_add_sub _ _ _ _)))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add
        (pr (b1 hu' L) (b2 hv' _) t1 t2) (pr (b3 hu' L) (b4 hv' _) t3 t4)))
    -- (4) `RE.approx` on the right
    have p4 := Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) ap
    have tri := Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects (sub_split5
        (S0.P s (deg (R.bound (x + y)) m)) (S0.P s L) (S0.P (u + v) L)
        (S1.P u L * S2.P v L + S3.P u L * S4.P v L)
        (S1.P u (deg (R.bound x) m) * S2.P v (deg (R.bound y) m) +
          S3.P u (deg (R.bound x) m) * S4.P v (deg (R.bound y) m)) X)))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _)
        (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _)
          (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))))))
    refine Q.le_trans (Q.le_trans tri (Q.add_le_add p0 (Q.add_le_add p1 (Q.add_le_add p2
      (Q.add_le_add p3 p4))))) (Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le
        (S := E + 8 * Cbd M + 2) (p := m) (m := j) (by omega)))
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
    first | iring | (push_cast; iring)

/-! ## `cos (x + y)` and `sin (x + y)` -/

/-- **The negated series** `−P`: the same tail and Lipschitz bounds. -/
def Series.neg (S : Series) : Series :=
  ⟨fun q K => -(S.P q K),
    fun hq _ _ hK hKL => le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans (abs_respects (neg_sub_neg _ _))
      (abs_neg _))) (S.tail hq hK hKL),
    fun ha hb K => le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans (abs_respects (neg_sub_neg _ _))
      (abs_neg _))) (S.lip ha hb K)⟩

/-- `f_{−S} = −f_S`, reading for reading. -/
theorem R.ofSeries_neg (S : Series) (x : R) : R.Eqv (R.ofSeries S.neg x) (-R.ofSeries S x) :=
  R.eqv_refl _

theorem R.neg_mul_eqv (a b : R) : R.Eqv (-a * b) (-(a * b)) :=
  RE.eqv [a, b] (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1)))
    fun v => by
      change Q.Eqv (-(v 0) * v 1) (-(v 0 * v 1))
      unfold Q.Eqv; simp only [mul_num, mul_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- **`cos (x + y) = cos x cos y − sin x sin y`.** -/
theorem R.cos_add (x y : R) :
    R.Eqv (R.cos (x + y)) (R.cos x * R.cos y + -(R.sin x * R.sin y)) :=
  R.eqv_trans (R.ofSeries_add (S0 := cosSeries) (S1 := cosSeries) (S2 := cosSeries)
      (S3 := sinSeries.neg) (S4 := sinSeries) (fun hq K => abs_cosT_le hq K)
      (fun hq K => abs_cosT_le hq K)
      (fun hq K => Q.le_of_eqv_of_le (Q.eqv_symm (abs_neg _)) (abs_sinT_le hq K))
      (fun hq K => abs_sinT_le hq K) (fun ha hb _ _ he => cos_add_small ha hb he) x y)
    (R.add_respects (R.eqv_refl (R.cos x * R.cos y))
      (R.eqv_trans (R.mul_respects (R.ofSeries_neg sinSeries x) (R.eqv_refl (R.sin y)))
        (R.neg_mul_eqv (R.sin x) (R.sin y))))

/-- **`sin (x + y) = sin x cos y + cos x sin y`.** -/
theorem R.sin_add (x y : R) :
    R.Eqv (R.sin (x + y)) (R.sin x * R.cos y + R.cos x * R.sin y) :=
  R.ofSeries_add (S0 := sinSeries) (S1 := sinSeries) (S2 := cosSeries) (S3 := cosSeries)
    (S4 := sinSeries) (fun hq K => abs_sinT_le hq K) (fun hq K => abs_cosT_le hq K)
    (fun hq K => abs_cosT_le hq K) (fun hq K => abs_sinT_le hq K)
    (fun ha hb _ _ he => sin_add_small ha hb he) x y

end TDLean.Constructive
