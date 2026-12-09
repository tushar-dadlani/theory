import TDLean.Millennium.BSDRVZC1

/-!
# Route T, milestone M1 (T1a), piece (b6), part 2: the rows `n ≥ 1` collapse to the Lambert series `qPart`

For `|Im z| ≤ (Im ω)/2` (true for every `z_{ab}`) and `n ≥ 0` put `U_n = e^{2πi(z + (n+1)ω)}`,
`V_n = e^{2πi(−z + (n+1)ω)}`; then `|U_n|, |V_n| ≤ e^{−π√3 (n + ½)}`. The row value

    hkRow z n = U_n Σ_{k ≥ 0} U_nᵏ − V_n Σ_{k ≥ 0} V_nᵏ   (= Σ_{k ≥ 1} (U_nᵏ − V_nᵏ))

is the `(n+1)`-st pair of rows `[π cot π(z + (n+1)ω) + iπ] + [π cot π(z − (n+1)ω) − iπ] = −2πi · hkRow z n` of
the Hecke sum (the `cot` side: `hk_row_cot`). **`hk_lambert`**: with explicit constants, for all `N`, `L`,

    ‖−2πi Σ_{n < N} hkRow z n − 4π qPart z (L+1)‖ ≤ 8 (224 (3/4)^{L+1} + 64 (3/4)^N),

so the double series `Σ_n Σ_k` equals the Lambert form `4π Σ_{m ≥ 1} q^m Σ_{d | m} sin 2πdz` of `IsEcal`
(**`hk_lambert_lim`**: within `1/(k+1)` from `N, L + 1 ≥ 4 (2304 (k+1) + 1)` on). The steps: the geometric row
tails (`hk_tail_alg`), the square `n, d < M` against the hyperbola `(n+1)(d+1) ≤ M` (`tri_collapse` of `CxDirMul`),
and the term identity `U_n^{d+1} − V_n^{d+1} = 2i q^{(n+1)(d+1)} sin 2π(d+1)z` (`hk_b_eq`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-- Rational identities (no `RE` layer). -/
macro "hkQ" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, rad, qhalf, qmhalf, Int.natCast_mul, Int.natCast_add,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl] <;>
    push_cast <;> ring))

/-- The rate `x = 3/4`. -/
abbrev hkx : Q := rad 3

/-! ## 1. Geometric bounds for finite sums -/

theorem hk_sub_zero (P : Cx) : Eqv (P + -ofR (R.ofQ 0)) P :=
  CE.eqv [P] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (fun _ => by hkce) (fun _ => by hkce)

theorem hk_geo_step (c p : Q) (m : Nat) :
    Q.Eqv (c * (mq (m + 1) + -(mq (m + 1) * p)) + c * p) (c * (mq (m + 1) + -(mq (m + 1) * (p * rad m)))) := by
  hkQ

/-- `‖Σ_{i<n} fᵢ‖ ≤ c (m+1)(1 − rⁿ)` for `‖fᵢ‖ ≤ c rⁱ`, `r = m/(m+1)`. -/
theorem hk_esum_geo0 {f : Nat → Cx} {c : Q} {m : Nat}
    (h : ∀ i, R.Le (norm (f i)) (R.ofQ (c * Constructive.qpw (rad m) i))) : ∀ n,
    R.Le (norm (esum f n)) (R.ofQ (c * (mq (m + 1) + -(mq (m + 1) * Constructive.qpw (rad m) n))))
  | 0 => R.le_trans norm_zero_le' (R.ofQ_le (Q.le_of_eqv (by
      change Q.Eqv 0 (c * (mq (m + 1) + -(mq (m + 1) * 1))); hkQ)))
  | n + 1 => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hk_esum_geo0 h n) (h n))
      (R.le_of_eqv (R.eqv_trans (RE.eqv [] (e1 := .add (.const (c * (mq (m + 1) + -(mq (m + 1) * Constructive.qpw (rad m) n))))
        (.const (c * Constructive.qpw (rad m) n)))
        (e2 := .const (c * (mq (m + 1) + -(mq (m + 1) * Constructive.qpw (rad m) n)) + c * Constructive.qpw (rad m) n))
        fun _ => Q.eqv_refl _) (R.ofQ_eqv (hk_geo_step c _ m)))))

/-- **`‖Σ_{i<n} fᵢ‖ ≤ c (m+1)`** for `‖fᵢ‖ ≤ c rⁱ`, `c ≥ 0`. -/
theorem hk_esum_geo {f : Nat → Cx} {c : Q} (hc : Q.Le 0 c) {m : Nat}
    (h : ∀ i, R.Le (norm (f i)) (R.ofQ (c * Constructive.qpw (rad m) i))) (n : Nat) :
    R.Le (norm (esum f n)) (R.ofQ (c * mq (m + 1))) :=
  R.le_trans (hk_esum_geo0 h n) (R.ofQ_le (Q.mul_le_mul_left' hc (sub_le_self'
    (mul_nonneg (ofInt_nonneg _) (qpw_nonneg m n)))))

theorem hk_qpw_add (q : Q) (a : Nat) : ∀ b,
    Q.Eqv (Constructive.qpw q (a + b)) (Constructive.qpw q a * Constructive.qpw q b)
  | 0 => by change Q.Eqv (Constructive.qpw q a) (Constructive.qpw q a * 1); hkQ
  | b + 1 => by
    change Q.Eqv (Constructive.qpw q (a + b) * q) (Constructive.qpw q a * (Constructive.qpw q b * q))
    have e := hk_qpw_add q a b
    generalize Constructive.qpw q (a + b) = A at e ⊢
    generalize Constructive.qpw q a = B at e ⊢
    generalize Constructive.qpw q b = C at e ⊢
    exact Q.eqv_trans (Q.mul_respects e (Q.eqv_refl q)) (by hkQ)

theorem hk_qpw_le {m a b : Nat} (h : a ≤ b) : Q.Le (Constructive.qpw (rad m) b) (Constructive.qpw (rad m) a) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  exact qpw_anti m a d

/-! ## 2. `‖S‖` for the geometric limit -/

theorem hk_psum_norm {u : Cx} {B m : Nat} (h : hkGeoH u B m) (N : Nat) :
    R.Le (norm (psumN (fun _ => ofR (R.ofQ 1)) u N)) (R.ofQ (mq (B * (m + 2)))) := by
  have h0 : R.Le (norm (psumN (fun _ => ofR (R.ofQ 1)) u 0)) (R.ofQ (mq B * Constructive.qpw (rad m) 0)) := h 0
  have h1 := rad_close h (Nat.zero_le N)
  have hsp : Eqv (psumN (fun _ => ofR (R.ofQ 1)) u N) ((psumN (fun _ => ofR (R.ofQ 1)) u N + -psumN (fun _ => ofR (R.ofQ 1)) u 0)
      + psumN (fun _ => ofR (R.ofQ 1)) u 0) :=
    CE.eqv [psumN (fun _ => ofR (R.ofQ 1)) u N, psumN (fun _ => ofR (R.ofQ 1)) u 0] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (fun _ => by hkce) (fun _ => by hkce)
  refine R.le_trans (R.le_of_eqv_of_le (norm_respects hsp) (R.le_trans (norm_add_le _ _) (R.add_le_add h1 h0))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (ofInt ((B * (m + 1) : Nat) : Int) * Constructive.qpw (rad m) (0 + 1)))
    (.const (mq B * Constructive.qpw (rad m) 0)))
    (e2 := .const (ofInt ((B * (m + 1) : Nat) : Int) * Constructive.qpw (rad m) (0 + 1) + mq B * Constructive.qpw (rad m) 0))
    fun _ => Q.eqv_refl _)) (R.ofQ_le ?_)
  have e1 : Q.Le (Constructive.qpw (rad m) (0 + 1)) 1 := qpw_anti m 0 1
  have e0 : Q.Eqv (Constructive.qpw (rad m) 0) 1 := Q.eqv_refl _
  generalize Constructive.qpw (rad m) (0 + 1) = p at e1 ⊢
  refine Q.le_trans (Q.add_le_add (Q.mul_le_mul_left' (ofInt_nonneg _) e1) (Q.le_of_eqv (Q.eqv_refl _))) (Q.le_of_eqv ?_)
  change Q.Eqv (ofInt ((B * (m + 1) : Nat) : Int) * 1 + mq B * 1) (mq (B * (m + 2)))
  hkQ

/-- **`‖Σ uⁿ‖ ≤ B (m+2)`.** -/
theorem hkS_norm {u : Cx} {B m : Nat} (h : hkGeoH u B m) : R.Le (norm (hkS u h)) (R.ofQ (mq (B * (m + 2)))) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have hs := hkS_spec h k (radμ B m k) (Nat.le_refl _)
  have hp := hk_psum_norm h (radμ B m k)
  generalize psumN (fun _ => ofR (R.ofQ 1)) u (radμ B m k) = P at hs hp
  generalize hkS u h = S at hs ⊢
  have hsp : Eqv S ((S + -P) + P) :=
    CE.eqv [S, P] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (fun _ => by hkce) (fun _ => by hkce)
  refine R.le_of_eqv_of_le (norm_respects hsp) ?_
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_sub_comm _ _) hs) hp)
    (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k)) (.const (mq (B * (m + 2)))))
    (e2 := .add (.const (mq (B * (m + 2)))) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun _ => by hkq

/-! ## 3. The rows and their term bounds -/

/-- `U_n = e^{2πi(z + (n+1)ω)}` (and `V_n = hkU (−z) n`). -/
abbrev hkU (z : Cx) (n : Nat) : Cx := exp (c2pi * (z + ofR (R.ofQ (mq (n + 1))) * Wc))

/-- One side of the strip: `Im z ≥ −(Im ω)/2`. -/
abbrev hkLow (z : Cx) : Prop := R.Le (-(R.ofQ qhalf * Wc.im)) z.im

/-- **The strip** `|Im z| ≤ (Im ω)/2`. -/
abbrev hkStrip (z : Cx) : Prop := hkLow z ∧ R.Le z.im (R.ofQ qhalf * Wc.im)

theorem hk_low_neg {z : Cx} (h : R.Le z.im (R.ofQ qhalf * Wc.im)) : hkLow (-z) := R.neg_le_neg h

/-- `h = π Im ω / 2`, so `|U_n|ᵏ ≤ e^{−2k(2n+1) h}`. -/
abbrev hkh : R := R.ofQ qhalf * (R.pi * Wc.im)

theorem hk_pi_nn : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi

theorem hk_h_ge : R.Le (R.ofQ (invSucc 2)) hkh := by
  have h1 : R.Le (R.ofQ 2 * R.ofQ qthird) (R.pi * Wc.im) :=
    R.le_trans (R.mul_le_mul_nonneg R.two_le_pi (R.ofQ_le (by unfold Q.Le qthird; decide)))
      (R.mul_le_mul_left' hk_pi_nn hk_Wc_im)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 2))
    (e2 := .mul (.const qhalf) (.mul (.const 2) (.const qthird))) fun _ => by unfold qthird; hkq)) ?_
  exact R.mul_le_mul_ofQ (by unfold Q.Le qhalf; decide) h1

theorem hk_exp_h : R.Le (R.exp (-hkh)) (R.ofQ hkx) := hk_exp_rad hk_h_ge

theorem hk_c2pi_re (w : Cx) : R.Eqv (c2pi * w).re (-(R.ofQ 2 * R.pi * w.im)) :=
  RE.eqv [R.pi, w.re, w.im] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const 2) (.var 0)) (.var 2))))
    (e2 := .neg (.mul (.mul (.const 2) (.var 0)) (.var 2))) fun _ => by hkq

theorem hk_shift_im (z : Cx) (q : Q) : R.Eqv (z + ofR (R.ofQ q) * Wc).im (z.im + R.ofQ q * Wc.im) :=
  RE.eqv [z.im, Wc.re, Wc.im] (e1 := .add (.var 0) (.add (.mul (.const q) (.var 2)) (.mul (.const 0) (.var 1))))
    (e2 := .add (.var 0) (.mul (.const q) (.var 2))) fun _ => by hkq

theorem hk_re_le {z : Cx} (hz : hkLow z) (n k : Nat) :
    R.Le (R.ofQ (mq k) * (-(R.ofQ 2 * R.pi * (z.im + R.ofQ (mq (n + 1)) * Wc.im))))
      (R.ofQ (mq (2 * k * (2 * n + 1))) * -hkh) := by
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg (2 * k))) hk_pi_nn)
    (R.sub_nonneg hz)) ?_)
  exact RE.eqv [R.pi, z.im, Wc.im]
    (e1 := .mul (.mul (.const (mq (2 * k))) (.var 0)) (.add (.var 1) (.neg (.neg (.mul (.const qhalf) (.var 2))))))
    (e2 := .add (.mul (.const (mq (2 * k * (2 * n + 1)))) (.neg (.mul (.const qhalf) (.mul (.var 0) (.var 2)))))
      (.neg (.mul (.const (mq k)) (.neg (.mul (.mul (.const 2) (.var 0)) (.add (.var 1) (.mul (.const (mq (n + 1))) (.var 2))))))))
    fun _ => by hkq

/-- **`‖U_nᵏ‖ ≤ 2 (3/4)^{2k(2n+1)}`.** -/
theorem hk_powU {z : Cx} (hz : hkLow z) (n k : Nat) :
    R.Le (norm (pow (hkU z n) k)) (R.ofQ (mq 2 * Constructive.qpw hkx (2 * k * (2 * n + 1)))) := by
  have hre : R.Le (ofR (R.ofQ (mq k)) * (c2pi * (z + ofR (R.ofQ (mq (n + 1))) * Wc))).re
      (R.ofQ (mq (2 * k * (2 * n + 1))) * -hkh) :=
    R.le_of_eqv_of_le (R.eqv_trans (hk_re_nat k _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (hk_c2pi_re _)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) (hk_shift_im _ _)))))) (hk_re_le hz n k)
  refine R.le_of_eqv_of_le (norm_respects (pow_exp _ k)) (R.le_trans (norm_exp_le2 _)
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg 2) (R.le_trans (R.exp_mono hre)
      (hk_exp_nat (rad_nonneg 3) hk_exp_h _))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (Constructive.qpw hkx (2 * k * (2 * n + 1)))))
    (e2 := .const (mq 2 * Constructive.qpw hkx (2 * k * (2 * n + 1)))) fun _ => Q.eqv_refl _

theorem hk_le_K (k n : Nat) : k ≤ 2 * k * (2 * n + 1) := by
  have h := Nat.mul_le_mul_left k (show 1 ≤ 2 * (2 * n + 1) by omega)
  rw [Nat.mul_one] at h
  exact Nat.le_trans h (Nat.le_of_eq (by ring))

/-- The term bound of `Σ U_nᵏ`: `hkGeoH U_n 2 3`. -/
theorem hkGeoH_U {z : Cx} (hz : hkLow z) (n : Nat) : hkGeoH (hkU z n) 2 3 := fun k =>
  R.le_of_eqv_of_le (norm_respects (one_mul_eqv _)) (R.le_trans (hk_powU hz n k)
    (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _) (hk_qpw_le (hk_le_K k n)))))

/-- **The row value** `U_n Σ U_nᵏ − V_n Σ V_nᵏ` `= Σ_{k ≥ 1} (U_nᵏ − V_nᵏ)`. -/
def hkRow (z : Cx) (hz : hkStrip z) (n : Nat) : Cx :=
  hkU z n * hkS _ (hkGeoH_U hz.1 n) + -(hkU (-z) n * hkS _ (hkGeoH_U (hk_low_neg hz.2) n))

/-- The double-series term `U_n^{d+1} − V_n^{d+1}`. -/
def hkB (z : Cx) (n d : Nat) : Cx := pow (hkU z n) (d + 1) + -pow (hkU (-z) n) (d + 1)

/-! ## 4. Row tails -/

theorem hk_E_alg (u : Cx) : ∀ M,
    Eqv ((ofR (R.ofQ 1) + -u) * esum (fun d => pow u (d + 1)) M) (u + -pow u (M + 1))
  | 0 => CE.eqv [u] (e1 := .mul (.add (.const 1) (.neg (.var 0))) (.const 0))
      (e2 := .add (.var 0) (.neg (.mul (.const 1) (.var 0)))) (fun _ => by hkce) (fun _ => by hkce)
  | M + 1 => by
    have e := hk_E_alg u M
    change Eqv ((ofR (R.ofQ 1) + -u) * (esum (fun d => pow u (d + 1)) M + pow u (M + 1))) (u + -(pow u (M + 1) * u))
    generalize esum (fun d => pow u (d + 1)) M = E at e ⊢
    generalize pow u (M + 1) = P at e ⊢
    refine eqv_trans (CE.eqv [u, E, P] (e1 := .mul (.add (.const 1) (.neg (.var 0))) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1)) (.mul (.add (.const 1) (.neg (.var 0))) (.var 2)))
      (fun _ => by hkce) (fun _ => by hkce)) ?_
    refine eqv_trans (add_respects e (eqv_refl _)) ?_
    exact CE.eqv [u, P] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.mul (.add (.const 1) (.neg (.var 0))) (.var 1)))
      (e2 := .add (.var 0) (.neg (.mul (.var 1) (.var 0)))) (fun _ => by hkce) (fun _ => by hkce)

/-- **The geometric tail**: `uS − Σ_{d<M} u^{d+1} = u^{M+1} S` when `(1 − u)S = 1`. -/
theorem hk_tail_alg {u S : Cx} (hS : Eqv ((ofR (R.ofQ 1) + -u) * S) (ofR (R.ofQ 1))) (M : Nat) :
    Eqv (u * S + -esum (fun d => pow u (d + 1)) M) (pow u (M + 1) * S) := by
  have e := hk_E_alg u M
  generalize esum (fun d => pow u (d + 1)) M = E at e ⊢
  generalize pow u (M + 1) = P at e ⊢
  refine eqv_trans (CE.eqv [u * S + -E] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) (fun _ => by hkce) (fun _ => by hkce)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_symm hS)) ?_
  refine eqv_trans (CE.eqv [u, S, E] (e1 := .mul (.add (.mul (.var 0) (.var 1)) (.neg (.var 2))) (.mul (.add (.const 1) (.neg (.var 0))) (.var 1)))
    (e2 := .mul (.add (.mul (.var 0) (.mul (.add (.const 1) (.neg (.var 0))) (.var 1))) (.neg (.mul (.add (.const 1) (.neg (.var 0))) (.var 2)))) (.var 1))
    (fun _ => by hkce) (fun _ => by hkce)) ?_
  refine eqv_trans (mul_respects (add_respects (mul_respects (eqv_refl u) hS) (neg_respects e)) (eqv_refl S)) ?_
  exact mul_respects (CE.eqv [u, P] (e1 := .add (.mul (.var 0) (.const 1)) (.neg (.add (.var 0) (.neg (.var 1)))))
    (e2 := .var 1) (fun _ => by hkce) (fun _ => by hkce)) (eqv_refl S)

theorem hk_esum_sub (a b : Nat → Cx) : ∀ M, Eqv (esum (fun i => a i + -b i) M) (esum a M + -esum b M)
  | 0 => CE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) (fun _ => by hkce) (fun _ => by hkce)
  | M + 1 => by
    have e := hk_esum_sub a b M
    change Eqv (esum (fun i => a i + -b i) M + (a M + -b M)) ((esum a M + a M) + -(esum b M + b M))
    refine eqv_trans (add_respects e (eqv_refl _)) ?_
    exact CE.eqv [esum a M, esum b M, a M, b M] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 3))))
      (e2 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3)))) (fun _ => by hkce) (fun _ => by hkce)

theorem hk_K_ge (n M : Nat) : n + M ≤ 2 * (M + 1) * (2 * n + 1) := by
  have : 2 * (M + 1) * (2 * n + 1) = 4 * (M * n) + 2 * M + 4 * n + 2 := by ring
  omega

/-- **One row tail**: `‖Row_n − Σ_{d<M} (U_n^{d+1} − V_n^{d+1})‖ ≤ 40 (3/4)^{n+M}`. -/
theorem hk_row_tail {z : Cx} (hz : hkStrip z) (n M : Nat) :
    R.Le (norm (hkRow z hz n + -esum (hkB z n) M)) (R.ofQ (mq 40 * Constructive.qpw hkx (n + M))) := by
  have tU := hk_tail_alg (hkS_inv (hkGeoH_U hz.1 n)) M
  have tV := hk_tail_alg (hkS_inv (hkGeoH_U (hk_low_neg hz.2) n)) M
  have bU := hk_powU hz.1 n (M + 1)
  have bV := hk_powU (hk_low_neg hz.2) n (M + 1)
  have sU := hkS_norm (hkGeoH_U hz.1 n)
  have sV := hkS_norm (hkGeoH_U (hk_low_neg hz.2) n)
  have hsum := hk_esum_sub (fun d => pow (hkU z n) (d + 1)) (fun d => pow (hkU (-z) n) (d + 1)) M
  have hq : Q.Le (Constructive.qpw hkx (2 * (M + 1) * (2 * n + 1))) (Constructive.qpw hkx (n + M)) := hk_qpw_le (hk_K_ge n M)
  unfold hkRow hkB
  generalize hkS _ (hkGeoH_U hz.1 n) = SU at tU sU
  generalize hkS _ (hkGeoH_U (hk_low_neg hz.2) n) = SV at tV sV
  generalize esum (fun d => pow (hkU z n) (d + 1)) M = EU at tU hsum
  generalize esum (fun d => pow (hkU (-z) n) (d + 1)) M = EV at tV hsum
  generalize esum (fun d => pow (hkU z n) (d + 1) + -pow (hkU (-z) n) (d + 1)) M = EB at hsum ⊢
  generalize pow (hkU z n) (M + 1) = PU at tU bU
  generalize pow (hkU (-z) n) (M + 1) = PV at tV bV
  have hp0 : Q.Le 0 (Constructive.qpw hkx (2 * (M + 1) * (2 * n + 1))) := qpw_nonneg' (rad_nonneg 3) _
  generalize Constructive.qpw hkx (2 * (M + 1) * (2 * n + 1)) = p at bU bV hq hp0
  generalize hkU z n = U at tU
  generalize hkU (-z) n = V at tV
  have e : Eqv (U * SU + -(V * SV) + -EB) ((U * SU + -EU) + -(V * SV + -EV)) := by
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects hsum)) ?_
    exact CE.eqv [U * SU, V * SV, EU, EV] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 2) (.neg (.var 3)))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 3))))) (fun _ => by hkce) (fun _ => by hkce)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans e (add_respects tU (neg_respects tV)))) ?_
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (norm_mul_le_of bU)
    (R.le_of_eqv_of_le (norm_neg _) (norm_mul_le_of bV))) ?_)
  refine R.le_trans (R.add_le_add (R.mul_le_mul_ofQ (mul_nonneg (ofInt_nonneg _) hp0) sU)
    (R.mul_le_mul_ofQ (mul_nonneg (ofInt_nonneg _) hp0) sV)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (mq 2 * p)) (.const (mq (2 * (3 + 2)))))
    (.mul (.const (mq 2 * p)) (.const (mq (2 * (3 + 2))))))
    (e2 := .const (mq 40 * p)) fun _ => by hkq)) (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _) hq))

/-! ## 5. The square against the hyperbola -/

theorem hk_qpw_split (c : Q) (a b : Nat) :
    Q.Eqv (c * Constructive.qpw hkx (a + b)) ((c * Constructive.qpw hkx a) * Constructive.qpw hkx b) := by
  refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl c) (hk_qpw_add hkx a b)) ?_
  generalize Constructive.qpw hkx a = A
  generalize Constructive.qpw hkx b = B
  hkQ

/-- **All rows' tails**: `‖Σ_{n<N} Row_n − Σ_{n<N} Σ_{d<M} B_{nd}‖ ≤ 160 (3/4)^M`. -/
theorem hk_rows_tail {z : Cx} (hz : hkStrip z) (N M : Nat) :
    R.Le (norm (esum (hkRow z hz) N + -esum (fun n => esum (hkB z n) M) N))
      (R.ofQ ((mq 40 * Constructive.qpw hkx M) * mq (3 + 1))) := by
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (hk_esum_sub _ _ N))) (hk_esum_geo
    (mul_nonneg (ofInt_nonneg _) (qpw_nonneg' (rad_nonneg 3) _)) (fun n => ?_) N)
  refine R.le_trans (hk_row_tail hz n M) (R.ofQ_le (Q.le_of_eqv ?_))
  refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (show Q.Eqv (Constructive.qpw hkx (n + M)) (Constructive.qpw hkx (M + n)) by
    rw [Nat.add_comm]; exact Q.eqv_refl _)) (hk_qpw_split _ M n)

/-- `‖B_{nd}‖ ≤ 4 (3/4)^{2(d+1)(2n+1)}`. -/
theorem hk_B_bd {z : Cx} (hz : hkStrip z) (n d : Nat) :
    R.Le (norm (hkB z n d)) (R.ofQ (mq 4 * Constructive.qpw hkx (2 * (d + 1) * (2 * n + 1)))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hk_powU hz.1 n (d + 1))
    (R.le_of_eqv_of_le (norm_neg _) (hk_powU (hk_low_neg hz.2) n (d + 1)))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq 2 * Constructive.qpw hkx (2 * (d + 1) * (2 * n + 1))))
        (.const (mq 2 * Constructive.qpw hkx (2 * (d + 1) * (2 * n + 1)))))
      (e2 := .const (mq 4 * Constructive.qpw hkx (2 * (d + 1) * (2 * n + 1)))) fun _ => by hkq)))

theorem hk_K_expand (n d : Nat) : 2 * (d + 1) * (2 * n + 1) = (n + 1) * (d + 1) + 3 * (n * d) + 3 * n + d + 1 := by ring

theorem hk_cond_out {z : Cx} (hz : hkStrip z) (M n d : Nat) :
    R.Le (norm (cond (decide ¬((n + 1) * (d + 1) ≤ M)) (hkB z n d) (ofR (R.ofQ 0))))
      (R.ofQ ((mq 4 * Constructive.qpw hkx (M + n)) * Constructive.qpw hkx d)) := by
  have h0 : Q.Le 0 ((mq 4 * Constructive.qpw hkx (M + n)) * Constructive.qpw hkx d) :=
    mul_nonneg (mul_nonneg (ofInt_nonneg _) (qpw_nonneg' (rad_nonneg 3) _)) (qpw_nonneg' (rad_nonneg 3) _)
  by_cases h : (n + 1) * (d + 1) ≤ M
  · rw [decide_eq_false (fun h' => h' h)]
    exact R.le_trans norm_zero_le' (R.ofQ_le h0)
  · rw [decide_eq_true h]
    have hK : M + n + d ≤ 2 * (d + 1) * (2 * n + 1) := by
      rw [hk_K_expand]; generalize (n + 1) * (d + 1) = P at h; generalize n * d = X; omega
    exact R.le_trans (hk_B_bd hz n d) (R.ofQ_le (Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) (hk_qpw_le hK))
      (Q.le_of_eqv (hk_qpw_split _ _ _))))

theorem hk_cond_in {z : Cx} (hz : hkStrip z) (M n d : Nat) :
    R.Le (norm (cond (decide ((n + 1) * (d + 1) ≤ M)) (hkB z n d) (ofR (R.ofQ 0))))
      (R.ofQ ((mq 4 * Constructive.qpw hkx n) * Constructive.qpw hkx d)) := by
  have h0 : Q.Le 0 ((mq 4 * Constructive.qpw hkx n) * Constructive.qpw hkx d) :=
    mul_nonneg (mul_nonneg (ofInt_nonneg _) (qpw_nonneg' (rad_nonneg 3) _)) (qpw_nonneg' (rad_nonneg 3) _)
  by_cases h : (n + 1) * (d + 1) ≤ M
  · rw [decide_eq_true h]
    have hK : n + d ≤ 2 * (d + 1) * (2 * n + 1) := by
      rw [hk_K_expand]; generalize (n + 1) * (d + 1) = P; generalize n * d = X; omega
    exact R.le_trans (hk_B_bd hz n d) (R.ofQ_le (Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) (hk_qpw_le hK))
      (Q.le_of_eqv (hk_qpw_split _ _ _))))
  · rw [decide_eq_false h]
    exact R.le_trans norm_zero_le' (R.ofQ_le h0)

/-- **The hyperbola part** `H(N, M) = Σ_{n<N} Σ_{d<M} [(n+1)(d+1) ≤ M] B_{nd}`. -/
def hkH (z : Cx) (N M : Nat) : Cx :=
  esum (fun n => esum (fun d => cond (decide ((n + 1) * (d + 1) ≤ M)) (hkB z n d) (ofR (R.ofQ 0))) M) N

/-- **Square minus hyperbola**: `‖Σ_{n<N} Σ_{d<M} B_{nd} − H(N, M)‖ ≤ 64 (3/4)^M`. -/
theorem hk_rect_hyp {z : Cx} (hz : hkStrip z) (N M : Nat) :
    R.Le (norm (esum (fun n => esum (hkB z n) M) N + -hkH z N M))
      (R.ofQ (((mq 4 * Constructive.qpw hkx M) * mq (3 + 1)) * mq (3 + 1))) := by
  have hrow : ∀ n, Eqv (esum (hkB z n) M + -esum (fun d => cond (decide ((n + 1) * (d + 1) ≤ M)) (hkB z n d) (ofR (R.ofQ 0))) M)
      (esum (fun d => cond (decide ¬((n + 1) * (d + 1) ≤ M)) (hkB z n d) (ofR (R.ofQ 0))) M) := fun n => by
    refine eqv_trans (add_respects (eqv_trans (esum_congr (fun d _ => cond_split ((n + 1) * (d + 1) ≤ M) (hkB z n d)) M
      (Nat.le_refl _)) (esum_plus _ _ M)) (eqv_refl _)) ?_
    exact CE.eqv [esum (fun d => cond (decide ((n + 1) * (d + 1) ≤ M)) (hkB z n d) (ofR (R.ofQ 0))) M,
      esum (fun d => cond (decide ¬((n + 1) * (d + 1) ≤ M)) (hkB z n d) (ofR (R.ofQ 0))) M]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) (fun _ => by hkce) (fun _ => by hkce)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (eqv_symm (hk_esum_sub _ _ N))
    (esum_congr (fun n _ => hrow n) N (Nat.le_refl _)))) ?_
  refine hk_esum_geo (mul_nonneg (mul_nonneg (ofInt_nonneg _) (qpw_nonneg' (rad_nonneg 3) _)) (ofInt_nonneg _)) (fun n => ?_) N
  refine R.le_trans (hk_esum_geo (mul_nonneg (ofInt_nonneg _) (qpw_nonneg' (rad_nonneg 3) _)) (hk_cond_out hz M n) M)
    (R.ofQ_le (Q.le_of_eqv ?_))
  refine Q.eqv_trans (Q.mul_respects (hk_qpw_split _ M n) (Q.eqv_refl _)) ?_
  generalize Constructive.qpw hkx M = A
  generalize Constructive.qpw hkx n = B
  hkQ

/-- One hyperbola row. -/
abbrev hkRowH (z : Cx) (M n : Nat) : Cx :=
  esum (fun d => cond (decide ((n + 1) * (d + 1) ≤ M)) (hkB z n d) (ofR (R.ofQ 0))) M

theorem hk_rowH_bd {z : Cx} (hz : hkStrip z) (M n : Nat) :
    R.Le (norm (hkRowH z M n)) (R.ofQ ((mq 16 * Constructive.qpw hkx 0) * Constructive.qpw hkx n)) :=
  R.le_trans (hk_esum_geo (mul_nonneg (ofInt_nonneg _) (qpw_nonneg' (rad_nonneg 3) _)) (hk_cond_in hz M n) M)
    (R.ofQ_le (Q.le_of_eqv (by
      change Q.Eqv ((mq 4 * Constructive.qpw hkx n) * mq (3 + 1)) ((mq 16 * 1) * Constructive.qpw hkx n)
      generalize Constructive.qpw hkx n = B
      hkQ)))

theorem hk_rowH_zero (z : Cx) {M n : Nat} (hn : M ≤ n) : Eqv (hkRowH z M n) (ofR (R.ofQ 0)) :=
  esum_zero (fun d _ => by
    have : n + 1 ≤ (n + 1) * (d + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
    rw [decide_eq_false (by omega)]; exact eqv_refl _) M (Nat.le_refl _)

/-- **Rows beyond `N`**: `‖H(N, M) − H(M, M)‖ ≤ 64 (3/4)^N`. -/
theorem hk_H_NM {z : Cx} (hz : hkStrip z) (N M : Nat) :
    R.Le (norm (hkH z N M + -hkH z M M)) (R.ofQ (((mq 16 * Constructive.qpw hkx 0) * Constructive.qpw hkx N) * mq (3 + 1))) := by
  have h0 : Q.Le 0 (((mq 16 * Constructive.qpw hkx 0) * Constructive.qpw hkx N) * mq (3 + 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (ofInt_nonneg _) (qpw_nonneg' (rad_nonneg 3) _)) (qpw_nonneg' (rad_nonneg 3) _)) (ofInt_nonneg _)
  rcases Nat.le_total N M with h | h
  · obtain ⟨t, ht⟩ : ∃ t, M = N + t := ⟨M - N, by omega⟩
    have e : Eqv (hkH z N M + -hkH z M M) (-esum (fun i => hkRowH z M (N + i)) t) := by
      unfold hkH
      conv => lhs; rw [show esum (fun n => hkRowH z M n) M = esum (fun n => hkRowH z M n) (N + t) by rw [← ht]]
      refine eqv_trans (add_respects (eqv_refl _) (neg_respects (esum_add _ N t))) ?_
      exact CE.eqv [esum (fun n => hkRowH z M n) N, esum (fun i => hkRowH z M (N + i)) t]
        (e1 := .add (.var 0) (.neg (.add (.var 0) (.var 1)))) (e2 := .neg (.var 1)) (fun _ => by hkce) (fun _ => by hkce)
    refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects e) (norm_neg _)) ?_
    refine hk_esum_geo (mul_nonneg (mul_nonneg (ofInt_nonneg _) (qpw_nonneg' (rad_nonneg 3) _)) (qpw_nonneg' (rad_nonneg 3) _))
      (fun i => R.le_trans (hk_rowH_bd hz M (N + i)) (R.ofQ_le (Q.le_of_eqv (hk_qpw_split _ _ _)))) t
  · obtain ⟨t, ht⟩ : ∃ t, N = M + t := ⟨N - M, by omega⟩
    have e : Eqv (hkH z N M + -hkH z M M) (ofR (R.ofQ 0)) := by
      unfold hkH
      rw [ht]
      refine eqv_trans (add_respects (esum_tail (fun i hi => hk_rowH_zero z hi) t) (eqv_refl _)) ?_
      exact CE.eqv [esum (fun n => hkRowH z M n) M] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
        (fun _ => by hkce) (fun _ => by hkce)
    exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans norm_zero_le' (R.ofQ_le h0))

/-! ## 6. The term identity and the Lambert form -/

/-- `q^N sin 2π(d+1)z`, the summand of `qPart`. -/
abbrev hkT (z : Cx) (N d : Nat) : Cx :=
  exp (c2pi * Wc * ofR (R.ofQ (mq N))) * sin (ofR (R.ofQ (mq 2) * R.pi * R.ofQ (mq (d + 1))) * z)

theorem hk_ofR_mul (x y : R) : Eqv (ofR (x * y)) (ofR x * ofR y) :=
  ⟨RE.eqv [x, y] (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
      fun _ => by hkq,
    RE.eqv [x, y] (e1 := .const 0) (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) fun _ => by hkq⟩

theorem hk_t_eq (d : Nat) :
    Eqv (ofR (R.ofQ (mq 2) * R.pi * R.ofQ (mq (d + 1)))) (ofR (R.ofQ (mq 2)) * piC * ofR (R.ofQ (mq (d + 1)))) :=
  eqv_trans (hk_ofR_mul _ _) (mul_respects (hk_ofR_mul _ _) (eqv_refl _))

theorem hk_exp_arg (z : Cx) (n d : Nat) :
    Eqv (ofR (R.ofQ (mq (d + 1))) * (c2pi * (z + ofR (R.ofQ (mq (n + 1))) * Wc)))
      (c2pi * Wc * ofR (R.ofQ (mq ((n + 1) * (d + 1)))) + I * (ofR (R.ofQ (mq 2) * R.pi * R.ofQ (mq (d + 1))) * z)) := by
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects hk_c2pi (eqv_refl _))) (eqv_trans ?_
    (eqv_symm (add_respects (mul_respects (mul_respects hk_c2pi (eqv_refl _)) (eqv_refl _))
      (mul_respects (eqv_refl _) (mul_respects (hk_t_eq d) (eqv_refl _))))))
  exact CE.eqv [piC, z, Wc]
    (e1 := .mul (.const (mq (d + 1))) (.mul (.mul (.const 2) (.mul .ci (.var 0))) (.add (.var 1) (.mul (.const (mq (n + 1))) (.var 2)))))
    (e2 := .add (.mul (.mul (.mul (.const 2) (.mul .ci (.var 0))) (.var 2)) (.const (mq ((n + 1) * (d + 1)))))
      (.mul .ci (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (d + 1)))) (.var 1))))
    (fun _ => by hkce) (fun _ => by hkce)

theorem hk_exp_arg' (z : Cx) (n d : Nat) :
    Eqv (ofR (R.ofQ (mq (d + 1))) * (c2pi * (-z + ofR (R.ofQ (mq (n + 1))) * Wc)))
      (c2pi * Wc * ofR (R.ofQ (mq ((n + 1) * (d + 1)))) + -I * (ofR (R.ofQ (mq 2) * R.pi * R.ofQ (mq (d + 1))) * z)) := by
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects hk_c2pi (eqv_refl _))) (eqv_trans ?_
    (eqv_symm (add_respects (mul_respects (mul_respects hk_c2pi (eqv_refl _)) (eqv_refl _))
      (mul_respects (eqv_refl _) (mul_respects (hk_t_eq d) (eqv_refl _))))))
  exact CE.eqv [piC, z, Wc]
    (e1 := .mul (.const (mq (d + 1))) (.mul (.mul (.const 2) (.mul .ci (.var 0))) (.add (.neg (.var 1)) (.mul (.const (mq (n + 1))) (.var 2)))))
    (e2 := .add (.mul (.mul (.mul (.const 2) (.mul .ci (.var 0))) (.var 2)) (.const (mq ((n + 1) * (d + 1)))))
      (.mul (.neg .ci) (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (d + 1)))) (.var 1))))
    (fun _ => by hkce) (fun _ => by hkce)

/-- **The term identity** `U_n^{d+1} − V_n^{d+1} = 2i q^{(n+1)(d+1)} sin 2π(d+1)z`. -/
theorem hk_b_eq (z : Cx) (n d : Nat) : Eqv (hkB z n d) ((ofR (R.ofQ 2) * I) * hkT z ((n + 1) * (d + 1)) d) := by
  have hU : Eqv (pow (hkU z n) (d + 1)) (exp (c2pi * Wc * ofR (R.ofQ (mq ((n + 1) * (d + 1))))) *
      exp (I * (ofR (R.ofQ (mq 2) * R.pi * R.ofQ (mq (d + 1))) * z))) :=
    eqv_trans (pow_exp _ _) (eqv_trans (exp_respects (hk_exp_arg z n d)) (exp_add _ _))
  have hV : Eqv (pow (hkU (-z) n) (d + 1)) (exp (c2pi * Wc * ofR (R.ofQ (mq ((n + 1) * (d + 1))))) *
      exp (-I * (ofR (R.ofQ (mq 2) * R.pi * R.ofQ (mq (d + 1))) * z))) :=
    eqv_trans (pow_exp _ _) (eqv_trans (exp_respects (hk_exp_arg' z n d)) (exp_add _ _))
  unfold hkB
  refine eqv_trans (add_respects hU (neg_respects hV)) (eqv_symm ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects hk_mhalfI (eqv_refl _)))) ?_
  exact CE.eqv [exp (c2pi * Wc * ofR (R.ofQ (mq ((n + 1) * (d + 1))))), exp (I * (ofR (R.ofQ (mq 2) * R.pi * R.ofQ (mq (d + 1))) * z)),
      exp (-I * (ofR (R.ofQ (mq 2) * R.pi * R.ofQ (mq (d + 1))) * z))]
    (e1 := .mul (.mul (.const 2) .ci) (.mul (.var 0) (.mul (.mul (.const qmhalf) .ci) (.add (.var 1) (.neg (.var 2))))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (fun _ => by hkce) (fun _ => by hkce)

theorem hk_cond_congr {b : Bool} {x y : Cx} (h : Eqv x y) :
    Eqv (cond b x (ofR (R.ofQ 0))) (cond b y (ofR (R.ofQ 0))) := by
  cases b
  · exact eqv_refl _
  · exact h

theorem hk_cond_mul (b : Bool) (c y : Cx) :
    Eqv (cond b (c * y) (ofR (R.ofQ 0))) (c * cond b y (ofR (R.ofQ 0))) := by
  cases b
  · exact eqv_symm (mul_zero_eqv c)
  · exact eqv_refl _

theorem hk_H_eq (z : Cx) (N M : Nat) :
    Eqv (hkH z N M) ((ofR (R.ofQ 2) * I) * esum (fun n => esum (fun d =>
      cond (decide ((n + 1) * (d + 1) ≤ M)) (hkT z ((n + 1) * (d + 1)) d) (ofR (R.ofQ 0))) M) N) := by
  unfold hkH
  refine eqv_trans (esum_congr (fun n _ => eqv_trans (esum_congr (fun d _ =>
    eqv_trans (hk_cond_congr (hk_b_eq z n d)) (hk_cond_mul _ _ _)) M (Nat.le_refl _)) (esum_smul _ _ M)) N (Nat.le_refl _)) ?_
  exact esum_smul _ _ N

/-- For fixed `m`, `d`: `Σ_n [(n+1)(d+1) = m+1] q^{(n+1)(d+1)} s_d = q^{m+1} [d+1 ∣ m+1] s_d`. -/
theorem hk_div_row (z : Cx) (m d : Nat) :
    Eqv (esum (fun n => cond (decide ((n + 1) * (d + 1) = m + 1)) (hkT z ((n + 1) * (d + 1)) d) (ofR (R.ofQ 0))) (m + 1))
      (exp (c2pi * Wc * ofR (R.ofQ (mq (m + 1)))) * (if (m + 1) % (d + 1) = 0 then
        sin (ofR (R.ofQ (mq 2) * R.pi * R.ofQ (mq (d + 1))) * z) else ofR (R.ofQ 0))) := by
  by_cases h : (m + 1) % (d + 1) = 0
  · rw [if_pos h]
    have hd := Nat.div_add_mod (m + 1) (d + 1)
    rw [h, Nat.add_zero] at hd
    generalize (m + 1) / (d + 1) = Q0 at hd
    cases Q0 with
    | zero => rw [Nat.mul_zero] at hd; exact absurd hd (by omega)
    | succ n0 =>
      have heq : (n0 + 1) * (d + 1) = m + 1 := by rw [Nat.mul_comm]; exact hd
      have hlt : n0 < m + 1 := by
        have : n0 + 1 ≤ (n0 + 1) * (d + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
        omega
      refine eqv_trans (esum_single (q := n0) (m + 1) hlt (fun i _ hne => ?_)) ?_
      · have : (i + 1) * (d + 1) ≠ m + 1 := fun h' => hne (by
          have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) (h'.trans heq.symm); omega)
        rw [decide_eq_false this]; exact eqv_refl _
      · rw [decide_eq_true heq]
        show Eqv (hkT z ((n0 + 1) * (d + 1)) d) _
        rw [heq]; exact eqv_refl _
  · rw [if_neg h]
    refine eqv_trans (esum_zero (fun i _ => ?_) (m + 1) (Nat.le_refl _)) (eqv_symm (mul_zero_eqv _))
    have : (i + 1) * (d + 1) ≠ m + 1 := fun h' => h (by rw [← h']; exact Nat.mul_mod_left _ _)
    rw [decide_eq_false this]; exact eqv_refl _

theorem hk_m_row (z : Cx) (m : Nat) :
    Eqv (esum (fun n => esum (fun d => cond (decide ((n + 1) * (d + 1) = m + 1)) (hkT z ((n + 1) * (d + 1)) d)
      (ofR (R.ofQ 0))) (m + 1)) (m + 1)) (exp (c2pi * Wc * ofR (R.ofQ (mq (m + 1)))) * sinDiv z m) := by
  refine eqv_trans (esum_swap _ (m + 1) (m + 1)) ?_
  refine eqv_trans (esum_congr (fun d _ => hk_div_row z m d) (m + 1) (Nat.le_refl _)) ?_
  exact esum_smul _ _ (m + 1)

/-- **The hyperbola is the Lambert series**: `H(L+1, L+1) = 2i · qPart z (L+1)`. -/
theorem hk_H_qPart (z : Cx) (L : Nat) : Eqv (hkH z (L + 1) (L + 1)) ((ofR (R.ofQ 2) * I) * qPart z (L + 1)) := by
  refine eqv_trans (hk_H_eq z (L + 1) (L + 1)) (mul_respects (eqv_refl _) ?_)
  refine eqv_trans (eqv_symm (tri_collapse (fun n d => hkT z ((n + 1) * (d + 1)) d) L)) ?_
  exact esum_congr (fun m _ => hk_m_row z m) (L + 1) (Nat.le_refl _)

/-! ## 7. The rows sum to `4π qPart` -/

theorem hk_four_pi (Y : Cx) :
    Eqv (ofR (R.ofQ (mq 4) * R.pi) * Y) (-c2pi * ((ofR (R.ofQ 2) * I) * Y)) := by
  refine eqv_trans (mul_respects (hk_ofR_mul _ _) (eqv_refl _)) (eqv_trans ?_
    (eqv_symm (mul_respects (neg_respects hk_c2pi) (eqv_refl _))))
  exact CE.eqv [piC, Y] (e1 := .mul (.mul (.const (mq 4)) (.var 0)) (.var 1))
    (e2 := .mul (.neg (.mul (.const 2) (.mul .ci (.var 0)))) (.mul (.mul (.const 2) .ci) (.var 1))) (fun _ => by hkce) (fun _ => by hkce)

theorem hk_norm_negc2pi : R.Le (norm (-c2pi)) (R.ofQ (mq 8)) := R.le_of_eqv_of_le (norm_neg _) norm_c2pi_le

/-- **The Lambert collapse, explicit**: for `|Im z| ≤ (Im ω)/2` and all `N`, `L`,
`‖−2πi Σ_{n<N} Row_n − 4π qPart z (L+1)‖ ≤ 8 (160 x^{L+1} + 64 x^{L+1} + 64 x^N)`, `x = 3/4`. -/
theorem hk_lambert {z : Cx} (hz : hkStrip z) (N L : Nat) :
    R.Le (norm (-c2pi * esum (hkRow z hz) N + -(ofR (R.ofQ (mq 4) * R.pi) * qPart z (L + 1))))
      (R.ofQ (mq 8 * ((((mq 40 * Constructive.qpw hkx (L + 1)) * mq (3 + 1)) +
        ((mq 4 * Constructive.qpw hkx (L + 1)) * mq (3 + 1)) * mq (3 + 1)) +
        ((mq 16 * Constructive.qpw hkx 0) * Constructive.qpw hkx N) * mq (3 + 1)))) := by
  have a := hk_rows_tail hz N (L + 1)
  have b := hk_rect_hyp hz N (L + 1)
  have c := hk_H_NM hz N (L + 1)
  have hP := hk_H_qPart z L
  have e1 := hk_four_pi (qPart z (L + 1))
  generalize esum (hkRow z hz) N = X at a ⊢
  generalize esum (fun n => esum (hkB z n) (L + 1)) N = Y at a b
  generalize hkH z N (L + 1) = H1 at b c
  generalize hkH z (L + 1) (L + 1) = H2 at c hP
  generalize qPart z (L + 1) = P at hP e1 ⊢
  have e : Eqv (-c2pi * X + -(ofR (R.ofQ (mq 4) * R.pi) * P)) (-c2pi * (((X + -Y) + (Y + -H1)) + (H1 + -H2))) := by
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_trans e1 (mul_respects (eqv_refl _) (eqv_symm hP))))) ?_
    exact CE.eqv [-c2pi, X, Y, H1, H2] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 4))))
      (e2 := .mul (.var 0) (.add (.add (.add (.var 1) (.neg (.var 2))) (.add (.var 2) (.neg (.var 3)))) (.add (.var 3) (.neg (.var 4)))))
      (fun _ => by hkce) (fun _ => by hkce)
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_mul_le_of hk_norm_negc2pi)
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.add_le_add a b)) c))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.const (mq 8)) (.add (.add (.const ((mq 40 * Constructive.qpw hkx (L + 1)) * mq (3 + 1)))
      (.const (((mq 4 * Constructive.qpw hkx (L + 1)) * mq (3 + 1)) * mq (3 + 1))))
      (.const (((mq 16 * Constructive.qpw hkx 0) * Constructive.qpw hkx N) * mq (3 + 1)))))
    (e2 := .const (mq 8 * ((((mq 40 * Constructive.qpw hkx (L + 1)) * mq (3 + 1)) +
        ((mq 4 * Constructive.qpw hkx (L + 1)) * mq (3 + 1)) * mq (3 + 1)) +
        ((mq 16 * Constructive.qpw hkx 0) * Constructive.qpw hkx N) * mq (3 + 1)))) fun _ => Q.eqv_refl _

theorem hk_final_q {a b : Q} {k : Nat} (ha : Q.Le a (invSucc (2304 * (k + 1)))) (hb : Q.Le b (invSucc (2304 * (k + 1)))) :
    Q.Le (mq 8 * ((((mq 40 * a) * mq (3 + 1)) + ((mq 4 * a) * mq (3 + 1)) * mq (3 + 1)) +
        ((mq 16 * Constructive.qpw hkx 0) * b) * mq (3 + 1))) (invSucc k) := by
  have e : Q.Eqv (mq 8 * ((((mq 40 * a) * mq (3 + 1)) + ((mq 4 * a) * mq (3 + 1)) * mq (3 + 1)) +
      ((mq 16 * Constructive.qpw hkx 0) * b) * mq (3 + 1))) (mq 1792 * a + mq 512 * b) := by
    change Q.Eqv (mq 8 * ((((mq 40 * a) * mq (3 + 1)) + ((mq 4 * a) * mq (3 + 1)) * mq (3 + 1)) +
      ((mq 16 * 1) * b) * mq (3 + 1))) (mq 1792 * a + mq 512 * b)
    hkQ
  refine Q.le_of_eqv_of_le (Q.eqv_symm e) (Q.le_trans (Q.add_le_add (Q.mul_le_mul_left' (ofInt_nonneg _) ha)
    (Q.mul_le_mul_left' (ofInt_nonneg _) hb)) ?_)
  have e2 : Q.Eqv (mq 1792 * invSucc (2304 * (k + 1)) + mq 512 * invSucc (2304 * (k + 1))) (mq 2304 * invSucc (2304 * (k + 1))) := by
    generalize invSucc (2304 * (k + 1)) = i
    hkQ
  refine Q.le_of_eqv_of_le (Q.eqv_symm e2) ?_
  unfold Q.Le
  simp only [mul_num, mul_den, mq, ofInt, invSucc]
  push_cast
  omega

/-- **The Lambert collapse** (`ε` form): from `N, L + 1 ≥ 4 (2304 (k+1) + 1)` on,
`‖−2πi Σ_{n<N} Row_n − 4π qPart z (L+1)‖ ≤ 1/(k+1)`. -/
theorem hk_lambert_lim {z : Cx} (hz : hkStrip z) (k N L : Nat)
    (hN : 4 * (2304 * (k + 1) + 1) ≤ N) (hL : 4 * (2304 * (k + 1) + 1) ≤ L + 1) :
    R.Le (norm (-c2pi * esum (hkRow z hz) N + -(ofR (R.ofQ (mq 4) * R.pi) * qPart z (L + 1))))
      (R.ofQ (invSucc k)) :=
  R.le_trans (hk_lambert hz N L) (R.ofQ_le (hk_final_q (qpw_small 3 _ (L + 1) hL) (qpw_small 3 _ N hN)))

/-! ## 8. The rows as pairs of cotangents -/

theorem hk_row_im {w : Cx} (hw : hkLow w) (n : Nat) :
    R.Le (R.ofQ (invSucc 5)) (w + ofR (R.ofQ (mq (n + 1))) * Wc).im := by
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (hk_shift_im _ _))
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.add_le_add (R.add_le_add (R.sub_nonneg hw)
    (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; simp only [add_num, add_den, mq, ofInt, qhalf, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) :
      R.Le (R.ofQ 0) (R.ofQ (mq n + qhalf))) (R.sub_nonneg hk_Wc_im)))
    (R.ofQ_le (by unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, qthird, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) :
      R.Le (R.ofQ 0) (R.ofQ (mq n * qthird)))) ?_)
  exact RE.eqv [w.im, Wc.im]
    (e1 := .add (.add (.add (.var 0) (.neg (.neg (.mul (.const qhalf) (.var 1)))))
      (.mul (.const (mq n + qhalf)) (.add (.var 1) (.neg (.const qthird))))) (.const (mq n * qthird)))
    (e2 := .add (.add (.var 0) (.mul (.const (mq (n + 1))) (.var 1))) (.neg (.const (invSucc 5)))) fun _ => by unfold qthird; hkq

theorem hk_row_im' {z : Cx} (hz : hkStrip z) (n : Nat) :
    R.Le (R.ofQ (invSucc 5)) (-(z + -(ofR (R.ofQ (mq (n + 1))) * Wc))).im :=
  R.le_of_le_of_eqv (hk_row_im (hk_low_neg hz.2) n)
    (RE.eqv [z.im, (ofR (R.ofQ (mq (n + 1))) * Wc).im] (e1 := .add (.neg (.var 0)) (.var 1))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun _ => by hkq)

/-- **Each pair of rows is a pair of cotangents**:
`[π cot π(z + (n+1)ω) + iπ] + [π cot π(z − (n+1)ω) − iπ] = −2πi · Row_n`, with the cotangents `hkCotU`, `hkCotL`. -/
theorem hk_row_cot {z : Cx} (hz : hkStrip z) (n : Nat) :
    Eqv ((hkCotU (z + ofR (R.ofQ (mq (n + 1))) * Wc) (hk_row_im hz.1 n) + I * piC) +
        (hkCotL (z + -(ofR (R.ofQ (mq (n + 1))) * Wc)) (hk_row_im' hz n) + -(I * piC)))
      (-c2pi * hkRow z hz n) := by
  have ev : Eqv (c2pi * -(z + -(ofR (R.ofQ (mq (n + 1))) * Wc))) (c2pi * (-z + ofR (R.ofQ (mq (n + 1))) * Wc)) :=
    mul_respects (eqv_refl _) (CE.eqv [z, ofR (R.ofQ (mq (n + 1))) * Wc] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.neg (.var 0)) (.var 1)) (fun _ => by hkce) (fun _ => by hkce))
  have sU : Eqv (hkS _ (hkGeoH_up (hk_row_im hz.1 n))) (hkS _ (hkGeoH_U hz.1 n)) := psumT_eqv _ _ (eqv_refl _)
  have sV : Eqv (hkS _ (hkGeoH_up (hk_row_im' hz n))) (hkS _ (hkGeoH_U (hk_low_neg hz.2) n)) := psumT_eqv _ _ (exp_respects ev)
  unfold hkCotU hkCotL hkRow
  refine eqv_trans (add_respects (add_respects (mul_respects (eqv_refl _) (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) sU)))) (eqv_refl _))
    (add_respects (mul_respects (eqv_refl _) (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (mul_respects (exp_respects ev) sV)))) (eqv_refl _))) ?_
  refine eqv_trans ?_ (eqv_symm (mul_respects (neg_respects hk_c2pi) (eqv_refl _)))
  exact CE.eqv [piC, hkU z n, hkS _ (hkGeoH_U hz.1 n), hkU (-z) n, hkS _ (hkGeoH_U (hk_low_neg hz.2) n)]
    (e1 := .add (.add (.mul (.neg (.mul .ci (.var 0))) (.add (.const 1) (.mul (.const 2) (.mul (.var 1) (.var 2)))))
        (.mul .ci (.var 0)))
      (.add (.mul (.mul .ci (.var 0)) (.add (.const 1) (.mul (.const 2) (.mul (.var 3) (.var 4))))) (.neg (.mul .ci (.var 0)))))
    (e2 := .mul (.neg (.mul (.const 2) (.mul .ci (.var 0)))) (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.var 3) (.var 4)))))
    (fun _ => by hkce) (fun _ => by hkce)

/-- **The Hecke rows `n ≥ 1` as cotangents sum to the Lambert series**: from `N, L + 1 ≥ 4 (2304 (k+1) + 1)` on,
`‖Σ_{n<N} ([π cot π(z + (n+1)ω) + iπ] + [π cot π(z − (n+1)ω) − iπ]) − 4π qPart z (L+1)‖ ≤ 1/(k+1)`. -/
theorem hk_cot_lambert {z : Cx} (hz : hkStrip z) (k N L : Nat)
    (hN : 4 * (2304 * (k + 1) + 1) ≤ N) (hL : 4 * (2304 * (k + 1) + 1) ≤ L + 1) :
    R.Le (norm (esum (fun n => (hkCotU (z + ofR (R.ofQ (mq (n + 1))) * Wc) (hk_row_im hz.1 n) + I * piC) +
        (hkCotL (z + -(ofR (R.ofQ (mq (n + 1))) * Wc)) (hk_row_im' hz n) + -(I * piC))) N
        + -(ofR (R.ofQ (mq 4) * R.pi) * qPart z (L + 1)))) (R.ofQ (invSucc k)) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_trans (esum_congr (fun n _ => hk_row_cot hz n) N (Nat.le_refl _))
    (esum_smul _ _ N)) (eqv_refl _))) (hk_lambert_lim hz k N L hN hL)

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_sub_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_sub_zero

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_geo_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_geo_step

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_esum_geo0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_esum_geo0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_esum_geo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_esum_geo

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_qpw_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_qpw_add

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_qpw_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_qpw_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_psum_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_psum_norm

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hkS_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hkS_norm

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_low_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_low_neg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_pi_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_pi_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_h_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_h_ge

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_exp_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_exp_h

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_c2pi_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_c2pi_re

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_shift_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_shift_im

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_re_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_re_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_powU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_powU

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_le_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_le_K

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hkGeoH_U' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hkGeoH_U

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_E_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_E_alg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_tail_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_tail_alg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_esum_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_esum_sub

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_K_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_K_ge

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_row_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_row_tail

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_qpw_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_qpw_split

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_rows_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_rows_tail

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_B_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_B_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_K_expand' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_K_expand

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_cond_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_cond_out

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_cond_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_cond_in

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_rect_hyp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_rect_hyp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_rowH_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_rowH_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_rowH_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_rowH_zero

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_H_NM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_H_NM

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_ofR_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_ofR_mul

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_t_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_t_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_exp_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_exp_arg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_exp_arg'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_exp_arg'

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_b_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_b_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_cond_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_cond_congr

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_cond_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_cond_mul

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_H_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_H_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_div_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_div_row

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_m_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_m_row

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_H_qPart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_H_qPart

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_four_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_four_pi

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_norm_negc2pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_norm_negc2pi

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_lambert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_lambert

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_final_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_final_q

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_lambert_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_lambert_lim

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_row_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_row_im

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_row_im'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_row_im'

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_row_cot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_row_cot

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_cot_lambert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_cot_lambert
