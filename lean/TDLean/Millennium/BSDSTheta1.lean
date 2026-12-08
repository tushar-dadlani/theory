import TDLean.Millennium.BSDQTheta1
import TDLean.Constructive.CxSparse

/-!
# Sextic twists, theta side I: two-scale lattice sums as `q`-series, choice-free

For the norm form `u² + 3v²` of `ℤ[ω]` (in the coordinates `u = 2 Re α`, `v = 2 Im α/√3`) the
theta function is a lattice sum with two different scales. For a modulus `N > 0`, a table
`U : (ℤ/N)² → {−1, 0, 1}` and shifts `K, L : ℕ` (scales `K + 1`, `L + 1`):

* `LatS N K L U t = Σ_{r,s<N} U(r,s) O_r(t + log(K+1)) E_s(t + log(L+1))`
  `= Σ_{(a,b)∈ℤ²} U(a,b) a e^{−π((K+1)a² + (L+1)b²)eᵗ}`, with the class sums `Ocl41`, `Ecl41`;
* `spK k f n = [k ∣ n] f(n/k)` (sparse sequences), `qe_mulK`: `q`-series at `v + log k` are
  `q`-series at `v` along `n ↦ kn` (`sparse_q`, from `Cx.dLim_sparse`);
* **`LatS_q`**: at `t = tU41 v`, `LatS N K L U t = Σ_n cUK K L N U n qⁿ` (`q = e^{−λ(v)}`), with
  the lattice coefficient
  `cUK K L N U n = Σ_{(K+1)a² + (L+1)b² = n} U(a mod N, b mod N) a` (`CUK_eq`, the Cauchy product
  of the sparse class-sum series);
* `cUK_bd`, **`cUK_lin`**: `|cUK K L N U n| ≤ 6n` for `|U| ≤ 1`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SXT

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.MCx

set_option linter.unusedSimpArgs false
set_option linter.style.show false

/-! ## 1. Sparse sequences -/

/-- `spK k f n = f(n/k)` if `k ∣ n`, else `0`. -/
def spK (k : Nat) (f : Nat → Int) (n : Nat) : Int := if n % k = 0 then f (n / k) else 0

theorem spK_mul {k : Nat} (hk : 0 < k) (f : Nat → Int) (m : Nat) : spK k f (k * m) = f m := by
  unfold spK; rw [if_pos (Nat.mul_mod_right k m), Nat.mul_div_cancel_left m hk]

theorem spK_off {k : Nat} (f : Nat → Int) {n : Nat} (h : ∀ m, k * m ≠ n) : spK k f n = 0 := by
  unfold spK
  by_cases hn : n % k = 0
  · exact absurd (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn)) (h _)
  · rw [if_neg hn]

theorem spK_zero (k : Nat) {f : Nat → Int} (h : f 0 = 0) : spK k f 0 = 0 := by
  unfold spK; rw [if_pos (Nat.zero_mod k), Nat.zero_div, h]

theorem spK_bd {k : Nat} {f : Nat → Int} {M : Nat} (hf : ∀ n, (f n).natAbs ≤ M * (n + 1) ^ 6)
    (n : Nat) : (spK k f n).natAbs ≤ M * (n + 1) ^ 6 := by
  unfold spK
  by_cases hn : n % k = 0
  · rw [if_pos hn]
    exact Nat.le_trans (hf _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.succ_le_succ (Nat.div_le_self n k)) 6))
  · rw [if_neg hn]; exact Nat.zero_le _

theorem spK_bdg {k : Nat} {f : Nat → Int} {g : Nat → Nat} (hg : ∀ a b, a ≤ b → g a ≤ g b)
    (hf : ∀ n, (f n).natAbs ≤ g n) (n : Nat) : (spK k f n).natAbs ≤ g n := by
  unfold spK
  by_cases hn : n % k = 0
  · rw [if_pos hn]; exact Nat.le_trans (hf _) (hg _ _ (Nat.div_le_self n k))
  · rw [if_neg hn]; exact Nat.zero_le _

/-! ## 2. Scaling the `q`-variable -/

theorem lamU_mulK (v : R) (K : Nat) : R.Eqv (lamU (v + R.lnat K)) (R.ofQ (mq (K + 1)) * lamU v) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_lnat K)))) (RE.eqv [R.exp lB, R.exp v]
      (e1 := .mul (.var 0) (.mul (.var 1) (.const (mq (K + 1)))))
      (e2 := .mul (.const (mq (K + 1))) (.mul (.var 0) (.var 1))) fun v => by qring)

theorem qe_mulK (v : R) (K m : Nat) :
    Eqv (CF.qe (lamU v) ((K + 1) * m)) (CF.qe (lamU (v + R.lnat K)) m) :=
  ofR_respects' (R.exp_respects (R.neg_respects (R.eqv_trans (RE.eqv [lamU v]
    (e1 := .mul (.const (mq ((K + 1) * m))) (.var 0))
    (e2 := .mul (.const (mq m)) (.mul (.const (mq (K + 1))) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; ring)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (lamU_mulK v K))))))

/-- **A `q`-series at `v + log(K+1)` is the sparse `q`-series at `v`.** -/
theorem sparse_q (e : Nat → Int) (K : Nat) (v : R) {K1 j1 K2 j2 : Nat}
    (h1 : DBound (g41 e (lamU (v + R.lnat K))) K1 j1) (h2 : DBound (g41 (spK (K + 1) e) (lamU v)) K2 j2) :
    Eqv (dLim _ h1) (dLim _ h2) :=
  dLim_sparse (σ := fun m => (K + 1) * m) (fun m => by show (K + 1) * m < (K + 1) * (m + 1); rw [Nat.mul_add, Nat.mul_one]; omega) h2 h1
    (fun m => by
      show Cx.Eqv (ofZ (e m) * _) (ofZ (spK (K + 1) e ((K + 1) * m)) * _)
      rw [spK_mul (by omega)]
      exact mul_respects (eqv_refl _) (eqv_symm (qe_mulK v K m)))
    (fun n hn => by
      show Cx.Eqv (ofZ (spK (K + 1) e n) * _) _
      rw [spK_off e hn]; exact CF.ofZ_zero_mul _)

/-! ## 3. Class sums at a shifted argument -/

theorem PswS_resp (w : Nat → Int) (hw : ∀ i, -1 ≤ w i ∧ w i ≤ 1) {t t' : R} (e : R.Eqv t t') :
    Cx.Eqv (Psw41 w hw t) (Psw41 w hw t') :=
  dLim_congr _ _ fun m => mul_respects (eqv_refl _) (qt_respects41 e m)

theorem PsoS_resp (w : Nat → Int) (hw : ∀ i, -1 ≤ w i ∧ w i ≤ 1) {t t' : R} (e : R.Eqv t t') :
    Cx.Eqv (Pso41 w hw t) (Pso41 w hw t') :=
  dLim_congr _ _ fun m => mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (qt_respects41 e m))

theorem EclS_resp (P c : Nat) {t t' : R} (e : R.Eqv t t') : Cx.Eqv (Ecl41 P c t) (Ecl41 P c t') :=
  add_respects (eqv_refl _) (add_respects (PswS_resp _ _ e) (PswS_resp _ _ e))

theorem OclS_resp (P c : Nat) {t t' : R} (e : R.Eqv t t') : Cx.Eqv (Ocl41 P c t) (Ocl41 P c t') :=
  add_respects (PsoS_resp _ _ e) (neg_respects (PsoS_resp _ _ e))

theorem tU_shift (v : R) (K : Nat) : R.Eqv (tU41 v + R.lnat K) (tU41 (v + R.lnat K)) :=
  RE.eqv [v, R.lnat 1, R.lnat K]
    (e1 := .add (.add (.add (.var 0) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      (.var 2))
    (e2 := .add (.add (.add (.var 0) (.var 2)) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1))))
      (.var 1)) fun v => by qrc

/-- Coefficients of `O_r(t + log(K+1))`. -/
abbrev oK (K N r : Nat) : Nat → Int := spK (K + 1) (oSP N r)

/-- Coefficients of `E_s(t + log(L+1))` without its constant. -/
abbrev eK (L N s : Nat) : Nat → Int := spK (L + 1) (eSpP N s)

theorem dOK {N : Nat} (hN : 0 < N) (K r : Nat) (hr : r < N) (v : R) :
    DBound (g41 (oK K N r) (lamU v)) (2 * (10321920 * (Lv41 v + 1) ^ 8)) 0 :=
  CF.qe_dbound (Lv41 v) (lamU_ge v) (spK_bd (oSP_bd hN r · hr)) (spK_zero _ (oSP_zero N r))

theorem eSpP_bd6 (N s n : Nat) : (eSpP N s n).natAbs ≤ 2 * (n + 1) ^ 6 := by
  unfold eSpP
  have h1 := pw41_wcl_bd (N - 1) s n
  have h2 := pw41_wcl_bd (N - 1) (cng41 (N - 1) s) n
  have h3 := Int.natAbs_add_le (pw41 (wcl41 (N - 1) s) n) (pw41 (wcl41 (N - 1) (cng41 (N - 1) s)) n)
  omega

theorem dEK (N L s : Nat) (v : R) :
    DBound (g41 (eK L N s) (lamU v)) (2 * (10321920 * (Lv41 v + 1) ^ 8)) 0 :=
  CF.qe_dbound (Lv41 v) (lamU_ge v) (spK_bd (eSpP_bd6 N s)) (spK_zero _ (eSpP_zero N s))

theorem Ocl_qK {N : Nat} (hN : 0 < N) (K r : Nat) (hr : r < N) (v : R) :
    Eqv (Ocl41 (N - 1) r (tU41 v + R.lnat K)) (dLim _ (dOK hN K r hr v)) :=
  eqv_trans (OclS_resp _ _ (tU_shift v K)) (eqv_trans (Ocl_qP hN r hr (v + R.lnat K))
    (sparse_q _ K v _ _))

theorem Ep_qK (N L s : Nat) (v : R) :
    Eqv (Psw41 (wcl41 (N - 1) s) (wcl41_bd (N - 1) s) (tU41 v + R.lnat L) +
        Psw41 (wcl41 (N - 1) (cng41 (N - 1) s)) (wcl41_bd (N - 1) _) (tU41 v + R.lnat L))
      (dLim _ (dEK N L s v)) :=
  eqv_trans (add_respects (PswS_resp _ _ (tU_shift v L)) (PswS_resp _ _ (tU_shift v L)))
    (eqv_trans (Ep_qP N s (v + R.lnat L)) (sparse_q _ L v _ _))

/-! ## 4. The lattice sum and its coefficients -/

/-- **The two-scale lattice sum** `Σ_{r,s<N} U(r,s) O_r(t + log(K+1)) E_s(t + log(L+1))`. -/
def LatS (N K L : Nat) (U : Nat → Nat → Int) (t : R) : Cx :=
  esum (fun r => esum (fun s => ofZ (U r s) *
    (Ocl41 (N - 1) r (t + R.lnat K) * Ecl41 (N - 1) s (t + R.lnat L))) N) N

theorem LatS_resp (N K L : Nat) (U : Nat → Nat → Int) {t t' : R} (h : R.Eqv t t') :
    Eqv (LatS N K L U t) (LatS N K L U t') :=
  esum_respects' fun _ _ => esum_respects' fun _ _ => mul_respects (eqv_refl _)
    (mul_respects (OclS_resp _ _ (R.add_respects h (R.eqv_refl _)))
      (EclS_resp _ _ (R.add_respects h (R.eqv_refl _))))

/-- **The lattice coefficient** `Σ_{(K+1)a² + (L+1)b² = n} U(a mod N, b mod N)·a`. -/
def cUK (K L N : Nat) (U : Nat → Nat → Int) (n : Nat) : Int :=
  zbx41 (fun a => zbx41 (fun b => if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) * (b * b)
    = (n : Int) then U (mdP N a) (mdP N b) * a else 0) n) n

/-- `Σ_{(K+1)a² = n, a ≡ r} a`. -/
def oSK (K N r n : Nat) : Int :=
  zbx41 (fun a => if ((K + 1 : Nat) : Int) * (a * a) = (n : Int) ∧ mdP N a = r then a else 0) n

/-- `#{b : (L+1)b² = n, b ≡ s}`. -/
def eSK (L N s n : Nat) : Int :=
  zbx41 (fun b => if ((L + 1 : Nat) : Int) * (b * b) = (n : Int) ∧ mdP N b = s then 1 else 0) n

theorem kdvd_of {k n : Nat} {A : Int} (h : (k : Int) * A = (n : Int)) : n % k = 0 :=
  Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp ⟨A, h.symm⟩)

theorem kmul_iff {k m : Nat} (hk : 0 < k) (A : Int) : (k : Int) * A = ((k * m : Nat) : Int) ↔ A = m := by
  constructor
  · intro h
    have hk0 : (k : Int) ≠ 0 := by omega
    exact Int.eq_of_mul_eq_mul_left hk0 (by rw [h]; push_cast; ring)
  · intro h; rw [h]; push_cast; ring

/-- The sparse class coefficients are the scaled ones. -/
theorem oSK_eq (K N r n : Nat) : oSK K N r n = oK K N r n := by
  show oSK K N r n = spK (K + 1) (oSP N r) n
  unfold oSK spK
  by_cases hn : n % (K + 1) = 0
  · rw [if_pos hn]
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hn
    rw [Nat.mul_div_cancel_left m (by omega)]
    unfold oSP
    have hm : m ≤ (K + 1) * m := Nat.le_mul_of_pos_left m (by omega)
    rw [← zbx41_ext hm (fun a ha => by
      have := sq_ge41 a (by omega)
      rw [if_neg (by omega)])]
    exact zbx41_congr fun a _ _ => by
      by_cases h : a * a = (m : Int) ∧ mdP N a = r
      · rw [if_pos ⟨(kmul_iff (by omega) _).mpr h.1, h.2⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨(kmul_iff (by omega) _).mp h'.1, h'.2⟩), if_neg h]
  · rw [if_neg hn]
    exact zbx41_zero fun a _ _ => by
      rw [if_neg (fun h => hn (kdvd_of h.1))]

theorem eSK_eq (L N s n : Nat) : eSK L N s n = spK (L + 1) (eSP N s) n := by
  unfold eSK spK
  by_cases hn : n % (L + 1) = 0
  · rw [if_pos hn]
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hn
    rw [Nat.mul_div_cancel_left m (by omega)]
    unfold eSP
    have hm : m ≤ (L + 1) * m := Nat.le_mul_of_pos_left m (by omega)
    rw [← zbx41_ext hm (fun a ha => by
      have := sq_ge41 a (by omega)
      rw [if_neg (by omega)])]
    exact zbx41_congr fun a _ _ => by
      by_cases h : a * a = (m : Int) ∧ mdP N a = s
      · rw [if_pos ⟨(kmul_iff (by omega) _).mpr h.1, h.2⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨(kmul_iff (by omega) _).mp h'.1, h'.2⟩), if_neg h]
  · rw [if_neg hn]
    exact zbx41_zero fun a _ _ => by
      rw [if_neg (fun h => hn (kdvd_of h.1))]

/-- The full sparse `E` coefficients: constant plus `eK`. -/
theorem eSK_split {N : Nat} (hN : 0 < N) (L s : Nat) (hs : s < N) (n : Nat) :
    eSK L N s n = (if s = 0 ∧ n = 0 then 1 else 0) + eK L N s n := by
  show eSK L N s n = (if s = 0 ∧ n = 0 then 1 else 0) + spK (L + 1) (eSpP N s) n
  rw [eSK_eq]
  unfold spK
  by_cases hn : n % (L + 1) = 0
  · rw [if_pos hn, if_pos hn, eSP_split hN s hs]
    unfold eSpP
    have e : (n / (L + 1) = 0) ↔ n = 0 := by
      constructor
      · intro h
        have := Nat.div_add_mod n (L + 1)
        rw [h, hn] at this; omega
      · intro h; rw [h]; exact Nat.zero_div _
    by_cases h : s = 0 ∧ n = 0
    · rw [if_pos ⟨h.1, e.mpr h.2⟩, if_pos h]; ring
    · rw [if_neg (fun h' => h ⟨h'.1, e.mp h'.2⟩), if_neg h]; ring
  · rw [if_neg hn, if_neg hn, if_neg (fun h => hn (by rw [h.2]; exact Nat.zero_mod _))]; rfl

theorem dsumK (K L N n r s : Nat) (a b : Int) :
    chIsum (fun d => (if ((K + 1 : Nat) : Int) * (a * a) = (d : Int) ∧ mdP N a = r then a else 0) *
      (if ((L + 1 : Nat) : Int) * (b * b) = ((n - d : Nat) : Int) ∧ mdP N b = s then 1 else 0))
      (n + 1) =
    (if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) * (b * b) = (n : Int) ∧
      mdP N a = r ∧ mdP N b = s then a else 0) := by
  have ha := sq_nn41 a
  have hb := sq_nn41 b
  have hA : 0 ≤ ((K + 1 : Nat) : Int) * (a * a) := Int.mul_nonneg (by omega) ha
  have hB : 0 ≤ ((L + 1 : Nat) : Int) * (b * b) := Int.mul_nonneg (by omega) hb
  generalize ((K + 1 : Nat) : Int) * (a * a) = A at *
  generalize ((L + 1 : Nat) : Int) * (b * b) = B at *
  rw [cs41_congr (g := fun d => if d = A.toNat then
      (if A + B = (n : Int) ∧ mdP N a = r ∧ mdP N b = s then a else 0) else 0) fun d hd => by
    beta_reduce
    by_cases hdA : d = A.toNat
    · rw [if_pos hdA]
      by_cases hc : A + B = (n : Int) ∧ mdP N a = r ∧ mdP N b = s
      · rw [if_pos hc, if_pos ⟨by omega, hc.2.1⟩, if_pos ⟨by omega, hc.2.2⟩, Int.mul_one]
      · rw [if_neg hc]
        by_cases h1 : A = (d : Int) ∧ mdP N a = r
        · rw [if_pos h1, if_neg (fun h2 => hc ⟨by omega, h1.2, h2.2⟩), Int.mul_zero]
        · rw [if_neg h1, Int.zero_mul]
    · rw [if_neg hdA, if_neg (fun h1 => hdA (by omega)), Int.zero_mul]]
  by_cases hA' : A.toNat < n + 1
  · exact cs41_pick (fun _ => if A + B = (n : Int) ∧ mdP N a = r ∧ mdP N b = s then a else 0) hA'
  · rw [cs41_pick0 _ (by omega), if_neg (by omega)]

theorem rsumK {N : Nat} (hN : 0 < N) (K L : Nat) (U : Nat → Nat → Int) (n : Nat) (a b : Int) :
    chIsum (fun r => chIsum (fun s => U r s *
      (if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) * (b * b) = (n : Int) ∧
        mdP N a = r ∧ mdP N b = s then a else 0)) N) N =
    (if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) * (b * b) = (n : Int) then
      U (mdP N a) (mdP N b) * a else 0) := by
  generalize ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) * (b * b) = X
  by_cases hn : X = (n : Int)
  · rw [if_pos hn]
    rw [cs41_congr (g := fun r => if r = mdP N a then U r (mdP N b) * a else 0) fun r _ => by
      beta_reduce
      by_cases hr : r = mdP N a
      · rw [if_pos hr]
        rw [cs41_congr (g := fun s => if s = mdP N b then U r s * a else 0) fun s _ => by
          beta_reduce
          by_cases hs : s = mdP N b
          · rw [if_pos hs, if_pos ⟨hn, hr.symm, hs.symm⟩]
          · rw [if_neg hs, if_neg (fun h => hs h.2.2.symm), Int.mul_zero]]
        exact cs41_pick (fun s => U r s * a) (mdP_lt hN b)
      · rw [if_neg hr]
        exact cs41_zero fun s _ => by rw [if_neg (fun h => hr h.2.1.symm), Int.mul_zero]]
    exact cs41_pick (fun r => U r (mdP N b) * a) (mdP_lt hN a)
  · rw [if_neg hn]
    exact cs41_zero fun r _ => cs41_zero fun s _ => by rw [if_neg (fun h => hn h.1), Int.mul_zero]

theorem oSK_ext (K N r : Nat) {d n : Nat} (h : d ≤ n) :
    oSK K N r d = zbx41 (fun a => if ((K + 1 : Nat) : Int) * (a * a) = (d : Int) ∧ mdP N a = r
      then a else 0) n := by
  unfold oSK
  refine (zbx41_ext h fun a ha => ?_).symm
  have := sq_ge41 a (by omega)
  have : a * a ≤ ((K + 1 : Nat) : Int) * (a * a) := by
    have h0 := sq_nn41 a
    have : (1 : Int) * (a * a) ≤ ((K + 1 : Nat) : Int) * (a * a) :=
      Int.mul_le_mul_of_nonneg_right (by omega) h0
    omega
  rw [if_neg (by omega)]

theorem eSK_ext (L N s : Nat) {d n : Nat} (h : d ≤ n) :
    eSK L N s d = zbx41 (fun b => if ((L + 1 : Nat) : Int) * (b * b) = (d : Int) ∧ mdP N b = s
      then 1 else 0) n := by
  unfold eSK
  refine (zbx41_ext h fun b hb => ?_).symm
  have := sq_ge41 b (by omega)
  have : b * b ≤ ((L + 1 : Nat) : Int) * (b * b) := by
    have h0 := sq_nn41 b
    have : (1 : Int) * (b * b) ≤ ((L + 1 : Nat) : Int) * (b * b) :=
      Int.mul_le_mul_of_nonneg_right (by omega) h0
    omega
  rw [if_neg (by omega)]

/-- **The coefficients of the sparse class-sum products are the lattice coefficients.** -/
theorem CUK_eq {N : Nat} (hN : 0 < N) (K L : Nat) (U : Nat → Nat → Int) (n : Nat) :
    chIsum (fun r => chIsum (fun s => U r s * chIsum (fun d => oSK K N r d * eSK L N s (n - d))
      (n + 1)) N) N = cUK K L N U n := by
  unfold cUK
  have hd : ∀ r s, chIsum (fun d => oSK K N r d * eSK L N s (n - d)) (n + 1) =
      zbx41 (fun a => zbx41 (fun b => if ((K + 1 : Nat) : Int) * (a * a) +
        ((L + 1 : Nat) : Int) * (b * b) = (n : Int) ∧ mdP N a = r ∧ mdP N b = s then a else 0) n)
        n := by
    intro r s
    rw [cs41_congr (g := fun d => zbx41 (fun a => zbx41 (fun b =>
        (if ((K + 1 : Nat) : Int) * (a * a) = (d : Int) ∧ mdP N a = r then a else 0) *
        (if ((L + 1 : Nat) : Int) * (b * b) = ((n - d : Nat) : Int) ∧ mdP N b = s then 1 else 0))
          n) n) fun d hd => by
      rw [oSK_ext K N r (show d ≤ n by omega), eSK_ext L N s (show n - d ≤ n by omega),
        zbx41_prod]]
    unfold zbx41
    rw [cs41_comm]
    refine cs41_congr fun i _ => ?_
    rw [cs41_comm]
    exact cs41_congr fun j _ => dsumK K L N n r s _ _
  rw [cs41_congr (g := fun r => chIsum (fun s => zbx41 (fun a => zbx41 (fun b => U r s *
      (if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) * (b * b) = (n : Int) ∧
        mdP N a = r ∧ mdP N b = s then a else 0)) n) n) N) fun r _ =>
    cs41_congr fun s _ => by
      rw [hd r s, ← zbx41_mul]; exact zbx41_congr fun a _ _ => by rw [← zbx41_mul]]
  rw [cs41_congr (g := fun r => zbx41 (fun a => chIsum (fun s => zbx41 (fun b => U r s *
      (if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) * (b * b) = (n : Int) ∧
        mdP N a = r ∧ mdP N b = s then a else 0)) n) N) n) fun r _ => by
    rw [zbx41_cs (fun s a => zbx41 (fun b => U r s *
      (if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) * (b * b) = (n : Int) ∧
        mdP N a = r ∧ mdP N b = s then a else 0)) n)]]
  rw [zbx41_cs]
  refine zbx41_congr fun a _ _ => ?_
  rw [cs41_congr (g := fun r => zbx41 (fun b => chIsum (fun s => U r s *
      (if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) * (b * b) = (n : Int) ∧
        mdP N a = r ∧ mdP N b = s then a else 0)) N) n) fun r _ => by
    rw [zbx41_cs (fun s b => U r s * (if ((K + 1 : Nat) : Int) * (a * a) +
      ((L + 1 : Nat) : Int) * (b * b) = (n : Int) ∧ mdP N a = r ∧ mdP N b = s then a else 0))]]
  rw [zbx41_cs]
  exact zbx41_congr fun b _ _ => rsumK hN K L U n a b

/-- The constant part of the class sums contributes `Σ_r U(r,0) O_r`. -/
theorem CUK_alt {N : Nat} (hN : 0 < N) (K L : Nat) (U : Nat → Nat → Int) (n : Nat) :
    chIsum (fun r => chIsum (fun s => U r s * chIsum (fun d => oSK K N r d * eSK L N s (n - d))
      (n + 1)) N) N =
    chIsum (fun r => chIsum (fun s => U r s * cv41 (oK K N r) (eK L N s) n) N +
      U r 0 * oK K N r n) N := by
  refine cs41_congr fun r _ => ?_
  have hin : ∀ s, s < N → U r s * chIsum (fun d => oSK K N r d * eSK L N s (n - d)) (n + 1) =
      U r s * cv41 (oK K N r) (eK L N s) n + (if s = 0 then U r s * oK K N r n else 0) := by
    intro s hs
    have e1 : chIsum (fun d => oSK K N r d * eSK L N s (n - d)) (n + 1) =
        cv41 (oK K N r) (eK L N s) n +
          chIsum (fun d => if d = n then (if s = 0 then oK K N r d else 0) else 0) (n + 1) := by
      unfold cv41
      rw [← cs41_add]
      refine cs41_congr fun d hd => ?_
      rw [eSK_split hN L s hs, oSK_eq]
      by_cases h1 : d = n
      · rw [if_pos h1]
        by_cases h2 : s = 0
        · rw [if_pos ⟨h2, by omega⟩, if_pos h2]; ring
        · rw [if_neg (fun h => h2 h.1), if_neg h2]; ring
      · rw [if_neg h1, if_neg (fun h => h1 (by omega))]; ring
    rw [e1, cs41_pick (fun d => if s = 0 then oK K N r d else 0) (by omega)]
    by_cases h2 : s = 0
    · rw [if_pos h2, if_pos h2]; ring
    · rw [if_neg h2, if_neg h2]; ring
  rw [cs41_congr hin, cs41_add, cs41_pick (fun s => U r s * oK K N r n) hN]

/-! ## 5. Bounds -/

theorem oK_bd3 (K N r n : Nat) : (oK K N r n).natAbs ≤ 2 * ((n + 1) * (n + 1)) :=
  spK_bdg (g := fun n => 2 * ((n + 1) * (n + 1)))
    (fun a b h => Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
    (oSP_bd3 N r) n

theorem eK_bd2 (L N s n : Nat) : (eK L N s n).natAbs ≤ 2 * (n + 1) :=
  spK_bdg (g := fun n => 2 * (n + 1)) (fun a b h => by show 2 * (a + 1) ≤ 2 * (b + 1); omega)
    (eSpP_bd2 N s) n

theorem cvOEK_bd (K L N r s n : Nat) : (cv41 (oK K N r) (eK L N s) n).natAbs ≤ 4 * (n + 1) ^ 6 := by
  unfold cv41
  have h := cs41_abs (f := fun d => oK K N r d * eK L N s (n - d)) (N := n + 1)
    (B := 4 * ((n + 1) * (n + 1) * (n + 1))) fun d hd => by
      rw [Int.natAbs_mul]
      have h1 := oK_bd3 K N r d
      have h2 := eK_bd2 L N s (n - d)
      have h1' : (oK K N r d).natAbs ≤ 2 * ((n + 1) * (n + 1)) :=
        Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
      have h2' : (eK L N s (n - d)).natAbs ≤ 2 * (n + 1) := Nat.le_trans h2 (by omega)
      calc (oK K N r d).natAbs * (eK L N s (n - d)).natAbs ≤ (2 * ((n + 1) * (n + 1))) * (2 * (n + 1)) :=
            Nat.mul_le_mul h1' h2'
        _ = 4 * ((n + 1) * (n + 1) * (n + 1)) := by ring
  refine Nat.le_trans h ?_
  have e : (n + 1) * (4 * ((n + 1) * (n + 1) * (n + 1))) = 4 * ((n + 1) ^ 4) := by ring
  rw [e]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem cUK_bd {N : Nat} (hN : 0 < N) (K L : Nat) (U : Nat → Nat → Int)
    (hU : ∀ r, r < N → ∀ s, s < N → (U r s).natAbs ≤ 1) (n : Nat) :
    (cUK K L N U n).natAbs ≤ (2 * n + 1) * ((2 * n + 1) * n) := by
  unfold cUK
  refine zbx41_abs fun a ha1 ha2 => zbx41_abs fun b _ _ => ?_
  by_cases h : ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) * (b * b) = (n : Int)
  · rw [if_pos h, Int.natAbs_mul]
    have h1 := hU _ (mdP_lt hN a) _ (mdP_lt hN b)
    have h2 : a.natAbs ≤ n := by omega
    calc (U (mdP N a) (mdP N b)).natAbs * a.natAbs ≤ 1 * n := Nat.mul_le_mul h1 h2
      _ = n := Nat.one_mul n
  · rw [if_neg h]; exact Nat.zero_le _

theorem cUK_bd6 {N : Nat} (hN : 0 < N) (K L : Nat) (U : Nat → Nat → Int)
    (hU : ∀ r, r < N → ∀ s, s < N → (U r s).natAbs ≤ 1) (n : Nat) :
    (cUK K L N U n).natAbs ≤ 9 * (n + 1) ^ 6 := by
  refine Nat.le_trans (cUK_bd hN K L U hU n) ?_
  have h1 : (2 * n + 1) * ((2 * n + 1) * n) ≤ 9 * ((n + 1) * (n + 1) * (n + 1)) := by
    have e : 9 * ((n + 1) * (n + 1) * (n + 1)) = (2 * n + 1) * ((2 * n + 1) * n) +
        (5 * n * n * n + 23 * n * n + 26 * n + 9) := by ring
    omega
  refine Nat.le_trans h1 (Nat.mul_le_mul_left _ ?_)
  have e : (n + 1) ^ 6 = (n + 1) * (n + 1) * (n + 1) * (n + 1) ^ 3 := by ring
  rw [e]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))

theorem cUK_zero (K L N : Nat) (U : Nat → Nat → Int) : cUK K L N U 0 = 0 := by
  unfold cUK
  exact zbx41_zero fun a h1 h2 => zbx41_zero fun b h3 h4 => by
    have ea : a = 0 := by omega
    subst ea
    by_cases h : ((K + 1 : Nat) : Int) * ((0 : Int) * 0) + ((L + 1 : Nat) : Int) * (b * b) =
      ((0 : Nat) : Int)
    · rw [if_pos h, Int.mul_zero]
    · rw [if_neg h]

/-- The canonical domination of `Σ cUK n qⁿ`. -/
theorem dUK {N : Nat} (hN : 0 < N) (K L : Nat) (U : Nat → Nat → Int)
    (hU : ∀ r, r < N → ∀ s, s < N → (U r s).natAbs ≤ 1) (v : R) :
    DBound (g41 (cUK K L N U) (lamU v)) (9 * (10321920 * (Lv41 v + 1) ^ 8)) 0 :=
  CF.qe_dbound (Lv41 v) (lamU_ge v) (cUK_bd6 hN K L U hU) (cUK_zero K L N U)

/-- At most one `i` with `(L+1)(i+1)² = X`. -/
theorem oneK_bd (L : Nat) (X : Int) (g : Nat → Int) {B : Nat} (hg : ∀ i, (g i).natAbs ≤ B) (n : Nat) :
    (chIsum (fun i => if ((L + 1 : Nat) : Int) * (((i : Int) + 1) * ((i : Int) + 1)) = X then g i
      else 0) n).natAbs ≤ B := by
  have hL : (0 : Int) < ((L + 1 : Nat) : Int) := by omega
  rw [cs41_congr (g := fun i => if ((i : Int) + 1) * ((i : Int) + 1) = X / ((L + 1 : Nat) : Int) then
      (if ((L + 1 : Nat) : Int) * (((i : Int) + 1) * ((i : Int) + 1)) = X then g i else 0) else 0)
    fun i _ => by
      beta_reduce
      by_cases h : ((L + 1 : Nat) : Int) * (((i : Int) + 1) * ((i : Int) + 1)) = X
      · rw [if_pos h, if_pos (by rw [← h]; exact (Int.mul_ediv_cancel_left _ (by omega)).symm)]
      · rw [if_neg h]; split <;> rfl]
  exact one17_bd _ _ (fun i => by
    by_cases h : ((L + 1 : Nat) : Int) * (((i : Int) + 1) * ((i : Int) + 1)) = X
    · rw [if_pos h]; exact hg i
    · rw [if_neg h]; exact Nat.zero_le _) n

theorem innerK_bd {N : Nat} (hN : 0 < N) (K L : Nat) {U : Nat → Nat → Int}
    (hU : ∀ r, r < N → ∀ s, s < N → (U r s).natAbs ≤ 1) (n : Nat) (a : Int) :
    (zbx41 (fun b => if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) * (b * b) = (n : Int)
      then U (mdP N a) (mdP N b) * a else 0) n).natAbs ≤
      if a * a ≤ (n : Int) then 3 * a.natAbs else 0 := by
  have hU' : ∀ x y : Int, (U (mdP N x) (mdP N y)).natAbs ≤ 1 := fun x y =>
    hU _ (mdP_lt hN x) _ (mdP_lt hN y)
  have hAa : a * a ≤ ((K + 1 : Nat) : Int) * (a * a) := by
    have h0 := sq_nn41 a
    have : (1 : Int) * (a * a) ≤ ((K + 1 : Nat) : Int) * (a * a) :=
      Int.mul_le_mul_of_nonneg_right (by omega) h0
    omega
  have hBb : ∀ b : Int, 0 ≤ ((L + 1 : Nat) : Int) * (b * b) := fun b =>
    Int.mul_nonneg (by omega) (sq_nn41 b)
  have hgb : ∀ i : Nat, (U (mdP N a) (mdP N ((i : Int) + 1)) * a).natAbs ≤ a.natAbs := fun i => by
    rw [Int.natAbs_mul]
    calc _ ≤ 1 * a.natAbs := Nat.mul_le_mul_right _ (hU' _ _)
      _ = a.natAbs := Nat.one_mul _
  have hgb' : ∀ i : Nat, (U (mdP N a) (mdP N (-((i : Int) + 1))) * a).natAbs ≤ a.natAbs := fun i => by
    rw [Int.natAbs_mul]
    calc _ ≤ 1 * a.natAbs := Nat.mul_le_mul_right _ (hU' _ _)
      _ = a.natAbs := Nat.one_mul _
  by_cases ha : a * a ≤ (n : Int)
  · rw [if_pos ha, zbx41_split3]
    have h1 : (if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) * (0 * 0) = (n : Int) then
        U (mdP N a) (mdP N 0) * a else 0).natAbs ≤ a.natAbs := by
      split
      · rw [Int.natAbs_mul]
        calc _ ≤ 1 * a.natAbs := Nat.mul_le_mul_right _ (hU' _ _)
          _ = a.natAbs := Nat.one_mul _
      · exact Nat.zero_le _
    have h2 : (chIsum (fun i => if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) *
        (((i : Int) + 1) * ((i : Int) + 1)) = (n : Int) then
        U (mdP N a) (mdP N ((i : Int) + 1)) * a else 0) n).natAbs ≤ a.natAbs := by
      rw [cs41_congr (g := fun i => if ((L + 1 : Nat) : Int) * (((i : Int) + 1) * ((i : Int) + 1)) =
          (n : Int) - ((K + 1 : Nat) : Int) * (a * a) then
          U (mdP N a) (mdP N ((i : Int) + 1)) * a else 0) fun i _ => by
        beta_reduce
        by_cases h : ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) *
            (((i : Int) + 1) * ((i : Int) + 1)) = (n : Int)
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]]
      exact oneK_bd L _ _ hgb n
    have h3 : (chIsum (fun i => if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) *
        (-((i : Int) + 1) * -((i : Int) + 1)) = (n : Int) then
        U (mdP N a) (mdP N (-((i : Int) + 1))) * a else 0) n).natAbs ≤ a.natAbs := by
      rw [cs41_congr (g := fun i => if ((L + 1 : Nat) : Int) * (((i : Int) + 1) * ((i : Int) + 1)) =
          (n : Int) - ((K + 1 : Nat) : Int) * (a * a) then
          U (mdP N a) (mdP N (-((i : Int) + 1))) * a else 0) fun i _ => by
        beta_reduce
        have e : -((i : Int) + 1) * -((i : Int) + 1) = ((i : Int) + 1) * ((i : Int) + 1) := by ring
        rw [e]
        by_cases h : ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) *
            (((i : Int) + 1) * ((i : Int) + 1)) = (n : Int)
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]]
      exact oneK_bd L _ _ hgb' n
    have h4 := Int.natAbs_add_le
      ((if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) * (0 * 0) = (n : Int) then
        U (mdP N a) (mdP N 0) * a else 0) +
        chIsum (fun i => if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) *
          (((i : Int) + 1) * ((i : Int) + 1)) = (n : Int) then
          U (mdP N a) (mdP N ((i : Int) + 1)) * a else 0) n)
      (chIsum (fun i => if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) *
        (-((i : Int) + 1) * -((i : Int) + 1)) = (n : Int) then
        U (mdP N a) (mdP N (-((i : Int) + 1))) * a else 0) n)
    have h5 := Int.natAbs_add_le
      (if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) * (0 * 0) = (n : Int) then
        U (mdP N a) (mdP N 0) * a else 0)
      (chIsum (fun i => if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) *
          (((i : Int) + 1) * ((i : Int) + 1)) = (n : Int) then
          U (mdP N a) (mdP N ((i : Int) + 1)) * a else 0) n)
    omega
  · rw [if_neg ha]
    have : zbx41 (fun b => if ((K + 1 : Nat) : Int) * (a * a) + ((L + 1 : Nat) : Int) * (b * b) =
        (n : Int) then U (mdP N a) (mdP N b) * a else 0) n = 0 :=
      zbx41_zero fun b _ _ => by
        have := hBb b
        rw [if_neg (by omega)]
    rw [this]; exact Nat.le_refl _

/-- **`|cUK K L N U n| ≤ 6n`** for every table `|U| ≤ 1`. -/
theorem cUK_lin {N : Nat} (hN : 0 < N) (K L : Nat) {U : Nat → Nat → Int}
    (hU : ∀ r, r < N → ∀ s, s < N → (U r s).natAbs ≤ 1) (n : Nat) :
    (cUK K L N U n).natAbs ≤ 6 * n := by
  unfold cUK
  rw [zbx41_split3]
  exact c17_lin_aux n _ (innerK_bd hN K L hU n)

/-! ## 6. The lattice sum is the `q`-series of its coefficients -/

/-- **The two-scale lattice sum is the `q`-series of the lattice coefficients**, any `N > 0`. -/
theorem LatS_q {N : Nat} (hN : 0 < N) (K L : Nat) (U : Nat → Nat → Int)
    (hU : ∀ r, r < N → ∀ s, s < N → (U r s).natAbs ≤ 1)
    (v : R) {Kb j : Nat} (h : DBound (g41 (cUK K L N U) (lamU v)) Kb j) :
    Eqv (LatS N K L U (tU41 v)) (dLim _ h) := by
  have hU' : ∀ r s, (UtP N U r s).natAbs ≤ 1 := fun r s => by
    unfold UtP
    by_cases h : r < N ∧ s < N
    · rw [if_pos h]; exact hU r h.1 s h.2
    · rw [if_neg h]; decide
  have hUr : ∀ r s n, (UtP N U r s * cv41 (oK K N r) (eK L N s) n).natAbs ≤ 4 * (n + 1) ^ 6 :=
    fun r s n => by
    rw [Int.natAbs_mul]
    calc (UtP N U r s).natAbs * _ ≤ 1 * (4 * (n + 1) ^ 6) :=
          Nat.mul_le_mul (hU' r s) (cvOEK_bd K L N r s n)
      _ = 4 * (n + 1) ^ 6 := Nat.one_mul _
  have hYr : ∀ r n, (UtP N U r 0 * oK K N r n).natAbs ≤ 2 * (n + 1) ^ 6 := fun r n => by
    rw [Int.natAbs_mul]
    have h1 := oK_bd3 K N r n
    have h2 : (n + 1) * (n + 1) ≤ (n + 1) ^ 6 := by
      have h4 : (n + 1) ^ 6 = (n + 1) * (n + 1) * (n + 1) ^ 4 := by ring
      rw [h4]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    calc (UtP N U r 0).natAbs * (oK K N r n).natAbs ≤ 1 * (2 * (n + 1) ^ 6) :=
          Nat.mul_le_mul (hU' r 0) (Nat.le_trans h1 (Nat.mul_le_mul_left _ h2))
      _ = 2 * (n + 1) ^ 6 := Nat.one_mul _
  have cv0 : ∀ r s, cv41 (oK K N r) (eK L N s) 0 = 0 := fun r s => by
    show 0 + oK K N r 0 * eK L N s (0 - 0) = 0
    rw [Nat.sub_self, show eK L N s 0 = 0 from spK_zero _ (eSpP_zero N s)]; ring
  have hcv0 : ∀ r s, UtP N U r s * cv41 (oK K N r) (eK L N s) 0 = 0 := fun r s => by
    rw [cv0]; ring
  have hX : ∀ r s, DBound (g41 (fun n => UtP N U r s * cv41 (oK K N r) (eK L N s) n) (lamU v))
      (4 * (10321920 * (Lv41 v + 1) ^ 8)) 0 := fun r s =>
    CF.qe_dbound (Lv41 v) (lamU_ge v) (hUr r s) (hcv0 r s)
  have hY : ∀ r, DBound (g41 (fun n => UtP N U r 0 * oK K N r n) (lamU v))
      (2 * (10321920 * (Lv41 v + 1) ^ 8)) 0 :=
    fun r => CF.qe_dbound (Lv41 v) (lamU_ge v) (hYr r) (by
      show UtP N U r 0 * oK K N r 0 = 0
      rw [show oK K N r 0 = 0 from spK_zero _ (oSP_zero N r), Int.mul_zero])
  -- one product
  have hOE : ∀ r s, r < N → s < N →
      Eqv (ofZ (UtP N U r s) * (Ocl41 (N - 1) r (tU41 v + R.lnat K) *
          Ecl41 (N - 1) s (tU41 v + R.lnat L)))
        (dLim _ (hX r s) + ofZ (UtP N U r s) * (Ocl41 (N - 1) r (tU41 v + R.lnat K) *
          (if s = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) := by
    intro r s hr hs
    have hcv := CF.qe_dbound (Lv41 v) (lamU_ge v) (cvOEK_bd K L N r s) (cv0 r s)
    have hc : DBound (aconv (g41 (oK K N r) (lamU v)) (g41 (eK L N s) (lamU v))) _ 0 :=
      dbound_of_eqv hcv (aconv41 _ _ _)
    have eP : Eqv (Ocl41 (N - 1) r (tU41 v + R.lnat K) *
        (Psw41 (wcl41 (N - 1) s) (wcl41_bd (N - 1) s) (tU41 v + R.lnat L) +
        Psw41 (wcl41 (N - 1) (cng41 (N - 1) s)) (wcl41_bd (N - 1) _) (tU41 v + R.lnat L)))
        (dLim _ hcv) :=
      eqv_trans (mul_respects (Ocl_qK hN K r hr v) (Ep_qK N L s v))
        (eqv_trans (cmul_lim (dOK hN K r hr v) (dEK N L s v) hc) (dLim_congr _ _ (aconv41 _ _ _)))
    have eU : Eqv (ofZ (UtP N U r s) * dLim _ hcv) (dLim _ (hX r s)) :=
      eqv_trans (eqv_symm (dLim_cmul _ hcv (DBound_cmul _ hcv))) (dLim_congr _ _ fun n => ofZcx41 _ _ _)
    unfold Ecl41
    generalize Psw41 (wcl41 (N - 1) s) (wcl41_bd (N - 1) s) (tU41 v + R.lnat L) +
      Psw41 (wcl41 (N - 1) (cng41 (N - 1) s)) (wcl41_bd (N - 1) _) (tU41 v + R.lnat L) = E at eP
    generalize (if s = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)) = C
    refine eqv_trans ?_ (add_respects (eqv_trans (mul_respects (eqv_refl _) eP) eU) (eqv_refl _))
    exact CE.eqv [ofZ (UtP N U r s), Ocl41 (N - 1) r (tU41 v + R.lnat K), C, E]
      (e1 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.var 3))))
      (e2 := .add (.mul (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 0) (.mul (.var 1) (.var 2))))
      (fun v => by cering) (fun v => by cering)
  -- the constant column
  have hC : ∀ r, r < N → Eqv (esum (fun s => ofZ (UtP N U r s) *
      (Ocl41 (N - 1) r (tU41 v + R.lnat K) *
      (if s = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) N) (dLim _ (hY r)) := by
    intro r hr
    refine eqv_trans (esum_single1 (l := 0) hN fun k _ hk => ?_) ?_
    · show Eqv (ofZ (UtP N U r k) * (Ocl41 (N - 1) r (tU41 v + R.lnat K) *
        (if k = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) _
      rw [if_neg hk]
      exact eqv_trans (mul_respects (eqv_refl _) (mul_zero_eqv _)) (mul_zero_eqv _)
    · show Eqv (ofZ (UtP N U r 0) * (Ocl41 (N - 1) r (tU41 v + R.lnat K) *
        (if (0 : Nat) = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) _
      rw [if_pos rfl]
      refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (CE.eqv
        [Ocl41 (N - 1) r (tU41 v + R.lnat K)]
        (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (fun v => by cering) (fun v => by cering))
        (Ocl_qK hN K r hr v))) ?_
      exact eqv_trans (eqv_symm (dLim_cmul _ (dOK hN K r hr v) (DBound_cmul _ (dOK hN K r hr v))))
        (dLim_congr _ _ fun n => ofZcx41 _ _ _)
  -- the rows
  have hrow : ∀ r, DBound (fun i => esum (fun s => g41 (fun n => UtP N U r s *
      cv41 (oK K N r) (eK L N s) n) (lamU v) i) N + g41 (fun n => UtP N U r 0 * oK K N r n)
        (lamU v) i) _ 0 :=
    fun r => DBound_add (dbound_esum (fun s => hX r s) N) (hY r)
  have hR : ∀ r, r < N → Eqv (esum (fun s => ofZ (UtP N U r s) *
      (Ocl41 (N - 1) r (tU41 v + R.lnat K) * Ecl41 (N - 1) s (tU41 v + R.lnat L))) N)
      (dLim _ (hrow r)) := by
    intro r hr
    refine eqv_trans (esum_respects' fun s hs => hOE r s hr hs) (eqv_trans (esum_add2 _ _ _) ?_)
    refine eqv_trans (add_respects (esum_dLim (fun s => hX r s) N) (hC r hr)) ?_
    exact eqv_symm (dLim_add _ _ _)
  have hU1 : Eqv (LatS N K L U (tU41 v)) (LatS N K L (UtP N U) (tU41 v)) :=
    esum_respects' fun r hr => esum_respects' fun s hs => by
      show Eqv (ofZ (U r s) * _) (ofZ (UtP N U r s) * _)
      unfold UtP; rw [if_pos ⟨hr, hs⟩]; exact eqv_refl _
  have hcU : ∀ n, cUK K L N (UtP N U) n = cUK K L N U n := fun n => by
    unfold cUK
    exact zbx41_congr fun a _ _ => zbx41_congr fun b _ _ => by
      unfold UtP; rw [if_pos (show mdP N a < N ∧ mdP N b < N from ⟨mdP_lt hN a, mdP_lt hN b⟩)]
  refine eqv_trans hU1 ?_
  unfold LatS
  refine eqv_trans (esum_respects' fun r hr => hR r hr)
    (eqv_trans (esum_dLim hrow N) (dLim_congr _ _ fun n => ?_))
  refine eqv_trans (esum_respects' fun r _ => add_respects (esum_ofZC41 _ _ _) (eqv_refl _)) ?_
  refine eqv_trans (esum_respects' fun r _ => eqv_symm (rd_alg _ _ _)) ?_
  refine eqv_trans (esum_respects' fun r _ => mul_respects (ofZ_add _ _) (eqv_refl _)) ?_
  refine eqv_trans (esum_ofZC41 _ _ _) ?_
  show Cx.Eqv (ofZ _ * _) (ofZ (cUK K L N U n) * _)
  rw [← CUK_alt hN, CUK_eq hN, hcU]
  exact eqv_refl _

end TDLean.Millennium.BSD.SXT

/-- info: 'TDLean.Millennium.BSD.SXT.CUK_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SXT.CUK_eq

/-- info: 'TDLean.Millennium.BSD.SXT.cUK_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SXT.cUK_lin

/-- info: 'TDLean.Millennium.BSD.SXT.LatS_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SXT.LatS_q
