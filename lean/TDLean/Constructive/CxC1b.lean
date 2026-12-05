/-
  TDLean.Constructive.CxC1b -- **C1b: the cusp series as the primary lattice series, and (Kg) unconditionally**,
  choice-free.

  Setting: `p = q + 1`, `a₀ : ℕ`, the weight `ph(u, v) = e(a₀(u² + v²)/p)` (`phC q a₀`, `‖ph‖ ≤ 2`), `t ≥ 1/(k+1)`,
  `y = t/2 ≥ 1/(L+1)`, and `R = RZ41 (CF.aN CF.W32) aN_W32_bd k`.

  * **`c1S_shS`** (the coefficient identity on one shell): for `n = m + 1`,

        Σ_{a² + b² = n} c1S(a, b) = e(a₀n/p) · (1/n) · e^{−πny} · a_n(W32)

    from `Σ_{α primary, Nα = n} α = tcP n + i·tcY n` (finite box sums, `Cx.bzz_box`), `tcY n = 0` (`tcY_zero`:
    conjugation `y ↦ −y` preserves primarity, `CF.tcBox_reindex`), and the choice-free
    `CF.thetaCoeff_eq_tcP`, `CF.aN_W32_eq`. On the shell `ph(α mod p) = e(a₀n/p)` (`ph_shell`).
  * **`rt_shS`**: that is the `m`-th term of `R(t − 4a₀i/p)` (`expo_Zp`).
  * **`c1b`** (C1b): `R(t − 4a₀i/p) = Σ_a Σ_b c1S(a, b)` at `y = t/2`, by the shell rearrangement
    `Cx.shell_sum` (the tail domination `c1S_tdom`: `e^{−π|α|²y} ≤ (L'+1)/(|α|² + 1)` from `(1 + x)e^{−x} ≤ 1`).
  * **`kg_c1b`**: **(Kg) proved outright**: `κ(4a₀/p)·Φ̂ = Σ_{u,v<p} e(a₀(u² + v²)/p)·eLab p r (φ(u, v))` for
    `p ≡ 1 (mod 4)`, `p ∣ r² + 1`, via `CxKg.kg_of_lattice`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxC1Shell
import TDLean.Constructive.CxKg
import TDLean.Millennium.BSDpZeroCx3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## Finite integer box sums -/

theorem ofZ_tcS (f : Nat → Int) : ∀ n, Eqv (ofZ (CF.tcS f n)) (esum (fun i => ofZ (f i)) n)
  | 0 => eqv_symm ofZ_zero
  | n + 1 => eqv_trans (eqv_symm (ofZ_add _ _)) (add_respects (ofZ_tcS f n) (eqv_refl _))

theorem fin_alg1 (C X Y x y : Cx) :
    Eqv (C * (X + I * Y) + C * (x + I * y)) (C * ((X + x) + I * (Y + y))) :=
  CE.eqv [C, X, Y, x, y, I] (e1 := .add (.mul (.var 0) (.add (.var 1) (.mul (.var 5) (.var 2))))
      (.mul (.var 0) (.add (.var 3) (.mul (.var 5) (.var 4)))))
    (e2 := .mul (.var 0) (.add (.add (.var 1) (.var 3)) (.mul (.var 5) (.add (.var 2) (.var 4)))))
    (fun v => by cering) (fun v => by cering)

theorem fin_alg0 (C : Cx) : Eqv (ofR (R.ofQ 0)) (C * (ofZ 0 + I * ofZ 0)) :=
  eqv_symm (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (add_respects (eqv_symm ofZ_zero)
    (eqv_trans (mul_respects (eqv_refl _) (eqv_symm ofZ_zero)) (mul_zero_eqv _))) (zero_add' _))) (mul_zero_eqv _))

/-- `Σ_{i<n} C(f i + i·g i) = C(Σ f + i Σ g)`. -/
theorem fin_cplx (C : Cx) (f g : Nat → Int) : ∀ n,
    Eqv (esum (fun i => C * (ofZ (f i) + I * ofZ (g i))) n) (C * (ofZ (CF.tcS f n) + I * ofZ (CF.tcS g n)))
  | 0 => fin_alg0 C
  | n + 1 => eqv_trans (add_respects (fin_cplx C f g n) (eqv_refl _)) (eqv_trans (fin_alg1 _ _ _ _ _)
      (mul_respects (eqv_refl _) (add_respects (ofZ_add _ _) (mul_respects (eqv_refl _) (ofZ_add _ _)))))

/-! ## `Σ_{α primary, Nα = n} Im α = 0` -/

theorem tcQw_negy (n : Nat) (x y : Int) :
    CF.tcQw n (fun _ y => -y) x y = -1 * CF.tcQw n (fun _ y => y) x y := by
  unfold CF.tcQw
  by_cases h : y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : Int)
  · rw [if_pos h, if_pos h]; ring
  · rw [if_neg h, if_neg h]; rfl

theorem prim_negy {n : Nat} {x y : Int} (h : y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : Int)) :
    (-y) % 2 = 0 ∧ (x + -y) % 4 = 1 ∧ x ^ 2 + (-y) ^ 2 = (n : Int) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, by omega, ?_⟩
  rw [← h3]; ring

theorem tcIn_neg {n : Nat} {y : Int} (h : CF.tcIn n y) : CF.tcIn n (-y) := by
  unfold CF.tcIn at *; constructor <;> omega

theorem tcY_reidx (n : Nat) (w w' : Int → Int → Int) (hw : ∀ x y, w' x (-y) = w x y) :
    CF.tcBox n (CF.tcQw n w) = CF.tcBox n (CF.tcQw n w') := by
  refine CF.tcBox_reindex (fun x _ => x) (fun _ y => -y) (fun x _ => x) (fun _ y => -y)
    (fun a c hF => ?_) (fun x y hG => ?_)
  · have hc := CF.tcQw_ne hF
    have hb := CF.norm_box hc.2.2
    refine ⟨hb.1, tcIn_neg hb.2, rfl, Int.neg_neg c, ?_⟩
    show CF.tcQw n w' a (-c) = CF.tcQw n w a c
    rw [CF.tcQw_pos (prim_negy hc), CF.tcQw_pos hc, hw]
  · have hc := CF.tcQw_ne hG
    have hb := CF.norm_box hc.2.2
    refine ⟨hb.1, tcIn_neg hb.2, rfl, Int.neg_neg y, ?_⟩
    show CF.tcQw n w x (-y) = CF.tcQw n w' x y
    have hc' := prim_negy hc
    rw [CF.tcQw_pos hc', CF.tcQw_pos hc, ← hw x (-y), Int.neg_neg]

/-- **`Σ_{α primary, Nα = n} Im α = 0`** (conjugation preserves primarity). -/
theorem tcY_zero (n : Nat) : CF.tcY n = 0 := by
  have e := tcY_reidx n (fun _ y => y) (fun _ y => -y) fun x y => Int.neg_neg y
  have e2 : CF.tcBox n (CF.tcQw n fun _ y => -y) = -1 * CF.tcY n := by
    unfold CF.tcY; rw [← CF.tcBox_mul]; exact CF.tcBox_congr fun x y _ _ => tcQw_negy n x y
  unfold CF.tcY at *
  rw [e2] at e
  omega

/-! ## Primary = `≡ 1 (mod 2+2i)` -/

theorem prim_of_cGc {a b : Int} (h : cGc 4 (a - 1) b) : b % 2 = 0 ∧ (a + b) % 4 = 1 := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by omega, by omega⟩

theorem cGc_of_prim {a b : Int} (h : b % 2 = 0 ∧ (a + b) % 4 = 1) : cGc 4 (a - 1) b := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by omega, by omega⟩

/-! ## The weight `ph(u, v) = e(a₀(u² + v²)/p)` -/

/-- **`ph(u, v) = e(a₀(u² + v²)/p)`**, `p = q + 1`. -/
def phC (q a0 : Nat) (u v : Nat) : Cx := eQ q (a0 * (u * u + v * v))

theorem phC_bd (q a0 : Nat) : ∀ u v, R.Le (norm (phC q a0 u v)) (R.ofQ (mq 2)) := fun _ _ => norm_ee_le _

theorem ph_nat_mod (q a0 m : Nat) (a b : Int) (hs : a * a + b * b = (m : Int) + 1) :
    (a0 * ((a % ((q + 1 : Nat) : Int)).toNat * (a % ((q + 1 : Nat) : Int)).toNat +
      (b % ((q + 1 : Nat) : Int)).toNat * (b % ((q + 1 : Nat) : Int)).toNat)) % (q + 1) =
      ((m + 1) * a0) % (q + 1) := by
  have hp : 0 < q + 1 := Nat.succ_pos q
  have hu := tn_mod_eq a hp
  have hv := tn_mod_eq b hp
  generalize (a % ((q + 1 : Nat) : Int)).toNat = U at hu ⊢
  generalize (b % ((q + 1 : Nat) : Int)).toNat = V at hv ⊢
  refine Int.ofNat.inj (?_ : (((a0 * (U * U + V * V)) % (q + 1) : Nat) : Int) = ((((m + 1) * a0) % (q + 1) : Nat) : Int))
  rw [Int.natCast_emod, Int.natCast_emod]
  generalize hP : ((q + 1 : Nat) : Int) = P at hu hv ⊢
  apply emod_eq_iff_dvd.2
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [hu, hv]
  obtain ⟨c1, h1⟩ := dvd_sub_emod a P
  obtain ⟨c2, h2⟩ := dvd_sub_emod b P
  exact ⟨-(a0 : Int) * (c1 * (a % P + a) + c2 * (b % P + b)), by
    linear_combination (-(a0 : Int) * (a % P + a)) * h1 + (-(a0 : Int) * (b % P + b)) * h2 + (a0 : Int) * hs⟩

/-- **On the shell `Nα = m + 1`, `ph(α mod p) = e(a₀(m+1)/p)`.** -/
theorem ph_shell (q a0 m : Nat) (a b : Int) (hs : a * a + b * b = (m : Int) + 1) :
    Eqv (phC q a0 ((a % ((q + 1 : Nat) : Int)).toNat) ((b % ((q + 1 : Nat) : Int)).toNat))
      (eQ q ((m + 1) * a0)) := by
  unfold phC
  refine eqv_trans (eQ_mod q _) (eqv_trans ?_ (eqv_symm (eQ_mod q _)))
  rw [ph_nat_mod q a0 m a b hs]
  exact eqv_refl _

/-! ## One shell -/

/-- The shell constant `e(a₀(m+1)/p) · (1/(m+1)) · e^{−π(m+1)y}`. -/
abbrev shC (q a0 m : Nat) (y : R) : Cx := eQ q ((m + 1) * a0) * (ofR (R.ofQ (invSucc m)) * gq y ((m : Int) + 1))

theorem sq_eq (x : Int) : x ^ 2 = x * x := by ring

theorem wA_shell {a b : Int} {m : Nat} (hs : a * a + b * b = (m : Int) + 1) :
    Eqv (wA a b) (ofR (R.ofQ (invSucc m)) * (ofZ a + I * ofZ b)) := by
  unfold wA clnq
  rw [hs, show (((m : Int) + 1).toNat - 1) = m by omega]
  exact eqv_refl _

theorem shell_alg (E W A G : Cx) : Eqv (E * (W * A * G)) ((E * (W * G)) * A) :=
  CE.eqv [E, W, A, G] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 3))) (.var 2)) (fun v => by cering) (fun v => by cering)

theorem tcQw_zero_of {n : Nat} {w : Int → Int → Int} {x y : Int}
    (h : ¬(y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : Int))) : CF.tcQw n w x y = 0 := by
  unfold CF.tcQw; rw [if_neg h]

theorem cplx_zero (C : Cx) : Eqv (C * (ofZ 0 + I * ofZ 0)) (ofR (R.ofQ 0)) := eqv_symm (fin_alg0 C)

/-- **The summand on a shell**: `[Nα = m+1] c1S(α) = shC · (tcQw_x(α) + i tcQw_y(α))`. -/
theorem c1S_shell_pt (q a0 m : Nat) (y : R) (a b : Int) :
    Eqv (shE (c1S (q + 1) (phC q a0) y) m a b)
      (shC q a0 m y * (ofZ (CF.tcQw (m + 1) (fun x _ => x) a b) + I * ofZ (CF.tcQw (m + 1) (fun _ y => y) a b))) := by
  by_cases hs : a * a + b * b = (m : Int) + 1
  · by_cases hp : cGc 4 (a - 1) b
    · have hc : b % 2 = 0 ∧ (a + b) % 4 = 1 ∧ a ^ 2 + b ^ 2 = ((m + 1 : Nat) : Int) := by
        refine ⟨(prim_of_cGc hp).1, (prim_of_cGc hp).2, ?_⟩
        rw [sq_eq, sq_eq, hs]; push_cast; ring
      rw [CF.tcQw_pos hc, CF.tcQw_pos hc]
      refine eqv_trans (eqv_trans (mul_respects (ifc_pos hs) (eqv_refl _)) (one_mul_eqv' _)) ?_
      unfold c1S cgT
      refine eqv_trans (eqv_trans (mul_respects (ifc_pos hp) (eqv_refl _)) (one_mul_eqv' _)) ?_
      refine eqv_trans (mul_respects (ph_shell q a0 m a b hs) (mul_respects (wA_shell hs)
        (eqv_trans (gq_mul y _ _) (gq_congr y hs)))) ?_
      exact shell_alg _ _ _ _
    · have hc : ¬(b % 2 = 0 ∧ (a + b) % 4 = 1 ∧ a ^ 2 + b ^ 2 = ((m + 1 : Nat) : Int)) :=
        fun h => hp (cGc_of_prim ⟨h.1, h.2.1⟩)
      rw [tcQw_zero_of hc, tcQw_zero_of hc]
      refine eqv_trans (eqv_trans (mul_respects (ifc_pos hs) (eqv_refl _)) (one_mul_eqv' _)) ?_
      unfold c1S
      exact eqv_trans (eqv_trans (mul_respects (ifc_neg hp) (eqv_refl _)) (zmul_c _)) (fin_alg0 _)
  · have hc : ∀ {w : Int → Int → Int}, CF.tcQw (m + 1) w a b = 0 := fun {w} => tcQw_zero_of fun h => hs (by
      have h3 := h.2.2; rw [sq_eq, sq_eq] at h3; rw [h3]; push_cast; ring)
    rw [hc, hc]
    exact eqv_trans (eqv_trans (mul_respects (ifc_neg hs) (eqv_refl _)) (zmul_c _)) (fin_alg0 _)

theorem tcQw_box {n : Nat} {w : Int → Int → Int} {a b : Int}
    (h : ((n : Int) < a ∨ a < -(n : Int)) ∨ ((n : Int) < b ∨ b < -(n : Int))) : CF.tcQw n w a b = 0 := by
  refine tcQw_zero_of fun hc => ?_
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := CF.norm_box hc.2.2
  rcases h with (h | h) | (h | h) <;> omega

/-- **The shell sum** `S(m) = e(a₀(m+1)/p) · (1/(m+1)) · e^{−π(m+1)y} · a_{m+1}(W32)`. -/
theorem c1S_shS (q a0 : Nat) {y : R} {K : Nat} (hT : TDom (c1S (q + 1) (phC q a0) y) K) (m : Nat) :
    Eqv (shS hT m) (shC q a0 m y * ofZ (CF.aN CF.W32 (m + 1))) := by
  have hP : PDomZ (fun a b => shC q a0 m y * (ofZ (CF.tcQw (m + 1) (fun x _ => x) a b) +
      I * ofZ (CF.tcQw (m + 1) (fun _ y => y) a b))) K 1 :=
    pd_of_eqv (pd_le (tdom_pd hT) fun _ _ => ifc_mul_le _ _) fun a b => eqv_symm (c1S_shell_pt q a0 m y a b)
  refine eqv_trans (bzz_congr _ hP (c1S_shell_pt q a0 m y)) ?_
  refine eqv_trans (bzz_box hP (m + 1) fun a b h => by rw [tcQw_box h, tcQw_box h]; exact cplx_zero _) ?_
  refine eqv_trans (esum_respects' fun i _ => fin_cplx _ _ _ _) (eqv_trans (fin_cplx _ _ _ _) ?_)
  have e1 : CF.tcS (fun i => CF.tcS (fun j => CF.tcQw (m + 1) (fun x _ => x) ((i : Int) - ((m + 1 : Nat) : Int))
      ((j : Int) - ((m + 1 : Nat) : Int))) (2 * (m + 1) + 1)) (2 * (m + 1) + 1) = CF.aN CF.W32 (m + 1) := by
    rw [CF.aN_W32_eq (m + 1) (Nat.succ_pos m), CF.thetaCoeff_eq_tcP]; rfl
  have e2 : CF.tcS (fun i => CF.tcS (fun j => CF.tcQw (m + 1) (fun _ y => y) ((i : Int) - ((m + 1 : Nat) : Int))
      ((j : Int) - ((m + 1 : Nat) : Int))) (2 * (m + 1) + 1)) (2 * (m + 1) + 1) = 0 := tcY_zero (m + 1)
  rw [e1, e2]
  exact mul_respects (eqv_refl _) (eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _)
    (eqv_symm ofZ_zero)) (mul_zero_eqv _))) (eqv_symm (Cx.add_zero' _)))

/-! ## The cusp term -/

theorem lamt_alg (m : Nat) (t : R) :
    R.Eqv (-(LamZ41 m * t)) (-(R.pi * R.ofQ (ofInt ((m : Int) + 1)) * (R.ofQ (invSucc 1) * t))) :=
  RE.eqv [R.pi, t] (e1 := .neg (.mul (.mul (.var 0) (.const (mq (m + 1) * invSucc 1))) (.var 1)))
    (e2 := .neg (.mul (.mul (.var 0) (.const (ofInt ((m : Int) + 1)))) (.mul (.const (invSucc 1)) (.var 1))))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = z; unfold Q.Eqv mq ofInt invSucc
      simp only [neg_num, neg_den, mul_num, mul_den]; push_cast; ring

/-- `e^{−Λₘ(t − 4a₀i/p)} = e^{−π(m+1)t/2} e(a₀(m+1)/p)`. -/
theorem exp_cusp (q a0 m : Nat) (t : R) :
    Eqv (exp (-(ofR (LamZ41 m)) * (⟨t, R.ofQ (-(mq (4 * a0) * invSucc q))⟩ : Cx)))
      (gq (R.ofQ (invSucc 1) * t) ((m : Int) + 1) * eQ q ((m + 1) * a0)) :=
  eqv_trans (exp_respects (expo_Zp q m a0 t)) (eqv_trans (exp_add _ _) (mul_respects
    (eqv_trans (exp_respects (eqv_trans (negmul_Z41d _ _) (neg_ofR' _))) (eqv_trans (exp_ofR _)
      (ofR_respects' (R.exp_respects (lamt_alg m t))))) (eqv_refl _)))

theorem rt_alg (Z W G E : Cx) : Eqv (Z * W * (G * E)) ((E * (W * G)) * Z) :=
  CE.eqv [Z, W, G, E] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 3) (.mul (.var 1) (.var 2))) (.var 0)) (fun v => by cering) (fun v => by cering)

/-- **The `m`-th term of `R(t − 4a₀i/p)` is the shell sum.** -/
theorem rt_shS (q a0 : Nat) (t : R) {K : Nat} (hT : TDom (c1S (q + 1) (phC q a0) (R.ofQ (invSucc 1) * t)) K)
    (m : Nat) :
    Eqv (shS hT m) (rtZ41 (CF.aN CF.W32) m ⟨t, R.ofQ (-(mq (4 * a0) * invSucc q))⟩) :=
  eqv_trans (c1S_shS q a0 hT m) (eqv_symm (eqv_trans (mul_respects (eqv_refl _) (exp_cusp q a0 m t))
    (rt_alg _ _ _ _)))

/-! ## The tail domination of the summand -/

theorem gq_half (y : R) (X : Int) :
    Eqv (gq y X) (gq (R.ofQ (invSucc 1) * y) X * gq (R.ofQ (invSucc 1) * y) X) :=
  eqv_symm (eqv_trans (gq_mul _ X X) (ofR_respects' (R.exp_respects (RE.eqv [R.pi, y]
    (e1 := .neg (.mul (.mul (.var 0) (.const (ofInt (X + X)))) (.mul (.const (invSucc 1)) (.var 1))))
    (e2 := .neg (.mul (.mul (.var 0) (.const (ofInt X))) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = z; unfold Q.Eqv ofInt invSucc
      simp only [neg_num, neg_den, mul_num, mul_den]; push_cast; ring))))

theorem gq_q (L S : Nat) : Q.Le 1 (mq (L + 1) * invSucc S * (1 + mq S * invSucc L)) := by
  unfold Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den, add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast
  ring_nf
  have h1 : (0 : Int) ≤ (S : Int) * (L : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have h2 : (0 : Int) ≤ (L : Int) ^ 2 := by rw [sq_eq]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have h3 : (0 : Int) ≤ (S : Int) * (L : Int) ^ 2 := Int.mul_nonneg (Int.natCast_nonneg _) h2
  have h4 : (0 : Int) ≤ (L : Int) ^ 3 := by
    rw [show (L : Int) ^ 3 = (L : Int) ^ 2 * L by ring]; exact Int.mul_nonneg h2 (Int.natCast_nonneg _)
  generalize (S : Int) * (L : Int) = P at *
  generalize (S : Int) * (L : Int) ^ 2 = P2 at *
  generalize (L : Int) ^ 2 = P3 at *
  generalize (L : Int) ^ 3 = P4 at *
  omega

/-- **`e^{−πSy} ≤ (L+1)/(S+1)`** for `y ≥ 1/(L+1)`. -/
theorem gq_inv_le {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) (S : Nat) :
    R.Le (norm (gq y (S : Int))) (R.ofQ (mq (L + 1) * invSucc S)) := by
  have hy0 : R.Le (R.ofQ 0) y := R.le_trans (R.ofQ_le (invSucc_nonneg L)) hy
  have hS0 : R.Le (R.ofQ 0) (R.ofQ (ofInt (S : Int))) := R.ofQ_le (ofInt_nonneg _)
  have hpi1 : R.Le (R.ofQ 1) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi
  have hx0 : R.Le (R.ofQ 0) (R.pi * R.ofQ (ofInt (S : Int)) * y) := R.mul_nonneg (R.mul_nonneg bpi_nn hS0) hy0
  -- x ≥ S/(L+1)
  have hxl : R.Le (R.ofQ (mq S * invSucc L)) (R.pi * R.ofQ (ofInt (S : Int)) * y) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) ?_
    refine R.le_trans (R.mul_le_mul_left' hS0 hy) ?_
    refine R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (ofInt (S : Int))] (e1 := .var 0)
      (e2 := .mul (.const 1) (.var 0)) fun v => by qr2)) (R.mul_le_mul_nonneg hpi1 hS0)) hy0
  refine R.le_of_eqv_of_le (gq_norm y (S : Int)) ?_
  generalize R.pi * R.ofQ (ofInt (S : Int)) * y = x at hx0 hxl ⊢
  have hE := one_add_exp_neg hx0
  have hE0 := R.exp_nonneg (-x)
  have hc0 : Q.Le 0 (mq (L + 1) * invSucc S) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  -- 1 ≤ c(1 + x)
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq (L + 1) * invSucc S) * (R.ofQ 1 + x)) :=
    R.le_trans (R.ofQ_le (gq_q L S)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (mq (L + 1) * invSucc S * (1 + mq S * invSucc L)))
      (e2 := .mul (.const (mq (L + 1) * invSucc S)) (.add (.const 1) (.const (mq S * invSucc L)))) fun v => Q.eqv_refl _))
      (R.mul_le_mul_left' (R.ofQ_le hc0) (R.add_le_add (R.le_refl _) hxl)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-x)] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
    fun v => by qr2)) (R.le_trans (R.mul_le_mul_nonneg h1 hE0) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [x, R.exp (-x)]
    (e1 := .mul (.mul (.const (mq (L + 1) * invSucc S)) (.add (.const 1) (.var 0))) (.var 1))
    (e2 := .mul (.const (mq (L + 1) * invSucc S)) (.mul (.add (.const 1) (.var 0)) (.var 1))) fun v => by qring))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hc0) hE) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (L + 1) * invSucc S)) (.const 1)) (e2 := .const (mq (L + 1) * invSucc S))
      fun v => by qringc)))

theorem gq_four (P Q' : Cx) : Eqv ((P * P) * (Q' * Q')) ((P * Q') * (P * Q')) :=
  CE.eqv [P, Q'] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)

theorem hy_half {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) :
    R.Le (R.ofQ (invSucc (2 * L + 1))) (R.ofQ (invSucc 1) * y) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * L + 1)))
    (e2 := .mul (.const (invSucc 1)) (.const (invSucc L))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; ring))
    (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hy)

theorem tdom_alg (c W : Nat) (s : Nat) (x z : R) :
    R.Eqv (R.ofQ (mq 2) * (R.ofQ (mq 2) * (((R.ofQ (mq c) * x) * (R.ofQ (mq c) * z)) * R.ofQ (mq W * invSucc s))))
      (R.ofQ (mq (4 * c * c * W) * invSucc s) * (x * z)) :=
  RE.eqv [x, z] (e1 := .mul (.const (mq 2)) (.mul (.const (mq 2)) (.mul (.mul (.mul (.const (mq c)) (.var 0))
      (.mul (.const (mq c)) (.var 1))) (.const (mq W * invSucc s)))))
    (e2 := .mul (.const (mq (4 * c * c * W) * invSucc s)) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = z; unfold Q.Eqv mq ofInt invSucc
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; ring

theorem c1S_gq (L : Nat) {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) (a b : Int) :
    R.Le (norm (gq y (a * a) * gq y (b * b)))
      (((R.ofQ (mq (latKP (2 * L + 1) + 1)) * bRp 0 (zi a)) * (R.ofQ (mq (latKP (2 * L + 1) + 1)) * bRp 0 (zi b))) *
        R.ofQ (mq (2 * L + 1 + 1) * invSucc (a * a + b * b).toNat)) := by
  have hy' := hy_half hy
  have ga := zd_gE hy' a
  have gb := zd_gE hy' b
  have hs := sq_add_nonneg a b
  have gs := gq_inv_le hy' (a * a + b * b).toNat
  have es : Eqv (gq (R.ofQ (invSucc 1) * y) (((a * a + b * b).toNat : Nat) : Int))
      (gq (R.ofQ (invSucc 1) * y) (a * a + b * b)) := gq_congr _ (Int.toNat_of_nonneg hs)
  have eG : Eqv (gq y (a * a) * gq y (b * b)) ((gq (R.ofQ (invSucc 1) * y) (a * a) * gq (R.ofQ (invSucc 1) * y) (b * b)) *
      gq (R.ofQ (invSucc 1) * y) (((a * a + b * b).toNat : Nat) : Int)) :=
    eqv_trans (mul_respects (gq_half y _) (gq_half y _)) (eqv_trans (gq_four _ _)
      (mul_respects (eqv_refl _) (eqv_trans (gq_mul _ _ _) (eqv_symm es))))
  have b1 := cl_mul_le ga gb (norm_nonneg _) (norm_nonneg _)
  have b2 := R.le_trans (norm_mul_le _ _) b1
  have b3 := cl_mul_le b2 gs (norm_nonneg _) (norm_nonneg _)
  exact R.le_of_eqv_of_le (norm_respects eG) (R.le_trans (norm_mul_le _ _) b3)

/-- **The tail domination of `c1S`**: `‖c1S(α)‖ ≤ K/(|α|² + 1) ρ(a) ρ(b)`. -/
theorem c1S_tdom (q a0 : Nat) {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) :
    TDom (c1S (q + 1) (phC q a0) y) (4 * (latKP (2 * L + 1) + 1) * (latKP (2 * L + 1) + 1) * (2 * L + 1 + 1)) :=
  fun a b => by
    have bG := c1S_gq L hy a b
    have h3 := R.le_trans (norm_mul_le_of (wA_le a b)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) bG)
    have h2 := R.le_trans (norm_mul_le_of (phC_bd q a0 ((a % ((q + 1 : Nat) : Int)).toNat)
      ((b % ((q + 1 : Nat) : Int)).toNat))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) h3)
    have h1 := R.le_trans (ifc_mul_le (cGc 4 (a - 1) b) _) h2
    have h4 := R.le_trans h1 (R.le_of_eqv (tdom_alg (latKP (2 * L + 1) + 1) (2 * L + 1 + 1) (a * a + b * b).toNat
      (bRp 0 (zi a)) (bRp 0 (zi b))))
    exact h4

theorem c1S_zero (q a0 : Nat) (y : R) : Eqv (c1S (q + 1) (phC q a0) y 0 0) (ofR (R.ofQ 0)) := by
  have h : ¬ cGc 4 (0 - 1) 0 := fun ⟨h1, _⟩ => by omega
  unfold c1S
  exact eqv_trans (mul_respects (ifc_neg h) (eqv_refl _)) (zmul_c _)

/-! ## C1b and (Kg) -/

/-- **C1b**: `R(t − 4a₀i/p) = Σ_a Σ_b [α ≡ 1 (2+2i)] e(a₀Nα/p) e^{−πNα t/2}/ᾱ` for `t ≥ 1/(k+1)`, `t/2 ≥ 1/(L+1)`. -/
theorem c1b (q a0 : Nat) (t : R) (k L : Nat) (hk : R.Le (R.ofQ (invSucc k)) t)
    (hy : R.Le (R.ofQ (invSucc L)) (R.ofQ (invSucc 1) * t)) :
    Eqv (RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a0) * invSucc q))⟩)
      (bzs (fun a => bzs (fun b => c1S (q + 1) (phC q a0) (R.ofQ (invSucc 1) * t) a b)
        (pd_row (c1S_dom (q + 1) (phC_bd q a0) hy) a)) (pd_R (c1S_dom (q + 1) (phC_bd q a0) hy))) := by
  have hT := c1S_tdom q a0 hy
  have hw : R.Le (R.ofQ (invSucc k)) (⟨t, R.ofQ (-(mq (4 * a0) * invSucc q))⟩ : Cx).re := hk
  have hR := fun m => rtZ41_norm aN_W32_bd m k hw
  have hS : DBound (shS hT) _ _ := dbound_of_eqv hR (rt_shS q a0 t hT)
  have e1 := RZ41_eq aN_W32_bd hw
  have e2 := dLim_congr hR hS fun m => eqv_symm (rt_shS q a0 t hT m)
  have e3 := shell_sum hT (c1S_zero q a0 _) hS
  have e4 := bzz_congr (tdom_pd hT) (c1S_dom (q + 1) (phC_bd q a0) hy) fun a b => eqv_refl _
  exact eqv_trans e1 (eqv_trans e2 (eqv_trans (eqv_symm e3) e4))

/-- **(Kg), unconditionally**: for `p = q + 1 ≡ 1 (mod 4)` and `p ∣ r² + 1`,
`κ(4a₀/p)·Φ̂ = Σ_{u,v<p} e(a₀(u² + v²)/p)·eLab p r ((u + r v) mod p) ((u + (p − r) v) mod p)`. -/
theorem kg_c1b {q r : Nat} {m : Int} (hm : ((q + 1 : Nat) : Int) = 4 * m + 1)
    (hr : ((q + 1 : Nat) : Int) ∣ (r : Int) * r + 1) (hrp : r ≤ q + 1) (a0 : Nat) :
    Eqv (gZ41 (K41.kappa a0 (q + 1)) * PhZ41)
      (esum (fun u => esum (fun v => phC q a0 u v *
        eLab (q + 1) r ((u + r * v) % (q + 1)) ((u + (q + 1 - r) * v) % (q + 1))) (q + 1)) (q + 1)) :=
  kg_of_lattice hm hr hrp a0 2 (phC q a0) (phC_bd q a0) fun t k L hk hy => c1b q a0 t k L hk hy

end TDLean.Millennium.BSD.MCx
