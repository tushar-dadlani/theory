/-
  TDLean.Constructive.CxLiRes -- **W1051: the residue of order `k` on a rectangle, uniform in `k`** (move 14, L4 step 1).

  For a rectangle `r` around a rational point `p = (p_x, p_y)` (with a rational margin `1/(E₀+1)`), write
  `u = z − p` and `K = kern p (E₀+1)` (`= 1/(z − p)` on `∂r`).

  * `Cx.roK_hasDeriv`: `K′ = −K²` on the far part of a box around `p` (the centre-`p` form of `Cx.kern_hasDeriv`);
  * `Cx.ro_int_K`: **`∮ K^{m+2} = 0`** for every `m` (antiderivative `K^{m+1}`, power rule `Cx.pow_hasDB` composed
    with `K`), `Cx.ro_int_U`: **`∮ u^p = 0`** for every `p` (antiderivative `u^{p+1}`), `Cx.ro_int_K1`:
    **`∮ K = 2πi`** (`Cx.rect_cif`);
  * `Cx.ro_mono_lo`, `Cx.ro_mono_eq`, `Cx.ro_mono_hi`: `∮ u^j K^{k+1} = 2πi·[j = k]` (on `∂r`, `u·K = 1`);
  * **`Cx.ro_resid`** (the residue of order `k + 1`): if `F` is approximated on `r` by the polynomials
    `P_N(z) = Σ_{j<N} f_j (z − p)^j` — for every `n` some `N > k` with `‖F − P_N‖ ≤ 1/(n+1)` on `r` — then

        ∮_{∂r} F(z)·K(z)^{k+1} dz = 2πi·f_k.

    Uniform in `k`: no holomorphy of a remainder is used, only the explicit approximation (e.g. a geometric
    remainder `C·ρ^N`), so the constants may grow with `k` and `N`.

  This is the lemma that turns the Taylor coefficients of `ξ′/ξ` at `s = 1` into the contribution of the poles of
  the Li weights. RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiIdent
import TDLean.Constructive.CxLogPolyE
import TDLean.Constructive.CxRectExact
import TDLean.Constructive.CxIntHolo
import TDLean.Constructive.CxPsiHolo
import TDLean.Constructive.CxRouche
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The kernel around a rational centre -/

/-- The far part of a box around `p`. -/
abbrev roFB (px py : Q) (E0 B : Nat) (z : Cx) : Prop := Far px py E0 z ∧ PBox px py B z

/-- The kernel `1/(z − p)` (clamped near `p`). -/
abbrev roK (px py : Q) (E0 : Nat) (z : Cx) : Cx := kern px py (E0 + 1) z

/-- `u = z − p`. -/
abbrev roU (px py : Q) (z : Cx) : Cx := z + -ctr px py

theorem roFB_respects {px py : Q} {E0 B : Nat} {a b : Cx} (e : Eqv a b) (h : roFB px py E0 B a) :
    roFB px py E0 B b := by
  have er : R.Eqv (a.re + -R.ofQ px) (b.re + -R.ofQ px) := R.add_respects e.1 (R.eqv_refl _)
  have ei : R.Eqv (a.im + -R.ofQ py) (b.im + -R.ofQ py) := R.add_respects e.2 (R.eqv_refl _)
  refine ⟨?_, R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm er)) h.2.1,
    R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm ei)) h.2.2⟩
  rcases h.1 with h1 | h1
  · exact Or.inl (R.le_trans h1 (R.le_of_eqv (R.abs_respects er)))
  · exact Or.inr (R.le_trans h1 (R.le_of_eqv (R.abs_respects ei)))

theorem pbox_respects {px py : Q} {B : Nat} {a b : Cx} (e : Eqv a b) (h : PBox px py B a) : PBox px py B b :=
  ⟨R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_symm e.1) (R.eqv_refl _))) h.1,
   R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_symm e.2) (R.eqv_refl _))) h.2⟩

theorem ro_c10 : Eqv (ofR (R.ofQ 1) + ofR (R.ofQ 0)) (ofR (R.ofQ 1)) :=
  ⟨RE.eqv [] (e1 := .add (.const 1) (.const 0)) (e2 := .const 1) fun _ => by simp only [RE.ev]; decide,
   RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide⟩

theorem ro_negz : Eqv (-ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide,
   RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide⟩

theorem ro_mul1 (X : Cx) : Eqv (X * ofR (R.ofQ 1)) X :=
  CE.eqv [X] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

theorem roK_mul {px py : Q} {E0 B : Nat} {z : Cx} (h : roFB px py E0 B z) :
    Eqv (roU px py z * roK px py E0 z) (ofR (R.ofQ 1)) :=
  kern_mul (far_dsq (Nat.le_refl E0) h.1)

theorem roU_add (z h : Cx) (px py : Q) : Eqv (roU px py (z + h)) (roU px py z + h) :=
  CE.eqv [z, h, ctr px py] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) (fun v => by cering) (fun v => by cering)

/-- **`K′ = −K²`** on the far part of the box around `p`. -/
theorem roK_hasDeriv (px py : Q) (E0 B : Nat) :
    HasDerivOnD (roFB px py E0 B) (fun z _ => roK px py E0 z) (fun z _ => -(roK px py E0 z * roK px py E0 z))
      (fun k => rxBK E0 B * rxBK E0 B * rxBK E0 B * (k + 1)) := by
  intro k z h hz hzh hh
  show R.Le (norm (roK px py E0 (z + h) + -roK px py E0 z + -(-(roK px py E0 z * roK px py E0 z) * h)))
    (R.ofQ (invSucc k) * norm h)
  have b0 : R.Le (norm (roK px py E0 z)) (R.ofQ (mq (rxBK E0 B))) := kern_bd_box hz.2
  have b1 : R.Le (norm (roK px py E0 (z + h))) (R.ofQ (mq (rxBK E0 B))) := kern_bd_box hzh.2
  have a0 := roK_mul hz
  have a1 : Eqv ((roU px py z + h) * roK px py E0 (z + h)) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_symm (roU_add z h px py)) (eqv_refl _)) (roK_mul hzh)
  generalize roK px py E0 z = K0 at a0 b0 ⊢
  generalize roK px py E0 (z + h) = K1 at a1 b1 ⊢
  generalize roU px py z = zc at a0 a1
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (rxkder_alg zc h K0 K1) (eqv_trans (add_respects (eqv_refl _)
    (mul_respects (add_respects (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects a0)))
      (neg_respects (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects a1))))) (eqv_refl _)))
    (rxkz_alg _ _ _ _)))) ?_
  have hn := norm_nonneg h
  have hb3 : R.Le (norm (K0 * K0 * K1)) (R.ofQ (mq (rxBK E0 B * rxBK E0 B * rxBK E0 B))) := bd_mul (bd_mul b0 b0) b1
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hb3 (norm_mul_le h h) (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _)) ?_)
  have hs : R.Le (norm h * norm h) (R.ofQ (invSucc (rxBK E0 B * rxBK E0 B * rxBK E0 B * (k + 1))) * norm h) :=
    R.mul_le_mul_nonneg hh hn
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hs) ?_
  generalize norm h = η at hn ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [η] (e1 := .mul (.const (mq (rxBK E0 B * rxBK E0 B * rxBK E0 B)))
    (.mul (.const (invSucc (rxBK E0 B * rxBK E0 B * rxBK E0 B * (k + 1)))) (.var 0)))
    (e2 := .mul (.mul (.const (mq (rxBK E0 B * rxBK E0 B * rxBK E0 B)))
      (.const (invSucc (rxBK E0 B * rxBK E0 B * rxBK E0 B * (k + 1))))) (.var 0)) fun v => by qrc))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) hn)

/-! ## Uniform continuity and bounds of powers -/

theorem ro_ucs_const (D : Cx → Prop) (c : Cx) : UCS D (fun _ => c) (fun _ => 0) := fun k _ _ _ _ _ =>
  R.le_trans (R.le_of_eqv (norm_zero_eqv (CE.eqv [c] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering)))) (R.ofQ_le (invSucc_nonneg k))

theorem ro_pow_bd {D : Cx → Prop} {g : Cx → Cx} {B : Nat} (hB : ∀ z, D z → R.Le (norm (g z)) (R.ofQ (mq B))) (n : Nat) :
    ∀ z, D z → R.Le (norm (pow (g z) n)) (R.ofQ (mq (B ^ n))) := fun z hz => pow_DB (hB z hz) n

/-- Powers of a bounded uniformly continuous function are uniformly continuous. -/
theorem ro_pow_ucs {D : Cx → Prop} {g : Cx → Cx} {ω : Nat → Nat} (hg : UCS D g ω) {B : Nat}
    (hB : ∀ z, D z → R.Le (norm (g z)) (R.ofQ (mq B))) : ∀ n, ∃ ω', UCS D (fun z => pow (g z) n) ω'
  | 0 => ⟨_, ro_ucs_const D _⟩
  | n + 1 => match ro_pow_ucs hg hB n with
    | ⟨_, h⟩ => ⟨_, ucs_mul h hg (ro_pow_bd hB n) hB⟩

theorem roU_ucs (px py : Q) (D : Cx → Prop) : UCS D (roU px py) (fun k => k) := fun k z w _ _ h =>
  R.le_of_eqv_of_le (norm_respects (CE.eqv [z, w, ctr px py] (e1 := .add (.add (.var 0) (.neg (.var 2)))
    (.neg (.add (.var 1) (.neg (.var 2))))) (e2 := .add (.var 0) (.neg (.var 1))) (fun v => by cering)
      (fun v => by cering))) h

/-! ## Power rules -/

theorem dball_respects {B : Nat} {a b : Cx} (e : Eqv a b) (h : DBall B a) : DBall B b :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm e)) h

theorem ro_bd_big {a : Cx} {A C : Nat} (h : R.Le (norm a) (R.ofQ (mq A))) (hAC : A ≤ C) :
    R.Le (norm a) (R.ofQ (mq C)) := R.le_trans h (mq_cast_le hAC)

/-- `(K^{m+1})′ = (m+1)K^m·(−K²)` on the far part. -/
theorem roKp_hasDeriv (px py : Q) (E0 B m : Nat) : ∃ ω, HasDerivOnD (roFB px py E0 B)
    (fun z _ => pow (roK px py E0 z) (m + 1))
    (fun z _ => (ofR (R.ofQ (mq (m + 1))) * pow (roK px py E0 z) m) * -(roK px py E0 z * roK px py E0 z)) ω := by
  obtain ⟨ω, hp⟩ := pow_hasDB (rxBK E0 B) m
  have hKb : ∀ z (hz : roFB px py E0 B z), R.Le (norm (roK px py E0 z)) (R.ofQ (mq (rxBK E0 B))) :=
    fun z hz => kern_bd_box hz.2
  exact ⟨_, compD (E := DBall (rxBK E0 B)) dball_respects hp (fun e => pow_respects e _)
    (roK_hasDeriv px py E0 B) hKb (B := (m + 1) * rxBK E0 B ^ m + rxBK E0 B * rxBK E0 B)
    (fun z hz => ro_bd_big (bd_mul (norm_ofQ_le (m + 1)) (pow_DB (hKb z hz) m)) (Nat.le_add_right _ _))
    (fun z hz => ro_bd_big (bd_neg (bd_mul (hKb z hz) (hKb z hz))) (Nat.le_add_left _ _))⟩

theorem roU_hasDeriv (px py : Q) (D : Cx → Prop) :
    ∃ ω, HasDerivOnD D (fun z _ => roU px py z) (fun _ _ => ofR (R.ofQ 1)) ω :=
  ⟨_, hasDerivOnD_congrG (addD (id_hasDerivOnD D) (const_hasDerivOnD D (-ctr px py))) (fun _ _ => ro_c10)⟩

/-- `(u^{p+1})′ = (p+1)u^p·1` on the box. -/
theorem roUp_hasDeriv (px py : Q) (B p : Nat) : ∃ ω, HasDerivOnD (PBox px py B)
    (fun z _ => pow (roU px py z) (p + 1))
    (fun z _ => (ofR (R.ofQ (mq (p + 1))) * pow (roU px py z) p) * ofR (R.ofQ 1)) ω := by
  obtain ⟨ω, hp⟩ := pow_hasDB (2 * B) p
  obtain ⟨ωu, hu⟩ := roU_hasDeriv px py (PBox px py B)
  have hUb : ∀ z (hz : PBox px py B z), R.Le (norm (roU px py z)) (R.ofQ (mq (2 * B))) := fun z hz => pbox_norm hz
  exact ⟨_, compD (E := DBall (2 * B)) dball_respects hp (fun e => pow_respects e _)
    hu hUb (B := (p + 1) * (2 * B) ^ p + 1)
    (fun z hz => ro_bd_big (bd_mul (norm_ofQ_le (p + 1)) (pow_DB (hUb z hz) p)) (Nat.le_add_right _ _))
    (fun z hz => ro_bd_big (R.le_of_eqv_of_le norm_ofR_one lq_one_le) (Nat.le_add_left _ _))⟩

/-! ## Cancelling a positive integer factor -/

theorem ro_one (c : Nat) : Eqv (ofR (R.ofQ (invSucc c)) * ofR (R.ofQ (mq (c + 1)))) (ofR (R.ofQ 1)) :=
  eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _))
    (R.ofQ_eqv (Q.eqv_trans (Q.mul_comm _ _) (me_one c)))))

theorem ro_cancel {c : Nat} {X : Cx} (h : Eqv (ofR (R.ofQ (mq (c + 1))) * X) (ofR (R.ofQ 0))) :
    Eqv X (ofR (R.ofQ 0)) := by
  have e1 : Eqv X ((ofR (R.ofQ (invSucc c)) * ofR (R.ofQ (mq (c + 1)))) * X) :=
    eqv_trans (eqv_symm (one_mul_eqv' X)) (mul_respects (eqv_symm (ro_one c)) (eqv_refl _))
  refine eqv_trans e1 (eqv_trans (CE.eqv [ofR (R.ofQ (invSucc c)), ofR (R.ofQ (mq (c + 1))), X]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (mul_respects (eqv_refl _) h) (mul_zero_eqv _)))

theorem ro_cancel_neg {c : Nat} {X : Cx} (h : Eqv (ofR (R.ofQ (mq (c + 1))) * -X) (ofR (R.ofQ 0))) :
    Eqv X (ofR (R.ofQ 0)) := by
  have h1 := ro_cancel h
  exact eqv_trans (CE.eqv [X] (e1 := .var 0) (e2 := .neg (.neg (.var 0))) (fun v => by cering) (fun v => by cering))
    (eqv_trans (neg_respects h1) ro_negz)

/-! ## The rectangle around `p` -/

/-- The box used for the side lines. -/
abbrev roBB (M C : Nat) : Nat := M + M + C

theorem ro_abs_sub {x : R} {p : Q} {A C : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq A))) (hp : Q.Le (Q.abs p) (mq C)) :
    R.Le (R.abs (x + -R.ofQ p)) (R.ofQ (mq (A + C))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _))
    (R.abs_ofQ_le hp))) (R.le_of_eqv (mq_addR A C)))

theorem ro_abs_in {x : R} {a b : Q} {M : Nat} (h1 : R.Le (R.ofQ a) x) (h2 : R.Le x (R.ofQ b))
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) : R.Le (R.abs x) (R.ofQ (mq (M + M))) :=
  R.le_trans (R.abs_le_of_both (R.le_trans h2 (R.ofQ_le (Q.le_trans (le_abs_self _) hb)))
    (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_of_eqv (negq a)) (R.ofQ_le (Q.le_trans (le_abs_self _)
      (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg a)) ha)))))) (mq_cast_le (Nat.le_add_right _ _))

section Rect
variable {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {px py : Q} {C E0 : Nat}
  (hpx : Q.Le (Q.abs px) (mq C)) (hpy : Q.Le (Q.abs py) (mq C))
  (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
  (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)

include hM hpx hpy in
theorem ro_in_box {z : Cx} (hz : r.In z) : PBox px py (roBB M C) z :=
  ⟨ro_abs_sub (ro_abs_in hz.1.1 hz.1.2 hM.x1 hM.x2) hpx, ro_abs_sub (ro_abs_in hz.2.1 hz.2.2 hM.y1 hM.y2) hpy⟩

theorem ro_absq {q : Q} {M : Nat} (h : Q.Le (Q.abs q) (mq M)) : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq (M + M))) :=
  R.le_trans (R.abs_ofQ_le h) (mq_cast_le (Nat.le_add_right _ _))

include hM hpx hpy hx1 hx2 hy1 hy2 in
/-- The four side lines lie in the far part of the box around `p`. -/
theorem ro_lines : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq (M + M))) →
    roFB px py E0 (roBB M C) ⟨t, R.ofQ r.y1⟩ ∧ roFB px py E0 (roBB M C) ⟨t, R.ofQ r.y2⟩ ∧
      roFB px py E0 (roBB M C) ⟨R.ofQ r.x1, t⟩ ∧ roFB px py E0 (roBB M C) ⟨R.ofQ r.x2, t⟩ := fun t ht =>
  ⟨⟨Or.inr (far_re_le (R.ofQ_le (Q.le_of_lt hy1))), ro_abs_sub ht hpx, ro_abs_sub (ro_absq hM.y1) hpy⟩,
   ⟨Or.inr (far_re_ge (R.ofQ_le (Q.le_of_lt hy2))), ro_abs_sub ht hpx, ro_abs_sub (ro_absq hM.y2) hpy⟩,
   ⟨Or.inl (far_re_le (R.ofQ_le (Q.le_of_lt hx1))), ro_abs_sub (ro_absq hM.x1) hpx, ro_abs_sub ht hpy⟩,
   ⟨Or.inl (far_re_ge (R.ofQ_le (Q.le_of_lt hx2))), ro_abs_sub (ro_absq hM.x2) hpx, ro_abs_sub ht hpy⟩⟩

include hM hpx hpy hy1 hy2 in
/-- Every boundary point is far from `p`. -/
theorem ro_bdry_h (y : Q) (t : R) (hy : y = r.y1 ∨ y = r.y2) :
    roFB px py E0 (roBB M C) (hp y r.x1 r.x2 t) := by
  have hz : r.In (hp y r.x1 r.x2 t) := by
    rcases hy with rfl | rfl
    · exact hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t
    · exact hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t
  refine ⟨?_, ro_in_box hM hpx hpy hz⟩
  rcases hy with rfl | rfl
  · exact Or.inr (far_re_le (R.ofQ_le (Q.le_of_lt hy1)))
  · exact Or.inr (far_re_ge (R.ofQ_le (Q.le_of_lt hy2)))

include hM hpx hpy hx1 hx2 in
theorem ro_bdry_v (x : Q) (t : R) (hx : x = r.x1 ∨ x = r.x2) :
    roFB px py E0 (roBB M C) (vp x r.y1 r.y2 t) := by
  have hz : r.In (vp x r.y1 r.y2 t) := by
    rcases hx with rfl | rfl
    · exact vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t
    · exact vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t
  refine ⟨?_, ro_in_box hM hpx hpy hz⟩
  rcases hx with rfl | rfl
  · exact Or.inl (far_re_le (R.ofQ_le (Q.le_of_lt hx1)))
  · exact Or.inl (far_re_ge (R.ofQ_le (Q.le_of_lt hx2)))

theorem roK_ucs (px py : Q) (E0 B : Nat) : UCS (PBox px py B) (roK px py E0) (fun k => kL (E0 + 1) B * (k + 1)) :=
  kern_ucs px py (E0 + 1) B

theorem roK_bd {px py : Q} {E0 B : Nat} {z : Cx} (hz : PBox px py B z) :
    R.Le (norm (roK px py E0 z)) (R.ofQ (mq (rxBK E0 B))) := kern_bd_box hz

theorem roU_bd {px py : Q} {B : Nat} {z : Cx} (hz : PBox px py B z) :
    R.Le (norm (roU px py z)) (R.ofQ (mq (2 * B))) := pbox_norm hz

theorem roKK_alg (c P K : Cx) : Eqv ((c * P) * -(K * K)) (c * -((P * K) * K)) :=
  CE.eqv [c, P, K] (e1 := .mul (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 2))))
    (e2 := .mul (.var 0) (.neg (.mul (.mul (.var 1) (.var 2)) (.var 2)))) (fun v => by cering) (fun v => by cering)

theorem ro_pow2 (K : Cx) (m : Nat) : pow K (m + 2) = (pow K m * K) * K := rfl

theorem roKK_pow (c K : Cx) (m : Nat) : Eqv ((c * pow K m) * -(K * K)) (c * -pow K (m + 2)) := by
  rw [ro_pow2]; exact roKK_alg _ _ _

include hM hM1 hpx hpy hx1 hx2 hy1 hy2 in
/-- **`∮ K^{m+2} = 0`** around `p`. -/
theorem ro_int_K (m : Nat) {ω : Nat → Nat} (hU : UCS r.In (fun z => pow (roK px py E0 z) (m + 2)) ω) :
    Eqv (rint (fun z => pow (roK px py E0 z) (m + 2)) r hU hM) (ofR (R.ofQ 0)) := by
  obtain ⟨ωd, hD⟩ := roKp_hasDeriv px py E0 (roBB M C) m
  have hKb : ∀ z, roFB px py E0 (roBB M C) z → R.Le (norm (roK px py E0 z)) (R.ofQ (mq (rxBK E0 (roBB M C)))) :=
    fun z hz => roK_bd hz.2
  have hKu : UCS (roFB px py E0 (roBB M C)) (roK px py E0) _ := (roK_ucs px py E0 (roBB M C)).mono fun _ hz => hz.2
  obtain ⟨ωp, hpu⟩ := ro_pow_ucs hKu hKb (m + 2)
  have hGU : UCS (roFB px py E0 (roBB M C)) (fun z => (ofR (R.ofQ (mq (m + 1))) * pow (roK px py E0 z) m) *
      -(roK px py E0 z * roK px py E0 z)) _ :=
    rxucs_congr (ucs_cmulC (ofR (R.ofQ (mq (m + 1)))) (ucs_neg hpu)) (fun z => eqv_symm (roKK_pow _ _ _))
  have hUn : UCS r.In (fun z => -pow (roK px py E0 z) (m + 2)) _ := ucs_neg hU
  have hUc : UCS r.In (fun z => ofR (R.ofQ (mq (m + 1))) * -pow (roK px py E0 z) (m + 2)) _ := ucs_cmulC _ hUn
  have h0 := rint_exact roFB_respects (F := fun z => pow (roK px py E0 z) (m + 1))
    (fun e => pow_respects (kern_respects _ _ _ e) _) hD hGU hM hM1 hUc
    (fun e => mul_respects (eqv_refl _) (neg_respects (pow_respects (kern_respects _ _ _ e) _)))
    (ro_lines hM hpx hpy hx1 hx2 hy1 hy2) (fun z _ _ => eqv_symm (roKK_pow _ _ _))
  have h1 := eqv_trans (eqv_symm (eqv_trans (rint_cmul _ hUn hUc hM)
    (mul_respects (eqv_refl _) (rint_neg hU hUn hM)))) h0
  exact ro_cancel_neg h1

theorem roU1_alg (c P : Cx) : Eqv ((c * P) * ofR (R.ofQ 1)) (c * P) :=
  CE.eqv [c, P] (e1 := .mul (.mul (.var 0) (.var 1)) (.const 1)) (e2 := .mul (.var 0) (.var 1))
    (fun v => by cering) (fun v => by cering)

include hM hM1 hpx hpy hx1 hx2 hy1 hy2 in
/-- **`∮ (z − p)^q = 0`.** -/
theorem ro_int_U (q : Nat) {ω : Nat → Nat} (hU : UCS r.In (fun z => pow (roU px py z) q) ω) :
    Eqv (rint (fun z => pow (roU px py z) q) r hU hM) (ofR (R.ofQ 0)) := by
  obtain ⟨ωd, hD⟩ := roUp_hasDeriv px py (roBB M C) q
  have hUb : ∀ z, PBox px py (roBB M C) z → R.Le (norm (roU px py z)) (R.ofQ (mq (2 * roBB M C))) :=
    fun z hz => roU_bd hz
  obtain ⟨ωp, hpu⟩ := ro_pow_ucs (roU_ucs px py (PBox px py (roBB M C))) hUb q
  have hGU : UCS (PBox px py (roBB M C)) (fun z => (ofR (R.ofQ (mq (q + 1))) * pow (roU px py z) q) * ofR (R.ofQ 1)) _ :=
    rxucs_congr (ucs_cmulC (ofR (R.ofQ (mq (q + 1)))) hpu) (fun z => eqv_symm (roU1_alg _ _))
  have hUc : UCS r.In (fun z => ofR (R.ofQ (mq (q + 1))) * pow (roU px py z) q) _ := ucs_cmulC _ hU
  have hl := ro_lines (E0 := E0) hM hpx hpy hx1 hx2 hy1 hy2
  have h0 := rint_exact pbox_respects (F := fun z => pow (roU px py z) (q + 1))
    (fun e => pow_respects (add_respects e (eqv_refl _)) _) hD hGU hM hM1 hUc
    (fun e => mul_respects (eqv_refl _) (pow_respects (add_respects e (eqv_refl _)) _))
    (fun t ht => ⟨(hl t ht).1.2, (hl t ht).2.1.2, (hl t ht).2.2.1.2, (hl t ht).2.2.2.2⟩)
    (fun z _ _ => eqv_symm (roU1_alg _ _))
  exact ro_cancel (eqv_trans (eqv_symm (rint_cmul _ hU hUc hM)) h0)

include hM hM1 hpx hpy hx1 hx2 hy1 hy2 in
/-- **`∮ 1/(z − p) = 2πi`.** -/
theorem ro_int_K1 {ω : Nat → Nat} (hU : UCS r.In (fun z => roK px py E0 z) ω) :
    Eqv (rint (fun z => roK px py E0 z) r hU hM) c2pi := by
  have hH : UCS r.In (fun z => ofR (R.ofQ 1) * kern px py (E0 + 1) z) _ := ucs_cmulC (ofR (R.ofQ 1)) hU
  have h := rect_cif (F := fun _ => ofR (R.ofQ 1)) (fun _ => eqv_refl _) (r0 := r) (ro_ucs_const _ _)
    (const_hasDerivOnD r.In _) (BF := 1) (BG := 1) (fun _ _ => R.le_of_eqv_of_le norm_ofR_one lq_one_le)
    (fun _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _))) (R.ofQ_le (ofInt_nonneg _))) hM1 hpx hpy r
    (fun _ hz => hz) hM (fun z hz => ro_in_box hM hpx hpy hz) hx1 hx2 hy1 hy2 hH
  exact eqv_trans (rint_congr hU hH hM hM fun z _ => eqv_symm (one_mul_eqv' _))
    (eqv_trans h (ro_mul1 c2pi))

end Rect

/-! ## Monomials on the boundary -/

theorem ro_pk1 {a b : Cx} (h : Eqv (a * b) (ofR (R.ofQ 1))) : ∀ j m, Eqv (pow a j * pow b (j + m)) (pow b m)
  | 0, m => by rw [Nat.zero_add]; exact one_mul_eqv' _
  | j + 1, m => by
    rw [show j + 1 + m = (j + m) + 1 by omega]
    exact eqv_trans (CE.eqv [pow a j, a, pow b (j + m), b] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering))
      (eqv_trans (mul_respects (ro_pk1 h j m) h) (CE.eqv [pow b m] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
        (fun v => by cering) (fun v => by cering)))

theorem ro_pk2 {a b : Cx} (h : Eqv (a * b) (ofR (R.ofQ 1))) : ∀ j m, Eqv (pow a (j + m) * pow b j) (pow a m)
  | 0, m => by rw [Nat.zero_add]; exact ro_mul1 (pow a m)
  | j + 1, m => by
    rw [show j + 1 + m = (j + m) + 1 by omega]
    exact eqv_trans (CE.eqv [pow a (j + m), a, pow b j, b] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering))
      (eqv_trans (mul_respects (ro_pk2 h j m) h) (CE.eqv [pow a m] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
        (fun v => by cering) (fun v => by cering)))

/-- The monomial `u^j K^{k+1}`. -/
abbrev roMono (px py : Q) (E0 j k : Nat) (z : Cx) : Cx := pow (roU px py z) j * pow (roK px py E0 z) (k + 1)

section Mono
variable {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {px py : Q} {C E0 : Nat}
  (hpx : Q.Le (Q.abs px) (mq C)) (hpy : Q.Le (Q.abs py) (mq C))
  (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
  (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)

theorem ro_U_ucs_r : UCS r.In (roU px py) (fun k => k) := roU_ucs px py r.In

include hM hpx hpy in
theorem ro_mono_ucs (j k : Nat) : ∃ ω, UCS r.In (roMono px py E0 j k) ω := by
  have hKb : ∀ z, r.In z → R.Le (norm (roK px py E0 z)) (R.ofQ (mq (rxBK E0 (roBB M C)))) :=
    fun z hz => roK_bd (ro_in_box hM hpx hpy hz)
  have hUb : ∀ z, r.In z → R.Le (norm (roU px py z)) (R.ofQ (mq (2 * roBB M C))) :=
    fun z hz => roU_bd (ro_in_box hM hpx hpy hz)
  have hKu : UCS r.In (roK px py E0) _ := (roK_ucs px py E0 (roBB M C)).mono fun _ hz => ro_in_box hM hpx hpy hz
  obtain ⟨_, h1⟩ := ro_pow_ucs (ro_U_ucs_r (r := r) (px := px) (py := py)) hUb j
  obtain ⟨_, h2⟩ := ro_pow_ucs hKu hKb (k + 1)
  exact ⟨_, ucs_mul h1 h2 (ro_pow_bd hUb j) (ro_pow_bd hKb (k + 1))⟩

include hM hM1 hpx hpy hx1 hx2 hy1 hy2 in
/-- `∮ u^j K^{j+m+2} = 0`. -/
theorem ro_mono_lo (j m : Nat) {ω : Nat → Nat} (hU : UCS r.In (roMono px py E0 j (j + m + 1)) ω) :
    Eqv (rint (roMono px py E0 j (j + m + 1)) r hU hM) (ofR (R.ofQ 0)) := by
  have hKb : ∀ z, r.In z → R.Le (norm (roK px py E0 z)) (R.ofQ (mq (rxBK E0 (roBB M C)))) :=
    fun z hz => roK_bd (ro_in_box hM hpx hpy hz)
  have hKu : UCS r.In (roK px py E0) _ := (roK_ucs px py E0 (roBB M C)).mono fun _ hz => ro_in_box hM hpx hpy hz
  obtain ⟨_, h2⟩ := ro_pow_ucs hKu hKb (m + 2)
  have eb : ∀ z, roFB px py E0 (roBB M C) z → Eqv (roMono px py E0 j (j + m + 1) z) (pow (roK px py E0 z) (m + 2)) :=
    fun z hz => by
      show Eqv (pow (roU px py z) j * pow (roK px py E0 z) (j + m + 1 + 1)) _
      rw [show j + m + 1 + 1 = j + (m + 2) by omega]
      exact ro_pk1 (roK_mul hz) j (m + 2)
  refine eqv_trans (rint_congr_bd hU h2 hM hM (fun y t hy => eb _ (ro_bdry_h hM hpx hpy hy1 hy2 y t hy))
    (fun x t hx => eb _ (ro_bdry_v hM hpx hpy hx1 hx2 x t hx))) ?_
  exact ro_int_K hM hM1 hpx hpy hx1 hx2 hy1 hy2 m h2

include hM hM1 hpx hpy hx1 hx2 hy1 hy2 in
/-- `∮ u^k K^{k+1} = 2πi`. -/
theorem ro_mono_eq (k : Nat) {ω : Nat → Nat} (hU : UCS r.In (roMono px py E0 k k) ω) :
    Eqv (rint (roMono px py E0 k k) r hU hM) c2pi := by
  have hKu : UCS r.In (fun z => roK px py E0 z) _ :=
    (roK_ucs px py E0 (roBB M C)).mono fun _ hz => ro_in_box hM hpx hpy hz
  have eb : ∀ z, roFB px py E0 (roBB M C) z → Eqv (roMono px py E0 k k z) (roK px py E0 z) :=
    fun z hz => eqv_trans (ro_pk1 (roK_mul hz) k 1) (one_mul_eqv' _)
  refine eqv_trans (rint_congr_bd hU hKu hM hM (fun y t hy => eb _ (ro_bdry_h hM hpx hpy hy1 hy2 y t hy))
    (fun x t hx => eb _ (ro_bdry_v hM hpx hpy hx1 hx2 x t hx))) ?_
  exact ro_int_K1 hM hM1 hpx hpy hx1 hx2 hy1 hy2 hKu

include hM hM1 hpx hpy hx1 hx2 hy1 hy2 in
/-- `∮ u^{k+1+m} K^{k+1} = 0`. -/
theorem ro_mono_hi (k m : Nat) {ω : Nat → Nat} (hU : UCS r.In (roMono px py E0 (k + 1 + m) k) ω) :
    Eqv (rint (roMono px py E0 (k + 1 + m) k) r hU hM) (ofR (R.ofQ 0)) := by
  have hUb : ∀ z, r.In z → R.Le (norm (roU px py z)) (R.ofQ (mq (2 * roBB M C))) :=
    fun z hz => roU_bd (ro_in_box hM hpx hpy hz)
  obtain ⟨_, h2⟩ := ro_pow_ucs (ro_U_ucs_r (r := r) (px := px) (py := py)) hUb m
  have eb : ∀ z, roFB px py E0 (roBB M C) z → Eqv (roMono px py E0 (k + 1 + m) k z) (pow (roU px py z) m) :=
    fun z hz => ro_pk2 (roK_mul hz) (k + 1) m
  refine eqv_trans (rint_congr_bd hU h2 hM hM (fun y t hy => eb _ (ro_bdry_h hM hpx hpy hy1 hy2 y t hy))
    (fun x t hx => eb _ (ro_bdry_v hM hpx hpy hx1 hx2 x t hx))) ?_
  exact ro_int_U hM hM1 hpx hpy hx1 hx2 hy1 hy2 (E0 := E0) m h2

/-! ## Polynomials -/

/-- `Σ_{j<N} f_j u^j K^{k+1}`. -/
abbrev roQ (px py : Q) (E0 : Nat) (f : Nat → Cx) (k N : Nat) (z : Cx) : Cx :=
  esum (fun j => f j * roMono px py E0 j k z) N

include hM hpx hpy in
theorem roQ_ucs (f : Nat → Cx) (k : Nat) : ∀ N, ∃ ω, UCS r.In (roQ px py E0 f k N) ω
  | 0 => ⟨_, ro_ucs_const _ _⟩
  | N + 1 => match roQ_ucs f k N, ro_mono_ucs hM hpx hpy (E0 := E0) N k with
    | ⟨_, h1⟩, ⟨_, h2⟩ => ⟨_, ucs_add h1 (ucs_cmulC (f N) h2)⟩

/-- The value `2πi·f_k` if `k < N`, else `0`. -/
def roV (f : Nat → Cx) (k N : Nat) : Cx := if k < N then c2pi * f k else ofR (R.ofQ 0)

theorem roV_succ_lt {f : Nat → Cx} {k N : Nat} (h : N < k) : roV f k (N + 1) = roV f k N := by
  unfold roV; rw [if_neg (by omega), if_neg (by omega)]

theorem roV_succ_eq (f : Nat → Cx) (k : Nat) : roV f k (k + 1) = c2pi * f k := by
  unfold roV; rw [if_pos (by omega)]

theorem roV_zero_eq (f : Nat → Cx) (k : Nat) : roV f k k = ofR (R.ofQ 0) := by
  unfold roV; rw [if_neg (by omega)]

theorem roV_succ_gt {f : Nat → Cx} {k N : Nat} (h : k < N) : roV f k (N + 1) = roV f k N := by
  unfold roV; rw [if_pos (by omega), if_pos h]

theorem ro_step_alg (S f c : Cx) : Eqv (S + f * c) (S + f * c) := eqv_refl _

include hM hM1 hpx hpy hx1 hx2 hy1 hy2 in
/-- **`∮ Σ_{j<N} f_j u^j K^{k+1} = 2πi·f_k·[k < N]`.** -/
theorem roQ_int (f : Nat → Cx) (k : Nat) : ∀ N {ω : Nat → Nat} (hU : UCS r.In (roQ px py E0 f k N) ω),
    Eqv (rint (roQ px py E0 f k N) r hU hM) (roV f k N)
  | 0, ω, hU => by
    rw [show roV f k 0 = ofR (R.ofQ 0) by unfold roV; rw [if_neg (by omega)]]
    exact eqv_trans (rint_congr hU (ro_ucs_const _ (ofR (R.ofQ 0))) hM hM fun z _ => eqv_refl _)
      (rint_zero _ hM)
  | N + 1, ω, hU => by
    obtain ⟨_, h1⟩ := roQ_ucs hM hpx hpy (E0 := E0) f k N
    obtain ⟨_, h2⟩ := ro_mono_ucs hM hpx hpy (E0 := E0) N k
    have h2c := ucs_cmulC (f N) h2
    have e1 := eqv_trans (rint_congr hU (ucs_add h1 h2c) hM hM fun z _ => eqv_refl _)
      (eqv_trans (rint_add h1 h2c (ucs_add h1 h2c) hM) (add_respects (roQ_int f k N h1) (rint_cmul _ h2 h2c hM)))
    refine eqv_trans e1 ?_
    rcases Nat.lt_trichotomy N k with hlt | heq | hgt
    · obtain ⟨m, rfl⟩ : ∃ m, k = N + m + 1 := ⟨k - N - 1, by omega⟩
      rw [roV_succ_lt hlt]
      exact eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (ro_mono_lo hM hM1 hpx hpy hx1 hx2 hy1 hy2 N m h2))) (eqv_trans (add_respects (eqv_refl _) (mul_zero_eqv _))
          (CE.eqv [roV f (N + m + 1) N] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (fun v => by cering)
            (fun v => by cering)))
    · subst heq
      rw [roV_succ_eq, roV_zero_eq]
      exact eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (ro_mono_eq hM hM1 hpx hpy hx1 hx2 hy1 hy2 N h2))) (CE.eqv [f N, c2pi] (e1 := .add (.const 0) (.mul (.var 0) (.var 1)))
          (e2 := .mul (.var 1) (.var 0)) (fun v => by cering) (fun v => by cering))
    · obtain ⟨m, rfl⟩ : ∃ m, N = k + 1 + m := ⟨N - k - 1, by omega⟩
      rw [roV_succ_gt hgt]
      exact eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (ro_mono_hi hM hM1 hpx hpy hx1 hx2 hy1 hy2 k m h2))) (eqv_trans (add_respects (eqv_refl _) (mul_zero_eqv _))
          (CE.eqv [roV f k (k + 1 + m)] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (fun v => by cering)
            (fun v => by cering)))

end Mono

/-! ## The residue of order `k + 1` -/

theorem ro_esum_assoc (f g : Nat → Cx) (c : Cx) :
    ∀ N, Eqv (esum (fun j => f j * (g j * c)) N) (esum (fun j => f j * g j) N * c)
  | 0 => CE.eqv [c] (e1 := .const 0) (e2 := .mul (.const 0) (.var 0)) (fun v => by cering) (fun v => by cering)
  | N + 1 => eqv_trans (add_respects (ro_esum_assoc f g c N) (eqv_refl _))
      (CE.eqv [esum (fun j => f j * g j) N, f N, g N, c]
        (e1 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.mul (.var 2) (.var 3))))
        (e2 := .mul (.add (.var 0) (.mul (.var 1) (.var 2))) (.var 3)) (fun v => by cering) (fun v => by cering))

theorem ro_perim {r : Rct} {M : Nat} (hM : r.Bd M) :
    Q.Le (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)) (mq (4 * M)) := by
  have hx : Q.Le (Q.abs (r.x2 - r.x1)) (mq M + mq M) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hM.x2 (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) hM.x1))
  have hy : Q.Le (Q.abs (r.y2 - r.y1)) (mq M + mq M) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hM.y2 (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) hM.y1))
  refine Q.le_trans (Q.add_le_add hx hy) (Q.le_of_eqv ?_)
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring

theorem ro_err_q (n B M : Nat) {P : Q} (hP0 : Q.Le 0 P) (hP : Q.Le P (mq (4 * M))) :
    Q.Le (mq 4 * (invSucc n * mq B) * P) (ofInt ((16 * B * M : Nat) : Int) * invSucc n) := by
  have h0 : Q.Le 0 (mq 4 * (invSucc n * mq B)) :=
    Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (ofInt_nonneg _))
  refine Q.le_trans (Q.mul_le_mul_left' h0 hP) (Q.le_of_eqv ?_)
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

section Main
variable {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {px py : Q} {C E0 : Nat}
  (hpx : Q.Le (Q.abs px) (mq C)) (hpy : Q.Le (Q.abs py) (mq C))
  (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
  (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)

include hM hM1 hpx hpy hx1 hx2 hy1 hy2 in
/-- **The residue of order `k + 1`, uniform in `k`**: if `F` is approximated on the rectangle by
  `P_N(z) = Σ_{j<N} f_j (z − p)^j` (for every `n` some `N > k` with `‖F − P_N‖ ≤ 1/(n+1)` on `r`), then
  `∮_{∂r} F(z)·(z − p)^{−(k+1)} dz = 2πi·f_k` (the kernel `K = 1/(z − p)` on `∂r`). -/
theorem ro_resid {F : Cx → Cx} (f : Nat → Cx) (k : Nat)
    (hconv : ∀ n, ∃ N, k < N ∧ ∀ z, r.In z →
      R.Le (norm (F z + -esum (fun j => f j * pow (roU px py z) j) N)) (R.ofQ (invSucc n)))
    {ω : Nat → Nat} (hU : UCS r.In (fun z => F z * pow (roK px py E0 z) (k + 1)) ω) :
    Eqv (rint (fun z => F z * pow (roK px py E0 z) (k + 1)) r hU hM) (c2pi * f k) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 16 * (rxBK E0 (roBB M C) ^ (k + 1)) * M) fun n => ?_)
  obtain ⟨N, hkN, hN⟩ := hconv n
  obtain ⟨ωQ, hQ⟩ := roQ_ucs hM hpx hpy (E0 := E0) f k N
  have hI := roQ_int hM hM1 hpx hpy hx1 hx2 hy1 hy2 f k N hQ
  have hV : roV f k N = c2pi * f k := by unfold roV; rw [if_pos hkN]
  rw [hV] at hI
  have hKb : ∀ z, r.In z → R.Le (norm (pow (roK px py E0 z) (k + 1)))
      (R.ofQ (mq (rxBK E0 (roBB M C) ^ (k + 1)))) :=
    fun z hz => pow_DB (roK_bd (ro_in_box hM hpx hpy hz)) (k + 1)
  have hd : ∀ z, r.In z → R.Le (norm (F z * pow (roK px py E0 z) (k + 1) + -roQ px py E0 f k N z))
      (R.ofQ (invSucc n * mq (rxBK E0 (roBB M C) ^ (k + 1)))) := fun z hz => by
    have e : Eqv (F z * pow (roK px py E0 z) (k + 1) + -roQ px py E0 f k N z)
        ((F z + -esum (fun j => f j * pow (roU px py z) j) N) * pow (roK px py E0 z) (k + 1)) :=
      eqv_trans (add_respects (eqv_refl _) (neg_respects (ro_esum_assoc f (fun j => pow (roU px py z) j)
        (pow (roK px py E0 z) (k + 1)) N)))
        (CE.eqv [F z, esum (fun j => f j * pow (roU px py z) j) N, pow (roK px py E0 z) (k + 1)]
          (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
          (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (fun v => by cering) (fun v => by cering))
    exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_mul_le _ _) (R.le_trans
      (rmul_le2 (hN z hz) (hKb z hz) (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _))
      (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))))
  have hS := rint_sub_le hU hQ hM (Q.mul_nonneg (invSucc_nonneg _) (ofInt_nonneg _)) hd
  have hP0 : Q.Le 0 (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)) :=
    Q.le_of_eqv_of_le (by unfold Q.Eqv; decide) (Q.add_le_add (Q.abs_nonneg _) (Q.abs_nonneg _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm hI))))
    (R.le_trans hS (R.le_trans (R.ofQ_le (ro_err_q n _ M hP0 (ro_perim hM)))
      (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm (Q.zero_add' _))) (R.eqv_symm R.ofQ_add)))))

end Main

end Cx

end TDLean.Constructive
