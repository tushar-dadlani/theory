import TDLean.Millennium.BSDRVZB1

/-!
# Route T, M1 (J3), part 2: the whole-line class integral of a non-real class, choice-free

For a class `g = a + bω mod Q` with `a < Q`, `0 < b < Q`, and any left package `L` of its table:

* **`jl_point`**: `G(x + κ) = e^κ (1/N)(G⁺_M(x) + G⁻_M(x))` for `|x| ≤ M`, with the irrational shift
  **`κ = ℓ + log 4 + (3/2) log 2`** (`jκ`; at the self-dual scale `κ = log(2√3 Q)`); this is `jlG_eq`,
  `jPhi_lat` and `jrows`;
* **`jl_class`**: **`JlinePE sc (clsT Q a b) _ L = e^κ · jV Q a b`**. The proof truncates `∫_ℝ G` to `[−S, S]`
  (`LInt_trunc`), moves the integrand by the real `κ` (`intI_shiftR_close`, the edge pieces controlled by the
  two-sided decay of `G`), rewrites it by `jl_point` and uses `jG_lim`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-- `(5/2) log 2 − log 2`. -/
abbrev jκd : R := R.ofQ (mq 5 * invSucc 1) * R.lnat 1 + -R.lnat 1

/-- **The shift** `κ = ℓ + log 4 + (3/2) log 2` between the Mellin variable and the row variable. -/
abbrev jκ (sc : ScaleE) : R := sc.ℓ + R.lnat 3 + jκd

theorem jκ_e1 (x l L3 d : R) : R.Eqv (x + (l + L3 + d) + -l) ((x + d) + L3) :=
  RE.eqv [x, l, L3, d] (e1 := .add (.add (.var 0) (.add (.add (.var 1) (.var 2)) (.var 3))) (.neg (.var 1)))
    (e2 := .add (.add (.var 0) (.var 3)) (.var 2)) fun v => by qrv

theorem jκ_e2 (x : R) : R.Eqv (tU41 (x + jκd)) x :=
  RE.eqv [x, R.lnat 1] (e1 := .add (.add (.add (.var 0) (.add (.mul (.const (mq 5 * invSucc 1)) (.var 1)) (.neg (.var 1))))
      (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1)) (e2 := .var 0) fun v => by qrv

theorem jl_exp_split (x k : R) : Eqv (exp (ofR (x + k))) (ofR (R.exp k) * ofR (R.exp x)) :=
  eqv_trans (exp_ofR _) (eqv_trans (ofR_respects' (R.eqv_trans (R.exp_add x k) (R.mul_comm _ _))) (ofR_mul' _ _))

theorem jl_rearr (X Y Z : Cx) : Eqv ((X * Y) * Z) (X * (Y * Z)) := mul_assoc _ _ _

/-- `(n+1)^{−2} ≤ 1/(n+1)`. -/
theorem jl_rpow_le (n : ℕ) : R.Le (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) (R.ofQ (invSucc n)) := by
  refine R.le_of_eqv_of_le (R.eqv_symm (inv_sq_rpow n)) (R.ofQ_le ?_)
  have h : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_left (n + 1) (Nat.succ_pos n)
  unfold Q.Le
  change (1 : Int) * 1 * ((n + 1 : Nat) : Int) ≤ 1 * (((n + 1) * (n + 1) : Nat) : Int)
  rw [Int.mul_one, Int.one_mul, Int.one_mul]
  exact Int.ofNat_le.2 h

/-- The edge term of the real shift is small: `4 K (n+1)^{−2} (R_b + 1) ≤ 1/(k+1)` once `4K(R_b+1)(k+1) ≤ n + 1`. -/
theorem jl_tail (K Rb k n P : ℕ) (hP : 4 * K * (Rb + 1) * (k + 1) = P) (h : P ≤ n + 1) :
    R.Le (R.ofQ (mq 4) * ((R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) * R.ofQ (mq (Rb + 1))))
      (R.ofQ (invSucc k)) := by
  have h1 : R.Le (R.ofQ (mq 4) * ((R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) * R.ofQ (mq (Rb + 1))))
      (R.ofQ (mq 4) * ((R.ofQ (mq K) * R.ofQ (invSucc n)) * R.ofQ (mq (Rb + 1)))) :=
    R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 4)) (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg K))
      (jl_rpow_le n)) (R.ofQ_le (ofInt_nonneg _)))
  have h2 : 4 * K * (Rb + 1) * (k + 1) ≤ n + 1 := by rw [hP]; exact h
  refine R.le_trans h1 (R.le_of_eqv_of_le ?_ (R.ofQ_le (ofInt_mul_invSucc_le (S := 4 * K * (Rb + 1)) h2)))
  exact RE.eqv [] (e1 := .mul (.const (mq 4)) (.mul (.mul (.const (mq K)) (.const (invSucc n))) (.const (mq (Rb + 1)))))
    (e2 := .const (ofInt ((4 * K * (Rb + 1) : ℕ) : ℤ) * invSucc n)) fun v => by qrv

theorem jl_E_le (E k : ℕ) {x : R} (h : R.Le x (R.ofQ (invSucc (E * (k + 1))))) :
    R.Le (R.ofQ (mq E) * x) (R.ofQ (invSucc k)) :=
  R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg E)) h)
    (R.le_of_eqv_of_le (R.eqv_symm (rk_ofQ_mul _ _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))))

theorem jl_hab (S : ℕ) : Q.Le (-mq S) (mq S) := by
  unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega

theorem jl_alg (A T X I V : Cx) : Eqv (A + -(X * V)) ((A + -T) + (-(X * I + -T) + X * (I + -V))) :=
  CE.eqv [A, T, X, I, V] (e1 := .add (.var 0) (.neg (.mul (.var 2) (.var 4))))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.neg (.add (.mul (.var 2) (.var 3)) (.neg (.var 1))))
      (.mul (.var 2) (.add (.var 3) (.neg (.var 4)))))) (fun _ => by cering) (fun _ => by cering)

theorem jl_sum (k : ℕ) : R.Eqv (R.ofQ (ofInt ((4 : Nat) : Int) * invSucc k) + (R.ofQ (invSucc k) + R.ofQ (invSucc k)))
    (R.ofQ 0 + R.ofQ (ofInt ((6 : Nat) : Int) * invSucc k)) :=
  RE.eqv [] (e1 := .add (.const (ofInt ((4 : Nat) : Int) * invSucc k)) (.add (.const (invSucc k)) (.const (invSucc k))))
    (e2 := .add (.const 0) (.const (ofInt ((6 : Nat) : Int) * invSucc k))) fun v => by qrv

theorem jl_qabs {S : ℕ} {q : Q} (h1 : Q.Le (-mq S) q) (h2 : Q.Le q (mq S)) : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq S)) :=
  R.abs_ofQ_le (Q.abs_le_of_bounds h2 h1)

/-- Pointwise agreement at the rationals of `[−S, S]`. -/
abbrev jlPt (S : ℕ) (f g : R → Cx) : Prop := ∀ q, Q.Le (-mq S) q → Q.Le q (mq S) → Eqv (f (R.ofQ q)) (g (R.ofQ q))

section Cls

variable (sc : ScaleE) {Q a b : ℕ} (hQ : 0 < Q) (ha : a < Q) (hb0 : 0 < b) (hbQ : b < Q)
  (L : ClsLeft sc (clsT Q a b) (clsT_bd hQ a b))

include ha hb0 hbQ in
/-- **The glued integrand in the row variable**: `G(x + κ) = e^κ jG_M(x)` for `|x| ≤ M`. -/
theorem jl_point (M : ℕ) {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    Eqv (jlG L (x + jκ sc)) (ofR (R.exp (jκ sc)) * jG Q a b M x) := by
  refine eqv_trans (jlG_eq L _) ?_
  have eP : Eqv (MCx.Phi (clsT Q a b) (clsT_bd hQ a b) (x + jκ sc + -sc.ℓ))
      (SXT.LatS (Q * 2 * 1) 0 2 (AD.TL (lamI Q a b)) x) :=
    eqv_trans (MCx.Phi_respects _ _ (jκ_e1 x sc.ℓ (R.lnat 3) jκd))
      (eqv_trans (jPhi_lat hQ a b _) (SXT.LatS_resp _ _ _ _ (jκ_e2 x)))
  refine eqv_trans (mul_respects (jl_exp_split x (jκ sc)) eP) (eqv_trans (jl_rearr _ _ _) ?_)
  exact mul_respects (eqv_refl _) (jrows hQ ha hb0 hbQ M hx)

include ha hb0 hbQ in
/-- **The whole-line integral of a non-real class**: `∫_ℝ eᵘ Ψ_{c_g}(u) du = e^κ · jV Q a b`. -/
theorem jl_class : Eqv (JlinePE sc (clsT Q a b) (clsT_bd hQ a b) L) (ofR (R.exp (jκ sc)) * jV Q a b) := by
  have hU := jlG_locuc L
  have hD := jlG_decay L
  refine eqv_trans (eqv_symm (jlG_LInt L)) (eqv_of_norm_sub (R.le_of_le_add_small (c := 6) fun k => ?_))
  obtain ⟨Rb, hRb⟩ : ∃ Rb, R.bound (jκ sc) = Rb := ⟨_, rfl⟩
  have hr : R.Le (R.abs (jκ sc)) (R.ofQ (mq Rb)) := hRb ▸ R.abs_le_bound _
  obtain ⟨E, hE⟩ : ∃ E, cxM (ofR (R.exp (jκ sc))) = E := ⟨_, rfl⟩
  have hX : R.Le (norm (ofR (R.exp (jκ sc)))) (R.ofQ (mq E)) := hE ▸ norm_le_cxM _
  obtain ⟨N0, hN0⟩ := jG_lim Q a b (E * (k + 1))
  obtain ⟨P, hP⟩ : ∃ P, 4 * jlK L * (Rb + 1) * (k + 1) = P := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, dμ (2 * jlK L) 0 k + N0 + P + Rb + 2 = N := ⟨_, rfl⟩
  -- truncation of the line integral to `[−(N+1), N+1]`
  have b1 := LInt_trunc hU hD k N (by omega)
  -- the real shift by `κ`
  have hf : UCI (jlG L) (N + 1 + (Rb + 1)) (jlω L (N + 1 + (Rb + 1))) := hU _
  have b2 := intI_shiftR_close (S := N + 1) (Rb := Rb) hf (fun x y h => jlG_resp L h) (jκ sc) hr (by omega) (by omega)
    (Be := R.ofQ (mq (jlK L)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) (N + 1 - (Rb + 1)))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (fun u hu _ => hD _ u hu)
  have b2' := R.le_trans b2 (jl_tail (jlK L) Rb k (N + 1 - (Rb + 1)) P hP (by omega))
  have eT : Eqv (intI (jlG L) hf (negmq_abs_le' (show N + 1 ≤ N + 1 + (Rb + 1) by omega))
      (mq_abs_le' (show N + 1 ≤ N + 1 + (Rb + 1) by omega)))
      (intI (jlG L) (hU (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))) :=
    intI_congr _ _ _ _ _ _ fun _ => eqv_refl _
  -- the shifted integrand is `e^κ jG`
  have U1 := uci_rshift hf (jκ sc) hr (show N + 1 + Rb ≤ N + 1 + (Rb + 1) by omega)
  have U2 := uci_cmul (ofR (R.exp (jκ sc))) (jG_uci Q a b (N + 1))
  have pt : jlPt (N + 1) (fun x => jlG L (x + jκ sc)) (fun x => ofR (R.exp (jκ sc)) * jG Q a b (N + 1) x) :=
    fun q h1 h2 => jl_point sc hQ ha hb0 hbQ L (N + 1) (jl_qabs h1 h2)
  have e1 := intI_congr_on U1 U2 (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))
    (jl_hab (N + 1)) pt
  have e2 := intI_cmul (ofR (R.exp (jκ sc))) (jG_uci Q a b (N + 1)) U2 (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))
  have hSX := eqv_trans e1 e2
  have b3 := hN0 (N + 1) (by omega)
  generalize intI (jlG L) (hU (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) = T at b1 eT
  generalize intI (jlG L) hf (negmq_abs_le' (show N + 1 ≤ N + 1 + (Rb + 1) by omega))
      (mq_abs_le' (show N + 1 ≤ N + 1 + (Rb + 1) by omega)) = T' at b2' eT
  generalize intI (fun x => jlG L (x + jκ sc)) (uci_rshift hf (jκ sc) hr (show N + 1 + Rb ≤ N + 1 + (Rb + 1) by omega))
      (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) = Sh at b2' hSX
  generalize intI (jG Q a b (N + 1)) (jG_uci Q a b (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) = I at b3 hSX
  generalize LInt (jlG L) hU hD = A at b1 ⊢
  generalize ofR (R.exp (jκ sc)) = X at hX hSX ⊢
  generalize jV Q a b = V at b3 ⊢
  have c2 : R.Le (norm (-(X * I + -T))) (R.ofQ (invSucc k)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) (norm_respects (add_respects (eqv_symm hSX) (neg_respects (eqv_symm eT)))))
      b2'
  have c3 : R.Le (norm (X * (I + -V))) (R.ofQ (invSucc k)) := R.le_trans (norm_mul_le_of hX) (jl_E_le E k b3)
  exact R.le_of_eqv_of_le (norm_respects (jl_alg A T X I V)) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add b1 (R.le_trans (norm_add_le _ _) (R.add_le_add c2 c3))) (R.le_of_eqv (jl_sum k))))

end Cls

end TDLean.Millennium.BSD.RVZ

-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jκd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jκd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jκ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jκ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jκ_e1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jκ_e1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jκ_e2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jκ_e2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_exp_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_exp_split

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_rearr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_rearr

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_rpow_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_rpow_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_tail

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_E_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_E_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_hab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_hab

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_alg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_sum

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_qabs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_qabs

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jlPt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jlPt

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_point' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_point

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_class' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_class
