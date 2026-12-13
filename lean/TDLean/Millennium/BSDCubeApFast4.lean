/-
  TDLean.Millennium.BSDCubeApFast4 -- **dyadic higher-order telescoping for the `Λ'` tables** of `x³ + y³ = p`,
  `p ≡ 4, 7, 8 (mod 9)` (choice-free).

  `BSDCubeApFast3` telescopes the ray integrals `Tₘ(x) = ∫_0^∞ e^{xu − λₘeᵘ} du` along `λₘ = (m+1)/X` with the
  second-order steps `e^{−a} − e^{−b} ≤ (b − a)(¾e^{−a} + ¼e^{−b})` and `e^{−a} − e^{−b} ≥ e^{−b}((b − a) + ¼(b − a)²)`.
  Here the whole dyadic family, `j = 0, 1, 2, …`, with `αⱼ = ½ + 2^{−j−1}`, `βⱼ = ½ − 2^{−j−1}`
  (`alF4`, `beF4`; `j = 0`: first order, `j = 1`: `BSDCubeApFast3`, `j → ∞`: the trapezoid rule and `eᵈ ≥ 1 + d + d²/2`):

  * **`upOK4_all`**: `e^{−a} − e^{−b} ≤ (b − a)(αⱼe^{−a} + βⱼe^{−b})` (`UpOK4`), by induction on `j`: halve
    `[a, b]`, use the step `(α, β)` on both halves and AM-GM `2e^{−(a+b)/2} ≤ e^{−a} + e^{−b}` at the midpoint
    (`upOK4_step`: `(α, β) ↦ (α/2 + (α+β)/4, β/2 + (α+β)/4)`);
  * **`loOK4_all`**: `eᵈ ≥ 1 + d + βⱼd²` for `d ≥ 0` (`LoOK4`), by induction: `eᵈ = (e^{d/2})²`
    (`loOK4_step`: `β ↦ ¼ + β/2`), hence `tel_ptL3`: `e^{−a} − e^{−b} ≥ e^{−b}((b − a) + βⱼ(b − a)²)`;
  * integrated (`telG3`, `telGL3`), on the grid (`telUE3`, `telLE3`), the local checks `PU3`, `PL3` (**`TabsE3`**),
    the chains `chainUE3`, `chainLE3`, `tabsR_of_E3` and **`LamPED_one_geE3`** (through `LamPED_one_geR` of
    `BSDCubeApFast3`);
  * `chkU3`, `chkL3` (`chkU3_ok`, `chkL3_ok`) and **`cube_der_apartCF3`**, **`cube_der_apartKF3`**.

  Loss floor `Cc/I'(1)` at head `4√N`, `k = 10⁶` (float mirror `scripts/explore/cubesum/frontier/r1floor3.py`,
  scale rationals at `10⁻⁹`; docs/bsd_cube_frontier_model.md §9.9): `p = 4153`: `+0.27` (`j = 1`) → `+0.77` (`j = 8`);
  `4751`: `+0.59 → +0.87`; `4219`: `+0.50 → +0.85`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeApFast3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-! ## 1. The dyadic AM-GM family of pointwise steps -/

/-- The upper step with weights `(α, β)`: `P e^{−A} − P e^{−B} ≤ P e^{−A}·α(B − A) + P e^{−B}·β(B − A)`. -/
def UpOK4 (α β : Q) : Prop :=
  ∀ P A B : R, R.Le (R.ofQ 0) P → R.Le A B →
    R.Le (P * R.exp (-A) + -(P * R.exp (-B))) (P * R.exp (-A) * (R.ofQ α * (B + -A)) + P * R.exp (-B) * (R.ofQ β * (B + -A)))

/-- The lower step with weight `β`: `1 + d + βd² ≤ eᵈ` for `d ≥ 0`. -/
def LoOK4 (β : Q) : Prop :=
  ∀ d : R, R.Le (R.ofQ 0) d → R.Le (R.ofQ 1 + d + R.ofQ β * (d * d)) (R.exp d)

theorem upOK4_congr {α β α' β' : Q} (ha : Q.Eqv α α') (hb : Q.Eqv β β') (h : UpOK4 α β) : UpOK4 α' β' :=
  fun P A B hP hAB => R.le_of_le_of_eqv (h P A B hP hAB) (R.add_respects
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.ofQ_eqv ha) (R.eqv_refl _)))
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.ofQ_eqv hb) (R.eqv_refl _))))

theorem loOK4_congr {β β' : Q} (hb : Q.Eqv β β') (h : LoOK4 β) : LoOK4 β' :=
  fun d hd => R.le_of_eqv_of_le (R.add_respects (R.eqv_refl _) (R.mul_respects (R.ofQ_eqv (Q.eqv_symm hb)) (R.eqv_refl _))) (h d hd)

/-- First order: `(α, β) = (1, 0)` (`tel_pt`). -/
theorem upOK4_one : UpOK4 1 0 := fun P A B hP hAB => by
  refine R.le_trans (tel_pt hP) (R.le_of_eqv ?_)
  exact RE.eqv [P * R.exp (-A), P * R.exp (-B), A, B] (e1 := .mul (.var 0) (.add (.var 3) (.neg (.var 2))))
    (e2 := .add (.mul (.var 0) (.mul (.const 1) (.add (.var 3) (.neg (.var 2)))))
      (.mul (.var 1) (.mul (.const 0) (.add (.var 3) (.neg (.var 2)))))) fun v => by qrc

theorem loOK4_zero : LoOK4 0 := fun d hd => by
  refine R.le_trans (R.le_of_eqv ?_) (one_add_le_exp' d)
  exact RE.eqv [d] (e1 := .add (.add (.const 1) (.var 0)) (.mul (.const 0) (.mul (.var 0) (.var 0))))
    (e2 := .add (.const 1) (.var 0)) fun v => by qrc

/-- **Dyadic refinement of the upper step**: halve `[A, B]`, apply `(α, β)` on both halves and AM-GM at the
  midpoint: `(α, β) ↦ (α/2 + (α+β)/4, β/2 + (α+β)/4)`. -/
theorem upOK4_step {α β : Q} (h : UpOK4 α β) (hs : Q.Le 0 (α + β)) :
    UpOK4 (invSucc 1 * α + invSucc 3 * (α + β)) (invSucc 1 * β + invSucc 3 * (α + β)) := fun P A B hP hAB => by
  have hD := subR_nonneg2 hAB
  have hAM : R.Le A (R.ofQ (invSucc 1) * (A + B)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [A] (e1 := .var 0) (e2 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (.const 0))
      fun v => by qrc)) (R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.add_le_add (R.le_refl A) hAB)) (R.le_refl _))
      (R.le_of_eqv ?_))
    exact RE.eqv [A, B] (e1 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))) (.const 0))
      (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 1))) fun v => by qrc
  have hMB : R.Le (R.ofQ (invSucc 1) * (A + B)) B := by
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.add_le_add hAB (R.le_refl B))) (R.le_of_eqv ?_)
    exact RE.eqv [B] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by qrc
  have h1 := h P A _ hP hAM
  have h2 := h P _ B hP hMB
  have hK : R.Le (R.ofQ 0) (P * (R.ofQ (invSucc 3 * (α + β)) * (B + -A))) :=
    R.mul_nonneg hP (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) hs)) hD)
  have hm := R.mul_le_mul_left' hK (amgm_exp2 A B)
  generalize R.exp (-A) = a at h1 hm ⊢
  generalize R.exp (-B) = b at h2 hm ⊢
  generalize R.exp (-(R.ofQ (invSucc 1) * (A + B))) = c at h1 h2 hm
  have E1 : R.Eqv (P * a + -(P * b)) ((P * a + -(P * c)) + (P * c + -(P * b))) :=
    RE.eqv [P, a, b, c]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (e2 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 3))))
        (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 0) (.var 2))))) fun v => by qrc
  have E2 : R.Eqv (P * a * (R.ofQ α * (R.ofQ (invSucc 1) * (A + B) + -A)) + P * c * (R.ofQ β * (R.ofQ (invSucc 1) * (A + B) + -A)) +
      (P * c * (R.ofQ α * (B + -(R.ofQ (invSucc 1) * (A + B)))) + P * b * (R.ofQ β * (B + -(R.ofQ (invSucc 1) * (A + B))))))
      (P * a * (R.ofQ (invSucc 1 * α) * (B + -A)) + P * b * (R.ofQ (invSucc 1 * β) * (B + -A)) +
        P * (R.ofQ (invSucc 3 * (α + β)) * (B + -A)) * (c + c)) :=
    RE.eqv [P, a, b, c, A, B]
      (e1 := .add (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.const α) (.add (.mul (.const (invSucc 1)) (.add (.var 4) (.var 5))) (.neg (.var 4)))))
          (.mul (.mul (.var 0) (.var 3)) (.mul (.const β) (.add (.mul (.const (invSucc 1)) (.add (.var 4) (.var 5))) (.neg (.var 4))))))
        (.add (.mul (.mul (.var 0) (.var 3)) (.mul (.const α) (.add (.var 5) (.neg (.mul (.const (invSucc 1)) (.add (.var 4) (.var 5)))))))
          (.mul (.mul (.var 0) (.var 2)) (.mul (.const β) (.add (.var 5) (.neg (.mul (.const (invSucc 1)) (.add (.var 4) (.var 5)))))))))
      (e2 := .add (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.const (invSucc 1 * α)) (.add (.var 5) (.neg (.var 4)))))
          (.mul (.mul (.var 0) (.var 2)) (.mul (.const (invSucc 1 * β)) (.add (.var 5) (.neg (.var 4))))))
        (.mul (.mul (.var 0) (.mul (.const (invSucc 3 * (α + β))) (.add (.var 5) (.neg (.var 4))))) (.add (.var 3) (.var 3))))
      fun v => by qrc
  have E3 : R.Eqv (P * a * (R.ofQ (invSucc 1 * α) * (B + -A)) + P * b * (R.ofQ (invSucc 1 * β) * (B + -A)) +
        P * (R.ofQ (invSucc 3 * (α + β)) * (B + -A)) * (a + b))
      (P * a * (R.ofQ (invSucc 1 * α + invSucc 3 * (α + β)) * (B + -A)) +
        P * b * (R.ofQ (invSucc 1 * β + invSucc 3 * (α + β)) * (B + -A))) :=
    RE.eqv [P, a, b, A, B]
      (e1 := .add (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.const (invSucc 1 * α)) (.add (.var 4) (.neg (.var 3)))))
          (.mul (.mul (.var 0) (.var 2)) (.mul (.const (invSucc 1 * β)) (.add (.var 4) (.neg (.var 3))))))
        (.mul (.mul (.var 0) (.mul (.const (invSucc 3 * (α + β))) (.add (.var 4) (.neg (.var 3))))) (.add (.var 1) (.var 2))))
      (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.mul (.const (invSucc 1 * α + invSucc 3 * (α + β))) (.add (.var 4) (.neg (.var 3)))))
        (.mul (.mul (.var 0) (.var 2)) (.mul (.const (invSucc 1 * β + invSucc 3 * (α + β))) (.add (.var 4) (.neg (.var 3))))))
      fun v => by qrc
  exact R.le_trans (R.le_of_eqv E1) (R.le_trans (R.add_le_add h1 h2) (R.le_trans (R.le_of_eqv E2)
    (R.le_trans (R.add_le_add (R.le_refl _) hm) (R.le_of_eqv E3))))

/-- **Dyadic refinement of the lower step**: `eᵈ = (e^{d/2})² ≥ (1 + d/2 + βd²/4)²`, so `β ↦ ¼ + β/2`. -/
theorem loOK4_step {β : Q} (h : LoOK4 β) (hb : Q.Le 0 β) : LoOK4 (invSucc 3 + invSucc 1 * β) := fun d hd => by
  have hh : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * d) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hd
  have h1 := h _ hh
  have ed : R.Eqv (R.exp d) (R.exp (R.ofQ (invSucc 1) * d) * R.exp (R.ofQ (invSucc 1) * d)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [d] (e1 := .var 0)
      (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0))) fun v => by qrc))
      (R.exp_add _ _)
  have hb' : R.Le (R.ofQ 0) (R.ofQ β * (R.ofQ (invSucc 1) * d * (R.ofQ (invSucc 1) * d))) :=
    R.mul_nonneg (R.ofQ_le hb) (R.mul_nonneg hh hh)
  have h00 : R.Le (R.ofQ 0) (R.ofQ 0 + R.ofQ 0 + R.ofQ 0) :=
    R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.add (.const 0) (.const 0)) (.const 0)) fun v => by simp only [RE.ev]; decide)
  have hq : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (invSucc 1) * d + R.ofQ β * (R.ofQ (invSucc 1) * d * (R.ofQ (invSucc 1) * d))) :=
    R.le_trans h00 (R.add_le_add (R.add_le_add (R.ofQ_le (by decide)) hh) hb')
  have hX : R.Le (R.ofQ 0) (R.ofQ β * (R.ofQ (invSucc 1) * d * (R.ofQ (invSucc 1) * d)) *
      (R.ofQ (invSucc 1) * d + R.ofQ (invSucc 1) * d + R.ofQ β * (R.ofQ (invSucc 1) * d * (R.ofQ (invSucc 1) * d)))) :=
    R.mul_nonneg hb' (R.le_trans h00 (R.add_le_add (R.add_le_add hh hh) hb'))
  have sq := rmul_le2 h1 h1 (R.exp_nonneg _) hq
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ 1 + d + R.ofQ (invSucc 3 + invSucc 1 * β) * (d * d))) hX) (R.le_trans (R.le_of_eqv ?_)
    (R.le_trans sq (R.le_of_eqv (R.eqv_symm ed)))))
  · exact RE.eqv [d] (e1 := .add (.add (.const 1) (.var 0)) (.mul (.const (invSucc 3 + invSucc 1 * β)) (.mul (.var 0) (.var 0))))
      (e2 := .add (.add (.add (.const 1) (.var 0)) (.mul (.const (invSucc 3 + invSucc 1 * β)) (.mul (.var 0) (.var 0))))
        (.const 0)) fun v => by qrc
  · exact RE.eqv [d]
      (e1 := .add (.add (.add (.const 1) (.var 0)) (.mul (.const (invSucc 3 + invSucc 1 * β)) (.mul (.var 0) (.var 0))))
        (.mul (.mul (.const β) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0))))
          (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0)))
            (.mul (.const β) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0)))))))
      (e2 := .mul (.add (.add (.const 1) (.mul (.const (invSucc 1)) (.var 0)))
          (.mul (.const β) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0)))))
        (.add (.add (.const 1) (.mul (.const (invSucc 1)) (.var 0)))
          (.mul (.const β) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0)))))) fun v => by qrc

/-- `αⱼ = ½ + 2^{−j−1}` and `βⱼ = ½ − 2^{−j−1}` (`α₀ = 1`, `β₀ = 0`; `α₁ = ¾`, `β₁ = ¼`; `j → ∞`: trapezoid). -/
def alF4 (j : Nat) : Q := ⟨(2 : Int) ^ j + 1, 2 ^ (j + 1), Nat.two_pow_pos _⟩

def beF4 (j : Nat) : Q := ⟨(2 : Int) ^ j - 1, 2 ^ (j + 1), Nat.two_pow_pos _⟩

theorem one_le_two_pow4 : ∀ j : Nat, (1 : Int) ≤ 2 ^ j
  | 0 => by decide
  | j + 1 => by
    have := one_le_two_pow4 j
    rw [Int.pow_succ]; omega

theorem alF4_nonneg (j : Nat) : Q.Le 0 (alF4 j) := by
  have := one_le_two_pow4 j
  unfold Q.Le alF4; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega

theorem beF4_nonneg (j : Nat) : Q.Le 0 (beF4 j) := by
  have := one_le_two_pow4 j
  unfold Q.Le beF4; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega

theorem alF4_succ (j : Nat) : Q.Eqv (invSucc 1 * alF4 j + invSucc 3 * (alF4 j + beF4 j)) (alF4 (j + 1)) := by
  unfold Q.Eqv alF4 beF4 invSucc
  simp only [add_num, add_den, mul_num, mul_den]; push_cast; ring

theorem beF4_succ (j : Nat) : Q.Eqv (invSucc 1 * beF4 j + invSucc 3 * (alF4 j + beF4 j)) (beF4 (j + 1)) := by
  unfold Q.Eqv alF4 beF4 invSucc
  simp only [add_num, add_den, mul_num, mul_den]; push_cast; ring

theorem beF4_succL (j : Nat) : Q.Eqv (invSucc 3 + invSucc 1 * beF4 j) (beF4 (j + 1)) := by
  unfold Q.Eqv beF4 invSucc
  simp only [add_num, add_den, mul_num, mul_den]; push_cast; ring

/-- **The upper steps `(αⱼ, βⱼ)`**: `P e^{−A} − P e^{−B} ≤ (B − A)(αⱼ P e^{−A} + βⱼ P e^{−B})` for every `j`. -/
theorem upOK4_all : ∀ j, UpOK4 (alF4 j) (beF4 j)
  | 0 => upOK4_congr (by unfold Q.Eqv alF4; decide) (by unfold Q.Eqv beF4; decide) upOK4_one
  | j + 1 => upOK4_congr (alF4_succ j) (beF4_succ j)
      (upOK4_step (upOK4_all j) (Q.add_nonneg (alF4_nonneg j) (beF4_nonneg j)))

/-- **The lower steps `βⱼ`**: `1 + d + βⱼd² ≤ eᵈ` for `d ≥ 0` and every `j`. -/
theorem loOK4_all : ∀ j, LoOK4 (beF4 j)
  | 0 => loOK4_congr (by unfold Q.Eqv beF4; decide) loOK4_zero
  | j + 1 => loOK4_congr (beF4_succL j) (loOK4_step (loOK4_all j) (beF4_nonneg j))

/-- **`P e^{−B}((B − A) + βⱼ(B − A)²) ≤ P e^{−A} − P e^{−B}`** for `A ≤ B`, `P ≥ 0`. -/
theorem tel_ptL3 (j : Nat) {P A B : R} (hP : R.Le (R.ofQ 0) P) (hAB : R.Le A B) :
    R.Le (P * R.exp (-B) * (B + -A) + P * R.exp (-B) * (R.ofQ (beF4 j) * ((B + -A) * (B + -A))))
      (P * R.exp (-A) + -(P * R.exp (-B))) := by
  have hD := subR_nonneg2 hAB
  have eA : R.Eqv (R.exp (-A)) (R.exp (-B) * R.exp (B + -A)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [A, B] (e1 := .neg (.var 0))
      (e2 := .add (.neg (.var 1)) (.add (.var 1) (.neg (.var 0)))) fun v => by qrc)) (R.exp_add _ _)
  have h1 := loOK4_all j (B + -A) hD
  have hK : R.Le (R.ofQ 0) (P * R.exp (-B)) := R.mul_nonneg hP (R.exp_nonneg _)
  have hm := R.add_le_add (R.mul_le_mul_left' hK h1) (R.le_refl (-(P * R.exp (-B))))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans hm (R.le_of_eqv ?_))
  · exact RE.eqv [P * R.exp (-B), A, B]
      (e1 := .add (.mul (.var 0) (.add (.var 2) (.neg (.var 1))))
        (.mul (.var 0) (.mul (.const (beF4 j)) (.mul (.add (.var 2) (.neg (.var 1))) (.add (.var 2) (.neg (.var 1)))))))
      (e2 := .add (.mul (.var 0) (.add (.add (.const 1) (.add (.var 2) (.neg (.var 1))))
          (.mul (.const (beF4 j)) (.mul (.add (.var 2) (.neg (.var 1))) (.add (.var 2) (.neg (.var 1)))))))
        (.neg (.var 0))) fun v => by qrc
  · refine R.add_respects ?_ (R.eqv_refl _)
    exact R.eqv_trans (R.mul_assoc _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm eA))

/-! ## 2. Integrated -/

/-- **`T₁(x) − T₂(x) ≤ αⱼ(λ₂ − λ₁) T₁(x+1) + βⱼ(λ₂ − λ₁) T₂(x+1)`** for `λ₁ ≤ λ₂`. -/
theorem telG3 (L1 L2 : R) {K1 K2 : Nat} (hl1 : R.Le (R.ofQ (invSucc K1)) (R.exp L1))
    (hl2 : R.Le (R.ofQ (invSucc K2)) (R.exp L2)) (h12 : R.Le (R.exp L1) (R.exp L2)) (x : Q) (j : Nat) :
    R.Le ((TQ L1 hl1 x).re + -(TQ L2 hl2 x).re)
      (R.ofQ (alF4 j) * ((R.exp L2 + -R.exp L1) * (TQ L1 hl1 (x + 1)).re) +
        R.ofQ (beF4 j) * ((R.exp L2 + -R.exp L1) * (TQ L2 hl2 (x + 1)).re)) := by
  have hU1 := locuc_cmul (ofR (R.ofQ (alF4 j) * (R.exp L2 + -R.exp L1)))
    (eE_locuc (vQ (x + 1)) (ofR (R.exp L1)))
  have hD1 := rdecay_cmul' (ofR (R.ofQ (alF4 j) * (R.exp L2 + -R.exp L1)))
    (eE_rdecay (lam := ofR (R.exp L1)) (norm_le_cxM (vQ (x + 1))) hl1)
  have hU2 := locuc_cmul (ofR (R.ofQ (beF4 j) * (R.exp L2 + -R.exp L1))) (eE_locuc (vQ (x + 1)) (ofR (R.exp L2)))
  have hD2 := rdecay_cmul' (ofR (R.ofQ (beF4 j) * (R.exp L2 + -R.exp L1)))
    (eE_rdecay (lam := ofR (R.exp L2)) (norm_le_cxM (vQ (x + 1))) hl2)
  have h := lin2 (locuc_add hU1 hU2) (rdecay_add hD1 hD2) L1 L2 hl1 hl2 x x (R.ofQ 1) (R.ofQ 1) fun u hu => by
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.add_respects
      (R.eqv_trans (re_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) (eE_absQ (x + 1) (R.exp L1) hu).1))
      (R.eqv_trans (re_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) (eE_absQ (x + 1) (R.exp L2) hu).1))))
    generalize R.abs u = t
    have hP := R.exp_nonneg (R.ofQ x * t)
    have hAB : R.Le (R.exp L1 * R.exp t) (R.exp L2 * R.exp t) := R.mul_le_mul_nonneg h12 (R.exp_nonneg t)
    refine R.le_trans (R.le_of_eqv (R.add_respects (R.eqv_trans (one_mulR _) (exp_split x t _))
      (R.neg_respects (R.eqv_trans (one_mulR _) (exp_split x t _))))) ?_
    refine R.le_trans (upOK4_all j _ _ _ hP hAB) (R.le_of_eqv ?_)
    refine R.eqv_trans ?_ (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm (exp_split1 x t _)))
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (exp_split1 x t _))))
    exact RE.eqv [R.exp (R.ofQ x * t), R.exp (-(R.exp L1 * R.exp t)), R.exp (-(R.exp L2 * R.exp t)), R.exp t,
        R.exp L1, R.exp L2]
      (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.mul (.const (alF4 j))
          (.add (.mul (.var 5) (.var 3)) (.neg (.mul (.var 4) (.var 3))))))
        (.mul (.mul (.var 0) (.var 2)) (.mul (.const (beF4 j))
          (.add (.mul (.var 5) (.var 3)) (.neg (.mul (.var 4) (.var 3)))))))
      (e2 := .add (.mul (.mul (.const (alF4 j)) (.add (.var 5) (.neg (.var 4))))
          (.mul (.mul (.var 0) (.var 1)) (.var 3)))
        (.mul (.mul (.const (beF4 j)) (.add (.var 5) (.neg (.var 4)))) (.mul (.mul (.var 0) (.var 2)) (.var 3))))
      fun v => by qrc
  have e := (HInt_add hU1 hD1 hU2 hD2 (locuc_add hU1 hU2) (rdecay_add hD1 hD2)).1
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h (R.le_of_eqv (R.eqv_trans e (R.eqv_trans
    (R.add_respects (HI_cmulQ _ L1 hl1 (x + 1)) (HI_cmulQ _ L2 hl2 (x + 1))) ?_))))
  · exact R.add_respects (R.eqv_symm (one_mulR _)) (R.neg_respects (R.eqv_symm (one_mulR _)))
  · exact RE.eqv [R.exp L1, R.exp L2, (TQ L1 hl1 (x + 1)).re, (TQ L2 hl2 (x + 1)).re]
      (e1 := .add (.mul (.mul (.const (alF4 j)) (.add (.var 1) (.neg (.var 0)))) (.var 2))
        (.mul (.mul (.const (beF4 j)) (.add (.var 1) (.neg (.var 0)))) (.var 3)))
      (e2 := .add (.mul (.const (alF4 j)) (.mul (.add (.var 1) (.neg (.var 0))) (.var 2)))
        (.mul (.const (beF4 j)) (.mul (.add (.var 1) (.neg (.var 0))) (.var 3)))) fun v => by qrc

/-- **`(λ₂ − λ₁) T₂(x+1) + βⱼ(λ₂ − λ₁)² T₂(x+2) ≤ T₁(x) − T₂(x)`** for `λ₁ ≤ λ₂`. -/
theorem telGL3 (L1 L2 : R) {K1 K2 : Nat} (hl1 : R.Le (R.ofQ (invSucc K1)) (R.exp L1))
    (hl2 : R.Le (R.ofQ (invSucc K2)) (R.exp L2)) (h12 : R.Le (R.exp L1) (R.exp L2)) (x : Q) (j : Nat) :
    R.Le ((R.exp L2 + -R.exp L1) * (TQ L2 hl2 (x + 1)).re +
        R.ofQ (beF4 j) * ((R.exp L2 + -R.exp L1) * ((R.exp L2 + -R.exp L1) * (TQ L2 hl2 (x + 1 + 1)).re)))
      ((TQ L1 hl1 x).re + -(TQ L2 hl2 x).re) := by
  have hU1 := locuc_cmul (ofR (R.exp L2 + -R.exp L1)) (eE_locuc (vQ (x + 1)) (ofR (R.exp L2)))
  have hD1 := rdecay_cmul' (ofR (R.exp L2 + -R.exp L1)) (eE_rdecay (lam := ofR (R.exp L2)) (norm_le_cxM (vQ (x + 1))) hl2)
  have hU2 := locuc_cmul (ofR (R.ofQ (beF4 j) * ((R.exp L2 + -R.exp L1) * (R.exp L2 + -R.exp L1))))
    (eE_locuc (vQ (x + 1 + 1)) (ofR (R.exp L2)))
  have hD2 := rdecay_cmul' (ofR (R.ofQ (beF4 j) * ((R.exp L2 + -R.exp L1) * (R.exp L2 + -R.exp L1))))
    (eE_rdecay (lam := ofR (R.exp L2)) (norm_le_cxM (vQ (x + 1 + 1))) hl2)
  have h := lin2r (locuc_add hU1 hU2) (rdecay_add hD1 hD2) L1 L2 hl1 hl2 x x (R.ofQ 1) (R.ofQ 1) fun u hu => by
    refine R.le_of_eqv_of_le (R.add_respects
      (R.eqv_trans (re_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) (eE_absQ (x + 1) (R.exp L2) hu).1))
      (R.eqv_trans (re_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) (eE_absQ (x + 1 + 1) (R.exp L2) hu).1))) ?_
    generalize R.abs u = t
    have hP := R.exp_nonneg (R.ofQ x * t)
    have hAB : R.Le (R.exp L1 * R.exp t) (R.exp L2 * R.exp t) := R.mul_le_mul_nonneg h12 (R.exp_nonneg t)
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (tel_ptL3 j hP hAB) (R.le_of_eqv (R.add_respects
      (R.eqv_symm (R.eqv_trans (one_mulR _) (exp_split x t _)))
      (R.neg_respects (R.eqv_symm (R.eqv_trans (one_mulR _) (exp_split x t _)))))))
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (exp_split1 x t _))
      (R.mul_respects (R.eqv_refl _) (exp_split2 x t _))) ?_
    exact RE.eqv [R.exp (R.ofQ x * t), R.exp (-(R.exp L2 * R.exp t)), R.exp t, R.exp L1, R.exp L2]
      (e1 := .add (.mul (.add (.var 4) (.neg (.var 3))) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
        (.mul (.mul (.const (beF4 j)) (.mul (.add (.var 4) (.neg (.var 3))) (.add (.var 4) (.neg (.var 3)))))
          (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 2))))
      (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 3) (.var 2)))))
        (.mul (.mul (.var 0) (.var 1)) (.mul (.const (beF4 j))
          (.mul (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 3) (.var 2))))
            (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 3) (.var 2))))))))
      fun v => by qrc
  have e := (HInt_add hU1 hD1 hU2 hD2 (locuc_add hU1 hU2) (rdecay_add hD1 hD2)).1
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans h (R.le_of_eqv ?_)))
  · refine R.eqv_trans ?_ (R.eqv_symm (R.add_respects (HI_cmulQ _ L2 hl2 (x + 1)) (HI_cmulQ _ L2 hl2 (x + 1 + 1))))
    exact RE.eqv [R.exp L1, R.exp L2, (TQ L2 hl2 (x + 1)).re, (TQ L2 hl2 (x + 1 + 1)).re]
      (e1 := .add (.mul (.add (.var 1) (.neg (.var 0))) (.var 2))
        (.mul (.const (beF4 j)) (.mul (.add (.var 1) (.neg (.var 0))) (.mul (.add (.var 1) (.neg (.var 0))) (.var 3)))))
      (e2 := .add (.mul (.add (.var 1) (.neg (.var 0))) (.var 2))
        (.mul (.mul (.const (beF4 j)) (.mul (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.neg (.var 0)))))
          (.var 3))) fun v => by qrc
  · exact R.add_respects (one_mulR _) (R.neg_respects (one_mulR _))

/-! ## 3. The table conditions -/

/-- The upper step `m` of the tables: `U[m+1] + αⱼ(r^{m+1} + ε ιₘ⁺ r^{m+1})/(m+1) + βⱼ(r^{m+2} + ε ιₘ₊₁⁺ r^{m+2})/(m+2) ≤ U[m]`. -/
abbrev PU3 (g : GQ) (r : Q) (k j : Nat) (U : List Q) (m : Nat) : Prop :=
  Q.Le (lgQ U (m + 1) + alF4 j * (invSucc m * (pwQ r (m + 1) + invSucc k * (UmE g m * pwQ r (m + 1)))) +
    beF4 j * (invSucc (m + 1) * (pwQ r (m + 2) + invSucc k * (UmE g (m + 1) * pwQ r (m + 2))))) (lgQ U m)

/-- The lower step `m` of the tables, with `Y = e₀^{m+2} − ε ιₘ₊₁⁺ r^{m+2}`:
  `L[m] ≤ L[m+1] + Y/(m+2) + βⱼ(q₀e₀^{m+2} + (1 − ε)Y/(m+2))/(m+2)`. -/
abbrev PL3 (g : GQ) (r e0 : Q) (k j : Nat) (L : List Q) (m : Nat) : Prop :=
  Q.Le (lgQ L m) (lgQ L (m + 1) + invSucc (m + 1) * (pwQ e0 (m + 2) + -(invSucc k * (UmE g (m + 1) * pwQ r (m + 2)))) +
    beF4 j * (invSucc (m + 1) * (q0E g * pwQ e0 (m + 2) + (-invSucc k + 1) *
      (invSucc (m + 1) * (pwQ e0 (m + 2) + -(invSucc k * (UmE g (m + 1) * pwQ r (m + 2))))))))

/-- **The tables' hypotheses with the steps of order `j`** (`TabsE` with `PU3`, `PL3`; `TabsE2` is `j = 1`). -/
structure TabsE3 (g : GQ) (r e0 : Q) (k j : Nat) (U L : List Q) (M : Nat) : Prop where
  hU : ∀ m, m < M → PU3 g r k j U m
  hUe : Q.Le (UmE g M * pwQ r (M + 1)) (lgQ U M)
  hL : ∀ m, m < M → PL3 g r e0 k j L m
  hLe : Q.Le (lgQ L M) 0

section Grid3

variable (sc : ScaleE) (g : GQ) (hg : g.Ok sc)
include hg

/-! ## 4. On the grid (`lam_monoE`, `stepUE_eqv`, `stepLE_eqv`, `q0_le_stepE` of `BSDCubeApFast3`) -/

/-- **`Tₘ(x) ≤ Tₘ₊₁(x) + αⱼ(e^{−λₘ} + x Tₘ(x))/(m+1) + βⱼ(e^{−λₘ₊₁} + x Tₘ₊₁(x))/(m+2)`.** -/
theorem telUE3 (m : Nat) (x : Q) (j : Nat) :
    R.Le (TQ (LbPE sc m) (hlamE sc g hg m) x).re ((TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re +
      R.ofQ (alF4 j) * (R.ofQ (invSucc m) * (R.exp (-R.exp (LbPE sc m)) +
        R.ofQ x * (TQ (LbPE sc m) (hlamE sc g hg m) x).re)) +
      R.ofQ (beF4 j) * (R.ofQ (invSucc (m + 1)) * (R.exp (-R.exp (LbPE sc (m + 1))) +
        R.ofQ x * (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re))) := by
  have h := telG3 _ _ (hlamE sc g hg m) (hlamE sc g hg (m + 1)) (lam_monoE sc g hg m) x j
  have e := R.add_respects (R.mul_respects (R.eqv_refl (R.ofQ (alF4 j))) (stepUE_eqv sc g hg m x))
    (R.mul_respects (R.eqv_refl (R.ofQ (beF4 j))) (stepLE_eqv sc g hg m x))
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) x).re = A at h e ⊢
  generalize (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re = B at h e ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [A, B] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0)
    (.neg (.var 1)))) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl B) (R.le_trans h (R.le_of_eqv e)))
      (R.le_of_eqv ?_))
  exact RE.eqv [B, R.ofQ (alF4 j) * (R.ofQ (invSucc m) * (R.exp (-R.exp (LbPE sc m)) + R.ofQ x * A)),
      R.ofQ (beF4 j) * (R.ofQ (invSucc (m + 1)) * (R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ x * B))]
    (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.add (.var 0) (.var 1)) (.var 2)) fun v => by qrc

/-- **`Tₘ(x) ≥ Tₘ₊₁(x) + Y/(m+2) + βⱼ((λₘ₊₁ − λₘ)e^{−λₘ₊₁} + (x+1)Y/(m+2))/(m+2)`**,
  `Y = e^{−λₘ₊₁} + x Tₘ₊₁(x)`. -/
theorem telLE3 (m : Nat) (x : Q) (j : Nat) :
    R.Le ((TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re +
        R.ofQ (invSucc (m + 1)) * (R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ x * (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re) +
        R.ofQ (beF4 j) * (R.ofQ (invSucc (m + 1)) * ((R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) *
          R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ (x + 1) * (R.ofQ (invSucc (m + 1)) *
            (R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ x * (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re)))))
      (TQ (LbPE sc m) (hlamE sc g hg m) x).re := by
  have h := telGL3 _ _ (hlamE sc g hg m) (hlamE sc g hg (m + 1)) (lam_monoE sc g hg m) x j
  have ea := stepLE_eqv sc g hg m x
  have eb := stepLE_eqv sc g hg m (x + 1)
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) x).re = Tm at h ⊢
  generalize (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re = T at h ea ⊢
  generalize (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (x + 1)).re = P1 at h ea eb ⊢
  generalize (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (x + 1 + 1)).re = P2 at h eb ⊢
  generalize R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m) = D at h ea eb ⊢
  generalize R.exp (-R.exp (LbPE sc (m + 1))) = E at ea eb ⊢
  have e1 : R.Eqv (T + R.ofQ (invSucc (m + 1)) * (E + R.ofQ x * T) + R.ofQ (beF4 j) * (R.ofQ (invSucc (m + 1)) *
      (D * E + R.ofQ (x + 1) * (R.ofQ (invSucc (m + 1)) * (E + R.ofQ x * T)))))
      (T + D * P1 + R.ofQ (beF4 j) * (R.ofQ (invSucc (m + 1)) * (D * E + R.ofQ (x + 1) * (D * P1)))) :=
    R.add_respects (R.add_respects (R.eqv_refl _) (R.eqv_symm ea)) (R.mul_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm ea)))))
  have e2 : R.Eqv (T + D * P1 + R.ofQ (beF4 j) * (R.ofQ (invSucc (m + 1)) * (D * E + R.ofQ (x + 1) * (D * P1))))
      (T + (D * P1 + R.ofQ (beF4 j) * (D * (R.ofQ (invSucc (m + 1)) * (E + R.ofQ (x + 1) * P1))))) :=
    RE.eqv [T, D, P1, E]
      (e1 := .add (.add (.var 0) (.mul (.var 1) (.var 2))) (.mul (.const (beF4 j)) (.mul (.const (invSucc (m + 1)))
        (.add (.mul (.var 1) (.var 3)) (.mul (.const (x + 1)) (.mul (.var 1) (.var 2)))))))
      (e2 := .add (.var 0) (.add (.mul (.var 1) (.var 2)) (.mul (.const (beF4 j)) (.mul (.var 1)
        (.mul (.const (invSucc (m + 1))) (.add (.var 3) (.mul (.const (x + 1)) (.var 2))))))))
      fun v => by qrc
  have e3 : R.Eqv (T + (D * P1 + R.ofQ (beF4 j) * (D * (R.ofQ (invSucc (m + 1)) * (E + R.ofQ (x + 1) * P1)))))
      (T + (D * P1 + R.ofQ (beF4 j) * (D * (D * P2)))) :=
    R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm eb))))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans e1 (R.eqv_trans e2 e3))) (R.le_trans (R.add_le_add (R.le_refl T) h)
    (R.le_of_eqv ?_))
  exact RE.eqv [T, Tm] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qrc

/-! ## 5. The chains and the certificate from the table bounds -/

/-- **The upper chain**: `Tₘ(ε) ≤ Uₘ` for `m ≤ M`. -/
theorem chainUE3 {r : Q} (hG : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r) (k j : Nat) (U : List Q) (M : Nat)
    (hc : ∀ m, m < M → PU3 g r k j U m) (he : Q.Le (UmE g M * pwQ r (M + 1)) (lgQ U M)) :
    ∀ d, d ≤ M → R.Le (TQ (LbPE sc (M - d)) (hlamE sc g hg (M - d)) (invSucc k)).re (R.ofQ (lgQ U (M - d)))
  | 0, _ => R.le_trans (TQ_le_oneE sc g hg M hG hr (invSucc_le1 k)) (R.ofQ_le he)
  | d + 1, hd => by
    have ih := chainUE3 hG hr k j U M hc he d (by omega)
    obtain ⟨m, hm⟩ : ∃ m, M - d = m + 1 := ⟨M - d - 1, by omega⟩
    rw [hm] at ih
    rw [show M - (d + 1) = m by omega]
    have ht := telUE3 sc g hg m (invSucc k) j
    have h1 := TQ_le_oneE sc g hg m hG hr (invSucc_le1 k)
    have h1' := TQ_le_oneE sc g hg (m + 1) hG hr (invSucc_le1 k)
    have hE := epsUE sc g hg hG hr m
    have hE' := epsUE sc g hg hG hr (m + 1)
    have hk : Q.Le 0 (invSucc k) := invSucc_nonneg _
    have hm' : Q.Le 0 (invSucc m) := invSucc_nonneg _
    have hm'' : Q.Le 0 (invSucc (m + 1)) := invSucc_nonneg _
    have h34 : Q.Le 0 (alF4 j) := alF4_nonneg j
    have h14 : Q.Le 0 (beF4 j) := beF4_nonneg j
    refine R.le_trans ht (R.le_trans ?_ (R.ofQ_le (hc m (by omega))))
    refine R.le_trans (R.add_le_add (R.add_le_add ih (R.mul_le_mul_left' (R.ofQ_le h34)
      (R.mul_le_mul_left' (R.ofQ_le hm') (R.add_le_add hE (R.mul_le_mul_left' (R.ofQ_le hk) h1)))))
      (R.mul_le_mul_left' (R.ofQ_le h14) (R.mul_le_mul_left' (R.ofQ_le hm'')
        (R.add_le_add hE' (R.mul_le_mul_left' (R.ofQ_le hk) h1'))))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.add (.const (lgQ U (m + 1))) (.mul (.const (alF4 j))
        (.mul (.const (invSucc m)) (.add (.const (pwQ r (m + 1)))
          (.mul (.const (invSucc k)) (.const (UmE g m * pwQ r (m + 1))))))))
        (.mul (.const (beF4 j)) (.mul (.const (invSucc (m + 1))) (.add (.const (pwQ r (m + 1 + 1)))
          (.mul (.const (invSucc k)) (.const (UmE g (m + 1) * pwQ r (m + 1 + 1))))))))
      (e2 := .const (lgQ U (m + 1) + alF4 j * (invSucc m * (pwQ r (m + 1) + invSucc k *
        (UmE g m * pwQ r (m + 1)))) + beF4 j * (invSucc (m + 1) * (pwQ r (m + 2) + invSucc k *
          (UmE g (m + 1) * pwQ r (m + 2))))))
      fun _ => Q.eqv_refl _

/-- **The lower chain**: `Tₘ(−ε) ≥ Lₘ` for `m ≤ M`. -/
theorem chainLE3 {r e0 : Q} (hG : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r)
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE sc 0)))) (he00 : Q.Le 0 e0) (k j : Nat) (L : List Q) (M : Nat)
    (hc : ∀ m, m < M → PL3 g r e0 k j L m) (he : Q.Le (lgQ L M) 0) :
    ∀ d, d ≤ M → R.Le (R.ofQ (lgQ L (M - d))) (TQ (LbPE sc (M - d)) (hlamE sc g hg (M - d)) (-invSucc k)).re
  | 0, _ => R.le_trans (R.ofQ_le he) (TQ_nonneg _ _ _)
  | d + 1, hd => by
    have ih := chainLE3 hG hr he0 he00 k j L M hc he d (by omega)
    obtain ⟨m, hm⟩ : ∃ m, M - d = m + 1 := ⟨M - d - 1, by omega⟩
    rw [hm] at ih
    rw [show M - (d + 1) = m by omega]
    have ht := telLE3 sc g hg m (-invSucc k) j
    have h1 := TQ_le_oneE sc g hg (m + 1) hG hr (ninvSucc_le1 k)
    have hE := epsLgE sc g hg he0 he00 (m + 1)
    have hq := q0_le_stepE sc g hg m
    have hq0 : Q.Le 0 (q0E g) := Q.mul_nonneg (by unfold blo17; decide) hg.fL0
    have hδE := rmul_le2 hq hE (R.le_trans (R.ofQ_le hq0) hq) (R.ofQ_le (pwQ_nonneg he00 (m + 1 + 1)))
    have hk : Q.Le 0 (invSucc k) := invSucc_nonneg _
    have hm' : Q.Le 0 (invSucc (m + 1)) := invSucc_nonneg _
    have h14 : Q.Le 0 (beF4 j) := beF4_nonneg j
    have hx1 := negeps1_nonneg k
    refine R.le_trans (R.ofQ_le (hc m (by omega))) (R.le_trans ?_ ht)
    generalize (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (-invSucc k)).re = B at ih h1 ⊢
    have h2 : R.Le (R.ofQ (pwQ e0 (m + 1 + 1)) + -(R.ofQ (invSucc k) * R.ofQ (UmE g (m + 1) * pwQ r (m + 1 + 1))))
        (R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ (-invSucc k) * B) :=
      R.le_trans (R.add_le_add hE (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le hk) h1))) (R.le_of_eqv
        (RE.eqv [R.exp (-R.exp (LbPE sc (m + 1))), B] (e1 := .add (.var 0) (.neg (.mul (.const (invSucc k))
          (.var 1)))) (e2 := .add (.var 0) (.mul (.const (-invSucc k)) (.var 1))) fun v => by qrc))
    have hA := R.mul_le_mul_left' (R.ofQ_le hm') h2
    have hC := R.mul_le_mul_left' (R.ofQ_le h14) (R.mul_le_mul_left' (R.ofQ_le hm')
      (R.add_le_add hδE (R.mul_le_mul_left' (R.ofQ_le hx1) hA)))
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.add_le_add ih hA) hC)
    exact RE.eqv [] (e1 := .const (lgQ L (m + 1) + invSucc (m + 1) * (pwQ e0 (m + 2) + -(invSucc k *
        (UmE g (m + 1) * pwQ r (m + 2)))) + beF4 j * (invSucc (m + 1) * (q0E g * pwQ e0 (m + 2) +
          (-invSucc k + 1) * (invSucc (m + 1) * (pwQ e0 (m + 2) + -(invSucc k * (UmE g (m + 1) * pwQ r (m + 2)))))))))
      (e2 := .add (.add (.const (lgQ L (m + 1))) (.mul (.const (invSucc (m + 1))) (.add (.const (pwQ e0 (m + 1 + 1)))
          (.neg (.mul (.const (invSucc k)) (.const (UmE g (m + 1) * pwQ r (m + 1 + 1))))))))
        (.mul (.const (beF4 j)) (.mul (.const (invSucc (m + 1))) (.add (.mul (.const (q0E g))
          (.const (pwQ e0 (m + 1 + 1)))) (.mul (.const (-invSucc k + 1)) (.mul (.const (invSucc (m + 1)))
            (.add (.const (pwQ e0 (m + 1 + 1)))
              (.neg (.mul (.const (invSucc k)) (.const (UmE g (m + 1) * pwQ r (m + 1 + 1))))))))))))
      fun _ => Q.eqv_refl _

/-- **`TabsE3` gives the table bounds.** -/
theorem tabsR_of_E3 {r e0 : Q} (hG : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r)
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE sc 0)))) (he00 : Q.Le 0 e0) {k j : Nat} {U L : List Q} {M : Nat}
    (ht : TabsE3 g r e0 k j U L M) : TabsR sc g hg k U L M := fun m hm => by
  have hU := chainUE3 sc g hg hG hr k j U M ht.hU ht.hUe (M - m) (by omega)
  have hL := chainLE3 sc g hg hG hr he0 he00 k j L M ht.hL ht.hLe (M - m) (by omega)
  rw [show M - (M - m) = m by omega] at hU hL
  exact ⟨hU, hL⟩

section Cert3

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **`Re Λ'(1) ≥ 2T`** for `Λ = LamPE sc (−1) c`: `LamPED_one_geE` with the tables `TabsE3` of order `j`. -/
theorem LamPED_one_geE3 {a b : Nat} {e0 : Q} (hG : R.Le (GkE g 1) (R.ofQ (rr a b)))
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE sc 0)))) (he00 : Q.Le 0 e0) {k j : Nat} {U L : List Q} {M : Nat}
    (ht : TabsE3 g (rr a b) e0 k j U L M) (A : List Int) (N0 : Nat) (hNM : N0 ≤ M)
    (hlow : ∀ m, m < N0 + 1 → A.getD m 0 ≤ c (m + 1)) {Bt : Nat} (hBt : CBd c Bt)
    {T : Q} (hC : Q.Le T (CcE g a b Bt U L A N0)) :
    R.Le (R.ofQ (T + T)) (LamPED sc (-1) c hc oneB).re :=
  LamPED_one_geR sc g hg c hc hG (tabsR_of_E3 sc g hg hG (rr_nonneg a b) he0 he00 ht) A N0 hNM hlow hBt hC

end Cert3

end Grid3

end TDLean.Millennium.BSD.MCx

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx

set_option linter.style.longLine false

/-! ## 6. The table checks in one pass with running powers -/

/-- `c` entries of `PU3` from `m`, with `pr = r^{m+1}` and `Us` the suffix of `U` at `m`. -/
def chkU3 (g : GQ) (r : Q) (k j : Nat) : List Q → Nat → Q → Nat → Bool
  | _, _, _, 0 => true
  | Us, m, pr, c + 1 =>
    if Q.Le (Us.tail.headD 0 + alF4 j * (invSucc m * (pr + invSucc k * (UmE g m * pr))) +
        beF4 j * (invSucc (m + 1) * (pr * r + invSucc k * (UmE g (m + 1) * (pr * r))))) (Us.headD 0) then
      chkU3 g r k j Us.tail (m + 1) (pr * r) c
    else false

/-- `c` entries of `PL3` from `m`, with `pe = e₀^{m+2}`, `pr = r^{m+2}`. -/
def chkL3 (g : GQ) (r e0 : Q) (k j : Nat) : List Q → Nat → Q → Q → Nat → Bool
  | _, _, _, _, 0 => true
  | Ls, m, pe, pr, c + 1 =>
    if Q.Le (Ls.headD 0) (Ls.tail.headD 0 + invSucc (m + 1) * (pe + -(invSucc k * (UmE g (m + 1) * pr))) +
        beF4 j * (invSucc (m + 1) * (q0E g * pe + (-invSucc k + 1) *
          (invSucc (m + 1) * (pe + -(invSucc k * (UmE g (m + 1) * pr))))))) then
      chkL3 g r e0 k j Ls.tail (m + 1) (pe * e0) (pr * r) c
    else false

theorem chkU3_ok (g : GQ) (r : Q) (k j : Nat) (U : List Q) :
    ∀ (c m : Nat), chkU3 g r k j (U.drop m) m (pwQ r (m + 1)) c = true → ∀ i, i < c → PU3 g r k j U (m + i)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | c + 1, m, h, i, hi => by
    have e1 : (U.drop m).tail = U.drop (m + 1) := dropS_tail U m
    have e2 : (U.drop m).headD 0 = lgQ U m := dropS_head U m 0
    have e3 : (U.drop (m + 1)).headD 0 = lgQ U (m + 1) := dropS_head U (m + 1) 0
    unfold chkU3 at h
    rw [e1, e2, e3] at h
    split at h
    · rename_i hq
      cases i with
      | zero => exact hq
      | succ q =>
        have := chkU3_ok g r k j U c (m + 1) h q (by omega)
        rwa [show m + 1 + q = m + (q + 1) by omega] at this
    · exact absurd h (by decide)

theorem chkL3_ok (g : GQ) (r e0 : Q) (k j : Nat) (L : List Q) :
    ∀ (c m : Nat), chkL3 g r e0 k j (L.drop m) m (pwQ e0 (m + 2)) (pwQ r (m + 2)) c = true →
      ∀ i, i < c → PL3 g r e0 k j L (m + i)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | c + 1, m, h, i, hi => by
    have e1 : (L.drop m).tail = L.drop (m + 1) := dropS_tail L m
    have e2 : (L.drop m).headD 0 = lgQ L m := dropS_head L m 0
    have e3 : (L.drop (m + 1)).headD 0 = lgQ L (m + 1) := dropS_head L (m + 1) 0
    unfold chkL3 at h
    rw [e1, e2, e3] at h
    split at h
    · rename_i hq
      cases i with
      | zero => exact hq
      | succ q =>
        have := chkL3_ok g r e0 k j L c (m + 1) h q (by omega)
        rwa [show m + 1 + q = m + (q + 1) by omega] at this
    · exact absurd h (by decide)

/-! ## 7. The certificates -/

section R1

variable {p : ℕ} (h5 : 5 ≤ p) {k : ℤ}

/-- **The `Λ'` certificate at `scC p`** (`p ≡ 4, 8 (mod 9)`), fast table, tables `TabsE3` of order `j`. -/
def cube_der_apartCF3 {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B) {g : GQ} (V : GQValidC p h5 g) {a b : ℕ} {e0 : Q}
    (hG : R.Le (GkE g 1) (R.ofQ (rr a b))) (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE (scC p h5) 0))))
    (he00 : Q.Le 0 e0) {kk j : ℕ} {U L : List Q} {M : ℕ} (ht : TabsE3 g (rr a b) e0 kk j U L M) (tr : BTM ℤ)
    (st : BTM ℕ) (pd : BTM (ℤ × ℤ × ℤ)) (N0 : ℕ) (hNM : N0 ≤ M)
    (htb : ∀ m, m < N0 + 1 → TbOKF (4 * k + 1) tr st pd m) {T : Q}
    (hC : Q.Le T (CcE g a b 12 U L (tr.toL (N0 + 1)) N0)) {d : ℕ} (hT : Q.Le (invSucc d) (T + T)) :
    Apart0 (LamPED (scC p h5) (-1) (CF.aN (SX.WXc k)) hb oneB) :=
  apart_of_re (d := d) (R.le_trans (R.ofQ_le hT) (LamPED_one_geE3 (scC p h5) g V.ok (CF.aN (SX.WXc k)) hb hG he0 he00
    ht (tr.toL (N0 + 1)) N0 hNM (tb_aNF_list htb) (a_kX_bd k) hC))

/-- **The `Λ'` certificate at `scK p`** (`p ≡ 7 (mod 9)`), fast table, tables `TabsE3` of order `j`. -/
def cube_der_apartKF3 {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B) {g : GQ} (V : GQValidK p h5 g) {a b : ℕ} {e0 : Q}
    (hG : R.Le (GkE g 1) (R.ofQ (rr a b))) (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE (scK p h5) 0))))
    (he00 : Q.Le 0 e0) {kk j : ℕ} {U L : List Q} {M : ℕ} (ht : TabsE3 g (rr a b) e0 kk j U L M) (tr : BTM ℤ)
    (st : BTM ℕ) (pd : BTM (ℤ × ℤ × ℤ)) (N0 : ℕ) (hNM : N0 ≤ M)
    (htb : ∀ m, m < N0 + 1 → TbOKF (4 * k + 1) tr st pd m) {T : Q}
    (hC : Q.Le T (CcE g a b 12 U L (tr.toL (N0 + 1)) N0)) {d : ℕ} (hT : Q.Le (invSucc d) (T + T)) :
    Apart0 (LamPED (scK p h5) (-1) (CF.aN (SX.WXc k)) hb oneB) :=
  apart_of_re (d := d) (R.le_trans (R.ofQ_le hT) (LamPED_one_geE3 (scK p h5) g V.ok (CF.aN (SX.WXc k)) hb hG he0 he00
    ht (tr.toL (N0 + 1)) N0 hNM (tb_aNF_list htb) (a_kX_bd k) hC))

end R1

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.MCx.upOK4_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.upOK4_step

/-- info: 'TDLean.Millennium.BSD.MCx.loOK4_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.loOK4_step

/-- info: 'TDLean.Millennium.BSD.MCx.upOK4_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.upOK4_all

/-- info: 'TDLean.Millennium.BSD.MCx.loOK4_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.loOK4_all

/-- info: 'TDLean.Millennium.BSD.MCx.tel_ptL3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tel_ptL3

/-- info: 'TDLean.Millennium.BSD.MCx.telG3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.telG3

/-- info: 'TDLean.Millennium.BSD.MCx.telGL3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.telGL3

/-- info: 'TDLean.Millennium.BSD.MCx.chainUE3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chainUE3

/-- info: 'TDLean.Millennium.BSD.MCx.chainLE3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chainLE3

/-- info: 'TDLean.Millennium.BSD.MCx.LamPED_one_geE3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPED_one_geE3

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.chkU3_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.chkU3_ok

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.chkL3_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.chkL3_ok

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartCF3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartCF3

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartKF3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartKF3
