/-
  TDLean.Constructive.CxLamExpl5 -- **W1404: the explicit formula for `L(s, χ₅)` as a sum over all its zeros up to
  height 16.75** (move 21, explicit formula, step E7c-ii-8).

  UNCONDITIONAL. On the rectangle `rL = [−½, 1] × [−67/8, 67/8]` in `w = s/2` (W1403):
  * the character data of `χ₅` that the arithmetic side needs: `χ(0) = 0`, `Σ χ = 0`, evenness, and **complete
    multiplicativity** `a(m + n + mn) = a(m)a(n)` (`Cx.chi5_cm`, from `χ(ab mod 5) = χ(a)χ(b)` on residues);
  * the boundary bound and the count at any larger constant `c ≥ 4·10⁶` (`Cx.lam_bdlowC`, `Cx.lam_countC`;
    `Cx.wind_count` takes any larger kernel index), since the right-edge identity of W1385–W1386 needs
    `c ≥ lamKu`; the winding number is still `8`. The constant is kept abstract: the kernel must never evaluate
    `lamKu`;
  * **`Cx.zsL5`**: the eight zeros `ρ₀ … ρ₇` of `Λ(s, χ₅)` in `rL`, as located points from the line sample
    (`Cx.zsL5_zero`, `Cx.zsL5_apart`), and **`Cx.zsL5_all`**: every zero of `Λ` in `rL` is one of them;
  * **`Cx.lam5_zero_side`**: for every entire weight `h` with `h(½ − w) = h(w)`,
    `2πi Σ_{i<8} h(ρᵢ) = 2·(∫_{bottom} h Λ′/Λ + ∫_{right} h Λ′/Λ)` (`Cx.expl_rect_chi5`, W1379);
  * **`Cx.lam5_explicit`**: for every `k` and every `N ≥ dμ(k)`,
    `‖2πi Σ_{i<8} h(ρᵢ) − 2·(∫_{bottom} h Λ′/Λ + ∫ h·(Γ′/Γ − c₅) i dt
    − Σ_{d ≤ N} ∫ h·2χ₅(d+1)Λ(d+1)(d+1)^{−2w} i dt)‖ ≤ 4·C_k·(67/4)`, the right edge `Re s = 2` in arithmetic
    form (`Cx.rt_arith`, W1386; the `Γ` part is `Cx.gRt`), the tail `C_k → 0`.
  The zero side is a sum over **all** the zeros of the rectangle, with no hypothesis left: they are listed, counted,
  on the line and simple (W1403). The bottom edge `Im s = −16.75` stays an explicit integral.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLamCount
import TDLean.Constructive.CxLExpl18
import TDLean.Constructive.CxLExpl11
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

open TDLean.PureReal (Sg SV.V SV.cnt)

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## The character data of `χ₅` -/

theorem chi5_h0 : chi5v 0 = 0 := by decide

theorem chi5_hz : chIsum (fun r => vN 4 chi5v (r + 1)) 4 = 0 := by decide

theorem chi5_hev : ∀ r, r < 4 → chi5v (4 - r) = chi5v (r + 1) := by decide

theorem chi5_mulmod : ∀ a, a < 5 → ∀ b, b < 5 → chi5v (a * b % 5) = chi5v a * chi5v b := by decide

/-- **`χ₅` is completely multiplicative**: `a(m + n + mn) = a(m)·a(n)` for `a(m) = χ₅(m + 1)`. -/
theorem chi5_cm : LchCM (aN 4 chi5v) := fun m n => by
  have e : (m + n + m * n + 1) % (4 + 1) = ((m + 1) % (4 + 1)) * ((n + 1) % (4 + 1)) % 5 := by
    rw [show m + n + m * n + 1 = (m + 1) * (n + 1) by iring, Nat.mul_mod]
  have hz : chi5v ((m + n + m * n + 1) % (4 + 1)) = chi5v ((m + 1) % (4 + 1)) * chi5v ((n + 1) % (4 + 1)) := by
    rw [e]; exact chi5_mulmod _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))
  show Eqv (ofZ (chi5v ((m + n + m * n + 1) % (4 + 1)))) (ofZ (chi5v ((m + 1) % (4 + 1))) * ofZ (chi5v ((n + 1) % (4 + 1))))
  rw [hz]
  exact ofZ_mul _ _

/-! ## The eight zeros -/

/-- The eight sign changes of the line sample. -/
def sL5 : LList (RLam 4 chi5v chi5_bd) rL cdLam.N := sampLam_V ▸ sampLam.llist lamLine5

/-- **The eight zeros `ρ₀ … ρ₇` of `Λ(s, χ₅)` in `rL`**, as located points. -/
def zsL5 : Nat → ZPt rL cdLam.M :=
  sL5.pts lamLine5 lam5St cdLam.hM cdLam.hx1 cdLam.hx2
    (fun _ => (sL5.s 0 (by decide)).zpt lamLine5 lam5St cdLam.hM cdLam.hx1 cdLam.hx2)

theorem zsL5_zero : ∀ i, i < cdLam.N → Eqv (LamE 4 chi5v chi5_bd (zsL5 i).z) (ofR (R.ofQ 0)) :=
  sL5.pts_zero lamLine5 lam5St cdLam.hM cdLam.hx1 cdLam.hx2 _

theorem zsL5_apart : ∀ i j, i < cdLam.N → j < cdLam.N → i ≠ j →
    R.Le (R.ofQ (invSucc (2 * sL5.g + 1))) (norm ((zsL5 i).z + -(zsL5 j).z)) :=
  sL5.pts_apart lamLine5 lam5St cdLam.hM cdLam.hx1 cdLam.hx2 _

/-- **The list is complete**: every zero of `Λ(s, χ₅)` in `rL` is one of `ρ₀ … ρ₇`. -/
theorem zsL5_all {w : Cx} (hw : rL.In w) (h0 : Eqv (LamE 4 chi5v chi5_bd w) (ofR (R.ofQ 0))) :
    ∃ i, i < cdLam.N ∧ Eqv w (zsL5 i).z := by
  obtain ⟨i, hi, e⟩ := LList.full_listed lamLine5 lam5St cdLam sL5 hw h0
  refine ⟨i, hi, ?_⟩
  unfold zsL5
  rw [sL5.pts_z lamLine5 lam5St cdLam.hM cdLam.hx1 cdLam.hx2 _ hi]
  exact e

/-! ## The count at a larger constant -/

section Const

variable {c : Nat} (hc1 : eLam ≤ c)

include hc1 in
theorem lam_bdlowC : BdLowF rL lam5F c := fun t =>
  have h := lam_bdlow t
  have hm : R.Le (R.ofQ (invSucc c)) (R.ofQ (invSucc eLam)) := R.ofQ_le (invSucc_anti hc1)
  ⟨R.le_trans hm h.1, R.le_trans hm h.2.1, R.le_trans hm h.2.2.1, R.le_trans hm h.2.2.2⟩

include hc1 in
/-- **The winding number is still `8`** at the kernel index of any `c ≥ 4·10⁶`. -/
theorem lam_countC :
    Eqv (windI (lamLine5.E.holo rL_bd) (2 * (2 * c + 1) + 1 + 1) rL_bd) (c2pi * ofR (R.ofQ (mq 8))) :=
  wind_count (lamLine5.E.holo rL_bd) rL_bd (by decide) (c := eLam) (E' := 2 * (2 * c + 1) + 1)
    (by omega) lam_bdlow sB_ok sR_ok sT_ok sL_ok lam_d1 lam_d2 lam_d3 lam_d4 lam_dloop

/-! ## The explicit formula -/

variable {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf + -z)) (h z))

include hc1 hh in
/-- **The zero side over all the zeros**: `2πi Σ_{i<8} h(ρᵢ) = 2·(∫_{bottom} + ∫_{right}) h Λ′/Λ`. -/
theorem lam5_zero_side :
    Eqv (c2pi * sumW h zsL5 8)
      ((edgeBot E (lamEnt 4 chi5v chi5_bd) rL_bd (2 * (2 * c + 1) + 1 + 1) +
          edgeRt E (lamEnt 4 chi5v chi5_bd) rL_bd (2 * (2 * c + 1) + 1 + 1)) +
       (edgeBot E (lamEnt 4 chi5v chi5_bd) rL_bd (2 * (2 * c + 1) + 1 + 1) +
          edgeRt E (lamEnt 4 chi5v chi5_bd) rL_bd (2 * (2 * c + 1) + 1 + 1))) :=
  expl_rect_chi5 rL_bd (by decide) hinL 8 (bigSq_bd cdLam.hx0 cdLam.hy0 _) zsL5 zsL5_apart (by decide) (by decide)
    E hh (by decide) (by decide) zsL5_zero (lam_bdlowC hc1) (lam_countC hc1)

theorem lam5_comb (X B Rr A : Cx) (e : Eqv X ((B + Rr) + (B + Rr))) :
    Eqv (X + -((B + A) + (B + A))) ((Rr + -A) + (Rr + -A)) :=
  eqv_trans (add_respects e (eqv_refl _)) (CE.eqv [B, Rr, A]
    (e1 := .add (.add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
      (.neg (.add (.add (.var 0) (.var 2)) (.add (.var 0) (.var 2)))))
    (e2 := .add (.add (.var 1) (.neg (.var 2))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering))

/-- `Re s = 2` is in the region of the arithmetic right edge (`j = 1`). -/
theorem rL_x2_arith : Q.Le (sigP 1 + invSucc (2 * 1 + 1)) rL.x2 := by decide

include hc1 hh in
/-- **The explicit formula for `L(s, χ₅)` over all its zeros with `|Im s| ≤ 16.75`**, for any admissible
constant `c`. -/
theorem lam5_explicitC (hc2 : lamKu 4 1 (cxM hf + (9 + 9)) ≤ c)
    (k N : Nat) (hN : dμ (2 * (8 * 1 + 8)) (2 * 1 + 1) k ≤ N) :
    ∃ ω, ∃ ug : UCI (gRt 4 h rL_bd rL_x2_arith) 9 ω,
      R.Le (norm (c2pi * sumW h zsL5 8 +
          -((edgeBot E (lamEnt 4 chi5v chi5_bd) rL_bd (2 * (2 * c + 1) + 1 + 1) +
              (intI _ ug rL_bd.y1 rL_bd.y2 + -dsum (fun d => intI _ (tRtU (a := aN 4 chi5v) E rL (fun w => w + w) rL_bd
                (cEv (aN 4 chi5v)) (fun d w => tE_lam (aN 4 chi5v) w d) d).2 rL_bd.y1 rL_bd.y2) N)) +
            (edgeBot E (lamEnt 4 chi5v chi5_bd) rL_bd (2 * (2 * c + 1) + 1 + 1) +
              (intI _ ug rL_bd.y1 rL_bd.y2 + -dsum (fun d => intI _ (tRtU (a := aN 4 chi5v) E rL (fun w => w + w) rL_bd
                (cEv (aN 4 chi5v)) (fun d w => tE_lam (aN 4 chi5v) w d) d).2 rL_bd.y1 rL_bd.y2) N)))))
        ((R.ofQ (rtC (E.B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1)) +
            R.ofQ (rtC (E.B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1))) +
          (R.ofQ (rtC (E.B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1)) +
            R.ofQ (rtC (E.B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1)))) := by
  obtain ⟨ω, ug, hr⟩ := rt_arith 4 chi5v chi5_bd chi5_h0 chi5_hz chi5_hev chi5_gauss chi5_even chi5_cm chi5_one E
    rL_bd rL_x2_arith hc2 k N hN
  refine ⟨ω, ug, ?_⟩
  exact R.le_of_eqv_of_le (norm_respects (lam5_comb _ _ _ _ (lam5_zero_side hc1 E hh)))
    (R.le_trans (norm_add_le _ _) (R.add_le_add hr hr))

end Const

/-- **The explicit formula for `L(s, χ₅)` over all its zeros with `|Im s| ≤ 16.75`.** There is a boundary constant
`c` (the kernel index of the contour integrals; any `c ≥ 4·10⁶` with `c ≥ lamKu` will do) such that for every entire
weight `h` with `h(½ − w) = h(w)`, every `k` and every `N ≥ dμ(k)`:
`‖2πi Σ_{i<8} h(ρᵢ) − 2·(∫_{bottom} h Λ′/Λ + ∫ gRt − Σ_{d ≤ N} ∫ h·2χ₅Λ(d+1)(d+1)^{−2w} i dt)‖
≤ 4·C_k·|y₂ − y₁|`, where `ρ₀ … ρ₇` (`zsL5`) are all the zeros of `Λ(s, χ₅)` in the rectangle (`zsL5_all`). -/
theorem lam5_explicit : ∃ c : Nat, eLam ≤ c ∧ ∀ {h h' : Cx → Cx} (E : Ent h h') (_ : ∀ z, Eqv (h (hf + -z)) (h z))
    (k N : Nat) (_ : dμ (2 * (8 * 1 + 8)) (2 * 1 + 1) k ≤ N),
    ∃ ω, ∃ ug : UCI (gRt 4 h rL_bd rL_x2_arith) 9 ω,
      R.Le (norm (c2pi * sumW h zsL5 8 +
          -((edgeBot E (lamEnt 4 chi5v chi5_bd) rL_bd (2 * (2 * c + 1) + 1 + 1) +
              (intI _ ug rL_bd.y1 rL_bd.y2 + -dsum (fun d => intI _ (tRtU (a := aN 4 chi5v) E rL (fun w => w + w) rL_bd
                (cEv (aN 4 chi5v)) (fun d w => tE_lam (aN 4 chi5v) w d) d).2 rL_bd.y1 rL_bd.y2) N)) +
            (edgeBot E (lamEnt 4 chi5v chi5_bd) rL_bd (2 * (2 * c + 1) + 1 + 1) +
              (intI _ ug rL_bd.y1 rL_bd.y2 + -dsum (fun d => intI _ (tRtU (a := aN 4 chi5v) E rL (fun w => w + w) rL_bd
                (cEv (aN 4 chi5v)) (fun d w => tE_lam (aN 4 chi5v) w d) d).2 rL_bd.y1 rL_bd.y2) N)))))
        ((R.ofQ (rtC (E.B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1)) +
            R.ofQ (rtC (E.B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1))) +
          (R.ofQ (rtC (E.B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1)) +
            R.ofQ (rtC (E.B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1)))) :=
  ⟨eLam + lamKu 4 1 (cxM hf + (9 + 9)), Nat.le_add_right _ _, fun E hh k N hN =>
    lam5_explicitC (Nat.le_add_right _ _) E hh (Nat.le_add_left _ _) k N hN⟩

end Cx

end TDLean.Constructive
