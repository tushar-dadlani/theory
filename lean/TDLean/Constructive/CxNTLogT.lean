/-
  TDLean.Constructive.CxNTLogT -- **the `N(T)` error is `O(log T)`, explicitly**.

  * `Cx.log2_le_of_lt`, `Cx.log2_polyB`: `log₂ f(T) ≤ log₂ c + (log₂(T+2) + 1)·e` for `f ≤ c(T+2)^e`.
  * `Cx.pb_zLgArg`: the argument of `zLg 15 (zN02 S_T) c'` is polynomial in `T` (a `PolyB`), so
    `Cx.zLg_bound`: `zLg ≤ L₀ + L₁·log₂(T+2)` with `L₀, L₁` explicit.
  * `Cx.nErr_le`: the bound of `Cx.N_T_log` is at most `2(8A + 24 + R₂) + 1` with `A = (m+1)(zLg + 2)`
    (using `π/2 ≤ 2`).
  * **`Cx.N_T_logT`**: for every Nat `T ≥ 2Z₀ + 5`, at a height `T + y_C` (`|y_C| ≤ 1/4`), the zero count
    `n` of `ξ` satisfies `|2πn − 2(2Y log Y − 2Y − 2Y log π)| ≤ K₁ + K₂·log₂(T+2)`, with `K₁`, `K₂`
    explicit constants.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNTUncond
import TDLean.Constructive.CxZetaLowMu
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## `log₂` of polynomially bounded quantities -/

theorem log2_le_of_lt {a k : Nat} (h : a < 2 ^ (k + 1)) : Nat.log2 a ≤ k := by
  by_cases ha : a = 0
  · subst ha; exact Nat.le_of_lt_succ ((Nat.log2_lt (by decide : (1 : Nat) ≠ 0)).mpr (by
      show 1 < 2 ^ (k + 1); exact Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 1 k)))) |>
      Nat.le_trans (by show Nat.log2 0 ≤ Nat.log2 1; exact Nat.le_refl _)
  · exact Nat.le_of_lt_succ ((Nat.log2_lt ha).mpr h)

/-- **`log₂ f(T) ≤ log₂ c + (log₂(T+2) + 1)·e`** for `f(T) ≤ c(T+2)^e`. -/
theorem log2_polyB {f : Nat → Nat} (P : PolyB f) (T : Nat) :
    Nat.log2 (f T) ≤ Nat.log2 P.c + (Nat.log2 (T + 2) + 1) * P.e := by
  refine log2_le_of_lt ?_
  have h1 := P.le T
  have hc : P.c < 2 ^ (Nat.log2 P.c + 1) := Nat.lt_log2_self
  have hx : T + 2 ≤ 2 ^ (Nat.log2 (T + 2) + 1) := Nat.le_of_lt Nat.lt_log2_self
  have hX : 1 ≤ (T + 2) ^ P.e := Nat.pow_pos (Nat.succ_pos _)
  have h2 : P.c * (T + 2) ^ P.e < 2 ^ (Nat.log2 P.c + 1) * (T + 2) ^ P.e := Nat.mul_lt_mul_of_pos_right hc hX
  have h3 : (T + 2) ^ P.e ≤ 2 ^ ((Nat.log2 (T + 2) + 1) * P.e) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hx _
  have h4 : 2 ^ (Nat.log2 P.c + 1) * (T + 2) ^ P.e ≤ 2 ^ (Nat.log2 P.c + (Nat.log2 (T + 2) + 1) * P.e + 1) := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ h3) (Nat.le_of_eq ?_)
    rw [← Nat.pow_add]; congr 1; omega
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h4)

/-! ## The argument of `zLg` is polynomial in `T` -/

/-- The piece constant `c'(T)`, generic in `z` (standing for `z_K`) and the additive constant `Z`. -/
abbrev cTg (z Z T : Nat) : Nat := (T + 6 + 1) * ((bpA_polyB z).c * (T + 8) ^ (bpA_polyB z).e) - 1 + Z

/-- The argument of `zLg 15 (zN02 S_T) c'`. -/
abbrev zLgArg (z Z T : Nat) : Nat := zAc 15 (zBS (zN02 (ntK T))) * (2 * zDc (cTg z Z T) + 1 + 1)

def pb_ntK : PolyB ntK := (PolyB.lin.add (PolyB.const ntm)).mono fun S => Nat.le_of_eq (by unfold ntK; omega)

def pb_ST : PolyB (fun T => ntK T + ntK T + 1) := (pb_ntK.add pb_ntK).add (PolyB.const 1)

def pb_zN02 : PolyB (fun T => zN02 (ntK T)) :=
  (((((PolyB.const 2).mul ((PolyB.const 1).add ((PolyB.const (Cbd 1 + 2)).mul (pb_ST.add (PolyB.const 1))))).mul
    (PolyB.const (3 + 1))).add (PolyB.const 1)).pow (3 + 1)).add pb_ST |>.mono fun _ => Nat.le_refl _

def pb_cT (z Z : Nat) : PolyB (cTg z Z) :=
  ((((PolyB.lin.add (PolyB.const 5)).mul ((PolyB.const (bpA_polyB z).c).mul ((PolyB.lin.add (PolyB.const 6)).pow
    (bpA_polyB z).e))).add (PolyB.const Z))).mono fun T => by
      show (T + 6 + 1) * ((bpA_polyB z).c * (T + 8) ^ (bpA_polyB z).e) - 1 + Z ≤
        (T + 2 + 5) * ((bpA_polyB z).c * (T + 2 + 6) ^ (bpA_polyB z).e) + Z
      rw [show T + 2 + 5 = T + 6 + 1 by omega, show T + 2 + 6 = T + 8 by omega]
      exact Nat.add_le_add_right (Nat.sub_le _ _) _

def pb_zBS : PolyB (fun T => zBS (zN02 (ntK T))) :=
  (((PolyB.const 2).mul (pb_zN02.add (PolyB.const 1))).add ((PolyB.const 4).mul (pb_zN02.add (PolyB.const 2)))).add
    (PolyB.const 1) |>.mono fun _ => Nat.le_refl _

def pb_zDc (z Z : Nat) : PolyB (fun T => 2 * zDc (cTg z Z T) + 1 + 1) :=
  (((PolyB.const 2).mul ((PolyB.const 2).mul ((PolyB.const (0 + 1)).mul ((PolyB.const 2).mul
    ((((PolyB.const 2).mul (pb_cT z Z)).add (PolyB.const 1)).add (PolyB.const 1)))))).add (PolyB.const 1)).add (PolyB.const 1)
    |>.mono fun _ => Nat.le_refl _

/-- **The argument of `zLg` is polynomial in `T`.** -/
def pb_zLgArg (z Z : Nat) : PolyB (zLgArg z Z) :=
  ((((PolyB.const 2).mul pb_zBS).mul (PolyB.const (2 * (2 * 15 + 1 + 1)))).mul (PolyB.const 16)).mul (pb_zDc z Z)
    |>.mono fun _ => Nat.le_refl _

/-- **`zLg = O(log T)`.** -/
theorem zLg_bound (z Z T : Nat) : zLg 15 (zN02 (ntK T)) (cTg z Z T) ≤
    Nat.log2 (pb_zLgArg z Z).c + (Nat.log2 (T + 2) + 1) * (pb_zLgArg z Z).e :=
  log2_polyB (pb_zLgArg z Z) T

/-! ## The error bound without `π` -/

/-- `Cx.nErr` with `π/2 + π/2` replaced by `p`. -/
abbrev nErrP (A R2 : Nat) (p : R) : R :=
  ((((((((((R.ofQ (mq A) * p +
              R.ofQ (mq A) * p) + p) +
                p) + p) +
              (R.ofQ (mq 3) * p + R.ofQ (mq R2))))) +
            ((((((R.ofQ (mq A) * p +
              R.ofQ (mq A) * p) + p) +
                p) + p) +
              (R.ofQ (mq 3) * p + R.ofQ (mq R2)))))) + (R.ofQ (invSucc 15) + R.ofQ (invSucc 15)))

theorem nErr_eq (m ST c' : Nat) :
    nErr m ST c' = nErrP ((m + 1) * (zLg 15 (zN02 ST) c' + 2)) ((rhoK 1 * 2 + 2) + (rhoK 1 * 2 + 2)) (R.piHalf + R.piHalf) := rfl

theorem pi2_le4 : R.Le (R.piHalf + R.piHalf) (R.ofQ 4) :=
  R.le_trans (R.add_le_add R.piHalf_le_two R.piHalf_le_two) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 2) (.const 2))
    (e2 := .const 4) fun _ => by show Q.Eqv (2 + 2) 4; decide))

/-- **The error bound is at most `2(8A + 24 + R₂) + 1`.** -/
theorem nErrP_le (A R2 : Nat) {p : R} (hp : R.Le p (R.ofQ 4)) :
    R.Le (nErrP A R2 p) (R.ofQ (mq (2 * (8 * A + 24 + R2) + 1))) := by
  have mX := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg A)) hp
  have m3 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 3)) hp
  have hH := R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add mX mX) hp) hp) hp)
    (R.add_le_add m3 (R.le_refl (R.ofQ (mq R2))))
  refine R.le_trans (R.add_le_add (R.add_le_add hH hH) (R.le_refl _)) (R.le_trans (y := R.ofQ (mq (2 * (8 * A + 24 + R2)) + (invSucc 15 + invSucc 15)))
    (R.le_of_eqv ?_) (R.ofQ_le ?_))
  · exact RE.eqv [] (e1 := .add (.add
        (.add (.add (.add (.add (.add (.mul (.const (mq A)) (.const 4)) (.mul (.const (mq A)) (.const 4))) (.const 4)) (.const 4)) (.const 4))
          (.add (.mul (.const (mq 3)) (.const 4)) (.const (mq R2))))
        (.add (.add (.add (.add (.add (.mul (.const (mq A)) (.const 4)) (.mul (.const (mq A)) (.const 4))) (.const 4)) (.const 4)) (.const 4))
          (.add (.mul (.const (mq 3)) (.const 4)) (.const (mq R2)))))
        (.add (.const (invSucc 15)) (.const (invSucc 15))))
      (e2 := .const (mq (2 * (8 * A + 24 + R2)) + (invSucc 15 + invSucc 15))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
          show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; push_cast; iring
  · unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast; omega

theorem arith_logT {M L lc e lt R2 : Nat} (hz : L ≤ lc + (lt + 1) * e) :
    2 * (8 * (M * (L + 2)) + 24 + R2) + 1 ≤ (16 * M * (lc + e + 2) + 48 + 2 * R2 + 1) + 16 * M * e * lt := by
  have h1' : M * (L + 2) ≤ M * (lc + (lt + 1) * e + 2) := Nat.mul_le_mul_left _ (by omega)
  have e1 : M * (lc + (lt + 1) * e + 2) = M * (lc + e + 2) + M * e * lt := by iring
  have e2 : 16 * M * (lc + e + 2) = 16 * (M * (lc + e + 2)) := by iring
  have e3 : 16 * M * e * lt = 16 * (M * e * lt) := by iring
  rw [e2, e3]; omega

/-- **`N(T)` with an explicit `O(log T)` error.** For every Nat `T ≥ 2Z₀ + 5`, at a height `T + y_C`
  (`|y_C| ≤ 1/4`), the zero count `n` of `ξ` satisfies `|2πn − 2·Mn2| ≤ K₁ + K₂·log₂(T+2)` with
  `K₂ = 16(m+1)e`, `K₁ = 16(m+1)(log₂ c + e + 2) + 48 + 2R₂ + 1` (`c, e` from `Cx.pb_zLgArg`). -/
theorem N_T_logT (T : Nat) (hT : 2 * Z0 + 5 ≤ T) :
    ∃ iy, iy ≤ zKc T ∧ ∃ (h1 : Q.Lt (invSucc 1 + -tp (ntm + 1)) (tp (ntm + 1))) (h2 : Q.Lt (-nyT T iy) (nyT T iy))
      (hM : (nRect (tp (ntm + 1)) (nyT T iy) h1 h2).Bd (ntK T)) (hY : Q.Le (invSucc 0) (nyT T iy)),
      ∃ n : Int, Eqv (xiCount hM (xiC (ntK T + ntK T) (ntK T) (cTg (zK 7) (zK 7) T))) (c2pi * ofR (R.ofQ (ofInt n))) ∧
        R.Le (R.abs ((R.ofQ 2 * R.pi) * R.ofQ (ofInt n) + -(Mn2 (nRect (tp (ntm + 1)) (nyT T iy) h1 h2) hY +
          Mn2 (nRect (tp (ntm + 1)) (nyT T iy) h1 h2) hY)))
          (R.ofQ (mq ((16 * (ntm + 1) * (Nat.log2 (pb_zLgArg (zK 7) (zK 7)).c + (pb_zLgArg (zK 7) (zK 7)).e + 2) + 48 +
            2 * ((rhoK 1 * 2 + 2) + (rhoK 1 * 2 + 2)) + 1) +
            16 * (ntm + 1) * (pb_zLgArg (zK 7) (zK 7)).e * Nat.log2 (T + 2)))) := by
  obtain ⟨iy, hiy, h1, h2, hM, hY, n, hn, hb⟩ := N_T_uncond T hT
  clear hT
  refine ⟨iy, hiy, h1, h2, hM, hY, n, hn, R.le_trans hb (R.le_trans (nErrP_le _ _ pi2_le4) (mq_cast_le ?_))⟩
  exact arith_logT (zLg_bound (zK 7) (zK 7) T)

end Cx

end TDLean.Constructive
