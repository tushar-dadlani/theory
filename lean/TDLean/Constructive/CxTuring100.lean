/-
  TDLean.Constructive.CxTuring100 -- **Turing's method, computed: at most `58` zeros of `ξ` with `|t| ≤ 100`**
  (W698).

  `turing_certify_wideF` (W694) on `rT100 = [−95/2, 48] × [50, 100]` (`w = s/2`, sides at `s`-heights `100` and
  `200`), with every hypothesis discharged by the computations of W691–W697:
  * the boundary of the rectangle and of the box below it by `xi_low_wide` from `Re ζ ≥ ½` on the segments
    (`zre50`, `zre100`), the near sides `|∫| ≤ 0.39`, `0.7` (`side100`, `side200`), the far sides `≤ 0.41`, `0.53`
    (`far100`, `far200`);
  * the fifty zeros with `100 < t < 200` (`zsT`, `h0sT`, `hapT`) and `Σ (100 − Im z) ≥ 1202.5` (`sumHT_lo`);
  * `∫_{50}^{100} Θ ≤ 8302` (`theta100`);
  * the winding number `∮ ξ'/ξ ∈ 2πi ℕ` (`hnz_of`: `wind_nonneg` at a larger kernel index, then `windI_mod`);
  * the closing inequality `crit_close`: with `π/2 ≤ 1.5707963268`, `π ≥ 3.1415926534`, the left side is below
    `59·50π` (the true value is `58.0·50π`, the certified bound about `58.6·50π`).
  Hence the zero count of `ξ` on `[−95/2, 48] × [−50, 50]`, i.e. the nontrivial zeros of `ζ` with `|t| ≤ 100`, is `2πi·N` with
  `N ≤ 58` (`turing_100`): the first computed instance of Turing's method in the library. The twenty-nine zeros on the
  line below `t = 100` and their conjugates (W583) are `58`, so the bound is sharp; the two are not combined here.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTheta100
import TDLean.Constructive.CxZeroT100
import TDLean.Constructive.CxFar100
import TDLean.Constructive.CxFar200

namespace TDLean.Constructive

open Q

namespace Cx

set_option linter.style.longLine false
set_option maxRecDepth 20000

/-- **The winding hypothesis `hnz` of Turing's criterion**: `∮ ξ'/ξ = 2πi·n`, `n : Nat`, at the kernel index the
  criterion uses (`wind_nonneg` at a larger index, then `windI_mod`). -/
theorem hnz_of {r : Rct} {M c : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hlow : BdLowF r Xi c) {x0 y0 : Q} {Kq B0 : Nat}
    (hxq : Q.Le (Q.abs x0) (mq B0)) (hyq : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 7))) :
    ∃ nt : Nat, Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nt))) := by
  have hin4 : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 3)) := fun z hz =>
    R.le_trans (hin z hz) (R.ofQ_le (Q.mul_le_mul_left' (Q.le_trans (by decide) (mqw_mono (Nat.zero_le _)))
      (by unfold Q.Le invSucc; decide)))
  obtain ⟨n, hn⟩ := wind_nonneg (xiHolo hM) (xiHolo (bigSq_bd hxq hyq (4 * pw32 0 Kq - 1))) (hin_lift hin4 0)
    (hsub_sq x0 y0 0 Kq) (E' := 2 * (2 * (2 * c + 1) + 1) + 1) (Nat.le_refl _) hM hM1 hlow
  exact ⟨n, eqv_trans (windI_mod (xiHolo hM) (E1 := 2 * (2 * c + 1) + 1) (E2 := 2 * (2 * (2 * c + 1) + 1) + 1)
    (Nat.le_refl _) (by omega) hM hlow) hn⟩

/-- `rT100` lies in the disc `‖z − (¼ + 75i)‖ ≤ 582/8`. -/
theorem hinT : ∀ z, rT100.In z → R.Le (norm (z + -ctr (invSucc 3) 75)) (R.ofQ (mq (581 + 1) * invSucc 7)) := fun z hz =>
  R.le_trans (R.add_le_add (abs_le_half_width (c := invSucc 3) (e := ⟨191, 4, by decide⟩)
    (R.le_trans (R.ofQ_le (by decide)) hz.1.1) (R.le_trans hz.1.2 (R.ofQ_le (by decide))))
    (abs_le_half_width (c := 75) (e := 25) (R.le_trans (R.ofQ_le (by decide)) hz.2.1) (R.le_trans hz.2.2 (R.ofQ_le (by decide)))))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))

theorem hcT : R.Le (norm (ctr (invSucc 3) rT100.y2)) (R.ofQ (mq 101)) :=
  R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.le_of_eqv (R.abs_ofQ_eqv _)))
    (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by decide)))

/-- **The closing inequality of Turing's criterion, in its own shape**, from bounds on its atoms: the integral `I`,
  `π/2 ≤ PH`, `π ≥ P`, the zero sum `S`, the tiny `X = 2·2/(2ⁿ − 1)` and the two absolute values. -/
def crit_close {s1 s2 s3 s4 y xq u : Q} {D X α β I PH P S : R} (hD : R.Eqv D (R.ofQ (mq 50))) (hX0 : R.Le (R.ofQ 0) X)
    (hX : R.Le X (R.ofQ xq)) (hα : R.Eqv α (R.ofQ 0)) (hβ : R.Eqv β (R.ofQ (mq 50))) (hy : Q.Eqv y (mq 50))
    (hI : R.Le I (R.ofQ 8302)) (hPH : R.Le PH (R.ofQ qpiU)) (hP : R.Le (R.ofQ (qpiL + qpiL)) P)
    (hS : R.Le (R.ofQ ⟨2405, 2, by decide⟩) S)
    (hu : Q.Le ((s1 + s2 + (s1 + s2) + (s3 + s4 + (s3 + s4)) + mq 50 * (xq + xq) + mq 200 * xq + (8302 + 8302) +
        mq 50 * (qpiU + qpiU) + -(2 * (qpiL + qpiL) * ⟨2405, 2, by decide⟩)) + invSucc 0) u)
    (hv : Q.Le u (ofInt (58 + 1) * (mq 50 * (qpiL + qpiL)))) :
    R.Lt (R.ofQ s1 + R.ofQ s2 + (R.ofQ s1 + R.ofQ s2) + (R.ofQ s3 + R.ofQ s4 + (R.ofQ s3 + R.ofQ s4)) + D * (X + X) +
        (α * X + β * X + X * R.ofQ y + (α * X + β * X + X * R.ofQ y)) + (I + I) + D * (PH + PH) + -(R.ofQ 2 * P * S))
      (R.ofQ (ofInt (58 + 1)) * (D * P)) := by
  have h50 : R.Le (R.ofQ 0) (R.ofQ (mq 50)) := R.ofQ_le (by decide)
  have hπ0 : R.Le (R.ofQ 0) P := R.le_trans (R.ofQ_le (by decide)) hP
  have hS0 : R.Le (R.ofQ 0) S := R.le_trans (R.ofQ_le (by decide)) hS
  have tS : R.Le (R.ofQ s1 + R.ofQ s2 + (R.ofQ s1 + R.ofQ s2) + (R.ofQ s3 + R.ofQ s4 + (R.ofQ s3 + R.ofQ s4)))
      (R.ofQ (s1 + s2 + (s1 + s2) + (s3 + s4 + (s3 + s4)))) :=
    R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.add (.const s1) (.const s2)) (.add (.const s1) (.const s2)))
      (.add (.add (.const s3) (.const s4)) (.add (.const s3) (.const s4))))
      (e2 := .const (s1 + s2 + (s1 + s2) + (s3 + s4 + (s3 + s4)))) fun _ => by simp only [RE.ev]; exact Q.eqv_refl _)
  have tDX : R.Le (D * (X + X)) (R.ofQ (mq 50 * (xq + xq))) :=
    R.le_trans (R.le_of_eqv (R.mul_respects hD (R.eqv_refl _))) (R.le_trans (R.mul_le_mul_left' h50 (R.add_le_add hX hX))
      (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm R.ofQ_add)) (ofQ_mulE _ _))))
  have tC : R.Le (α * X + β * X + X * R.ofQ y + (α * X + β * X + X * R.ofQ y)) (R.ofQ (mq 200 * xq)) := by
    have e : R.Eqv (α * X + β * X + X * R.ofQ y + (α * X + β * X + X * R.ofQ y)) (R.ofQ (mq 200) * X) := by
      refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.mul_respects hα (R.eqv_refl _))
        (R.mul_respects hβ (R.eqv_refl _))) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv hy))) (R.add_respects (R.add_respects
        (R.mul_respects hα (R.eqv_refl _)) (R.mul_respects hβ (R.eqv_refl _))) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv hy)))) ?_
      exact RE.eqv [X] (e1 := .add (.add (.add (.mul (.const 0) (.var 0)) (.mul (.const (mq 50)) (.var 0))) (.mul (.var 0) (.const (mq 50))))
        (.add (.add (.mul (.const 0) (.var 0)) (.mul (.const (mq 50)) (.var 0))) (.mul (.var 0) (.const (mq 50)))))
        (e2 := .mul (.const (mq 200)) (.var 0)) fun v => by qringc
    exact R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) hX) (R.le_of_eqv (ofQ_mulE _ _)))
  have tI : R.Le (I + I) (R.ofQ (8302 + 8302)) := R.le_trans (R.add_le_add hI hI) (R.le_of_eqv (R.eqv_symm R.ofQ_add))
  have tE : R.Le (D * (PH + PH)) (R.ofQ (mq 50 * (qpiU + qpiU))) :=
    R.le_trans (R.le_of_eqv (R.mul_respects hD (R.eqv_refl _))) (R.le_trans (R.mul_le_mul_left' h50 (R.add_le_add hPH hPH))
      (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm R.ofQ_add)) (ofQ_mulE _ _))))
  have tF : R.Le (-(R.ofQ 2 * P * S)) (R.ofQ (-(2 * (qpiL + qpiL) * ⟨2405, 2, by decide⟩))) := by
    have m : R.Le (R.ofQ 2 * R.ofQ (qpiL + qpiL) * R.ofQ ⟨2405, 2, by decide⟩) (R.ofQ 2 * P * S) :=
      rmul_le2 (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide : Q.Le 0 2)) hP) hS
        (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide : Q.Le 0 2)) hπ0) (R.ofQ_le (by decide : Q.Le 0 ⟨2405, 2, by decide⟩))
    exact R.le_trans (R.neg_le_neg m) (R.le_of_eqv (R.eqv_trans (R.neg_respects (R.eqv_trans
      (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _)) (ofQ_mulE _ _))) (negq _)))
  have hL := R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add tS tDX) tC) tI) tE) tF
  have E : R.Eqv (R.ofQ (s1 + s2 + (s1 + s2) + (s3 + s4 + (s3 + s4))) + R.ofQ (mq 50 * (xq + xq)) + R.ofQ (mq 200 * xq) + R.ofQ (8302 + 8302) + R.ofQ (mq 50 * (qpiU + qpiU)) + R.ofQ (-(2 * (qpiL + qpiL) * ⟨2405, 2, by decide⟩)))
      (R.ofQ ((s1 + s2 + (s1 + s2) + (s3 + s4 + (s3 + s4))) + (mq 50 * (xq + xq)) + (mq 200 * xq) + (8302 + 8302) + (mq 50 * (qpiU + qpiU)) + (-(2 * (qpiL + qpiL) * ⟨2405, 2, by decide⟩)))) :=
    R.eqv_trans (R.add_respects (R.eqv_trans (R.add_respects (R.eqv_trans (R.add_respects (R.eqv_trans
    (R.add_respects (R.eqv_symm (ofQ_add' _ _)) (R.eqv_refl _)) (R.eqv_symm (ofQ_add' _ _))) (R.eqv_refl _))
    (R.eqv_symm (ofQ_add' _ _))) (R.eqv_refl _)) (R.eqv_symm (ofQ_add' _ _))) (R.eqv_refl _)) (R.eqv_symm (ofQ_add' _ _))
  refine R.lt_of_le_q (d := 0) (R.le_trans hL (R.le_of_eqv E)) hu ?_
  refine R.le_trans (R.ofQ_le hv) (R.le_trans (R.le_of_eqv (ofQ_mulE' _ _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) ?_))
  exact R.le_trans (R.le_of_eqv (ofQ_mulE' _ _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) hP)
    (R.le_of_eqv (R.mul_respects (R.eqv_symm hD) (R.eqv_refl _))))

/-- **Turing's method at heights `100` and `200`**: the zero count of `ξ` on `[−95/2, 48] × [−50, 50]` is at most
  `58`. -/
theorem turing_100 : ∃ N : Int, Eqv (xiCount (rLow_bd rT100_bd (by decide : Q.Lt 0 rT100.y1))
    (cXW 0 (4 ^ 48 - 1) (GLA (100 + 100)) 3)) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ 58 := by
  obtain ⟨⟨γ0, h0a, h0b, h0c⟩, ⟨γ1, h1a, h1b, h1c⟩, ⟨γ2, h2a, h2b, h2c⟩, ⟨γ3, h3a, h3b, h3c⟩, ⟨γ4, h4a, h4b, h4c⟩, ⟨γ5, h5a, h5b, h5c⟩, ⟨γ6, h6a, h6b, h6c⟩, ⟨γ7, h7a, h7b, h7c⟩, ⟨γ8, h8a, h8b, h8c⟩, ⟨γ9, h9a, h9b, h9c⟩, ⟨γ10, h10a, h10b, h10c⟩, ⟨γ11, h11a, h11b, h11c⟩, ⟨γ12, h12a, h12b, h12c⟩, ⟨γ13, h13a, h13b, h13c⟩, ⟨γ14, h14a, h14b, h14c⟩, ⟨γ15, h15a, h15b, h15c⟩, ⟨γ16, h16a, h16b, h16c⟩, ⟨γ17, h17a, h17b, h17c⟩, ⟨γ18, h18a, h18b, h18c⟩, ⟨γ19, h19a, h19b, h19c⟩, ⟨γ20, h20a, h20b, h20c⟩, ⟨γ21, h21a, h21b, h21c⟩, ⟨γ22, h22a, h22b, h22c⟩, ⟨γ23, h23a, h23b, h23c⟩, ⟨γ24, h24a, h24b, h24c⟩, ⟨γ25, h25a, h25b, h25c⟩, ⟨γ26, h26a, h26b, h26c⟩, ⟨γ27, h27a, h27b, h27c⟩, ⟨γ28, h28a, h28b, h28c⟩, ⟨γ29, h29a, h29b, h29c⟩, ⟨γ30, h30a, h30b, h30c⟩, ⟨γ31, h31a, h31b, h31c⟩, ⟨γ32, h32a, h32b, h32c⟩, ⟨γ33, h33a, h33b, h33c⟩, ⟨γ34, h34a, h34b, h34c⟩, ⟨γ35, h35a, h35b, h35c⟩, ⟨γ36, h36a, h36b, h36c⟩, ⟨γ37, h37a, h37b, h37c⟩, ⟨γ38, h38a, h38b, h38c⟩, ⟨γ39, h39a, h39b, h39c⟩, ⟨γ40, h40a, h40b, h40c⟩, ⟨γ41, h41a, h41b, h41c⟩, ⟨γ42, h42a, h42b, h42c⟩, ⟨γ43, h43a, h43b, h43c⟩, ⟨γ44, h44a, h44b, h44c⟩, ⟨γ45, h45a, h45b, h45c⟩, ⟨γ46, h46a, h46b, h46c⟩, ⟨γ47, h47a, h47b, h47c⟩, ⟨γ48, h48a, h48b, h48c⟩, ⟨γ49, h49a, h49b, h49c⟩⟩ := zeros_new_200
  let Ls : ∀ i, i < 50 → LZ (azT i) (bzT i) := fun i hi => match i, hi with
    | 0, _ => ⟨γ0, h0a, h0b, h0c⟩
    | 1, _ => ⟨γ1, h1a, h1b, h1c⟩
    | 2, _ => ⟨γ2, h2a, h2b, h2c⟩
    | 3, _ => ⟨γ3, h3a, h3b, h3c⟩
    | 4, _ => ⟨γ4, h4a, h4b, h4c⟩
    | 5, _ => ⟨γ5, h5a, h5b, h5c⟩
    | 6, _ => ⟨γ6, h6a, h6b, h6c⟩
    | 7, _ => ⟨γ7, h7a, h7b, h7c⟩
    | 8, _ => ⟨γ8, h8a, h8b, h8c⟩
    | 9, _ => ⟨γ9, h9a, h9b, h9c⟩
    | 10, _ => ⟨γ10, h10a, h10b, h10c⟩
    | 11, _ => ⟨γ11, h11a, h11b, h11c⟩
    | 12, _ => ⟨γ12, h12a, h12b, h12c⟩
    | 13, _ => ⟨γ13, h13a, h13b, h13c⟩
    | 14, _ => ⟨γ14, h14a, h14b, h14c⟩
    | 15, _ => ⟨γ15, h15a, h15b, h15c⟩
    | 16, _ => ⟨γ16, h16a, h16b, h16c⟩
    | 17, _ => ⟨γ17, h17a, h17b, h17c⟩
    | 18, _ => ⟨γ18, h18a, h18b, h18c⟩
    | 19, _ => ⟨γ19, h19a, h19b, h19c⟩
    | 20, _ => ⟨γ20, h20a, h20b, h20c⟩
    | 21, _ => ⟨γ21, h21a, h21b, h21c⟩
    | 22, _ => ⟨γ22, h22a, h22b, h22c⟩
    | 23, _ => ⟨γ23, h23a, h23b, h23c⟩
    | 24, _ => ⟨γ24, h24a, h24b, h24c⟩
    | 25, _ => ⟨γ25, h25a, h25b, h25c⟩
    | 26, _ => ⟨γ26, h26a, h26b, h26c⟩
    | 27, _ => ⟨γ27, h27a, h27b, h27c⟩
    | 28, _ => ⟨γ28, h28a, h28b, h28c⟩
    | 29, _ => ⟨γ29, h29a, h29b, h29c⟩
    | 30, _ => ⟨γ30, h30a, h30b, h30c⟩
    | 31, _ => ⟨γ31, h31a, h31b, h31c⟩
    | 32, _ => ⟨γ32, h32a, h32b, h32c⟩
    | 33, _ => ⟨γ33, h33a, h33b, h33c⟩
    | 34, _ => ⟨γ34, h34a, h34b, h34c⟩
    | 35, _ => ⟨γ35, h35a, h35b, h35c⟩
    | 36, _ => ⟨γ36, h36a, h36b, h36c⟩
    | 37, _ => ⟨γ37, h37a, h37b, h37c⟩
    | 38, _ => ⟨γ38, h38a, h38b, h38c⟩
    | 39, _ => ⟨γ39, h39a, h39b, h39c⟩
    | 40, _ => ⟨γ40, h40a, h40b, h40c⟩
    | 41, _ => ⟨γ41, h41a, h41b, h41c⟩
    | 42, _ => ⟨γ42, h42a, h42b, h42c⟩
    | 43, _ => ⟨γ43, h43a, h43b, h43c⟩
    | 44, _ => ⟨γ44, h44a, h44b, h44c⟩
    | 45, _ => ⟨γ45, h45a, h45b, h45c⟩
    | 46, _ => ⟨γ46, h46a, h46b, h46c⟩
    | 47, _ => ⟨γ47, h47a, h47b, h47c⟩
    | 48, _ => ⟨γ48, h48a, h48b, h48c⟩
    | 49, _ => ⟨γ49, h49a, h49b, h49c⟩
    | k + 50, h => absurd h (by omega)
  have hlow := (xi_low_wide rT100_bd (by decide) (by decide) (by decide) (N := 48) (by decide) (by decide)
    (k := 0) (by decide) (by decide) (e := 3) (Nat.le_refl _) zre50 zre100).1
  obtain ⟨nt, hnz⟩ := hnz_of rT100_bd (by decide) hlow (B0 := 75) (by decide) (by decide) hinT
  refine turing_certify_wideF hh1_100 hhH_100 (zseg_low_of hh1_100 hhH_100 zseg100) side100
    hh1_200 hhH_200 (zseg_low_of hh1_200 hhH_200 zseg200) side200
    rT100_bd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (k := 0) (by decide) (by decide) (Nx := 48) (e := 3) (by decide) (by decide) (by decide) (Nat.le_refl _) zre50 zre100
    (by decide) (by decide) (by decide) (n := 94) (by decide) (by decide) (Ba := 1) (Bb := 100) (by decide) (by decide) hcT
    (K := 48) (by decide) (by decide) (kG := 0) (eG := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Bb2 := 96) (by decide) (by decide) (far100 (by decide) (by decide)) (far200 (by decide) (by decide))
    (by decide) (by decide) (B0 := 75) (by decide) (by decide) hinT 50 (bigSq_bd (B0 := 75) (by decide) (by decide) _)
    (zsT Ls) (h0sT Ls) (A := 3) (hapT Ls) hnz 58 ?_
  refine crit_close (u := ofInt (58 + 1) * (mq 50 * (qpiL + qpiL)))
    (RE.eqv [] (e1 := .add (.const rT100.y2) (.neg (.const rT100.y1))) (e2 := .const (mq 50)) fun _ => by
      simp only [RE.ev]; decide)
    (R.mul_nonneg (R.ofQ_le (by decide)) (R.ofQ_le (Q.mul_nonneg (by decide) (invSucc_nonneg _))))
    (R.le_of_eqv (ofQ_mulE _ _)) (abs_self_sub rT100.y2)
    (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const rT100.y1) (.neg (.const rT100.y2))) (e2 := .const (-mq 50))
      fun _ => by simp only [RE.ev]; decide)) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide))))
    (by decide) (theta100 rT100_bd (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl)
    piHalf_le_cert pi_ge_cert (sumHT_lo Ls) (by decide +kernel) (Q.le_refl _)

end Cx

end TDLean.Constructive
