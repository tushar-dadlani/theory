/-
  TDLean.Spectral.FourthZero

  ORACLE: spectral-theory/FourthZero.v

  WHAT THE ROCQ FILE PROVES. `chk315`: one `vm_compute` run of the `CheapSign` pipeline at
  `t = 63/2` (`ZetaEnclose.Izeta2` with `M = 70` terms and tail `1/3`, `ThetaEnclose.Itheta` with
  `400` terms, `ZSign.IZ`) returns an interval for Hardy's `Z(31.5)` with upper end `≤ −1/4`.
  `xir_315_pos : 0 < xir (63/2)` (by `CheapSign.xir_pos_cheap`, the tail bound by
  `ZetaEnclose.tail_le` with `r = 1/8`). `fourth_zero_exists`: some `26 < t < 63/2` has
  `XiC (½ + it) = 0` and the η collapse. `four_distinct_zeros_exist`: zeros of `XiC (½ + i·)` in
  `(10,16)`, `(16,22)`, `(22,26)`, `(26, 63/2)`.

  PORT. All four ported with their names, all confirmed.
  * `chk315`: the Rocq statement verbatim (`Qle_bool a b` is `decide (a ≤ b)`), kernel-checked by
    `decide +kernel`, chunked as in `MoreZeros`: the first 50 terms of `ISum2` at `t = 63/2` are
    `MoreZeros.sum63h_50` (the same sum; the `M = 50` certificate there stops at 50), and
    the two further 10-term blocks are `run315_60`, `run315_70` on explicit states; the θ
    enclosure with 400 terms is `theta315`. No `native_decide`.
  * `xir_315_pos`: the Rocq proof, through `CheapSign.xir_pos_cheap_r` (which packages
    `xir_pos_cheap` with `tail_le`), `r = 1/8`: `1 ≤ (1/8)²·71` and
    `(32·33/6)·(1/8)/71 = 22/71 ≤ 1/3`. The same sign is `MoreZeros.xir_63h_pos`, proved there by
    a different certificate (`M = 50`, `450` θ terms).
  * `fourth_zero_exists`, `four_distinct_zeros_exist`: same statements and proofs.

  BEYOND ROCQ. `fourth_zero_exists_zeta`: the same zero with `ξ(½ + it) = 0` and `ζ(½ + it) = 0`
  (`ζ = TDLean.Zeta.zetaCont`); numerically it is the zero `30.42…`, but neither file proves it
  is the only zero in the bracket. The Rocq comment "Z(31.5) in [−1.3404, −0.4887]" is commentary; the Lean check
  only uses the upper end `≤ −1/4`.

  FINDINGS. True as stated. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.MoreZeros
import TDLean.Spectral.ThirdZero

namespace TDLean.Spectral.FourthZero

open Complex
open TDLean.Spectral.IntervalArith
open TDLean.Spectral.ZetaEnclose (Izeta2 ISum2)
open TDLean.Spectral.ThetaEnclose (Itheta)
open TDLean.Spectral.ZSign (IZ)
open TDLean.Spectral.MoreZeros (St run eqO eqItv_sound eqO_sound chain Izeta2_of)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.CoherenceSingularity (crit xir)
open TDLean.Spectral.EtaZetaStripC (ceta_partial ccollapses)

set_option maxRecDepth 100000

/-! ## A. The certificate `chk315` -/

/-- The `θ` enclosure at `t = 63/2` with 400 terms (exact value of `Itheta 40 4 4 63/2 400`). -/
def TH315 : Itv :=
  ⟨(10124792934425 / 1099511627776 : ℚ), (10190648969947 / 1099511627776 : ℚ)⟩

/-- `ISum2` state at `t = 63/2`, `k = 60`. -/
def S315_60 : St :=
  (⟨(431188610183 / 1099511627776 : ℚ), (107797795829 / 274877906944 : ℚ)⟩,
  ⟨(52599376623 / 274877906944 : ℚ), (210400073585 / 1099511627776 : ℚ)⟩,
  ⟨(4758261984804733949 / 1152921504606846976 : ℚ),
    (1189565496759194773 / 288230376151711744 : ℚ)⟩,
  (⟨(-64235111227587567038686192554586941052611 /
      1393796574908163946345982392040522594123776 : ℚ),
    (-16058774837808908890308121601587016795655 /
      348449143727040986586495598010130648530944 : ℚ)⟩,
  ⟨(201350228175182722530988089852128942405261578107 /
      1701411834604692317316873037158841057280000000000 : ℚ),
    (201350244893241080153052980846408620881156491961 /
      1701411834604692317316873037158841057280000000000 : ℚ)⟩,
  ⟨(-6330684810416624545409849193935881414308084484177029 /
      27018419933522513998991943830082395989606400000000000 : ℚ),
    (-633068428081997659378477423614218608477667168213951 /
      2701841993352251399899194383008239598960640000000000 : ℚ)⟩,
  ⟨(-2350348494750845466310976264879974313697804583206183 /
      27018419933522513998991943830082395989606400000000000 : ℚ),
    (-235034803680283516497764709065371402875818798987027 /
      2701841993352251399899194383008239598960640000000000 : ℚ)⟩))

/-- `ISum2` state at `t = 63/2`, `k = 70`. -/
def S315_70 : St :=
  (⟨(423962751857 / 1099511627776 : ℚ), (105991461751 / 274877906944 : ℚ)⟩,
  ⟨(212774179377 / 1099511627776 : ℚ), (212777257955 / 1099511627776 : ℚ)⟩,
  ⟨(2465330168260504125 / 576460752303423488 : ℚ),
    (4930660338753053403 / 1152921504606846976 : ℚ)⟩,
  (⟨(-19116956204691047003477613197583110413167 /
      174224571863520493293247799005065324265472 : ℚ),
    (-152935636867002571854642062497387570053927 /
      1393796574908163946345982392040522594123776 : ℚ)⟩,
  ⟨(-146325639630099034362769810801477172523189248979 /
      3402823669209384634633746074317682114560000000000 : ℚ),
    (-585302449035293885247557558104949657619537646947 /
      13611294676837538538534984297270728458240000000000 : ℚ)⟩,
  ⟨(2547399034316945116810630150455918875783570371271763 /
      27018419933522513998991943830082395989606400000000000 : ℚ),
    (636849884012237284722896438200676246576597027948151 /
      6754604983380628499747985957520598997401600000000000 : ℚ)⟩,
  ⟨(-426044571572525179818249302913608872154843900230263 /
      1688651245845157124936996489380149749350400000000000 : ℚ),
    (-1704178142895772460466090542789357727052770966603819 /
      6754604983380628499747985957520598997401600000000000 : ℚ)⟩))

theorem theta315 : Itheta 40 4 4 (63 / 2) 400 = TH315 :=
  eqItv_sound (by decide +kernel)

theorem run315_60 : eqO (run (63 / 2) 50 10 (some MoreZeros.S63h_50)) S315_60 = true := by
  decide +kernel

theorem run315_70 : eqO (run (63 / 2) 60 10 (some S315_60)) S315_70 = true := by
  decide +kernel

theorem sum315_60 : ISum2 80 28 60 40 60 8 5 8 (63 / 2) 60 = some S315_60 :=
  chain MoreZeros.sum63h_50 run315_60 rfl

theorem sum315_70 : ISum2 80 28 60 40 60 8 5 8 (63 / 2) 70 = some S315_70 :=
  chain sum315_60 run315_70 rfl

/-- ORACLE: spectral-theory/FourthZero.v : chk315.
The `CheapSign` pipeline at `t = 63/2` (`M = 70`, tail `1/3`, θ with 400 terms) returns an
interval for `Z(31.5)` with upper end `≤ −1/4`. Kernel-checked (`decide +kernel`, chunked). -/
theorem chk315 :
    (match Izeta2 80 28 60 40 60 8 5 8 (63 / 2) 70 (1 / 3) with
      | some (zr, zi) =>
          match IZ 60 8 5 (Itheta 40 4 4 (63 / 2) 400) zr zi with
          | some i => decide (i.ihi ≤ -(1 / 4 : ℚ))
          | none => false
      | none => false) = true := by
  rw [Izeta2_of _ sum315_70, theta315]
  decide +kernel

/-- ORACLE: spectral-theory/FourthZero.v : xir_315_pos.
**`0 < Ξ(63/2)`**, from `chk315` via `CheapSign.xir_pos_cheap_r` (tail bound with `r = 1/8`). -/
theorem xir_315_pos : 0 < xir (63 / 2) := by
  have h := CheapSign.xir_pos_cheap_r 80 28 60 40 60 8 5 8 (63 / 2) 70 (1 / 3)
    40 4 4 400 (1 / 4) (1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    chk315
  simpa using h

/-! ## B. The fourth zero -/

/-- `Ξ(26) · Ξ(63/2) < 0`, kernel-checked. -/
theorem xir_26_315_opp : xir 26 * xir (63 / 2) < 0 :=
  mul_neg_of_neg_of_pos ThirdZeroT26.xir_26_neg xir_315_pos

/-- ORACLE: spectral-theory/FourthZero.v : fourth_zero_exists.
Some `26 < t < 63/2` has `XiC (½ + it) = 0` and the η collapse. Unconditional. -/
theorem fourth_zero_exists :
    ∃ t, (26 < t ∧ t < 63 / 2) ∧ XiC (crit t) = 0 ∧ ccollapses (ceta_partial (crit t)) := by
  obtain ⟨t, ht, hX, -, hc⟩ :=
    CritLineZeroCollapse.crit_sign_change_gives_zero_collapse 26 (63 / 2) (by norm_num)
      xir_26_315_opp
  exact ⟨t, ht, hX, hc⟩

/-- ORACLE: spectral-theory/FourthZero.v : four_distinct_zeros_exist.
Zeros of `XiC (½ + i·)` in `(10, 16)`, `(16, 22)`, `(22, 26)`, `(26, 63/2)`. -/
theorem four_distinct_zeros_exist :
    ∃ t1 t2 t3 t4, (10 < t1 ∧ t1 < 16) ∧ (16 < t2 ∧ t2 < 22) ∧ (22 < t3 ∧ t3 < 26)
      ∧ (26 < t4 ∧ t4 < 63 / 2)
      ∧ XiC (crit t1) = 0 ∧ XiC (crit t2) = 0 ∧ XiC (crit t3) = 0 ∧ XiC (crit t4) = 0 := by
  obtain ⟨t1, h1, X1, -⟩ := FirstZero.first_zero_exists
  obtain ⟨t2, h2, X2, -⟩ := SecondZero.second_zero_exists
  obtain ⟨t3, h3, X3, -⟩ := ThirdZero.third_zero_exists
  obtain ⟨t4, h4, X4, -⟩ := fourth_zero_exists
  exact ⟨t1, t2, t3, t4, h1, h2, h3, h4, X1, X2, X3, X4⟩

/-- Beyond Rocq. The fourth zero with `ξ(½ + it) = 0` and `ζ(½ + it) = 0`
(`ζ = TDLean.Zeta.zetaCont`). -/
theorem fourth_zero_exists_zeta :
    ∃ t, (26 < t ∧ t < 63 / 2) ∧ XiC (crit t) = 0 ∧ TDLean.FE.xi (1 / 2 + t * I) = 0 ∧
      TDLean.Zeta.zetaCont (1 / 2 + t * I) = 0 ∧ ccollapses (ceta_partial (crit t)) :=
  FirstZero.crit_zero_payload 26 (63 / 2) (by norm_num) xir_26_315_opp

end TDLean.Spectral.FourthZero
