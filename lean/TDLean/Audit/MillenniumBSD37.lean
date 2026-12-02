/-
  TDLean.Audit.MillenniumBSD37 -- axiom guards for **the `L`-function of Iskra's `E_n`, `n = ∏ ps`**
  (distinct primes `≡ 3 mod 8`), choice-free:
  * `Constructive/CxBSDkFour`: the Jacobi symbol `χ_n = legK ps`; CRT for a coprime pair; the mod-`n`
    transform `rhatK` and the scaling invariance `scaleK` (inputs of `LatGN_transform`), by induction;
  * `Millennium/BSDkCoeff`: `aₘ(W_n) = χ_n(m) aₘ(W32)` (`aN_Wk`, `cK_eq_aN`), `Λ_n` given `ThetaFEK`;
  * `Millennium/BSDkTheta`: the theta transformation `ThetaFEK_holds`, `L_Wk_cf` unconditionally;
  * `Millennium/BSDkBirch`: the twist identity `gaussK`, Birch's formula `birchK`,
    `S_n ≠ 0 → Apart0 (Λ_n(1))` (`LamK_one_apart`).
-/
import TDLean.Millennium.BSDkBirch

/-- info: 'TDLean.Constructive.Cx.legK_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.legK_mul

/-- info: 'TDLean.Constructive.Cx.legK_sq_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.legK_sq_mul

/-- info: 'TDLean.Constructive.Cx.bezK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bezK

/-- info: 'TDLean.Constructive.Cx.crt_prodK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.crt_prodK

/-- info: 'TDLean.Constructive.Cx.rhatK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhatK

/-- info: 'TDLean.Constructive.Cx.scaleK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.scaleK

/-- info: 'TDLean.Millennium.BSD.CF.legK_recip1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.legK_recip1

/-- info: 'TDLean.Millennium.BSD.CF.ap_Wk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.ap_Wk

/-- info: 'TDLean.Millennium.BSD.CF.apk_Wk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.apk_Wk

/-- info: 'TDLean.Millennium.BSD.CF.aN_Wk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aN_Wk

/-- info: 'TDLean.Millennium.BSD.CF.cK_eq_aN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.cK_eq_aN

/-- info: 'TDLean.Millennium.BSD.MCx.cK_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cK_bd

/-- info: 'TDLean.Millennium.BSD.MCx.L_Wk_cf_of_theta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_Wk_cf_of_theta

/-- info: 'TDLean.Millennium.BSD.MCx.LatK_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LatK_transform

/-- info: 'TDLean.Millennium.BSD.MCx.chiMul2K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chiMul2K

/-- info: 'TDLean.Millennium.BSD.MCx.cK_eq_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cK_eq_L

/-- info: 'TDLean.Millennium.BSD.MCx.rootK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.rootK

/-- info: 'TDLean.Millennium.BSD.MCx.ThetaFEK_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.ThetaFEK_holds

/-- info: 'TDLean.Millennium.BSD.MCx.L_Wk_cf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_Wk_cf

/-- info: 'TDLean.Millennium.BSD.MCx.gaussK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gaussK

/-- info: 'TDLean.Millennium.BSD.MCx.SK_esum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.SK_esum

/-- info: 'TDLean.Millennium.BSD.MCx.birchK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.birchK

/-- info: 'TDLean.Millennium.BSD.MCx.LamK_one_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamK_one_apart
