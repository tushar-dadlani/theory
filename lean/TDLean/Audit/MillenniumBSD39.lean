/-
  TDLean.Audit.MillenniumBSD39 -- axiom guards for **Birch's sum `S_n` at the Iskra triples `n < 10000`**:
  * `Millennium/BSDkBirchSum`: `S_n` as a sum of blocks (`SK_eq_ch`);
  * `Millennium/BSDkBirchSum1–3`: kernel values (`S_n = 64i` or `576i`), one `decide +kernel` per block;
  * `Millennium/BSDkBirchSum4`: `S_n ≠ 0` for all 17 listed triples (`SK_ne_lt10000`).
-/
import TDLean.Millennium.BSDkBirchSum4

/-- info: 'TDLean.Millennium.BSD.MCx.SK_eq_ch' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.SK_eq_ch

/-- info: 'TDLean.Millennium.BSD.MCx.SK_59_3_19' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.SK_59_3_19

/-- info: 'TDLean.Millennium.BSD.MCx.SK_ne_lt10000' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.SK_ne_lt10000
