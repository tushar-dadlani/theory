import TDLean.Millennium.BSDCubeFE4
import TDLean.Constructive.CxTrig

/-!
# Route T, milestone M1 (T1a): the target statement of Hecke's trick at `s = 1`, and the class decomposition
of the coefficient table, choice-free

`docs/rvz_scoping.md` §4.1 row T1a. For a modulus `Q` (`Q = 3p` for `x³ + y³ = p`), a weight `λ : ℤ[ω] → ℤ[ω]`
periodic mod `Q`, and an integer table `c` with `K c(m) = Σ_{N z = m} (λ z).re · Tr z` (`circ`), the completed
`Λ = LamPE sc 1 c hc` at the self-dual scale `ℓ = log Q + ½ log(3/32)` (`N = 3Q²`) should satisfy

    K π Λ(1) = √3 Σ_{a, b < Q} (λ(a + bω)).re · Re 𝓔(z_{ab}),        z_{ab} = (ā + b̄ω)/Q,

with `ā, b̄ ∈ (−Q/2, Q/2]` the reduced representatives and **`𝓔(z) = (2π/√3)(z − z̄) + π cot πz +
4π Σ_{n≥1} qⁿ/(1 − qⁿ) sin 2πnz`**, `q = e^{2πiω}`; here `(2π/√3)(z − z̄) = 2πi b̄/Q` and the `q`-series is used in
its Lambert form `4π Σ_{m≥1} q^m Σ_{d | m} sin 2πdz` (no division). Checked numerically to `10⁻¹⁴` for
`p = 19, 37, 73, 109, 433` with `K = 6`, `λ(z) = χ(uz) ū` (`uz ≡ 1 mod 3`), `c = aₙ(x³ + y³ = p)`
(`scripts/explore/rvz/rvz_class.py`, check (5)).

This file:
* the definitions: the class tables **`clsT Q a b`** (`c_g(n) = Σ_{N z = n, z ≡ g (Q)} Tr z`), the reduced
  representatives `repZ`, the point `zAB`, the explicit value **`IsEcal Q a b E`** (`E = 𝓔(z_{ab})`, with the
  cotangent characterised by `C sin πz = π cos πz` and the `q`-series by its partial sums), and the targets
  **`T1aAgg`** (the aggregate identity, composed with `MCx.LamPE`) and **`T1aTarget`** (its generic form, to be
  proved in later files);
* **`tcS_cls_decomp`** (proved): `Σ_{a, b < Q} W(a + bω) c_{ab}(n) = Σ_{N z = n} W(z) Tr z` for every `W` periodic
  mod `Q`, the first step of the class decomposition `Ψ_c = (1/K) Σ_g (λ g).re Φ_{c_g}`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS
open TDLean.Millennium.BSD.CF (tcS tcS_congr tcS_add tcS_mul tcS_zero tcS_one tcBox tcBox_add tcBox_mul
  tcBox_zero tcBox_congr tcIn)

set_option linter.style.longLine false

/-! ## 1. Class tables -/

/-- **The class table** `c_{ab}(n) = Σ_{N z = n, z ≡ a + bω (Q)} Tr z`. -/
def clsT (Q a b : ℕ) (n : ℕ) : ℤ :=
  CS.circ n (fun z => if (z.re - a) % (Q : ℤ) = 0 ∧ (z.im - b) % (Q : ℤ) = 0 then trW z else 0)

/-- Box sums commute with finite sums. -/
theorem tcS_tcBox (M : ℕ) (F : ℕ → ℤ → ℤ → ℤ) : ∀ n,
    tcS (fun i => tcBox M (F i)) n = tcBox M (fun x y => tcS (fun i => F i x y) n)
  | 0 => (tcBox_zero (fun _ _ _ _ => rfl)).symm
  | n + 1 => by
    change tcS _ n + tcBox M (F n) = _
    rw [tcS_tcBox M F n, ← tcBox_add]
    rfl

/-- The residue `x mod Q` as a natural number below `Q`. -/
def resN (Q : ℕ) (x : ℤ) : ℕ := (x % (Q : ℤ)).toNat

theorem resN_lt {Q : ℕ} (hQ : 0 < Q) (x : ℤ) : resN Q x < Q := by
  have h1 := Int.emod_nonneg x (show (Q : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < Q by omega)
  unfold resN; omega

theorem resN_cast {Q : ℕ} (hQ : 0 < Q) (x : ℤ) : ((resN Q x : ℕ) : ℤ) = x % (Q : ℤ) := by
  have h1 := Int.emod_nonneg x (show (Q : ℤ) ≠ 0 by omega)
  unfold resN; omega

/-- For `a < Q`: `(x − a) mod Q = 0` iff `a = x mod Q`. -/
theorem cls_iff {Q a : ℕ} (hQ : 0 < Q) (ha : a < Q) (x : ℤ) :
    (x - a) % (Q : ℤ) = 0 ↔ a = resN Q x := by
  have hc := resN_cast hQ x
  constructor
  · intro h
    have e0 : x = (x - a) + a := by omega
    have e1 : x % (Q : ℤ) = a := by
      conv_lhs => rw [e0]
      rw [Int.add_emod, h, Int.zero_add, Int.emod_emod_of_dvd _ (dvd_refl _),
        Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · intro h
    have e : x - (a : ℤ) = x - x % (Q : ℤ) := by omega
    rw [e, Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), Int.sub_self, Int.zero_emod]

/-- **The class decomposition of a circle sum**: for `W` periodic mod `Q`,
`Σ_{a, b < Q} W(a + bω) c_{ab}(n) = Σ_{N z = n} W(z) Tr z`. -/
theorem tcS_cls_decomp {Q : ℕ} (hQ : 0 < Q) (W : ZW → ℤ)
    (hW : ∀ z : ZW, W z = W ⟨z.re % (Q : ℤ), z.im % (Q : ℤ)⟩) (n : ℕ) :
    tcS (fun a => tcS (fun b => W ⟨a, b⟩ * clsT Q a b n) Q) Q = CS.circ n (fun z => W z * trW z) := by
  unfold clsT CS.circ
  have h1 : ∀ a, tcS (fun b => W ⟨a, b⟩ * tcBox n (fun x y => if x ^ 2 - x * y + y ^ 2 = (n : ℤ) then
      (if ((⟨x, y⟩ : ZW).re - a) % (Q : ℤ) = 0 ∧ ((⟨x, y⟩ : ZW).im - b) % (Q : ℤ) = 0 then trW ⟨x, y⟩ else 0)
      else 0)) Q = tcBox n (fun x y => tcS (fun b => W ⟨a, b⟩ * (if x ^ 2 - x * y + y ^ 2 = (n : ℤ) then
      (if (x - a) % (Q : ℤ) = 0 ∧ (y - b) % (Q : ℤ) = 0 then trW ⟨x, y⟩ else 0) else 0)) Q) := fun a => by
    rw [← tcS_tcBox]
    exact tcS_congr Q fun b _ => (tcBox_mul n _ _).symm
  rw [tcS_congr Q fun a _ => h1 a, tcS_tcBox]
  refine tcBox_congr fun x y _ _ => ?_
  by_cases hN : x ^ 2 - x * y + y ^ 2 = (n : ℤ)
  · simp only [if_pos hN]
    rw [tcS_one (i0 := resN Q x) Q (resN_lt hQ x) (fun a ha hne => tcS_zero Q fun b _ => by
        rw [if_neg (fun h => hne ((cls_iff hQ ha x).1 h.1)), Int.mul_zero])]
    rw [tcS_one (i0 := resN Q y) Q (resN_lt hQ y) (fun b hb hne => by
        rw [if_neg (fun h => hne ((cls_iff hQ hb y).1 h.2)), Int.mul_zero])]
    rw [if_pos ⟨(cls_iff hQ (resN_lt hQ x) x).2 rfl, (cls_iff hQ (resN_lt hQ y) y).2 rfl⟩]
    rw [hW ⟨x, y⟩, resN_cast hQ, resN_cast hQ]
  · simp only [if_neg hN, Int.mul_zero]
    exact tcS_zero Q fun _ _ => tcS_zero Q fun _ _ => rfl

/-! ## 2. The explicit value `𝓔` -/

/-- The reduced representative `ā ∈ (−Q/2, Q/2]` of `a mod Q`. -/
def repZ (Q a : ℕ) : ℤ := if 2 * a ≤ Q then (a : ℤ) else (a : ℤ) - Q

/-- The rational `x / Q`. -/
def qOver (P : ℕ) (x : ℤ) : Constructive.Q := ofInt x * invSucc (P - 1)

/-- **The point** `z_{ab} = (ā + b̄ω)/Q`. -/
def zAB (Q a b : ℕ) : Cx := ofR (R.ofQ (qOver Q (repZ Q a))) + ofR (R.ofQ (qOver Q (repZ Q b))) * Wc

/-- `π` as a complex number. -/
abbrev piC : Cx := ofR R.pi

/-- `q = e^{2πiω}`, `|q| = e^{−π√3}`. -/
abbrev qW : Cx := exp (c2pi * Wc)

/-- `Σ_{d | m+1} sin(2π d z)`. -/
def sinDiv (z : Cx) (m : ℕ) : Cx :=
  esum (fun d => if (m + 1) % (d + 1) = 0 then sin (ofR (R.ofQ (mq 2) * R.pi * R.ofQ (mq (d + 1))) * z)
    else ofR (R.ofQ 0)) (m + 1)

/-- **The partial `q`-series** `Σ_{m < M} q^{m+1} Σ_{d | m+1} sin(2π d z)` (the Lambert form of
`Σ_{n≥1} qⁿ/(1 − qⁿ) sin 2πnz`). -/
def qPart (z : Cx) (M : ℕ) : Cx :=
  esum (fun m => exp (c2pi * Wc * ofR (R.ofQ (mq (m + 1)))) * sinDiv z m) M

/-- **`E = 𝓔(z_{ab})`**: `E = 2πi b̄/Q + π cot π z + 4π Σ_{m≥1} q^m Σ_{d | m} sin 2πdz`, the cotangent `C`
characterised by `C sin πz = π cos πz` and the series by its partial sums. -/
def IsEcal (Q a b : ℕ) (E : Cx) : Prop :=
  ∃ C : Cx, Cx.Eqv (C * sin (piC * zAB Q a b)) (piC * cos (piC * zAB Q a b)) ∧
    ∀ k : ℕ, ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M →
      R.Le (norm (E + -(c2pi * ofR (R.ofQ (qOver Q (repZ Q b))) + C +
        ofR (R.ofQ (mq 4) * R.pi) * qPart (zAB Q a b) M))) (R.ofQ (invSucc k))

/-- `√3 = 2 Im ω`. -/
abbrev s3 : R := R.ofQ (mq 2) * Wc.im

/-! ## 3. The targets -/

/-- **T1a, aggregate form**: `K π Λ(1) = √3 Σ_{a, b < Q} (λ(a + bω)).re · Re 𝓔(z_{ab})`, with `Λ = LamPE sc 1 c hc`. -/
def T1aAgg (sc : ScaleE) (c : ℕ → ℤ) {B : ℕ} (hc : CBd c B) (Q : ℕ) (lam : ZW → ZW) (K : ℤ) : Prop :=
  ∃ E : ℕ → ℕ → Cx, (∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal Q a b (E a b)) ∧
    Cx.Eqv (piC * (ofZ K * LamPE sc 1 c hc oneB))
      (ofR s3 * TDLean.Millennium.BSD.QG.bsum Q (fun (a b : ℕ) => ofZ (lam ⟨(a : ℤ), (b : ℤ)⟩).re * ofR (E a b).re))

/-- **T1a, generic target**: at the self-dual scale `ℓ = log Q + ½ log(3/32)` (`= lnat (Q − 1) + ½(log 3 − log 32)`),
for every weight `λ` periodic mod `Q` with `λ(0) = 0`, every table `c` with `K c(m) = Σ_{N z = m} (λ z).re Tr z`
and the theta transformation with root number `+1`, the aggregate identity holds. -/
def T1aTarget : Prop :=
  ∀ (Q : ℕ), 2 ≤ Q → ∀ (sc : ScaleE),
    R.Eqv sc.ℓ (R.lnat (Q - 1) + R.ofQ (invSucc 1) * (R.lnat 2 + -R.lnat 31)) →
    ∀ (lam : ZW → ZW), (∀ z : ZW, lam z = lam ⟨z.re % (Q : ℤ), z.im % (Q : ℤ)⟩) → lam 0 = 0 →
    ∀ (K : ℤ) (c : ℕ → ℤ) {B : ℕ} (hc : CBd c B),
      (∀ m, CS.circ m (fun z => (lam z).re * trW z) = K * c m) →
      ThetaFEPE sc 1 c hc → T1aAgg sc c hc Q lam K

end TDLean.Millennium.BSD.RVZ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.tcS_cls_decomp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tcS_cls_decomp
