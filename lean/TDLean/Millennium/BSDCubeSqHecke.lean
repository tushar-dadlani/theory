import TDLean.Millennium.BSDCubeDer3
import TDLean.Millennium.BSDCube5Hecke
import TDLean.Millennium.BSDCube2Hecke

/-!
# Route T for `x³ + y³ = p²`: **local data and Hecke's trick, every prime `p ≡ 2, 5 (mod 9)`**, choice-free

`x³ + y³ = p²` is `Y² = X³ − 432p⁴`, with minimal model `y² + y = x³ + k`, `4k + 1 = Ec (p²) = −27p⁴`
(`ECS 0 (p²)` of `BSDAdelCubeAll2`: `m = p²` is cube-free and prime to `6`). Here:

* the local data at `E = −27p⁴`: `sf6_kSq` (sixth-power free), `QX_kSq` (`3^{e₃} tcond|E| = 3p`, via
  `tcond (p²) = tcond p = p`), **`k3X_kSq`** (`κ₃ = 1 + 2ω`, conductor `9p²`, exactly for `p ≡ 5 (mod 9)`;
  conductor `27p²` for `p ≡ 2`), **`rootCS_sq`** (root number `+1` for `p ≡ 2, 5 (mod 9)`);
* **`thetaFE_sq2`** (`p ≡ 2`, scale `scC p`) and **`thetaFE_sq5`** (`p ≡ 5`, scale `scK p`): the theta
  transformation with root number `+1` for `thetaG (chiX (4k + 1))`, from the generic `thetaFE_X`;
* `lam_perSq`: `λ = lamX (4k + 1)` is periodic mod `3p` (`SelfDual.per`, any `κ₃`);
* **`hecke_trick_sq2_aN`**: `π · 6 Λ(1) = √3 Σ_{a,b<3p} Re λ(a + bω) Re 𝓔(z_ab)` with
  `Λ = LamPE (scC p) 1 aₙ(y² + y = x³ + k)` (`t1aTarget_proved`, conductor `27p²`);
* **`hecke_trick_sq5_aN`**: `π · 6 Λ(1) = 1 · Σ_{a,b<3p} Re λ(a + bω) Re 𝓔(z_ab)` with
  `Λ = LamPE (scK p) 1 aₙ` (`t1bTarget_proved`, conductor `9p² = (3p)²`).

So the `p ≡ 5` Hecke instance at conductor `9p²` goes through the generic `thetaFE_X` at `scK p`; no copy of the
`BSDCube2FE1–4` chain is needed.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false

/-! ## 0. `χ̃_{−27p⁴}` is the conjugate cubic residue symbol at `p` -/

theorem prime_dvd_pow_of {p q : ℕ} (hq : IsPrime q) : ∀ n : ℕ, (q : ℤ) ∣ (p : ℤ) ^ n → (q : ℤ) ∣ (p : ℤ)
  | 0, h => by
    rw [pow_zero] at h
    have := Int.le_of_dvd (by decide) h
    have := hq.1
    omega
  | n + 1, h => by
    rw [pow_succ] at h
    rcases zdvd_mul hq _ _ h with h' | h'
    · exact prime_dvd_pow_of hq n h'
    · exact h'

theorem small_ndvd_pow {p : ℕ} (hp : IsPrime p) (n : ℕ) : ∀ d, 2 ≤ d → d < p → ¬ d ∣ p ^ n := by
  intro d hd2 hdp hd
  have hq := TDLean.Factor.EuclidLoop.lf_prime hd2
  obtain ⟨hq2, hqd, -⟩ := TDLean.Factor.EuclidLoop.lf_spec hd2
  have hqp : TDLean.Factor.EuclidLoop.lf d ∣ p ^ n := Nat.dvd_trans hqd hd
  have hz : ((TDLean.Factor.EuclidLoop.lf d : ℕ) : ℤ) ∣ (p : ℤ) ^ n := by
    have := Int.ofNat_dvd.mpr hqp; rw [Int.natCast_pow] at this; exact this
  have hq' : TDLean.Factor.EuclidLoop.lf d ∣ p := Int.ofNat_dvd.mp (prime_dvd_pow_of hq n hz)
  have hle := Nat.le_of_dvd (by omega) hqd
  rcases hp.2 _ hq' with h | h
  · rw [h] at hq2; exact absurd hq2 (by decide)
  · rw [h] at hle; exact Nat.lt_irrefl p (Nat.lt_of_le_of_lt hle hdp)

/-- `pf g (pᵏ) = g(p)ᵏ`. -/
theorem pf_pow {M : Type*} [CommRing M] (g : ℕ → M) {p : ℕ} (hp : IsPrime p) : ∀ k : ℕ, pf g (p ^ k) (p ^ k) = g p ^ k
  | 0 => by rw [pow_zero, pow_zero]; exact pf_one' g
  | k + 1 => by
    have hp2 := hp.1
    have hk : 2 ≤ p ^ (k + 1) := by
      have : 1 ≤ p ^ k := Nat.pow_pos (by omega)
      rw [pow_succ]
      have := Nat.mul_le_mul this (show 2 ≤ p by omega)
      omega
    rw [pf_peel g hk (lf_eq hk (by omega) ⟨p ^ k, by rw [pow_succ, Nat.mul_comm]⟩ (small_ndvd_pow hp (k + 1))),
      pow_succ, Nat.mul_div_cancel _ (by omega), pf_pow g hp k]
    ring

/-- `pf g (27p⁴) = g(3)³ g(p)⁴` for an odd prime `p ≠ 3`. -/
theorem pf_27p4 {M : Type*} [CommRing M] (g : ℕ → M) {p : ℕ} (hp : IsPrime p) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    pf g (27 * (p ^ 2 * p ^ 2)) (27 * (p ^ 2 * p ^ 2)) = g 3 ^ 3 * g p ^ 4 := by
  have hodd : p % 2 = 1 := by
    rcases Nat.lt_or_ge p 5 with h | h
    · have := hp.1
      have : p = 4 ∨ p = 3 ∨ p = 2 := by omega
      rcases this with e | e | e
      · subst e; have := hp.2 2 ⟨2, rfl⟩; omega
      · exact absurd e h3
      · exact absurd e h2
    · exact TDLean.Millennium.BSD.CF.prime_odd hp (by omega)
  have e4 : p ^ 2 * p ^ 2 = p ^ 4 := by ring
  rw [e4]
  have hpp : (p ^ 4) % 2 = 1 := by rw [Nat.pow_mod, hodd]
  have n2 : ∀ k, (k * p ^ 4) % 2 = k % 2 := fun k => by rw [Nat.mul_mod, hpp, Nat.mul_one, Nat.mod_mod]
  have m3 : ∀ k, ¬ 2 ∣ (2 * k + 1) * p ^ 4 := fun k h => by
    have := n2 (2 * k + 1); omega
  have hpp2 : 2 ≤ p ^ 4 := by
    have := hp.1
    have h1 : 1 ≤ p ^ 3 := Nat.pow_pos (by omega)
    have : p ^ 4 = p ^ 3 * p := by ring
    have := Nat.mul_le_mul h1 (show 2 ≤ p by omega)
    omega
  generalize hP : p ^ 4 = P at hpp n2 m3 hpp2
  rw [pf_peel g (by omega) (lf_eq (n := 27 * P) (l := 3) (by omega) (by decide) ⟨9 * P, by ring⟩
      fun d hd hd3 => by
      have : d = 2 := by omega
      subst this; exact m3 13)]
  rw [show 27 * P / 3 = 9 * P by omega]
  rw [pf_peel g (by omega) (lf_eq (n := 9 * P) (l := 3) (by omega) (by decide) ⟨3 * P, by ring⟩
      fun d hd hd3 => by
      have : d = 2 := by omega
      subst this; exact m3 4)]
  rw [show 9 * P / 3 = 3 * P by omega]
  rw [pf_peel g (by omega) (lf_eq (n := 3 * P) (l := 3) (by omega) (by decide) ⟨P, by ring⟩
      fun d hd hd3 => by
      have : d = 2 := by omega
      subst this; exact m3 1)]
  rw [show 3 * P / 3 = P by omega, ← hP, pf_pow g hp 4]
  ring

theorem cj_four_uW : ∀ k, k < 7 → (k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6) → cjW (uW k ^ 4) = cjW (uW k) := by decide +kernel

section CubeSq

variable {p : ℕ} (hp : IsPrime p) (hp3 : p % 3 = 2) (h2 : p ≠ 2)
include hp hp3 h2

/-- **`χ̃_{−27p⁴}(α) = conj χ_p(α)`** for primary `α`. -/
theorem chiX_cubeSq {z : ZW} (hz : Prim z) : chiX (Ec (p ^ 2)) z = cjW (chiI p z) := by
  have h3 := p_ne3 hp hp3 h2
  unfold chiX qX cubX
  rw [Ec_natAbs, pf_27p4 _ hp h2 h3, pf_27p4 _ hp h2 h3]
  have hp5 : 3 ≤ p := prime_ge3 hp h2
  have hN : nW z % 3 = 1 := prim_norm hz.1 hz.2
  have hl3 : leg 3 (nW z) = 1 := by
    rw [leg_congr 3 (show (3 : ℤ) ∣ nW z - 1 by omega)]; exact leg_one isPrime3 (le_refl 3)
  have hc3 : chiL' 3 z = chi3S z := by unfold chiL'; rw [if_pos rfl]
  have hcp : chiL' p z = chiI p z := by
    unfold chiL' chiL; rw [if_neg h3, if_neg (by omega), if_pos hp3]
  rw [hl3, hc3, hcp]
  have h3S : chi3S z ^ 3 = 1 := om_cube _
  rw [h3S, one_mul]
  by_cases hd' : nW z % (p : ℤ) = 0
  · have hd : (p : ℤ) ∣ nW z := Int.dvd_of_emod_eq_zero hd'
    have hq : (1 : ℤ) ^ 3 * leg p (nW z) ^ 4 = 0 := by rw [leg_dvd hp hd]; rfl
    rw [hq, Int.cast_zero, zero_mul, chiI_dvd hp hp3 (inert_dvd_norm hp hp3 hd)]
    rfl
  · have hd : ¬ (p : ℤ) ∣ nW z := fun h => hd' (Int.emod_eq_zero_of_dvd h)
    have hq : (1 : ℤ) ^ 3 * leg p (nW z) ^ 4 = 1 := by
      rcases leg_unit hp hp5 _ hd with h | h <;> rw [h] <;> rfl
    rw [hq, Int.cast_one, one_mul]
    have hc := chiKI_cases hp hp3 z
    unfold chiI
    exact cj_four_uW (chiKI p z) (by omega) hc

end CubeSq

end TDLean.Millennium.BSD.SX.CS

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-! ## 1. Arithmetic of `p²` -/

section Arith

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p)
include hp h5

theorem p_odd_sq : p ^ 2 % 2 = 1 := by
  have h := prime_odd hp (by omega)
  rw [Nat.pow_mod, h]

theorem p_ndvd3 : p % 3 ≠ 0 := fun h => by
  rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega

theorem p_ndvd3_sq : p ^ 2 % 3 ≠ 0 := by
  have h := p_ndvd3 hp h5
  rw [Nat.pow_mod]
  have : p % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize p % 3 = r at h this ⊢
  rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> decide

theorem p_sq_pos : 0 < p ^ 2 := Nat.pow_pos (by omega)

/-- `p²` is cube-free. -/
theorem cubefree_sq : ∀ l, IsPrime l → ¬ l ^ 3 ∣ p ^ 2 := fun l hl hd => by
  have hl1 : l ∣ p * p := by
    have : l ∣ l ^ 3 := dvd_pow_self l (by decide)
    rw [← sq]; exact Nat.dvd_trans this hd
  have hz : ((l : ℕ) : ℤ) ∣ (p : ℤ) * (p : ℤ) := by
    have := Int.ofNat_dvd.mpr hl1; rw [Int.natCast_mul] at this; exact this
  have hlp : l ∣ p := by
    rcases zdvd_mul hl _ _ hz with h | h <;> exact Int.ofNat_dvd.mp h
  rcases hp.2 l hlp with e | e
  · have := hl.1; omega
  · subst e
    have h0 : 0 < l ^ 2 := Nat.pow_pos (by omega)
    have hle := Nat.le_of_dvd h0 hd
    have e3 : l ^ 3 = l ^ 2 * l := by ring
    rw [e3] at hle
    have : l ^ 2 * 2 ≤ l ^ 2 * l := Nat.mul_le_mul_left _ (by omega)
    generalize l ^ 2 = X at h0 hle this
    generalize X * l = Y at hle this
    omega

/-- `tcond (p²) = p`. -/
theorem tcond_sqP : tcond (p ^ 2) = p := by
  rw [sq, tcond_sq p (by omega), tcond_primeD hp h5]

/-- **The residues mod 9**: for `p ≡ 2, 5 (mod 9)` the root number of `x³ + y³ = p²` is `+1`, and `k₃ = true`
(conductor `9p²`) exactly for `p ≡ 5`. -/
theorem res_sq : ∀ r, r < 9 → (r = 2 ∨ r = 5) →
    s3Z (e9 ((r * r * (r * r) % 9 : ℕ) : ℤ) % 3) 0 * (if ((r : ℕ) : ℤ) % 3 = 1 then 1 else -1) = 1 ∧
    (k3cb (e9 ((r * r * (r * r) % 9 : ℕ) : ℤ) % 3) 0 = true ↔ r = 5) := by
  intro r hr h; clear hp h5; revert h; revert r; decide +kernel

theorem cCS_sq : cCS 0 (p ^ 2) = e9 (((p % 9) * (p % 9) * ((p % 9) * (p % 9)) % 9 : ℕ) : ℤ) % 3 := by
  unfold cCS
  rw [pow_zero, Nat.one_mul]
  congr 1
  have hN : (p ^ 2 * p ^ 2) % 9 = ((p % 9) * (p % 9) * ((p % 9) * (p % 9)) % 9) % 9 := by
    rw [Nat.mod_mod, sq, Nat.mul_mod (p * p) (p * p), Nat.mul_mod (p % 9 * (p % 9)) (p % 9 * (p % 9)),
      ← Nat.mul_mod p p]
  generalize p ^ 2 * p ^ 2 = X at hN ⊢
  generalize (p % 9) * (p % 9) * ((p % 9) * (p % 9)) % 9 = Y at hN ⊢
  have hZ : (X : ℤ) % 9 = (Y : ℤ) % 9 := by omega
  unfold e9; rw [hZ]

/-- **The root number of `x³ + y³ = p²`**, `p ≡ 2, 5 (mod 9)`: `+1`. -/
theorem rootCS_sq (h9 : p % 9 = 2 ∨ p % 9 = 5) : rootCS 0 0 (p ^ 2) = 1 := by
  have hpq : ((p : ℕ) : ℤ) % 3 = ((p % 9 : ℕ) : ℤ) % 3 := by push_cast; omega
  unfold rootCS
  rw [cCS_sq hp h5, tcond_sqP hp h5, if_pos rfl, Nat.one_mul]
  unfold chi3Z
  rw [hpq]
  have hr : p % 9 < 9 := Nat.mod_lt _ (by decide)
  exact (res_sq hp h5 (p % 9) hr h9).1

theorem k3_sq (h9 : p % 9 = 2 ∨ p % 9 = 5) : k3cb (cCS 0 (p ^ 2)) 0 = true ↔ p % 9 = 5 := by
  rw [cCS_sq hp h5]
  have hr : p % 9 < 9 := Nat.mod_lt _ (by decide)
  exact (res_sq hp h5 (p % 9) hr h9).2

end Arith

/-! ## 2. The local data at `E = −27p⁴` -/

section FE

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec (p ^ 2))
include hp h5 hk

theorem ECS_kSq : 4 * k + 1 = ECS 0 (p ^ 2) := hk.trans (ECS_Ec (p ^ 2)).symm

theorem sf6_kSq : SF6 (4 * k + 1).natAbs := by
  rw [ECS_kSq hp h5 hk]
  exact sf6_ECS (p_sq_pos hp h5) (cubefree_sq hp h5) 0

theorem QX_kSq : 3 ^ e3X (4 * k + 1) * tcond (4 * k + 1).natAbs = p * 3 := by
  rw [ECS_kSq hp h5 hk, QX_ECS (p_sq_pos hp h5) (p_odd_sq hp h5) (p_ndvd3_sq hp h5) 0]
  unfold QCS
  rw [if_pos rfl, Nat.one_mul, show bCS 0 = 0 from rfl, show e3c 0 = 1 from rfl, pow_one, tcond_sqP hp h5,
    Nat.mul_comm]

/-- `k₃ = true` (the `κ = 1 + 2ω` class, conductor `9p²`) exactly for `p ≡ 5 (mod 9)`. -/
theorem k3X_kSq (h9 : p % 9 = 2 ∨ p % 9 = 5) : k3X (4 * k + 1) = true ↔ p % 9 = 5 := by
  rw [ECS_kSq hp h5 hk, (cls_ECS (p_sq_pos hp h5) (p_odd_sq hp h5) (p_ndvd3_sq hp h5) 0).2.2.1]
  exact k3_sq hp h5 h9

/-- The root number of `thetaFE_X` is `rootCS 0 0 (p²) = 1`. -/
theorem eps_kSq (h9 : p % 9 = 2 ∨ p % 9 = 5) {ε : ℤ}
    (hεu : (ε : ZW) = s3X (4 * k + 1) * lam3X (4 * k + 1) (tW (4 * k + 1)) * lamTm (4 * k + 1) (f3X (4 * k + 1))) :
    ε = 1 := by
  rw [ECS_kSq hp h5 hk, epsX_CS (p_sq_pos hp h5) (p_odd_sq hp h5) (p_ndvd3_sq hp h5) 0,
    rootCS_sq hp h5 h9] at hεu
  have := congrArg ZW.re hεu
  rwa [re_intCast, re_intCast] at this

/-- **The theta transformation with root number `+1`** at `scC p`, `p ≡ 2 (mod 9)` (conductor `27p²`). -/
theorem thetaFE_sq2 (h9 : p % 9 = 2) :
    ThetaFEPE (scC p h5) 1 (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) := by
  obtain ⟨ε, -, hεu, F⟩ := thetaFE_X k (sf6_kSq hp h5 hk)
  have hε : ε = 1 := eps_kSq hp h5 hk (Or.inl h9) hεu
  subst hε
  have hk3 : k3X (4 * k + 1) = false := by
    cases h : k3X (4 * k + 1)
    · rfl
    · exact absurd ((k3X_kSq hp h5 hk (Or.inl h9)).1 h) (by omega)
  refine F (scC p h5) (fun _ => ?_) (fun h => absurd (hk3.symm.trans h) (by decide))
  rw [QX_kSq hp h5 hk]
  exact ellC_eq (by omega)

/-- **The theta transformation with root number `+1`** at `scK p`, `p ≡ 5 (mod 9)` (conductor `9p²`). -/
theorem thetaFE_sq5 (h9 : p % 9 = 5) :
    ThetaFEPE (scK p h5) 1 (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) := by
  obtain ⟨ε, -, hεu, F⟩ := thetaFE_X k (sf6_kSq hp h5 hk)
  have hε : ε = 1 := eps_kSq hp h5 hk (Or.inr h9) hεu
  subst hε
  have hk3 : k3X (4 * k + 1) = true := (k3X_kSq hp h5 hk (Or.inr h9)).2 h9
  refine F (scK p h5) (fun h => absurd (hk3.symm.trans h) (by decide)) (fun _ => ?_)
  rw [QX_kSq hp h5 hk]
  exact ellK_eq (by omega)

/-- **`λ = lamX E` is periodic mod `3p`** (`E = −27p⁴`, either class at `3`): `SelfDual.per` with `κ f = 3p`. -/
theorem lam_perSq (z : ZW) :
    lamX (4 * k + 1) z = lamX (4 * k + 1) ⟨z.re % ((p * 3 : ℕ) : ℤ), z.im % ((p * 3 : ℕ) : ℤ)⟩ := by
  have hE : (4 * k + 1) ≠ 0 := by omega
  obtain ⟨ε, -, -, S⟩ := selfDual_sexticX (E := 4 * k + 1) (by omega) (sf6_kSq hp h5 hk) (loc3Xi hE)
  have hQ : 3 ^ (loc3Xi hE).e3 * tcond (4 * k + 1).natAbs = p * 3 := QX_kSq hp h5 hk
  have hf := S.hκf
  rw [hQ] at hf
  set κ := (loc3Xi hE).B3.κ
  set f := (loc3Xi hE).B3.f * tW (4 * k + 1)
  have e := S.per ⟨z.re % ((p * 3 : ℕ) : ℤ), z.im % ((p * 3 : ℕ) : ℤ)⟩
    (κ * ⟨z.re / ((p * 3 : ℕ) : ℤ), z.im / ((p * 3 : ℕ) : ℤ)⟩)
  have e2 : f * (κ * ⟨z.re / ((p * 3 : ℕ) : ℤ), z.im / ((p * 3 : ℕ) : ℤ)⟩) =
      (((p * 3 : ℕ) : ℤ) : ZW) * ⟨z.re / ((p * 3 : ℕ) : ℤ), z.im / ((p * 3 : ℕ) : ℤ)⟩ := by
    rw [← _root_.mul_assoc, _root_.mul_comm f κ, hf]; rfl
  rw [e2] at e
  rw [← e]
  congr 1
  refine ZW.ext ?_ ?_ <;> simp only [ZW.re_add, ZW.im_add, ZW.re_mul, ZW.im_mul, ZW.re_intCast, ZW.im_intCast]
  · linear_combination (Int.emod_add_mul_ediv z.re ((p * 3 : ℕ) : ℤ)).symm
  · linear_combination (Int.emod_add_mul_ediv z.im ((p * 3 : ℕ) : ℤ)).symm

end FE

end TDLean.Millennium.BSD.SX.CS.AD

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false

section CubeSq

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec (p ^ 2))
include hp h5 hk

/-- **Hecke's trick for `x³ + y³ = p²`, `p ≡ 2 (mod 9)` prime**: `Q = 3p`, `λ = lamX E`, `c = c_θ`, `K = 3`,
scale `scC p` (conductor `27p²`). -/
theorem hecke_trick_sq2 (h9 : p % 9 = 2) (h0 : AD.lamX (4 * k + 1) 0 = 0) :
    T1aAgg (scC p h5) (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) (p * 3) (AD.lamX (4 * k + 1)) 3 :=
  t1aTarget_proved (p * 3) (by omega) (scC p h5) (cube_scale h5) (AD.lamX (4 * k + 1))
    (AD.lam_perSq hp h5 hk) h0 3 _ (SXT.tX_bd k) (AD.circ_lamX _ (by omega)) (AD.thetaFE_sq2 hp h5 hk h9)

/-- **Hecke's trick for `x³ + y³ = p²`, `p ≡ 2 (mod 9)`, `aₙ` form**:
`π · 6 Λ_a(1) = √3 Σ_{a,b<3p} Re λ(a + bω) · Re 𝓔(z_{ab})`, `Λ_a = LamPE (scC p) 1 aₙ(y² + y = x³ + k)`. -/
theorem hecke_trick_sq2_aN (h9 : p % 9 = 2) (h0 : AD.lamX (4 * k + 1) 0 = 0) {B : ℕ}
    (hb : CBd (CF.aN (SX.WXc k)) B) :
    ∃ E : ℕ → ℕ → Cx,
      (∀ a b, a < p * 3 → b < p * 3 → AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal (p * 3) a b (E a b)) ∧
      Cx.Eqv (piC * (ofZ 6 * LamPE (scC p h5) 1 (CF.aN (SX.WXc k)) hb oneB))
        (ofR s3 * TDLean.Millennium.BSD.QG.bsum (p * 3)
          (fun (a b : ℕ) => ofZ (AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩).re * ofR (E a b).re)) :=
  t1a_aN_of_agg h5 hb (hecke_trick_sq2 hp h5 hk h9 h0)

/-- **Hecke's trick for `x³ + y³ = p²`, `p ≡ 5 (mod 9)` prime**: `Q = 3p`, `λ = lamX E`, `c = c_θ`, `K = 3`,
scale `scK p` (conductor `9p² = (3p)²`), factor `1`. -/
theorem hecke_trick_sq5 (h9 : p % 9 = 5) (h0 : AD.lamX (4 * k + 1) 0 = 0) :
    T1aAggR (scK p h5) (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) (p * 3) (AD.lamX (4 * k + 1)) 3 (R.ofQ 1) :=
  t1bTarget_proved (p * 3) (by omega) _ (cube2_scale h5) (AD.lamX (4 * k + 1)) (AD.lam_perSq hp h5 hk) h0 3 _
    (SXT.tX_bd k) (AD.circ_lamX _ (by omega)) (AD.thetaFE_sq5 hp h5 hk h9)

/-- **Hecke's trick for `x³ + y³ = p²`, `p ≡ 5 (mod 9)`, `aₙ` form**:
`π · 6 Λ_a(1) = 1 · Σ_{a,b<3p} Re λ(a + bω) · Re 𝓔(z_{ab})`, `Λ_a = LamPE (scK p) 1 aₙ(y² + y = x³ + k)`. -/
theorem hecke_trick_sq5_aN (h9 : p % 9 = 5) (h0 : AD.lamX (4 * k + 1) 0 = 0) {B : ℕ}
    (hb : CBd (CF.aN (SX.WXc k)) B) :
    ∃ E : ℕ → ℕ → Cx,
      (∀ a b, a < p * 3 → b < p * 3 → AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal (p * 3) a b (E a b)) ∧
      Cx.Eqv (piC * (ofZ 6 * LamPE (scK p h5) 1 (CF.aN (SX.WXc k)) hb oneB))
        (ofR (R.ofQ 1) * TDLean.Millennium.BSD.QG.bsum (p * 3)
          (fun (a b : ℕ) => ofZ (AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩).re * ofR (E a b).re)) := by
  obtain ⟨E, hE, hA⟩ := hecke_trick_sq5 hp h5 hk h9 h0
  refine ⟨E, hE, eqv_trans ?_ hA⟩
  refine eqv_trans (eqv_symm (t1_alg32 _ _)) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) ?_))
  exact eqv_symm (cube_lam_two hb _ 1 oneB)

end CubeSq

end TDLean.Millennium.BSD.RVZ

-- guards --

/-- info: 'TDLean.Millennium.BSD.SX.CS.chiX_cubeSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.chiX_cubeSq

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.rootCS_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.rootCS_sq

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.k3X_kSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.k3X_kSq

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_sq2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_sq2

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_sq5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_sq5

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam_perSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam_perSq

/-- info: 'TDLean.Millennium.BSD.RVZ.hecke_trick_sq2_aN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.RVZ.hecke_trick_sq2_aN

/-- info: 'TDLean.Millennium.BSD.RVZ.hecke_trick_sq5_aN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.RVZ.hecke_trick_sq5_aN
