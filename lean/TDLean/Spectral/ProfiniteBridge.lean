/-
  TDLean.Spectral.ProfiniteBridge

  ORACLE: spectral-theory/ProfiniteBridge.v

  WHAT IS PROVED. Two maps into the coherent-residue model `Zp p` of `PadicIntegers`
  (`p ≥ 2`), defined by their digit sequences and shown coherent:
  * `Phi : InvLim → Zp p`, level `n` digit `p^{xₙ} mod pⁿ` where `xₙ = val (projL n X)` is the
    level-`n` entry of the chain-tower point `X` (`Phidig`, `Phi_coh`, `Phi_proj`);
    `Phi infty = 0` levelwise (`Phi_infty`), `Phi (emb m)` has digits `p^{min m n} mod pⁿ`
    (`Phi_emb`);
  * `compW : Zhat → Zp p`, level `k` digit `X_{p^k} mod p^k` (`compWdig`, `compW_coh`,
    `compW_proj`), sending `Wzero` to `0` (`compW_Wzero`);
  * helpers `mod_mod_div`, `M_div` (`n ≤ N ⇒ n! ∣ N!`), `ppow_div_M` (`p^k ∣ (p^k)!`),
    `projW_gap` (iterated coherence of `Zhat`); master `profinite_bridge`.
  All 12 Rocq results ported (plus the definitions).

  MATHLIB IDENTIFICATIONS (`p` prime, through `PadicIntegers.zpEquivPadicInt : Zp p ≃+* ℤ_[p]`
  and `InvLimit.orderIsoENat : ℕ∞ ≃o InvLim`).
  * `Phi` is `k ↦ p^k` on `ℕ∞` with `p^∞ = 0`: `zpEquivPadicInt (Phi (orderIsoENat m)) = p^m`
    (`padic_Phi_coe`) and `zpEquivPadicInt (Phi (orderIsoENat ⊤)) = 0` (`padic_Phi_top`);
    levelwise `toZModPow n (Phi X) = p^{xₙ}` (`toZModPow_Phi`).
  * `compW` is the canonical projection `Ẑ → ℤ_p`: it preserves `0, 1, +, ·`
    (`compW_zero`, `compW_one`, `compW_add`, `compW_mul`), and bundled with
    `ProfiniteInteger.zhatRingEquiv : Zhat ≃+* lim ZMod (n!)` it is a ring hom
    `zhatToPadic : lim ZMod (n!) →+* ℤ_[p]` with `toZModPow k (zhatToPadic x)` the reduction
    of the level-`p^k` coordinate mod `p^k` (`toZModPow_zhatToPadic`).

  FINDINGS. All true as stated, none vacuous. `Phi` is not a ring map (its source is an order,
  `ℕ∞`); it is the map `k ↦ p^k` extended by `p^∞ = 0`. The hypothesis `2 ≤ p` is not
  used for `Phi`'s coherence
  (`Phi_coh'` holds for every `p`); it is used for `compW` (`p^k ∣ (p^k)!` needs `p ≠ 0`). The
  header's "Ẑ factors as Π_p ℤ_p" is not proved in Rocq, nor here (only each projection).
  Rocq: axiom-free; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PadicIntegers
import TDLean.Spectral.InvLimit
import TDLean.Spectral.ProfiniteInteger
import TDLean.Spectral.EuclidPrimes

namespace TDLean.Spectral.ProfiniteBridge

open TDLean.Spectral.PadicIntegers TDLean.Spectral.InvLimit TDLean.Spectral.ChainTower
open TDLean.Spectral.ProfiniteInteger (M Zhat digitsW projW_cone Wzero Wadd Wmul Wone
  digit_lt zhatRingEquiv limSubring)

/-! ## Modulus helpers -/

/-- ORACLE: spectral-theory/ProfiniteBridge.v : mod_mod_div. (`Nat.mod_mod_of_dvd`.) -/
theorem mod_mod_div (d m y : ℕ) (h : d ∣ m) : y % m % d = y % d := Nat.mod_mod_of_dvd y h

/-- ORACLE: spectral-theory/ProfiniteBridge.v : M_div. (`Nat.factorial_dvd_factorial`.) -/
theorem M_div (n N : ℕ) (h : n ≤ N) : M n ∣ M N := Nat.factorial_dvd_factorial h

/-! ## `Phi : InvLim → Zp p` -/

/-- Rocq `Phidig p X n = p^{val (projL n X)} mod pⁿ`. -/
def Phidig (p : ℕ) (X : InvLim) (n : ℕ) : ℕ := p ^ val (projL n X) % p ^ n

/-- Coherence of `Phidig` holds for every `p`. -/
theorem Phi_coh' (p : ℕ) (X : InvLim) : redcoh p (Phidig p X) := fun n => by
  unfold Phidig
  rw [nested_mod p]
  have hmin : min (val (projL (n + 1) X)) n = val (projL n X) := projL_cone X n
  rcases le_or_gt (val (projL (n + 1) X)) n with h | h
  · rw [← hmin, min_eq_left h]
  · rw [← hmin, min_eq_right h.le, Nat.mod_self]
    exact (Nat.mod_eq_zero_of_dvd (pow_dvd_pow p h.le)).symm

/-- ORACLE: spectral-theory/ProfiniteBridge.v : Phi_coh. -/
theorem Phi_coh (p : ℕ) (_Hp : 2 ≤ p) (X : InvLim) : redcoh p (Phidig p X) := Phi_coh' p X

/-- Rocq `Phi p Hp X : Zp p`. -/
def Phi (p : ℕ) (Hp : 2 ≤ p) (X : InvLim) : Zp p := ⟨Phidig p X, Phi_coh p Hp X⟩

/-- ORACLE: spectral-theory/ProfiniteBridge.v : Phi_proj. -/
theorem Phi_proj (p : ℕ) (Hp : 2 ≤ p) (X : InvLim) (n : ℕ) :
    projZ p n (Phi p Hp X) = p ^ val (projL n X) % p ^ n := rfl

/-- ORACLE: spectral-theory/ProfiniteBridge.v : Phi_infty. The top `∞` goes to `p^∞ = 0`. -/
theorem Phi_infty (p : ℕ) (Hp : 2 ≤ p) (n : ℕ) :
    projZ p n (Phi p Hp infty) = projZ p n (Zzero p) := by
  rw [Phi_proj]; exact Nat.mod_self _

/-- ORACLE: spectral-theory/ProfiniteBridge.v : Phi_emb. -/
theorem Phi_emb (p : ℕ) (Hp : 2 ≤ p) (m n : ℕ) :
    projZ p n (Phi p Hp (emb m)) = p ^ min m n % p ^ n := rfl

/-! ## `compW : Zhat → Zp p` -/

/-- ORACLE: spectral-theory/ProfiniteBridge.v : ppow_div_M. `p^k ∣ (p^k)!`. -/
theorem ppow_div_M (p k : ℕ) (Hp : 2 ≤ p) : p ^ k ∣ M (p ^ k) :=
  Nat.dvd_factorial (pow_pos (by omega) k) le_rfl

/-- ORACLE: spectral-theory/ProfiniteBridge.v : projW_gap. -/
theorem projW_gap (d : ℕ) (X : Zhat) (n : ℕ) : digitsW X (n + d) % M n = digitsW X n := by
  induction d with
  | zero => exact Nat.mod_eq_of_lt (digit_lt X n)
  | succ d ih =>
    rw [← ih, ← Nat.add_assoc, ← mod_mod_div (M n) (M (n + d)) _ (M_div n (n + d) (by omega))]
    congr 1
    exact (projW_cone X (n + d)).symm

/-- Rocq `compWdig p X k = X_{p^k} mod p^k`. -/
def compWdig (p : ℕ) (X : Zhat) (k : ℕ) : ℕ := digitsW X (p ^ k) % p ^ k

/-- ORACLE: spectral-theory/ProfiniteBridge.v : compW_coh. -/
theorem compW_coh (p : ℕ) (Hp : 2 ≤ p) (X : Zhat) : redcoh p (compWdig p X) := fun k => by
  unfold compWdig
  have hle : p ^ k ≤ p ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hraise : digitsW X (p ^ k) = digitsW X (p ^ (k + 1)) % M (p ^ k) := by
    have := projW_gap (p ^ (k + 1) - p ^ k) X (p ^ k)
    rwa [Nat.add_sub_cancel' hle, eq_comm] at this
  rw [hraise, mod_mod_div _ _ _ (ppow_div_M p k Hp), nested_mod]

/-- Rocq `compW p Hp X : Zp p`. -/
def compW (p : ℕ) (Hp : 2 ≤ p) (X : Zhat) : Zp p := ⟨compWdig p X, compW_coh p Hp X⟩

/-- ORACLE: spectral-theory/ProfiniteBridge.v : compW_proj. -/
theorem compW_proj (p : ℕ) (Hp : 2 ≤ p) (X : Zhat) (k : ℕ) :
    projZ p k (compW p Hp X) = digitsW X (p ^ k) % p ^ k := rfl

/-- ORACLE: spectral-theory/ProfiniteBridge.v : compW_Wzero. -/
theorem compW_Wzero (p : ℕ) (Hp : 2 ≤ p) (k : ℕ) :
    projZ p k (compW p Hp Wzero) = projZ p k (Zzero p) := by
  rw [compW_proj]; exact Nat.zero_mod _

/-- ORACLE: spectral-theory/ProfiniteBridge.v : profinite_bridge. -/
theorem profinite_bridge :
    (∀ p (Hp : 2 ≤ p) X n, projZ p n (Phi p Hp X) = p ^ val (projL n X) % p ^ n)
    ∧ (∀ p (Hp : 2 ≤ p) n, projZ p n (Phi p Hp infty) = projZ p n (Zzero p))
    ∧ (∀ p (Hp : 2 ≤ p) m n, projZ p n (Phi p Hp (emb m)) = p ^ min m n % p ^ n)
    ∧ (∀ p (Hp : 2 ≤ p) X k, projZ p k (compW p Hp X) = digitsW X (p ^ k) % p ^ k)
    ∧ (∀ p (Hp : 2 ≤ p) k, projZ p k (compW p Hp Wzero) = projZ p k (Zzero p)) :=
  ⟨Phi_proj, Phi_infty, Phi_emb, compW_proj, compW_Wzero⟩

/-! ## mathlib: `compW` is a ring map `Ẑ → ℤ_p`, `Phi` is `k ↦ p^k` on `ℕ∞` -/

section Ring

variable (p : ℕ) (Hp : 2 ≤ p)

theorem Zp_ext {X Y : Zp p} (h : ∀ n, projZ p n X = projZ p n Y) : X = Y :=
  Subtype.ext (funext h)

theorem compW_add [NeZero p] (X Y : Zhat) :
    compW p Hp (Wadd X Y) = compW p Hp X + compW p Hp Y := by
  rw [add_eq_Zadd]
  refine Zp_ext p fun k => ?_
  change (digitsW X (p ^ k) + digitsW Y (p ^ k)) % M (p ^ k) % p ^ k
    = (digitsW X (p ^ k) % p ^ k + digitsW Y (p ^ k) % p ^ k) % p ^ k
  rw [mod_mod_div _ _ _ (ppow_div_M p k Hp), Nat.add_mod]

theorem compW_mul [NeZero p] (X Y : Zhat) :
    compW p Hp (Wmul X Y) = compW p Hp X * compW p Hp Y := by
  rw [mul_eq_Zmul]
  refine Zp_ext p fun k => ?_
  change (digitsW X (p ^ k) * digitsW Y (p ^ k)) % M (p ^ k) % p ^ k
    = (digitsW X (p ^ k) % p ^ k * (digitsW Y (p ^ k) % p ^ k)) % p ^ k
  rw [mod_mod_div _ _ _ (ppow_div_M p k Hp), Nat.mul_mod]

theorem compW_one [NeZero p] : compW p Hp Wone = 1 := by
  rw [one_eq_Zone]
  refine Zp_ext p fun k => ?_
  change 1 % M (p ^ k) % p ^ k = 1 % p ^ k
  rw [mod_mod_div _ _ _ (ppow_div_M p k Hp)]

theorem compW_zero [NeZero p] : compW p Hp Wzero = 0 := by
  rw [zero_eq_Zzero]; exact Zp_ext p (compW_Wzero p Hp)

/-- The canonical projection `Ẑ = lim ZMod (n!) → ℤ_p`, as a ring hom. -/
noncomputable def zhatToPadic [Fact p.Prime] : limSubring →+* ℤ_[p] where
  toFun x := zpEquivPadicInt p (compW p Hp (zhatRingEquiv.symm x))
  map_one' := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [zhatRingEquiv.symm_apply_eq.mpr ProfiniteInteger.zhatRingEquiv_one.symm]
    exact (congrArg _ (compW_one p Hp)).trans (map_one _)
  map_mul' x y := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [map_mul]; exact (congrArg _ (compW_mul p Hp _ _)).trans (map_mul _ _ _)
  map_zero' := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [zhatRingEquiv.symm_apply_eq.mpr ProfiniteInteger.zhatRingEquiv_zero.symm]
    exact (congrArg _ (compW_zero p Hp)).trans (map_zero _)
  map_add' x y := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [map_add]; exact (congrArg _ (compW_add p Hp _ _)).trans (map_add _ _ _)

/-- `zhatToPadic` at level `k`: the level-`p^k` coordinate reduced mod `p^k`. -/
theorem toZModPow_zhatToPadic [Fact p.Prime] (x : limSubring) (k : ℕ) :
    PadicInt.toZModPow k (zhatToPadic p Hp x)
      = ZMod.castHom (ppow_div_M p k Hp) (ZMod (p ^ k)) (x.1 (p ^ k)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  change PadicInt.toZModPow k (zpEquivPadicInt p (compW p Hp (zhatRingEquiv.symm x))) = _
  rw [toZModPow_zpEquivPadicInt, compW_proj, ZMod.natCast_mod, ZMod.castHom_apply]
  conv_rhs => rw [← (RingEquiv.apply_symm_apply zhatRingEquiv x)]
  change _ = ZMod.cast (((zhatRingEquiv.symm x).1 (p ^ k) : ℕ) : ZMod (M (p ^ k)))
  rw [ZMod.cast_natCast (ppow_div_M p k Hp)]
  rfl

/-- Levelwise, `Phi X` is `p^{xₙ}` in `ZMod (pⁿ)`. -/
theorem toZModPow_Phi [Fact p.Prime] (X : InvLim) (n : ℕ) :
    PadicInt.toZModPow n (zpEquivPadicInt p (Phi p Hp X))
      = (p : ZMod (p ^ n)) ^ val (projL n X) := by
  rw [toZModPow_zpEquivPadicInt, Phi_proj, ZMod.natCast_mod]; push_cast; rfl

/-- `Phi (m) = p^m` in `ℤ_[p]` (`m ∈ ℕ ⊂ ℕ∞ ≃o InvLim`). -/
theorem padic_Phi_coe [Fact p.Prime] (m : ℕ) :
    zpEquivPadicInt p (Phi p Hp (orderIsoENat m)) = (p : ℤ_[p]) ^ m := by
  rw [orderIsoENat_coe]
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [toZModPow_Phi, map_pow, map_natCast]
  change (p : ZMod (p ^ n)) ^ min m n = _
  rcases le_total m n with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have h0 : (p : ZMod (p ^ n)) ^ n = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [h0, ← Nat.add_sub_cancel' h, pow_add, h0, zero_mul]

/-- `Phi (∞) = 0` in `ℤ_[p]`. -/
theorem padic_Phi_top [Fact p.Prime] : zpEquivPadicInt p (Phi p Hp (orderIsoENat ⊤)) = 0 := by
  rw [orderIsoENat_top]
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [toZModPow_Phi, map_zero]
  change (p : ZMod (p ^ n)) ^ n = 0
  rw [← Nat.cast_pow, ZMod.natCast_self]

end Ring

end TDLean.Spectral.ProfiniteBridge
