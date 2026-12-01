import TDLean.Millennium.BSD41ThetaQ3
import TDLean.Millennium.BSDpCoeff

/-!
# BSD family `y² = x³ − p²x`: the coefficients `cP p n = χ_p(n) aₙ(32a2)` are the lattice
coefficients, uniform in `p`, choice-free

* **`cP`**: `cP p n = Cx.chiP p (n mod p) · aₙ(y² = x³ − x)` (`Cx.chiP` the Euler-criterion
  Legendre symbol of `CxBSDpDefs`, `CF.aN CF.W32`);
* `cPL_eq_tcP`: the lattice coefficient `Cx.cPL p n = Σ_{a²+b²=n} TP p (a, b)·a` is
  `χ_p(n) · Σ_{α primary, Nα = n} Re α = χ_p(n) CF.tcP n` (termwise: on the circle `a² + b² = n`,
  `TP p (a, b) = [a + bi primary] χ_p(a² + b²)`, read off the residues of `a, b` mod `4p`, and
  `a² + b² ≡ n mod p`);
* **`cP_eq_L`**: `cP p (m+1) = Cx.cPL p (m+1)` (Hecke's `aₙ(W32) = thetaCoeff n = tcP n`);
* **`cP_bd : CBd (cP p) 6`**: `|cP p n| ≤ 6n` (`cPL_lin`: at most three `b` on the circle for each
  `a`, and `Σ_{a² ≤ n} a ≤ n`);
* **`cP_eq_aN`**: `cP p (m+1) = aₘ₊₁(y² = x³ − p²x)` for every odd prime `p` (`CF.aN_Wp_chiP`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- **The coefficients of `y² = x³ − p²x`**: `χ_p(n) aₙ(y² = x³ − x)`. -/
def cP (p n : Nat) : Int := chiP p (n % p) * CF.aN CF.W32 n

/-! ## 1. Residues mod `4p` -/

/-- `((x mod N) mod d) = x mod d` for `d ∣ N`, through `toNat`. -/
theorem toNat_mod_dvdP (x : Int) (N d : Nat) (hN : 0 < N) (hd : (d : Int) ∣ (N : Int)) :
    ((((x % (N : Int)).toNat % d : Nat)) : Int) = x % d := by
  have h0 : 0 ≤ x % (N : Int) := Int.emod_nonneg x (by omega)
  rw [Int.natCast_mod, Int.toNat_of_nonneg h0, Int.emod_emod_of_dvd x hd]

theorem sqmodP (p n : Nat) (hp0 : 0 < p) (x y : Int) (a b : Nat) (ha : ((a % p : Nat) : Int) = x % p)
    (hb : ((b % p : Nat) : Int) = y % p) (hN : x * x + y * y = (n : Int)) :
    ((a % p) * (a % p) + (b % p) * (b % p)) % p = n % p := by
  generalize a % p = a' at ha ⊢
  generalize b % p = b' at hb ⊢
  apply CF.eq_of_dvd_lt (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0)
  obtain ⟨k1, hk1⟩ := CF.cast_nat_mod (a' * a' + b' * b') p
  obtain ⟨k2, hk2⟩ := CF.cast_nat_mod n p
  have ex := Int.mul_ediv_add_emod x p
  have ey := Int.mul_ediv_add_emod y p
  rw [hk1, hk2]
  push_cast
  rw [ha, hb]
  generalize x / p = qx at ex
  generalize x % p = rx at ex ⊢
  generalize y / p = qy at ey
  generalize y % p = ry at ey ⊢
  exact ⟨-qx * (rx + x) - qy * (ry + y) - k1 + k2, by
    linear_combination (rx + x) * ex + (ry + y) * ey + hN⟩

theorem termP (p n : Nat) (hp0 : 0 < p) (x y : Int) :
    (if x * x + y * y = (n : Int) then
      TP p (x % (4 * p : Nat)).toNat (y % (4 * p : Nat)).toNat * x else 0) =
      chiP p (n % p) * CF.tcQw n (fun x _ => x) x y := by
  unfold CF.tcQw
  have hN4 : 0 < 4 * p := by omega
  have d4 : ((4 : Nat) : Int) ∣ ((4 * p : Nat) : Int) := ⟨p, by push_cast; ring⟩
  have dp : ((p : Nat) : Int) ∣ ((4 * p : Nat) : Int) := ⟨4, by push_cast; ring⟩
  have ha4 := toNat_mod_dvdP x (4 * p) 4 hN4 d4
  have hb4 := toNat_mod_dvdP y (4 * p) 4 hN4 d4
  have hap := toNat_mod_dvdP x (4 * p) p hN4 dp
  have hbp := toNat_mod_dvdP y (4 * p) p hN4 dp
  generalize (x % (4 * p : Nat)).toNat = a at ha4 hap ⊢
  generalize (y % (4 * p : Nat)).toNat = b at hb4 hbp ⊢
  by_cases hN : x * x + y * y = (n : Int)
  · rw [if_pos hN]
    have hN2 : x ^ 2 + y ^ 2 = (n : Int) := by rw [← hN]; ring
    unfold TP P41 CP
    rw [sqmodP p n hp0 x y a b hap hbp hN]
    push_cast at ha4 hb4
    by_cases hp : y % 2 = 0 ∧ (x + y) % 4 = 1
    · have c1 : a % 4 % 2 = 1 := by have := hp.1; have := hp.2; omega
      have c2 : b % 4 % 2 = 0 := by have := hp.1; have := hp.2; omega
      have c3 : (a % 4 + b % 4) % 4 = 1 := by have := hp.1; have := hp.2; omega
      rw [if_pos ⟨c1, c2, c3⟩, if_pos ⟨hp.1, hp.2, hN2⟩]
      ring
    · have c : ¬ (a % 4 % 2 = 1 ∧ b % 4 % 2 = 0 ∧ (a % 4 + b % 4) % 4 = 1) := fun h => by
        have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2
        exact hp ⟨by omega, by omega⟩
      rw [if_neg c, if_neg (fun h => hp ⟨h.1, h.2.1⟩)]
      ring
  · rw [if_neg hN]
    have hN2 : ¬ (y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : Int)) := fun h =>
      hN (by rw [← h.2.2]; ring)
    rw [if_neg hN2, Int.mul_zero]

/-- **The lattice coefficient is the twisted theta coefficient**: `cPL p n = χ_p(n) · tcP n`. -/
theorem cPL_eq_tcP {p : Nat} (hp0 : 0 < p) (n : Nat) : cPL p n = chiP p (n % p) * CF.tcP n := by
  unfold cPL CF.tcP CF.tcBox
  rw [← CF.tcS_mul, cs_tcS41]
  refine CF.tcS_congr _ fun i _ => ?_
  rw [← CF.tcS_mul, cs_tcS41]
  refine CF.tcS_congr _ fun j _ => ?_
  exact termP p n hp0 _ _

/-- **`cP p (m+1) = cPL p (m+1)`.** -/
theorem cP_eq_L {p : Nat} (hp0 : 0 < p) (m : Nat) : cP p (m + 1) = cPL p (m + 1) := by
  unfold cP
  rw [CF.aN_W32_eq _ (Nat.succ_pos m), CF.thetaCoeff_eq_tcP, cPL_eq_tcP hp0]

/-! ## 2. The linear bound -/

theorem chiP_bd (p r : Nat) : (chiP p r).natAbs ≤ 1 := by
  unfold chiP
  by_cases h0 : r % p = 0
  · rw [if_pos h0]; decide
  · rw [if_neg h0]
    by_cases h1 : (r % p) ^ ((p - 1) / 2) % p = 1
    · rw [if_pos h1]; decide
    · rw [if_neg h1]; decide

theorem P41_bdP (u v : Nat) : (P41 u v).natAbs ≤ 1 := by
  unfold P41
  by_cases h : u % 2 = 1 ∧ v % 2 = 0 ∧ (u + v) % 4 = 1
  · rw [if_pos h]; decide
  · rw [if_neg h]; decide

theorem TP_bd (p r s : Nat) : (TP p r s).natAbs ≤ 1 := by
  unfold TP CP
  rw [Int.natAbs_mul]
  have h1 := P41_bdP (r % 4) (s % 4)
  have h2 := chiP_bd p (((r % p) * (r % p) + (s % p) * (s % p)) % p)
  calc _ ≤ 1 * 1 := Nat.mul_le_mul h1 h2
    _ = 1 := rfl

/-- The inner sum for a fixed `a`, for any weight `V` with `|V| ≤ 1`. -/
theorem innerP_bd (V : Int → Int → Int) (hV : ∀ a b, (V a b).natAbs ≤ 1) (n : Nat) (a : Int) :
    (zbx41 (fun b => if a * a + b * b = (n : Int) then V a b * a else 0) n).natAbs ≤
      if a * a ≤ (n : Int) then 3 * a.natAbs else 0 := by
  by_cases ha : a * a ≤ (n : Int)
  · rw [if_pos ha, zbx41_split3]
    have hb : ∀ b : Int, (if a * a + b * b = (n : Int) then V a b * a else 0).natAbs ≤ a.natAbs :=
      fun b => by
        by_cases h : a * a + b * b = (n : Int)
        · rw [if_pos h, Int.natAbs_mul]
          calc (V a b).natAbs * a.natAbs ≤ 1 * a.natAbs := Nat.mul_le_mul_right _ (hV a b)
            _ = a.natAbs := Nat.one_mul _
        · rw [if_neg h]; exact Nat.zero_le _
    have h1 := hb 0
    have h2 : (chIsum (fun i => if a * a + ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) then
        V a ((i : Int) + 1) * a else 0) n).natAbs ≤ a.natAbs := by
      rw [cs41_congr (g := fun i => if ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) - a * a then
          V a ((i : Int) + 1) * a else 0) fun i _ => by
        beta_reduce
        by_cases h : a * a + ((i : Int) + 1) * ((i : Int) + 1) = (n : Int)
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]]
      exact one41_bd _ _ (fun i => by
        rw [Int.natAbs_mul]
        calc _ ≤ 1 * a.natAbs := Nat.mul_le_mul_right _ (hV _ _)
          _ = a.natAbs := Nat.one_mul _) n
    have h3 : (chIsum (fun i => if a * a + -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) then
        V a (-((i : Int) + 1)) * a else 0) n).natAbs ≤ a.natAbs := by
      rw [cs41_congr (g := fun i => if ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) - a * a then
          V a (-((i : Int) + 1)) * a else 0) fun i _ => by
        beta_reduce
        have e : -((i : Int) + 1) * -((i : Int) + 1) = ((i : Int) + 1) * ((i : Int) + 1) := by ring
        by_cases h : a * a + ((i : Int) + 1) * ((i : Int) + 1) = (n : Int)
        · rw [if_pos (by rw [e]; exact h), if_pos (by omega)]
        · rw [if_neg (by rw [e]; exact h), if_neg (by omega)]]
      exact one41_bd _ _ (fun i => by
        rw [Int.natAbs_mul]
        calc _ ≤ 1 * a.natAbs := Nat.mul_le_mul_right _ (hV _ _)
          _ = a.natAbs := Nat.one_mul _) n
    have h4 := Int.natAbs_add_le
      ((if a * a + 0 * 0 = (n : Int) then V a 0 * a else 0) + chIsum (fun i =>
        if a * a + ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) then V a ((i : Int) + 1) * a else 0) n)
      (chIsum (fun i => if a * a + -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) then
        V a (-((i : Int) + 1)) * a else 0) n)
    have h5 := Int.natAbs_add_le (if a * a + 0 * 0 = (n : Int) then V a 0 * a else 0)
      (chIsum (fun i => if a * a + ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) then
        V a ((i : Int) + 1) * a else 0) n)
    omega
  · rw [if_neg ha]
    have : zbx41 (fun b => if a * a + b * b = (n : Int) then V a b * a else 0) n = 0 :=
      zbx41_zero fun b _ _ => by
        have := sq_nn41 b
        rw [if_neg (by generalize b * b = B at *; generalize a * a = A at *; omega)]
    rw [this]; exact Nat.le_refl _

/-- **`|cPL p n| ≤ 6n`.** -/
theorem cPL_lin (p n : Nat) : (cPL p n).natAbs ≤ 6 * n := by
  have e : cPL p n = zbx41 (fun a => zbx41 (fun b => if a * a + b * b = (n : Int) then
      TP p (a % (4 * p : Nat)).toNat (b % (4 * p : Nat)).toNat * a else 0) n) n := rfl
  rw [e, zbx41_split3]
  exact c41L_lin_aux n _ (innerP_bd (fun a b => TP p (a % (4 * p : Nat)).toNat (b % (4 * p : Nat)).toNat)
    (fun a b => TP_bd p _ _) n)

/-- **`|cP p n| ≤ 6n`**, i.e. `CBd (cP p) 6`. -/
theorem cP_bd {p : Nat} (hp0 : 0 < p) : CBd (cP p) 6 := fun m => by
  rw [cP_eq_L hp0]; exact cPL_lin p (m + 1)

/-! ## 3. The coefficients of `L(y² = x³ − p²x, s)` -/

open TDLean.Factor.EuclidLoop (IsPrime) in
/-- **`cP p (m+1) = aₘ₊₁(y² = x³ − p²x)`** for every odd prime `p`. -/
theorem cP_eq_aN {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (m : Nat) :
    cP p (m + 1) = CF.aN (CF.Wp p) (m + 1) := by
  unfold cP
  rw [CF.aN_Wp_chiP hp h3 (Nat.succ_pos m)]

end TDLean.Millennium.BSD.MCx
