/-
  TDLean.Millennium.BSDCubeDer3 -- **the generic certificate `Λ_p'(1)` apart from `0` for `x³ + y³ = p`,
  `p ≡ 4, 7, 8 (mod 9)` prime** (choice-free `L'(E, 1) ≠ 0`, part 3).

  With `4k + 1 = Ec p = −27p²` (`y² + y = x³ + k`, the minimal model of `x³ + y³ = p`), `aₙ = CF.aN (WXc k)`:
  * **`thetaFE_derC`**, **`thetaFE_derK`**: the theta transformation of `thetaG χ̃_{4k+1} = 2aₙ` with root
    number **`ε = −1`**, at the scale `scC p` (`p ≡ 4, 8 (mod 9)`, conductor `27p²`) resp. `scK p`
    (`p ≡ 7 (mod 9)`, conductor `9p²`) (`thetaFE_X`, the root number `rootCS_prime`, the box modulus `QX_ECS`);
  * `ThOKX`: the theta table of `χ̃_{Ec p}` on a small `(mod 3)` box (as `BSDCubeCert.ThOK`, for any `E`),
    `a_kX_bd`: `|aₙ| ≤ 12n` (`SXT.tX_bd`);
  * `GQ.ValidC`, `GQ.ValidK`: decidable conditions giving the enclosures `GQ.Ok` of `e^{±ℓ}` at `scC p`, `scK p`;
  * **`cube_der_apartC`**, **`cube_der_apartK`**: from valid data, the tables (`TabsE`), the theta table and
    the rational check `T ≤ CcE …`, `Λ_p'(1) = LamPED sc (−1) aₙ (1)` is apart from `0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDer2
import TDLean.Millennium.BSDCube2Cert
import TDLean.Millennium.BSDAdelCubeAll2
import TDLean.Millennium.BSDAdelCube

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. The root number `−1` and the scale -/

theorem ECS_Ec (p : ℕ) : ECS 0 p = Ec p := by
  show -((3 ^ v3E 0 * (p * p) : ℕ) : ℤ) = -(27 * ((p : ℤ) * p))
  rw [show v3E 0 = 3 from rfl]; push_cast; ring

theorem tcond_primeD {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) : tcond p = p := by
  have h := tcond_peel (n := p) (l := p) (e := 1) (m := 1) (by omega)
    (lf_eq (by omega) (by omega) (dvd_refl p) (small_ndvd_p1 hp)) (le_refl 1) (by ring)
    (fun h => by have := Nat.le_of_dvd (by decide) h; omega) (by decide)
  rw [h, if_pos h5, tcond_one, Nat.mul_one]

theorem cubefree_primeD {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) : ∀ l, IsPrime l → ¬ l ^ 3 ∣ p := fun l hl hd => by
  rcases hp.2 l (Nat.dvd_trans (dvd_pow_self l (by decide)) hd) with e | e
  · have := hl.1; omega
  · subst e
    have h := Nat.le_of_dvd (by omega) hd
    have h1 : l * 2 ≤ l * l := Nat.mul_le_mul_left l (by omega)
    have h2 : l * l * 2 ≤ l * l * l := Nat.mul_le_mul_left _ (by omega)
    have e3 : l ^ 3 = l * l * l := by ring
    rw [e3] at h
    generalize l * l = X at h1 h2 h
    generalize X * l = Y at h2 h
    omega

/-- `k₃ = true` (the `κ = 1 + 2ω` class, conductor `9p²`) exactly for `p ≡ 2, 7 (mod 9)`. -/
theorem k3_primeD {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) :
    k3cb (cCS 0 p) 0 = true ↔ (p % 9 = 2 ∨ p % 9 = 7) := by
  have hp3 : p % 3 ≠ 0 := fun h => by
    rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
  have hc : cCS 0 p = e9 ((p * p : ℕ) : ℤ) % 3 := by unfold cCS; rw [pow_zero, Nat.one_mul]
  have he : e9 ((p * p : ℕ) : ℤ) = e9 (((p % 9) * (p % 9) % 9 : ℕ) : ℤ) := by
    have hN : (p * p) % 9 = ((p % 9) * (p % 9) % 9) % 9 := by rw [Nat.mod_mod, ← Nat.mul_mod]
    generalize p * p = X at hN ⊢
    generalize (p % 9) * (p % 9) % 9 = Y at hN ⊢
    have hZ : (X : ℤ) % 9 = (Y : ℤ) % 9 := by omega
    unfold e9; rw [hZ]
  rw [hc, he]
  have hr : p % 9 < 9 := Nat.mod_lt _ (by decide)
  generalize hR : p % 9 = r at hr ⊢
  have hp3' : r % 3 ≠ 0 := by rw [← hR]; intro h; exact hp3 (by omega)
  have key : ∀ r, r < 9 → r % 3 ≠ 0 →
      (k3cb (e9 ((r * r % 9 : ℕ) : ℤ) % 3) 0 = true ↔ (r = 2 ∨ r = 7)) := by decide +kernel
  exact key r hr hp3'

section FE

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hp h5 hk

theorem ECS_k : 4 * k + 1 = ECS 0 p := hk.trans (ECS_Ec p).symm

theorem sf6_kD : SF6 (4 * k + 1).natAbs := by
  have hp2 : p % 2 = 1 := prime_odd hp (by omega)
  rw [ECS_k hp h5 hk]
  exact sf6_ECS (by omega) (cubefree_primeD hp h5)  0

theorem QX_kD : 3 ^ e3X (4 * k + 1) * tcond (4 * k + 1).natAbs = p * 3 := by
  have hp2 : p % 2 = 1 := prime_odd hp (by omega)
  have hp3 : p % 3 ≠ 0 := fun h => by
    rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
  rw [ECS_k hp h5 hk, QX_ECS (by omega) hp2 hp3 0]
  unfold QCS
  rw [if_pos rfl, Nat.one_mul, show bCS 0 = 0 from rfl, show e3c 0 = 1 from rfl, pow_one, tcond_primeD hp h5,
    Nat.mul_comm]

theorem k3X_kD : k3X (4 * k + 1) = true ↔ (p % 9 = 2 ∨ p % 9 = 7) := by
  have hp2 : p % 2 = 1 := prime_odd hp (by omega)
  have hp3 : p % 3 ≠ 0 := fun h => by
    rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
  rw [ECS_k hp h5 hk, (cls_ECS (by omega) hp2 hp3 0).2.2.1]
  exact k3_primeD hp h5

/-- The root number of `thetaFE_X` is `rootCS 0 0 p`. -/
theorem eps_kD {ε : ℤ}
    (hεu : (ε : ZW) = s3X (4 * k + 1) * lam3X (4 * k + 1) (tW (4 * k + 1)) * lamTm (4 * k + 1) (f3X (4 * k + 1))) :
    ε = rootCS 0 0 p := by
  have hp2 : p % 2 = 1 := prime_odd hp (by omega)
  have hp3 : p % 3 ≠ 0 := fun h => by
    rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
  rw [ECS_k hp h5 hk, epsX_CS (by omega) hp2 hp3 0] at hεu
  have := congrArg ZW.re hεu
  rwa [re_intCast, re_intCast] at this

/-- **The theta transformation with root number `−1`** at `scC p`, `p ≡ 4, 8 (mod 9)`. -/
theorem thetaFE_derC (h9 : p % 9 = 4 ∨ p % 9 = 8) :
    ThetaFEPE (scC p h5) (-1) (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) := by
  obtain ⟨ε, -, hεu, F⟩ := thetaFE_X k (sf6_kD hp h5 hk)
  have hε : ε = -1 := by
    rw [eps_kD hp h5 hk hεu, (rootCS_prime hp h5).1, if_neg (by omega)]
  subst hε
  have hk3 : k3X (4 * k + 1) = false := by
    cases h : k3X (4 * k + 1)
    · rfl
    · exact absurd ((k3X_kD hp h5 hk).1 h) (by omega)
  refine F (scC p h5) (fun _ => ?_) (fun h => absurd (hk3.symm.trans h) (by decide))
  rw [QX_kD hp h5 hk]
  exact ellC_eq (by omega)

/-- **The theta transformation with root number `−1`** at `scK p`, `p ≡ 7 (mod 9)`. -/
theorem thetaFE_derK (h9 : p % 9 = 7) :
    ThetaFEPE (scK p h5) (-1) (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) := by
  obtain ⟨ε, -, hεu, F⟩ := thetaFE_X k (sf6_kD hp h5 hk)
  have hε : ε = -1 := by
    rw [eps_kD hp h5 hk hεu, (rootCS_prime hp h5).1, if_neg (by omega)]
  subst hε
  have hk3 : k3X (4 * k + 1) = true := (k3X_kD hp h5 hk).2 (Or.inr h9)
  refine F (scK p h5) (fun h => absurd (hk3.symm.trans h) (by decide)) (fun _ => ?_)
  rw [QX_kD hp h5 hk]
  exact ellK_eq (by omega)

end FE

/-! ## 2. The theta table and the coefficients -/

/-- The theta coefficient of `χ̃_E` on the small `(mod 3)` box. -/
def thScX (E : ℤ) (n : ℕ) : ℤ :=
  tcBox (mb3c n) (fun i j => tsW n (fun x y => trW (psiG (chiX E) ⟨x, y⟩)) (3 * i + 1) (3 * j))

/-- The kernel-checkable statement for one table entry. -/
abbrev ThOKX (E : ℤ) (tbl : List ℤ) (m : ℕ) : Prop :=
  4 * (m + 1) < 3 * ((mbSc (m + 1) + 1) * (mbSc (m + 1) + 1)) ∧ mbSc (m + 1) ≤ m + 1 ∧
    thScX E (m + 1) = 2 * tbl.getD m 0

theorem ThOKX.theta {E : ℤ} {tbl : List ℤ} {m : ℕ} (h : ThOKX E tbl m) :
    thetaG (chiX E) (m + 1) = 2 * tbl.getD m 0 := by
  rw [thetaG_smallG (chiX E) h.1 h.2.1, tcBox_three (M3 := mb3c (m + 1)) _ h.1 (by unfold mb3c; omega)]
  exact h.2.2

/-- `|aₙ(y² + y = x³ + k)| ≤ 12n`. -/
theorem a_kX_bd (k : ℤ) : CBd (CF.aN (SX.WXc k)) 12 := fun m => by
  have h := SXT.tX_bd k m
  rw [(SXT.L_WX_cont k).1 m, Int.natAbs_mul] at h
  have : (2 : ℤ).natAbs = 2 := rfl
  rw [this] at h
  omega

theorem a_of_ThOKX {k : ℤ} {tbl : List ℤ} {m : ℕ} (h : ThOKX (4 * k + 1) tbl m) :
    CF.aN (SX.WXc k) (m + 1) = tbl.getD m 0 := by
  have h1 := h.theta
  have h2 := (SXT.L_WX_cont k).1 m
  omega

/-! ## 3. The enclosures of `e^{±ℓ}` from decidable conditions -/

/-- The decidable conditions at `scC p` (`32 e^{2ℓ} = 27p²`). -/
structure GQValidC (p : ℕ) (h5 : 5 ≤ p) (g : GQ) : Prop where
  hEh0 : 0 < g.eH.num
  hEh : Q.Le (invSucc 31 * mq (27 * (p * p))) (g.eH * g.eH)
  hFl : Q.Le (g.fL * g.eH) 1
  hFh0 : 0 < g.fH.num
  hFh : Q.Le (qNi p h5 * mq 32) (g.fH * g.fH)
  hEl : Q.Le (g.eL * g.fH) 1
  eL0 : Q.Le 0 g.eL
  eH0 : Q.Le 0 g.eH
  fL0 : Q.Le 0 g.fL
  fH0 : Q.Le 0 g.fH
  hinv : Q.Le (invSucc g.Ki) (blo17 * g.fL)

/-- The decidable conditions at `scK p` (`32 e^{2ℓ} = 9p²`). -/
structure GQValidK (p : ℕ) (h5 : 5 ≤ p) (g : GQ) : Prop where
  hEh0 : 0 < g.eH.num
  hEh : Q.Le (invSucc 31 * mq (9 * (p * p))) (g.eH * g.eH)
  hFl : Q.Le (g.fL * g.eH) 1
  hFh0 : 0 < g.fH.num
  hFh : Q.Le (qNiK2 p h5 * mq 32) (g.fH * g.fH)
  hEl : Q.Le (g.eL * g.fH) 1
  eL0 : Q.Le 0 g.eL
  eH0 : Q.Le 0 g.eH
  fL0 : Q.Le 0 g.fL
  fH0 : Q.Le 0 g.fH
  hinv : Q.Le (invSucc g.Ki) (blo17 * g.fL)

theorem GQValidC.ok {p : ℕ} {h5 : 5 ≤ p} {g : GQ} (V : GQValidC p h5 g) : g.Ok (scC p h5) := by
  have hE := E_leG h5 V.hEh0 V.hEh
  have hF := F_leG h5 V.hFh0 V.hFh
  exact ⟨hE, E_geG hF V.hEl V.eL0, hF, exp_neg_lo hE V.hFl V.fL0, V.eL0, V.eH0, V.fL0, V.fH0, V.hinv⟩

theorem GQValidK.ok {p : ℕ} {h5 : 5 ≤ p} {g : GQ} (V : GQValidK p h5 g) : g.Ok (scK p h5) := by
  have hE := E_leK2 h5 V.hEh0 V.hEh
  have hF := F_leK2 h5 V.hFh0 V.hFh
  exact ⟨hE, R.le_of_le_of_eqv (exp_neg_lo hF V.hEl V.eL0)
    (R.exp_respects (RE.eqv [(scK p h5).ℓ] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qringP)),
    hF, exp_neg_lo hE V.hFl V.fL0, V.eL0, V.eH0, V.fL0, V.fH0, V.hinv⟩

/-! ## 4. The certificates -/

section Cert

variable {p : ℕ} (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hk

/-- **The certificate at `scC p`** (`p ≡ 4, 8 (mod 9)`): `Λ_p'(1)` is apart from `0`. -/
def cube_der_apartC {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B) {g : GQ} (V : GQValidC p h5 g) {a b : ℕ} {e0 : Q}
    (hG : R.Le (GkE g 1) (R.ofQ (rr a b))) (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE (scC p h5) 0))))
    (he00 : Q.Le 0 e0) {kk : ℕ} {U L : List Q} {M : ℕ} (ht : TabsE g (rr a b) e0 kk U L M) (A : List ℤ)
    (N0 : ℕ) (hNM : N0 ≤ M) (htb : ∀ m, m < N0 + 1 → ThOKX (Ec p) A m) {T : Q}
    (hC : Q.Le T (CcE g a b 12 U L A N0)) {d : ℕ} (hT : Q.Le (invSucc d) (T + T)) :
    Apart0 (LamPED (scC p h5) (-1) (CF.aN (SX.WXc k)) hb oneB) :=
  apart_of_re (d := d) (R.le_trans (R.ofQ_le hT) (LamPED_one_geE (scC p h5) g V.ok (CF.aN (SX.WXc k)) hb hG he0 he00
    ht A N0 hNM (fun m hm => Int.le_of_eq (a_of_ThOKX (k := k) (by rw [hk]; exact htb m hm)).symm) (a_kX_bd k) hC))

/-- **The certificate at `scK p`** (`p ≡ 7 (mod 9)`): `Λ_p'(1)` is apart from `0`. -/
def cube_der_apartK {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B) {g : GQ} (V : GQValidK p h5 g) {a b : ℕ} {e0 : Q}
    (hG : R.Le (GkE g 1) (R.ofQ (rr a b))) (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE (scK p h5) 0))))
    (he00 : Q.Le 0 e0) {kk : ℕ} {U L : List Q} {M : ℕ} (ht : TabsE g (rr a b) e0 kk U L M) (A : List ℤ)
    (N0 : ℕ) (hNM : N0 ≤ M) (htb : ∀ m, m < N0 + 1 → ThOKX (Ec p) A m) {T : Q}
    (hC : Q.Le T (CcE g a b 12 U L A N0)) {d : ℕ} (hT : Q.Le (invSucc d) (T + T)) :
    Apart0 (LamPED (scK p h5) (-1) (CF.aN (SX.WXc k)) hb oneB) :=
  apart_of_re (d := d) (R.le_trans (R.ofQ_le hT) (LamPED_one_geE (scK p h5) g V.ok (CF.aN (SX.WXc k)) hb hG he0 he00
    ht A N0 hNM (fun m hm => Int.le_of_eq (a_of_ThOKX (k := k) (by rw [hk]; exact htb m hm)).symm) (a_kX_bd k) hC))

end Cert

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_derC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_derC

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_derK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_derK

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.a_kX_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.a_kX_bd

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.ThOKX.theta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.ThOKX.theta

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartC

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartK
