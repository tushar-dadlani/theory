import TDLean.Millennium.BSDpThetaGlue
import TDLean.Constructive.CxBSD17Q4
import TDLean.Constructive.CxBSDpFt

/-!
# Quartic twists, theta side: the Poisson transformation of a lattice sum with an arbitrary weight
table, choice-free

For a modulus `N = 4p = P + 1` and any table `U : (ℤ/N)² → {−1, 0, 1}`, the lattice sum
`LatP p U t = Σ_{(a,b) ∈ ℤ²} U(a, b) a e^{−π(a²+b²)eᵗ}` (`CxBSDpDefs`) is a `q`-series in the
Mellin variable: with `c(n) = cUP N U n = Σ_{a²+b²=n} U(a, b) a`,

* `Phi_latU`: `Φ_c(v) = Σ c(n) e^{−βn eᵛ} = LatP p U (v − (3/2) log 2)`, for any table `|U| ≤ 1`
  (the argument of `BSDnTheta2.Phi_latN`, which never used the shape of the table);
* `cUP_lin`: `|cUP N U n| ≤ 6n` for `|U| ≤ 1` (as `Cx.c17_lin`), so `CBd (cUP N U) 6`.

The residue-class transformations (`Cx.Ecl41_transform`, `Cx.Ocl41_transform`, generic in the
modulus) and the exchange of finite sums (`Cx.ftAP`) give, with no hypothesis on `U`,

* `LatU_transform`: `LatP p U (−u − log N) = e^{(3/2)(u − log N)} e^{(1/2)(u − log N)} N(−i) ·
  Σ_{k,l<N} Û(k, l) O_k(u − log N) E_l(u − log N)` with the complex finite Fourier transform
  `Û(k, l) = Σ_{r,s<N} U(r, s) e(kr/N) e(ls/N)` (`Uh`);

and each product `O_k E_l` is the lattice sum of the indicator table of `(k, l)` (`lat_ind`), again a
`q`-series. Hence, without any Gauss-sum identity:

* **`PhiU_feq`**: for `Ψ_c(u) = Φ_c(u − log p)` and `Ψ'_{kl}(u) = Φ_{c_{kl}}(u − log 2p)`
  (`c_{kl} = cUP N 1_{(k,l)}`),

      Ψ_c(−u) = e^{2u} Σ_{k,l<N} κ_{kl} Ψ'_{kl}(u),   κ_{kl} = e^{−log 2 − 2 log N} N(−i) Û(k, l).

  This is the two-table form of the theta transformation: it is all the Mellin argument needs for
  the entire continuation (`BSDQMellin`). Identifying `Σ κ_{kl} Ψ'_{kl}` with `ε Ψ_c` (the functional
  equation with a root number) would need the Gauss-sum identity `Û = λ·Ǔ`; it is not used here.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.QTh

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.MCx

set_option linter.unusedSimpArgs false

/-! ## The `q`-series of a lattice sum with an arbitrary table -/

/-- **`Φ_c(v)` is the lattice sum of any table `|U| ≤ 1`** whose lattice coefficient is `c`. -/
theorem Phi_latU {p : Nat} (hp0 : 0 < p) {U : Nat → Nat → Int}
    (hU : ∀ r, r < 4 * p → ∀ s, s < 4 * p → (U r s).natAbs ≤ 1) {c : Nat → Int}
    (hcc : ∀ m, c (m + 1) = cUP (4 * p) U (m + 1)) {B : Nat}
    (hc : CBd c B) (v : R) : Eqv (Phi c hc v) (LatP p U (tU41 v)) := by
  have hN : 0 < 4 * p := by omega
  have hT := dUP hN U hU v
  have hT1 : DBound (fun m => g41 (cUP (4 * p) U) (lamU v) (m + 1)) _ 0 := dbound_succ hT
  rw [LatP_N]
  refine eqv_trans ?_ (eqv_symm (Lat_qP hN U hU v hT))
  refine eqv_trans (dLim_congr _ hT1 fun m => ?_) ?_
  · show Eqv (ofZ (c (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp v)))
      (ofZ (cUP (4 * p) U (m + 1)) * ofR (R.exp (-(R.ofQ (mq (m + 1)) * lamU v))))
    rw [hcc]
    refine mul_respects (eqv_refl _) (eqv_trans (exp_respects (neg_ofR_eqv _)) (eqv_trans (exp_ofR _)
      (ofR_respects' (R.exp_respects (R.neg_respects ?_)))))
    refine R.eqv_trans (R.mul_respects (expLb m) (R.eqv_refl _)) ?_
    exact RE.eqv [R.exp lB, R.exp v] (e1 := .mul (.mul (.var 0) (.const (mq (m + 1)))) (.var 1))
      (e2 := .mul (.const (mq (m + 1))) (.mul (.var 0) (.var 1))) fun v => by qring
  · refine eqv_symm (eqv_trans (dLim_succ hT hT1) (eqv_trans (add_respects ?_ (eqv_refl _)) (zero_add' _)))
    show Eqv (ofZ (cUP (4 * p) U 0) * _) _
    rw [cUP_zero]; exact CF.ofZ_zero_mul _

/-! ## The linear bound `|cUP N U n| ≤ 6n` -/

/-- The inner sum of `cUP` for a fixed `a`. -/
theorem innerU_bd {N : Nat} (hN : 0 < N) {U : Nat → Nat → Int}
    (hU : ∀ r, r < N → ∀ s, s < N → (U r s).natAbs ≤ 1) (n : Nat) (a : Int) :
    (zbx41 (fun b => if a * a + b * b = (n : Int) then U (mdP N a) (mdP N b) * a else 0) n).natAbs ≤
      if a * a ≤ (n : Int) then 3 * a.natAbs else 0 := by
  have hU' : ∀ x y : Int, (U (mdP N x) (mdP N y)).natAbs ≤ 1 := fun x y =>
    hU _ (mdP_lt hN x) _ (mdP_lt hN y)
  by_cases ha : a * a ≤ (n : Int)
  · rw [if_pos ha, zbx41_split3]
    have hb : ∀ b : Int, (if a * a + b * b = (n : Int) then U (mdP N a) (mdP N b) * a else 0).natAbs ≤
        a.natAbs := fun b => by
      by_cases h : a * a + b * b = (n : Int)
      · rw [if_pos h, Int.natAbs_mul]
        calc (U (mdP N a) (mdP N b)).natAbs * a.natAbs ≤ 1 * a.natAbs := Nat.mul_le_mul_right _ (hU' a b)
          _ = a.natAbs := Nat.one_mul _
      · rw [if_neg h]; exact Nat.zero_le _
    have h1 := hb 0
    have h2 : (chIsum (fun i => if a * a + ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) then
        U (mdP N a) (mdP N ((i : Int) + 1)) * a else 0) n).natAbs ≤ a.natAbs := by
      rw [cs41_congr (g := fun i => if ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) - a * a then
          U (mdP N a) (mdP N ((i : Int) + 1)) * a else 0) fun i _ => by
        beta_reduce
        by_cases h : a * a + ((i : Int) + 1) * ((i : Int) + 1) = (n : Int)
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]]
      exact one17_bd _ _ (fun i => by
        rw [Int.natAbs_mul]
        calc _ ≤ 1 * a.natAbs := Nat.mul_le_mul_right _ (hU' _ _)
          _ = a.natAbs := Nat.one_mul _) n
    have h3 : (chIsum (fun i => if a * a + -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) then
        U (mdP N a) (mdP N (-((i : Int) + 1))) * a else 0) n).natAbs ≤ a.natAbs := by
      rw [cs41_congr (g := fun i => if ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) - a * a then
          U (mdP N a) (mdP N (-((i : Int) + 1))) * a else 0) fun i _ => by
        beta_reduce
        have e : -((i : Int) + 1) * -((i : Int) + 1) = ((i : Int) + 1) * ((i : Int) + 1) := by ring
        by_cases h : a * a + ((i : Int) + 1) * ((i : Int) + 1) = (n : Int)
        · rw [if_pos (by rw [e]; exact h), if_pos (by omega)]
        · rw [if_neg (by rw [e]; exact h), if_neg (by omega)]]
      exact one17_bd _ _ (fun i => by
        rw [Int.natAbs_mul]
        calc _ ≤ 1 * a.natAbs := Nat.mul_le_mul_right _ (hU' _ _)
          _ = a.natAbs := Nat.one_mul _) n
    have h4 := Int.natAbs_add_le
      ((if a * a + 0 * 0 = (n : Int) then U (mdP N a) (mdP N 0) * a else 0) +
        chIsum (fun i => if a * a + ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) then
          U (mdP N a) (mdP N ((i : Int) + 1)) * a else 0) n)
      (chIsum (fun i => if a * a + -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) then
        U (mdP N a) (mdP N (-((i : Int) + 1))) * a else 0) n)
    have h5 := Int.natAbs_add_le (if a * a + 0 * 0 = (n : Int) then U (mdP N a) (mdP N 0) * a else 0)
      (chIsum (fun i => if a * a + ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) then
        U (mdP N a) (mdP N ((i : Int) + 1)) * a else 0) n)
    omega
  · rw [if_neg ha]
    have : zbx41 (fun b => if a * a + b * b = (n : Int) then U (mdP N a) (mdP N b) * a else 0) n = 0 :=
      zbx41_zero fun b _ _ => by
        have := sq_nn41 b
        rw [if_neg (by generalize b * b = B at *; generalize a * a = A at *; omega)]
    rw [this]; exact Nat.le_refl _

/-- **`|cUP N U n| ≤ 6n`** for every table `|U| ≤ 1`. -/
theorem cUP_lin {N : Nat} (hN : 0 < N) {U : Nat → Nat → Int}
    (hU : ∀ r, r < N → ∀ s, s < N → (U r s).natAbs ≤ 1) (n : Nat) : (cUP N U n).natAbs ≤ 6 * n := by
  unfold cUP
  rw [zbx41_split3]
  exact c17_lin_aux n _ (innerU_bd hN hU n)

theorem cUP_CBd {N : Nat} (hN : 0 < N) {U : Nat → Nat → Int}
    (hU : ∀ r, r < N → ∀ s, s < N → (U r s).natAbs ≤ 1) : CBd (cUP N U) 6 := fun m =>
  cUP_lin hN hU (m + 1)

/-! ## Indicator tables -/

/-- The indicator table of the residue pair `(k, l)`. -/
def indT (k l : Nat) (r s : Nat) : Int := if r = k ∧ s = l then 1 else 0

theorem indT_bd (k l r s : Nat) : (indT k l r s).natAbs ≤ 1 := by
  unfold indT; split <;> decide

theorem esum_zero_of {F : Nat → Cx} : ∀ {N : Nat}, (∀ k, k < N → Eqv (F k) (ofR (R.ofQ 0))) →
    Eqv (esum F N) (ofR (R.ofQ 0))
  | 0, _ => eqv_refl _
  | N + 1, h => eqv_trans (add_respects (esum_zero_of fun k hk => h k (by omega)) (h N (by omega)))
      (zero_add' _)

/-- A finite sum with a single nonzero term. -/
theorem esum_one_at {F : Nat → Cx} {l : Nat} : ∀ {N : Nat}, l < N →
    (∀ k, k < N → k ≠ l → Eqv (F k) (ofR (R.ofQ 0))) → Eqv (esum F N) (F l)
  | 0, hl, _ => absurd hl (Nat.not_lt_zero _)
  | N + 1, hl, h => by
    rcases Nat.lt_or_ge l N with hlN | hlN
    · exact eqv_trans (add_respects (esum_one_at hlN (fun k hk hkl => h k (by omega) hkl))
        (h N (by omega) (by omega))) (eqv_symm (add_zero' _))
    · have e : l = N := by omega
      subst e
      exact eqv_trans (add_respects (esum_zero_of (fun k hk => h k (by omega) (by omega)))
        (eqv_refl _)) (zero_add' _)

/-- **`O_k E_l` is the lattice sum of the indicator table of `(k, l)`.** -/
theorem lat_ind {p k l : Nat} (hk : k < 4 * p) (hl : l < 4 * p) (t : R) :
    Eqv (LatP p (indT k l) t) (Ocl41 (4 * p - 1) k t * Ecl41 (4 * p - 1) l t) := by
  unfold LatP
  refine eqv_trans (esum_one_at hk fun r _ hr => esum_zero_of fun s _ => ?_) ?_
  · rw [show indT k l r s = 0 from if_neg (fun h => hr h.1)]; exact CF.ofZ_zero_mul _
  · refine eqv_trans (esum_one_at hl fun s _ hs => ?_) ?_
    · rw [show indT k l k s = 0 from if_neg (fun h => hs h.2)]; exact CF.ofZ_zero_mul _
    · rw [show indT k l k l = 1 from if_pos ⟨rfl, rfl⟩]; exact ofZ_one_mul41 _

/-! ## The transformation of the lattice sum -/

/-- The complex finite Fourier transform `Û(k, l) = Σ_{r,s<N} U(r, s) e(kr/N) e(ls/N)`, `N = P + 1`. -/
def Uh (P : Nat) (U : Nat → Nat → Int) (k l : Nat) : Cx :=
  esum (fun r => esum (fun s => ofZ (U r s) * (eQ P (k * r) * eQ P (l * s))) (P + 1)) (P + 1)

/-- **The Poisson transformation of `LatP p U`, any table**:
`LatP p U (−u − log N) = e^{(3/2)(u − log N)} e^{(1/2)(u − log N)} N(−i) Σ_{k,l} Û(k, l) O_k E_l`. -/
theorem LatU_transform {p P : Nat} (hP : 4 * p = P + 1) (U : Nat → Nat → Int) (u : R) :
    Eqv (LatP p U (-u + -R.lnat P))
      (((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat P))) *
        ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat P)))) * (ofR (R.ofQ (mq (P + 1))) * -I)) *
        esum (fun k => esum (fun l => Uh P U k l *
          (Ocl41 P k (u + -R.lnat P) * Ecl41 P l (u + -R.lnat P))) (P + 1)) (P + 1)) := by
  unfold LatP
  rw [hP, Nat.add_sub_cancel]
  exact ftAP P (fun r s => ofZ (U r s)) (fun r => Ocl41 P r (-u + -R.lnat P))
    (fun s => Ecl41 P s (-u + -R.lnat P)) (fun k => Ocl41 P k (u + -R.lnat P))
    (fun l => Ecl41 P l (u + -R.lnat P)) _ _ (fun r hr => Ocl41_transform P r hr u)
    (fun s hs => Ecl41_transform P s hs u)

/-! ## The constants -/

/-- `e^{−log 2 − 2 log N}`, the exponent left after `e^{(3/2)(u' − log N)} e^{(1/2)(u' − log N)}`
with `u' = u − (1/2) log 2`. -/
abbrev KKq (P : Nat) : R := -R.lnat 1 + -(R.ofQ (mq 2) * R.lnat P)

/-- `κ = e^{−log 2 − 2 log N} N(−i)`. -/
def Kc (P : Nat) : Cx := ofR (R.exp (KKq P)) * (ofR (R.ofQ (mq (P + 1))) * -I)

/-- **The dual weights** `κ_{kl} = e^{−log 2 − 2 log N} N(−i) Û(k, l)`. -/
def kap (P : Nat) (U : Nat → Nat → Int) (k l : Nat) : Cx := Kc P * Uh P U k l

theorem constQ (u : R) (P : Nat) (Nc S : Cx) :
    Eqv (((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat P))) *
        ofR (R.exp (R.ofQ (invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat P)))) * Nc) * S)
      (exp (ofR (R.ofQ (mq 2) * u)) * ((ofR (R.exp (KKq P)) * Nc) * S)) := by
  have e1 : R.Eqv (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat P)) *
      R.exp (R.ofQ (invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat P)))
      (R.exp (R.ofQ (mq 2) * u) * R.exp (KKq P)) := by
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))
    exact RE.eqv [u, R.lnat 1, R.lnat P]
      (e1 := .add (.mul (.const (mq 3 * invSucc 1)) (.add (.add (.var 0) (.neg (.mul (.const (invSucc 1))
          (.var 1)))) (.neg (.var 2))))
        (.mul (.const (invSucc 1)) (.add (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1))))
          (.neg (.var 2)))))
      (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.add (.neg (.var 1)) (.neg (.mul (.const (mq 2))
        (.var 2))))) fun v => by qrc
  refine eqv_trans (mul_respects (mul_respects (eqv_trans (eqv_symm (ofR_mul' _ _))
    (eqv_trans (ofR_respects' e1) (ofR_mul' _ _))) (eqv_refl _)) (eqv_refl _)) ?_
  refine eqv_trans ?_ (mul_respects (eqv_symm (exp_ofR _)) (eqv_refl _))
  exact CE.eqv [ofR (R.exp (R.ofQ (mq 2) * u)), ofR (R.exp (KKq P)), Nc, S]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
    (e2 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3))) (fun v => by cering)
    (fun v => by cering)

/-! ## The two-table theta transformation -/

/-- The coefficient table of the indicator of `(k, l)`. -/
abbrev csI (p k l : Nat) : Nat → Int := cUP (4 * p) (indT k l)

theorem csI_bd (p k l : Nat) (hp : 0 < p) : CBd (csI p k l) 6 :=
  cUP_CBd (by omega) fun r _ s _ => indT_bd k l r s

/-- **The two-table theta transformation, any table `|U| ≤ 1`**: with `Ψ_c(u) = Φ_c(u − log p)`,
`Ψ_c(−u) = e^{2u} Σ_{k,l<N} κ_{kl} Φ_{c_{kl}}(u − log 2p)`. -/
theorem PhiU_feq {p P : Nat} (hp : 1 ≤ p) (hP : 4 * p = P + 1) {U : Nat → Nat → Int}
    (hU : ∀ r, r < 4 * p → ∀ s, s < 4 * p → (U r s).natAbs ≤ 1) {c : Nat → Int}
    (hcc : ∀ m, c (m + 1) = cUP (4 * p) U (m + 1)) {B : Nat} (hc : CBd c B) (u : R) :
    Eqv (Phi c hc (-u + -R.lnat (p - 1)))
      (exp (ofR (R.ofQ (mq 2) * u)) * esum (fun k => esum (fun l => kap P U k l *
        Phi (csI p k l) (csI_bd p k l (by omega)) (u + -R.lnat (2 * p - 1))) (P + 1)) (P + 1)) := by
  have hp0 : 0 < p := by omega
  have hL4 : R.Eqv (R.lnat P) (R.lnat 1 + R.lnat 1 + R.lnat (p - 1)) := by
    have h := l4pP hp
    rwa [show 4 * p - 1 = P by omega] at h
  have hL2 : R.Eqv (R.lnat 1 + R.lnat (p - 1)) (R.lnat (2 * p - 1)) := by
    have h := lnat_add 1 (p - 1)
    rwa [show (1 + 1) * (p - 1 + 1) - 1 = 2 * p - 1 by omega] at h
  have a1 : R.Eqv (tU41 (-u + -R.lnat (p - 1))) (-(u + -(R.ofQ (invSucc 1) * R.lnat 1)) + -R.lnat P) := by
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hL4)))
    exact RE.eqv [u, R.lnat 1, R.lnat (p - 1)]
      (e1 := .add (.add (.add (.neg (.var 0)) (.neg (.var 2))) (.neg (.mul (.const (mq 5 * invSucc 1))
        (.var 1)))) (.var 1))
      (e2 := .add (.neg (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1)))))
        (.neg (.add (.add (.var 1) (.var 1)) (.var 2))))
      fun v => by qrc
  have a2 : R.Eqv (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat P) (tU41 (u + -R.lnat (2 * p - 1))) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects hL4)) ?_
    refine R.eqv_trans ?_ (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _)
      (R.neg_respects hL2)) (R.eqv_refl _)) (R.eqv_refl _))
    exact RE.eqv [u, R.lnat 1, R.lnat (p - 1)]
      (e1 := .add (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1))))
        (.neg (.add (.add (.var 1) (.var 1)) (.var 2))))
      (e2 := .add (.add (.add (.var 0) (.neg (.add (.var 1) (.var 2))))
        (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      fun v => by qrc
  have hPp : P = 4 * p - 1 := by omega
  refine eqv_trans (Phi_latU hp0 hU hcc hc _) (eqv_trans (LatP_resp p U a1) ?_)
  refine eqv_trans (LatU_transform hP U _) ?_
  -- the dual products are `q`-series
  have hX : ∀ k, k < P + 1 → ∀ l, l < P + 1 →
      Eqv (Ocl41 P k (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat P) *
        Ecl41 P l (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat P))
      (Phi (csI p k l) (csI_bd p k l hp0) (u + -R.lnat (2 * p - 1))) := by
    intro k hk l hl
    have h1 := lat_ind (p := p) (by omega : k < 4 * p) (by omega : l < 4 * p)
      (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat P)
    rw [← hPp] at h1
    refine eqv_trans (eqv_symm h1) (eqv_trans (LatP_resp p _ a2) ?_)
    exact eqv_symm (Phi_latU hp0 (fun r _ s _ => indT_bd k l r s) (fun _ => rfl) _ _)
  refine eqv_trans (constQ u P _ _) (mul_respects (eqv_refl _) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (esum_respects' fun k hk => esum_respects' fun l hl =>
    mul_respects (eqv_refl _) (hX k hk l hl))) ?_
  refine eqv_trans (mul_esum' _ _ _) (esum_respects' fun k _ => ?_)
  refine eqv_trans (mul_esum' _ _ _) (esum_respects' fun l _ => ?_)
  exact eqv_symm (Cx.mul_assoc _ _ _)

end TDLean.Millennium.BSD.QTh

/-- info: 'TDLean.Millennium.BSD.QTh.cUP_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QTh.cUP_lin

/-- info: 'TDLean.Millennium.BSD.QTh.LatU_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QTh.LatU_transform

/-- info: 'TDLean.Millennium.BSD.QTh.PhiU_feq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QTh.PhiU_feq
