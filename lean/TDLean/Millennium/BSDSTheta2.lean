import TDLean.Millennium.BSDSTheta1

/-!
# Sextic twists, theta side II: the two-table theta transformation for `u² + 3v²`, choice-free

Modulus `N = 8M = P + 1`, table `T : (ℤ/N)² → {−1, 0, 1}` supported on `u ≡ v (mod 2)`, so that its
lattice coefficient `C(n) = cUK 0 2 N T n = Σ_{u² + 3v² = n} T(u, v) u` vanishes off `4ℕ`. With
`c(m) = C(4m)`:

* `Phi_latS`: `Φ_c(v + log 4) = LatS N 0 2 T (tU41 v)` (the sparse reindexing `n = 4m`);
* `Phi_latS'`: `Φ_{c'}(v) = LatS N 2 0 1_{(k,l)} (tU41 v)` for the dual coefficients
  `c'_{kl} = cUK 2 0 N 1_{(k,l)}` (`Σ_{3a² + b² = n, (a,b) ≡ (k,l)} a`);
* `LatS_transform`: the Poisson transformation of `O_r(t) E_s(t + log 3)` (`Ocl41_transform`,
  `Ecl41_transform` at `u − log 3`, exchanged by `ftAP`), dual products `O_k(x) E_l(x − log 3)`
  (`lat_indS`: the indicator lattice sums of the form `3a² + b²`);
* **`PhiS_feq`**: with `p = 2M`, `Q = 3M`,

      Φ_c(−u − log p) = e^{2u} Σ_{k,l<N} κ_{kl} Φ_{c'_{kl}}(u − log Q),
      κ_{kl} = e^{−3 log 2 − 2 log M − (1/2) log 3} N(−i) Û(k, l).

No Gauss-sum identity is used (two-table form). Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SXT

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.MCx TDLean.Millennium.BSD.QTh

set_option linter.unusedSimpArgs false
set_option linter.style.show false

/-! ## 1. Theta functions on the Mellin side -/

theorem qB_qe (c : Nat → Int) (w : R) (m : Nat) :
    Cx.Eqv (qB c w m) (ofZ (c (m + 1)) * CF.qe (lamU w) (m + 1)) := by
  show Cx.Eqv (ofZ (c (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp w)))
    (ofZ (c (m + 1)) * ofR (R.exp (-(R.ofQ (mq (m + 1)) * lamU w))))
  refine mul_respects (eqv_refl _) (eqv_trans (exp_respects (neg_ofR_eqv _)) (eqv_trans (exp_ofR _)
    (ofR_respects' (R.exp_respects (R.neg_respects ?_)))))
  refine R.eqv_trans (R.mul_respects (expLb m) (R.eqv_refl _)) ?_
  exact RE.eqv [R.exp lB, R.exp w] (e1 := .mul (.mul (.var 0) (.const (mq (m + 1)))) (.var 1))
    (e2 := .mul (.const (mq (m + 1))) (.mul (.var 0) (.var 1))) fun v => by qring

/-- **The dual theta functions**: `Φ_{c'}(v) = LatS N K L U (tU41 v)` when `c'` is the lattice
coefficient itself. -/
theorem Phi_latS' {N : Nat} (hN : 0 < N) (K L : Nat) {U : Nat → Nat → Int}
    (hU : ∀ r, r < N → ∀ s, s < N → (U r s).natAbs ≤ 1) {c : Nat → Int}
    (hcc : ∀ m, c (m + 1) = cUK K L N U (m + 1)) {B : Nat} (hc : CBd c B) (v : R) :
    Cx.Eqv (Phi c hc v) (LatS N K L U (tU41 v)) := by
  have hT := dUK hN K L U hU v
  have hT1 : DBound (fun m => g41 (cUK K L N U) (lamU v) (m + 1)) _ 0 := dbound_succ hT
  refine eqv_trans ?_ (eqv_symm (LatS_q hN K L U hU v hT))
  refine eqv_trans (dLim_congr _ hT1 fun m => ?_) ?_
  · refine eqv_trans (qB_qe c v m) ?_
    show Cx.Eqv (ofZ (c (m + 1)) * _) (ofZ (cUK K L N U (m + 1)) * _)
    rw [hcc]; exact eqv_refl _
  · refine eqv_symm (eqv_trans (dLim_succ hT hT1) (eqv_trans (add_respects ?_ (eqv_refl _))
      (zero_add' _)))
    show Cx.Eqv (ofZ (cUK K L N U 0) * _) _
    rw [cUK_zero]; exact CF.ofZ_zero_mul _

/-- **The primal theta function**: if the lattice coefficient `C` vanishes off `4ℕ` and
`c(m) = C(4m)`, then `Φ_c(v + log 4) = LatS N K L U (tU41 v)`. -/
theorem Phi_latS {N : Nat} (hN : 0 < N) (K L : Nat) {U : Nat → Nat → Int}
    (hU : ∀ r, r < N → ∀ s, s < N → (U r s).natAbs ≤ 1) {c : Nat → Int}
    (hcc : ∀ m, c (m + 1) = cUK K L N U (4 * (m + 1)))
    (h4 : ∀ n, n % 4 ≠ 0 → cUK K L N U n = 0) {B : Nat} (hc : CBd c B) (v : R) :
    Cx.Eqv (Phi c hc (v + R.lnat 3)) (LatS N K L U (tU41 v)) := by
  have hT := dUK hN K L U hU v
  refine eqv_trans ?_ (eqv_symm (LatS_q hN K L U hU v hT))
  have hpt : ∀ m, Cx.Eqv (g41 (cUK K L N U) (lamU v) (4 * (m + 1))) (qB c (v + R.lnat 3) m) :=
    fun m => by
      refine eqv_symm (eqv_trans (qB_qe c _ m) ?_)
      show Cx.Eqv (ofZ (c (m + 1)) * _) (ofZ (cUK K L N U (4 * (m + 1))) * _)
      rw [hcc]
      exact mul_respects (eqv_refl _) (eqv_symm (qe_mulK v 3 (m + 1)))
  have hg : DBound (fun m => g41 (cUK K L N U) (lamU v) (4 * (m + 1))) _ 0 :=
    dbound_of_eqv (qB_dbound hc (v + R.lnat 3)) hpt
  refine eqv_trans (eqv_symm (dLim_congr hg (qB_dbound hc (v + R.lnat 3)) hpt)) ?_
  exact dLim_sparse (σ := fun m => 4 * (m + 1)) (fun m => by
      show 4 * (m + 1) < 4 * (m + 1 + 1); omega) hT hg (fun m => eqv_refl _)
    (fun n hn => by
      show Cx.Eqv (ofZ (cUK K L N U n) * _) _
      have hz : cUK K L N U n = 0 := by
        by_cases h : n % 4 = 0
        · rcases Nat.eq_zero_or_pos n with e | e
          · rw [e]; exact cUK_zero K L N U
          · exfalso
            have hd := Nat.div_add_mod n 4
            exact hn (n / 4 - 1) (by show 4 * (n / 4 - 1 + 1) = n; omega)
        · exact h4 n h
      rw [hz]; exact CF.ofZ_zero_mul _)

/-! ## 2. Dual products -/

/-- **`O_k(x) E_l(x − log 3)` is the lattice sum of the indicator of `(k, l)` for `3a² + b²`.** -/
theorem lat_indS {N k l : Nat} (_hN : 0 < N) (hk : k < N) (hl : l < N) (x : R) :
    Cx.Eqv (Ocl41 (N - 1) k x * Ecl41 (N - 1) l (x + -R.lnat 2))
      (LatS N 2 0 (indT k l) (x + -R.lnat 2)) := by
  unfold LatS
  refine eqv_symm (eqv_trans (esum_one_at hk fun r _ hr => Cx.esum_zero_of fun s _ => ?_) ?_)
  · rw [show indT k l r s = 0 from if_neg (fun h => hr h.1)]; exact CF.ofZ_zero_mul _
  · refine eqv_trans (esum_one_at hl fun s _ hs => ?_) ?_
    · rw [show indT k l k s = 0 from if_neg (fun h => hs h.2)]; exact CF.ofZ_zero_mul _
    · rw [show indT k l k l = 1 from if_pos ⟨rfl, rfl⟩]
      refine eqv_trans (ofZ_one_mul41 _) (mul_respects (OclS_resp _ _ ?_) (EclS_resp _ _ ?_))
      · exact RE.eqv [x, R.lnat 2] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
          (e2 := .var 0) fun v => by qrc
      · refine R.eqv_trans (R.add_respects (R.eqv_refl _) R.lnat_zero) ?_
        exact RE.eqv [x + -R.lnat 2] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
          fun v => by qrc

/-! ## 3. The transformation -/

/-- **The Poisson transformation of `LatS N 0 2 U`, any table**. -/
theorem LatS_transform {P : Nat} (U : Nat → Nat → Int) (u : R) :
    Cx.Eqv (LatS (P + 1) 0 2 U (-u + -R.lnat P))
      (((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat P))) *
        ofR (R.exp (R.ofQ (invSucc 1) * ((u + -R.lnat 2) + -R.lnat P)))) *
          (ofR (R.ofQ (mq (P + 1))) * -I)) *
        esum (fun k => esum (fun l => Uh P U k l *
          (Ocl41 P k (u + -R.lnat P) * Ecl41 P l ((u + -R.lnat 2) + -R.lnat P))) (P + 1)) (P + 1)) := by
  have e1 : ∀ r, Cx.Eqv (Ocl41 P r ((-u + -R.lnat P) + R.lnat 0)) (Ocl41 P r (-u + -R.lnat P)) :=
    fun r => OclS_resp _ _ (R.eqv_trans (R.add_respects (R.eqv_refl _) R.lnat_zero)
      (RE.eqv [-u + -R.lnat P] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrc))
  have e2 : ∀ s, Cx.Eqv (Ecl41 P s ((-u + -R.lnat P) + R.lnat 2))
      (Ecl41 P s (-(u + -R.lnat 2) + -R.lnat P)) :=
    fun s => EclS_resp _ _ (RE.eqv [u, R.lnat P, R.lnat 2]
      (e1 := .add (.add (.neg (.var 0)) (.neg (.var 1))) (.var 2))
      (e2 := .add (.neg (.add (.var 0) (.neg (.var 2)))) (.neg (.var 1))) fun v => by qrc)
  unfold LatS
  rw [Nat.add_sub_cancel]
  refine eqv_trans (esum_respects' fun r _ => esum_respects' fun s _ =>
    mul_respects (eqv_refl _) (mul_respects (e1 r) (e2 s))) ?_
  exact ftAP P (fun r s => ofZ (U r s)) (fun r => Ocl41 P r (-u + -R.lnat P))
    (fun s => Ecl41 P s (-(u + -R.lnat 2) + -R.lnat P)) (fun k => Ocl41 P k (u + -R.lnat P))
    (fun l => Ecl41 P l ((u + -R.lnat 2) + -R.lnat P)) _ _ (fun r hr => Ocl41_transform P r hr u)
    (fun s hs => Ecl41_transform P s hs (u + -R.lnat 2))

/-! ## 4. The constants -/

/-- `−3 log 2 − 2 log M − (1/2) log 3`. -/
abbrev KKs (M : Nat) : R :=
  -(R.ofQ (mq 3) * R.lnat 1) + -(R.ofQ (mq 2) * R.lnat (M - 1)) + -(R.ofQ (invSucc 1) * R.lnat 2)

/-- `κ = e^{KKs} N(−i)`. -/
def KcS (M P : Nat) : Cx := ofR (R.exp (KKs M)) * (ofR (R.ofQ (mq (P + 1))) * -I)

/-- **The dual weights** `κ_{kl} = e^{KKs} N(−i) Û(k, l)`. -/
def kapS (M P : Nat) (U : Nat → Nat → Int) (k l : Nat) : Cx := KcS M P * Uh P U k l

/-- The dual coefficient table of the indicator of `(k, l)`: `Σ_{3a² + b² = n, (a,b) ≡ (k,l)} a`. -/
abbrev csS (N k l : Nat) : Nat → Int := cUK 2 0 N (indT k l)

theorem csS_bd {N : Nat} (hN : 0 < N) (k l : Nat) : CBd (csS N k l) 6 := fun m =>
  cUK_lin hN 2 0 (fun r _ s _ => indT_bd k l r s) (m + 1)

theorem constS (u a b m L : R) (Nc S : Cx)
    (hL : R.Eqv L (a + a + a + m)) (u' : R) (hu : R.Eqv u' (u + R.ofQ (mq 3 * invSucc 1) * a)) :
    Cx.Eqv (((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u' + -L))) *
        ofR (R.exp (R.ofQ (invSucc 1) * ((u' + -b) + -L)))) * Nc) * S)
      (exp (ofR (R.ofQ (mq 2) * u)) *
        ((ofR (R.exp (-(R.ofQ (mq 3) * a) + -(R.ofQ (mq 2) * m) + -(R.ofQ (invSucc 1) * b))) * Nc)
          * S)) := by
  have e1 : R.Eqv (R.exp (R.ofQ (mq 3 * invSucc 1) * (u' + -L)) *
      R.exp (R.ofQ (invSucc 1) * ((u' + -b) + -L)))
      (R.exp (R.ofQ (mq 2) * u) *
        R.exp (-(R.ofQ (mq 3) * a) + -(R.ofQ (mq 2) * m) + -(R.ofQ (invSucc 1) * b))) := by
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects hu
      (R.neg_respects hL))) (R.mul_respects (R.eqv_refl _) (R.add_respects (R.add_respects hu
        (R.eqv_refl _)) (R.neg_respects hL)))) ?_
    exact RE.eqv [u, a, b, m]
      (e1 := .add (.mul (.const (mq 3 * invSucc 1)) (.add (.add (.var 0) (.mul (.const (mq 3 * invSucc 1))
          (.var 1))) (.neg (.add (.add (.add (.var 1) (.var 1)) (.var 1)) (.var 3)))))
        (.mul (.const (invSucc 1)) (.add (.add (.add (.var 0) (.mul (.const (mq 3 * invSucc 1))
          (.var 1))) (.neg (.var 2))) (.neg (.add (.add (.add (.var 1) (.var 1)) (.var 1)) (.var 3))))))
      (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.add (.add (.neg (.mul (.const (mq 3)) (.var 1)))
        (.neg (.mul (.const (mq 2)) (.var 3)))) (.neg (.mul (.const (invSucc 1)) (.var 2)))))
      fun v => by qrc
  refine eqv_trans (mul_respects (mul_respects (eqv_trans (eqv_symm (ofR_mul' _ _))
    (eqv_trans (ofR_respects' e1) (ofR_mul' _ _))) (eqv_refl _)) (eqv_refl _)) ?_
  refine eqv_trans ?_ (mul_respects (eqv_symm (exp_ofR _)) (eqv_refl _))
  exact CE.eqv [ofR (R.exp (R.ofQ (mq 2) * u)),
      ofR (R.exp (-(R.ofQ (mq 3) * a) + -(R.ofQ (mq 2) * m) + -(R.ofQ (invSucc 1) * b))), Nc, S]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
    (e2 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3))) (fun v => by cering)
    (fun v => by cering)

/-! ## 5. The two-table theta transformation for `u² + 3v²` -/

theorem lnat_2M {M : Nat} (hM : 1 ≤ M) : R.Eqv (R.lnat (2 * M - 1)) (R.lnat 1 + R.lnat (M - 1)) := by
  have h := lnat_add 1 (M - 1)
  rw [show (1 + 1) * (M - 1 + 1) - 1 = 2 * M - 1 by omega] at h
  exact R.eqv_symm h

theorem lnat_3M {M : Nat} (hM : 1 ≤ M) : R.Eqv (R.lnat (3 * M - 1)) (R.lnat 2 + R.lnat (M - 1)) := by
  have h := lnat_add 2 (M - 1)
  rw [show (2 + 1) * (M - 1 + 1) - 1 = 3 * M - 1 by omega] at h
  exact R.eqv_symm h

theorem lnat_8M {M : Nat} (hM : 1 ≤ M) :
    R.Eqv (R.lnat (8 * M - 1)) (R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat (M - 1)) := by
  have h1 := lnat_add 1 (4 * M - 1)
  rw [show (1 + 1) * (4 * M - 1 + 1) - 1 = 8 * M - 1 by omega] at h1
  have h2 := l4pP hM
  refine R.eqv_trans (R.eqv_symm h1) (R.eqv_trans (R.add_respects (R.eqv_refl _) h2) ?_)
  exact RE.eqv [R.lnat 1, R.lnat (M - 1)]
    (e1 := .add (.var 0) (.add (.add (.var 0) (.var 0)) (.var 1)))
    (e2 := .add (.add (.add (.var 0) (.var 0)) (.var 0)) (.var 1)) fun v => by qrc

theorem lnat_3' : R.Eqv (R.lnat 3) (R.lnat 1 + R.lnat 1) := by
  have h := lnat_add 1 1
  exact R.eqv_symm h

/-- **The two-table theta transformation for the sextic lattice**: with `p = 2M`, `Q = 3M`,
`N = 8M = P + 1`, `Ψ_c(−u) = e^{2u} Σ_{k,l<N} κ_{kl} Φ_{c'_{kl}}(u − log Q)`. -/
theorem PhiS_feq {M P : Nat} (hM : 1 ≤ M) (hP : 8 * M = P + 1) {T : Nat → Nat → Int}
    (hT : ∀ r, r < P + 1 → ∀ s, s < P + 1 → (T r s).natAbs ≤ 1) {c : Nat → Int}
    (hcc : ∀ m, c (m + 1) = cUK 0 2 (P + 1) T (4 * (m + 1)))
    (h4 : ∀ n, n % 4 ≠ 0 → cUK 0 2 (P + 1) T n = 0) {B : Nat} (hc : CBd c B) (u : R) :
    Cx.Eqv (Phi c hc (-u + -R.lnat (2 * M - 1)))
      (exp (ofR (R.ofQ (mq 2) * u)) * esum (fun k => esum (fun l => kapS M P T k l *
        Phi (csS (P + 1) k l) (csS_bd (Nat.succ_pos P) k l) (u + -R.lnat (3 * M - 1))) (P + 1))
          (P + 1)) := by
  have hN : 0 < P + 1 := Nat.succ_pos P
  have hL : R.Eqv (R.lnat P) (R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat (M - 1)) := by
    have h := lnat_8M hM; rwa [show 8 * M - 1 = P by omega] at h
  -- the primal side
  have a1 : R.Eqv (-u + -R.lnat (2 * M - 1)) ((-u + -R.lnat (2 * M - 1) + -R.lnat 3) + R.lnat 3) :=
    RE.eqv [u, R.lnat (2 * M - 1), R.lnat 3]
      (e1 := .add (.neg (.var 0)) (.neg (.var 1)))
      (e2 := .add (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.neg (.var 2))) (.var 2))
      fun v => by qrc
  have a2 : R.Eqv (tU41 (-u + -R.lnat (2 * M - 1) + -R.lnat 3))
      (-(u + R.ofQ (mq 3 * invSucc 1) * R.lnat 1) + -R.lnat P) := by
    refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.add_respects
      (R.eqv_refl _) (R.neg_respects (lnat_2M hM))) (R.neg_respects lnat_3')) (R.eqv_refl _))
      (R.eqv_refl _)) ?_
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hL)))
    exact RE.eqv [u, R.lnat 1, R.lnat (M - 1)]
      (e1 := .add (.add (.add (.add (.neg (.var 0)) (.neg (.add (.var 1) (.var 2))))
        (.neg (.add (.var 1) (.var 1)))) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      (e2 := .add (.neg (.add (.var 0) (.mul (.const (mq 3 * invSucc 1)) (.var 1))))
        (.neg (.add (.add (.add (.var 1) (.var 1)) (.var 1)) (.var 2))))
      fun v => by qrc
  refine eqv_trans (Phi_respects c hc a1) (eqv_trans (Phi_latS hN 0 2 hT hcc h4 hc _) ?_)
  refine eqv_trans (LatS_resp _ _ _ _ a2) ?_
  refine eqv_trans (LatS_transform T _) ?_
  -- the dual products
  have a3 : R.Eqv ((u + R.ofQ (mq 3 * invSucc 1) * R.lnat 1) + -R.lnat P + -R.lnat 2)
      (tU41 (u + -R.lnat (3 * M - 1))) := by
    refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects hL))
      (R.eqv_refl _)) ?_
    refine R.eqv_trans ?_ (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _)
      (R.neg_respects (R.eqv_symm (lnat_3M hM)))) (R.eqv_refl _)) (R.eqv_refl _))
    exact RE.eqv [u, R.lnat 1, R.lnat 2, R.lnat (M - 1)]
      (e1 := .add (.add (.add (.var 0) (.mul (.const (mq 3 * invSucc 1)) (.var 1)))
        (.neg (.add (.add (.add (.var 1) (.var 1)) (.var 1)) (.var 3)))) (.neg (.var 2)))
      (e2 := .add (.add (.add (.var 0) (.neg (.add (.var 2) (.var 3))))
        (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      fun v => by qrc
  have hX : ∀ k, k < P + 1 → ∀ l, l < P + 1 →
      Cx.Eqv (Ocl41 P k ((u + R.ofQ (mq 3 * invSucc 1) * R.lnat 1) + -R.lnat P) *
        Ecl41 P l (((u + R.ofQ (mq 3 * invSucc 1) * R.lnat 1) + -R.lnat 2) + -R.lnat P))
      (Phi (csS (P + 1) k l) (csS_bd (Nat.succ_pos P) k l) (u + -R.lnat (3 * M - 1))) := by
    intro k hk l hl
    have h1 := lat_indS (N := P + 1) (by omega) hk hl ((u + R.ofQ (mq 3 * invSucc 1) * R.lnat 1) +
      -R.lnat P)
    rw [Nat.add_sub_cancel] at h1
    refine eqv_trans (mul_respects (eqv_refl _) (EclS_resp _ _ (RE.eqv
      [u + R.ofQ (mq 3 * invSucc 1) * R.lnat 1, R.lnat 2, R.lnat P]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.var 1))) fun v => by qrc))) ?_
    refine eqv_trans h1 (eqv_trans (LatS_resp _ _ _ _ a3) ?_)
    exact eqv_symm (Phi_latS' (by omega) 2 0 (fun r _ s _ => indT_bd k l r s) (fun _ => rfl) _ _)
  refine eqv_trans (constS u (R.lnat 1) (R.lnat 2) (R.lnat (M - 1)) (R.lnat P) _ _ hL _
    (R.eqv_refl _)) (mul_respects (eqv_refl _) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (esum_respects' fun k hk => esum_respects' fun l hl =>
    mul_respects (eqv_refl _) (hX k hk l hl))) ?_
  refine eqv_trans (mul_esum' _ _ _) (esum_respects' fun k _ => ?_)
  refine eqv_trans (mul_esum' _ _ _) (esum_respects' fun l _ => ?_)
  exact eqv_symm (Cx.mul_assoc _ _ _)

end TDLean.Millennium.BSD.SXT

/-- info: 'TDLean.Millennium.BSD.SXT.Phi_latS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SXT.Phi_latS

/-- info: 'TDLean.Millennium.BSD.SXT.LatS_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SXT.LatS_transform

/-- info: 'TDLean.Millennium.BSD.SXT.PhiS_feq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SXT.PhiS_feq
