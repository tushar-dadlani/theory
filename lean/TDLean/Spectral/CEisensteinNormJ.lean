/-
  TDLean.Spectral.CEisensteinNormJ

  ORACLE: spectral-theory/CEisensteinNormJ.v

  WHAT IS PROVED. All sixty Rocq results and the eight definitions. The headline is
  **`norm_Jsum`: `N(J(χ, χ)) = p`** for the cubic residue character `χ = chn p π`
  (`N(π) = p` prime, `3 ∣ p − 1`, `π ∣ t₀ − ω`), by Rocq's double-sum argument that never
  leaves `ℤ[ω]`: `J · conj J = Σ_{s,t} …`, the substitution `t = s u` (`mulmod_bij`,
  `term_id`), the bijection `s ↦ ψ(s, u) = (1 − s u)/(1 − s)` from `F_p ∖ {1}` onto
  `F_p ∖ {u}` (`cg_psi`, `psi_ne_u`, `psi_inj`, `psi_0`), the inner sums `K 1 = p − 2`
  (`K_one`) and `K u = −χ(u) − 1` for `u ≠ 0, 1` (`K_gen`), and orthogonality.
  * Section A (`del`, `In_del`, `del_perm`, `Esum_del`, …): deleting one element of a list.
  * Section B: `Esum` algebra (`Esum_prod`, `Esum_swap`, `Esum_add`, …) and `ℤ ↪ ℤ[ω]`.
  * Section C: congruences `cg p a z` (`p ∣ a − z`), the field operations `fm`, `sb` mod `p`.

  TRANSCRIPTION. `seq a n` is `List.range' a n`; `Esum`, `chn`, `Jsum`, `econj`, `eZ`, `finv`
  are the ported ones. `negb (x =? a)` is `x != a`. Rocq's `ring` on `Eis` is `ring` in
  `QuadraticAlgebra ℤ (-1) (-1)` through `toQA`. Section variables become arguments.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `del_eq_erase`: on a duplicate-free list, `del a l = l.erase a`.
  * `cg_iff`: `cg p a z ↔ (z : ZMod p) = a`; `cast_fm`, `cast_sb`, `cast_psi`
    (`ψ(s, u) = (1 − s u)(1 − s)⁻¹` in `ZMod p`). The modular algebra is done in `ZMod p`.
  * `Jsum_eq_jacobiSum`: `toQA (Jsum p π) = jacobiSum χ χ` for mathlib's Jacobi sum of the
    `MulChar` `CEisensteinJacobi.chnMC`, so `norm_jacobiSum_chnMC`:
    `QuadraticAlgebra.norm (jacobiSum χ χ) = p`.

  FINDINGS. All true as stated, none vacuous. Several lemmas need fewer hypotheses than the
  section gives them: `cg_*`, `fm_lt`, `sb_*`, `P_ndvd_small`, `psi_0` use no character data;
  `cg_eq` needs no primality. `del_notin` is unused in Rocq. `D_nodup`, `seq0p`, `seq1p` only
  need `2 ≤ p`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinJacobi

namespace TDLean.Spectral.CEisensteinNormJ

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinCubicMul TDLean.Spectral.CEisensteinCubicFun
  TDLean.Spectral.CEisensteinSum TDLean.Spectral.FpField TDLean.Spectral.CEisensteinJacobi
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd econj emul_econj toQA_econj)

/-! ## A. deleting one element from a list -/

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : del. `l` with every `a` removed. -/
def del (a : ℕ) (l : List ℕ) : List ℕ := l.filter fun x => x != a

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : In_del. -/
theorem In_del (a : ℕ) (l : List ℕ) (x : ℕ) : x ∈ del a l ↔ x ∈ l ∧ x ≠ a := by
  simp [del]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : NoDup_del. -/
theorem NoDup_del (a : ℕ) (l : List ℕ) (H : l.Nodup) : (del a l).Nodup := H.filter _

/-- On a duplicate-free list, `del` is mathlib's `List.erase`. -/
theorem del_eq_erase (a : ℕ) (l : List ℕ) (H : l.Nodup) : del a l = l.erase a :=
  (H.erase_eq_filter a).symm

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : del_perm. -/
theorem del_perm (a : ℕ) (l : List ℕ) (Hnd : l.Nodup) (Hin : a ∈ l) :
    l.Perm (a :: del a l) := by
  rw [del_eq_erase a l Hnd]; exact List.perm_cons_erase Hin

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : Esum_del. -/
theorem Esum_del (f : ℕ → Eis) (a : ℕ) (l : List ℕ) (Hnd : l.Nodup) (Hin : a ∈ l) :
    Esum f l = eadd (f a) (Esum f (del a l)) := by
  rw [Esum_perm f l _ (del_perm a l Hnd Hin), Esum_cons]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : length_del. -/
theorem length_del (a : ℕ) (l : List ℕ) (Hnd : l.Nodup) (Hin : a ∈ l) :
    l.length = (del a l).length + 1 := by
  rw [(del_perm a l Hnd Hin).length_eq, List.length_cons]

/-! ## B. double sums -/

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : Esum_zero_ext. -/
theorem Esum_zero_ext (f : ℕ → Eis) (l : List ℕ) (H : ∀ x ∈ l, f x = ezero) :
    Esum f l = ezero := by
  rw [Esum_ext f (fun _ => ezero) l H]
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Esum_cons, ih fun y hy => H y (List.mem_cons_of_mem x hy)]
    rfl

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : Esum_scale_r. -/
theorem Esum_scale_r (c : Eis) (f : ℕ → Eis) (l : List ℕ) :
    Esum (fun x => emul (f x) c) l = emul (Esum f l) c := by
  apply toQA_injective
  simp only [toQA_Esum, toQA_emul, List.sum_map_mul_right]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : Esum_add. -/
theorem Esum_add (f g : ℕ → Eis) (l : List ℕ) :
    Esum (fun x => eadd (f x) (g x)) l = eadd (Esum f l) (Esum g l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Esum_cons, Esum_cons, Esum_cons, ih]
    ext <;> simp only [eadd] <;> omega

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : Esum_prod. -/
theorem Esum_prod (f g : ℕ → Eis) (l1 l2 : List ℕ) :
    emul (Esum f l1) (Esum g l2) = Esum (fun x => Esum (fun y => emul (f x) (g y)) l2) l1 := by
  apply toQA_injective
  simp only [toQA_Esum, toQA_emul, List.sum_map_mul_left, List.sum_map_mul_right]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : Esum_swap. -/
theorem Esum_swap (F : ℕ → ℕ → Eis) (l1 l2 : List ℕ) :
    Esum (fun x => Esum (fun y => F x y) l2) l1 = Esum (fun y => Esum (fun x => F x y) l1) l2 := by
  induction l1 with
  | nil =>
    rw [Esum_nil]; symm; exact Esum_zero_ext _ _ fun y _ => Esum_nil _
  | cons x l1 ih =>
    rw [Esum_cons, ih, ← Esum_add]
    exact Esum_ext _ _ _ fun y _ => (Esum_cons (fun x => F x y) x l1).symm

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : del_notin. -/
theorem del_notin (a : ℕ) (l : List ℕ) (H : a ∉ l) : del a l = l :=
  List.filter_eq_self.2 fun x hx => by
    simp only [bne_iff_ne, ne_eq]; rintro rfl; exact H hx

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : econj_mul. -/
theorem econj_mul (x y : Eis) : econj (emul x y) = emul (econj x) (econj y) := by
  ext <;> simp [econj, emul] <;> ring

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : eZ_add. -/
theorem eZ_add (m n : ℤ) : eadd (eZ m) (eZ n) = eZ (m + n) := by
  ext <;> simp [eadd, eZ]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : eone_eZ. -/
theorem eone_eZ : eone = eZ 1 := rfl

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : eZ_inj. -/
theorem eZ_inj (m n : ℤ) (H : eZ m = eZ n) : m = n := congrArg Eis.ea H

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : Esum_const_one. -/
theorem Esum_const_one (l : List ℕ) : Esum (fun _ => eone) l = eZ (l.length : ℤ) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Esum_cons, ih, eone_eZ, eZ_add, List.length_cons]; push_cast; ring_nf

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : cuberoot_sq. `z² = conj z` on `μ₃`. -/
theorem cuberoot_sq (z : Eis) (H : cuberoot z) : emul z z = econj z := by
  rcases H with rfl | rfl | rfl <;> decide

/-! ## C. the norm of the Jacobi sum -/

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : cg. `p ∣ a − z`, transported into `ℤ`. -/
def cg (p a : ℕ) (z : ℤ) : Prop := (p : ℤ) ∣ (a : ℤ) - z

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : fm. Multiplication mod `p`. -/
def fm (p a b : ℕ) : ℕ := (a * b) % p

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : sb. `x ↦ 1 − x` mod `p`. -/
def sb (p x : ℕ) : ℕ := (1 + p - x) % p

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : fJ. `χ(t) χ(1 − t)`. -/
def fJ (p : ℕ) (π : Eis) (t : ℕ) : Eis := emul (chn p π t) (chn p π (sb p t))

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : gJ. `conj χ(s) conj χ(1 − s)`. -/
def gJ (p : ℕ) (π : Eis) (s : ℕ) : Eis :=
  emul (econj (chn p π s)) (econj (chn p π (sb p s)))

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : psi. `ψ(s, u) = (1 − s u)/(1 − s)` mod `p`. -/
def psi (p s u : ℕ) : ℕ := fm p (sb p (fm p s u)) (finv p (sb p s))

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : K. `K u = Σ_{s=2}^{p−1} χ(ψ(s, u))`. -/
def K (p : ℕ) (π : Eis) (u : ℕ) : Eis := Esum (fun s => chn p π (psi p s u)) (List.range' 2 (p - 2))

section NormJ

variable {p : ℕ} {π : Eis} {t0 : ℤ}

/-- Bridge: `cg p a z ↔ z ≡ a` in `ZMod p`. -/
theorem cg_iff (a : ℕ) (z : ℤ) : cg p a z ↔ ((z : ZMod p) = (a : ZMod p)) := by
  rw [cg, ← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : cg_refl. -/
theorem cg_refl (a : ℕ) : cg p a (a : ℤ) := by rw [cg, sub_self]; exact dvd_zero _

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : cg_mod. -/
theorem cg_mod (a : ℕ) : cg p (a % p) (a : ℤ) := by
  rw [cg_iff, ZMod.natCast_mod, Int.cast_natCast]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : cg_step. -/
theorem cg_step (a : ℕ) (z z' : ℤ) (H1 : cg p a z) (H2 : (p : ℤ) ∣ z - z') : cg p a z' := by
  have := dvd_add H1 H2; rw [cg]; convert this using 1; ring

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : cg_mul. -/
theorem cg_mul (a b : ℕ) (z w : ℤ) (H1 : cg p a z) (H2 : cg p b w) : cg p (a * b) (z * w) := by
  rw [cg_iff] at *; push_cast; rw [H1, H2]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : cg_eq. (No primality needed.) -/
theorem cg_eq (a b : ℕ) (Ha : a < p) (Hb : b < p) (H : (p : ℤ) ∣ (a : ℤ) - b) : a = b := by
  have h : ((b : ℤ) : ZMod p) = ((a : ℤ) : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 H
  simp only [Int.cast_natCast] at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt Ha, Nat.mod_eq_of_lt Hb] at h
  exact h.symm

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : cg_chn. -/
theorem cg_chn (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (a b : ℕ) (H : (p : ℤ) ∣ (a : ℤ) - b) :
    chn p π a = chn p π b :=
  chiv_cong_eq Hp Hp7 Hdiv Hn Ht _ _ (econg_eZ_of_dvd Hp Hn _ _ H)

/-- `χ(a) = χ(b)` when `a ≡ b` in `ZMod p`. -/
theorem chn_eq_of_cast (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (a b : ℕ) (H : (a : ZMod p) = b) :
    chn p π a = chn p π b :=
  cg_chn Hp Hp7 Hdiv Hn Ht a b ((cg_iff (p := p) a b).2 (by rw [Int.cast_natCast, H]))

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : cg_inv. -/
theorem cg_inv (Hp : p.Prime) (b : ℕ) (Hb : 1 ≤ b ∧ b ≤ p - 1) : cg p (b * finv p b) 1 := by
  rw [cg_iff, ← ZMod.natCast_mod, inv_correct p b Hp Hb]; simp

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : fm_lt. -/
theorem fm_lt (Hp7 : 7 ≤ p) (a b : ℕ) : fm p a b < p := Nat.mod_lt _ (by omega)

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : sb_lt. -/
theorem sb_lt (Hp7 : 7 ≤ p) (x : ℕ) : sb p x < p := Nat.mod_lt _ (by omega)

/-- `fm` is multiplication in `ZMod p`. -/
theorem cast_fm (a b : ℕ) : ((fm p a b : ℕ) : ZMod p) = a * b := by
  rw [fm, ZMod.natCast_mod, Nat.cast_mul]

/-- `sb` is `1 − x` in `ZMod p`. -/
theorem cast_sb (x : ℕ) (hx : x ≤ p) : ((sb p x : ℕ) : ZMod p) = 1 - x := by
  rw [sb, ZMod.natCast_mod, cast_one_add_sub x hx]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : cg_fm. -/
theorem cg_fm (a b : ℕ) : cg p (fm p a b) ((a : ℤ) * b) := by
  rw [cg_iff, cast_fm]; push_cast; rfl

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : cg_sb. -/
theorem cg_sb (x : ℕ) (Hx : x ≤ p) : cg p (sb p x) (1 - (x : ℤ)) := by
  rw [cg_iff, cast_sb x Hx]; push_cast; rfl

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : sb_range. -/
theorem sb_range (s : ℕ) (Hs : 2 ≤ s ∧ s ≤ p - 1) : 1 ≤ sb p s ∧ sb p s ≤ p - 1 := by
  rw [sb, Nat.mod_eq_of_lt (by omega)]; omega

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : sb_0. -/
theorem sb_0 (Hp7 : 7 ≤ p) : sb p 0 = 1 := by
  rw [sb, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : sb_1. -/
theorem sb_1 : sb p 1 = 0 := by rw [sb, Nat.add_sub_cancel_left, Nat.mod_self]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : chn_zero. -/
theorem chn_zero (Hp : p.Prime) (Hn : enorm π = p) : chn p π 0 = ezero :=
  CEisensteinJacobi.chn_zero Hp Hn

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : seq0p. -/
theorem seq0p (Hp7 : 7 ≤ p) : List.range' 0 p = 0 :: 1 :: List.range' 2 (p - 2) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  rw [Nat.add_sub_cancel]; rfl

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : JsumF. -/
theorem JsumF (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hn : enorm π = p) :
    Esum (fJ p π) (List.range' 0 p) = Jsum p π := by
  have H0 : fJ p π 0 = ezero := by
    rw [fJ, chn_zero Hp Hn]; apply toQA_injective; simp [toQA_emul, toQA_ezero]
  have H1 : fJ p π 1 = ezero := by
    rw [fJ, sb_1, chn_zero Hp Hn]; apply toQA_injective; simp [toQA_emul, toQA_ezero]
  rw [seq0p Hp7, Esum_cons, Esum_cons, H0, H1, eadd_0, eadd_0, Jsum]
  refine Esum_ext _ _ _ fun x hx => ?_
  rw [List.mem_range'_1] at hx
  rw [fJ, sb, Nat.mod_eq_of_lt (by omega)]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : gJ_conj. -/
theorem gJ_conj (s : ℕ) : gJ p π s = econj (fJ p π s) := by rw [gJ, fJ, econj_mul]

theorem natCast_ne_zero_lt (x : ℕ) (hx : 1 ≤ x ∧ x < p) : (x : ZMod p) ≠ 0 :=
  natCast_ne_zero_of x ⟨hx.1, by omega⟩

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : mulmod_bij. `t = s u` permutes `F_p`. -/
theorem mulmod_bij (Hp : p.Prime) (Hp7 : 7 ≤ p) (s : ℕ) (Hs : 2 ≤ s ∧ s ≤ p - 1)
    (F : ℕ → Eis) :
    Esum F (List.range' 0 p) = Esum (fun u => F (fm p s u)) (List.range' 0 p) := by
  haveI := Fact.mk Hp
  refine (Esum_bij2 F _ _ (fm p s) List.nodup_range' le_rfl (fun x _ => ?_)
    (fun x hx y hy he => ?_)).symm
  · rw [List.mem_range'_1]; have := fm_lt Hp7 s x; omega
  · rw [List.mem_range'_1] at hx hy
    have h := congrArg (fun n : ℕ => (n : ZMod p)) he
    simp only [cast_fm] at h
    have e := mul_left_cancel₀ (natCast_ne_zero_lt (p := p) s ⟨by omega, by omega⟩) h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at e
    exact e

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : term_id.
`χ(su) χ(1 − su) conj χ(s) conj χ(1 − s) = χ(u) χ(ψ(s, u))`. -/
theorem term_id (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (s u : ℕ) (Hs : 2 ≤ s ∧ s ≤ p - 1) (_Hu : u < p) :
    emul (fJ p π (fm p s u)) (gJ p π s) = emul (chn p π u) (chn p π (psi p s u)) := by
  haveI := Fact.mk Hp
  have Hsr : 1 ≤ s ∧ s ≤ p - 1 := ⟨by omega, Hs.2⟩
  have Hsb := sb_range (p := p) s Hs
  rw [fJ, gJ, chn_conj Hp Hp7 Hdiv Hn Ht s Hsr, chn_conj Hp Hp7 Hdiv Hn Ht _ Hsb]
  have E1 : emul (chn p π (fm p s u)) (chn p π (finv p s)) = chn p π u := by
    rw [← chn_mul Hp Hp7 Hdiv Hn Ht]
    refine chn_eq_of_cast Hp Hp7 Hdiv Hn Ht _ _ ?_
    rw [ZMod.natCast_mod, Nat.cast_mul, cast_fm, finv_eq_inv p s Hp Hsr,
      mul_assoc, mul_comm (u : ZMod p), ← mul_assoc,
      mul_inv_cancel₀ (natCast_ne_zero_lt (p := p) s ⟨by omega, by omega⟩), one_mul]
  have E2 : emul (chn p π (sb p (fm p s u))) (chn p π (finv p (sb p s)))
      = chn p π (psi p s u) := by
    rw [psi]; exact (chn_mul Hp Hp7 Hdiv Hn Ht _ _).symm
  rw [← E1, ← E2]
  apply toQA_injective
  simp only [toQA_emul]; ring

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : sb_unit. -/
theorem sb_unit (Hp7 : 7 ≤ p) (s : ℕ) (Hs : s < p) (H1 : s ≠ 1) :
    1 ≤ sb p s ∧ sb p s ≤ p - 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | h
  · rw [sb_0 Hp7]; omega
  · rw [sb, Nat.mod_eq_of_lt (by omega)]; omega

/-- `ψ(s, u) = (1 − s u)(1 − s)⁻¹` in `ZMod p`. -/
theorem cast_psi (Hp : p.Prime) (Hp7 : 7 ≤ p) (s u : ℕ) (Hs : s < p) (H1 : s ≠ 1) :
    ((psi p s u : ℕ) : ZMod p) = (1 - s * u) * (1 - (s : ZMod p))⁻¹ := by
  rw [psi, cast_fm, cast_sb _ (fm_lt Hp7 s u).le, cast_fm,
    finv_eq_inv p _ Hp (sb_unit Hp7 s Hs H1), cast_sb s Hs.le]

theorem one_sub_ne_zero' (Hp7 : 7 ≤ p) (s : ℕ) (Hs : s < p) (H1 : s ≠ 1) :
    (1 - (s : ZMod p)) ≠ 0 := by
  intro h
  have e : ((s : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by push_cast; linear_combination -h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt Hs, Nat.mod_eq_of_lt (by omega)] at e
  exact H1 e

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : cg_psi. `(1 − s) ψ(s, u) ≡ 1 − s u`. -/
theorem cg_psi (Hp : p.Prime) (Hp7 : 7 ≤ p) (s u : ℕ) (Hs : s < p) (H1 : s ≠ 1) (_Hu : u < p) :
    (p : ℤ) ∣ (1 - (s : ℤ)) * (psi p s u : ℤ) - (1 - (s : ℤ) * u) := by
  haveI := Fact.mk Hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [cast_psi Hp Hp7 s u Hs H1]
  field_simp [one_sub_ne_zero' Hp7 s Hs H1]
  ring

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : P_ndvd_small. -/
theorem P_ndvd_small (z : ℤ) (Hz : 0 < z ∧ z < p) : ¬ (p : ℤ) ∣ z := fun h =>
  absurd (Int.eq_zero_of_dvd_of_nonneg_of_lt Hz.1.le Hz.2 h) Hz.1.ne'

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : psi_ne_u. -/
theorem psi_ne_u (Hp : p.Prime) (Hp7 : 7 ≤ p) (s u : ℕ) (Hs : s < p) (H1 : s ≠ 1)
    (Hu : 2 ≤ u ∧ u ≤ p - 1) : psi p s u ≠ u := by
  intro hc
  apply P_ndvd_small (p := p) ((u : ℤ) - 1) ⟨by omega, by omega⟩
  have h := cg_psi Hp Hp7 s u Hs H1 (by omega)
  rw [hc] at h
  convert h using 1; ring

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : psi_inj. -/
theorem psi_inj (Hp : p.Prime) (Hp7 : 7 ≤ p) (s s' u : ℕ) (Hs : s < p) (H1 : s ≠ 1)
    (Hs' : s' < p) (H1' : s' ≠ 1) (Hu : 2 ≤ u ∧ u ≤ p - 1) (He : psi p s u = psi p s' u) :
    s = s' := by
  haveI := Fact.mk Hp
  have h := congrArg (fun n : ℕ => (n : ZMod p)) He
  simp only [cast_psi Hp Hp7 _ u Hs H1, cast_psi Hp Hp7 _ u Hs' H1'] at h
  have ha := one_sub_ne_zero' Hp7 s Hs H1
  have hb := one_sub_ne_zero' Hp7 s' Hs' H1'
  have hu := one_sub_ne_zero' Hp7 u (by omega) (by omega)
  field_simp at h
  have h2 : ((s : ZMod p) - s') * (1 - u) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have e : (s : ZMod p) = s' := sub_eq_zero.1 h3
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt Hs, Nat.mod_eq_of_lt Hs'] at e
    exact e
  · exact absurd h3 hu

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : psi_0. -/
theorem psi_0 (Hp7 : 7 ≤ p) (u : ℕ) : psi p 0 u = 1 := by
  change sb p ((0 * u) % p) * finv p (sb p 0) % p = 1
  rw [Nat.zero_mul, Nat.zero_mod, sb_0 Hp7, finv_1 p (by omega), Nat.one_mul,
    Nat.mod_eq_of_lt (by omega)]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : psi_one. -/
theorem psi_one (Hp : p.Prime) (s : ℕ) (Hs : 2 ≤ s ∧ s ≤ p - 1) : psi p s 1 = 1 := by
  have hsb := sb_range (p := p) s Hs
  rw [psi, show fm p s 1 = s by rw [fm, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]]
  exact inv_correct p _ Hp hsb

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : D_nodup. -/
theorem D_nodup : (0 :: List.range' 2 (p - 2)).Nodup :=
  List.nodup_cons.2 ⟨by simp [List.mem_range'_1], List.nodup_range'⟩

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : K_one. `K 1 = p − 2`. -/
theorem K_one (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) : K p π 1 = eZ ((p - 2 : ℕ) : ℤ) := by
  rw [K, Esum_ext _ (fun _ => eone), Esum_const_one, List.length_range']
  intro x hx
  rw [List.mem_range'_1] at hx
  rw [psi_one Hp x ⟨by omega, by omega⟩, chn_one Hp Hp7 Hdiv Hn Ht]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : K_gen. `K u = −χ(u) − 1` for `2 ≤ u ≤ p − 1`. -/
theorem K_gen (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (u : ℕ) (Hu : 2 ≤ u ∧ u ≤ p - 1) :
    K p π u = esub (eopp (chn p π u)) eone := by
  have huin : u ∈ List.range' 0 p := by rw [List.mem_range'_1]; omega
  have hmem : ∀ x ∈ (0 :: List.range' 2 (p - 2)), x < p ∧ x ≠ 1 := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · rw [List.mem_range'_1] at hx; omega
  have Hbij : Esum (fun s => chn p π (psi p s u)) (0 :: List.range' 2 (p - 2))
      = Esum (chn p π) (del u (List.range' 0 p)) := by
    refine Esum_bij2 (chn p π) _ _ (fun s => psi p s u) D_nodup ?_ (fun x hx => ?_)
      (fun x hx y hy he => ?_)
    · have HL := length_del u _ List.nodup_range' huin
      rw [List.length_range'] at HL
      rw [List.length_cons, List.length_range']; omega
    · obtain ⟨h1, h2⟩ := hmem x hx
      beta_reduce
      rw [In_del, List.mem_range'_1]
      have hlt : psi p x u < p := fm_lt Hp7 _ _
      exact ⟨⟨Nat.zero_le _, by omega⟩, psi_ne_u Hp Hp7 x u h1 h2 Hu⟩
    · obtain ⟨h1, h2⟩ := hmem x hx
      obtain ⟨h3, h4⟩ := hmem y hy
      exact psi_inj Hp Hp7 x y u h1 h2 h3 h4 Hu he
  rw [Esum_cons, psi_0 Hp7, chn_one Hp Hp7 Hdiv Hn Ht] at Hbij
  have Hzero : Esum (chn p π) (List.range' 0 p) = ezero := char_sum_zero_full Hp Hp7 Hdiv Hn Ht
  rw [Esum_del _ u _ List.nodup_range' huin, ← Hbij] at Hzero
  apply toQA_injective
  have h := congrArg toQA Hzero
  rw [K]
  simp only [toQA_eadd, toQA_ezero, toQA_eone] at h
  rw [toQA_esub, show eopp (chn p π u) = esub ezero (chn p π u) by
    apply toQA_injective; rw [toQA_esub, toQA_ezero]; ext <;> simp [toQA, eopp], toQA_esub,
    toQA_ezero, toQA_eone]
  linear_combination h

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : Esum_opp. -/
theorem Esum_opp (f : ℕ → Eis) (l : List ℕ) :
    Esum (fun x => eopp (f x)) l = eopp (Esum f l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Esum_cons, Esum_cons, ih]; ext <;> simp [eadd, eopp] <;> ring

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : seq1p. -/
theorem seq1p (Hp7 : 7 ≤ p) : List.range' 1 (p - 1) = 1 :: List.range' 2 (p - 2) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  rw [show q + 2 - 1 = q + 1 by omega, Nat.add_sub_cancel]; rfl

theorem toQA_eopp (z : Eis) : toQA (eopp z) = -toQA z := by
  rw [show eopp z = esub ezero z by ext <;> simp [esub, eadd, eopp, ezero], toQA_esub,
    toQA_ezero, zero_sub]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : sum_ch_tail. `Σ_{u=2}^{p−1} χ(u) = −1`. -/
theorem sum_ch_tail (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) : Esum (chn p π) (List.range' 2 (p - 2)) = eopp eone := by
  have H : Esum (chn p π) (List.range' 1 (p - 1)) = ezero := char_sum_zero Hp Hp7 Hdiv Hn Ht
  rw [seq1p Hp7, Esum_cons, chn_one Hp Hp7 Hdiv Hn Ht] at H
  apply toQA_injective
  have h := congrArg toQA H
  rw [toQA_eadd, toQA_eone, toQA_ezero] at h
  rw [toQA_eopp, toQA_eone]; linear_combination h

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : sum_chsq_tail.
`Σ_{u=2}^{p−1} conj χ(u) = −1`. -/
theorem sum_chsq_tail (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) :
    Esum (fun u => econj (chn p π u)) (List.range' 2 (p - 2)) = eopp eone := by
  rw [← econj_Esum, sum_ch_tail Hp Hp7 Hdiv Hn Ht]; rfl

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : Esum_split01. -/
theorem Esum_split01 (Hp7 : 7 ≤ p) (F : ℕ → Eis) :
    Esum F (List.range' 0 p) = eadd (F 0) (eadd (F 1) (Esum F (List.range' 2 (p - 2)))) := by
  rw [seq0p Hp7, Esum_cons, Esum_cons]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : gJ_0. -/
theorem gJ_0 (Hp : p.Prime) (Hn : enorm π = p) : gJ p π 0 = ezero := by
  rw [gJ, chn_zero Hp Hn, econj_zero]
  apply toQA_injective; simp [toQA_emul, toQA_ezero]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : gJ_1. -/
theorem gJ_1 (Hp : p.Prime) (Hn : enorm π = p) : gJ p π 1 = ezero := by
  rw [gJ, sb_1, chn_zero Hp Hn, econj_zero]
  apply toQA_injective; simp [toQA_emul, toQA_ezero]

/-- ORACLE: spectral-theory/CEisensteinNormJ.v : norm_Jsum. **`N(J(χ, χ)) = p`.** -/
theorem norm_Jsum (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) : enorm (Jsum p π) = p := by
  set L := List.range' 0 p
  have HB : Esum (gJ p π) L = econj (Esum (fJ p π) L) := by
    rw [econj_Esum]; exact Esum_ext _ _ _ fun x _ => gJ_conj x
  have Hstep1 : emul (Esum (fJ p π) L) (Esum (gJ p π) L)
      = Esum (fun s => Esum (fun t => emul (fJ p π t) (gJ p π s)) L)
          (List.range' 2 (p - 2)) := by
    rw [Esum_prod, Esum_swap, Esum_split01 Hp7]
    have Z0 : Esum (fun t => emul (fJ p π t) (gJ p π 0)) L = ezero :=
      Esum_zero_ext _ _ fun x _ => by
        rw [gJ_0 Hp Hn]; apply toQA_injective; simp [toQA_emul, toQA_ezero]
    have Z1 : Esum (fun t => emul (fJ p π t) (gJ p π 1)) L = ezero :=
      Esum_zero_ext _ _ fun x _ => by
        rw [gJ_1 Hp Hn]; apply toQA_injective; simp [toQA_emul, toQA_ezero]
    rw [Z0, Z1, eadd_0, eadd_0]
  have Hstep2 : Esum (fun s => Esum (fun t => emul (fJ p π t) (gJ p π s)) L)
        (List.range' 2 (p - 2))
      = Esum (fun u => emul (chn p π u) (K p π u)) L := by
    rw [Esum_ext _ (fun s => Esum (fun u => emul (chn p π u) (chn p π (psi p s u))) L)]
    · rw [Esum_swap]
      exact Esum_ext _ _ _ fun u _ => by rw [K, Esum_scale_l]
    · intro s hs
      rw [List.mem_range'_1] at hs
      rw [mulmod_bij Hp Hp7 s ⟨by omega, by omega⟩ (fun t => emul (fJ p π t) (gJ p π s))]
      refine Esum_ext _ _ _ fun u hu => ?_
      rw [List.mem_range'_1] at hu
      exact term_id Hp Hp7 Hdiv Hn Ht s u ⟨by omega, by omega⟩ (by omega)
  have Hstep3 : Esum (fun u => emul (chn p π u) (K p π u)) L = eZ (p : ℤ) := by
    rw [Esum_split01 Hp7, chn_zero Hp Hn, chn_one Hp Hp7 Hdiv Hn Ht, K_one Hp Hp7 Hdiv Hn Ht,
      Esum_ext _ (fun u => eopp (eadd (econj (chn p π u)) (chn p π u)))]
    · rw [Esum_opp, Esum_add, sum_ch_tail Hp Hp7 Hdiv Hn Ht, sum_chsq_tail Hp Hp7 Hdiv Hn Ht]
      apply toQA_injective
      simp only [toQA_eadd, toQA_emul, toQA_eopp, toQA_ezero, toQA_eone, toQA_eZ]
      push_cast [show 2 ≤ p by omega]
      ring
    · intro u hu
      rw [List.mem_range'_1] at hu
      rw [K_gen Hp Hp7 Hdiv Hn Ht u ⟨by omega, by omega⟩,
        ← cuberoot_sq _ (chn_cuberoot Hp Hn u ⟨by omega, by omega⟩)]
      apply toQA_injective
      simp only [toQA_eadd, toQA_emul, toQA_eopp, toQA_esub, toQA_eone]
      ring
  rw [HB, JsumF Hp Hp7 Hn, Hstep2, Hstep3, emul_econj] at Hstep1
  exact congrArg Eis.ea Hstep1

/-! ## mathlib: `Jsum` is `jacobiSum χ χ`, of norm `p` -/

/-- **Rocq's `Jsum` is mathlib's Jacobi sum `J(χ, χ)`** of the cubic `MulChar` `chnMC`. -/
theorem Jsum_eq_jacobiSum [NeZero p] (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1)
    (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom)) :
    toQA (Jsum p π) = jacobiSum (chnMC Hp Hp7 Hdiv Hn Ht) (chnMC Hp Hp7 Hdiv Hn Ht) := by
  haveI := Fact.mk Hp
  have key : ∀ g : ZMod p → EisQA, ∑ n ∈ Finset.range p, g n = ∑ x : ZMod p, g x := by
    intro g
    refine Finset.sum_nbij' (fun n : ℕ => (n : ZMod p)) ZMod.val (by simp)
      (fun x _ => Finset.mem_range.2 (ZMod.val_lt x)) (fun n hn => ?_)
      (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hn)]
  rw [Jsum, toQA_Esum, jacobiSum, ← key, ← List.sum_toFinset _ List.nodup_range']
  have hfs : (List.range' 2 (p - 2)).toFinset = Finset.Ico 2 p := by
    ext k; simp [List.mem_range'_1]; omega
  rw [hfs]
  have hsub : Finset.Ico 2 p ⊆ Finset.range p := fun k hk => by
    rw [Finset.mem_Ico] at hk; exact Finset.mem_range.2 hk.2
  rw [← Finset.sum_subset hsub fun k hk hk' => ?_]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    rw [toQA_emul, ← chnMC_natCast Hp Hp7 Hdiv Hn Ht, ← chnMC_natCast Hp Hp7 Hdiv Hn Ht,
      cast_one_add_sub n (by omega)]
  · rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico, not_and_or] at hk'
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [Nat.cast_zero, MulChar.map_zero, zero_mul]
    · rw [Nat.cast_one, sub_self, MulChar.map_zero, mul_zero]

/-- **`N(J(χ, χ)) = p`** for mathlib's Jacobi sum of the cubic residue character. -/
theorem norm_jacobiSum_chnMC [NeZero p] (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1)
    (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom)) :
    QuadraticAlgebra.norm (jacobiSum (chnMC Hp Hp7 Hdiv Hn Ht) (chnMC Hp Hp7 Hdiv Hn Ht))
      = p := by
  rw [← Jsum_eq_jacobiSum Hp Hp7 Hdiv Hn Ht, ← enorm_eq_norm, norm_Jsum Hp Hp7 Hdiv Hn Ht]

end NormJ

end TDLean.Spectral.CEisensteinNormJ
