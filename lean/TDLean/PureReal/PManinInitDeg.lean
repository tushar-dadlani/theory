/-
  TDLean.PureReal.PManinInitDeg -- **H496: the x-coordinate of `P₁ − P₀` in lowest terms, `u₋₁/v₋₁`, is a neighbour
  of `x(P₁) = t^p` for Manin's relation, and its height is `N + 1` (`N` the affine point count), with no axioms at
  all** (move 12).

  `P₁ = (T, Y)`, `T = t^p`, `Y = f^{(p−1)/2}`, on the twist `f(t)Y² = f(X)` (`FrobP.fY`); `P₀ = (t, 1)`. The chord
  through `P₁` and `−P₀` gives `x(P₁ − P₀) = Nm/Dn`, `Nm = f(Y + 1)² − (t + T)(T − t)²`, `Dn = (T − t)²`.
  With `f = Z·f₂`, `Y + 1 = Q·Y₃`, `T − t = Z·Q·R` (`PManinInit`):
  * `Manin.fac_u`, `Manin.fac_v`: `Nm = G·u₋₁`, `Dn = G·v₋₁` for `G = Z·Q²`, `u₋₁ = f₂Y₃² − (t + T)·Z·R²`,
    `v₋₁ = Z·R²`;
  * `Manin.chord`: `Bq(T, 1; Nm, Dn) = Dn·K·(fY² − f(T))` (a ring identity), so **`InitD.bq0`**:
    `Bq(T, 1; u₋₁, v₋₁) = 0` (cancelling the monic `G²`);
  * `Manin.nm_alt`: `Nm = T²t + Tt² − t³ + AT + B + 2fY + f` modulo `fY² = f(T)`, so `Nm` is monic of degree `2p + 1`
    (`InitD.TE_nm`); **`InitD.hasH_m1`**: `max(deg u₋₁, deg v₋₁) = |Z| + 2|R| + 1`; **`InitD.hasH_T`**:
    `(T : 1)` has height `p`.

  Guards: `TDLean/Audit/PureRealWave596.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PManinInit

set_option autoImplicit false

namespace TDLean.PureReal

namespace Manin

variable {α : Type} (S : CR α)

local infixl:65 " ⊞ " => CR.add S
local infixl:65 " ⊟ " => CR.sub S
local infixl:70 " ⊠ " => CR.mul S
local notation "k#" n => CR.nc S n

def nmE (t T A B Y : α) : α := fF S t A B ⊠ (Y ⊞ S.one) ⊠ (Y ⊞ S.one) ⊟ (t ⊞ T) ⊠ (T ⊟ t) ⊠ (T ⊟ t)
def dnE (t T : α) : α := (T ⊟ t) ⊠ (T ⊟ t)
def kE (t T A B Y : α) : α :=
  (k# 4) ⊠ t ⊠ t ⊠ t ⊞ (k# 4) ⊠ Y ⊠ t ⊠ t ⊠ t ⊞ Y ⊠ Y ⊠ t ⊠ t ⊠ t ⊟ T ⊠ T ⊠ T ⊞ (k# 3) ⊠ B ⊞ (k# 4) ⊠ B ⊠ Y ⊞
    B ⊠ Y ⊠ Y ⊞ (k# 4) ⊠ A ⊠ t ⊞ (k# 4) ⊠ A ⊠ Y ⊠ t ⊞ A ⊠ Y ⊠ Y ⊠ t ⊟ A ⊠ T

theorem chord_id (t T A B Y : α) :
    S.eqv (Bq S t A B T S.one (nmE S t T A B Y) (dnE S t T))
      (S.add S.zero (S.mul (S.mul (dnE S t T) (kE S t T A B Y)) (S.sub (fF S t A B ⊠ Y ⊠ Y) (fF S T A B)))) := by
  unfold Bq W0 W1 W2 nmE dnE kE fF
  cring

/-- **The chord identity.** -/
theorem chord {t T A B Y : α} (hY : S.eqv (fF S t A B ⊠ Y ⊠ Y) (fF S T A B)) :
    S.eqv (Bq S t A B T S.one (nmE S t T A B Y) (dnE S t T)) S.zero :=
  S.eqv_lin1 (chord_id S t T A B Y) (S.sub_zero_of hY)

theorem nm_id (t T A B Y : α) :
    S.eqv (nmE S t T A B Y) (S.add (T ⊠ T ⊠ t ⊞ (T ⊠ t ⊠ t ⊟ t ⊠ t ⊠ t ⊞ A ⊠ T ⊞ B ⊞ (k# 2) ⊠ fF S t A B ⊠ Y ⊞
      fF S t A B)) (S.mul S.one (S.sub (fF S t A B ⊠ Y ⊠ Y) (fF S T A B)))) := by
  unfold nmE fF
  cring

theorem nm_alt {t T A B Y : α} (hY : S.eqv (fF S t A B ⊠ Y ⊠ Y) (fF S T A B)) :
    S.eqv (nmE S t T A B Y) (T ⊠ T ⊠ t ⊞ (T ⊠ t ⊠ t ⊟ t ⊠ t ⊠ t ⊞ A ⊠ T ⊞ B ⊞ (k# 2) ⊠ fF S t A B ⊠ Y ⊞
      fF S t A B)) := by
  refine S.eqv_lin1 (nm_id S t T A B Y) (S.sub_zero_of hY)

theorem fac_u {f Z f2 y1 Q y3 d R s : α} (h1 : S.eqv f (Z ⊠ f2)) (h2 : S.eqv y1 (Q ⊠ y3))
    (h3 : S.eqv d (Z ⊠ Q ⊠ R)) :
    S.eqv (f ⊠ y1 ⊠ y1 ⊟ s ⊠ d ⊠ d) ((Z ⊠ Q ⊠ Q) ⊠ (f2 ⊠ y3 ⊠ y3 ⊟ s ⊠ Z ⊠ R ⊠ R)) := by
  refine S.eqv_lin1 (k := y1 ⊠ y1) (h := f ⊟ Z ⊠ f2) ?_ (S.sub_zero_of h1)
  refine S.eqv_lin2 (k1 := Z ⊠ f2 ⊠ (y1 ⊞ Q ⊠ y3)) (h1 := y1 ⊟ Q ⊠ y3)
    (k2 := S.neg (s ⊠ (d ⊞ Z ⊠ Q ⊠ R))) (h2 := d ⊟ Z ⊠ Q ⊠ R) ?_ (S.sub_zero_of h2) (S.sub_zero_of h3)
  cring

theorem fac_v {Z Q d R : α} (h3 : S.eqv d (Z ⊠ Q ⊠ R)) :
    S.eqv (d ⊠ d) ((Z ⊠ Q ⊠ Q) ⊠ (Z ⊠ R ⊠ R)) := by
  refine S.eqv_lin1 (k := d ⊞ Z ⊠ Q ⊠ R) (h := d ⊟ Z ⊠ Q ⊠ R) ?_ (S.sub_zero_of h3)
  cring

theorem bq_resp (t A B u v : α) {x y x' y' : α} (hx : S.eqv x x') (hy : S.eqv y y') :
    S.eqv (Bq S t A B u v x y) (Bq S t A B u v x' y') :=
  S.add_resp (S.add_resp (S.mul_resp (S.mresp_r _ hx) hx) (S.mul_resp (S.mresp_r _ hx) hy))
    (S.mul_resp (S.mresp_r _ hy) hy)

theorem bq_hom (t A B u v x y g : α) :
    S.eqv (Bq S t A B u v (g ⊠ x) (g ⊠ y)) ((g ⊠ g) ⊠ Bq S t A B u v x y) := by
  unfold Bq
  generalize W0 S t u v = w0
  generalize W1 S t A B u v = w1
  generalize W2 S t A B u v = w2
  cring

end Manin

namespace InitD

open Init

variable (j k A B : Nat) (hp : Factor.EuclidLoop.IsPrime (j + 2))

set_option quotPrecheck false in
local notation "SS" => (Fp.fpDF j hp).R
set_option quotPrecheck false in
local notation "PP" => CR.polyCR (Fp.fpDF j hp).R

/-- `u₋₁ = f₂Y₃² − (t + T)·Z·R²`. -/
def uM : List Nat :=
  (PP).sub ((PP).mul ((PP).mul (f2P j k A B hp) (y3P j k A B hp)) (y3P j k A B hp))
    ((PP).mul ((PP).mul ((PP).mul ((PP).add (SS).pX (FrobP.tT j hp)) (zP j k A B hp)) (rP j k A B hp))
      (rP j k A B hp))
/-- `v₋₁ = Z·R²`. -/
def vM : List Nat := (PP).mul ((PP).mul (zP j k A B hp) (rP j k A B hp)) (rP j k A B hp)
/-- `G = Z·Q²`. -/
def gM : List Nat := (PP).mul ((PP).mul (zP j k A B hp) (qP j k A B hp)) (qP j k A B hp)

def nm : List Nat := Manin.nmE (PP) (SS).pX (FrobP.tT j hp) (CR.pC A) (CR.pC B) (yP j k A B hp)
def dn : List Nat := Manin.dnE (PP) (SS).pX (FrobP.tT j hp)

theorem gu (hj : j = k + k + 1) : (PP).eqv (nm j k A B hp) ((PP).mul (gM j k A B hp) (uM j k A B hp)) :=
  Manin.fac_u (PP) (Init.f_fac j k A B hp) (Init.y_fac j k A B hp hj) (Init.T_fac j k A B hp)

theorem gv : (PP).eqv (dn j hp) ((PP).mul (gM j k A B hp) (vM j k A B hp)) :=
  Manin.fac_v (PP) (Init.T_fac j k A B hp)

theorem fy (hj : j = k + k + 1) : (PP).eqv ((PP).mul ((PP).mul (fP j A B hp) (yP j k A B hp)) (yP j k A B hp))
    (Manin.fF (PP) (FrobP.tT j hp) (CR.pC A) (CR.pC B)) := FrobP.fY j hp k hj A B

theorem TE_Z (i : Nat) : (SS).TE ((SS).prodLin (sel j k A B i (j + 2))) (sel j k A B i (j + 2)).length (SS).one :=
  (SS).prodLin_TE _

theorem one_mul3 : (SS).eqv ((SS).mul ((SS).mul (SS).one (SS).one) (SS).one) (SS).one := by cring

theorem TE_G : (SS).TE (gM j k A B hp)
    ((sel j k A B 2 (j + 2)).length + ((sel j k A B 2 (j + 2)).length + (sel j k A B 0 (j + 2)).length)) (SS).one :=
  (SS).TE_resp ((SS).pe_refl _) (one_mul3 j hp)
    ((SS).TE_mul ((SS).TE_mul (TE_Z j k A B hp 0) (TE_Z j k A B hp 2)) (TE_Z j k A B hp 2))

theorem TE_v : (SS).TE (vM j k A B hp)
    ((sel j k A B 1 (j + 2)).length + ((sel j k A B 1 (j + 2)).length + (sel j k A B 0 (j + 2)).length)) (SS).one :=
  (SS).TE_resp ((SS).pe_refl _) (one_mul3 j hp)
    ((SS).TE_mul ((SS).TE_mul (TE_Z j k A B hp 0) (TE_Z j k A B hp 1)) (TE_Z j k A B hp 1))

/-- **`Bq(T, 1; u₋₁, v₋₁) = 0`.** -/
theorem bq0 (hj : j = k + k + 1) : (PP).eqv (Manin.Bq (PP) (SS).pX (CR.pC A) (CR.pC B) (FrobP.tT j hp) (PP).one
    (uM j k A B hp) (vM j k A B hp)) (PP).zero := by
  have hc := Manin.chord (PP) (fy j k A B hp hj)
  have e1 := Manin.bq_resp (PP) (SS).pX (CR.pC A) (CR.pC B) (FrobP.tT j hp) (PP).one (gu j k A B hp hj) (gv j k A B hp)
  have e2 := Manin.bq_hom (PP) (SS).pX (CR.pC A) (CR.pC B) (FrobP.tT j hp) (PP).one (uM j k A B hp) (vM j k A B hp)
    (gM j k A B hp)
  have hz : (PP).eqv ((PP).mul ((PP).mul (gM j k A B hp) (gM j k A B hp))
      (Manin.Bq (PP) (SS).pX (CR.pC A) (CR.pC B) (FrobP.tT j hp) (PP).one (uM j k A B hp) (vM j k A B hp)))
      (PP).zero := (PP).trans ((PP).symm e2) ((PP).trans ((PP).symm e1) hc)
  have tg := (SS).TE_mul (TE_G j k A B hp) (TE_G j k A B hp)
  exact (Fp.fpDF j hp).cancel0 tg.1 (fun e => (Fp.fpDF j hp).one_ne_zero
    ((SS).trans ((SS).symm ((SS).trans tg.2 ((SS).one_mul _))) e)) hz

/-! ## Degrees -/

theorem lt_of_eq {a b : Nat} (d : Nat) (h : b = a + d + 1) : a < b :=
  h ▸ Nat.lt_succ_of_le (Nat.le_add_right a d)

theorem TE_f : (SS).TE (fP j A B hp) 3 (SS).one := by
  have t3 : (SS).TE ((PP).mul ((PP).mul (SS).pX (SS).pX) (SS).pX) 3 ((SS).mul ((SS).mul (SS).one (SS).one) (SS).one) :=
    (SS).TE_mul ((SS).TE_mul (SS).TE_X (SS).TE_X) (SS).TE_X
  have t1 : (SS).DL ((PP).mul (CR.pC A) (SS).pX) 1 := ((SS).TE_mul ((SS).TE_C A) (SS).TE_X).1
  have ta := (SS).TE_add ((SS).TE_add t3 ((SS).TE_low (lt_of_eq 1 rfl) t1))
    ((SS).TE_low (lt_of_eq 2 rfl) ((SS).DL_C B))
  unfold fP Manin.fF
  refine (SS).TE_resp ((SS).pe_refl _) ?_ ta
  cring

/-- **`Nm` is monic of degree `2p + 1`.** -/
theorem TE_nm (hj : j = k + k + 1) : (SS).TE (nm j k A B hp) (1 + ((j + 2) + (j + 2))) (SS).one := by
  have hT := FrobP.TE_T j hp
  have hf := TE_f j A B hp
  have hY : (SS).TE (yP j k A B hp) (3 * (k + 1)) ((SS).pw (SS).one (k + 1)) := (SS).TE_pw hf (k + 1)
  have e := Manin.nm_alt (PP) (fy j k A B hp hj)
  -- the top term `T²t`
  have t0 := (SS).TE_mul ((SS).TE_mul hT hT) (SS).TE_X
  have d1 : (SS).DL ((PP).mul ((PP).mul (FrobP.tT j hp) (SS).pX) (SS).pX) (1 + (1 + (j + 2))) :=
    ((SS).TE_mul ((SS).TE_mul hT (SS).TE_X) (SS).TE_X).1
  have d2 : (SS).DL ((PP).mul ((PP).mul (SS).pX (SS).pX) (SS).pX) (1 + (1 + 1)) :=
    ((SS).TE_mul ((SS).TE_mul (SS).TE_X (SS).TE_X) (SS).TE_X).1
  have d3 : (SS).DL ((PP).mul (CR.pC A) (FrobP.tT j hp)) ((j + 2) + 0) := ((SS).TE_mul ((SS).TE_C A) hT).1
  have d5 : (SS).DL ((PP).mul ((PP).mul ((PP).nc 2) (fP j A B hp)) (yP j k A B hp)) (3 * (k + 1) + (3 + 0)) :=
    ((SS).TE_mul ((SS).TE_mul ((SS).TE_nc 2) hf) hY).1
  have hk : 3 * (k + 1) + (3 + 0) < 1 + ((j + 2) + (j + 2)) := lt_of_eq k (by rw [hj]; nring)
  have s := (SS).TE_add t0 ((SS).TE_add ((SS).TE_add ((SS).TE_add ((SS).TE_add ((SS).TE_add
    ((SS).TE_low (lt_of_eq j (by nring)) d1)
    ((SS).TE_neg ((SS).TE_low (lt_of_eq (j + j + 1) (by nring)) d2)))
    ((SS).TE_low (lt_of_eq (j + 2) (by nring)) d3))
    ((SS).TE_low (lt_of_eq (j + j + 4) (by nring)) ((SS).DL_C B)))
    ((SS).TE_low hk d5))
    ((SS).TE_low (lt_of_eq (j + j + 1) (by nring)) hf.1))
  refine (SS).TE_resp ((PP).symm e) ?_ s
  cring

/-- **The height of `(u₋₁ : v₋₁)` is `|Z| + 2|R| + 1`.** -/
theorem hasH_m1 (hj : j = k + k + 1) : (SS).HasH (uM j k A B hp) (vM j k A B hp)
    ((sel j k A B 0 (j + 2)).length + 2 * (sel j k A B 1 (j + 2)).length + 1) := by
  have hl := Init.len_sum j k A B (j + 2)
  have hgu : (SS).TE ((PP).mul (gM j k A B hp) (uM j k A B hp))
      (((sel j k A B 0 (j + 2)).length + 2 * (sel j k A B 1 (j + 2)).length + 1) +
        ((sel j k A B 2 (j + 2)).length + ((sel j k A B 2 (j + 2)).length + (sel j k A B 0 (j + 2)).length)))
      (SS).one := by
    refine (SS).TE_resp (gu j k A B hp hj) ((SS).refl _) ((SS).TE_idx ?_ (TE_nm j k A B hp hj))
    revert hl
    generalize (sel j k A B 0 (j + 2)).length = a
    generalize (sel j k A B 1 (j + 2)).length = b
    generalize (sel j k A B 2 (j + 2)).length = c
    intro hl
    rw [← hl]; nring
  have hu := (Fp.fpDF j hp).monic_quot (TE_G j k A B hp) hgu
  have hv := TE_v j k A B hp
  refine ⟨hu.1, (SS).DL_mono ?_ hv.1, Or.inl (fun e => (Fp.fpDF j hp).one_ne_zero ((SS).trans ((SS).symm hu.2) e))⟩
  generalize (sel j k A B 0 (j + 2)).length = a
  generalize (sel j k A B 1 (j + 2)).length = b
  exact Nat.le_trans (Nat.le_of_eq (by nring)) (Nat.le_succ _)

/-- **`(T : 1)` has height `p`.** -/
theorem hasH_T : (SS).HasH (FrobP.tT j hp) (PP).one (j + 2) :=
  ⟨(FrobP.TE_T j hp).1, (SS).DL_mono (Nat.zero_le _) ((SS).DL_C (SS).one),
    Or.inl (fun e => (Fp.fpDF j hp).one_ne_zero ((SS).trans ((SS).symm (FrobP.TE_T j hp).2) e))⟩

end InitD

end TDLean.PureReal
