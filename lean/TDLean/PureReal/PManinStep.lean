/-
  TDLean.PureReal.PManinStep -- **H494: Manin's degree recursion `d₊ + d₋ = 2d + 2` for points of the twisted curve
  written by their x-coordinates over `F[t]`, and its iteration to the quadratic law, with no axioms at all**
  (move 12).

  `F` is a discrete field, `A, B ∈ F` with `Δ = 4A³ + 27B² ≠ 0` and `2 ≠ 0`. A point is a pair `(u, v)` of
  polynomials in `F[t]` with Bezout data (`x = u/v` in lowest terms); its height is `max(deg u, deg v)`. The
  relation `Bq(u,v; u',v') = 0` of `PBiquad` says that `u'/v'` is the x-coordinate of `P ± P₀`, `x(P₀) = t`.
  * `Manin.rs_bez`, `Manin.h2_inv`: the Bezout relation `r·f + s·f' = 1` in `F[t]` from the resultant identity
    `(27B − 18At)·f + (6At² − 9Bt + 4A²)·f' = Δ`, and `2·h = 1`;
  * **`Manin.step`**: if `(u, v)` (height `d`) and `(u₋, v₋)` (height `d₋`) are coprime pairs with
    `Bq(u,v; u₋,v₋) = 0`, there is a coprime pair `(u₊, v₊)` with `Bq(u,v; u₊,v₊) = 0` and height `d₊` with
    **`d₊ + d₋ = 2d + 2`** (the parallelogram law for the degree; no group law is used);
  * **`Manin.quad_law`**: iterating from two neighbouring points of heights `e₀`, `e₁`, the heights are
    `n² + (e₁ − e₀ − 1)n + e₀`; since they are natural numbers, `n·e₀ ≤ n² + n + (n + 1)·e₁` for every `n`.

  Guards: `TDLean/Audit/PureRealWave594.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PGauss

set_option autoImplicit false

namespace TDLean.PureReal

namespace Manin

variable {α : Type} (F : DF α)

local notation "PP" => CR.polyCR F.R

/-- `Δ = 4A³ + 27B²`. -/
def Dl (S : CR α) (A B : α) : α := S.add (S.mul (S.nc 4) (S.mul A (S.mul A A))) (S.mul (S.nc 27) (S.mul B B))

theorem cp_nc (S : CR α) : ∀ k : Nat, S.PE (CR.pC (S.nc k)) ((S.polyCR).nc k)
  | 0 => S.pe_nil_cons (S.refl _) (S.pe_refl _)
  | 1 => S.pe_refl _
  | k + 2 => S.pe_trans (S.cp_add _ _) (S.padd_resp (cp_nc S (k + 1)) (S.pe_refl _))

def rB (A B : α) : List α :=
  (PP).mul (CR.pC (F.inv (Dl F.R A B))) ((PP).sub ((PP).mul ((PP).nc 27) (CR.pC B))
    ((PP).mul ((PP).mul ((PP).nc 18) (CR.pC A)) F.R.pX))
def sB (A B : α) : List α :=
  (PP).mul (CR.pC (F.inv (Dl F.R A B))) ((PP).add ((PP).sub ((PP).mul ((PP).mul ((PP).nc 6) (CR.pC A))
    ((PP).mul F.R.pX F.R.pX)) ((PP).mul ((PP).mul ((PP).nc 9) (CR.pC B)) F.R.pX))
    ((PP).mul ((PP).nc 4) ((PP).mul (CR.pC A) (CR.pC A))))

/-- **`r·f + s·f' = 1`** in `F[t]` (`Δ ≠ 0`). -/
theorem rs_bez {A B : α} (hD : ¬ F.R.eqv (Dl F.R A B) F.R.zero) :
    (PP).eqv ((PP).add ((PP).mul (rB F A B) (fF (PP) F.R.pX (CR.pC A) (CR.pC B)))
      ((PP).mul (sB F A B) (fD (PP) F.R.pX (CR.pC A)))) (PP).one := by
  have c4 : (PP).eqv (CR.pC (F.R.nc 4)) ((PP).nc 4) := cp_nc F.R 4
  have c27 : (PP).eqv (CR.pC (F.R.nc 27)) ((PP).nc 27) := cp_nc F.R 27
  have hA3 : (PP).eqv (CR.pC (F.R.mul A (F.R.mul A A))) ((PP).mul (CR.pC A) ((PP).mul (CR.pC A) (CR.pC A))) :=
    F.R.pe_trans (F.R.cp_mul _ _) (F.R.pmul_resp (F.R.pe_refl _) (F.R.cp_mul _ _))
  have hB2 : (PP).eqv (CR.pC (F.R.mul B B)) ((PP).mul (CR.pC B) (CR.pC B)) := F.R.cp_mul _ _
  have m4 : (PP).eqv (CR.pC (F.R.mul (F.R.nc 4) (F.R.mul A (F.R.mul A A))))
      ((PP).mul ((PP).nc 4) ((PP).mul (CR.pC A) ((PP).mul (CR.pC A) (CR.pC A)))) :=
    (PP).trans (F.R.cp_mul _ _) ((PP).mul_resp c4 hA3)
  have m27 : (PP).eqv (CR.pC (F.R.mul (F.R.nc 27) (F.R.mul B B)))
      ((PP).mul ((PP).nc 27) ((PP).mul (CR.pC B) (CR.pC B))) :=
    (PP).trans (F.R.cp_mul _ _) ((PP).mul_resp c27 hB2)
  have hc : (PP).eqv (CR.pC (Dl F.R A B)) ((PP).add ((PP).mul ((PP).nc 4) ((PP).mul (CR.pC A)
      ((PP).mul (CR.pC A) (CR.pC A)))) ((PP).mul ((PP).nc 27) ((PP).mul (CR.pC B) (CR.pC B)))) :=
    (PP).trans (F.R.cp_add _ _) ((PP).add_resp m4 m27)
  have hi : (PP).eqv ((PP).mul (CR.pC (F.inv (Dl F.R A B))) (CR.pC (Dl F.R A B))) (PP).one :=
    F.R.pe_trans (F.R.pe_symm (F.R.cp_mul _ _)) (F.R.cp_resp (F.R.trans (F.R.mul_comm _ _) (F.mul_inv _ hD)))
  have e1 : (PP).eqv ((PP).add ((PP).mul (rB F A B) (fF (PP) F.R.pX (CR.pC A) (CR.pC B)))
      ((PP).mul (sB F A B) (fD (PP) F.R.pX (CR.pC A))))
      ((PP).mul (CR.pC (F.inv (Dl F.R A B))) ((PP).add ((PP).mul ((PP).nc 4) ((PP).mul (CR.pC A)
      ((PP).mul (CR.pC A) (CR.pC A)))) ((PP).mul ((PP).nc 27) ((PP).mul (CR.pC B) (CR.pC B))))) := by
    unfold rB sB fF fD
    generalize CR.pC (F.inv (Dl F.R A B)) = c
    cring
  exact (PP).trans e1 ((PP).trans ((PP).mul_resp ((PP).refl _) ((PP).symm hc)) hi)

/-- `2·h = 1` in `F[t]` (`2 ≠ 0`). -/
theorem h2_inv (h2 : ¬ F.R.eqv (F.R.nc 2) F.R.zero) :
    (PP).eqv ((PP).mul ((PP).nc 2) (CR.pC (F.inv (F.R.nc 2)))) (PP).one :=
  F.R.pe_trans (F.R.pmul_resp (F.R.pe_symm (cp_nc F.R 2)) (F.R.pe_refl _))
    (F.R.pe_trans (F.R.pe_symm (F.R.cp_mul _ _)) (F.R.cp_resp (F.mul_inv _ h2)))

/-- **Manin's degree recursion**: `d₊ + d₋ = 2d + 2`. -/
theorem step {A B : α} (hD : ¬ F.R.eqv (Dl F.R A B) F.R.zero) (h2 : ¬ F.R.eqv (F.R.nc 2) F.R.zero)
    {u v um vm : List α} {d dm : Nat} (hb : F.R.Bez u v) (hbm : F.R.Bez um vm)
    (hq : (PP).eqv (Bq (PP) F.R.pX (CR.pC A) (CR.pC B) u v um vm) (PP).zero)
    (hh : F.R.HasH u v d) (hhm : F.R.HasH um vm dm) :
    ∃ (up vp : List α) (dp : Nat), F.R.Bez up vp ∧
      (PP).eqv (Bq (PP) F.R.pX (CR.pC A) (CR.pC B) u v up vp) (PP).zero ∧
      F.R.HasH up vp dp ∧ dp + dm = (d + 1) + (d + 1) := by
  obtain ⟨a, b, hab⟩ := hbm
  obtain ⟨a', b', hab'⟩ := hb
  have hs := step_alg (PP) (um := um) (vm := vm) (a := a) (b := b) (w0 := W0 (PP) F.R.pX u v)
    (w1 := W1 (PP) F.R.pX (CR.pC A) (CR.pC B) u v) (w2 := W2 (PP) F.R.pX (CR.pC A) (CR.pC B) u v) hab hq
  obtain ⟨e0, e1, e2⟩ := hs
  obtain ⟨x, y, z, hxyz⟩ := prim (PP) (t := F.R.pX) (A := CR.pC A) (B := CR.pC B) hab' (rs_bez F hD) (h2_inv F h2)
  have hbz := next_bez (PP) e0 e1 e2 hxyz
  have hnz := next_zero (PP) e0 e1 e2
  generalize alP (PP) um vm a b _ _ _ = al at e0 e1 e2 hbz hnz
  generalize beP (PP) um vm a b _ _ _ = be at e0 e1 e2 hbz hnz
  have hbez : F.R.Bez ((PP).neg be) al := ⟨_, _, hbz⟩
  obtain ⟨dp, hdp⟩ := F.hasH_ex (F.bez_nz hbez)
  refine ⟨(PP).neg be, al, dp, hbez, hnz, hdp, ?_⟩
  have g1 : F.R.HasH vm ((PP).neg um) dm := F.R.hasH_swap (F.R.hasH_neg_l hhm)
  have g2 : F.R.HasH al be dp := F.R.hasH_resp (F.R.pe_refl _) ((PP).neg_neg be)
    (F.R.hasH_swap (F.R.hasH_neg_l hdp))
  have G := F.gauss g1 g2
  have Wh := F.hW A B hh
  have G' : F.R.HasH3 (W0 (PP) F.R.pX u v) (W1 (PP) F.R.pX (CR.pC A) (CR.pC B) u v)
      (W2 (PP) F.R.pX (CR.pC A) (CR.pC B) u v) (dp + dm) := by
    refine F.R.hasH3_resp ((PP).symm e0) ((PP).trans ?_ ((PP).symm e1)) ((PP).trans ?_ ((PP).symm e2)) G
    · show (PP).eqv _ _
      cring
    · show (PP).eqv _ _
      cring
  exact F.R.hasH3_unique G' Wh

/-! ## Iteration: the quadratic law -/

theorem rec_new {n e0 e1 dd dd' dd'' : Nat} (H1 : dd + n * e0 + n = n * n + n * e1 + e0)
    (H2 : dd' + n * e0 = n * n + n + (n + 1) * e1) (H3 : dd'' + dd = (dd' + 1) + (dd' + 1)) :
    dd'' + (n + 1) * e0 = (n + 1) * (n + 1) + (n + 1) + (n + 1 + 1) * e1 := by
  have k : (dd'' + (n + 1) * e0) + (n * n + n * e1 + e0) =
      ((n + 1) * (n + 1) + (n + 1) + (n + 1 + 1) * e1) + (n * n + n * e1 + e0) := by
    calc (dd'' + (n + 1) * e0) + (n * n + n * e1 + e0) = (dd'' + (n + 1) * e0) + (dd + n * e0 + n) := by
          rw [H1]
      _ = (dd'' + dd) + n * e0 + n + (n + 1) * e0 := by nring
      _ = (dd' + 1) + (dd' + 1) + n * e0 + n + (n + 1) * e0 := by rw [H3]
      _ = (dd' + n * e0) + (dd' + n * e0) + 2 + n + e0 := by nring
      _ = (n * n + n + (n + 1) * e1) + (n * n + n + (n + 1) * e1) + 2 + n + e0 := by rw [H2]
      _ = ((n + 1) * (n + 1) + (n + 1) + (n + 1 + 1) * e1) + (n * n + n * e1 + e0) := by nring
  have k2 : (n * n + n * e1 + e0) + (dd'' + (n + 1) * e0) =
      (n * n + n * e1 + e0) + ((n + 1) * (n + 1) + (n + 1) + (n + 1 + 1) * e1) := by
    rw [Nat.add_comm (n * n + n * e1 + e0), Nat.add_comm (n * n + n * e1 + e0)]; exact k
  exact Factor.Pure.add_left_cancel' k2

theorem rec_old {n e0 e1 dd' : Nat} (H2 : dd' + n * e0 = n * n + n + (n + 1) * e1) :
    dd' + (n + 1) * e0 + (n + 1) = (n + 1) * (n + 1) + (n + 1) * e1 + e0 := by
  calc dd' + (n + 1) * e0 + (n + 1) = (dd' + n * e0) + e0 + n + 1 := by nring
    _ = (n * n + n + (n + 1) * e1) + e0 + n + 1 := by rw [H2]
    _ = (n + 1) * (n + 1) + (n + 1) * e1 + e0 := by nring

/-- The invariant of the iteration at step `n`. -/
def Inv (A B : α) (e0 e1 n : Nat) : Prop :=
  ∃ (u v u' v' : List α) (dd dd' : Nat), F.R.Bez u v ∧ F.R.Bez u' v' ∧
    (PP).eqv (Bq (PP) F.R.pX (CR.pC A) (CR.pC B) u' v' u v) (PP).zero ∧ F.R.HasH u v dd ∧ F.R.HasH u' v' dd' ∧
    dd + n * e0 + n = n * n + n * e1 + e0 ∧ dd' + n * e0 = n * n + n + (n + 1) * e1

theorem inv_all {A B : α} (hD : ¬ F.R.eqv (Dl F.R A B) F.R.zero) (h2 : ¬ F.R.eqv (F.R.nc 2) F.R.zero)
    {u0 v0 u1 v1 : List α} {e0 e1 : Nat} (hb0 : F.R.Bez u0 v0) (hb1 : F.R.Bez u1 v1)
    (hq : (PP).eqv (Bq (PP) F.R.pX (CR.pC A) (CR.pC B) u1 v1 u0 v0) (PP).zero)
    (hh0 : F.R.HasH u0 v0 e0) (hh1 : F.R.HasH u1 v1 e1) : ∀ n, Inv F A B e0 e1 n
  | 0 => ⟨u0, v0, u1, v1, e0, e1, hb0, hb1, hq, hh0, hh1, by nring, by nring⟩
  | n + 1 => by
    obtain ⟨u, v, u', v', dd, dd', b, b', q, h, h', H1, H2⟩ := inv_all hD h2 hb0 hb1 hq hh0 hh1 n
    obtain ⟨u'', v'', dd'', b'', q'', h'', H3⟩ := step F hD h2 b' b q h' h
    exact ⟨u', v', u'', v'', dd', dd'', b', b'', (PP).trans (bq_symm (PP) _ _ _ _ _ _ _) q'', h', h'',
      rec_old H2, rec_new H1 H2 H3⟩

/-- **The quadratic law**: from two neighbouring coprime points of heights `e₀`, `e₁`,
`n·e₀ ≤ n² + n + (n + 1)·e₁` for every `n` (the heights `n² + (e₁ − e₀ − 1)n + e₀` are natural numbers). -/
theorem quad_law {A B : α} (hD : ¬ F.R.eqv (Dl F.R A B) F.R.zero) (h2 : ¬ F.R.eqv (F.R.nc 2) F.R.zero)
    {u0 v0 u1 v1 : List α} {e0 e1 : Nat} (hb0 : F.R.Bez u0 v0) (hb1 : F.R.Bez u1 v1)
    (hq : (PP).eqv (Bq (PP) F.R.pX (CR.pC A) (CR.pC B) u1 v1 u0 v0) (PP).zero)
    (hh0 : F.R.HasH u0 v0 e0) (hh1 : F.R.HasH u1 v1 e1) (n : Nat) :
    n * e0 ≤ n * n + n + (n + 1) * e1 :=
  match inv_all F hD h2 hb0 hb1 hq hh0 hh1 n with
  | ⟨_, _, _, _, _, dd', _, _, _, _, _, _, H2⟩ => H2 ▸ Nat.le_add_left (n * e0) dd'

end Manin

end TDLean.PureReal
