/-
  TDLean.Millennium.BSDCubeApFast2 -- **the `Λ''` certificate of `x³ + y³ = p` with the fast table**
  (choice-free).

  **`cube_der2_apartF`**: the certificate `cube_der2_apart` of `BSDCubeDer2nd3` (`p ≡ 1 (mod 9)`, scale `scC`),
  with the head checked by `TbOKF` of `BSDCubeApFast` (character formula at the primes, Hecke recursion at
  prime powers) in place of the theta rows of `TbOKRX`. Same conclusion.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeApFast
import TDLean.Millennium.BSDCubeDer2nd3

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx

set_option linter.style.longLine false

section Cert

variable {p : ℕ} (h5 : 5 ≤ p) {k : ℤ}

/-- **The `Λ''` certificate at `scC p`** (`p ≡ 1 (mod 9)`) with the fast table. -/
def cube_der2_apartF {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B) {g : GQ} (V : GQValidC p h5 g) {a b : ℕ} {e0 : Q}
    (hG : R.Le (GkE g 1) (R.ofQ (rr a b))) (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE (scC p h5) 0))))
    (he00 : Q.Le 0 e0) {k2 N0 : ℕ} {t : Tabs2} (ht : t.Ok g (rr a b) e0 k2 (N0 + 1)) (Dn : ℕ) (tr : BTM ℤ)
    (st : BTM ℕ) (pd : BTM (ℤ × ℤ × ℤ)) (htb : ∀ m, m < N0 + 1 → TbOKF (4 * k + 1) tr st pd m) {T : Q}
    (hC : Q.Le T (d2Cc g t k2 Dn a b 12 CQ2 (tr.toL (N0 + 1)) N0)) {d : ℕ} (hT : Q.Le (invSucc d) (T + T)) :
    Apart0 (LamPEDD (scC p h5) 1 (CF.aN (SX.WXc k)) hb oneB) :=
  apart_of_re (d := d) (R.le_trans (R.ofQ_le hT) (LamPEDD_one_ge2 (scC p h5) g V.ok (CF.aN (SX.WXc k)) hb hG he0
    he00 ht Dn (tr.toL (N0 + 1)) (BTM.toL_len _ _)
    (fun m hm => by rw [BTM.toL_get tr hm]; exact Int.le_of_eq (tb_aNF htb m hm).symm) (a_kX_bd k)
    einv_le17 hCQ2 hCQ20 hC))

end Cert

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_der2_apartF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_der2_apartF
