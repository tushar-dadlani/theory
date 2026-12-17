/-
  TDLean.Constructive.CxEllID4 -- **C3-6, ID4 part 1: the even part of translation, (E2)**
  (docs/c3_scoping.md §1.1, route (γ), steps 1–2), choice-free.

  Notation: `T = θ₁(πz)`, `T′ = θ₁′(πz)`, `X = XN/XD = (θ₃/θ₁)²(π·)` (`CxEllX2`), `H = Hs` (`CxSplitH`),
  `S(w) = H(z+w) + H(z−w)`.
  * **Step 1** is `Cx.ell_A4m` (`CxEllWr`): `∂_a T1` multiplied by `θ₁(a)⁴θ₁(b)²`, i.e. (A4)
    `[Z₁(a+b) + Z₁(a−b) − 2Z₁(a)](P(a) − P(b)) = P′(a)` with every denominator cleared.
  * **Step 2, multiplied** (`Cx.ell_E2m`): for `z, z ± w` off the lattice,
      `(S(w) − 2H(z))·XD(z)·(XN(z)XD(w) − XD(z)XN(w)) = XD(w)·D(z)`,
    `D(z) := 2π·T·(θ₃θ₃′T − θ₃²T′)(πz)` (`Cx.id4D`), so `D(z)/XD(z)² = X′(z)`. Proof: `π·(A4m)` at
    `a = πz`, `b = πw`; the link (`Cx.ell_link`) turns `πθ₁′(π·)` into `θ₁(π·)(H − 2πi·Im)` at `z`, `z ± w`;
    the `2πi·Im` parts cancel (`Im(z+w) + Im(z−w) = 2 Im z`); T1 turns `θ₃(0)²θ₁(a+b)θ₁(a−b)` into
    `XD(z)XN(w) − XN(z)XD(w)`. One linear combination (`Cx.id4_E2_alg`, `CE.eqv`).
  * **Step 2, value form** (`Cx.ell_E2`): if `XN(z) = x₀XD(z)`, `XN(w) = x·XD(w)`, `D(z) = d·XD(z)²` and
    `XD(z)`, `XD(w)` have inverses, then **(E2)** `(S(w) − 2H(z))(x₀ − x) = d`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllLink
import TDLean.Constructive.CxEllDist
import TDLean.Constructive.CxEllWr
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-- `ceringE` with the numeral `4`. -/
macro "cer4" : tactic =>
  `(tactic| (simp only [CE.ri, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl,
    show (4 : Q).den = 1 from rfl]; push_cast; ring))

namespace Cx

local notation "c0" => ofR (R.ofQ 0)
local notation "c1" => ofR (R.ofQ 1)
local notation "c2" => ofR (R.ofQ 2)

/-! ## Linear-combination helpers -/

theorem id4_of_sub {A L : Cx} (h : Eqv (A + -L) c0) : Eqv A L :=
  eqv_trans (CE.eqv [A, L] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (fun v => by ceringE) (fun v => by ceringE)) (eqv_trans (add_respects h (eqv_refl L)) (zero_add' L))

theorem id4_dz {a b : Cx} (h : Eqv a b) : Eqv (a + -b) c0 :=
  eqv_trans (add_respects h (eqv_refl _)) (sub_self_zero b)

theorem id4_m0 (c : Cx) {d : Cx} (h : Eqv d c0) : Eqv (c * d) c0 :=
  eqv_trans (mul_respects (eqv_refl c) h) (CE.eqv [c] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0)
    (fun v => by ceringE) (fun v => by ceringE))

theorem id4_a0 {a b : Cx} (ha : Eqv a c0) (hb : Eqv b c0) : Eqv (a + b) c0 :=
  eqv_trans (add_respects ha hb) (zero_add' _)

/-! ## Step 2: the algebra -/

-- the 18-variable `ceringE` normalisation of the (E2) linear combination needs more than the default budget
set_option maxHeartbeats 4000000 in
/-- **(E2) as one linear combination** of A4m, T1, the three links and the `Im`-cancellation. -/
theorem id4_E2_alg {c T T' P P' M M' N N' sb tb Hz Hp Hm cz cp cm pi : Cx}
    (hA : Eqv (c * (c2 * (T * T') * (P * M) + -(T * T * (P' * M + P * M'))))
      (c2 * (sb * sb) * (T * (N * N' * T + -(N * N * T')))))
    (hT : Eqv (c * (P * M)) (T * T * (tb * tb) + -(N * N * (sb * sb))))
    (lz : Eqv (T * (Hz + -cz)) (pi * T')) (lp : Eqv (P * (Hp + -cp)) (pi * P'))
    (lm : Eqv (M * (Hm + -cm)) (pi * M')) (hc : Eqv (cp + cm) (cz + cz)) :
    Eqv ((Hp + Hm + -(c2 * Hz)) * (T * T) * (N * N * (sb * sb) + -(T * T * (tb * tb))))
      (sb * sb * (c2 * pi * (T * (N * N' * T + -(N * N * T'))))) := by
  refine id4_of_sub (eqv_trans ?_ (id4_a0 (id4_m0 ((Hp + Hm + -(c2 * Hz)) * (T * T)) (id4_dz hT))
    (id4_a0 (id4_m0 (-(c * (T * T) * (P * M))) (id4_dz hc))
    (id4_a0 (id4_m0 (c * (c2 * T * (P * M))) (id4_dz lz)) (id4_a0 (id4_m0 (-(c * (T * T) * M)) (id4_dz lp))
      (id4_a0 (id4_m0 (-(c * (T * T) * P)) (id4_dz lm)) (id4_m0 pi (id4_dz hA))))))))
  exact CE.eqv [c, T, T', P, P', M, M', N, N', sb, tb, Hz, Hp, Hm, cz, cp, cm, pi]
    (e1 := (.add (.mul (.mul (.add (.add (.var 12) (.var 13)) (.neg (.mul (.const 2) (.var 11)))) (.mul (.var 1) (.var 1))) (.add (.mul (.mul (.var 7) (.var 7)) (.mul (.var 9) (.var 9))) (.neg (.mul (.mul (.var 1) (.var 1)) (.mul (.var 10) (.var 10)))))) (.neg (.mul (.mul (.var 9) (.var 9)) (.mul (.mul (.const 2) (.var 17)) (.mul (.var 1) (.add (.mul (.mul (.var 7) (.var 8)) (.var 1)) (.neg (.mul (.mul (.var 7) (.var 7)) (.var 2))))))))))
    (e2 := (.add (.mul (.mul (.add (.add (.var 12) (.var 13)) (.neg (.mul (.const 2) (.var 11)))) (.mul (.var 1) (.var 1))) (.add (.mul (.var 0) (.mul (.var 3) (.var 5))) (.neg (.add (.mul (.mul (.var 1) (.var 1)) (.mul (.var 10) (.var 10))) (.neg (.mul (.mul (.var 7) (.var 7)) (.mul (.var 9) (.var 9)))))))) (.add (.mul (.neg (.mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.mul (.var 3) (.var 5)))) (.add (.add (.var 15) (.var 16)) (.neg (.add (.var 14) (.var 14))))) (.add (.mul (.mul (.var 0) (.mul (.mul (.const 2) (.var 1)) (.mul (.var 3) (.var 5)))) (.add (.mul (.var 1) (.add (.var 11) (.neg (.var 14)))) (.neg (.mul (.var 17) (.var 2))))) (.add (.mul (.neg (.mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.var 5))) (.add (.mul (.var 3) (.add (.var 12) (.neg (.var 15)))) (.neg (.mul (.var 17) (.var 4))))) (.add (.mul (.neg (.mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.var 3))) (.add (.mul (.var 5) (.add (.var 13) (.neg (.var 16)))) (.neg (.mul (.var 17) (.var 6))))) (.mul (.var 17) (.add (.mul (.var 0) (.add (.mul (.mul (.const 2) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.var 5))) (.neg (.mul (.mul (.var 1) (.var 1)) (.add (.mul (.var 4) (.var 5)) (.mul (.var 3) (.var 6))))))) (.neg (.mul (.mul (.const 2) (.mul (.var 9) (.var 9))) (.mul (.var 1) (.add (.mul (.mul (.var 7) (.var 8)) (.var 1)) (.neg (.mul (.mul (.var 7) (.var 7)) (.var 2)))))))))))))))
    (fun v => by ceringE) (fun v => by ceringE)

/-- Value form of (E2): cancel `XD(z)²XD(w)`. -/
theorem id4_E2v_alg {G Dz Dw x0 x d N0 Nw D e1 e2 : Cx}
    (h : Eqv (G * Dz * (N0 * Dw + -(Dz * Nw))) (Dw * D))
    (hN0 : Eqv N0 (x0 * Dz)) (hNw : Eqv Nw (x * Dw)) (hD : Eqv D (d * (Dz * Dz)))
    (h1 : Eqv (Dz * e1) c1) (h2 : Eqv (Dw * e2) c1) : Eqv (G * (x0 + -x)) d := by
  have h' : Eqv (G * Dz * (x0 * Dz * Dw + -(Dz * (x * Dw)))) (Dw * (d * (Dz * Dz))) :=
    eqv_trans (eqv_symm (mul_respects (eqv_refl _) (add_respects (mul_respects hN0 (eqv_refl _))
      (neg_respects (mul_respects (eqv_refl _) hNw))))) (eqv_trans h (mul_respects (eqv_refl _) hD))
  have k1 : Eqv (G * (x0 + -x)) (G * (x0 + -x) * (c1 * c1 * c1)) :=
    CE.eqv [G, Dz, Dw, x0, x, d, e1, e2]
      (e1 := (.mul (.var 0) (.add (.var 3) (.neg (.var 4)))))
      (e2 := (.mul (.mul (.var 0) (.add (.var 3) (.neg (.var 4)))) (.mul (.mul (.const 1) (.const 1)) (.const 1))))
      (fun v => by ceringE) (fun v => by ceringE)
  have k2 : Eqv (G * (x0 + -x) * ((Dz * e1) * (Dz * e1) * (Dw * e2)))
      (G * Dz * (x0 * Dz * Dw + -(Dz * (x * Dw))) * (e1 * e1 * e2)) :=
    CE.eqv [G, Dz, Dw, x0, x, d, e1, e2]
      (e1 := (.mul (.mul (.var 0) (.add (.var 3) (.neg (.var 4)))) (.mul (.mul (.mul (.var 1) (.var 6)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 7)))))
      (e2 := (.mul (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.mul (.var 3) (.var 1)) (.var 2)) (.neg (.mul (.var 1) (.mul (.var 4) (.var 2)))))) (.mul (.mul (.var 6) (.var 6)) (.var 7))))
      (fun v => by ceringE) (fun v => by ceringE)
  have k3 : Eqv (Dw * (d * (Dz * Dz)) * (e1 * e1 * e2)) (d * ((Dz * e1) * (Dz * e1) * (Dw * e2))) :=
    CE.eqv [G, Dz, Dw, x0, x, d, e1, e2]
      (e1 := (.mul (.mul (.var 2) (.mul (.var 5) (.mul (.var 1) (.var 1)))) (.mul (.mul (.var 6) (.var 6)) (.var 7))))
      (e2 := (.mul (.var 5) (.mul (.mul (.mul (.var 1) (.var 6)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 7)))))
      (fun v => by ceringE) (fun v => by ceringE)
  have k4 : Eqv (d * (c1 * c1 * c1)) d :=
    CE.eqv [d] (e1 := .mul (.var 0) (.mul (.mul (.const 1) (.const 1)) (.const 1))) (e2 := .var 0)
      (fun v => by ceringE) (fun v => by ceringE)
  have u : Eqv ((Dz * e1) * (Dz * e1) * (Dw * e2)) (c1 * c1 * c1) :=
    mul_respects (mul_respects h1 h1) h2
  exact eqv_trans k1 (eqv_trans (mul_respects (eqv_refl _) (eqv_symm u)) (eqv_trans k2 (eqv_trans
    (mul_respects h' (eqv_refl _)) (eqv_trans k3 (eqv_trans (mul_respects (eqv_refl _) u) k4)))))

/-! ## Step 2: (E2) -/

/-- `D(z) = 2π·θ₁(πz)·(θ₃θ₃′θ₁ − θ₃²θ₁′)(πz)`, so that `D(z)/XD(z)² = X′(z)`. -/
def id4D (z : Cx) : Cx :=
  c2 * ofR R.pi * (lnkT z * (ellTh3 (ofR R.pi * z) * ellTh3d (ofR R.pi * z) * lnkT z +
    -(ellTh3 (ofR R.pi * z) * ellTh3 (ofR R.pi * z) * lnkTd z)))

theorem id4_hr (z w : Cx) : R.Eqv (R.ofQ 2 * R.pi * (z.im + w.im) + R.ofQ 2 * R.pi * (z.im + -w.im))
    (R.ofQ 2 * R.pi * z.im + R.ofQ 2 * R.pi * z.im) :=
  RE.eqv [R.pi, z.im, w.im]
    (e1 := .add (.mul (.mul (.const 2) (.var 0)) (.add (.var 1) (.var 2)))
      (.mul (.mul (.const 2) (.var 0)) (.add (.var 1) (.neg (.var 2)))))
    (e2 := .add (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
    fun v => by qrell

theorem id4_ofR {x y : R} (h : R.Eqv x y) : Eqv (ofR x) (ofR y) := ⟨h, R.eqv_refl _⟩

theorem id4_ci2 (X Y : Cx) : Eqv (cI * X + cI * Y) (cI * (X + Y)) :=
  CE.eqv [X, Y] (e1 := .add (.mul .ci (.var 0)) (.mul .ci (.var 1))) (e2 := .mul .ci (.add (.var 0) (.var 1)))
    (fun v => by ceringE) (fun v => by ceringE)

/-- The `2πi·Im` parts cancel: `Im(z+w) + Im(z−w) = 2·Im z`. -/
theorem id4_im (z w : Cx) :
    Eqv (cI * ofR (R.ofQ 2 * R.pi * (z + w).im) + cI * ofR (R.ofQ 2 * R.pi * (z + -w).im))
      (cI * ofR (R.ofQ 2 * R.pi * z.im) + cI * ofR (R.ofQ 2 * R.pi * z.im)) := by
  have hx : Eqv (ofR (R.ofQ 2 * R.pi * (z + w).im) + ofR (R.ofQ 2 * R.pi * (z + -w).im))
      (ofR (R.ofQ 2 * R.pi * z.im) + ofR (R.ofQ 2 * R.pi * z.im)) :=
    eqv_trans (eqv_symm (ofR_add (R.ofQ 2 * R.pi * (z + w).im) (R.ofQ 2 * R.pi * (z + -w).im)))
      (eqv_trans (id4_ofR (id4_hr z w)) (ofR_add (R.ofQ 2 * R.pi * z.im) (R.ofQ 2 * R.pi * z.im)))
  exact eqv_trans (id4_ci2 _ _) (eqv_trans (mul_respects (eqv_refl cI) hx) (eqv_symm (id4_ci2 _ _)))

theorem id4_pp (z w : Cx) : Eqv (ofR R.pi * (z + w)) (ofR R.pi * z + ofR R.pi * w) :=
  CE.eqv [ofR R.pi, z, w] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (fun v => by ceringE) (fun v => by ceringE)

theorem id4_pm (z w : Cx) : Eqv (ofR R.pi * (z + -w)) (ofR R.pi * z + -(ofR R.pi * w)) :=
  CE.eqv [ofR R.pi, z, w] (e1 := .mul (.var 0) (.add (.var 1) (.neg (.var 2))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (fun v => by ceringE) (fun v => by ceringE)

/-- The link at a translated point, with the theta arguments rewritten. -/
theorem id4_link {k : Nat} {u : Cx} (hu : LA k u) {a : Cx} (e : Eqv (ofR R.pi * u) a) :
    Eqv (ellTh1 a * (Hs k u hu + -(cI * ofR (R.ofQ 2 * R.pi * u.im)))) (ofR R.pi * ellTh1d a) :=
  eqv_trans (mul_respects (eqv_symm (ellTh1_congr e)) (eqv_refl _))
    (eqv_trans (ell_link k u hu) (mul_respects (eqv_refl _) (ellTh1d_congr e)))

/-- **(E2), multiplied (route (γ), step 2)**: for `z`, `z ± w` off the lattice,
`(H(z+w) + H(z−w) − 2H(z))·XD(z)·(XN(z)XD(w) − XD(z)XN(w)) = XD(w)·D(z)`. -/
theorem ell_E2m {k0 k1 k2 : Nat} (z w : Cx) (hz : LA k0 z) (hp : LA k1 (z + w)) (hm : LA k2 (z + -w)) :
    Eqv ((Hs k1 (z + w) hp + Hs k2 (z + -w) hm + -(c2 * Hs k0 z hz)) * ellXD z *
        (ellXN z * ellXD w + -(ellXD z * ellXN w)))
      (ellXD w * id4D z) := by
  have hA := ell_A4m (ofR R.pi * z) (ofR R.pi * w)
  have hT := ell_T1 (ofR R.pi * z) (ofR R.pi * w)
  have lz := ell_link k0 z hz
  have lp := id4_link hp (id4_pp z w)
  have lm := id4_link hm (id4_pm z w)
  have hc := id4_im z w
  unfold ellXN ellXD id4D
  exact id4_E2_alg hA hT lz lp lm hc

/-- **(E2), value form**: if `XN(z) = x₀·XD(z)`, `XN(w) = x·XD(w)`, `D(z) = d·XD(z)²` and `XD(z)`, `XD(w)`
have inverses, then `(H(z+w) + H(z−w) − 2H(z))·(x₀ − x) = d`. -/
theorem ell_E2 {k0 k1 k2 : Nat} (z w : Cx) (hz : LA k0 z) (hp : LA k1 (z + w)) (hm : LA k2 (z + -w))
    {x0 x d e1 e2 : Cx} (hx0 : Eqv (ellXN z) (x0 * ellXD z)) (hx : Eqv (ellXN w) (x * ellXD w))
    (hd : Eqv (id4D z) (d * (ellXD z * ellXD z)))
    (he1 : Eqv (ellXD z * e1) c1) (he2 : Eqv (ellXD w * e2) c1) :
    Eqv ((Hs k1 (z + w) hp + Hs k2 (z + -w) hm + -(c2 * Hs k0 z hz)) * (x0 + -x)) d :=
  id4_E2v_alg (ell_E2m z w hz hp hm) hx0 hx hd he1 he2

end Cx

end TDLean.Constructive
