/-
  TDLean.Constructive.CxEllX3 -- **C3-5, part 3: ID2 (CM) and ID3 (the `(1+i)`-multiplication)**
  (docs/c3_scoping.md §0, §1.4, §3), choice-free and division-free.

  ID2 and ID3 are the two places where `X` needs more than nome-generic theta algebra: they encode
  `τ = i` (complex multiplication). They are proved here from **explicit θ-side transformation
  hypotheses**, which are standard theta transformation laws at `τ = i` (doc §1.4, R5; `c3_routes.py`):
  * **`Cx.EllCM`**: for every `x` there is `g` (`= e^{x²/π}`) with `θ₁(ix) = i·g·θ₁(x)` and
    `θ₃(ix) = g·θ₃(x)`;
  * **`Cx.EllDist`**: for every `x` there is `g` (`= e^{(1−i)x²/π}/θ₃(0)`) with
    `θ₁((1+i)x) = (1+i)·g·θ₁(x)θ₃(x)` and `θ₃((1+i)x)² = 2g²·θ₂(x)²θ₄(x)²`.
  Both follow from the analytic link `Hs = πθ₁′/θ₁(π·) + 2πi·Im` together with the `Hs`-symmetries
  (`Cx.Hs_mulI`, the `(1+i)`-distribution) after integrating the logarithmic derivative, or directly from
  the Gaussian Poisson identity at a complex shift; neither is available yet, so they are hypotheses.
  Checked numerically to 69 digits (`mpc.py`).

  * **ID2** (`Cx.ellX_ID2`): `XN(iz) = G·XN(z)`, `XD(iz) = −G·XD(z)`; multiplied
    **`Cx.ellX_ID2m`** `XN(iz)·XD(z) = −XN(z)·XD(iz)`, i.e. `X(iz) = −X(z)`.
  * **ID3** (`Cx.ellX_ID3`): with `u = (1+i)z`, `XN(u) = G·(XN² − XD²)`, `XD(u) = G·2i·XN·XD` (the first uses
    `θ₃⁴ − θ₁⁴ = 2θ₂²θ₄²`, i.e. `ε = 1`); multiplied **`Cx.ellX_ID3m`**
    `XN(u)·(2i·XN·XD) = XD(u)·(XN² − XD²)`, i.e. `X((1+i)z)·2iX(z) = X(z)² − 1`.
  * **Value forms** (`Cx.ellX_ID2v`, `Cx.ellX_ID3v`): if `x`, `y` represent `X(z)`, `X(iz)` resp.
    `X((1+i)z)` (`XN = x·XD`, `XN = y·XD`) and the denominator at the image point has an inverse, then
    `y = −x`, resp. `y·2ix = x² − 1` (only that one inverse is used).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllX2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## Ring identities (generated, `CE.eqv`) -/

theorem elx3_pi (p z : Cx) :
    Eqv (p * (cI * z)) (cI * (p * z)) :=
  CE.eqv [p, z]
    (e1 := .mul (.var 0) (.mul .ci (.var 1)))
    (e2 := .mul .ci (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem elx3_p1i (p z : Cx) :
    Eqv (p * (((ofR (R.ofQ 1)) + cI) * z)) (((ofR (R.ofQ 1)) + cI) * (p * z)) :=
  CE.eqv [p, z]
    (e1 := .mul (.var 0) (.mul (.add (.const 1) .ci) (.var 1)))
    (e2 := .mul (.add (.const 1) .ci) (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem elx3_cm1 (g T : Cx) :
    Eqv ((cI * (g * T)) * (cI * (g * T))) (-((g * g) * (T * T))) :=
  CE.eqv [g, T]
    (e1 := .mul (.mul .ci (.mul (.var 0) (.var 1))) (.mul .ci (.mul (.var 0) (.var 1))))
    (e2 := .neg (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
    (fun v => by cering) (fun v => by cering)

theorem elx3_id2 (G N D : Cx) :
    Eqv ((G * N) * D) (-(N * (-(G * D)))) :=
  CE.eqv [G, N, D]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .neg (.mul (.var 1) (.neg (.mul (.var 0) (.var 2)))))
    (fun v => by cering) (fun v => by cering)

theorem elx3_d1 (g a b : Cx) :
    Eqv ((((ofR (R.ofQ 1)) + cI) * (g * (a * b))) * (((ofR (R.ofQ 1)) + cI) * (g * (a * b)))) ((g * g) * (((ofR (R.ofQ 2)) * cI) * ((b * b) * (a * a)))) :=
  CE.eqv [g, a, b]
    (e1 := .mul (.mul (.add (.const 1) .ci) (.mul (.var 0) (.mul (.var 1) (.var 2)))) (.mul (.add (.const 1) .ci) (.mul (.var 0) (.mul (.var 1) (.var 2)))))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.const 2) .ci) (.mul (.mul (.var 2) (.var 2)) (.mul (.var 1) (.var 1)))))
    (fun v => by cering) (fun v => by cering)

theorem elx3_d3 (g s t : Cx) :
    Eqv ((ofR (R.ofQ 2)) * ((g * g) * (s * t))) ((g * g) * ((ofR (R.ofQ 2)) * (s * t))) :=
  CE.eqv [g, s, t]
    (e1 := .mul (.const 2) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.const 2) (.mul (.var 1) (.var 2))))
    (fun v => by cering) (fun v => by cering)

theorem elx3_id3 (G N D P : Cx) :
    Eqv ((G * P) * (((ofR (R.ofQ 2)) * cI) * (N * D))) ((G * (((ofR (R.ofQ 2)) * cI) * (N * D))) * P) :=
  CE.eqv [G, N, D, P]
    (e1 := .mul (.mul (.var 0) (.var 3)) (.mul (.mul (.const 2) .ci) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.mul (.var 0) (.mul (.mul (.const 2) .ci) (.mul (.var 1) (.var 2)))) (.var 3))
    (fun v => by cering) (fun v => by cering)

theorem elx3_u1 (a : Cx) :
    Eqv a (a * (ofR (R.ofQ 1))) :=
  CE.eqv [a]
    (e1 := .var 0)
    (e2 := .mul (.var 0) (.const 1))
    (fun v => by cering) (fun v => by cering)

theorem elx3_u2 (a c e : Cx) :
    Eqv (a * (c * e)) ((a * c) * e) :=
  CE.eqv [a, c, e]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (fun v => by cering) (fun v => by cering)

theorem elx3_v2 (G x D : Cx) :
    Eqv (G * (x * D)) ((-x) * (-(G * D))) :=
  CE.eqv [G, x, D]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.neg (.var 1)) (.neg (.mul (.var 0) (.var 2))))
    (fun v => by cering) (fun v => by cering)

theorem elx3_v3a (G D x d : Cx) :
    Eqv ((G * (D * D)) * ((((ofR (R.ofQ 2)) * cI) * x) * d)) ((G * (((ofR (R.ofQ 2)) * cI) * ((x * D) * D))) * d) :=
  CE.eqv [G, D, x, d]
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.mul (.mul (.mul (.const 2) .ci) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.mul (.mul (.const 2) .ci) (.mul (.mul (.var 2) (.var 1)) (.var 1)))) (.var 3))
    (fun v => by cering) (fun v => by cering)

theorem elx3_v3b (y x G D : Cx) :
    Eqv ((y * (((ofR (R.ofQ 2)) * cI) * x)) * (G * (D * D))) (y * (G * (((ofR (R.ofQ 2)) * cI) * ((x * D) * D)))) :=
  CE.eqv [y, x, G, D]
    (e1 := .mul (.mul (.var 0) (.mul (.mul (.const 2) .ci) (.var 1))) (.mul (.var 2) (.mul (.var 3) (.var 3))))
    (e2 := .mul (.var 0) (.mul (.var 2) (.mul (.mul (.const 2) .ci) (.mul (.mul (.var 1) (.var 3)) (.var 3)))))
    (fun v => by cering) (fun v => by cering)

theorem elx3_v3c (G x D : Cx) :
    Eqv (G * (((x * D) * (x * D)) + (-(D * D)))) (((x * x) + (-(ofR (R.ofQ 1)))) * (G * (D * D))) :=
  CE.eqv [G, x, D]
    (e1 := .mul (.var 0) (.add (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))) (.neg (.mul (.var 2) (.var 2)))))
    (e2 := .mul (.add (.mul (.var 1) (.var 1)) (.neg (.const 1))) (.mul (.var 0) (.mul (.var 2) (.var 2))))
    (fun v => by cering) (fun v => by cering)


local notation "c1" => ofR (R.ofQ 1)

/-- **Cancellation by an explicit inverse**: `a·c = b·c` and `c·e = 1` give `a = b`. -/
theorem elx3_canc {a b c e : Cx} (h : Eqv (a * c) (b * c)) (he : Eqv (c * e) c1) : Eqv a b :=
  eqv_trans (elx3_u1 a) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm he)) (eqv_trans (elx3_u2 _ _ _)
    (eqv_trans (mul_respects h (eqv_refl _)) (eqv_trans (eqv_symm (elx3_u2 _ _ _))
      (eqv_trans (mul_respects (eqv_refl _) he) (eqv_symm (elx3_u1 b)))))))

/-! ## The θ-side transformation hypotheses -/

/-- **CM at `τ = i`** (θ-side): `θ₁(ix) = i·g·θ₁(x)`, `θ₃(ix) = g·θ₃(x)` for some `g` (`= e^{x²/π}`). -/
def EllCM : Prop :=
  ∀ x : Cx, ∃ g : Cx, Eqv (ellTh1 (cI * x)) (cI * (g * ellTh1 x)) ∧ Eqv (ellTh3 (cI * x)) (g * ellTh3 x)

/-- **The `(1+i)`-multiplication** (θ-side): `θ₁((1+i)x) = (1+i)·g·θ₁(x)θ₃(x)` and
`θ₃((1+i)x)² = 2g²θ₂(x)²θ₄(x)²` for some `g` (`= e^{(1−i)x²/π}/θ₃(0)`). -/
def EllDist : Prop :=
  ∀ x : Cx, ∃ g : Cx, Eqv (ellTh1 ((c1 + cI) * x)) ((c1 + cI) * (g * (ellTh1 x * ellTh3 x))) ∧
    Eqv (ellTh3 ((c1 + cI) * x) * ellTh3 ((c1 + cI) * x))
      (ofR (R.ofQ 2) * ((g * g) * ((ellTh2 x * ellTh2 x) * (ellTh4 x * ellTh4 x))))

/-! ## ID2 -/

/-- **ID2, strong form**: `XN(iz) = G·XN(z)` and `XD(iz) = −G·XD(z)`. -/
theorem ellX_ID2 (hCM : EllCM) (z : Cx) :
    ∃ G : Cx, Eqv (ellXN (cI * z)) (G * ellXN z) ∧ Eqv (ellXD (cI * z)) (-(G * ellXD z)) := by
  obtain ⟨g, h1, h3⟩ := hCM (ofR R.pi * z)
  have h := elx3_pi (ofR R.pi) z
  refine ⟨g * g, ?_, ?_⟩
  · unfold ellXN
    exact eqv_trans (mul_respects (eqv_trans (ellTh3_congr h) h3) (eqv_trans (ellTh3_congr h) h3)) (elx2_MM _ _)
  · unfold ellXD
    exact eqv_trans (mul_respects (eqv_trans (ellTh1_congr h) h1) (eqv_trans (ellTh1_congr h) h1)) (elx3_cm1 _ _)

/-- **ID2, multiplied**: `XN(iz)·XD(z) = −XN(z)·XD(iz)`, i.e. `X(iz) = −X(z)`. -/
theorem ellX_ID2m (hCM : EllCM) (z : Cx) :
    Eqv (ellXN (cI * z) * ellXD z) (-(ellXN z * ellXD (cI * z))) := by
  obtain ⟨G, hN, hD⟩ := ellX_ID2 hCM z
  exact eqv_trans (mul_respects hN (eqv_refl _)) (eqv_trans (elx3_id2 _ _ _)
    (neg_respects (mul_respects (eqv_refl _) (eqv_symm hD))))

/-- **ID2, value form**: if `XN(z) = x·XD(z)`, `XN(iz) = y·XD(iz)` and `XD(iz)` has an inverse, `y = −x`. -/
theorem ellX_ID2v (hCM : EllCM) {z x y d : Cx} (hx : Eqv (ellXN z) (x * ellXD z))
    (hy : Eqv (ellXN (cI * z)) (y * ellXD (cI * z))) (hd : Eqv (ellXD (cI * z) * d) c1) : Eqv y (-x) := by
  obtain ⟨G, hN, hD⟩ := ellX_ID2 hCM z
  refine elx3_canc ?_ hd
  exact eqv_trans (eqv_symm hy) (eqv_trans hN (eqv_trans (mul_respects (eqv_refl _) hx)
    (eqv_trans (elx3_v2 _ _ _) (mul_respects (eqv_refl _) (eqv_symm hD)))))

/-! ## ID3 -/

/-- **ID3, strong form**: with `u = (1+i)z`, `XN(u) = G·(XN(z)² − XD(z)²)` and `XD(u) = G·2i·XN(z)XD(z)`. -/
theorem ellX_ID3 (hD : EllDist) (z : Cx) :
    ∃ G : Cx, Eqv (ellXN ((c1 + cI) * z)) (G * (ellXN z * ellXN z + -(ellXD z * ellXD z))) ∧
      Eqv (ellXD ((c1 + cI) * z)) (G * ((ofR (R.ofQ 2) * cI) * (ellXN z * ellXD z))) := by
  obtain ⟨g, h1, h3⟩ := hD (ofR R.pi * z)
  have h := elx3_p1i (ofR R.pi) z
  refine ⟨g * g, ?_, ?_⟩
  · unfold ellXN ellXD
    exact eqv_trans (mul_respects (ellTh3_congr h) (ellTh3_congr h)) (eqv_trans h3 (eqv_trans (elx3_d3 _ _ _)
      (mul_respects (eqv_refl _) (eqv_symm (elx_SQ _)))))
  · unfold ellXN ellXD
    exact eqv_trans (mul_respects (eqv_trans (ellTh1_congr h) h1) (eqv_trans (ellTh1_congr h) h1)) (elx3_d1 _ _ _)

/-- **ID3, multiplied**: `XN((1+i)z)·(2i·XN(z)XD(z)) = XD((1+i)z)·(XN(z)² − XD(z)²)`,
i.e. `X((1+i)z)·2iX(z) = X(z)² − 1`. -/
theorem ellX_ID3m (hD : EllDist) (z : Cx) :
    Eqv (ellXN ((c1 + cI) * z) * ((ofR (R.ofQ 2) * cI) * (ellXN z * ellXD z)))
      (ellXD ((c1 + cI) * z) * (ellXN z * ellXN z + -(ellXD z * ellXD z))) := by
  obtain ⟨G, hN, hD'⟩ := ellX_ID3 hD z
  exact eqv_trans (mul_respects hN (eqv_refl _)) (eqv_trans (elx3_id3 _ _ _ _)
    (mul_respects (eqv_symm hD') (eqv_refl _)))

/-- **ID3, value form**: if `XN(z) = x·XD(z)`, `XN((1+i)z) = y·XD((1+i)z)` and `XD((1+i)z)` has an inverse,
then `y·2ix = x² − 1`. -/
theorem ellX_ID3v (hD : EllDist) {z x y d : Cx} (hx : Eqv (ellXN z) (x * ellXD z))
    (hy : Eqv (ellXN ((c1 + cI) * z)) (y * ellXD ((c1 + cI) * z))) (hd : Eqv (ellXD ((c1 + cI) * z) * d) c1) :
    Eqv (y * ((ofR (R.ofQ 2) * cI) * x)) (x * x + -c1) := by
  obtain ⟨G, hN, hD'⟩ := ellX_ID3 hD z
  have hD2 : Eqv (ellXD ((c1 + cI) * z)) (G * ((ofR (R.ofQ 2) * cI) * ((x * ellXD z) * ellXD z))) :=
    eqv_trans hD' (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects hx (eqv_refl _))))
  have hN2 : Eqv (ellXN ((c1 + cI) * z)) (G * ((x * ellXD z) * (x * ellXD z) + -(ellXD z * ellXD z))) :=
    eqv_trans hN (mul_respects (eqv_refl _) (add_respects (mul_respects hx hx) (eqv_refl _)))
  have he : Eqv ((G * (ellXD z * ellXD z)) * (((ofR (R.ofQ 2) * cI) * x) * d)) c1 :=
    eqv_trans (elx3_v3a _ _ _ _) (eqv_trans (mul_respects (eqv_symm hD2) (eqv_refl _)) hd)
  refine elx3_canc ?_ he
  exact eqv_trans (elx3_v3b _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hD2))
    (eqv_trans (eqv_symm hy) (eqv_trans hN2 (elx3_v3c _ _ _))))

end Cx

end TDLean.Constructive
