/-
  TDLean.Constructive.CxFELeft -- **W676: the functional equation continued left of the critical strip** (practical
  Turing constants, part 25: the functional-equation route for `K₁`, step 4).

  `H(w) = ξ(w) − w π^{−w}Γ₃(w)·E(2w)` with `E(s) = (s−1)ζ_E(s)` and `Γ₃(w) = Γ(w+3)/(w(w+1)(w+2))`:
  * `Cx.H_holo`: `H` is holomorphic on a region of the `w`-plane (`Cx.Ew`), any `Re w > −1 + …`;
  * `Cx.H_strip`: on the critical strip `H = 0` (`ξ = 2w(w−½)π^{−w}Γ(w)ζ_C(2w)`, `ζ_E = ζ_C`, `Γ₃ = Γ`);
  * **`Cx.H_zero`**: `H = 0` on the region left of the strip as well (`Cx.chain_spread` from `Re w = 1/4`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaEHoloR
import TDLean.Constructive.CxIdentity2
import TDLean.Constructive.CxGammaLeft
import TDLean.Constructive.CxXi
import TDLean.Constructive.CxXiGamma
import TDLean.Constructive.CxZetaNear
import TDLean.Constructive.CxEFRefl

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem fe_dbl_alg (w h : Cx) : Eqv (w + h + (w + h)) (w + w + (h + h)) :=
  ⟨RE.eqv [(w).re, (w).im, (h).re, (h).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.add (.var 0) (.var 2))))
      (e2 := (.add (.add (.var 0) (.var 0)) (.add (.var 2) (.var 2))))
      fun v => by qr2,
   RE.eqv [(w).re, (w).im, (h).re, (h).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.add (.var 1) (.var 3))))
      (e2 := (.add (.add (.var 1) (.var 1)) (.add (.var 3) (.var 3))))
      fun v => by qr2⟩

theorem fe_two_alg (G h : Cx) : Eqv (G * (h + h)) ((G + G) * h) :=
  ⟨RE.eqv [(G).re, (G).im, (h).re, (h).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 2) (.var 2))) (.neg (.mul (.var 1) (.add (.var 3) (.var 3))))))
      (e2 := (.add (.mul (.add (.var 0) (.var 0)) (.var 2)) (.neg (.mul (.add (.var 1) (.var 1)) (.var 3)))))
      fun v => by qr2,
   RE.eqv [(G).re, (G).im, (h).re, (h).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 3) (.var 3))) (.mul (.var 1) (.add (.var 2) (.var 2)))))
      (e2 := (.add (.mul (.add (.var 0) (.var 0)) (.var 3)) (.mul (.add (.var 1) (.var 1)) (.var 2))))
      fun v => by qr2⟩

/-- **Composition with `w ↦ 2w`** for a function holomorphic on a set. -/
theorem holo_dbl {E : Cx → Prop} (hEe : ∀ {a b : Cx}, Eqv a b → E a → E b) {F : (z : Cx) → E z → Cx}
    (hFe : ∀ a b (ha : E a) (hb : E b), Eqv a b → Eqv (F a ha) (F b hb)) (h : HoloOn E F) :
    HoloOn (fun w => E (w + w)) (fun w hw => F (w + w) hw) := by
  obtain ⟨G, ω, B, B', hd, hb, hb'⟩ := h
  refine ⟨fun w hw => G (w + w) hw + G (w + w) hw, fun k => 2 * ω (2 * k + 1) + 1, B, B' + B', ?_,
    fun w hw => hb _ _, fun w hw => bd_add (hb' _ _) (hb' _ _)⟩
  intro k w h hw hwh hh
  have hE : E ((w + w) + (h + h)) := hEe (fe_dbl_alg w h) hwh
  have hn := norm_nonneg h
  have h2 : R.Le (norm (h + h)) (R.ofQ (invSucc (ω (2 * k + 1)))) := by
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hh hh) (R.le_trans (R.le_of_eqv R.ofQ_add)
      (R.ofQ_le (Q.le_of_eqv ?_))))
    show Q.Eqv (invSucc (2 * ω (2 * k + 1) + 1) + invSucc (2 * ω (2 * k + 1) + 1)) (invSucc (ω (2 * k + 1)))
    unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; ring
  have d := hd (2 * k + 1) (w + w) (h + h) hw hE h2
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hFe _ _ _ _ (fe_dbl_alg w h)) (eqv_refl _))
    (neg_respects (eqv_symm (fe_two_alg _ _))))) (R.le_trans d ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (R.le_trans (norm_add_le _ _)
    (R.le_refl _))) (R.le_of_eqv ?_)
  exact RE.eqv [norm h] (e1 := .mul (.const (invSucc (2 * k + 1))) (.add (.var 0) (.var 0)))
    (e2 := .mul (.const (invSucc k)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]
      push_cast; ring

theorem ERm_resp {S k j : Nat} {a b : Cx} (e : Eqv a b) (ha : ERm S k j a) : ERm S k j b :=
  ⟨R.le_trans (R.add_le_add (R.le_of_eqv (norm_respects (eqv_symm e))) (R.le_refl _)) ha.1,
    R.le_trans ha.2.1 (R.le_of_eqv (norm_respects (add_respects e (eqv_refl _)))),
    R.le_trans ha.2.2 (R.add_le_add (R.le_of_eqv e.1) (R.le_refl _))⟩

theorem GamL_resp {j S N K : Nat} {a b : Cx} (e : Eqv a b) (ha : GLD j S N K a) (hb : GLD j S N K b) :
    Eqv (GamL j S N K a ha) (GamL j S N K b hb) :=
  mul_respects (Gam_resp (add_respects e (eqv_refl _)) _ _ _ _) (inv_respects (Pp_respects e N) _ _)

/-- **The region of the `w`-plane**: `ξ`'s ball, `Γ₃`'s domain, and the margin region of `E` at `2w`. -/
abbrev Ew (Sx jg Sg Ss ks js : Nat) (w : Cx) : Prop :=
  Ball Sx w ∧ GLD jg Sg 3 0 w ∧ ERm Ss ks js (w + w)

theorem Ew_resp {Sx jg Sg Ss ks js : Nat} {a b : Cx} (e : Eqv a b) (ha : Ew Sx jg Sg Ss ks js a) :
    Ew Sx jg Sg Ss ks js b :=
  ⟨R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha.1, GLD_respects e ha.2.1, ERm_resp (add_respects e e) ha.2.2⟩

theorem pp3_alg (w : Cx) : Eqv ((ofR (R.ofQ (1))) * (w + (ofR (R.ofQ (mq 0)))) * (w + (ofR (R.ofQ (mq 1)))) * (w + (ofR (R.ofQ (mq 2))))) ((w + (ofR (R.ofQ (1))) + (ofR (R.ofQ (1)))) * ((w + (ofR (R.ofQ (1)))) * w)) :=
  ⟨RE.eqv [(w).re, (w).im]
      (e1 := (.add (.mul (.add (.mul (.add (.mul (.const (1)) (.add (.var 0) (.const (mq 0)))) (.neg (.mul (.const 0) (.add (.var 1) (.const 0))))) (.add (.var 0) (.const (mq 1)))) (.neg (.mul (.add (.mul (.const (1)) (.add (.var 1) (.const 0))) (.mul (.const 0) (.add (.var 0) (.const (mq 0))))) (.add (.var 1) (.const 0))))) (.add (.var 0) (.const (mq 2)))) (.neg (.mul (.add (.mul (.add (.mul (.const (1)) (.add (.var 0) (.const (mq 0)))) (.neg (.mul (.const 0) (.add (.var 1) (.const 0))))) (.add (.var 1) (.const 0))) (.mul (.add (.mul (.const (1)) (.add (.var 1) (.const 0))) (.mul (.const 0) (.add (.var 0) (.const (mq 0))))) (.add (.var 0) (.const (mq 1))))) (.add (.var 1) (.const 0))))))
      (e2 := (.add (.mul (.add (.add (.var 0) (.const (1))) (.const (1))) (.add (.mul (.add (.var 0) (.const (1))) (.var 0)) (.neg (.mul (.add (.var 1) (.const 0)) (.var 1))))) (.neg (.mul (.add (.add (.var 1) (.const 0)) (.const 0)) (.add (.mul (.add (.var 0) (.const (1))) (.var 1)) (.mul (.add (.var 1) (.const 0)) (.var 0)))))))
      fun v => by qringc,
   RE.eqv [(w).re, (w).im]
      (e1 := (.add (.mul (.add (.mul (.add (.mul (.const (1)) (.add (.var 0) (.const (mq 0)))) (.neg (.mul (.const 0) (.add (.var 1) (.const 0))))) (.add (.var 0) (.const (mq 1)))) (.neg (.mul (.add (.mul (.const (1)) (.add (.var 1) (.const 0))) (.mul (.const 0) (.add (.var 0) (.const (mq 0))))) (.add (.var 1) (.const 0))))) (.add (.var 1) (.const 0))) (.mul (.add (.mul (.add (.mul (.const (1)) (.add (.var 0) (.const (mq 0)))) (.neg (.mul (.const 0) (.add (.var 1) (.const 0))))) (.add (.var 1) (.const 0))) (.mul (.add (.mul (.const (1)) (.add (.var 1) (.const 0))) (.mul (.const 0) (.add (.var 0) (.const (mq 0))))) (.add (.var 0) (.const (mq 1))))) (.add (.var 0) (.const (mq 2))))))
      (e2 := (.add (.mul (.add (.add (.var 0) (.const (1))) (.const (1))) (.add (.mul (.add (.var 0) (.const (1))) (.var 1)) (.mul (.add (.var 1) (.const 0)) (.var 0)))) (.mul (.add (.add (.var 1) (.const 0)) (.const 0)) (.add (.mul (.add (.var 0) (.const (1))) (.var 0)) (.neg (.mul (.add (.var 1) (.const 0)) (.var 1)))))))
      fun v => by qringc⟩

theorem sh3_alg (w : Cx) : Eqv (w + (ofR (R.ofQ (mq 3)))) (w + (ofR (R.ofQ (1))) + (ofR (R.ofQ (1))) + (ofR (R.ofQ (1)))) :=
  ⟨RE.eqv [(w).re, (w).im]
      (e1 := (.add (.var 0) (.const (mq 3))))
      (e2 := (.add (.add (.add (.var 0) (.const (1))) (.const (1))) (.const (1))))
      fun v => by qringc,
   RE.eqv [(w).re, (w).im]
      (e1 := (.add (.var 1) (.const 0)))
      (e2 := (.add (.add (.add (.var 1) (.const 0)) (.const 0)) (.const 0)))
      fun v => by qringc⟩

theorem gl3_alg (u v w G I : Cx) : Eqv (u * (v * (w * G)) * I) (G * (u * (v * w) * I)) :=
  ⟨RE.eqv [(u).re, (u).im, (v).re, (v).im, (w).re, (w).im, (G).re, (G).im, (I).re, (I).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))) (.var 9)))))
      (e2 := (.add (.mul (.var 6) (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.var 9))))) (.neg (.mul (.var 7) (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.var 9)) (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.var 8)))))))
      fun v => by qr2,
   RE.eqv [(u).re, (u).im, (v).re, (v).im, (w).re, (w).im, (G).re, (G).im, (I).re, (I).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))) (.var 9)) (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))) (.var 8))))
      (e2 := (.add (.mul (.var 6) (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.var 9)) (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.var 8)))) (.mul (.var 7) (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.var 9)))))))
      fun v => by qr2⟩

theorem hstrip_alg (w b E G Z : Cx) : Eqv (w * b * (E * G * Z) + -(w * (E * (G * (b * Z))))) (w * b * (E * G * Z) + -(w * b * (E * G * Z))) :=
  ⟨RE.eqv [(w).re, (w).im, (b).re, (b).im, (E).re, (E).im, (G).re, (G).im, (Z).re, (Z).im]
      (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8)))))) (.neg (.add (.mul (.var 0) (.add (.mul (.var 4) (.add (.mul (.var 6) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))) (.neg (.mul (.var 7) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8))))))) (.neg (.mul (.var 5) (.add (.mul (.var 6) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))) (.mul (.var 7) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9)))))))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.add (.mul (.var 6) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))) (.mul (.var 7) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))))) (.mul (.var 5) (.add (.mul (.var 6) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))) (.neg (.mul (.var 7) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8))))))))))))))
      (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8)))))) (.neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8)))))))))
      fun v => by qr2,
   RE.eqv [(w).re, (w).im, (b).re, (b).im, (E).re, (E).im, (G).re, (G).im, (Z).re, (Z).im]
      (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9)))))) (.neg (.add (.mul (.var 0) (.add (.mul (.var 4) (.add (.mul (.var 6) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))) (.mul (.var 7) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))))) (.mul (.var 5) (.add (.mul (.var 6) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))) (.neg (.mul (.var 7) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8))))))))) (.mul (.var 1) (.add (.mul (.var 4) (.add (.mul (.var 6) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))) (.neg (.mul (.var 7) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8))))))) (.neg (.mul (.var 5) (.add (.mul (.var 6) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))) (.mul (.var 7) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))))))))))))
      (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9)))))) (.neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9)))))))))
      fun v => by qr2⟩

theorem twoh_alg (w : Cx) : Eqv ((ofR (R.ofQ (2))) * (w * (w + -(ofR (R.ofQ (invSucc 1)))))) (w * (w + w + -(ofR (R.ofQ (1))))) :=
  ⟨RE.eqv [(w).re, (w).im]
      (e1 := (.add (.mul (.const (2)) (.add (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))) (.neg (.mul (.var 1) (.add (.var 1) (.neg (.const 0))))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.add (.var 1) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 0) (.neg (.const (invSucc 1))))))))))
      (e2 := (.add (.mul (.var 0) (.add (.add (.var 0) (.var 0)) (.neg (.const (1))))) (.neg (.mul (.var 1) (.add (.add (.var 1) (.var 1)) (.neg (.const 0)))))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; ring,
   RE.eqv [(w).re, (w).im]
      (e1 := (.add (.mul (.const (2)) (.add (.mul (.var 0) (.add (.var 1) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 0) (.neg (.const (invSucc 1))))))) (.mul (.const 0) (.add (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))) (.neg (.mul (.var 1) (.add (.var 1) (.neg (.const 0)))))))))
      (e2 := (.add (.mul (.var 0) (.add (.add (.var 1) (.var 1)) (.neg (.const 0)))) (.mul (.var 1) (.add (.add (.var 0) (.var 0)) (.neg (.const (1)))))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; ring⟩


theorem zstrip_one {j : Nat} {w : Cx} (h : ZStrip j w) : ZStrip j (w + ofR (R.ofQ 1)) :=
  R.le_trans h (R.le_trans (R.le_of_eqv (RE.eqv [w.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
    fun v => by qringc)) (R.add_le_add (R.le_refl _) (R.ofQ_le (by unfold Q.Le; decide))))

theorem norm_one_add {S : Nat} {w : Cx} (h : R.Le (norm w) (R.ofQ (mq S))) :
    R.Le (norm (w + ofR (R.ofQ 1))) (R.ofQ (mq (S + 1))) :=
  bd_add h (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt; decide))

/-- **`Γ₃ = Γ`** where `Γ` is defined (`Γ(w+3) = w(w+1)(w+2)Γ(w)`). -/
theorem GamL3_eq {jf Sf jg Sg : Nat} {w : Cx} (hz : ZStrip jf w) (hS : R.Le (norm w) (R.ofQ (mq Sf)))
    (hg : GLD jg Sg 3 0 w) : Eqv (GamL jg Sg 3 0 w hg) (Gam jf Sf w hz hS) := by
  have z1 := zstrip_one hz
  have z2 := zstrip_one z1
  have z3 := zstrip_one z2
  have n1 := norm_one_add hS
  have n2 := norm_one_add n1
  have n3 := norm_one_add n2
  have g1 := Gam_succ hz hS z1 n1
  have g2 := Gam_succ z1 n1 z2 n2
  have g3 := Gam_succ z2 n2 z3 n3
  have gs := Gam_resp (sh3_alg w) hg.1.1 hg.1.2 z3 n3
  have hG : Eqv (Gam jg Sg (shN 3 w) hg.1.1 hg.1.2)
      (((w + ofR (R.ofQ 1)) + ofR (R.ofQ 1)) * ((w + ofR (R.ofQ 1)) * (w * Gam jf Sf w hz hS))) :=
    eqv_trans gs (eqv_trans g3 (mul_respects (eqv_refl _) (eqv_trans g2 (mul_respects (eqv_refl _) g1))))
  unfold GamL
  refine eqv_trans (mul_respects hG (eqv_refl _)) (eqv_trans (gl3_alg _ _ _ _ _) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_symm (pp3_alg w)) (eqv_refl _))) ?_
  exact eqv_trans (mul_respects (eqv_refl _) (mul_inv _ _)) (mul_one_eqv _)

theorem zetaE_acongr {N0 K j : Nat} {s : Cx} (a a' : Apart0 (s + -ofR (R.ofQ 1)))
    (hD : DBound (fun m => emterm s (N0 + 1 + m)) K j) : Eqv (zetaE N0 s a hD) (zetaE N0 s a' hD) := by
  unfold zetaE
  exact add_respects (add_respects (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (inv_respects (eqv_refl _) _ _))) (eqv_refl _)) (eqv_refl _)) (eqv_refl _)

/-- `∃ I, I/512 ≤ x ≤ (I+1)/512` for a rational `x ≥ 0`. -/
theorem q_floor512 (x : Q) (hx : 0 ≤ x.num) :
    ∃ I : Nat, Q.Le (mq I * invSucc 511) x ∧ Q.Le x (mq (I + 1) * invSucc 511) := by
  have hd : (0 : Int) < (x.den : Int) := by exact_mod_cast x.den_pos
  have h0 : 0 ≤ (x.num * 512) / (x.den : Int) := Int.ediv_nonneg (by omega) (by omega)
  refine ⟨((x.num * 512) / (x.den : Int)).toNat, ?_, ?_⟩
  · have h1 := Int.ediv_mul_le (x.num * 512) (Int.ne_of_gt hd)
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
    rw [Int.toNat_of_nonneg h0]
    generalize (x.num * 512) / (x.den : Int) = q at h1 h0
    rw [Int.mul_one]; exact h1
  · have h1 := Int.lt_ediv_add_one_mul_self (x.num * 512) hd
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
    rw [Int.toNat_of_nonneg h0]
    generalize (x.num * 512) / (x.den : Int) = q at h1 h0
    rw [Int.mul_one]; exact Int.le_of_lt h1

section H
variable {N0 Sx jg Sg Ss ks js : Nat} (hN : Ss + 2 ≤ N0 + 2)

/-- **`H(w) = ξ(w) − w π^{−w}Γ₃(w)·(2w − 1)ζ_E(2w)`**. -/
def Hfn (w : Cx) (hw : Ew Sx jg Sg Ss ks js w) : Cx :=
  Xi w + -(w * (exp (-(w * ofR R.lpi)) * (GamL jg Sg 3 0 w hw.2.1 *
    EzE N0 Ss ks js hN (w + w) (ER_close hw.2.2 (norm_self_sub _)))))

theorem H_resp : ∀ a b (ha : Ew Sx jg Sg Ss ks js a) (hb : Ew Sx jg Sg Ss ks js b), Eqv a b →
    Eqv (Hfn hN a ha) (Hfn hN b hb) := fun a b ha hb e =>
  add_respects (Xi_respects e) (neg_respects (mul_respects e (mul_respects (exp_respects (neg_respects
    (mul_respects e (eqv_refl _)))) (mul_respects (GamL_resp e _ _) (EzE_resp hN _ _ (add_respects e e))))))

/-- **`H` is holomorphic** on the region. -/
theorem H_holo : HoloOn (Ew Sx jg Sg Ss ks js) (Hfn hN) := by
  have hX : HoloOn (Ew Sx jg Sg Ss ks js) (fun w _ => Xi w) :=
    holo_mono (D := Ball Sx) (D' := Ew Sx jg Sg Ss ks js) (F := fun w _ => Xi w) (fun w hw => hw.1) (Xi_holo Sx)
  have hI : HoloOn (Ew Sx jg Sg Ss ks js) (fun w _ => w) := holo_id (fun w hw => hw.1)
  have hE : HoloOn (Ew Sx jg Sg Ss ks js) (fun w _ => exp (-(w * ofR R.lpi))) :=
    holo_exp (holo_neg (holo_mul hI (holo_const _ norm_lpi_le)))
  have hG : HoloOn (Ew Sx jg Sg Ss ks js) (fun w hw => GamL jg Sg 3 0 w hw.2.1) :=
    holo_mono (D := GLD jg Sg 3 0) (D' := Ew Sx jg Sg Ss ks js) (F := GamL jg Sg 3 0) (fun w hw => hw.2.1)
      (GamL_holo jg Sg 3 0)
  have hZ := holo_mono (D' := Ew Sx jg Sg Ss ks js) (fun w hw => hw.2.2)
    (holo_dbl (fun e ha => ERm_resp e ha) (fun a b ha hb e => EzE_resp hN _ _ e) (EzE_holo (kk := ks) (jj := js) hN))
  exact holo_add hX (holo_neg (holo_mul hI (holo_mul hE (holo_mul hG hZ))))

/-- **`H = 0` on the critical strip**: `ξ = 2w(w−½)π^{−w}Γ(w)ζ_C(2w)`, `Γ₃ = Γ`, `ζ_E = ζ_C`. -/
theorem H_strip {jf Sf kf : Nat} {w : Cx} (hF : FD jf Sf kf w) (hw : Ew Sx jg Sg Ss ks js w) :
    Eqv (Hfn hN w hw) (ofR (R.ofQ 0)) := by
  have x := Xi_strip hF
  have g := GamL3_eq (jf := jf) (Sf := Sf) hF.1 hF.2.1 hw.2.1
  have c := FD_cdom hF
  have hE := ER_close hw.2.2 (norm_self_sub (w + w))
  have hD := emtail_dbound hE.1 hE.2.1 hN hE.2.2
  have ze := zetaE_eqv_zetaC c.1.1 c.1.2 ⟨kf, c.2⟩ hD
  have za := zetaE_acongr ⟨kf, c.2⟩ ⟨ks, hE.2.1⟩ hD
  have ez : Eqv (EzE N0 Ss ks js hN (w + w) hE)
      (((w + w) + -ofR (R.ofQ 1)) * zetaC jf (Sf + Sf) (w + w) c.1.1 c.1.2 ⟨kf, c.2⟩) :=
    mul_respects (eqv_refl _) (eqv_symm (eqv_trans ze za))
  unfold Hfn
  refine eqv_trans (add_respects (eqv_trans x (mul_respects (twoh_alg w) (eqv_refl _)))
    (neg_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects g ez))))) ?_
  exact eqv_trans (hstrip_alg _ _ _ _ _) (sub_self_zero _)

/-- The centres of the chain: `(1/4 − min(i, I)/512, b)`. -/
abbrev Pch (I : Nat) (b : Q) (i : Nat) : Q × Q := (invSucc 3 + -(mq (min i I) * invSucc 511), b)

theorem pch_re (m m' : Nat) (h : m' = m + 1 ∨ m' = m) :
    R.Le (R.abs (R.ofQ (invSucc 3 + -(mq m' * invSucc 511)) + -R.ofQ (invSucc 3 + -(mq m * invSucc 511))))
      (R.ofQ (invSucc 511)) := by
  rcases h with h | h <;> rw [h]
  · refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv []
      (e1 := .add (.const (invSucc 3 + -(mq (m + 1) * invSucc 511))) (.neg (.const (invSucc 3 + -(mq m * invSucc 511)))))
      (e2 := .const (-invSucc 511)) fun v => ?_)) (R.abs_ofQ_eqv _))) (R.ofQ_le (by unfold Q.Le Q.abs invSucc; decide))
    simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
    simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; ring
  · refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv []
      (e1 := .add (.const (invSucc 3 + -(mq m * invSucc 511))) (.neg (.const (invSucc 3 + -(mq m * invSucc 511)))))
      (e2 := .const 0) fun v => ?_)) (R.abs_ofQ_eqv _))) (R.ofQ_le (by unfold Q.Le Q.abs invSucc; decide))
    simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
    simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; ring

theorem pch_step (I : Nat) (b : Q) (i : Nat) :
    R.Le (norm (ctr (Pch I b (i + 1)).1 (Pch I b (i + 1)).2 + -ctr (Pch I b i).1 (Pch I b i).2)) (R.ofQ (invSucc 511)) := by
  have hm : min (i + 1) I = min i I + 1 ∨ min (i + 1) I = min i I := by omega
  have hre := pch_re _ _ hm
  have him : R.Eqv (R.abs (R.ofQ b + -R.ofQ b)) (R.ofQ 0) :=
    R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const b) (.neg (.const b))) (e2 := .const 0)
      fun v => by qringc)) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by unfold Q.Eqv Q.abs; decide)))
  exact R.le_trans (R.add_le_add hre (R.le_of_eqv him)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (invSucc 511)) (.const 0)) (e2 := .const (invSucc 511)) fun v => by qringc))

theorem pch_lo (I i : Nat) : Q.Le (invSucc 3 + -(mq I * invSucc 511) + -invSucc 7)
    (invSucc 3 + -(mq (min i I) * invSucc 511) + -invSucc 7) := by
  have h := Nat.min_le_right i I
  unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast
  have h' : ((min i I : Nat) : Int) ≤ (I : Int) := by exact_mod_cast h
  generalize ((min i I : Nat) : Int) = a at h' ⊢
  omega

theorem pch_hi (I i : Nat) : Q.Le (invSucc 3 + -(mq (min i I) * invSucc 511) + invSucc 7 + invSucc 15)
    (invSucc 3 + invSucc 7 + invSucc 15) := by
  unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast
  have h' : (0 : Int) ≤ ((min i I : Nat) : Int) := Int.natCast_nonneg _
  generalize ((min i I : Nat) : Int) = a at h' ⊢
  omega

/-- **`H = 0` along the chain** from the strip (`Re w = 1/4`) to `Re w = 1/4 − I/512`, at height `b`. -/
theorem H_zero_grid (I : Nat) (b : Q) {jf Sf kf : Nat}
    (hRect : ∀ p : Cx, R.Le (R.ofQ (invSucc 3 + -(mq I * invSucc 511) + -invSucc 7)) p.re →
      R.Le p.re (R.ofQ (invSucc 3 + invSucc 7 + invSucc 15)) → R.Le (R.abs (p.im + -R.ofQ b)) (R.ofQ (invSucc 7)) →
      Ew Sx jg Sg Ss ks js p)
    (hFD : ∀ p : Cx, R.Le (norm (p + -ctr (Pch I b 0).1 (Pch I b 0).2)) (R.ofQ (invSucc 63)) → FD jf Sf kf p)
    {z : Cx} (hz : R.Le (norm (z + -ctr (Pch I b I).1 (Pch I b I).2)) (R.ofQ (invSucc (4 * 31 + 3))))
    (hzE : Ew Sx jg Sg Ss ks js z) : Eqv (Hfn hN z hzE) (ofR (R.ofQ 0)) := by
  have hbox : ∀ i s, Box (Pch I b i).1 (Pch I b i).2 (invSucc 7) s → Ew Sx jg Sg Ss ks js s := fun i s hs => by
    have c := coord_in hs.1
    exact hRect s (R.le_trans (R.ofQ_le (pch_lo I i)) c.1)
      (R.le_trans c.2 (R.ofQ_le (Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg 15)) (pch_hi I i)))) hs.2
  have hsh : ∀ i s, Box (Pch I b i).1 (Pch I b i).2 (invSucc 7) s → ∀ M, 15 ≤ M →
      Ew Sx jg Sg Ss ks js (s + ofR (R.ofQ (invSucc M))) := fun i s hs M hM => by
    have c := coord_in hs.1
    refine hRect _ (R.le_trans (R.ofQ_le (pch_lo I i)) (R.le_trans c.1 ?_)) ?_ ?_
    · exact R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
        (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg M)))
    · refine R.le_trans (R.add_le_add c.2 (R.ofQ_le (invSucc_anti hM))) (R.le_trans (R.le_of_eqv R.ofQ_add)
        (R.ofQ_le (pch_hi I i)))
    · exact R.le_of_eqv_of_le (R.abs_respects (RE.eqv [s.im] (e1 := .add (.add (.var 0) (.const 0)) (.neg (.const b)))
        (e2 := .add (.var 0) (.neg (.const b))) fun v => by qringc)) hs.2
  have hM : Q.Le (rho 400 * mq 2 + invSucc 511) (invSucc (4 * 31 + 3)) := by
    unfold Q.Le rho mq ofInt invSucc; decide
  have h0 : ∀ t (ht : Ew Sx jg Sg Ss ks js (cpath (ctr (Pch I b 0).1 (Pch I b 0).2) (R.ofQ (rho 400)) t)),
      Eqv (Hfn hN _ ht) (ofR (R.ofQ 0)) := fun t ht =>
    H_strip hN (hFD _ (R.le_trans (norm_cpath_sub _ _ (invSucc_nonneg 400) t)
      (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))) ht
  exact chain_spread (fun e ha => Ew_resp e ha) (H_resp hN) (H_holo hN) (Pch I b) hbw8 hbox hsh hm31 hM
    (invSucc_nonneg 511) (pch_step I b) h0 I z hz hzE

/-! ### The chain by linear interpolation -/

/-- `t_i = min(i, 1024)/1024`. -/
abbrev pint_t (i : Nat) : Q := mq (min i 1024) * invSucc 1023

/-- The centres `(1/4 + (a − 1/4)t_i, b)`: from the strip (`t = 0`) to `(a, b)` (`t = 1`). -/
abbrev Pint (a b : Q) (i : Nat) : Q × Q := (invSucc 3 + (a + -invSucc 3) * pint_t i, b)

theorem pint_t01 (i : Nat) : R.Le (R.ofQ 0) (R.ofQ (pint_t i)) ∧ R.Le (R.ofQ (pint_t i)) (R.ofQ 1) := by
  have h := Nat.min_le_right i 1024
  refine ⟨R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)), R.ofQ_le ?_⟩
  unfold Q.Le pint_t mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast
  have h' : ((min i 1024 : Nat) : Int) ≤ 1024 := by exact_mod_cast h
  generalize ((min i 1024 : Nat) : Int) = m at h' ⊢
  omega

theorem pint_x (a : Q) (i : Nat) : R.Eqv (R.ofQ (Pint a 0 i).1)
    (R.ofQ (invSucc 3) + (R.ofQ a + -R.ofQ (invSucc 3)) * R.ofQ (pint_t i)) :=
  RE.eqv [] (e1 := .const (invSucc 3 + (a + -invSucc 3) * pint_t i))
    (e2 := .add (.const (invSucc 3)) (.mul (.add (.const a) (.neg (.const (invSucc 3)))) (.const (pint_t i))))
    fun v => Q.eqv_refl _

/-- `a ≤ x_i ≤ 1/4` for `a ≤ 1/4`. -/
theorem pint_lohi {a : Q} (ha : R.Le (R.ofQ a) (R.ofQ (invSucc 3))) (i : Nat) :
    R.Le (R.ofQ a) (R.ofQ (Pint a 0 i).1) ∧ R.Le (R.ofQ (Pint a 0 i).1) (R.ofQ (invSucc 3)) := by
  have t := pint_t01 i
  have hd := R.sub_nonneg ha
  have h1 := R.mul_nonneg hd (R.sub_nonneg t.2)
  have h2 := R.mul_nonneg hd t.1
  constructor
  · refine R.le_of_sub_nonneg (R.le_of_le_of_eqv h1 ?_)
    exact R.eqv_trans (RE.eqv [R.ofQ a, R.ofQ (invSucc 3), R.ofQ (pint_t i)]
      (e1 := .mul (.add (.var 1) (.neg (.var 0))) (.add (.const 1) (.neg (.var 2))))
      (e2 := .add (.add (.var 1) (.mul (.add (.var 0) (.neg (.var 1))) (.var 2))) (.neg (.var 0))) fun v => by qringc)
      (R.add_respects (R.eqv_symm (pint_x a i)) (R.eqv_refl _))
  · refine R.le_of_sub_nonneg (R.le_of_le_of_eqv h2 ?_)
    exact R.eqv_trans (RE.eqv [R.ofQ a, R.ofQ (invSucc 3), R.ofQ (pint_t i)]
      (e1 := .mul (.add (.var 1) (.neg (.var 0))) (.var 2))
      (e2 := .add (.var 1) (.neg (.add (.var 1) (.mul (.add (.var 0) (.neg (.var 1))) (.var 2))))) fun v => by qringc)
      (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm (pint_x a i))))

theorem pint_dt (i : Nat) : R.Le (R.ofQ 0) (R.ofQ (pint_t (i + 1)) + -R.ofQ (pint_t i)) ∧
    R.Le (R.ofQ (pint_t (i + 1)) + -R.ofQ (pint_t i)) (R.ofQ (invSucc 1023)) := by
  have e : R.Eqv (R.ofQ (pint_t (i + 1)) + -R.ofQ (pint_t i)) (R.ofQ (pint_t (i + 1) + -pint_t i)) :=
    RE.eqv [] (e1 := .add (.const (pint_t (i + 1))) (.neg (.const (pint_t i))))
      (e2 := .const (pint_t (i + 1) + -pint_t i)) fun v => Q.eqv_refl _
  refine ⟨R.le_of_le_of_eqv (R.ofQ_le ?_) (R.eqv_symm e), R.le_of_eqv_of_le e (R.ofQ_le ?_)⟩ <;>
  · unfold Q.Le pint_t mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast
    have h0 : (min (i + 1) (1024 : Nat)) = min i (1024 : Nat) + 1 ∨ (min (i + 1) (1024 : Nat)) = min i (1024 : Nat) := by
      omega
    have h1 : ((min (i + 1) (1024 : Nat) : Nat) : Int) = ((min i (1024 : Nat) : Nat) : Int) + 1 ∨
        ((min (i + 1) (1024 : Nat) : Nat) : Int) = ((min i (1024 : Nat) : Nat) : Int) := by
      rcases h0 with h | h <;> rw [h] <;> push_cast <;> omega
    generalize ((min (i + 1) 1024 : Nat) : Int) = m' at h1 ⊢
    generalize ((min i 1024 : Nat) : Int) = m at h1 ⊢
    omega

/-- **The steps of the interpolating chain are `≤ 1/512`** for `1/4 − 2 ≤ a ≤ 1/4`. -/
theorem pint_step {a : Q} (b : Q) (ha1 : R.Le (R.ofQ (invSucc 3 + -mq 2)) (R.ofQ a))
    (ha2 : R.Le (R.ofQ a) (R.ofQ (invSucc 3))) (i : Nat) :
    R.Le (norm (ctr (Pint a b (i + 1)).1 (Pint a b (i + 1)).2 + -ctr (Pint a b i).1 (Pint a b i).2))
      (R.ofQ (invSucc 511)) := by
  have dt := pint_dt i
  have hq : R.Le (R.ofQ (invSucc 3) + -R.ofQ a) (R.ofQ (mq 2)) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg ha1)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc 3)) (.neg (.const (invSucc 3 + -mq 2)))) (e2 := .const (mq 2)) fun v => by qringc))
  have hq0 := R.sub_nonneg ha2
  have hD : R.Eqv (R.ofQ (Pint a b (i + 1)).1 + -R.ofQ (Pint a b i).1)
      (-((R.ofQ (invSucc 3) + -R.ofQ a) * (R.ofQ (pint_t (i + 1)) + -R.ofQ (pint_t i)))) :=
    R.eqv_trans (R.add_respects (pint_x a (i + 1)) (R.neg_respects (pint_x a i))) (RE.eqv
      [R.ofQ a, R.ofQ (invSucc 3), R.ofQ (pint_t (i + 1)), R.ofQ (pint_t i)]
      (e1 := .add (.add (.var 1) (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)))
        (.neg (.add (.var 1) (.mul (.add (.var 0) (.neg (.var 1))) (.var 3)))))
      (e2 := .neg (.mul (.add (.var 1) (.neg (.var 0))) (.add (.var 2) (.neg (.var 3))))) fun v => by qringc)
  have hpos := R.mul_nonneg hq0 dt.1
  have hre : R.Le (R.abs (R.ofQ (Pint a b (i + 1)).1 + -R.ofQ (Pint a b i).1)) (R.ofQ (mq 2 * invSucc 1023)) := by
    refine R.le_of_eqv_of_le (R.abs_respects hD) (R.abs_le_of_both ?_ ?_)
    · exact R.le_trans (R.le_trans (R.neg_le_neg hpos) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0))
        (e2 := .const 0) fun v => by simp only [RE.ev]; decide))) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
    · exact R.le_trans (R.le_of_eqv (RE.eqv [(R.ofQ (invSucc 3) + -R.ofQ a) * (R.ofQ (pint_t (i + 1)) + -R.ofQ (pint_t i))]
        (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qringc))
        (R.le_trans (rmul_le2 hq dt.2 (R.ofQ_le (ofInt_nonneg _)) dt.1) (R.le_of_eqv (ofQ_mulE _ _)))
  have him : R.Eqv (R.abs (R.ofQ b + -R.ofQ b)) (R.ofQ 0) :=
    R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const b) (.neg (.const b))) (e2 := .const 0)
      fun v => by qringc)) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by unfold Q.Eqv Q.abs; decide)))
  exact R.le_trans (R.add_le_add hre (R.le_of_eqv him)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq 2 * invSucc 1023)) (.const 0)) (e2 := .const (invSucc 511)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; decide))

theorem rle_add_rev {X Y Z : R} (h : R.Le X (Y + Z)) : R.Le (X + -Z) Y :=
  R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [Y, Z] (e1 := .add (.add (.var 0) (.var 1))
    (.neg (.var 1))) (e2 := .var 0) fun v => by qringc))

theorem rle_add_fwd {X Y Z : R} (h : R.Le (X + -Z) Y) : R.Le X (Y + Z) :=
  R.le_trans (R.le_of_eqv (RE.eqv [X, Z] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    fun v => by qringc)) (R.add_le_add h (R.le_refl _))

theorem ofq_add (c w : Q) : R.Eqv (R.ofQ (c + w)) (R.ofQ c + R.ofQ w) :=
  RE.eqv [] (e1 := .const (c + w)) (e2 := .add (.const c) (.const w)) fun v => Q.eqv_refl _

theorem ofq_sub (c w : Q) : R.Eqv (R.ofQ (c + -w)) (R.ofQ c + -R.ofQ w) :=
  RE.eqv [] (e1 := .const (c + -w)) (e2 := .add (.const c) (.neg (.const w))) fun v => Q.eqv_refl _

/-- `x ≤ x + c` for a rational `c ≥ 0`, written `x + c`. -/
theorem qle_addc (x c : Q) (hc : Q.Le 0 c) : Q.Le x (x + c) := le_add_of_nonneg_right hc

/-- **The functional equation continued: `H = 0` left of the strip.** For `z` in the rectangle
  `[x_L + 1/5, 1/4 − 1/4096] × [y_L + 1/3, y_H − 1/3]` (`x_L ≥ 1/4 − 2`) of a region where `H` is defined, with the
  strip part `[1/8, 1/3] × [y_L, y_H]` in the domain of `Cx.Xi_strip`: `ξ(z) = z π^{−z}Γ₃(z)·(2z−1)ζ_E(2z)`. -/
theorem H_zero {xL yL yH : Q} {jf Sf kf : Nat} (hxL : Q.Le (invSucc 3 + -mq 2) xL)
    (hE : ∀ p : Cx, R.Le (R.ofQ xL) p.re → R.Le p.re (R.ofQ (invSucc 1)) → R.Le (R.ofQ yL) p.im →
      R.Le p.im (R.ofQ yH) → Ew Sx jg Sg Ss ks js p)
    (hF : ∀ p : Cx, R.Le (R.ofQ (invSucc 7)) p.re → R.Le p.re (R.ofQ (invSucc 2)) → R.Le (R.ofQ yL) p.im →
      R.Le p.im (R.ofQ yH) → FD jf Sf kf p)
    {z : Cx} (h1 : R.Le (R.ofQ (xL + invSucc 4)) z.re) (h2 : R.Le z.re (R.ofQ (invSucc 3 + -invSucc 4095)))
    (h3 : R.Le (R.ofQ (yL + invSucc 2)) z.im) (h4 : R.Le z.im (R.ofQ (yH + -invSucc 2)))
    (hzE : Ew Sx jg Sg Ss ks js z) : Eqv (Hfn hN z hzE) (ofR (R.ofQ 0)) := by
  -- rational approximations of `z`
  have ca := coord_in (abs_seq_le' z.re 4095)
  have cb := coord_in (abs_seq_le' z.im 4095)
  generalize z.re.seq 4095 = a at ca
  generalize z.im.seq 4095 = b at cb
  -- `|Re z − a|, |Im z − b| ≤ k`, `k = 1/4096`
  have hAl : R.Le (R.ofQ a) (z.re + R.ofQ (invSucc 4095)) :=
    rle_add_fwd (R.le_of_eqv_of_le (R.eqv_symm (ofq_sub a _)) ca.1)
  have hAh : R.Le (z.re + -R.ofQ (invSucc 4095)) (R.ofQ a) := rle_add_rev (R.le_of_le_of_eqv ca.2 (ofq_add a _))
  have hBl : R.Le (R.ofQ b) (z.im + R.ofQ (invSucc 4095)) :=
    rle_add_fwd (R.le_of_eqv_of_le (R.eqv_symm (ofq_sub b _)) cb.1)
  have hBh : R.Le (z.im + -R.ofQ (invSucc 4095)) (R.ofQ b) := rle_add_rev (R.le_of_le_of_eqv cb.2 (ofq_add b _))
  -- `a ≤ 1/4`, `a ≥ 1/4 − 2`, `a − 1/8 ≥ x_L`
  have ha2 : R.Le (R.ofQ a) (R.ofQ (invSucc 3)) :=
    R.le_trans hAl (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc 3 + -invSucc 4095)) (.const (invSucc 4095))) (e2 := .const (invSucc 3))
      fun v => by qringc)))
  have hxa : R.Le (R.ofQ xL + R.ofQ (invSucc 7)) (R.ofQ a) := by
    refine R.le_trans ?_ (R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.eqv_symm (ofq_add xL _))) h1)
      (R.le_refl _)) hAh)
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (show Q.Le (invSucc 7) (invSucc 4 + -invSucc 4095) by
      unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den]; decide))) (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ xL] (e1 := .add (.var 0) (.const (invSucc 4 + -invSucc 4095)))
      (e2 := .add (.add (.var 0) (.const (invSucc 4))) (.neg (.const (invSucc 4095)))) fun v => by qringc
  have ha1 : R.Le (R.ofQ (invSucc 3 + -mq 2)) (R.ofQ a) :=
    R.le_trans (R.ofQ_le hxL) (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ xL] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qringc)) (R.add_le_add (R.le_refl _)
        (R.ofQ_le (invSucc_nonneg 7)))) hxa)
  -- `y_L + 1/4 ≤ b ≤ y_H − 1/4`
  have hb1 : R.Le (R.ofQ yL + R.ofQ (invSucc 3)) (R.ofQ b) := by
    refine R.le_trans ?_ (R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.eqv_symm (ofq_add yL _))) h3)
      (R.le_refl _)) hBh)
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (show Q.Le (invSucc 3) (invSucc 2 + -invSucc 4095) by
      unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den]; decide))) (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ yL] (e1 := .add (.var 0) (.const (invSucc 2 + -invSucc 4095)))
      (e2 := .add (.add (.var 0) (.const (invSucc 2))) (.neg (.const (invSucc 4095)))) fun v => by qringc
  have hb2 : R.Le (R.ofQ b + R.ofQ (invSucc 3)) (R.ofQ yH) := by
    refine R.le_trans (R.add_le_add (R.le_trans hBl (R.add_le_add (R.le_trans h4 (R.le_of_eqv (ofq_sub yH _)))
      (R.le_refl _))) (R.le_refl _)) (R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl (R.ofQ yH))
        (R.ofQ_le (show Q.Le (invSucc 4095 + invSucc 3 + -invSucc 2) 0 by
          unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den]; decide))) |>
      fun h => R.le_trans h (R.le_of_eqv (RE.eqv [R.ofQ yH] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
        fun v => by qringc)))
    exact RE.eqv [R.ofQ yH] (e1 := .add (.add (.add (.var 0) (.neg (.const (invSucc 2)))) (.const (invSucc 4095)))
      (.const (invSucc 3))) (e2 := .add (.var 0) (.const (invSucc 4095 + invSucc 3 + -invSucc 2))) fun v => by qringc
  -- every box of the chain, shifted right by `c ≤ 1/16`, is in the region
  have boxE : ∀ i (s : Cx), Box (Pint a b i).1 (Pint a b i).2 (invSucc 7) s → ∀ c : Q, Q.Le 0 c →
      Q.Le c (invSucc 15) → Ew Sx jg Sg Ss ks js (s + ofR (R.ofQ c)) := fun i s hs c hc0 hc1 => by
    have cr := coord_in hs.1
    have ci := coord_in hs.2
    have lh := pint_lohi ha2 i
    refine hE _ ?_ ?_ ?_ ?_
    · refine R.le_trans ?_ (R.le_trans cr.1 (R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .var 0)
        (e2 := .add (.var 0) (.const 0)) fun v => by qringc)) (R.add_le_add (R.le_refl _) (R.ofQ_le hc0))))
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ xL] (e1 := .var 0)
        (e2 := .add (.add (.var 0) (.const (invSucc 7))) (.neg (.const (invSucc 7)))) fun v => by qringc))
        (R.le_trans (R.add_le_add (R.le_trans hxa lh.1) (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (ofq_sub _ _))))
    · refine R.le_trans (R.add_le_add cr.2 (R.ofQ_le hc1)) (R.le_trans (R.add_le_add (R.le_trans
        (R.le_of_eqv (ofq_add _ _)) (R.add_le_add lh.2 (R.le_refl _))) (R.le_refl _)) (R.le_of_eqv_of_le
          (RE.eqv [] (e1 := .add (.add (.const (invSucc 3)) (.const (invSucc 7))) (.const (invSucc 15)))
            (e2 := .const (invSucc 3 + invSucc 7 + invSucc 15)) fun v => Q.eqv_refl _)
          (R.ofQ_le (by unfold Q.Le invSucc; simp only [add_num, add_den]; decide))))
    · refine R.le_trans ?_ (R.le_trans ci.1 (R.le_of_eqv (RE.eqv [s.im] (e1 := .var 0)
        (e2 := .add (.var 0) (.const 0)) fun v => by qringc)))
      refine R.le_trans ?_ (R.le_trans (R.add_le_add hb1 (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (ofq_sub _ _))))
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ yL] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
        fun v => by qringc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (show Q.Le 0 (invSucc 3 + -invSucc 7) by
          unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den]; decide))) (R.le_of_eqv ?_))
      exact RE.eqv [R.ofQ yL] (e1 := .add (.var 0) (.const (invSucc 3 + -invSucc 7)))
        (e2 := .add (.add (.var 0) (.const (invSucc 3))) (.neg (.const (invSucc 7)))) fun v => by qringc
    · refine R.le_trans (R.le_of_eqv (RE.eqv [s.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
        fun v => by qringc)) (R.le_trans ci.2 (R.le_trans (R.le_of_eqv (ofq_add _ _)) (R.le_trans
          (R.add_le_add (R.le_refl _) (R.ofQ_le (show Q.Le (invSucc 7) (invSucc 3) by unfold Q.Le invSucc; decide)))
          hb2)))
  have hbox : ∀ i s, Box (Pint a b i).1 (Pint a b i).2 (invSucc 7) s → Ew Sx jg Sg Ss ks js s := fun i s hs =>
    Ew_resp (eqv_symm (add_zero' s)) (boxE i s hs 0 (Q.le_refl 0) (invSucc_nonneg 15))
  have hsh : ∀ i s, Box (Pint a b i).1 (Pint a b i).2 (invSucc 7) s → ∀ M, 15 ≤ M →
      Ew Sx jg Sg Ss ks js (s + ofR (R.ofQ (invSucc M))) := fun i s hs M hM =>
    boxE i s hs (invSucc M) (invSucc_nonneg M) (invSucc_anti hM)
  have hM : Q.Le (rho 400 * mq 2 + invSucc 511) (invSucc (4 * 31 + 3)) := by
    unfold Q.Le rho mq ofInt invSucc; decide
  -- the endpoints of the chain
  have ex0 : R.Eqv (R.ofQ (Pint a b 0).1) (R.ofQ (invSucc 3)) :=
    R.eqv_trans (pint_x a 0) (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
      (R.ofQ_eqv (show Q.Eqv (pint_t 0) 0 by unfold pint_t Q.Eqv mq ofInt invSucc; decide))))
      (RE.eqv [R.ofQ a] (e1 := .add (.const (invSucc 3)) (.mul (.add (.var 0) (.neg (.const (invSucc 3)))) (.const 0)))
        (e2 := .const (invSucc 3)) fun v => by qringc))
  have ex1 : R.Eqv (R.ofQ (Pint a b 1024).1) (R.ofQ a) :=
    R.eqv_trans (pint_x a 1024) (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
      (R.ofQ_eqv (show Q.Eqv (pint_t 1024) 1 by unfold pint_t Q.Eqv mq ofInt invSucc; decide))))
      (RE.eqv [R.ofQ a] (e1 := .add (.const (invSucc 3)) (.mul (.add (.var 0) (.neg (.const (invSucc 3)))) (.const 1)))
        (e2 := .var 0) fun v => by qringc))
  -- the circle at the start lies in the strip
  have h0 : ∀ t (ht : Ew Sx jg Sg Ss ks js (cpath (ctr (Pint a b 0).1 (Pint a b 0).2) (R.ofQ (rho 400)) t)),
      Eqv (Hfn hN _ ht) (ofR (R.ofQ 0)) := fun t ht => by
    have hn := norm_cpath_sub (ctr (Pint a b 0).1 (Pint a b 0).2) (rho 400) (invSucc_nonneg 400) t
    generalize cpath (ctr (Pint a b 0).1 (Pint a b 0).2) (R.ofQ (rho 400)) t = p at hn ht ⊢
    have cr := coord_in (R.le_trans (abs_re_le (p + -ctr (Pint a b 0).1 (Pint a b 0).2)) hn)
    have ci := coord_in (R.le_trans (abs_im_le (p + -ctr (Pint a b 0).1 (Pint a b 0).2)) hn)
    have er : ∀ c : Q, R.Eqv (R.ofQ ((Pint a b 0).1 + c)) (R.ofQ (invSucc 3 + c)) := fun c =>
      R.eqv_trans (ofq_add _ _) (R.eqv_trans (R.add_respects ex0 (R.eqv_refl _)) (R.eqv_symm (ofq_add _ _)))
    refine H_strip hN (hF p ?_ ?_ ?_ ?_) ht
    · exact R.le_trans (R.ofQ_le (by unfold Q.Le rho mq ofInt invSucc; decide)) (R.le_trans (R.le_of_eqv (R.eqv_symm
        (er _))) cr.1)
    · exact R.le_trans cr.2 (R.le_trans (R.le_of_eqv (er _)) (R.ofQ_le (by unfold Q.Le rho mq ofInt invSucc; decide)))
    · refine R.le_trans ?_ (R.le_trans (R.le_of_eqv (R.eqv_symm (ofq_sub _ _))) ci.1)
      refine R.le_trans ?_ (R.add_le_add hb1 (R.le_refl _))
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ yL] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
        fun v => by qringc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (show Q.Le 0 (invSucc 3 + -(rho 400 * mq 2)) by
          unfold Q.Le rho mq ofInt invSucc; decide))) (R.le_of_eqv ?_))
      exact RE.eqv [R.ofQ yL] (e1 := .add (.var 0) (.const (invSucc 3 + -(rho 400 * mq 2))))
        (e2 := .add (.add (.var 0) (.const (invSucc 3))) (.neg (.const (rho 400 * mq 2)))) fun v => by qringc
    · refine R.le_trans ci.2 (R.le_trans (R.le_of_eqv (ofq_add _ _)) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.ofQ_le (show Q.Le (rho 400 * mq 2) (invSucc 3) by unfold Q.Le rho mq ofInt invSucc; decide))) hb2))
  -- the end of the chain is within `2/4096` of `z`
  have hz : R.Le (norm (z + -ctr (Pint a b 1024).1 (Pint a b 1024).2)) (R.ofQ (invSucc (4 * 31 + 3))) := by
    have r1 : R.Le (R.abs (z.re + -R.ofQ (Pint a b 1024).1)) (R.ofQ (invSucc 4095)) := by
      refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects ex1)))
        (R.abs_le_of_both ?_ ?_)
      · exact rle_add_rev (R.le_trans (rle_add_fwd hAh) (R.le_of_eqv (RE.eqv [R.ofQ a, R.ofQ (invSucc 4095)]
          (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qringc)))
      · refine R.le_trans (R.le_of_eqv (RE.eqv [z.re, R.ofQ a] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
          (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc)) (R.le_trans (R.add_le_add hAl (R.le_refl _))
            (R.le_of_eqv (RE.eqv [z.re, R.ofQ (invSucc 4095)] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0)))
              (e2 := .var 1) fun v => by qringc)))
    have r2 : R.Le (R.abs (z.im + -R.ofQ b)) (R.ofQ (invSucc 4095)) := by
      refine R.abs_le_of_both ?_ ?_
      · exact rle_add_rev (R.le_trans (rle_add_fwd hBh) (R.le_of_eqv (RE.eqv [R.ofQ b, R.ofQ (invSucc 4095)]
          (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qringc)))
      · refine R.le_trans (R.le_of_eqv (RE.eqv [z.im, R.ofQ b] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
          (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc)) (R.le_trans (R.add_le_add hBl (R.le_refl _))
            (R.le_of_eqv (RE.eqv [z.im, R.ofQ (invSucc 4095)] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0)))
              (e2 := .var 1) fun v => by qringc)))
    exact R.le_trans (R.add_le_add r1 r2) (R.le_trans (R.le_of_eqv R.ofQ_add)
      (R.ofQ_le (by unfold Q.Le invSucc; simp only [add_num, add_den]; decide)))
  exact chain_spread (fun e ha => Ew_resp e ha) (H_resp hN) (H_holo hN) (Pint a b) hbw8 hbox hsh hm31 hM
    (invSucc_nonneg 511) (pint_step b ha1 ha2) h0 1024 z hz hzE

end H

end Cx

end TDLean.Constructive
