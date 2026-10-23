/-
  TDLean.Constructive.CxEFZetaC -- **EF5d: the residue formula for `ζ` on a box, zeros as model roots**.

  Let `r` be a box whose `8/(m+1)`-neighbourhood lies in the zone of the model at height `T` (`Cx.ZoneJ`) and in the
  clamp box of `η`, and suppose `|G| ≥ 1/(k+1)` on `∂r`, `G = (s−1)ζ`. Read the roots `c + aᵢ` of the model
  `κ p(s − c)` (`c = 9/8 + iT`, precision `z`) at precision `n` and keep those inside `r`. Then for `F` holomorphic
  near `r`:

    **`‖∮_{∂r} F·G′/G − 2πi Σ_{c + aᵢ inside} F(reading)‖ ≤ 4B(e + deg·kL·2/(n+1))(|Δx| + |Δy|)`** (`Cx.box_zeta`),

  under explicit rational conditions linking the separation `1/(m₀+1)`, the model error `1/A`, the derivative
  error `8(m+1)/A` and the target `e`. The degree enters only through the reading term.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFZetaB

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem zpT_len3 (z T : Nat) : (zpT z T).length = DM z T + 3 + 1 := by rw [zpT_length]

theorem zpT_lead3 (z T : Nat) : Eqv (pcoef (zpT z T) (DM z T + 3)) (ofR (R.ofQ 1)) := by
  have h := mon_lead (bpKη z (T + 6)) (gpoly (zcT T) (bpN0 z (T + 6)) (bpD z (T + 6)))
  rw [gpoly_length] at h
  exact h

/-- The derivative error of the model on discs of radius `4/(m+1)`. -/
abbrev εZ (z T m : Nat) : Q := mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc (bpA z (T + 6) - 1)
/-- The bound of `G′`. -/
abbrev BDZ (j S T : Nat) : Nat := etaB j S + (T + 6 + 1) * etaDB j S
/-- The bound of the root sum on the boundary. -/
abbrev qZ (j S T z m kg : Nat) : Q := (mq (BDZ j S T) + εZ z T m) * mq (2 * (2 * kg + 1 + 1))
/-- The bound of the roots `c + aᵢ`. -/
abbrev CZ (z T : Nat) : Nat := cxM (zcT T) + 4 * (pBd (zpT z T) + 1)

theorem OnBd_of_in {r : Rct} {P1 P2 P3 : Cx → Prop} (h1 : OnBd r P1) (h2 : OnBd r P2)
    (f : ∀ x, r.In x → P1 x → P2 x → P3 x) : OnBd r P3 :=
  fun t => ⟨f _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) (h1 t).1 (h2 t).1,
    f _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) (h1 t).2.1 (h2 t).2.1,
    f _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t) (h1 t).2.2.1 (h2 t).2.2.1,
    f _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t) (h1 t).2.2.2 (h2 t).2.2.2⟩

theorem OnBd_of_in1 {r : Rct} {P : Cx → Prop} (f : ∀ x, r.In x → P x) : OnBd r P :=
  fun t => ⟨f _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t), f _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t),
    f _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t), f _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t)⟩

theorem self_near {x : Cx} {q : Q} (hq : Q.Le 0 q) : R.Le (norm (x + -x)) (R.ofQ q) :=
  R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero x))) (R.ofQ_le hq)

theorem mar_q (m : Nat) : Q.Le (mq 3 * (mq 4 * rho (2 * m + 1))) (mq 8 * rho m) := by
  unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den]; push_cast; omega

section
variable {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F') {M : Nat} (hM1 : 1 ≤ M) (r : Rct)
  (sub : ∀ z, r.In z → r0.In z) (hM : r.Bd M)

set_option maxHeartbeats 4000000 in
include H hM1 sub in
/-- **The residue formula for `ζ` on a box**, the zeros as the roots of the model. -/
theorem box_zeta (z T : Nat) {j S : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → EDom j S s)
    {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) (hDZ : ∀ s, D s → ZoneJ T s)
    (hDB : ∀ s, D s → Box x0 y0 w s) {m : Nat}
    (hfat : ∀ x, r.In x → ∀ v, R.Le (norm (v + -x)) (R.ofQ (mq 8 * rho m)) → D v)
    {kg : Nat} (hlow : OnBd r (fun x => R.Le (R.ofQ (invSucc kg)) (norm (GT hw hbox x))))
    {m0 n mG : Nat} {e : Q}
    (hρω : Q.Le (invSucc m0) (invSucc (ωGT j S (T + 6 + 1) 0))) (hρD : Q.Le (invSucc m0) (mq 8 * rho m))
    (hsepc : Q.Lt (mq (BDZ j S T + 1) * invSucc m0 + eM z T) (invSucc kg))
    (hε : Q.Le (eM z T + invSucc (2 * kg + 1)) (invSucc kg))
    (hmG : Q.Le (invSucc 0) (mq (mG * mG) * (invSucc kg * invSucc kg * invSucc 1)))
    (he0 : Q.Le 0 e) (he : 0 < (invSucc kg * e).num)
    (hcond : Q.Le (mq 4 * ((εZ z T m + qZ j S T z m kg * eM z T) * (εZ z T m + qZ j S T z m kg * eM z T)))
      ((invSucc kg * e) * (invSucc kg * e)))
    (hn : 8 * m0 + 7 ≤ n) {ω : Nat → Nat} (hH : UCS r.In (fun s => F s * wF (GT hw hbox) (GTD hw hbox) mG s) ω) :
    R.Le (norm (rint (fun s => F s * wF (GT hw hbox) (GTD hw hbox) mG s) r hH hM +
        -(c2pi * fSum F ((((pfactor (DM z T + 3) (zpT z T) (zpT_len3 z T) (zpT_lead3 z T)).1.map
          (fun a => zcT T + a)).map (rqa n)).filter (inB r (4 * m0 + 3))))))
      (R.ofQ 4 * ((R.ofQ (mq H.B) * (R.ofQ e + R.ofQ (mq ((pfactor (DM z T + 3) (zpT z T) (zpT_len3 z T)
        (zpT_lead3 z T)).1.map (fun a => zcT T + a)).length *
          (mq (kL (4 * m0 + 3 + 1) (M + (CZ z T + 1))) * (invSucc n + invSucc n))))) *
            (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1))))) := by
  have hlen := zpT_len3 z T
  have hlead := zpT_lead3 z T
  have hrD : ∀ x, r.In x → D x := fun x hx => hfat x hx x (self_near (Q.mul_nonneg (ofInt_nonneg 8) (invSucc_nonneg m)))
  -- `G` on the box
  have hrB : ∀ x, r.In x → Box x0 y0 w x := fun x hx => hDB x (hrD x hx)
  have hmar : ∀ x, r.In x → ∀ s, R.Le (norm (s + -x)) (R.ofQ (mq 3 * (mq 4 * rho (2 * m + 1)))) → EDom j S s :=
    fun x hx s hs => hbox s (hDB s (hfat x hx s (R.le_trans hs (R.ofQ_le (mar_q m)))))
  obtain ⟨HG⟩ := holoGT_r hw hbox hrB hM hmar
  -- the roots are far from the boundary
  have hnb : OnBd r (fun x => D x ∧ ∀ v, R.Le (norm (v + -x)) (R.ofQ (invSucc m0)) → D v) :=
    OnBd_of_in1 fun x hx => ⟨hrD x hx, fun v hv => hfat x hx v (R.le_trans hv (R.ofQ_le hρD))⟩
  have hfar1 : ∀ a ∈ (pfactor (DM z T + 3) (zpT z T) hlen hlead).1,
      OnBd r (fun x => R.Le (R.ofQ (invSucc m0)) (norm (x + -(zcT T + a)))) := fun a ha =>
    root_far_c hDe (GT_der_D T hw hbox hDZ hDB) (fun s hs => GTD_bd_D T hw hbox hDZ s hs) (fun h => GT_resp hw hbox h)
      (fun s hs => model_D z T hw hbox hDZ hDB s hs) hnb hlow hρω hsepc (pfactor_root hlen hlead ha)
  have hfar : OnBd r (fun x => ∀ a ∈ (pfactor (DM z T + 3) (zpT z T) hlen hlead).1,
      R.Le (R.ofQ (invSucc m0)) (norm (x + -(zcT T + a)))) :=
    fun t => ⟨fun a ha => (hfar1 a ha t).1, fun a ha => (hfar1 a ha t).2.1, fun a ha => (hfar1 a ha t).2.2.1,
      fun a ha => (hfar1 a ha t).2.2.2⟩
  -- the four facts on the boundary
  have hmod : OnBd r (fun x => R.Le (norm (GT hw hbox x + -Hp (zcT T) (κM z T) (zpT z T) x)) (R.ofQ (eM z T)) ∧
      R.Le (norm (GTD hw hbox x + -Hp' (zcT T) (κM z T) (zpT z T) x)) (R.ofQ (εZ z T m)) ∧
      R.Le (R.ofQ (invSucc kg)) (norm (GT hw hbox x)) ∧
      R.Le (norm (wsumL (pfactor (DM z T + 3) (zpT z T) hlen hlead).1 (4 * m0 + 3 + 1) (x + -zcT T)))
        (R.ofQ (qZ j S T z m kg))) :=
    OnBd_of_in hlow hfar fun x hx hg hf =>
      have h1 := model_D z T hw hbox hDZ hDB x (hrD x hx)
      have h2 := deriv_pt z T hw hbox hDZ hDB (hfat x hx)
      ⟨h1, h2, hg, wsum_pt hlen hlead h1 h2 hg (GTD_bd_D T hw hbox hDZ x (hrD x hx)) hε hf⟩
  have hzC : ∀ a ∈ (pfactor (DM z T + 3) (zpT z T) hlen hlead).1, R.Le (norm (zcT T + a)) (R.ofQ (mq (CZ z T))) :=
    fun a ha => bd_add (norm_le_cxM _) (pfactor_le hlen hlead a ha)
  exact box_logd_c H hM1 r sub hM HG (zcT T) hlen hlead hzC hfar hmod hmG he0 he hcond hn hH

end

end Cx

end TDLean.Constructive
