/-
  TDLean.Constructive.CxIharaZeta -- **the Ihara zeta of a regular graph, determinant form; RH ⇔ Ramanujan**
  (Move 9, stage 3; W843).

  For a connected `(q+1)`-regular graph (`q = g + 1`) with `r = |E| − |V| + 1` (the rank of the fundamental group), the Ihara–Bass formula reads
  `Z(u)⁻¹ = (1 − u²)^{r−1} · det(I − Au + qu²I)`, and with the adjacency spectrum
  `{q + 1 (kp = 1), −(q + 1) (km = 1 iff bipartite), λ₁, …, λ_k (nontrivial)}` the determinant is the product of the
  Ihara factors `1 − λu + qu²` (`Cx.ihF`). **Here `Z⁻¹` is defined by this product (`Cx.ihZinv`)**: the
  non-backtracking-walk definition of `Z`, the Ihara–Bass identity and the diagonalisation
  `det(I − Au + qu²I) = Π(1 − λᵢu + qu²)` are not formalised. What is proved:

  * the trivial factors: `ihF (q+1) = (1 − u)(1 − qu)`, `ihF (−(q+1)) = (1 + u)(1 + qu)` (`Cx.ih_tp`, `Cx.ih_tn`), so
    the trivial poles are `u = ±1, ±1/q` and the `(1 − u²)` poles;
  * a zero of one factor is a zero of `Z⁻¹` (`Cx.ihZinv_zero`);
  * **`Cx.ihara_rh_iff_ram`**: RH for `Z` (every pole coming from a nontrivial eigenvalue lies on `|u|² = 1/q`) ⇔ the
    graph is Ramanujan (`λᵢ² ≤ 4q` for every nontrivial `λᵢ`);
  * **`Cx.ihara_rhz_ram`**: the product form of RH (every zero of the nontrivial part `Π(1 − λᵢu + qu²)` lies on the
    circle) implies Ramanujan;
  * **`Cx.ihara_sig_iff`**: the σ-ladder: every nontrivial pole has `|u|² ≥ ρ` ⇔ `λᵢ²ρ ≤ (1 + qρ)²` for all `i`
    (`0 ≤ ρ`, `qρ ≤ 1`; `ρ = q^{−2σ}` gives `|λᵢ| ≤ q^σ + q^{1−σ}`).

  Real eigenvalues: `Cx.sr_eig_real` (W842). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSymReal

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Powers. -/
def ihPw (w : Cx) : Nat → Cx
  | 0 => ofR (R.ofQ 1)
  | k + 1 => ihPw w k * w

/-- The nontrivial part `Π (1 − λᵢu + qu²)`. -/
def ihProd (g : Nat) : List R → Cx → Cx
  | [], _ => ofR (R.ofQ 1)
  | lam :: L, u => ihF g lam u * ihProd g L u

/-- `(1 − u)(1 − qu)`, the factor of the eigenvalue `q + 1`. -/
abbrev ihTP (g : Nat) (u : Cx) : Cx := (ofR (R.ofQ 1) + -u) * (ofR (R.ofQ 1) + -(ofR (R.ofQ (mq (g + 1))) * u))

/-- `(1 + u)(1 + qu)`, the factor of the eigenvalue `−(q + 1)`. -/
abbrev ihTN (g : Nat) (u : Cx) : Cx := (ofR (R.ofQ 1) + u) * (ofR (R.ofQ 1) + ofR (R.ofQ (mq (g + 1))) * u)

/-- **The reciprocal Ihara zeta in determinant form** (definition):
  `(1 − u²)^m · ((1 − u)(1 − qu))^kp · ((1 + u)(1 + qu))^km · Π(1 − λᵢu + qu²)`, `m = r − 1 = |E| − |V|`. -/
def ihZinv (g m kp km : Nat) (lams : List R) (u : Cx) : Cx :=
  ihPw (ofR (R.ofQ 1) + -(u * u)) m * ihPw (ihTP g u) kp * ihPw (ihTN g u) km * ihProd g lams u

/-- The trivial eigenvalue `q + 1` gives `(1 − u)(1 − qu)`. -/
theorem ih_tp (g : Nat) (u : Cx) :
    Eqv (ihF g (R.ofQ (mq (g + 2))) u)
      (ihTP g u) :=
  ⟨RE.eqv [u.re, u.im] (e1 := .add (.add (.const (1)) (.neg (.add (.mul (.const (mq (g + 2))) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))))) (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (.neg (.mul (.const (0)) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))))))
    (e2 := .add (.mul (.add (.const (1)) (.neg (.var 0))) (.add (.const (1)) (.neg (.add (.mul (.const (mq (g + 1))) (.var 0)) (.neg (.mul (.const (0)) (.var 1))))))) (.neg (.mul (.add (.const (0)) (.neg (.var 1))) (.add (.const (0)) (.neg (.add (.mul (.const (mq (g + 1))) (.var 1)) (.mul (.const (0)) (.var 0))))))))
    fun v => by qrc,
   RE.eqv [u.re, u.im] (e1 := .add (.add (.const (0)) (.neg (.add (.mul (.const (mq (g + 2))) (.var 1)) (.mul (.const (0)) (.var 0))))) (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) (.mul (.const (0)) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))))))
    (e2 := .add (.mul (.add (.const (1)) (.neg (.var 0))) (.add (.const (0)) (.neg (.add (.mul (.const (mq (g + 1))) (.var 1)) (.mul (.const (0)) (.var 0)))))) (.mul (.add (.const (0)) (.neg (.var 1))) (.add (.const (1)) (.neg (.add (.mul (.const (mq (g + 1))) (.var 0)) (.neg (.mul (.const (0)) (.var 1))))))))
    fun v => by qrc⟩

/-- The trivial eigenvalue `−(q + 1)` gives `(1 + u)(1 + qu)`. -/
theorem ih_tn (g : Nat) (u : Cx) :
    Eqv (ihF g (-R.ofQ (mq (g + 2))) u)
      (ihTN g u) :=
  ⟨RE.eqv [u.re, u.im] (e1 := .add (.add (.const (1)) (.neg (.add (.mul (.neg (.const (mq (g + 2)))) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))))) (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (.neg (.mul (.const (0)) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))))))
    (e2 := .add (.mul (.add (.const (1)) (.var 0)) (.add (.const (1)) (.add (.mul (.const (mq (g + 1))) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))))) (.neg (.mul (.add (.const (0)) (.var 1)) (.add (.const (0)) (.add (.mul (.const (mq (g + 1))) (.var 1)) (.mul (.const (0)) (.var 0)))))))
    fun v => by qrc,
   RE.eqv [u.re, u.im] (e1 := .add (.add (.const (0)) (.neg (.add (.mul (.neg (.const (mq (g + 2)))) (.var 1)) (.mul (.const (0)) (.var 0))))) (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) (.mul (.const (0)) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))))))
    (e2 := .add (.mul (.add (.const (1)) (.var 0)) (.add (.const (0)) (.add (.mul (.const (mq (g + 1))) (.var 1)) (.mul (.const (0)) (.var 0))))) (.mul (.add (.const (0)) (.var 1)) (.add (.const (1)) (.add (.mul (.const (mq (g + 1))) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))))))
    fun v => by qrc⟩

theorem ih_mul0r (a : Cx) {b : Cx} (h : Eqv b (ofR (R.ofQ 0))) : Eqv (a * b) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects (eqv_refl a) h) (fc6 a)

theorem ih_mul0l {a : Cx} (b : Cx) (h : Eqv a (ofR (R.ofQ 0))) : Eqv (a * b) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects h (eqv_refl b)) (fc5 b)

/-- A zero of one nontrivial factor is a zero of the product. -/
theorem ihProd_zero {g : Nat} {u : Cx} {lam : R} :
    ∀ {lams : List R}, lam ∈ lams → Eqv (ihF g lam u) (ofR (R.ofQ 0)) → Eqv (ihProd g lams u) (ofR (R.ofQ 0))
  | _ :: _, .head _, h => ih_mul0l _ h
  | _ :: _, .tail _ hm, h => ih_mul0r _ (ihProd_zero hm h)

/-- … and of `Z⁻¹`. -/
theorem ihZinv_zero {g m kp km : Nat} {lams : List R} {u : Cx} {lam : R} (hm : lam ∈ lams)
    (h : Eqv (ihF g lam u) (ofR (R.ofQ 0))) : Eqv (ihZinv g m kp km lams u) (ofR (R.ofQ 0)) :=
  ih_mul0r _ (ihProd_zero hm h)

/-- **RH for the Ihara zeta**: every pole coming from a nontrivial eigenvalue lies on `|u|² = 1/q`. -/
def IharaRH (g : Nat) (lams : List R) : Prop := ∀ lam ∈ lams, ihRH g lam

/-- **RH, product form**: every zero of the nontrivial part lies on `|u|² = 1/q`. -/
def IharaRHz (g : Nat) (lams : List R) : Prop :=
  ∀ u : Cx, Eqv (ihProd g lams u) (ofR (R.ofQ 0)) → R.Eqv (normSq u) (R.ofQ (invSucc g))

/-- **Ramanujan**: every nontrivial eigenvalue has `λ² ≤ 4q`. -/
def IharaRam (g : Nat) (lams : List R) : Prop := ∀ lam ∈ lams, ihRam g lam

/-- **RH for the Ihara zeta ⇔ Ramanujan.** -/
theorem ihara_rh_iff_ram (g : Nat) (lams : List R) : IharaRH g lams ↔ IharaRam g lams :=
  ⟨fun h lam hm => ih_ram_of_rh (h lam hm), fun h lam hm => ih_rh_of_ram (h lam hm)⟩

/-- **Product-form RH ⇒ Ramanujan.** -/
theorem ihara_rhz_ram {g : Nat} {lams : List R} (h : IharaRHz g lams) : IharaRam g lams :=
  fun _ hm => ih_ram_of_rh fun u hu => h u (ihProd_zero hm hu)

/-- **σ-RH**: every pole from a nontrivial eigenvalue has `|u|² ≥ ρ`. -/
def IharaSig (g : Nat) (lams : List R) (rho : Q) : Prop := ∀ lam ∈ lams, ihSig g lam rho

/-- **σ-Ramanujan**: `λᵢ²ρ ≤ (1 + qρ)²` for every nontrivial `λᵢ`. -/
def IharaRamS (g : Nat) (lams : List R) (rho : Q) : Prop := ∀ lam ∈ lams, ihRamS g lam rho

/-- **σ-RH ⇔ σ-Ramanujan** (`0 ≤ ρ`, `qρ ≤ 1`). -/
theorem ihara_sig_iff {g : Nat} {lams : List R} {rho : Q} (h0 : Q.Le 0 rho) (h1 : Q.Le (mq (g + 1) * rho) 1) :
    IharaSig g lams rho ↔ IharaRamS g lams rho :=
  ⟨fun h lam hm => ihs_ram_of_sig h0 h1 (h lam hm), fun h lam hm => ihs_sig_of_ram h1 (h lam hm)⟩

/-- At `ρ = 1/q` the σ-ladder is RH: `λ²/q ≤ (1 + 1)²` is `λ² ≤ 4q`. -/
theorem ihara_sig_half (g : Nat) (lams : List R) : IharaSig g lams (invSucc g) ↔ IharaRam g lams := by
  refine (ihara_sig_iff (invSucc_nonneg g) (R.ofQ_le_reflect (R.le_of_eqv (RE.eqv []
    (e1 := .const (mq (g + 1) * invSucc g)) (e2 := .const 1) fun v => by qrc)))).trans ?_
  refine ⟨fun h lam hm => ?_, fun h lam hm => ?_⟩
  · have k := h lam hm
    unfold ihRamS at k
    unfold ihRam
    have e : R.Eqv (lam * lam) (R.ofQ (mq (g + 1)) * (lam * lam * R.ofQ (invSucc g))) :=
      RE.eqv [lam] (e1 := .mul (.var 0) (.var 0)) (e2 := .mul (.const (mq (g + 1))) (.mul (.mul (.var 0) (.var 0))
        (.const (invSucc g)))) fun v => by qrc
    refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) k) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq (g + 1))) (.mul (.add (.const 1) (.mul (.const (mq (g + 1)))
      (.const (invSucc g)))) (.add (.const 1) (.mul (.const (mq (g + 1))) (.const (invSucc g))))))
      (e2 := .const (mq (4 * (g + 1)))) fun v => by qrc
  · have k := h lam hm
    unfold ihRam at k
    unfold ihRamS
    refine R.le_trans (R.mul_le_mul_nonneg k (R.ofQ_le (invSucc_nonneg g))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (mq (4 * (g + 1)))) (.const (invSucc g)))
      (e2 := .mul (.add (.const 1) (.mul (.const (mq (g + 1))) (.const (invSucc g))))
        (.add (.const 1) (.mul (.const (mq (g + 1))) (.const (invSucc g))))) fun v => by qrc

end Cx

end TDLean.Constructive
