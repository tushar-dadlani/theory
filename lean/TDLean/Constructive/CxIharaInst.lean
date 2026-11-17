/-
  TDLean.Constructive.CxIharaInst -- **RH for the Ihara zeta of `K₃,₃` and of the Petersen graph, from walk counts**
  (Move 9; W850).

  The Ihara zeta is `Z(u) = exp(Σ N_m uᵐ/m)` with `N_m = tr(Bᵐ)` the number of closed non-backtracking tailless walks
  (`Cx.tzN`), `B` the non-backtracking successor lists `Cx.gNB N` of the graph (consistency with the 0/1 edge matrix of
  W846 is checked on `K₄`: `k4_nb`). For each graph a literal integer polynomial `P` is certified to be `1/Z` by
  `Cx.tz_newton` (Newton identities for all `m ≥ 1`), `P` is checked to factor as
  `(1 − u²)^{|E|−|V|} · (trivial factors) · Π(1 − λᵢu + qu²)` over the nontrivial eigenvalues, and the same trace
  certificate on the adjacency lists gives `exp(−Σ tr(Aᵐ)uᵐ/m) = Π(1 − λu)` over all eigenvalues (the spectrum of `A`,
  with multiplicities). Then `Cx.ihara_rhz_iff_ram` turns the decidable Ramanujan bounds into RH.

  * **`K₃,₃`** (`q = 2`, bipartite): spectrum `3, −3, 0⁴`; `1/Z = (1 − u²)³(1 − u)(1 − 2u)(1 + u)(1 + 2u)(1 + 2u²)⁴`.
    For a bipartite graph `−(q+1)` is a trivial eigenvalue (the poles `u = −1, −1/q`), so RH concerns `λ = 0` only:
    **`k33_rh`**, all nontrivial poles on `|u|² = 1/2`.
  * **Petersen** (`q = 2`): spectrum `3, 1⁵, (−2)⁴`; `1/Z = (1 − u²)⁵(1 − u)(1 − 2u)(1 − u + 2u²)⁵(1 + 2u + 2u²)⁴`;
    **`pet_rh`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTraceZeta

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Non-backtracking successor lists -/

/-- Darts out of `j` (positions `off + p`) whose head is not `i`. -/
def gSuccL (off i : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | k :: ks, p => if k == i then gSuccL off i ks (p + 1) else (off + p) :: gSuccL off i ks (p + 1)

/-- The index of the first dart out of `j`. -/
def gOff (N : List (List Nat)) : Nat → Nat
  | 0 => 0
  | j + 1 => gOff N j + (N.getD j []).length

/-- **The non-backtracking matrix `B` as successor lists**: dart `(i, j)` (in the order of `gDarts`) is followed by
  the darts `(j, k)`, `k ≠ i`. -/
def gNB (N : List (List Nat)) : List (List Nat) :=
  (List.range N.length).flatMap fun i => (N.getD i []).map fun j => gSuccL (gOff N j) i (N.getD j []) 0

/-- Consistency with the 0/1 edge matrix `gBm` of W846 on `K₄`. -/
theorem k4_nb : gNB gK4 = (List.range 12).map fun a => (List.range 12).filter fun b => gBm (gDarts gK4) a b == 1 := by
  decide +kernel

/-- The Ihara reciprocal of `K₄` is also certified from walk counts (it equals `det(I − uB)` of W847). -/
theorem k4_trace : tzChk (gNB gK4) (zpMul k4Triv k4NT) = true := by decide +kernel

/-! ## Generic evaluation and Ramanujan lemmas -/

def zpProdL : List (List Int) → List Int
  | [] => [1]
  | p :: ps => zpMul p (zpProdL ps)

theorem ii_lin (g : Nat) (l : Int) (u : Cx) :
    Eqv (zpEv [1, -l, (g : Int) + 1] u)
      (ihF g (R.ofQ (ofInt l)) u) :=
  ⟨RE.eqv [u.re, u.im] (e1 := .add (.const (ofInt (1))) (.add (.mul (.var 0) (.add (.const (ofInt (-l))) (.add (.mul (.var 0) (.add (.const (ofInt ((g : Int) + 1))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt ((g : Int) + 1))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0)))))))))))))
    (e2 := .add (.add (.const (1)) (.neg (.add (.mul (.const (ofInt l)) (.var 0)) (.neg (.mul (.const (0)) (.var 1)))))) (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (.neg (.mul (.const (0)) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))))))
    fun v => by qrc,
   RE.eqv [u.re, u.im] (e1 := .add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0)))))) (.mul (.var 1) (.add (.const (ofInt ((g : Int) + 1))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0)))))))))) (.mul (.var 1) (.add (.const (ofInt (-l))) (.add (.mul (.var 0) (.add (.const (ofInt ((g : Int) + 1))) (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const (0))))))) (.neg (.mul (.var 1) (.add (.const (0)) (.add (.mul (.var 0) (.const (0))) (.mul (.var 1) (.const (0))))))))))))
    (e2 := .add (.add (.const (0)) (.neg (.add (.mul (.const (ofInt l)) (.var 1)) (.mul (.const (0)) (.var 0))))) (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) (.mul (.const (0)) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))))))
    fun v => by qrc⟩

theorem ii_pairA (X F G : Cx) :
    Eqv (X * (F * G))
      (F * (G * X)) :=
  ⟨RE.eqv [X.re, X.im, F.re, F.im, G.re, G.im] (e1 := .add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
    (e2 := .add (.mul (.var 2) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))))
    fun v => by qrc,
   RE.eqv [X.re, X.im, F.re, F.im, G.re, G.im] (e1 := .add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
    (e2 := .add (.mul (.var 2) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))))
    fun v => by qrc⟩

theorem ii_lins (g : Nat) (u : Cx) : ∀ ls : List Int,
    Eqv (zpEv (zpProdL (ls.map fun l => [1, -l, (g : Int) + 1])) u) (ihProd g (ls.map fun l => R.ofQ (ofInt l)) u)
  | [] => zpEv_pow u [] 0
  | l :: ls => eqv_trans (zpEv_mul u _ _) (mul_respects (ii_lin g l u) (ii_lins g u ls))

theorem ii_ram_int (g : Nat) (l : Int) (h : l * l ≤ 4 * ((g : Int) + 1)) : ihRam g (R.ofQ (ofInt l)) := by
  have hq : Q.Le (ofInt (l * l)) (ofInt (4 * ((g : Int) + 1))) := by
    unfold Q.Le ofInt; show l * l * ((1 : Nat) : Int) ≤ 4 * ((g : Int) + 1) * ((1 : Nat) : Int); simpa using h
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (ofInt l)) (.const (ofInt l)))
    (e2 := .const (ofInt (l * l))) fun v => by qrc)) (R.le_trans (R.ofQ_le hq) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (ofInt (4 * ((g : Int) + 1)))) (e2 := .const (mq (4 * (g + 1)))) fun v => by qrc

theorem ii_ram_ints (g : Nat) : ∀ ls : List Int, (ls.all fun l => decide (l * l ≤ 4 * ((g : Int) + 1))) = true →
    IharaRam g (ls.map fun l => R.ofQ (ofInt l))
  | [], _ => fun _ hl => nomatch hl
  | l :: ls, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    intro lam hl
    change lam ∈ R.ofQ (ofInt l) :: ls.map (fun l => R.ofQ (ofInt l)) at hl
    rcases hl with _ | ⟨_, hl⟩
    · exact ii_ram_int g l h.1
    · exact ii_ram_ints g ls h.2 lam hl

/-- `k` copies of a pair of conjugate quadratic irrationals. -/
def qcPairs (lp lm : R) : Nat → List R
  | 0 => []
  | k + 1 => lp :: lm :: qcPairs lp lm k

theorem ii_pairs (g : Nat) (b c : Int) {d : R} (hd : R.Eqv (d * d) (R.ofQ (ofInt (b * b - 4 * c)))) (u : Cx) :
    ∀ k, Eqv (zpEv (zpPow (qcQuart g b c) k) u)
      (ihProd g (qcPairs ((-R.ofQ (ofInt b) + d) * R.ofQ (invSucc 1)) ((-R.ofQ (ofInt b) + -d) * R.ofQ (invSucc 1)) k) u)
  | 0 => zpEv_pow u _ 0
  | k + 1 => eqv_trans (zpEv_mul u _ _)
      (eqv_trans (mul_respects (ii_pairs g b c hd u k) (eqv_symm (qc_pair g b c hd u))) (ii_pairA _ _ _))

theorem ii_ram_pairs {g : Nat} {lp lm : R} (h : ihRam g lp ∧ ihRam g lm) : ∀ k, IharaRam g (qcPairs lp lm k)
  | 0 => fun _ hl => nomatch hl
  | k + 1 => fun lam hl => by
    change lam ∈ lp :: lm :: qcPairs lp lm k at hl
    rcases hl with _ | ⟨_, _ | ⟨_, hl⟩⟩
    · exact h.1
    · exact h.2
    · exact ii_ram_pairs h k lam hl


/-! ## K₃,₃ -/

def gk33 : List (List Nat) := [[3, 4, 5], [3, 4, 5], [3, 4, 5], [0, 1, 2], [0, 1, 2], [0, 1, 2]]

/-- `1/Z`, literal. -/
def k33P : List Int := [1, 0, 0, 0, -18, 0, -12, 0, 81, 0, 36, 0, -168, 0, 0, 0, 144, 0, -64]

/-- The trivial part. -/
def k33Triv : List Int := zpMul (zpPow [1, 0, -1] 3) (zpMul [1, -3, 2] [1, 3, 2])

/-- The nontrivial part `Π(1 − λᵢu + qu²)`. -/
def k33NT : List Int := zpProdL ([0, 0, 0, 0].map fun l => [1, -l, (1 : Int) + 1])

theorem k33_fac : zpEq k33P (zpMul k33Triv k33NT) = true := by decide +kernel

/-- **`k33P = 1/Z`**: the trace certificate (`|darts| = 18`). -/
theorem k33_cert : tzChk (gNB gk33) k33P = true := by decide +kernel

/-- `1/Z(u) = k33P(u)`: the Newton identities for all `m ≥ 1`. -/
theorem k33_zeta (m : Nat) (hm : 1 ≤ m) :
    tzS (fun k => tzGet 0 k33P k * tzN (gNB gk33) (m - k)) m + (m : Int) * tzGet 0 k33P m = 0 :=
  tz_newton k33_cert m hm

/-- The spectrum of `A`: `exp(−Σ tr(Aᵐ)uᵐ/m) = Π(1 − λu)`. -/
theorem k33_spec : tzChk gk33 (zpProdL [[1, -3], [1, 3], [1, 0], [1, 0], [1, 0], [1, 0]]) = true := by decide +kernel

theorem k33_ram : IharaRam 1 ([0, 0, 0, 0].map fun l => R.ofQ (ofInt l)) := ii_ram_ints 1 _ (by decide)

/-- **RH for the Ihara zeta of K₃,₃**: every zero of the nontrivial part of `1/Z` has `|u|² = 1/2`. -/
theorem k33_rh (u : Cx) (h : Eqv (zpEv k33NT u) (ofR (R.ofQ 0))) : R.Eqv (normSq u) (R.ofQ (invSucc 1)) :=
  ihara_ram_rhz k33_ram u (eqv_trans (eqv_symm (ii_lins 1 u _)) h)

/-! ## the Petersen graph -/

def gpet : List (List Nat) := [[1, 4, 5], [0, 2, 6], [1, 3, 7], [2, 4, 8], [3, 0, 9], [0, 7, 8], [1, 8, 9], [2, 9, 5], [3, 5, 6], [4, 6, 7]]

/-- `1/Z`, literal. -/
def petP : List Int := [1, 0, 0, 0, 0, -24, -20, 0, -30, -40, 156, 240, -80, 120, 420, -544, -1275, 360, 500, -1680, 792, 3680, -480, -2880, 2000, 768, -4800, 0, 3840, 0, -1024]

/-- The trivial part. -/
def petTriv : List Int := zpMul (zpPow [1, 0, -1] 5) [1, -3, 2]

/-- The nontrivial part `Π(1 − λᵢu + qu²)`. -/
def petNT : List Int := zpProdL ([1, 1, 1, 1, 1, -2, -2, -2, -2].map fun l => [1, -l, (1 : Int) + 1])

theorem pet_fac : zpEq petP (zpMul petTriv petNT) = true := by decide +kernel

/-- **`petP = 1/Z`**: the trace certificate (`|darts| = 30`). -/
theorem pet_cert : tzChk (gNB gpet) petP = true := by decide +kernel

/-- `1/Z(u) = petP(u)`: the Newton identities for all `m ≥ 1`. -/
theorem pet_zeta (m : Nat) (hm : 1 ≤ m) :
    tzS (fun k => tzGet 0 petP k * tzN (gNB gpet) (m - k)) m + (m : Int) * tzGet 0 petP m = 0 :=
  tz_newton pet_cert m hm

/-- The spectrum of `A`: `exp(−Σ tr(Aᵐ)uᵐ/m) = Π(1 − λu)`. -/
theorem pet_spec : tzChk gpet (zpProdL [[1, -3], [1, -1], [1, -1], [1, -1], [1, -1], [1, -1], [1, 2], [1, 2], [1, 2], [1, 2]]) = true := by decide +kernel

theorem pet_ram : IharaRam 1 ([1, 1, 1, 1, 1, -2, -2, -2, -2].map fun l => R.ofQ (ofInt l)) := ii_ram_ints 1 _ (by decide)

/-- **RH for the Ihara zeta of the Petersen graph**: every zero of the nontrivial part of `1/Z` has `|u|² = 1/2`. -/
theorem pet_rh (u : Cx) (h : Eqv (zpEv petNT u) (ofR (R.ofQ 0))) : R.Eqv (normSq u) (R.ofQ (invSucc 1)) :=
  ihara_ram_rhz pet_ram u (eqv_trans (eqv_symm (ii_lins 1 u _)) h)

end Cx

end TDLean.Constructive
