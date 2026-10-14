/-
  TDLean.Spectral.InvLimit

  ORACLE: spectral-theory/InvLimit.v

  WHAT IS PROVED. The inverse limit of the `ChainTower` (`Chain n = {0, …, n}`, bonding maps
  `trunc : k ↦ min k n`) as coherent sequences `InvLim = {x : ∀ n, Chain n // ∀ n,
  trunc (x (n+1)) = x n}`, with
  * the projection cone `projL` commuting with `trunc` (`projL_cone`);
  * the pointwise order `leL` (`leL_refl`, `leL_trans`) and the continuity of each
    projection for the Alexandrov (up-set) opens `Op` (`projL_continuous`);
  * the universal property: every compatible cone `fam` factors through `mediate`
    (`mediate_proj`);
  * a top point `infty` (`infty_coherent`, `infty_top`) and the embedding `emb m = (min m n)ₙ`
    of every natural number (`emb_coherent`, `emb_proj`);
  * the conjunction `inverse_limit`.
  All 10 results ported (and the definitions).

  MATHLIB IDENTIFICATIONS. Rocq's header calls the limit "ω + 1 = ℕ ∪ {∞}" but proves only
  that `infty` is a top and that `emb` exists. Here it is proved: `InvLim` is a partial order
  under `leL` and `orderIsoENat : ℕ∞ ≃o InvLim` (`ℕ∞ = WithTop ℕ`, mathlib's `ENat`), with
  `⊤ ↦ infty`, `m ↦ emb m` (`orderIsoENat_top`, `orderIsoENat_coe`); its inverse reads the
  supremum of the levels (`orderIsoENat_symm_apply : … = ⨆ n, val (projL n X)`). The key
  facts are `coherent_min` (`xₙ = min x_k n` for `k ≥ n`) and the classification
  `eq_ofENat` (every coherent sequence is `n ↦ min L n` for `L = ⨆ xₙ`). `Op leL` is
  `IsUpperSet` (`PosetTopology.Op_iff_isUpperSet`).

  FINDINGS. All true and correctly stated. The header's "ω+1, the profinite completion of
  the chain ℕ" is now a theorem (`orderIsoENat`) rather than a remark; as the header says,
  this tower is not the p-adic one (`PadicIntegers`, `ProfiniteInteger` are inverse limits of
  rings under reduction maps; this one is of finite chains under truncation). The
  universal property is stated (as in Rocq) as existence with the right projections;
  uniqueness is `mediate_unique`. Axioms: L1.
-/
import TDLean.Spectral.ChainTower
import TDLean.Spectral.PosetTopology
import Mathlib.Data.ENat.Lattice

namespace TDLean.Spectral.InvLimit

open TDLean.Spectral.ChainTower TDLean.Spectral.PosetTopology

/-! ## 1. coherent sequences -/

/-- ORACLE (definition): spectral-theory/InvLimit.v : Coherent. -/
def Coherent (x : ∀ n, Chain n) : Prop := ∀ n, val (trunc (x (n + 1))) = val (x n)

/-- ORACLE (definition): spectral-theory/InvLimit.v : InvLim. -/
def InvLim : Type := { x : ∀ n, Chain n // Coherent x }

/-- ORACLE (definition): spectral-theory/InvLimit.v : seqof. -/
def seqof (X : InvLim) : ∀ n, Chain n := X.1

/-- ORACLE (definition): spectral-theory/InvLimit.v : projL. -/
def projL (n : ℕ) (X : InvLim) : Chain n := seqof X n

/-- ORACLE: spectral-theory/InvLimit.v : projL_cone. -/
theorem projL_cone (X : InvLim) (n : ℕ) : val (trunc (projL (n + 1) X)) = val (projL n X) :=
  X.2 n

/-! ## 2. order and continuous projections -/

/-- ORACLE (definition): spectral-theory/InvLimit.v : leL. -/
def leL (X Y : InvLim) : Prop := ∀ n, leC (projL n X) (projL n Y)

/-- ORACLE: spectral-theory/InvLimit.v : leL_refl. -/
theorem leL_refl (X : InvLim) : leL X X := fun n => leC_refl n _

/-- ORACLE: spectral-theory/InvLimit.v : leL_trans. -/
theorem leL_trans (X Y Z : InvLim) (h1 : leL X Y) (h2 : leL Y Z) : leL X Z :=
  fun n => leC_trans n _ _ _ (h1 n) (h2 n)

/-- ORACLE (definition): spectral-theory/InvLimit.v : preimL. -/
def preimL {n : ℕ} (V : Chain n → Prop) : InvLim → Prop := fun X => V (projL n X)

/-- ORACLE: spectral-theory/InvLimit.v : projL_continuous. -/
theorem projL_continuous (n : ℕ) (V : Chain n → Prop) (hV : Op leC V) : Op leL (preimL V) :=
  fun _ _ hX hXY => hV _ _ hX (hXY n)

/-! ## 3. universal property -/

/-- ORACLE (definition): spectral-theory/InvLimit.v : mediate. -/
def mediate {Z : Type*} (fam : ∀ n, Z → Chain n)
    (coh : ∀ z n, val (trunc (fam (n + 1) z)) = val (fam n z)) (z : Z) : InvLim :=
  ⟨fun n => fam n z, coh z⟩

/-- ORACLE: spectral-theory/InvLimit.v : mediate_proj. -/
theorem mediate_proj {Z : Type*} (fam : ∀ n, Z → Chain n)
    (coh : ∀ z n, val (trunc (fam (n + 1) z)) = val (fam n z)) (n : ℕ) (z : Z) :
    projL n (mediate fam coh z) = fam n z := rfl

theorem InvLim.ext {X Y : InvLim} (h : ∀ n, val (projL n X) = val (projL n Y)) : X = Y :=
  Subtype.ext (funext fun n => Subtype.ext (h n))

/-- The factorisation is unique. -/
theorem mediate_unique {Z : Type*} (fam : ∀ n, Z → Chain n)
    (coh : ∀ z n, val (trunc (fam (n + 1) z)) = val (fam n z)) (g : Z → InvLim)
    (hg : ∀ n z, projL n (g z) = fam n z) : g = mediate fam coh :=
  funext fun z => InvLim.ext fun n => by rw [hg]; rfl

/-! ## 4. the top point and the embedded naturals -/

/-- ORACLE (definition): spectral-theory/InvLimit.v : inftyseq. -/
def inftyseq (n : ℕ) : Chain n := ⟨n, le_rfl⟩

/-- ORACLE: spectral-theory/InvLimit.v : infty_coherent. -/
theorem infty_coherent : Coherent inftyseq := fun n => by
  simp [trunc, inftyseq, val]

/-- ORACLE (definition): spectral-theory/InvLimit.v : infty. -/
def infty : InvLim := ⟨inftyseq, infty_coherent⟩

/-- ORACLE: spectral-theory/InvLimit.v : infty_top. -/
theorem infty_top (X : InvLim) : leL X infty := fun n => (projL n X).2

/-- ORACLE (definition): spectral-theory/InvLimit.v : embseq. -/
def embseq (m n : ℕ) : Chain n := ⟨min m n, min_le_right _ _⟩

/-- ORACLE: spectral-theory/InvLimit.v : emb_coherent. -/
theorem emb_coherent (m : ℕ) : Coherent (embseq m) := fun n => by
  simp only [trunc, embseq, val]; omega

/-- ORACLE (definition): spectral-theory/InvLimit.v : emb. -/
def emb (m : ℕ) : InvLim := ⟨embseq m, emb_coherent m⟩

/-- ORACLE: spectral-theory/InvLimit.v : emb_proj. -/
theorem emb_proj (m n : ℕ) : projL n (emb m) = embseq m n := rfl

/-- ORACLE: spectral-theory/InvLimit.v : inverse_limit. -/
theorem inverse_limit :
    (∀ X, leL X X)
    ∧ (∀ X Y Z, leL X Y → leL Y Z → leL X Z)
    ∧ (∀ X n, val (trunc (projL (n + 1) X)) = val (projL n X))
    ∧ (∀ n (V : Chain n → Prop), Op leC V → Op leL (preimL V))
    ∧ (∀ (Z : Type) (fam : ∀ n, Z → Chain n)
        (coh : ∀ z n, val (trunc (fam (n + 1) z)) = val (fam n z)) n z,
        projL n (mediate fam coh z) = fam n z)
    ∧ (∀ X, leL X infty)
    ∧ (∀ m n, projL n (emb m) = embseq m n) :=
  ⟨leL_refl, leL_trans, projL_cone, projL_continuous, fun _ fam coh n z => mediate_proj fam coh n z,
    infty_top, emb_proj⟩

/-! ## 5. the limit is `ℕ∞` -/

instance : PartialOrder InvLim where
  le := leL
  le_refl := leL_refl
  le_trans := leL_trans
  le_antisymm X Y h1 h2 := InvLim.ext fun n => le_antisymm (h1 n) (h2 n)

theorem le_iff_leL (X Y : InvLim) : X ≤ Y ↔ leL X Y := Iff.rfl

/-- The level values of a point, in `ℕ∞`. -/
def lev (X : InvLim) (n : ℕ) : ℕ∞ := (val (projL n X) : ℕ∞)

theorem lev_le (X : InvLim) (n : ℕ) : lev X n ≤ n := by
  unfold lev val; exact ENat.coe_le_coe.2 (projL n X).2

theorem lev_succ (X : InvLim) (n : ℕ) : lev X n = min (lev X (n + 1)) n := by
  have h := projL_cone X n
  simp only [trunc, val] at h
  unfold lev val
  rw [← h]; rfl

/-- `xₙ = min x_k n` for every `k ≥ n`. -/
theorem coherent_min (X : InvLim) (n k : ℕ) (hk : n ≤ k) : lev X n = min (lev X k) n := by
  induction k, hk using Nat.le_induction with
  | base => exact (min_eq_left (lev_le X n)).symm
  | succ k hnk ih =>
    have hnk' : (n : ℕ∞) ≤ k := ENat.coe_le_coe.2 hnk
    rw [ih, lev_succ X k]
    exact le_antisymm (le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _))
      (le_min (le_min (min_le_left _ _) ((min_le_right _ _).trans hnk')) (min_le_right _ _))

theorem lev_mono (X : InvLim) : Monotone (lev X) :=
  monotone_nat_of_le_succ fun n => by rw [lev_succ X n]; exact min_le_left _ _

theorem coe_min (m n : ℕ) : ((min m n : ℕ) : ℕ∞) = min (m : ℕ∞) n := by
  rcases le_total m n with h | h
  · rw [min_eq_left h]; exact (min_eq_left (ENat.coe_le_coe.2 h)).symm
  · rw [min_eq_right h]; exact (min_eq_right (ENat.coe_le_coe.2 h)).symm

/-- The point of `InvLim` with levels `min k n`. -/
def ofENat : ℕ∞ → InvLim
  | ⊤ => infty
  | (m : ℕ) => emb m

theorem lev_ofENat (k : ℕ∞) (n : ℕ) : lev (ofENat k) n = min k n := by
  cases k with
  | top => simp [ofENat, lev, projL, seqof, infty, inftyseq, val]
  | coe m => simpa [ofENat, lev, emb_proj, embseq, val] using coe_min m n

theorem eq_iff_lev (X Y : InvLim) : X = Y ↔ ∀ n, lev X n = lev Y n :=
  ⟨fun h _ => h ▸ rfl, fun h => InvLim.ext fun n => by
    have := h n; unfold lev at this; exact ENat.coe_inj.1 this⟩

theorem leL_iff_lev (X Y : InvLim) : leL X Y ↔ ∀ n, lev X n ≤ lev Y n := by
  simp only [leL, leC, lev]
  exact forall_congr' fun n => ENat.coe_le_coe.symm

theorem ofENat_le_iff (a b : ℕ∞) : ofENat a ≤ ofENat b ↔ a ≤ b := by
  rw [le_iff_leL, leL_iff_lev]
  simp only [lev_ofENat]
  refine ⟨fun h => ?_, fun h n => min_le_min_right _ h⟩
  by_contra hab
  push_neg at hab
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hab)
  have h2 : ((m + 1 : ℕ) : ℕ∞) ≤ a := by push_cast; exact Order.add_one_le_of_lt hab
  have h3 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) :=
    (le_min h2 le_rfl).trans ((h (m + 1)).trans (min_le_left _ _))
  exact absurd (ENat.coe_le_coe.1 h3) (Nat.not_succ_le_self m)

/-- Classification: every coherent sequence is `n ↦ min L n` with `L = ⨆ xₙ`. -/
theorem eq_ofENat (X : InvLim) : X = ofENat (⨆ n, lev X n) := by
  rw [eq_iff_lev]
  intro n
  rw [lev_ofENat]
  apply le_antisymm
  · exact le_min (le_iSup (lev X) n) (lev_le X n)
  · rcases (lev_le X n).lt_or_eq with hlt | heq
    · refine (min_le_left _ _).trans (iSup_le fun k => ?_)
      rcases le_total k n with hkn | hnk
      · exact lev_mono X hkn
      · have h := coherent_min X n k hnk
        rcases le_total (lev X k) n with h' | h'
        · rw [show min (lev X k) (n : ℕ∞) = lev X k from min_eq_left h'] at h
          exact h.symm.le
        · rw [show min (lev X k) (n : ℕ∞) = n from min_eq_right h'] at h
          exact absurd h hlt.ne
    · rw [heq]; exact min_le_right _ _

/-- The inverse limit is `ℕ∞ = ω + 1`, as ordered sets. -/
noncomputable def orderIsoENat : ℕ∞ ≃o InvLim :=
  StrictMono.orderIsoOfSurjective ofENat (OrderEmbedding.ofMapLEIff ofENat ofENat_le_iff).strictMono
    fun X => ⟨_, (eq_ofENat X).symm⟩

theorem orderIsoENat_apply (k : ℕ∞) : orderIsoENat k = ofENat k := by
  simp [orderIsoENat]

theorem orderIsoENat_top : orderIsoENat ⊤ = infty := orderIsoENat_apply ⊤

theorem orderIsoENat_coe (m : ℕ) : orderIsoENat m = emb m := orderIsoENat_apply m

theorem orderIsoENat_symm_apply (X : InvLim) : orderIsoENat.symm X = ⨆ n, lev X n := by
  rw [OrderIso.symm_apply_eq, orderIsoENat_apply]
  exact eq_ofENat X

end TDLean.Spectral.InvLimit
