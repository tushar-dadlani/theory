/-
  TDLean.Millennium.GRHp3FineSymG -- **GRH for `E_3`, counting to height 9.4: tiles of the fine models** (choice-free).

  The construction of `GRHp3SymG` on the 1000-piece grid of half-width `1/400` (`Cx.kMid`, `Cx.kEnd`), whose
  quadrature error is about 16 times smaller; every name carries the suffix `F` in place of `G`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.GRHp3FinePolyG
import TDLean.Millennium.GRHp3SymG

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
/-! ## Tiles give `LD` -/

/-- **The model at a centre `1 + ib`**: a checked run of centre values, an error run, a table and an error bound. -/
def LamModelF (N ρ : Q) (K : Nat) (b : Q) (tab : List CQ) (Eb : Q) : Prop :=
  ∃ (ps : List PD) (psE : List (Nat × Int)) (tol : Q), runKF b ps 0 = true ∧ ps.length = 1000 ∧
    runE2F N psE 0 = true ∧ psE.length = 1000 ∧ tabOKF ρ K ps tab tol = true ∧ expOK (ρ * 5) 60 = true ∧
    Q.Le (EmG1F psE ps ρ K + tol) Eb

/-- The check of a tile for `LD e S` in the direction `i^q`. -/
def tileLDF (N ρ b : Q) (tab : List CQ) (Eb : Q) (q : Nat) (u0 : CQ) (r : Q) (e S : Nat) : Bool :=
  htileOKF N b ρ tab Eb (dirQ q) u0 r &&
    decide (Q.Le (invSucc e) (((dirQ q).1 * (tileCF tab u0).1 + -((dirQ q).2 * (tileCF tab u0).2)) + -tileDF tab u0 r Eb)) &&
    decide (Q.Le (qcNrm (tileCF tab u0) + tileDF tab u0 r Eb) (mq S))

/-- **A checked tile gives `LD e S` for `i^q F`** at every point of the tile. -/
theorem tile_LDF {N ρ : Q} {K : Nat} {b : Q} {tab : List CQ} {Eb : Q} (hm : LamModelF N ρ K b tab Eb) {q : Nat}
    {u0 : CQ} {r : Q} {e S : Nat} (hc : tileLDF N ρ b tab Eb q u0 r e S = true) {u : Cx}
    (hu : R.Le (norm (u + -cqc u0)) (R.ofQ r)) (hre : R.Le (R.abs u.re) (R.ofQ (invSucc 3 + invSucc 1))) {w : Cx}
    (hw : Eqv (vB b + u) w) : LD e S (uDir q * FG w) := by
  obtain ⟨ps, psE, tol, hr, hl, hE, hlE, ht, heR, hEb⟩ := hm
  unfold tileLDF at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hh, hlo⟩, hhi⟩ := hc
  obtain ⟨h1, h2, _⟩ := lam_halfF (cP 3) c3S cP3_ct3 hr hl hE hlE ht heR hEb hh hu hre
  have ew : Eqv (uDir q * LamP 3 1 (cP 3) c3S (vG b + u)) (uDir q * FG w) :=
    mul_respects (eqv_refl _) (eqv_trans (eqv_symm (FG_vB b u)) (FG_resp hw))
  refine ⟨R.le_trans (R.ofQ_le hlo) (R.le_trans h1 (R.le_of_eqv ew.1)), ?_⟩
  exact R.le_trans (R.le_of_eqv (norm_respects (eqv_symm ew))) (R.le_trans (norm_uQ_mul q _)
    (R.le_trans (R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_refl _))) h2) (R.ofQ_le hhi)))

/-- **A tile on the right edge `Re z = 1`**: centre `1 + i(a + c)/2`, radius `(c − a)/2`. -/
theorem baseR_LDF {N ρ : Q} {K : Nat} {b : Q} {tab : List CQ} {Eb : Q} (hm : LamModelF N ρ K b tab Eb) {q : Nat}
    {a c : Q} {e S : Nat}
    (hc : tileLDF N ρ b tab Eb q (invSucc 3 + invSucc 1, (a + c) * invSucc 1 + -b) ((c + -a) * invSucc 1) e S = true) :
    ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q * FG ⟨R.ofQ 1, R.ofQ t⟩) := by
  intro t h1 h2
  have hu : R.Le (norm (cq (invSucc 3 + invSucc 1) (t + -b) + -cqc (invSucc 3 + invSucc 1, (a + c) * invSucc 1 + -b)))
      (R.ofQ ((c + -a) * invSucc 1)) := by
    have e : Eqv (cq (invSucc 3 + invSucc 1) (t + -b) + -cqc (invSucc 3 + invSucc 1, (a + c) * invSucc 1 + -b))
        (cq 0 (t + -((a + c) * invSucc 1))) :=
      ⟨RE.eqv [] (e1 := .add (.const (invSucc 3 + invSucc 1)) (.neg (.const (invSucc 3 + invSucc 1))))
        (e2 := .const 0) fun v => by qrcn,
       RE.eqv [] (e1 := .add (.const (t + -b)) (.neg (.const ((a + c) * invSucc 1 + -b))))
        (e2 := .const (t + -((a + c) * invSucc 1))) fun v => by qrcn⟩
    refine R.le_of_eqv_of_le (norm_respects e) (norm_cq_le ?_)
    exact Q.le_of_eqv_of_le (lsym_z0 _) (qmid_abs h1 h2)
  have hre : R.Le (R.abs (cq (invSucc 3 + invSucc 1) (t + -b)).re) (R.ofQ (invSucc 3 + invSucc 1)) :=
    R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (by decide)))
  refine tile_LDF hm hc hu hre ?_
  exact ⟨RE.eqv [] (e1 := .add (.const (invSucc 3)) (.const (invSucc 3 + invSucc 1))) (e2 := .const 1)
      fun v => by qrcn,
    RE.eqv [] (e1 := .add (.const b) (.const (t + -b))) (e2 := .const t) fun v => by qrcn⟩

/-- **A tile on the top edge `Im z = Y`**: centre `(a + c)/2 + iY`, radius `(c − a)/2`, `−½ ≤ a ≤ c ≤ 1`. -/
theorem baseT_LDF {N ρ : Q} {K : Nat} {b : Q} {tab : List CQ} {Eb : Q} (hm : LamModelF N ρ K b tab Eb) {q : Nat}
    {a c Y : Q} {e S : Nat} (ha : Q.Le (-invSucc 1) a) (hc1 : Q.Le c 1)
    (hc : tileLDF N ρ b tab Eb q ((a + c) * invSucc 1 + -invSucc 3, Y + -b) ((c + -a) * invSucc 1) e S = true) :
    ∀ t : Q, Q.Le a t → Q.Le t c → LD e S (uDir q * FG ⟨R.ofQ t, R.ofQ Y⟩) := by
  intro t h1 h2
  have hu : R.Le (norm (cq (t + -invSucc 3) (Y + -b) + -cqc ((a + c) * invSucc 1 + -invSucc 3, Y + -b)))
      (R.ofQ ((c + -a) * invSucc 1)) := by
    have e : Eqv (cq (t + -invSucc 3) (Y + -b) + -cqc ((a + c) * invSucc 1 + -invSucc 3, Y + -b))
        (cq (t + -((a + c) * invSucc 1)) 0) :=
      ⟨RE.eqv [] (e1 := .add (.const (t + -invSucc 3)) (.neg (.const ((a + c) * invSucc 1 + -invSucc 3))))
        (e2 := .const (t + -((a + c) * invSucc 1))) fun v => by qrcn,
       RE.eqv [] (e1 := .add (.const (Y + -b)) (.neg (.const (Y + -b)))) (e2 := .const 0) fun v => by qrcn⟩
    refine R.le_of_eqv_of_le (norm_respects e) (norm_cq_le ?_)
    exact Q.le_of_eqv_of_le (lsym_z1 _) (qmid_abs h1 h2)
  have hre : R.Le (R.abs (cq (t + -invSucc 3) (Y + -b)).re) (R.ofQ (invSucc 3 + invSucc 1)) := by
    show R.Le (R.abs (R.ofQ (t + -invSucc 3))) _
    refine R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le (Q.abs_le_of_bounds ?_ ?_))
    · exact Q.le_trans (Q.add_le_add (Q.le_trans h2 hc1) (Q.le_refl _)) (by decide)
    · exact Q.le_trans (by decide) (Q.add_le_add (Q.le_trans ha h1) (Q.le_refl _))
  refine tile_LDF hm hc hu hre ?_
  exact ⟨RE.eqv [] (e1 := .add (.const (invSucc 3)) (.const (t + -invSucc 3))) (e2 := .const t)
      fun v => by qrcn,
    RE.eqv [] (e1 := .add (.const b) (.const (Y + -b))) (e2 := .const Y) fun v => by qrcn⟩


end TDLean.Millennium.BSD.MCx
