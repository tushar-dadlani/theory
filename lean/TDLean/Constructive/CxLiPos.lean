/-
  TDLean.Constructive.CxLiPos -- **W1042: λ₁, …, λ₁₀₀ > 0, unconditionally** (move 14, L2).

  **`Cx.li_pos_100`**: for `1 ≤ n ≤ 100`, Li's coefficient `λ_n` (`Cx.liL`, defined from the Taylor coefficients of
  `ξ` at `s = 1` through the theta moments, W1031) is at least an explicit positive rational. The proof assembles:
  the 80 kernel-checked chunks of moment pieces (`CxLiDat*`, W1036) into two runs covering `[0, 3]`
  (`Cx.li_chunks`), the moment balls with their tails (`Cx.li_mom_ball`, W1037), a kernel check that the certificate's
  moment balls contain them, and the certificate (`Cx.liCert_ok`, W1041) with its soundness (`Cx.li_cert_sound`, W1040).

  This is a finite, unconditional check of positivity that RH predicts (Li 1997); it says nothing about RH itself,
  which remains open, and nothing new as mathematics (Johansson 2015 certified all `n ≤ 100000`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiTail
import TDLean.Constructive.CxLiCertData
import TDLean.Constructive.CxLiDatH0
import TDLean.Constructive.CxLiDatH1
import TDLean.Constructive.CxLiDatH2
import TDLean.Constructive.CxLiDatH3
import TDLean.Constructive.CxLiDatZ0
import TDLean.Constructive.CxLiDatZ1
import TDLean.Constructive.CxLiDatZ2
import TDLean.Constructive.CxLiDatZ3

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Chunks -/

abbrev LCh := List LP × Nat × List (Int × Int)

def liJoin : List LCh → List LP
  | [] => []
  | (ps, _, _) :: cs => ps ++ liJoin cs

/-- Consecutive checked chunks, each with a table of `100` moments. -/
def liChunksOK (v0 : Q) : List LCh → Nat → Prop
  | [], _ => True
  | (ps, s, st) :: cs, t => s = t ∧ st.length = 100 ∧ liChunkOK v0 ps s st = true ∧ liChunksOK v0 cs (liEnd ps s)

def liChEnd : List LCh → Nat → Nat
  | [], t => t
  | (ps, s, _) :: cs, _ => liChEnd cs (liEnd ps s)

def liChSumC : List LCh → Nat → Int
  | [], _ => 0
  | (_, _, st) :: cs, k => (st.getD k (0, 0)).1 + liChSumC cs k

def liChSumR : List LCh → Nat → Int
  | [], _ => 0
  | (_, _, st) :: cs, k => (st.getD k (0, 0)).2 + liChSumR cs k

theorem li_chunks {v0 : Q} : ∀ (cs : List LCh) (t : Nat), liChunksOK v0 cs t →
    liRun v0 (liJoin cs) t = true ∧ liEnd (liJoin cs) t = liChEnd cs t ∧
      ∀ k, k < 100 → liAccC (liJoin cs) k = liChSumC cs k ∧ liAccR (liJoin cs) k = liChSumR cs k
  | [], _, _ => ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | (ps, s, st) :: cs, t, ⟨hst, hlen, hok, hrest⟩ => by
    subst hst
    obtain ⟨hrun, hacc⟩ := liChunk_get hok
    obtain ⟨r1, r2, r3⟩ := li_chunks cs (liEnd ps s) hrest
    refine ⟨?_, ?_, fun k hk => ?_⟩
    · show liRun v0 (ps ++ liJoin cs) s = true
      rw [liRun_append, hrun, r1]; rfl
    · show liEnd (ps ++ liJoin cs) s = liChEnd cs (liEnd ps s)
      rw [liEnd_append, r2]
    · have a := hacc k (by rw [hlen]; exact hk)
      show liAccC (ps ++ liJoin cs) k = (st.getD k (0, 0)).1 + liChSumC cs k ∧
        liAccR (ps ++ liJoin cs) k = (st.getD k (0, 0)).2 + liChSumR cs k
      rw [liAccC_append, liAccR_append, (r3 k hk).1, (r3 k hk).2]
      have a1 : liAccC ps k = (st.getD k (0, 0)).1 := by rw [← a]
      have a2 : liAccR ps k = (st.getD k (0, 0)).2 := by rw [← a]
      rw [a1, a2]; exact ⟨rfl, rfl⟩

theorem li_mom_ballL {v0 : Q} (hv0 : Q.Le 0 v0) (hv1 : Q.Le v0 (invSucc 1)) (L : List LP)
    (h : liRun v0 L 0 = true) (he : liEnd L 0 = 3 * 4096) (k : Nat) :
    InB (liMom (ofR (R.ofQ v0)) k) (liSc (liAcc L k).1) 0 (liSc (liAcc L k).2 + (liGtQ k + liFarQ k)) := by
  cases L with
  | nil => exact absurd he (by decide)
  | cons p ps => exact li_mom_ball hv0 hv1 p ps h he k

theorem li_re_ball {z : Cx} {c r : Q} (h : InB z c 0 r) : R.Le (R.abs (z.re + -R.ofQ c)) (R.ofQ r) :=
  R.le_trans (abs_re_le (z + -cq c 0)) h

/-! ## The two runs -/

def liChH : List (List LP × Nat × List (Int × Int)) :=
  [(CxLiDatH0_ps0, 0, CxLiDatH0_st0),
   (CxLiDatH0_ps1, 1541, CxLiDatH0_st1),
   (CxLiDatH0_ps2, 2680, CxLiDatH0_st2),
   (CxLiDatH0_ps3, 3579, CxLiDatH0_st3),
   (CxLiDatH0_ps4, 4321, CxLiDatH0_st4),
   (CxLiDatH0_ps5, 4952, CxLiDatH0_st5),
   (CxLiDatH0_ps6, 5500, CxLiDatH0_st6),
   (CxLiDatH0_ps7, 5985, CxLiDatH0_st7),
   (CxLiDatH0_ps8, 6419, CxLiDatH0_st8),
   (CxLiDatH0_ps9, 6812, CxLiDatH0_st9),
   (CxLiDatH1_ps0, 7172, CxLiDatH1_st0),
   (CxLiDatH1_ps1, 7502, CxLiDatH1_st1),
   (CxLiDatH1_ps2, 7808, CxLiDatH1_st2),
   (CxLiDatH1_ps3, 8093, CxLiDatH1_st3),
   (CxLiDatH1_ps4, 8359, CxLiDatH1_st4),
   (CxLiDatH1_ps5, 8609, CxLiDatH1_st5),
   (CxLiDatH1_ps6, 8845, CxLiDatH1_st6),
   (CxLiDatH1_ps7, 9068, CxLiDatH1_st7),
   (CxLiDatH1_ps8, 9280, CxLiDatH1_st8),
   (CxLiDatH1_ps9, 9481, CxLiDatH1_st9),
   (CxLiDatH2_ps0, 9673, CxLiDatH2_st0),
   (CxLiDatH2_ps1, 9856, CxLiDatH2_st1),
   (CxLiDatH2_ps2, 10032, CxLiDatH2_st2),
   (CxLiDatH2_ps3, 10200, CxLiDatH2_st3),
   (CxLiDatH2_ps4, 10362, CxLiDatH2_st4),
   (CxLiDatH2_ps5, 10517, CxLiDatH2_st5),
   (CxLiDatH2_ps6, 10667, CxLiDatH2_st6),
   (CxLiDatH2_ps7, 10812, CxLiDatH2_st7),
   (CxLiDatH2_ps8, 10951, CxLiDatH2_st8),
   (CxLiDatH2_ps9, 11085, CxLiDatH2_st9),
   (CxLiDatH3_ps0, 11215, CxLiDatH3_st0),
   (CxLiDatH3_ps1, 11341, CxLiDatH3_st1),
   (CxLiDatH3_ps2, 11463, CxLiDatH3_st2),
   (CxLiDatH3_ps3, 11582, CxLiDatH3_st3),
   (CxLiDatH3_ps4, 11698, CxLiDatH3_st4),
   (CxLiDatH3_ps5, 11810, CxLiDatH3_st5),
   (CxLiDatH3_ps6, 11919, CxLiDatH3_st6),
   (CxLiDatH3_ps7, 12025, CxLiDatH3_st7),
   (CxLiDatH3_ps8, 12129, CxLiDatH3_st8),
   (CxLiDatH3_ps9, 12229, CxLiDatH3_st9)]

theorem liChH_ok : liChunksOK (invSucc 1) liChH 0 :=
  ⟨rfl, rfl, CxLiDatH0_ok0, ⟨rfl, rfl, CxLiDatH0_ok1, ⟨rfl, rfl, CxLiDatH0_ok2, ⟨rfl, rfl, CxLiDatH0_ok3, ⟨rfl, rfl, CxLiDatH0_ok4, ⟨rfl, rfl, CxLiDatH0_ok5, ⟨rfl, rfl, CxLiDatH0_ok6, ⟨rfl, rfl, CxLiDatH0_ok7, ⟨rfl, rfl, CxLiDatH0_ok8, ⟨rfl, rfl, CxLiDatH0_ok9, ⟨rfl, rfl, CxLiDatH1_ok0, ⟨rfl, rfl, CxLiDatH1_ok1, ⟨rfl, rfl, CxLiDatH1_ok2, ⟨rfl, rfl, CxLiDatH1_ok3, ⟨rfl, rfl, CxLiDatH1_ok4, ⟨rfl, rfl, CxLiDatH1_ok5, ⟨rfl, rfl, CxLiDatH1_ok6, ⟨rfl, rfl, CxLiDatH1_ok7, ⟨rfl, rfl, CxLiDatH1_ok8, ⟨rfl, rfl, CxLiDatH1_ok9, ⟨rfl, rfl, CxLiDatH2_ok0, ⟨rfl, rfl, CxLiDatH2_ok1, ⟨rfl, rfl, CxLiDatH2_ok2, ⟨rfl, rfl, CxLiDatH2_ok3, ⟨rfl, rfl, CxLiDatH2_ok4, ⟨rfl, rfl, CxLiDatH2_ok5, ⟨rfl, rfl, CxLiDatH2_ok6, ⟨rfl, rfl, CxLiDatH2_ok7, ⟨rfl, rfl, CxLiDatH2_ok8, ⟨rfl, rfl, CxLiDatH2_ok9, ⟨rfl, rfl, CxLiDatH3_ok0, ⟨rfl, rfl, CxLiDatH3_ok1, ⟨rfl, rfl, CxLiDatH3_ok2, ⟨rfl, rfl, CxLiDatH3_ok3, ⟨rfl, rfl, CxLiDatH3_ok4, ⟨rfl, rfl, CxLiDatH3_ok5, ⟨rfl, rfl, CxLiDatH3_ok6, ⟨rfl, rfl, CxLiDatH3_ok7, ⟨rfl, rfl, CxLiDatH3_ok8, ⟨rfl, rfl, CxLiDatH3_ok9, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def liChZ : List (List LP × Nat × List (Int × Int)) :=
  [(CxLiDatZ0_ps0, 0, CxLiDatZ0_st0),
   (CxLiDatZ0_ps1, 1541, CxLiDatZ0_st1),
   (CxLiDatZ0_ps2, 2680, CxLiDatZ0_st2),
   (CxLiDatZ0_ps3, 3579, CxLiDatZ0_st3),
   (CxLiDatZ0_ps4, 4321, CxLiDatZ0_st4),
   (CxLiDatZ0_ps5, 4952, CxLiDatZ0_st5),
   (CxLiDatZ0_ps6, 5500, CxLiDatZ0_st6),
   (CxLiDatZ0_ps7, 5985, CxLiDatZ0_st7),
   (CxLiDatZ0_ps8, 6419, CxLiDatZ0_st8),
   (CxLiDatZ0_ps9, 6812, CxLiDatZ0_st9),
   (CxLiDatZ1_ps0, 7172, CxLiDatZ1_st0),
   (CxLiDatZ1_ps1, 7502, CxLiDatZ1_st1),
   (CxLiDatZ1_ps2, 7808, CxLiDatZ1_st2),
   (CxLiDatZ1_ps3, 8093, CxLiDatZ1_st3),
   (CxLiDatZ1_ps4, 8359, CxLiDatZ1_st4),
   (CxLiDatZ1_ps5, 8609, CxLiDatZ1_st5),
   (CxLiDatZ1_ps6, 8845, CxLiDatZ1_st6),
   (CxLiDatZ1_ps7, 9068, CxLiDatZ1_st7),
   (CxLiDatZ1_ps8, 9280, CxLiDatZ1_st8),
   (CxLiDatZ1_ps9, 9481, CxLiDatZ1_st9),
   (CxLiDatZ2_ps0, 9673, CxLiDatZ2_st0),
   (CxLiDatZ2_ps1, 9856, CxLiDatZ2_st1),
   (CxLiDatZ2_ps2, 10032, CxLiDatZ2_st2),
   (CxLiDatZ2_ps3, 10200, CxLiDatZ2_st3),
   (CxLiDatZ2_ps4, 10362, CxLiDatZ2_st4),
   (CxLiDatZ2_ps5, 10517, CxLiDatZ2_st5),
   (CxLiDatZ2_ps6, 10667, CxLiDatZ2_st6),
   (CxLiDatZ2_ps7, 10812, CxLiDatZ2_st7),
   (CxLiDatZ2_ps8, 10951, CxLiDatZ2_st8),
   (CxLiDatZ2_ps9, 11085, CxLiDatZ2_st9),
   (CxLiDatZ3_ps0, 11215, CxLiDatZ3_st0),
   (CxLiDatZ3_ps1, 11341, CxLiDatZ3_st1),
   (CxLiDatZ3_ps2, 11463, CxLiDatZ3_st2),
   (CxLiDatZ3_ps3, 11582, CxLiDatZ3_st3),
   (CxLiDatZ3_ps4, 11698, CxLiDatZ3_st4),
   (CxLiDatZ3_ps5, 11810, CxLiDatZ3_st5),
   (CxLiDatZ3_ps6, 11919, CxLiDatZ3_st6),
   (CxLiDatZ3_ps7, 12025, CxLiDatZ3_st7),
   (CxLiDatZ3_ps8, 12129, CxLiDatZ3_st8),
   (CxLiDatZ3_ps9, 12229, CxLiDatZ3_st9)]

theorem liChZ_ok : liChunksOK (0 : Q) liChZ 0 :=
  ⟨rfl, rfl, CxLiDatZ0_ok0, ⟨rfl, rfl, CxLiDatZ0_ok1, ⟨rfl, rfl, CxLiDatZ0_ok2, ⟨rfl, rfl, CxLiDatZ0_ok3, ⟨rfl, rfl, CxLiDatZ0_ok4, ⟨rfl, rfl, CxLiDatZ0_ok5, ⟨rfl, rfl, CxLiDatZ0_ok6, ⟨rfl, rfl, CxLiDatZ0_ok7, ⟨rfl, rfl, CxLiDatZ0_ok8, ⟨rfl, rfl, CxLiDatZ0_ok9, ⟨rfl, rfl, CxLiDatZ1_ok0, ⟨rfl, rfl, CxLiDatZ1_ok1, ⟨rfl, rfl, CxLiDatZ1_ok2, ⟨rfl, rfl, CxLiDatZ1_ok3, ⟨rfl, rfl, CxLiDatZ1_ok4, ⟨rfl, rfl, CxLiDatZ1_ok5, ⟨rfl, rfl, CxLiDatZ1_ok6, ⟨rfl, rfl, CxLiDatZ1_ok7, ⟨rfl, rfl, CxLiDatZ1_ok8, ⟨rfl, rfl, CxLiDatZ1_ok9, ⟨rfl, rfl, CxLiDatZ2_ok0, ⟨rfl, rfl, CxLiDatZ2_ok1, ⟨rfl, rfl, CxLiDatZ2_ok2, ⟨rfl, rfl, CxLiDatZ2_ok3, ⟨rfl, rfl, CxLiDatZ2_ok4, ⟨rfl, rfl, CxLiDatZ2_ok5, ⟨rfl, rfl, CxLiDatZ2_ok6, ⟨rfl, rfl, CxLiDatZ2_ok7, ⟨rfl, rfl, CxLiDatZ2_ok8, ⟨rfl, rfl, CxLiDatZ2_ok9, ⟨rfl, rfl, CxLiDatZ3_ok0, ⟨rfl, rfl, CxLiDatZ3_ok1, ⟨rfl, rfl, CxLiDatZ3_ok2, ⟨rfl, rfl, CxLiDatZ3_ok3, ⟨rfl, rfl, CxLiDatZ3_ok4, ⟨rfl, rfl, CxLiDatZ3_ok5, ⟨rfl, rfl, CxLiDatZ3_ok6, ⟨rfl, rfl, CxLiDatZ3_ok7, ⟨rfl, rfl, CxLiDatZ3_ok8, ⟨rfl, rfl, CxLiDatZ3_ok9, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem liChH_run : liRun (invSucc 1) (liJoin liChH) 0 = true ∧ liEnd (liJoin liChH) 0 = liChEnd liChH 0 ∧
    ∀ k, k < 100 → liAccC (liJoin liChH) k = liChSumC liChH k ∧ liAccR (liJoin liChH) k = liChSumR liChH k :=
  li_chunks liChH 0 liChH_ok
theorem liChZ_run : liRun (0 : Q) (liJoin liChZ) 0 = true ∧ liEnd (liJoin liChZ) 0 = liChEnd liChZ 0 ∧
    ∀ k, k < 100 → liAccC (liJoin liChZ) k = liChSumC liChZ k ∧ liAccR (liJoin liChZ) k = liChSumR liChZ k :=
  li_chunks liChZ 0 liChZ_ok

/-- The test that the certificate's moment balls contain the certified moments. -/
abbrev liTab (k : Nat) : Bool :=
  decide (Q.Eqv (liSc (liChSumC liChH k)) (liG liCmH k)) &&
  decide (Q.Le (liSc (liChSumR liChH k) + (liGtQ k + liFarQ k)) (liG liCrH k)) &&
  decide (Q.Eqv (liSc (liChSumC liChZ k)) (liG liCm0 k)) &&
  decide (Q.Le (liSc (liChSumR liChZ k) + (liGtQ k + liFarQ k)) (liG liCr0 k))

set_option Elab.async false in
theorem liTab_ok0 : liAllB (fun j => liTab j) 25 = true := by decide +kernel
set_option Elab.async false in
theorem liTab_ok1 : liAllB (fun j => liTab (25 + j)) 25 = true := by decide +kernel
set_option Elab.async false in
theorem liTab_ok2 : liAllB (fun j => liTab (50 + j)) 25 = true := by decide +kernel
set_option Elab.async false in
theorem liTab_ok3 : liAllB (fun j => liTab (75 + j)) 25 = true := by decide +kernel

theorem liTab_all : ∀ k, k < 100 → liTab k = true := by
  intro k hk
  by_cases h0 : k < 25
  · exact liAllB_spec 25 liTab_ok0 k h0
  by_cases h1 : k < 50
  · have := liAllB_spec 25 liTab_ok1 (k - 25) (by omega); rwa [show 25 + (k - 25) = k by omega] at this
  by_cases h2 : k < 75
  · have := liAllB_spec 25 liTab_ok2 (k - 50) (by omega); rwa [show 50 + (k - 50) = k by omega] at this
  · have := liAllB_spec 25 liTab_ok3 (k - 75) (by omega); rwa [show 75 + (k - 75) = k by omega] at this

theorem li_hmom : ∀ k, k < 100 → R.Le (R.abs (liMomH k + -R.ofQ (liG liCmH k))) (R.ofQ (liG liCrH k)) ∧
    R.Le (R.abs (liMom0 k + -R.ofQ (liG liCm0 k))) (R.ofQ (liG liCr0 k)) := by
  intro k hk
  have t := liTab_all k hk
  simp only [liTab, Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨⟨⟨tH1, tH2⟩, tZ1⟩, tZ2⟩ := t
  obtain ⟨rH, eH, aH⟩ := liChH_run
  obtain ⟨rZ, eZ, aZ⟩ := liChZ_run
  have hEndH : liEnd (liJoin liChH) 0 = 3 * 4096 := by rw [eH]; decide +kernel
  have hEndZ : liEnd (liJoin liChZ) 0 = 3 * 4096 := by rw [eZ]; decide +kernel
  have bH := li_mom_ballL (v0 := invSucc 1) (by decide) (Q.le_refl _) _ rH hEndH k
  have bZ := li_mom_ballL (v0 := 0) (Q.le_refl _) (by decide) _ rZ hEndZ k
  rw [show (liAcc (liJoin liChH) k) = (liChSumC liChH k, liChSumR liChH k) by
    show (liAccC (liJoin liChH) k, liAccR (liJoin liChH) k) = _; rw [(aH k hk).1, (aH k hk).2]] at bH
  rw [show (liAcc (liJoin liChZ) k) = (liChSumC liChZ k, liChSumR liChZ k) by
    show (liAccC (liJoin liChZ) k, liAccR (liJoin liChZ) k) = _; rw [(aZ k hk).1, (aZ k hk).2]] at bZ
  exact ⟨li_re_ball (li_InB_mono tH1 (Q.eqv_refl _) tH2 bH), li_re_ball (li_InB_mono tZ1 (Q.eqv_refl _) tZ2 bZ)⟩

/-- The explicit lower bound `ĝ_{n−1} − D_{n−1}` of `λ_n`. -/
abbrev liLowQ (n : Nat) : Q := liG liCgh (n - 1) + -liG liCD (n - 1)

/-- **`λ₁, …, λ₁₀₀ > 0`, unconditionally**: `λ_n ≥ q_n` with an explicit rational `q_n > 0`. -/
theorem li_pos_100 : ∀ n, 1 ≤ n → n ≤ 100 → R.Le (R.ofQ (liLowQ n)) (liL n) ∧ Q.Lt 0 (liLowQ n) := by
  intro n h1 h2
  obtain ⟨hle, hlt⟩ := li_cert_sound liCert_ok li_hmom (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hle
  refine ⟨hle, ?_⟩
  unfold Q.Lt at hlt ⊢
  simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
    Int.zero_mul, Int.natCast_mul] at hlt ⊢
  have := (liG liCgh (n - 1)).den_pos; have := (liG liCD (n - 1)).den_pos
  rw [Int.natCast_one, Int.mul_one, Int.neg_mul, ← Int.sub_eq_add_neg]
  exact Int.sub_pos_of_lt hlt

end Cx

end TDLean.Constructive
