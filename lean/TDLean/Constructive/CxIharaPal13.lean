/-
  TDLean.Constructive.CxIharaPal13 -- **`1/Z` for the Paley graph `P₁₃`, certified from walk counts** (Move 9; W852).

  The trace recursion `H_{m+1} = B·H_m + c_{m+1}I` for the 78 × 78 non-backtracking matrix is run in 13 kernel calls of
  six steps each (`pal_seg*`), between the literal checkpoints `palL6, …, palL72` of `CxIharaPal13D`, ending at `0`.
  **`pal_zeta`**: the Newton identities `Σ_{k<m} c_k N_{m−k} + m c_m = 0` for all `m ≥ 1`, i.e. `palP = 1/Z_{P₁₃}`.
  Each call peaks near 5.3 GB.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIharaPal13D

set_option Elab.async false

namespace TDLean.Constructive

namespace Cx

def palZ : List (List Int) := (List.range 78).map fun _ => (List.range 78).map fun _ => (0 : Int)

theorem tz_step {S : List (List Nat)} {c : List Int} {m f : Nat} {L L' : List (List Int)} (hm : tzH S c m = L)
    (h : tzSeg S c f m L L' = true) :
    (∀ k, m < k → k ≤ m + f → tzTr S.length (tzH S c k) = ((S.length - k : Nat) : Int) * tzGet 0 c k) ∧
      tzH S c (m + f) = L' := by
  rw [← hm] at h; exact tzSeg_sound S c L' f m h

theorem pal_seg0 : tzSeg palS palP 6 0 (tzH palS palP 0) palL6 = true := by decide +kernel

theorem pal_seg1 : tzSeg palS palP 6 6 (palL6) palL12 = true := by decide +kernel

theorem pal_seg2 : tzSeg palS palP 6 12 (palL12) palL18 = true := by decide +kernel

theorem pal_seg3 : tzSeg palS palP 6 18 (palL18) palL24 = true := by decide +kernel

theorem pal_seg4 : tzSeg palS palP 6 24 (palL24) palL30 = true := by decide +kernel

theorem pal_seg5 : tzSeg palS palP 6 30 (palL30) palL36 = true := by decide +kernel

theorem pal_seg6 : tzSeg palS palP 6 36 (palL36) palL42 = true := by decide +kernel

theorem pal_seg7 : tzSeg palS palP 6 42 (palL42) palL48 = true := by decide +kernel

theorem pal_seg8 : tzSeg palS palP 6 48 (palL48) palL54 = true := by decide +kernel

theorem pal_seg9 : tzSeg palS palP 6 54 (palL54) palL60 = true := by decide +kernel

theorem pal_seg10 : tzSeg palS palP 6 60 (palL60) palL66 = true := by decide +kernel

theorem pal_seg11 : tzSeg palS palP 6 66 (palL66) palL72 = true := by decide +kernel

theorem pal_seg12 : tzSeg palS palP 6 72 (palL72) palZ = true := by decide +kernel

theorem pal_len : palS.length = 78 := by decide +kernel

theorem pal_run : (∀ k, 0 < k → k ≤ 0 + palS.length →
      tzTr palS.length (tzH palS palP k) = ((palS.length - k : Nat) : Int) * tzGet 0 palP k) ∧
    tzAllZero (tzH palS palP (0 + palS.length)) = true := by
  have r0 := tz_step (rfl : tzH palS palP 0 = tzH palS palP 0) pal_seg0
  have r1 := tz_step r0.2 pal_seg1
  have r2 := tz_step r1.2 pal_seg2
  have r3 := tz_step r2.2 pal_seg3
  have r4 := tz_step r3.2 pal_seg4
  have r5 := tz_step r4.2 pal_seg5
  have r6 := tz_step r5.2 pal_seg6
  have r7 := tz_step r6.2 pal_seg7
  have r8 := tz_step r7.2 pal_seg8
  have r9 := tz_step r8.2 pal_seg9
  have r10 := tz_step r9.2 pal_seg10
  have r11 := tz_step r10.2 pal_seg11
  have r12 := tz_step r11.2 pal_seg12
  have t := r0.1
  have t := tzRun_glue (a := 6) (b := 6) t r1.1
  have t := tzRun_glue (a := 12) (b := 6) t r2.1
  have t := tzRun_glue (a := 18) (b := 6) t r3.1
  have t := tzRun_glue (a := 24) (b := 6) t r4.1
  have t := tzRun_glue (a := 30) (b := 6) t r5.1
  have t := tzRun_glue (a := 36) (b := 6) t r6.1
  have t := tzRun_glue (a := 42) (b := 6) t r7.1
  have t := tzRun_glue (a := 48) (b := 6) t r8.1
  have t := tzRun_glue (a := 54) (b := 6) t r9.1
  have t := tzRun_glue (a := 60) (b := 6) t r10.1
  have t := tzRun_glue (a := 66) (b := 6) t r11.1
  have t := tzRun_glue (a := 72) (b := 6) t r12.1
  have e : 0 + palS.length = 0 + 6 + 6 + 6 + 6 + 6 + 6 + 6 + 6 + 6 + 6 + 6 + 6 + 6 := by rw [pal_len]
  refine ⟨fun k hk hk2 => t k hk (by rw [e] at hk2; exact hk2), ?_⟩
  rw [e, r12.2]; decide +kernel

theorem pal_len_le : palP.length ≤ palS.length + 1 := by decide +kernel

/-- **`palP = 1/Z_{P₁₃}`**: Newton identities for all `m ≥ 1`, with `N_m = tr(Bᵐ)` for `B = gNB gPal13`. -/
theorem pal_zeta (m : Nat) (hm : 1 ≤ m) :
    tzS (fun k => tzGet 0 palP k * tzN (gNB gPal13) (m - k)) m + (m : Int) * tzGet 0 palP m = 0 := by
  rw [pal_S]; exact tz_newton_of pal_len_le pal_run m hm

end Cx

end TDLean.Constructive
