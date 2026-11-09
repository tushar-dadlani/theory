/-
  TDLean.Constructive.CxWindow25 -- **L3: the window `25 ≤ Im s ≤ 26`, `0 ≤ Re s ≤ 1` certified by `Cx.chkW`.**

  One window certificate (`Cx.win25`): the theta-model data of centre 3 (reused from W282/W565–W566), a quadtree over the
  single cell `(0, c₂) ± 17/64` of the `u`-plane that contains the window, and the hole disc of the zero at
  `25.0109 i` (its `HoleCert`). **`Cx.win25_ok : chkW win25 = true`** and **`Cx.win25_rh`**: every zero of `ξ` with
  `0 ≤ Re s ≤ 1`, `25 ≤ Im s ≤ 26` has `Re s = 1/2` (in `w = s/2`: `Re w = 1/4`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWindow
import TDLean.Constructive.CxXiLine3

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false

/-- The quadtree of the window cell, one theorem per node. -/
def qw25_2 : QT := .tile
def qw25_4 : QT := .tile
def qw25_6 : QT := .tile
def qw25_8 : QT := .tile
def qw25_9 : QT := .tile
def qw25_10 : QT := .tile
def qw25_12 : QT := .tile
def qw25_13 : QT := .hole
def qw25_14 : QT := .tile
def qw25_15 : QT := .tile
def qw25_11 : QT := .split qw25_12 qw25_13 qw25_14 qw25_15
def qw25_7 : QT := .split qw25_8 qw25_9 qw25_10 qw25_11
def qw25_16 : QT := .tile
def qw25_17 : QT := .tile
def qw25_5 : QT := .split qw25_6 qw25_7 qw25_16 qw25_17
def qw25_18 : QT := .tile
def qw25_19 : QT := .tile
def qw25_3 : QT := .split qw25_4 qw25_5 qw25_18 qw25_19
def qw25_20 : QT := .tile
def qw25_21 : QT := .tile
def qw25_1 : QT := .split qw25_2 qw25_3 qw25_20 qw25_21
def qw25_26 : QT := .tile
def qw25_27 : QT := .tile
def qw25_29 : QT := .hole
def qw25_30 : QT := .tile
def qw25_31 : QT := .tile
def qw25_32 : QT := .tile
def qw25_28 : QT := .split qw25_29 qw25_30 qw25_31 qw25_32
def qw25_33 : QT := .tile
def qw25_25 : QT := .split qw25_26 qw25_27 qw25_28 qw25_33
def qw25_34 : QT := .tile
def qw25_35 : QT := .tile
def qw25_36 : QT := .tile
def qw25_24 : QT := .split qw25_25 qw25_34 qw25_35 qw25_36
def qw25_37 : QT := .tile
def qw25_38 : QT := .tile
def qw25_39 : QT := .tile
def qw25_23 : QT := .split qw25_24 qw25_37 qw25_38 qw25_39
def qw25_40 : QT := .tile
def qw25_41 : QT := .tile
def qw25_42 : QT := .tile
def qw25_22 : QT := .split qw25_23 qw25_40 qw25_41 qw25_42
def qw25_43 : QT := .tile
def qw25_44 : QT := .tile
def qw25_0 : QT := .split qw25_1 qw25_22 qw25_43 qw25_44

theorem qw25_2_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw25_2 = true := by decide +kernel

theorem qw25_4_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw25_4 = true := by decide +kernel

theorem qw25_6_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_6 = true := by decide +kernel

theorem qw25_8_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_8 = true := by decide +kernel

theorem qw25_9_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_9 = true := by decide +kernel

theorem qw25_10_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_10 = true := by decide +kernel

theorem qw25_12_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_12 = true := by decide +kernel

theorem qw25_13_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_13 = true := by decide +kernel

theorem qw25_14_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_14 = true := by decide +kernel

theorem qw25_15_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_15 = true := by decide +kernel

theorem qw25_11_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_11 = true := by
  show (chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_12 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_13 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_14 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_15) = true
  rw [qw25_12_ok, qw25_13_ok, qw25_14_ok, qw25_15_ok]; rfl

theorem qw25_7_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_7 = true := by
  show (chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_8 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_9 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_10 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_11) = true
  rw [qw25_8_ok, qw25_9_ok, qw25_10_ok, qw25_11_ok]; rfl

theorem qw25_16_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_16 = true := by decide +kernel

theorem qw25_17_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_17 = true := by decide +kernel

theorem qw25_5_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw25_5 = true := by
  show (chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_6 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_7 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_16 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_17) = true
  rw [qw25_6_ok, qw25_7_ok, qw25_16_ok, qw25_17_ok]; rfl

theorem qw25_18_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw25_18 = true := by decide +kernel

theorem qw25_19_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw25_19 = true := by decide +kernel

theorem qw25_3_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw25_3 = true := by
  show (chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_4 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_5 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_18 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_19) = true
  rw [qw25_4_ok, qw25_5_ok, qw25_18_ok, qw25_19_ok]; rfl

theorem qw25_20_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false true) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw25_20 = true := by decide +kernel

theorem qw25_21_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true true) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw25_21 = true := by decide +kernel

theorem qw25_1_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) qw25_1 = true := by
  show (chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_2 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_3 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_20 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_21) = true
  rw [qw25_2_ok, qw25_3_ok, qw25_20_ok, qw25_21_ok]; rfl

theorem qw25_26_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_26 = true := by decide +kernel

theorem qw25_27_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_27 = true := by decide +kernel

theorem qw25_29_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_29 = true := by decide +kernel

theorem qw25_30_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_30 = true := by decide +kernel

theorem qw25_31_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_31 = true := by decide +kernel

theorem qw25_32_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_32 = true := by decide +kernel

theorem qw25_28_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_28 = true := by
  show (chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_29 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_30 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_31 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_32) = true
  rw [qw25_29_ok, qw25_30_ok, qw25_31_ok, qw25_32_ok]; rfl

theorem qw25_33_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_33 = true := by decide +kernel

theorem qw25_25_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_25 = true := by
  show (chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_26 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_27 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_28 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_33) = true
  rw [qw25_26_ok, qw25_27_ok, qw25_28_ok, qw25_33_ok]; rfl

theorem qw25_34_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_34 = true := by decide +kernel

theorem qw25_35_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_35 = true := by decide +kernel

theorem qw25_36_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw25_36 = true := by decide +kernel

theorem qw25_24_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw25_24 = true := by
  show (chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_25 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_34 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_35 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_36) = true
  rw [qw25_25_ok, qw25_34_ok, qw25_35_ok, qw25_36_ok]; rfl

theorem qw25_37_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw25_37 = true := by decide +kernel

theorem qw25_38_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw25_38 = true := by decide +kernel

theorem qw25_39_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw25_39 = true := by decide +kernel

theorem qw25_23_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw25_23 = true := by
  show (chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_24 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_37 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_38 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_39) = true
  rw [qw25_24_ok, qw25_37_ok, qw25_38_ok, qw25_39_ok]; rfl

theorem qw25_40_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw25_40 = true := by decide +kernel

theorem qw25_41_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false true) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw25_41 = true := by decide +kernel

theorem qw25_42_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true true) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw25_42 = true := by decide +kernel

theorem qw25_22_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) qw25_22 = true := by
  show (chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_23 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_40 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_41 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_42) = true
  rw [qw25_23_ok, qw25_40_ok, qw25_41_ok, qw25_42_ok]; rfl

theorem qw25_43_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false true) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) qw25_43 = true := by decide +kernel

theorem qw25_44_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (subC (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true true) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) qw25_44 = true := by decide +kernel

theorem qw25_0_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 (((0 : Q), (⟨1, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) qw25_0 = true := by
  show (chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_1 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_22 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_43 && chkQT bC3 tabC3 EbC3 uzC3 hRC3 _ _ qw25_44) = true
  rw [qw25_1_ok, qw25_22_ok, qw25_43_ok, qw25_44_ok]; rfl


def qtW25 : QT := qw25_0

theorem qtW25_ok : chkQT bC3 tabC3 EbC3 uzC3 hRC3 ((0 : Q), (⟨1, 8, by decide⟩ : Q)) (⟨17, 64, by decide⟩ : Q) qtW25 = true := qw25_0_ok

/-- **The certificate of the window.** -/
def win25 : WinData where
  b := bC3
  ps := datP3
  tab := tabC3
  tol := tolC
  Eb := EbC3
  uz := uzC3
  hR := hRC3
  y := (⟨25, 2, by decide⟩ : Q)
  c2 := (⟨1, 8, by decide⟩ : Q)
  a := (⟨17, 64, by decide⟩ : Q)
  T := qtW25

theorem win25_ok : chkW win25 = true :=
  chkW_of (d := win25) datP3_ok datP3_len tabC3_ok eRm_ok EbC3_ok ctrC3_ok qtW25_ok
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **The window `25 ≤ Im s ≤ 26`**: every zero of `ξ` with `0 ≤ Re w ≤ 1/2`, `25/2 ≤ Im w ≤ 25/2 + 1/2` has `Re w = 1/4`. -/
theorem win25_rh {w : Cx} (hw : InWin win25.y w) (hz : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) :=
  chkW_sound win25_ok (fun w' hw' hz' => hole3_line hw' hz') hw hz

end Cx

end TDLean.Constructive
