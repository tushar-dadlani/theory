/-
  TDLean.Constructive.CxWindow14 -- **L3: the window `14 ≤ Im s ≤ 15`, `0 ≤ Re s ≤ 1` certified by `Cx.chkW`.**

  One window certificate (`Cx.win14`): the theta-model data of centre 1 (reused from W282/W565–W566), a quadtree over the
  single cell `(0, c₂) ± 17/64` of the `u`-plane that contains the window, and the hole disc of the zero at
  `14.1347 i` (its `HoleCert`). **`Cx.win14_ok : chkW win14 = true`** and **`Cx.win14_rh`**: every zero of `ξ` with
  `0 ≤ Re s ≤ 1`, `14 ≤ Im s ≤ 15` has `Re s = 1/2` (in `w = s/2`: `Re w = 1/4`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWindow
import TDLean.Constructive.CxXiLine

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false

/-- The quadtree of the window cell, one theorem per node. -/
def qw14_2 : QT := .tile
def qw14_4 : QT := .tile
def qw14_6 : QT := .tile
def qw14_7 : QT := .tile
def qw14_8 : QT := .tile
def qw14_9 : QT := .tile
def qw14_5 : QT := .split qw14_6 qw14_7 qw14_8 qw14_9
def qw14_10 : QT := .tile
def qw14_12 : QT := .tile
def qw14_14 : QT := .tile
def qw14_16 : QT := .tile
def qw14_17 : QT := .tile
def qw14_18 : QT := .tile
def qw14_20 : QT := .tile
def qw14_21 : QT := .hole
def qw14_22 : QT := .hole
def qw14_23 : QT := .hole
def qw14_19 : QT := .split qw14_20 qw14_21 qw14_22 qw14_23
def qw14_15 : QT := .split qw14_16 qw14_17 qw14_18 qw14_19
def qw14_24 : QT := .tile
def qw14_26 : QT := .tile
def qw14_28 : QT := .hole
def qw14_29 : QT := .hole
def qw14_30 : QT := .tile
def qw14_31 : QT := .hole
def qw14_27 : QT := .split qw14_28 qw14_29 qw14_30 qw14_31
def qw14_32 : QT := .tile
def qw14_33 : QT := .tile
def qw14_25 : QT := .split qw14_26 qw14_27 qw14_32 qw14_33
def qw14_13 : QT := .split qw14_14 qw14_15 qw14_24 qw14_25
def qw14_34 : QT := .tile
def qw14_35 : QT := .tile
def qw14_11 : QT := .split qw14_12 qw14_13 qw14_34 qw14_35
def qw14_3 : QT := .split qw14_4 qw14_5 qw14_10 qw14_11
def qw14_36 : QT := .tile
def qw14_37 : QT := .tile
def qw14_1 : QT := .split qw14_2 qw14_3 qw14_36 qw14_37
def qw14_41 : QT := .tile
def qw14_42 : QT := .tile
def qw14_43 : QT := .tile
def qw14_44 : QT := .tile
def qw14_40 : QT := .split qw14_41 qw14_42 qw14_43 qw14_44
def qw14_45 : QT := .tile
def qw14_49 : QT := .tile
def qw14_50 : QT := .tile
def qw14_52 : QT := .hole
def qw14_53 : QT := .tile
def qw14_54 : QT := .hole
def qw14_55 : QT := .hole
def qw14_51 : QT := .split qw14_52 qw14_53 qw14_54 qw14_55
def qw14_56 : QT := .tile
def qw14_48 : QT := .split qw14_49 qw14_50 qw14_51 qw14_56
def qw14_57 : QT := .tile
def qw14_60 : QT := .hole
def qw14_61 : QT := .hole
def qw14_62 : QT := .hole
def qw14_63 : QT := .tile
def qw14_59 : QT := .split qw14_60 qw14_61 qw14_62 qw14_63
def qw14_64 : QT := .tile
def qw14_65 : QT := .tile
def qw14_66 : QT := .tile
def qw14_58 : QT := .split qw14_59 qw14_64 qw14_65 qw14_66
def qw14_67 : QT := .tile
def qw14_47 : QT := .split qw14_48 qw14_57 qw14_58 qw14_67
def qw14_68 : QT := .tile
def qw14_69 : QT := .tile
def qw14_70 : QT := .tile
def qw14_46 : QT := .split qw14_47 qw14_68 qw14_69 qw14_70
def qw14_71 : QT := .tile
def qw14_39 : QT := .split qw14_40 qw14_45 qw14_46 qw14_71
def qw14_72 : QT := .tile
def qw14_73 : QT := .tile
def qw14_74 : QT := .tile
def qw14_38 : QT := .split qw14_39 qw14_72 qw14_73 qw14_74
def qw14_75 : QT := .tile
def qw14_76 : QT := .tile
def qw14_0 : QT := .split qw14_1 qw14_38 qw14_75 qw14_76

theorem qw14_2_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw14_2 = true := by decide +kernel

theorem qw14_4_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw14_4 = true := by decide +kernel

theorem qw14_6_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_6 = true := by decide +kernel

theorem qw14_7_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_7 = true := by decide +kernel

theorem qw14_8_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_8 = true := by decide +kernel

theorem qw14_9_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_9 = true := by decide +kernel

theorem qw14_5_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw14_5 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_6 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_7 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_8 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_9) = true
  rw [qw14_6_ok, qw14_7_ok, qw14_8_ok, qw14_9_ok]; rfl

theorem qw14_10_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw14_10 = true := by decide +kernel

theorem qw14_12_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_12 = true := by decide +kernel

theorem qw14_14_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_14 = true := by decide +kernel

theorem qw14_16_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_16 = true := by decide +kernel

theorem qw14_17_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_17 = true := by decide +kernel

theorem qw14_18_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_18 = true := by decide +kernel

theorem qw14_20_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_20 = true := by decide +kernel

theorem qw14_21_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_21 = true := by decide +kernel

theorem qw14_22_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_22 = true := by decide +kernel

theorem qw14_23_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_23 = true := by decide +kernel

theorem qw14_19_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_19 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_20 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_21 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_22 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_23) = true
  rw [qw14_20_ok, qw14_21_ok, qw14_22_ok, qw14_23_ok]; rfl

theorem qw14_15_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_15 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_16 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_17 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_18 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_19) = true
  rw [qw14_16_ok, qw14_17_ok, qw14_18_ok, qw14_19_ok]; rfl

theorem qw14_24_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_24 = true := by decide +kernel

theorem qw14_26_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_26 = true := by decide +kernel

theorem qw14_28_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_28 = true := by decide +kernel

theorem qw14_29_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_29 = true := by decide +kernel

theorem qw14_30_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_30 = true := by decide +kernel

theorem qw14_31_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_31 = true := by decide +kernel

theorem qw14_27_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_27 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_28 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_29 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_30 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_31) = true
  rw [qw14_28_ok, qw14_29_ok, qw14_30_ok, qw14_31_ok]; rfl

theorem qw14_32_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_32 = true := by decide +kernel

theorem qw14_33_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_33 = true := by decide +kernel

theorem qw14_25_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_25 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_26 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_27 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_32 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_33) = true
  rw [qw14_26_ok, qw14_27_ok, qw14_32_ok, qw14_33_ok]; rfl

theorem qw14_13_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_13 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_14 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_15 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_24 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_25) = true
  rw [qw14_14_ok, qw14_15_ok, qw14_24_ok, qw14_25_ok]; rfl

theorem qw14_34_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_34 = true := by decide +kernel

theorem qw14_35_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_35 = true := by decide +kernel

theorem qw14_11_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw14_11 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_12 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_13 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_34 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_35) = true
  rw [qw14_12_ok, qw14_13_ok, qw14_34_ok, qw14_35_ok]; rfl

theorem qw14_3_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw14_3 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_4 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_5 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_10 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_11) = true
  rw [qw14_4_ok, qw14_5_ok, qw14_10_ok, qw14_11_ok]; rfl

theorem qw14_36_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false true) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw14_36 = true := by decide +kernel

theorem qw14_37_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true true) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw14_37 = true := by decide +kernel

theorem qw14_1_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) qw14_1 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_2 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_3 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_36 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_37) = true
  rw [qw14_2_ok, qw14_3_ok, qw14_36_ok, qw14_37_ok]; rfl

theorem qw14_41_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_41 = true := by decide +kernel

theorem qw14_42_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_42 = true := by decide +kernel

theorem qw14_43_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_43 = true := by decide +kernel

theorem qw14_44_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_44 = true := by decide +kernel

theorem qw14_40_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw14_40 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_41 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_42 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_43 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_44) = true
  rw [qw14_41_ok, qw14_42_ok, qw14_43_ok, qw14_44_ok]; rfl

theorem qw14_45_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true false) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw14_45 = true := by decide +kernel

theorem qw14_49_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_49 = true := by decide +kernel

theorem qw14_50_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_50 = true := by decide +kernel

theorem qw14_52_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_52 = true := by decide +kernel

theorem qw14_53_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_53 = true := by decide +kernel

theorem qw14_54_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_54 = true := by decide +kernel

theorem qw14_55_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_55 = true := by decide +kernel

theorem qw14_51_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_51 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_52 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_53 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_54 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_55) = true
  rw [qw14_52_ok, qw14_53_ok, qw14_54_ok, qw14_55_ok]; rfl

theorem qw14_56_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_56 = true := by decide +kernel

theorem qw14_48_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_48 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_49 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_50 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_51 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_56) = true
  rw [qw14_49_ok, qw14_50_ok, qw14_51_ok, qw14_56_ok]; rfl

theorem qw14_57_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_57 = true := by decide +kernel

theorem qw14_60_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_60 = true := by decide +kernel

theorem qw14_61_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_61 = true := by decide +kernel

theorem qw14_62_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_62 = true := by decide +kernel

theorem qw14_63_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_63 = true := by decide +kernel

theorem qw14_59_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_59 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_60 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_61 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_62 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_63) = true
  rw [qw14_60_ok, qw14_61_ok, qw14_62_ok, qw14_63_ok]; rfl

theorem qw14_64_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_64 = true := by decide +kernel

theorem qw14_65_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_65 = true := by decide +kernel

theorem qw14_66_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_66 = true := by decide +kernel

theorem qw14_58_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) false true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_58 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_59 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_64 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_65 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_66) = true
  rw [qw14_59_ok, qw14_64_ok, qw14_65_ok, qw14_66_ok]; rfl

theorem qw14_67_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) true true) (((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_67 = true := by decide +kernel

theorem qw14_47_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_47 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_48 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_57 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_58 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_67) = true
  rw [qw14_48_ok, qw14_57_ok, qw14_58_ok, qw14_67_ok]; rfl

theorem qw14_68_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true false) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_68 = true := by decide +kernel

theorem qw14_69_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) false true) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_69 = true := by decide +kernel

theorem qw14_70_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) true true) ((((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) * invSucc 1) qw14_70 = true := by decide +kernel

theorem qw14_46_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) false true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw14_46 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_47 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_68 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_69 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_70) = true
  rw [qw14_47_ok, qw14_68_ok, qw14_69_ok, qw14_70_ok]; rfl

theorem qw14_71_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) true true) (((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) * invSucc 1) qw14_71 = true := by decide +kernel

theorem qw14_39_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw14_39 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_40 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_45 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_46 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_71) = true
  rw [qw14_40_ok, qw14_45_ok, qw14_46_ok, qw14_71_ok]; rfl

theorem qw14_72_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true false) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw14_72 = true := by decide +kernel

theorem qw14_73_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) false true) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw14_73 = true := by decide +kernel

theorem qw14_74_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) true true) ((((⟨17, 64, by decide⟩ : Q)) * invSucc 1) * invSucc 1) qw14_74 = true := by decide +kernel

theorem qw14_38_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true false) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) qw14_38 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_39 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_72 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_73 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_74) = true
  rw [qw14_39_ok, qw14_72_ok, qw14_73_ok, qw14_74_ok]; rfl

theorem qw14_75_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) false true) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) qw14_75 = true := by decide +kernel

theorem qw14_76_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (subC (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) true true) (((⟨17, 64, by decide⟩ : Q)) * invSucc 1) qw14_76 = true := by decide +kernel

theorem qw14_0_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 (((0 : Q), (⟨13, 8, by decide⟩ : Q))) ((⟨17, 64, by decide⟩ : Q)) qw14_0 = true := by
  show (chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_1 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_38 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_75 && chkQT bC1 tabC1 EbC uzC1 hRC1 _ _ qw14_76) = true
  rw [qw14_1_ok, qw14_38_ok, qw14_75_ok, qw14_76_ok]; rfl


def qtW14 : QT := qw14_0

theorem qtW14_ok : chkQT bC1 tabC1 EbC uzC1 hRC1 ((0 : Q), (⟨13, 8, by decide⟩ : Q)) (⟨17, 64, by decide⟩ : Q) qtW14 = true := qw14_0_ok

/-- **The certificate of the window.** -/
def win14 : WinData where
  b := bC1
  ps := datP1
  tab := tabC1
  tol := tolC
  Eb := EbC
  uz := uzC1
  hR := hRC1
  y := (7 : Q)
  c2 := (⟨13, 8, by decide⟩ : Q)
  a := (⟨17, 64, by decide⟩ : Q)
  T := qtW14

theorem win14_ok : chkW win14 = true :=
  chkW_of (d := win14) datP1_ok datP1_len tabC1_ok eRm_ok EbC1_ok ctrC1_ok qtW14_ok
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **The window `14 ≤ Im s ≤ 15`**: every zero of `ξ` with `0 ≤ Re w ≤ 1/2`, `7 ≤ Im w ≤ 7 + 1/2` has `Re w = 1/4`. -/
theorem win14_rh {w : Cx} (hw : InWin win14.y w) (hz : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) :=
  chkW_sound win14_ok (fun w' hw' hz' => hole_line hw' hz') hw hz

end Cx

end TDLean.Constructive
