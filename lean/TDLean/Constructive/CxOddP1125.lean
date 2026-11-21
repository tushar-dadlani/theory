/-
  TDLean.Constructive.CxOddP1125 -- **W1146: the certificate data for the rung `a = 11/25`** (move 16, H2 option A).

  Certificate for the mean-zero class (checker `Cx.fkChkIZ`, W1144: generation 4 with the prime cosine of `n = 2` and the free atom `c₀·(−sin(2au)/u)`): support `a = 11/25`,
  `K = 639` Weierstrass terms (`K₀ = 10` per interval), 4 exponential atoms (`Cx.z1125X`) and 70 oscillatory pairs
  (`Cx.z1125Y`), all with denominators `2^40`, margin `ε = 1/10000`, cover of `[0, 340]` in 451 blocks / 5760 intervals.
  Parameters `Cx.z1125D`, `Cx.z1125G`, `Cx.z1125F`; blocks in `Cx.CxOddP1125B1`…, assembly in `Cx.CxOddP1125Fin`. Generator:
  `/home/dev/pureport/port308/weil/m16/h2/` (`lp_odd6h.py`; `z/mkcert_fz.py`, `z/gen_fz.py` with the exact mirror `z/mirror_fz.py`, `z/mkrungZ.py`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddCut

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

abbrev z1125a : Q := (⟨11, 25, by decide⟩ : Q)
abbrev z1125lpi : Q := ⟨114473, 100000, by decide⟩

def z1125X : List WbX :=
  [⟨(⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 1, (⟨-28867584, 1099511627776, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 2, (⟨11747111936, 1099511627776, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-70368744177664, 1099511627776, by decide⟩ : Q), 1, 64, (⟨224426963954688, 1099511627776, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-281474976710656, 1099511627776, by decide⟩ : Q), 1, 256, (⟨-690625575835648, 1099511627776, by decide⟩ : Q), by decide, by decide⟩]

def z1125Y : List WbY :=
  [⟨(⟨2199023255552, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 2, (⟨504832, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨3298534883328, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 3, (⟨-246784, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨4398046511104, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 4, (⟨-15360, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨5497558138880, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 5, (⟨-51200, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨6597069766656, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 6, (⟨-69632, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7696581394432, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 7, (⟨-43008, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨8796093022208, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 8, (⟨-47104, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨9895604649984, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 9, (⟨-209920, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨10995116277760, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 10, (⟨416768, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨12094627905536, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 11, (⟨442368, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨13194139533312, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 12, (⟨66721792, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14293651161088, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 13, (⟨10107898880, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨18691697672192, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 17, (⟨105798656, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨1099511627776, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 1, (⟨-6493184, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨2199023255552, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 2, (⟨-13426688, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨3298534883328, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 3, (⟨5294080, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨4398046511104, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 4, (⟨269312, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨5497558138880, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 5, (⟨1762304, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨6597069766656, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 6, (⟨1156096, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7696581394432, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 7, (⟨1682432, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨8796093022208, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 8, (⟨700416, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨9895604649984, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 9, (⟨4318208, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨10995116277760, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 10, (⟨-9978880, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨12094627905536, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 11, (⟨-8498176, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨13194139533312, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 12, (⟨289399808, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14293651161088, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 13, (⟨46623336448, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨15393162788864, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 14, (⟨6238291718144, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨16492674416640, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 15, (⟨942274749440, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨19791209299968, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 18, (⟨952465408, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨20890720927744, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 19, (⟨-2007616512, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨21990232555520, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 20, (⟨-70704939008, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨26388279066624, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 24, (⟨-48657580032, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨1099511627776, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 1, (⟨517079040, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨2199023255552, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 2, (⟨438029312, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨3298534883328, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 3, (⟨-261193728, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨4398046511104, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 4, (⟨70182912, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨5497558138880, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 5, (⟨-83298304, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨6597069766656, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 6, (⟨23078912, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7696581394432, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 7, (⟨-81169408, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨8796093022208, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 8, (⟨60381184, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨9895604649984, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 9, (⟨-230239232, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨10995116277760, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 10, (⟨382678016, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨12094627905536, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 11, (⟨170165248, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨13194139533312, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 12, (⟨13736285184, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14293651161088, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 13, (⟨754561996800, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨15393162788864, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 14, (⟨-6769144442880, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨17592186044416, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 16, (⟨132151683072, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨19791209299968, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 18, (⟨-8344527872, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨20890720927744, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 19, (⟨16612243456, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨21990232555520, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 20, (⟨-1381903360, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨24189255811072, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 22, (⟨6041793903616, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨25288767438848, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 23, (⟨-1493588692992, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨1099511627776, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 2, (⟨-64173313024, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨2199023255552, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 2, (⟨-50337178624, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨10995116277760, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 10, (⟨-41508686848, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨12094627905536, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 11, (⟨-64168872960, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨13194139533312, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 12, (⟨26039704576, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14293651161088, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 13, (⟨702515393536, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨15393162788864, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 14, (⟨-1018113119232, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨17592186044416, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 16, (⟨80182696960, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨19791209299968, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 18, (⟨-7224901632, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨23089744183296, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 21, (⟨-1925157779456, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨26388279066624, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 24, (⟨4197964772352, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨3298534883328, 1099511627776, by decide⟩ : Q), (⟨-4398046511104, 1099511627776, by decide⟩ : Q), 1, 4, (⟨-796713496576, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨4398046511104, 1099511627776, by decide⟩ : Q), (⟨-4398046511104, 1099511627776, by decide⟩ : Q), 1, 4, (⟨-271372257280, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨5497558138880, 1099511627776, by decide⟩ : Q), (⟨-4398046511104, 1099511627776, by decide⟩ : Q), 1, 5, (⟨-35351152640, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨6597069766656, 1099511627776, by decide⟩ : Q), (⟨-4398046511104, 1099511627776, by decide⟩ : Q), 1, 6, (⟨-618523914240, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨8796093022208, 1099511627776, by decide⟩ : Q), (⟨-4398046511104, 1099511627776, by decide⟩ : Q), 1, 8, (⟨-313264855040, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨9895604649984, 1099511627776, by decide⟩ : Q), (⟨-4398046511104, 1099511627776, by decide⟩ : Q), 1, 9, (⟨-632620499968, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨26388279066624, 1099511627776, by decide⟩ : Q), (⟨-4398046511104, 1099511627776, by decide⟩ : Q), 1, 24, (⟨-5779527372800, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩]

def z1125D : PxPar where
  a := z1125a
  K := 639
  L := z1125X
  P := 40
  NT := 2
  M := 1
  M' := 301
  eT := ⟨1, 2, by decide⟩
  eL := (⟨155270719, 100000000, by decide⟩ : Q)
  eH := (⟨38817681, 25000000, by decide⟩ : Q)
  c0L := -z1125lpi + -uQ + -(mq 3 * invSucc 3 * invSucc 639)
  ε := (⟨1, 10000, by decide⟩ : Q)

def z1125G : PyPar := ⟨10, 14, 1, ⟨1, 2 ^ 36, by decide⟩, 0⟩

def z1125F : FkPar := ⟨1707219609936, 1707219664912, -2083121284217804164048619, 120892581961462917471, true, 1077805226963, 1077805226968, (⟨762123384785, 2199023255552, by decide⟩ : Q), 1⟩

/-- The atom: `c₀ = -1358695685/1099511627776`, near regime up to `1/4`, far regime from `131071/524288`. -/
def z1125O : FzPar := ⟨-1358695685, 274877906944, 274875809792, 5, (⟨597826101, 549755813888, by decide⟩ : Q), 339⟩

end Cx

end TDLean.Constructive
