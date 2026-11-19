/-
  TDLean.Constructive.CxWeilP1950 -- **W1017: the certificate data for the rung `a = 19/50`** (move 11; move 13 item L6).

  Certificate of generation 4 (fixed-point slope checker `Cx.fkChkI`, W980, with the prime cosine of `n = 2`): support `a = 19/50`,
  `K = 639` Weierstrass terms (`K₀ = 10` per interval), 7 exponential atoms (`Cx.p1950X`) and 100 oscillatory pairs
  (`Cx.p1950Y`), all with denominators `2^40`, margin `ε = 1/20000`, cover of `[0, 340]` in 512 blocks / 8717 intervals.
  Parameters `Cx.p1950D`, `Cx.p1950G`, `Cx.p1950F`; blocks in `Cx.CxWeilP1950B1`…, assembly in `Cx.CxWeilP1950Fin`. Generator:
  `/home/dev/pureport/port308/weil/m11/g4/` (LP `/home/dev/pureport/port308/weil/m13/r38/py/lp6.py`, regularised; `mkcert_f.py`, `gen_f.py` with the exact mirror `mirror_f.py`, `mkrungF.py`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilCutY

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

abbrev p1950a : Q := (⟨19, 50, by decide⟩ : Q)
abbrev p1950lpi : Q := ⟨114473, 100000, by decide⟩

def p1950X : List WbX :=
  [⟨(⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 1, (⟨487424, 1099511627776, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 1, (⟨-28952576, 1099511627776, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 1, (⟨2225394688, 1099511627776, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-17592186044416, 1099511627776, by decide⟩ : Q), 1, 16, (⟨5300867853312, 1099511627776, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-35184372088832, 1099511627776, by decide⟩ : Q), 1, 32, (⟨30948695740416, 1099511627776, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-70368744177664, 1099511627776, by decide⟩ : Q), 1, 64, (⟨-223793705558016, 1099511627776, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-281474976710656, 1099511627776, by decide⟩ : Q), 1, 256, (⟨667941111448576, 1099511627776, by decide⟩ : Q), by decide, by decide⟩]

def p1950Y : List WbY :=
  [⟨(⟨549755813888, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 1, (⟨5620736, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨1099511627776, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 1, (⟨-1409024, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨1649267441664, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 2, (⟨239616, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨2748779069440, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 3, (⟨-46080, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨3298534883328, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 3, (⟨-3072, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨3848290697216, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 4, (⟨-16384, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨4398046511104, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 4, (⟨2048, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨4947802324992, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 5, (⟨-44032, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨5497558138880, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 5, (⟨20480, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨6047313952768, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 6, (⟨2048, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨6597069766656, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 6, (⟨30720, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7146825580544, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 7, (⟨-31744, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨8246337208320, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 8, (⟨-20480, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨8796093022208, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 8, (⟨9216, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨9345848836096, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 9, (⟨246784, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨9895604649984, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 9, (⟨-818176, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨10445360463872, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 10, (⟨2105344, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨10995116277760, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 10, (⟨1135616, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨11544872091648, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 11, (⟨-2252800, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨12094627905536, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 11, (⟨-10246144, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨12644383719424, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 12, (⟨-12718080, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨13194139533312, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 12, (⟨-97330176, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨13743895347200, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 13, (⟨-4902737920, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14293651161088, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 13, (⟨-46087431168, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨15942918602752, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 15, (⟨-5390480498688, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨16492674416640, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 15, (⟨20369852416, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨17042430230528, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 16, (⟨-133525027840, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨17592186044416, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 16, (⟨-9820925952, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨19241453486080, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 18, (⟨266746880, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨19791209299968, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 18, (⟨-155108352, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨20340965113856, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 19, (⟨424720384, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨21990232555520, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 20, (⟨7472135168, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨25838523252736, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 24, (⟨114426343424, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨27487790694400, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 25, (⟨819848192, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨29137058136064, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 27, (⟨16863466496, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨549755813888, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 1, (⟨45338624, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨1099511627776, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 1, (⟨27898880, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨1649267441664, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 2, (⟨-12213248, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨2199023255552, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 2, (⟨198656, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨2748779069440, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 3, (⟨2647040, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨3298534883328, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 3, (⟨-984064, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨3848290697216, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 4, (⟨1200128, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨4398046511104, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 4, (⟨-1184768, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨4947802324992, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 5, (⟨2555904, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨5497558138880, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 5, (⟨-1574912, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨6597069766656, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 6, (⟨-2022400, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7146825580544, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 7, (⟨2080768, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7696581394432, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 7, (⟨-1240064, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨8246337208320, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 8, (⟨1558528, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨9345848836096, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 9, (⟨-9504768, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨9895604649984, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 9, (⟨-1541120, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14843406974976, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 14, (⟨-469220204544, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨15393162788864, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 14, (⟨6595155121152, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨17592186044416, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 16, (⟨-12374226944, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨18691697672192, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 17, (⟨-1037537280, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨21990232555520, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 20, (⟨34268354560, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨23089744183296, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 21, (⟨2174604051456, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨26388279066624, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 24, (⟨-24362103808, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨29137058136064, 1099511627776, by decide⟩ : Q), (⟨-824633720832, 1099511627776, by decide⟩ : Q), 2, 27, (⟨149903096832, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨1099511627776, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 1, (⟨-334570496, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨1649267441664, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 2, (⟨89922560, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨6047313952768, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 6, (⟨18965504, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨9345848836096, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 9, (⟨105936896, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨10445360463872, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 10, (⟨-228043776, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨11544872091648, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 11, (⟨777033728, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨12094627905536, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 11, (⟨1234826240, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨13194139533312, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 12, (⟨3214035968, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14293651161088, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 13, (⟨297075214336, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨18691697672192, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 17, (⟨-2819113984, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨19241453486080, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 18, (⟨-17136659456, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨20890720927744, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 19, (⟨10916058112, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨24189255811072, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 22, (⟨-938623030272, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨24739011624960, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 23, (⟨-4682404682752, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨2748779069440, 1099511627776, by decide⟩ : Q), (⟨-1649267441664, 1099511627776, by decide⟩ : Q), 1, 3, (⟨-1468140544, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨3298534883328, 1099511627776, by decide⟩ : Q), (⟨-1649267441664, 1099511627776, by decide⟩ : Q), 1, 3, (⟨-719484928, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨4398046511104, 1099511627776, by decide⟩ : Q), (⟨-1649267441664, 1099511627776, by decide⟩ : Q), 1, 4, (⟨-325655552, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨4947802324992, 1099511627776, by decide⟩ : Q), (⟨-1649267441664, 1099511627776, by decide⟩ : Q), 1, 5, (⟨-929557504, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨6597069766656, 1099511627776, by decide⟩ : Q), (⟨-1649267441664, 1099511627776, by decide⟩ : Q), 1, 6, (⟨833068032, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨8796093022208, 1099511627776, by decide⟩ : Q), (⟨-1649267441664, 1099511627776, by decide⟩ : Q), 1, 8, (⟨551091200, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨12094627905536, 1099511627776, by decide⟩ : Q), (⟨-1649267441664, 1099511627776, by decide⟩ : Q), 1, 11, (⟨1488314368, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨13743895347200, 1099511627776, by decide⟩ : Q), (⟨-1649267441664, 1099511627776, by decide⟩ : Q), 1, 13, (⟨189059020800, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨21440476741632, 1099511627776, by decide⟩ : Q), (⟨-1649267441664, 1099511627776, by decide⟩ : Q), 1, 20, (⟨66270924800, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨21990232555520, 1099511627776, by decide⟩ : Q), (⟨-1649267441664, 1099511627776, by decide⟩ : Q), 1, 20, (⟨608370805760, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨26938034880512, 1099511627776, by decide⟩ : Q), (⟨-1649267441664, 1099511627776, by decide⟩ : Q), 1, 25, (⟨-269109417984, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨30786325577728, 1099511627776, by decide⟩ : Q), (⟨-1649267441664, 1099511627776, by decide⟩ : Q), 1, 28, (⟨-4037919906816, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨31336081391616, 1099511627776, by decide⟩ : Q), (⟨-1649267441664, 1099511627776, by decide⟩ : Q), 1, 29, (⟨-1354906595328, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨549755813888, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 2, (⟨105712484352, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨3848290697216, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 4, (⟨-7673121792, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7146825580544, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 7, (⟨1892953088, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7696581394432, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 7, (⟨5399372800, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨8246337208320, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 8, (⟨1310117888, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨8796093022208, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 8, (⟨4201277440, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨13194139533312, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 12, (⟨397226177536, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨17042430230528, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 16, (⟨-2269416681472, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨17592186044416, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 16, (⟨-33622155264, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨21440476741632, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 20, (⟨83364336640, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨27487790694400, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 25, (⟨-813858722816, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨32985348833280, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 30, (⟨-226433976320, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨8796093022208, 1099511627776, by decide⟩ : Q), (⟨-4398046511104, 1099511627776, by decide⟩ : Q), 1, 8, (⟨64861768704, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨12094627905536, 1099511627776, by decide⟩ : Q), (⟨-4398046511104, 1099511627776, by decide⟩ : Q), 1, 11, (⟨1244130110464, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩]

def p1950D : PxPar where
  a := p1950a
  K := 639
  L := p1950X
  P := 40
  NT := 2
  M := 1
  M' := 260
  eT := ⟨1, 2, by decide⟩
  eL := (⟨18278557, 12500000, by decide⟩ : Q)
  eH := (⟨146228461, 100000000, by decide⟩ : Q)
  c0L := -p1950lpi + -uQ + -(mq 3 * invSucc 3 * invSucc 639)
  ε := (⟨1, 20000, by decide⟩ : Q)

def p1950G : PyPar := ⟨10, 14, 1, ⟨1, 2 ^ 36, by decide⟩, 0⟩

def p1950F : FkPar := ⟨1607798876837, 1607798931813, -2083121284217804164048619, 60446290980731458736, true, 1077805226963, 1077805226968, (⟨762123384785, 2199023255552, by decide⟩ : Q), 1⟩

end Cx

end TDLean.Constructive
