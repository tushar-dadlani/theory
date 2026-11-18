/-
  TDLean.Constructive.CxWeilP720 -- **W983: the certificate data for the rung `a = 7/20`** (move 11).

  Certificate of generation 4 (fixed-point slope checker `Cx.fkChkI`, W980, with the prime cosine of `n = 2`): support `a = 7/20`,
  `K = 639` Weierstrass terms (`K₀ = 10` per interval), 6 exponential atoms (`Cx.p720X`) and 83 oscillatory pairs
  (`Cx.p720Y`), all with denominators `2^40`, margin `ε = 1/10000`, cover of `[0, 340]` in 494 blocks / 8779 intervals.
  Parameters `Cx.p720D`, `Cx.p720G`, `Cx.p720F`; blocks in `Cx.CxWeilP720B1`…, assembly in `Cx.CxWeilP720Fin`. Generator:
  `/home/dev/pureport/port308/weil/m11/g4/` (`lp5.py`, `mkcert_f.py`, `gen_f.py` with the exact mirror `mirror_f.py`, `mkrungF.py`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilCutY

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

abbrev p720a : Q := (⟨7, 20, by decide⟩ : Q)
abbrev p720lpi : Q := ⟨114473, 100000, by decide⟩

def p720X : List WbX :=
  [⟨(⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 1, (⟨-2057216, 1099511627776, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 1, (⟨38126592, 1099511627776, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 1, (⟨-2850418688, 1099511627776, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 2, (⟨1776395115520, 1099511627776, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-35184372088832, 1099511627776, by decide⟩ : Q), 1, 32, (⟨-211338911315968, 1099511627776, by decide⟩ : Q), by decide, by decide⟩,
   ⟨(⟨-281474976710656, 1099511627776, by decide⟩ : Q), 1, 256, (⟨663911304054784, 1099511627776, by decide⟩ : Q), by decide, by decide⟩]

def p720Y : List WbY :=
  [⟨(⟨1099511627776, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 1, (⟨-1089536, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨2199023255552, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 2, (⟨299008, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨3298534883328, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 3, (⟨-723968, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨4398046511104, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 4, (⟨537600, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨5497558138880, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 5, (⟨-264192, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨6597069766656, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 6, (⟨1032192, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7696581394432, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 7, (⟨28672, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨8796093022208, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 8, (⟨1399808, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨9895604649984, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 9, (⟨437248, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨10995116277760, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 10, (⟨1784832, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨12094627905536, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 11, (⟨623616, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨13194139533312, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 12, (⟨26665984, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14293651161088, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 13, (⟨5910141952, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨15393162788864, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 14, (⟨-5987653651456, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨16492674416640, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 15, (⟨-1572898639872, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨17592186044416, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 16, (⟨4399301632, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨18691697672192, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 17, (⟨796348416, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨19791209299968, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 18, (⟨2880680960, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨20890720927744, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 19, (⟨-91618304, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨21990232555520, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 20, (⟨1774998528, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨23089744183296, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 21, (⟨-12711392256, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨24189255811072, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 22, (⟨-4135186157568, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨25288767438848, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 23, (⟨-2040161789952, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨26388279066624, 1099511627776, by decide⟩ : Q), (⟨-274877906944, 1099511627776, by decide⟩ : Q), 4, 24, (⟨-83665209344, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨1099511627776, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 1, (⟨46005248, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨2199023255552, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 2, (⟨-14188544, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨3298534883328, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 3, (⟨34851840, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨4398046511104, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 4, (⟨-21505024, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨5497558138880, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 5, (⟨25572352, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨6597069766656, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 6, (⟨-32281600, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7696581394432, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 7, (⟨16549888, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨8796093022208, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 8, (⟨-42233856, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨9895604649984, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 9, (⟨6643712, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨10995116277760, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 10, (⟨-50414592, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨12094627905536, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 11, (⟨5537792, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨13194139533312, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 12, (⟨152293376, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14293651161088, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 13, (⟨30438262784, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨15393162788864, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 14, (⟨9618825870336, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨16492674416640, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 15, (⟨1108334424064, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨17592186044416, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 16, (⟨-46228124672, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨18691697672192, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 17, (⟨-27667845120, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨19791209299968, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 18, (⟨-52371444736, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨20890720927744, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 19, (⟨-20955993088, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨21990232555520, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 20, (⟨-41606875136, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨24189255811072, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 22, (⟨2269545513984, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨25288767438848, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 23, (⟨1079782355968, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨26388279066624, 1099511627776, by decide⟩ : Q), (⟨-549755813888, 1099511627776, by decide⟩ : Q), 2, 24, (⟨574733258752, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨1099511627776, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 1, (⟨-5560382464, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨2199023255552, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 2, (⟨-979819520, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨3298534883328, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 3, (⟨-5469634560, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨4398046511104, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 4, (⟨-764261376, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨5497558138880, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 5, (⟨-5235502080, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨6597069766656, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 6, (⟨-500929536, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7696581394432, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 7, (⟨-4968604672, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨8796093022208, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 8, (⟨-222377984, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨9895604649984, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 9, (⟨-4697932800, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨12094627905536, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 11, (⟨-4599458816, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨13194139533312, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 12, (⟨5464777728, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14293651161088, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 13, (⟨572382215168, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨15393162788864, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 14, (⟨-4409685433344, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨16492674416640, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 15, (⟨-1035934802944, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨17592186044416, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 16, (⟨829672071168, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨18691697672192, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 17, (⟨669962995712, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨19791209299968, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 18, (⟨757521639424, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨20890720927744, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 19, (⟨611474783232, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨21990232555520, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 20, (⟨647663127552, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨23089744183296, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 21, (⟨329918124032, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨26388279066624, 1099511627776, by decide⟩ : Q), (⟨-1099511627776, 1099511627776, by decide⟩ : Q), 1, 24, (⟨-2204260344832, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨1099511627776, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 2, (⟨1720076815360, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨2199023255552, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 2, (⟨1571754807296, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨3298534883328, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 3, (⟨1651886224384, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨4398046511104, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 4, (⟨1532179333120, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨5497558138880, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 5, (⟨1612961802240, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨6597069766656, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 6, (⟨1490493591552, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨7696581394432, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 7, (⟨1568758006784, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨8796093022208, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 8, (⟨1445609430016, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨9895604649984, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 9, (⟨1527134614528, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨10995116277760, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 10, (⟨1414877389824, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨12094627905536, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 11, (⟨1523318872064, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨13194139533312, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 12, (⟨1473989882880, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨14293651161088, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 13, (⟨3036483316736, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨19791209299968, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 18, (⟨11978827776, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩,
   ⟨(⟨26388279066624, 1099511627776, by decide⟩ : Q), (⟨-2199023255552, 1099511627776, by decide⟩ : Q), 1, 24, (⟨5112301092864, 1099511627776, by decide⟩ : Q), by decide, by decide, by decide, by decide, by decide⟩]

def p720D : PxPar where
  a := p720a
  K := 639
  L := p720X
  P := 40
  NT := 2
  M := 1
  M' := 239
  eT := ⟨1, 2, by decide⟩
  eL := (⟨2217293, 1562500, by decide⟩ : Q)
  eH := (⟨141906757, 100000000, by decide⟩ : Q)
  c0L := -p720lpi + -uQ + -(mq 3 * invSucc 3 * invSucc 639)
  ε := (⟨1, 10000, by decide⟩ : Q)

def p720G : PyPar := ⟨10, 14, 1, ⟨1, 2 ^ 36, by decide⟩, 0⟩

def p720F : FkPar := ⟨1560281238839, 1560281293815, -2083121284217804164048619, 120892581961462917471, true, 1077805226963, 1077805226968, (⟨762123384785, 2199023255552, by decide⟩ : Q), 1⟩

end Cx

end TDLean.Constructive
