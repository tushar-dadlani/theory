#!/bin/bash
cd /shared/repos/theory/lean/TDLean/Constructive
grep -oE "^(theorem|def|abbrev|structure|noncomputable def|instance) [^ ]+" *.lean | sed -E 's/:(theorem|def|abbrev|structure|noncomputable def|instance) / /' > /home/dev/pureport/port308/weil/fam/names.idx
