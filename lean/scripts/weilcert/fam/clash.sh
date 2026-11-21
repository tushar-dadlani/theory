#!/bin/bash
# clash.sh File.lean : names in File declared elsewhere (uses names.idx; refresh with mkidx)
D=/home/dev/pureport/port308/weil/fam
cd /shared/repos/theory/lean/TDLean/Constructive
grep -oE "^(theorem|def|abbrev|structure|noncomputable def) [^ ]+" $1 | awk '{print $2}' | sort -u > /tmp/clash_names.txt
awk -v f="$1" 'NR==FNR{n[$1]=1; next} ($2 in n) && $1 != f {print $2": "$1}' /tmp/clash_names.txt $D/names.idx
