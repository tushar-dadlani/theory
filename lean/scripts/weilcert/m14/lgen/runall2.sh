#!/bin/bash
cd /home/dev/pureport/port308/weil/m14/lgen
rm -f runall2.log
for fam in H Z; do
  c=0
  for r in "0 40" "40 80" "80 120" "120 159"; do
    set -- $r
    name=CxLiDat$fam$c
    python3 mk2.py $fam $1 $2 4 100 $name >> runall2.log 2>&1 || { echo "GEN FAIL $name" >> runall2.log; exit 1; }
    s=$(date +%s)
    bash /home/dev/pureport/port308/weil/fam/cc.sh $name 20 > log_$name.txt 2>&1
    echo "$name $(grep -o 'EXIT [0-9]*' log_$name.txt) $(grep PEAK log_$name.txt | head -1) $(( $(date +%s) - s ))s" >> runall2.log
    c=$((c+1))
  done
done
echo ALLDONE >> runall2.log
