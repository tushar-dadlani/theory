#!/bin/bash
# generate + compile all moment data chunks (20 pieces each), sequentially
cd /home/dev/pureport/port308/weil/m14/lgen
N=$(python3 -c "print(len(open('grid_0.2.txt').read().split())-1)")
for fam in H Z; do
  i=0; c=0
  while [ $i -lt $N ]; do
    j=$((i+20)); if [ $j -gt $N ]; then j=$N; fi
    name=CxLiDat$fam$c
    python3 mk.py $fam $i $j 100 $name || { echo "GEN FAIL $name"; exit 1; }
    s=$(date +%s)
    bash /home/dev/pureport/port308/weil/fam/cc.sh $name 20 > log_$name.txt 2>&1
    echo "$name pieces $i..$j $(grep -o 'EXIT [0-9]*' log_$name.txt) $(grep PEAK log_$name.txt | head -1) $(( $(date +%s) - s ))s" >> runall.log
    i=$j; c=$((c+1))
  done
done
echo ALLDONE >> runall.log
