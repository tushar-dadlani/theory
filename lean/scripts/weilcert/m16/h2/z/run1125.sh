#!/bin/bash
for m in CxOddP1125 CxOddP1125B1 CxOddP1125B2 CxOddP1125B3 CxOddP1125B4 CxOddP1125B5 CxOddP1125B6 CxOddP1125B7 CxOddP1125B8 CxOddP1125B9 CxOddP1125B10 CxOddP1125Fin; do
  echo "=== $m $(date)"; bash /home/dev/pureport/port308/weil/fam/cc.sh $m 2>&1 | tail -6
done
echo "ALL DONE $(date)"
