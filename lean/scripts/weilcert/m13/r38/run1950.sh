#!/bin/bash
for m in CxWeilP1950 CxWeilP1950B1 CxWeilP1950B2 CxWeilP1950B3 CxWeilP1950B4 CxWeilP1950B5 CxWeilP1950B6 CxWeilP1950B7 CxWeilP1950B8 CxWeilP1950B9 CxWeilP1950B10 CxWeilP1950B11 CxWeilP1950Fin; do
  echo "=== $m $(date)"; bash /home/dev/pureport/port308/weil/fam/cc.sh $m 2>&1 | tail -6
done
echo "ALL DONE $(date)"
