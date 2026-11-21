#!/bin/bash
for m in CxWeilP720 CxWeilP720B1 CxWeilP720B2 CxWeilP720B3 CxWeilP720B4 CxWeilP720B5 CxWeilP720B6 CxWeilP720B7 CxWeilP720B8 CxWeilP720B9 CxWeilP720B10 CxWeilP720Fin; do
  echo "=== $m $(date)"; bash /home/dev/pureport/port308/weil/fam/cc.sh $m 2>&1 | tail -6
done
echo "ALL DONE $(date)"
