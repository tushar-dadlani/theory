#!/bin/bash
for m in CxWeilP14 CxWeilP14B1 CxWeilP14B2 CxWeilP14B3 CxWeilP14B4 CxWeilP14B5 CxWeilP14Fin; do
  echo "=== $m $(date)"; bash /home/dev/pureport/port308/weil/fam/cc.sh $m 2>&1 | tail -6
done
echo "ALL DONE $(date)"
