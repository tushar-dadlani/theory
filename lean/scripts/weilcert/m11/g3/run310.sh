#!/bin/bash
for m in CxWeilP310 CxWeilP310B1 CxWeilP310B2 CxWeilP310B3 CxWeilP310B4 CxWeilP310B5 CxWeilP310B6 CxWeilP310B7 CxWeilP310B8 CxWeilP310B9 CxWeilP310B10 CxWeilP310Fin; do
  echo "=== $m $(date)"; bash /home/dev/pureport/port308/weil/fam/cc.sh $m 2>&1 | tail -6
done
echo "ALL DONE $(date)"
