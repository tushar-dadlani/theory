#!/bin/bash
for m in CxWeilP15C1 CxWeilP15C2 CxWeilP15C3 CxWeilP15C4 CxWeilP15C5 CxWeilP15C6; do
  echo "=== $m $(date)"; bash /home/dev/pureport/port308/weil/fam/cc.sh $m 2>&1 | tail -4
done
echo "ALL DONE $(date)"
