#!/bin/bash
V=/home/dev/.claude/jobs/f1f97fc1/tmp/venv/bin/python
cd /home/dev/pureport/port308/weil/m11/g4
for a in 7/20 9/25 19/50; do
  nice -n 10 $V lp5.py $a 1/2,1,2,4 16 1 340 A 2>&1 | tail -1
  nice -n 10 $V lp5.py $a 1/4,1/2,1,2,4 24 1 340 B 2>&1 | tail -1
  nice -n 10 $V lp5.py $a 1/2,3/4,1,3/2,2,4 30 1/2 340 C 2>&1 | tail -1
done
