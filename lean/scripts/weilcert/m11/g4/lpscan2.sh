#!/bin/bash
V=/home/dev/.claude/jobs/f1f97fc1/tmp/venv/bin/python
cd /home/dev/pureport/port308/weil/m11/g4
nice -n 15 $V lp5b.py 19/50 1/4,1/2,1,2,4 24 1 340 B2 2>&1 | tail -2
nice -n 15 $V lp5b.py 19/50 1/2,3/4,1,3/2,2,4 30 1/2 340 C2 2>&1 | tail -2
nice -n 15 $V lp5b.py 19/50 1/2,1,2,4 16 1 340 A2 2>&1 | tail -2
