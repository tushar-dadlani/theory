#!/bin/bash
# compile a Constructive module
cd /shared/repos/theory/lean && export PATH=~/.elan/bin:$PATH && ulimit -v 8000000
start=$(date +%s)
flock /home/dev/pureport/work/compile.lock bash -c "s2=\$(date +%s); python3 /tmp/p6/rss.py lake env lean -o .lake/build/lib/lean/TDLean/Constructive/$1.olean -i .lake/build/lib/lean/TDLean/Constructive/$1.ilean TDLean/Constructive/$1.lean > /tmp/p6/$1.out 2>&1; echo EXIT \$? compile \$(( \$(date +%s) - s2 ))s"
grep "PEAK_RSS" /tmp/p6/$1.out
grep -v "^warning\|linter\|^Note" /tmp/p6/$1.out | grep -A12 "error" | head -${2:-60}
echo "total $(( $(date +%s) - start ))s"
