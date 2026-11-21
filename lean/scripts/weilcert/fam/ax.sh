#!/bin/bash
# axiom check for all theorems/defs in a Constructive module: ax.sh Module
cd /shared/repos/theory/lean && export PATH=~/.elan/bin:$PATH && ulimit -v 8000000
f=TDLean/Constructive/$1.lean
ns=$(grep -q "^namespace Cx" $f && echo "Cx." || echo "")
{ echo "import TDLean.Constructive.$1"; echo "open TDLean.Constructive"; 
  grep -oE "^(theorem|def|abbrev|noncomputable def) [^ ]+" $f | awk '{print $2}' | while read n; do
    if [[ $n == R.* || $n == Cx.* ]]; then echo "#print axioms TDLean.Constructive.$n"; else echo "#print axioms TDLean.Constructive.$ns$n"; fi; done; } > /home/dev/pureport/port308/weil/fam/ax_$1.lean
flock /home/dev/pureport/work/compile.lock lake env lean /home/dev/pureport/port308/weil/fam/ax_$1.lean 2>&1 | grep -o "'[^']*' depends on axioms: \[.*\]\|does not depend\|error.*" | sed 's/TDLean.Constructive.//' 
