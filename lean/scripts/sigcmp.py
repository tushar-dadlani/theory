#!/usr/bin/env python3
"""Compare declaration signatures between a base commit and the working tree.

    scripts/sigcmp.py BASE        (run from the repository root)

For every changed .lean file under lean/TDLean, extracts each theorem/lemma/def/abbrev/instance/
structure/inductive name with its text up to `:=`, `where` or `|`, and prints any declaration
whose signature text CHANGED or that was REMOVED. A refactor that must not change statements
should print "changed 0 removed 0". Textual only: it does not see elaboration differences.
"""
import re,subprocess,sys
base=sys.argv[1]
import os
os.chdir(subprocess.run(['git','rev-parse','--show-toplevel'],capture_output=True,text=True).stdout.strip())
files=subprocess.run(["git","diff","--name-only",base,"--","lean/TDLean"],capture_output=True,text=True).stdout.split()
D=re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev|instance|structure|inductive)\s+(\S+)(.*?)(?=:=|\bwhere\b|\|)",re.S|re.M)
def sigs(t):
    return {m.group(2):" ".join(m.group(3).split()) for m in D.finditer(t)}
ch=rm=0
for f in files:
    if not f.endswith(".lean"): continue
    o=subprocess.run(["git","show",f"{base}:{f}"],capture_output=True,text=True).stdout
    try: n=open(f).read()
    except FileNotFoundError: n=""
    so,sn=sigs(o),sigs(n)
    for k in so:
        if k not in sn: rm+=1; print("REMOVED",f,k)
        elif so[k]!=sn[k]: ch+=1; print("CHANGED",f,k,"\n  -",so[k][:200],"\n  +",sn[k][:200])
print(len(files),"files; changed",ch,"removed",rm)
