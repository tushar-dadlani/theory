o=open('/home/dev/pureport/port308/weil/fam/w917/g917.out').read().split('\n')
e1=o[0][len('e1 := '):]; e2=o[1][len('e2 := '):]
src=open('/home/dev/pureport/port308/weil/fam/w917/CxSpecPsi1.tmpl').read()
src=src.replace('@@E1@@',e1).replace('@@E2@@',e2)
open('/shared/repos/theory/lean/TDLean/Constructive/CxSpecPsi1.lean','w').write(src)
