t=open('body.lean').read()
import re
t=t.replace("  have hd := tfH_decay z\n","",1)
t=re.sub(r"  have hB : R\.Le \(R\.ofQ \(mq \(tfC \* tfC\)\).*?push_cast; ring\n","  have hd := A.dec z (R.le_trans (R.le_of_eqv (R.abs_respects hzim)) gw_im1)\n",t,count=1,flags=re.S)
t=t.replace("(R.le_trans hd hB)","hd")
t=t.replace("  have hd := tfH_decay u\n","",1)
t=re.sub(r"  have hE : R\.Le \(R\.ofQ \(mq \(tfC \* tfC\)\).*?push_cast; ring\n","  have hd := A.dec u him\n",t,count=1,flags=re.S)
t=t.replace("(R.le_trans hd hE)","hd")
open('body.lean','w').write(t)
