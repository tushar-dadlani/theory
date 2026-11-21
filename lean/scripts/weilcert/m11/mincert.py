import numpy as np
from expb import run
for a in [0.1,0.2,0.25]:
    for betas in [[1,4],[1,4,16],[0.5,2,8,32],[0.5,1,2,4,8,16,32,64],[0.25,0.5,1,2,4,8,16,32,64,128]]:
        e,v,c=run(a,np.array(betas,float),[0],eta=1e-4)
        print(a,betas,'eps %.4f fine %.4f'%(e,v),'c=',np.round(c,3),flush=True)
