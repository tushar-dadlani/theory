import re,sys
D='/shared/repos/theory/lean/TDLean/Constructive/'
def blocks(fn):
    L=open(D+fn).read().split('\n')
    out={}; order=[]
    i=0
    starts=re.compile(r'^(theorem|def|abbrev|noncomputable def) (\S+)')
    stop=re.compile(r'^(theorem |def |abbrev |/--|/-!|end |noncomputable |set_option )')
    while i<len(L):
        m=starts.match(L[i])
        if m:
            name=m.group(2)
            j=i
            # include docstring above
            k=i
            if k>0 and (L[k-1].startswith('/--') or L[k-1].rstrip().endswith('-/')):
                k2=k-1
                while not L[k2].startswith('/--'): k2-=1
                k=k2
            e=i+1
            while e<len(L) and not stop.match(L[e]): e+=1
            out[name]='\n'.join(L[k:e]).rstrip()+'\n'
            order.append(name)
            i=e
        else: i+=1
    return out,order
