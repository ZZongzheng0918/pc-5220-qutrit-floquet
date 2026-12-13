"""Explicit orbits and exact fourth-moment counts in characteristic three.
This check does not need to identify the field, its generator or a tensor split.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from circuit import apply_label,coefficients
from itertools import product
from collections import Counter
import numpy as np

def check(b,note):
    if not b:raise ArithmeticError(note)

def period(L):
    N=3**(L-1)+1
    v=(1,)+(0,)*(2*L-1)
    # The map M^3-I kills the short plane, invertible on the long component.
    w=v
    for _ in range(3):w=apply_label(L,w)
    b=tuple((x-y)%3 for x,y in zip(w,v,strict=True))
    check(any(b),'seed projection')
    orbit=[]
    a=b
    for _ in range(N):
        orbit.append(a)
        a=apply_label(L,a)
    check(a==b and len(set(orbit))==N,'long orbit')
    # Encode sums in the original physical label space, avoiding any field choice.
    arr=np.array(orbit,dtype=np.int32)
    base=3**np.arange(2*L,dtype=np.int32)
    counts=Counter()
    for x in arr:
        keys=((arr+x)%3)@base
        counts.update(map(int,keys))
    check(counts[0]==N and max(n for k,n in counts.items() if k)!=0,'zero sums')
    check(max(n for k,n in counts.items() if k)<=2,'nonzero pairs')
    moment=sum(n*n for n in counts.values())
    check(moment==3*N*N-3*N,'pair energy')
    print('L',L,'orbit',N,'nonzero max',max(v for k,v in counts.items() if k),
          'four-term count',moment)
    if L<=5:
        # Test every physical label, not just a generator of the short plane.
        seen=set()
        periods=Counter()
        minshort=L
        for v in product(range(3),repeat=2*L):
            if not any(v) or v in seen:continue
            a=v
            orbit=[]
            while a not in seen:
                orbit.append(a)
                seen.add(a)
                a=apply_label(L,a)
            check(a==v and len(orbit) in (1,3,N,3*N),'cycle length')
            periods[len(orbit)]+=len(orbit)
            if len(orbit)<=3:
                for u in orbit:
                    wt=sum(bool(x or z) for x,z in zip(u[:L],u[L:],strict=True))
                    if len(orbit)==1:check(wt==L,'fixed-vector weight')
                    minshort=min(wt,minshort)
        check(periods=={1:2,3:6,N:3*((N-1)**2-1),3*N:6*((N-1)**2-1)},'split counts')
        check(5*minshort>=L,'short support')
        print('  all nonzero labels',len(seen),'minimum short weight',minshort)

def main():
    for L in range(2,8):period(L)
    for L in range(2,101):
        N=3**(L-1)+1
        D=3*N//2-1
        for b in (1,2):
            # Determine all gap multiplicities by working modulo six.
            positions=sorted([3,b,b+3])
            missing=b*N%6
            i=positions.index(missing)
            a=(missing-positions[i-1])%6
            c=(positions[(i+1)%3]-missing)%6
            gaps=Counter({1:N//2,2:N//2,3:N//2})
            gaps[a]-=1
            gaps[c]-=1
            gaps[a+c]+=1
            check(gaps=={1:N//2-1,2:N//2,3:N//2-1,4:1},'gap law')
            dev=sum(count for r,count in gaps.items() if 4*abs(r*D-3*N)>=3*N)
            check(dev==N-1 and 2*dev>=D and D>=2**L,'constants')
    print('PASS orbit and exact gap checks.')
if __name__=='__main__':main()
