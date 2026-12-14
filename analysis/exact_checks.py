"""Exact independent finite-field checks for actual brickwork matrices."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from circuit import apply_label, recipe, coefficients, reconstruct, primes
from flint import nmod_mat, nmod_poly
from itertools import product
from math import gcd

def check(ok,msg):
    if not ok:raise ArithmeticError(msg)

def mat(cols):
    return nmod_mat([list(t) for t in zip(*cols,strict=True)],3)

def eye(n):
    return nmod_mat(n,n,[int(i==j) for i in range(n) for j in range(n)],3)

def weight(v):
    L=len(v)//2
    return sum(bool(v[i] or v[i+L]) for i in range(L))

def analyze(L):
    q=3**(L-1)
    N=q+1
    D=(3*q+1)//2
    check(gcd(N,3)==1 and D>=2**L,'dimension')
    c=recipe(L)
    check(len(c)==2,'depth')
    for layer in c:
        sites=[s for g in layer for s in g['sites']]
        check(len(set(sites))==len(sites) and all(0<=s<L for s in sites),'disjoint')
        check(all(max(g['sites'])-min(g['sites'])<=1 for g in layer),'radius')
    n=2*L
    I=eye(n)
    M=mat([apply_label(L,[int(i==j) for i in range(n)]) for j in range(n)])
    J=nmod_mat(n,n,[int(i-j==L)-int(j-i==L) for i in range(n) for j in range(n)],3)
    check(M.transpose()*J*M==J,'symplectic map')
    f=nmod_poly(reconstruct(L),3)
    check(M.charpoly()==f,'actual characteristic polynomial')
    X=nmod_poly([0,1],3)
    h,r=divmod(f,(X-1)**2)
    check(not r and h.factor()[1]==[(h,1)],'irreducibility')
    def xp(k):
        a=nmod_poly([1],3)
        b=X
        while k:
            if k&1:a=a*b%h
            b=b*b%h
            k//=2
        return a
    check(xp(N)==1 and all(xp(N//p)!=1 for p in primes(N)),'order')
    check((M-I).rank()==n-1 and ((M-I)**2).rank()==n-2,'Jordan component')
    check((M**N-I).rank()==1 and M**(3*N)==I,'period and transvection')
    fixed=M**N-I
    v=next([int(fixed[i,j]) for i in range(n)] for j in range(n)
           if any(fixed[i,j] for i in range(n)))
    check(weight(v)==L and apply_label(L,v)==tuple(v),'full fixed support')
    # Im(M^(N/2)+I) is precisely the short primary plane.
    short=M**(N//2)+I
    check(short.rank()==2 and ((M-I)**2)*short==nmod_mat(n,n,3),'short plane')
    basis=[]
    for j in range(n):
        w=[int(short[i,j]) for i in range(n)]
        if mat(basis+[w]).rank()>len(basis):basis.append(w)
    check(len(basis)==2,'basis')
    dist=min(weight([(a*x+b*y)%3 for x,y in zip(*basis,strict=True)])
             for a,b in product(range(3),repeat=2) if a or b)
    check(5*dist>=L,'short weight')
    # Exhaust all powers of the actual label map for the small test cases.
    if L<=7:
        Z=I
        plus=minus=0
        for j in range(3*N):
            plus+=3**(n-(Z-I).rank())
            minus+=3**(n-(Z+I).rank())
            Z=Z*M
        check((plus,minus)==(15*N*q,3*N*q),'fixed-label sums')
    return ''.join(map(str,coefficients(L))),dist

def main():
    check(recipe(0)==recipe(1)==[],'small sizes')
    print('L  coefficients  short_min_weight  fixed_label_exhaustion')
    for L in range(2,15):
        a,dist=analyze(L)
        print(L,a,dist,'yes' if L<=7 else 'formula only',flush=True)
    print('PASS exact checks.')
if __name__=='__main__':main()
