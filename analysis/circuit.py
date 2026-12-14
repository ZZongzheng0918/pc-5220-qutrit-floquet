"""PC-5220. Exact total circuit recipe. Python standard library only.
Sites returned by the recipe are zero based. Coefficients live in F_3.
"""
from itertools import product
from functools import lru_cache
import json, sys

def trim(a):
    while a and a[-1]==0:a.pop()
    return a

def mul(a,b):
    c=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%3
    return trim(c)

def rem(f,g):
    f=f[:]
    if not g:raise ZeroDivisionError
    while len(f)>=len(g):
        m=f[-1]*g[-1]%3
        j=len(f)-len(g)
        for i,v in enumerate(g):f[i+j]=(f[i+j]-m*v)%3
        trim(f)
    return f

def coprime(a,b):
    while b:a,b=b,rem(a,b)
    return len(a)==1

def xpow(k,h):
    a=[1]
    x=[0,1]
    while k:
        if k&1:a=rem(mul(a,x),h)
        k//=2
        if k:x=rem(mul(x,x),h)
    return a

def primes(m):
    d=2
    while d*d<=m:
        if m%d==0:
            yield d
            while m%d==0:m//=d
        d+=1
    if m>1:yield m

def valid(h,n):
    N=3**n+1
    if len(h)!=2*n+1 or h[0]!=1 or h!=h[::-1]:return False
    if xpow(N,h)!=[1]:return False
    for p in primes(N):
        a=xpow(N//p,h)
        if not a: return False
        a[0]=(a[0]-1)%3
        if not coprime(trim(a),h):return False
    return True

@lru_cache(None)
def coefficients(L):
    if L<2:raise ValueError('use the empty circuit below length two')
    n=L-1
    for bits in product(range(3),repeat=n):
        h=[1,*bits,*bits[:-1][::-1],1]
        if valid(h,n):
            f=mul([1,1,1],h)  # (X-1)^2 over F_3
            return tuple(f[1:L+1])
    raise ArithmeticError('no polynomial')

def recipe(L):
    if type(L) is not int or L<0:raise ValueError('length')
    if L<2:return []
    a=coefficients(L)
    return [[{'label':('G' if j<L else 'E')+str(a[j-1]),
              'sites':[j-1,j] if j<L else [j-1]}
             for j in range(start,L+1,2)] for start in (1,2)]

def reconstruct(L):
    a=list(coefficients(L))
    return [1,*a,*a[:-1][::-1],1]

def apply_label(L,v):
    """Coordinates (x1,...,xL,z1,...,zL) in the parity-permutation basis."""
    x,z=list(v[:L]),list(v[L:])
    for layer in recipe(L):
        for op in layer:
            i=op['sites'][0]
            a=int(op['label'][1])
            if i==L-1:x[i],z[i]=-z[i]%3,(x[i]-a*z[i])%3
            else:
                x[i],x[i+1]=x[i+1],(x[i]+a*x[i+1])%3
                z[i],z[i+1]=(z[i+1]-a*z[i])%3,z[i]
    return tuple(x+z)

if __name__=='__main__':
    print(json.dumps(recipe(int(sys.argv[1]) if len(sys.argv)>1 else 5),indent=2))
