"""Exact F_3 diagnostics for the certificate and interlaced slices. No Lean invocation."""
import importlib.util
from itertools import product
from math import gcd
from pathlib import Path

spec = importlib.util.spec_from_file_location("qutrit_recipe", Path(__file__).resolve().parent / "circuit.py")
circuit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(circuit)

def rank3(cols):
    pivots = {}
    for col in cols:
        v = list(col)
        for i, c in enumerate(v):
            if c == 0:
                continue
            if i not in pivots:
                pivots[i] = [(c*u)%3 for u in v]
                break
            for j in range(i,len(v)):
                v[j] = (v[j]-c*pivots[i][j])%3
    return len(pivots)

def sequence(L, a, t, i):
    return (t(i)+t(i+2*L)+sum(a[j]*(t(i+j+1)+t(i+2*L-1-j)) for j in range(L-1))
            +a[L-1]*t(i+L))%3

def frame(L, a, t, k):
    def x(i, s):
        return -t(s+L-1-i)-sum(a[j]*t(s+L-i+j) for j in range(i))
    def z(i, s):
        return t(s+2*L-1-i)
    v, w = [], []
    for i in range(L):
        s = k+i//2
        if i%2==0:
            u, b = x(i,s), z(i,s)
        else:
            u, b = -t(s+L), x(L-1,s)-sum(a[j]*z(j,s) for j in range(i,L))
        v.append(u%3)
        w.append(b%3)
    return tuple(v+w)

def cycle_rejects_all_proper_orders(t):
    # Stride k visits a coset modulo d = gcd(k,N), with multiplicity d.
    N = len(t)
    for d in {gcd(N,k) for k in range(1,N)}:
        if any((d*sum(t[i::d]))%3 for i in range(d)):
            return False
    return True

def exhaustive(L):
    N = 3**(L-1)+1
    found = set()
    accepted = 0
    for tail in product(range(3), repeat=N-1):
        v = (1,*tail)
        if not cycle_rejects_all_proper_orders(v):
            continue
        t = lambda i: v[i%N]
        for a in product(range(3), repeat=L):
            if sequence(L,a,lambda _:1,0):
                continue
            if any(sequence(L,a,t,i) for i in range(N)):
                continue
            found.add(a)
            accepted += 1
    n = L-1
    gold = set()
    for lo in product(range(3), repeat=n):
        h = [1,*lo,*lo[:-1][::-1],1]
        if circuit.valid(h,n):
            gold.add(tuple(circuit.mul([1,1,1],h)[1:L+1]))
    assert found == gold and found
    print(f"L={L} exhaustive normalized certificates {accepted}, distinct coefficient words {len(found)}, matches polynomial search")

def verify(L):
    N = 3**(L-1)+1
    a = circuit.coefficients(L)
    f = circuit.reconstruct(L)
    h = []
    for i in range(2*L-1):
        h.append((f[i]-sum(h[-2:]))%3)
    assert circuit.mul(h,[1,1,1]) == f
    stream = [1]
    coeffs = []
    for i in range(N):
        coeffs.append(tuple(stream+[0]*(len(h)-1-len(stream))))
        stream = circuit.rem([0]+stream,h)
    assert stream == [1]
    trace = [v[0] for v in coeffs]
    assert trace[0]==1 and cycle_rejects_all_proper_orders(trace)
    assert all(sequence(L,a,lambda j: trace[j%N],i)==0 for i in range(N))
    tests = [lambda _: 1, lambda i: i%3]
    tests.extend(lambda i, j=j: coeffs[i%N][j] for j in range(len(h)-1))
    cols = []
    for t in tests:
        cols.append(frame(L,a,t,0))
        for k in [0,1,2,3,N-1,N,2*N-1,3*N-1]:
            assert sequence(L,a,t,k)==0
            assert circuit.apply_label(L,frame(L,a,t,k))==frame(L,a,t,k+1)
    assert rank3(cols)==2*L
    print(f"L={L} N={N} rank={2*L} exact frame transitions={8*len(tests)}")

if __name__=="__main__":
    for L in range(2,4):
        exhaustive(L)
    for L in range(2,11):
        verify(L)
    print("All finite diagnostics passed. Lean verification is separate.")
