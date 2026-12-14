"""Numerical cross-check with actual complex gates in the charge basis."""
import os,sys
from pathlib import Path
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['MKL_NUM_THREADS']='1'
sys.path.insert(0,str(Path(__file__).resolve().parent))
import numpy as np
from circuit import recipe,apply_label
from itertools import product
from collections import Counter

w=np.exp(2j*np.pi/3)
B=np.array([[1,0,0],[0,1,1],[0,1,-1]],complex)/np.sqrt(2)
B[0,0]=1
F=w**np.outer(range(3),range(3))/np.sqrt(3)
def check(x,name):
    if not x:raise ArithmeticError(name)
def unitary(label):
    a=int(label[1])
    if label[0]=='E':
        A=np.diag([w**((2*a*x*x)%3) for x in range(3)])@F
        return B.conj().T@A@B
    V=np.kron(B,B)
    A=np.zeros((9,9),complex)
    for x,y in product(range(3),repeat=2):A[3*y+(x+a*y)%3,3*x+y]=1
    return V.conj().T@A@V

def operator(L):
    U=np.eye(3**L,dtype=complex)
    for layer in recipe(L):
        for g in layer:
            i=g['sites'][0]
            A=unitary(g['label'])
            U=np.einsum('ab,ubv->uav',A,U.reshape(3**i,len(A),-1),optimize=True).reshape(U.shape)
    return U

def weyl(v):
    A=np.array([[1]],complex)
    for x,z in zip(v[:len(v)//2],v[len(v)//2:],strict=True):
        X=np.roll(np.eye(3),x,axis=0)
        Z=np.diag([w**(z*j) for j in range(3)])
        A=np.kron(A,B.conj().T@(w**((2*x*z)%3)*X@Z)@B)
    return A

def maxabs(X):return np.max(np.abs(X))
def run(L):
    N=3**(L-1)+1
    D=(3**L+1)//2
    U=operator(L)
    charges=np.array([s.count(2)%2 for s in product(range(3),repeat=L)])
    check(maxabs(U.conj().T@U-np.eye(len(U)))<1e-11,'unitary')
    check(maxabs(U[charges[:,None]!=charges[None,:]])<1e-11,'sector conservation')
    if L<=4:
        for v in np.eye(2*L,dtype=int).tolist():
            check(maxabs(U@weyl(v)@U.conj().T-weyl(apply_label(L,v)))<1e-10,'Weyl conjugation')
    for chi in (0,1):
        indices=np.flatnonzero(charges==chi)
        V=U[np.ix_(indices,indices)]
        vals,T=np.linalg.eig(V)
        check(maxabs(T.conj().T@T-np.eye(len(vals)))<1e-8,'orthogonality')
        check(maxabs(V@T-T*vals)<1e-9,'eigenvectors')
        check(len(vals)==D-chi,'dimension')
        angles=np.sort(np.angle(vals)/(2*np.pi))
        gaps=np.diff(np.r_[angles,angles[0]+1])
        ticks=np.rint(3*N*gaps).astype(int)
        check(min(ticks)>0 and sum(ticks)==3*N and maxabs(ticks-3*N*gaps)<1e-8,'simple grid')
        check(not np.any((ticks==2)&(np.roll(ticks,1)==2)),'adjacent twos')
        if chi==1:continue
        num=sum(abs(gaps*D-1)>=(1/4-1e-10))
        check(2*num>=D and num==N-1,'gap criterion')
        # Compare with the stronger distribution in the analytical note.
        check(Counter(ticks)==Counter({1:N//2-1,2:N//2,3:N//2-1,4:1}),'histogram')
        print('L',L,'D',D,'tick_counts',dict(sorted(Counter(map(int,ticks)).items())),
              'deviating',int(num),'of',D,'max_grid_error',format(maxabs(ticks-3*N*gaps),'.2g'))
        if L<=6:
            # Trace-norm duality covers the entire norm ball at the chosen sites.
            full=np.zeros((3**L,D),complex)
            full[indices,:]=T
            from itertools import combinations
            for ell in range(1,3 if L<=4 else 2):
                worst=0.
                for sites in combinations(range(L),ell):
                    axes=list(sites)+[a for a in range(L) if a not in sites]+[L]
                    blocks=full.reshape([3]*L+[D]).transpose(axes).reshape(3**ell,-1,D)
                    A=np.einsum('asi,bsj->ijab',blocks.conj(),blocks,optimize=True)
                    avg=np.einsum('iiab->ab',A)/D
                    ix=np.arange(D)
                    A[ix,ix]-=avg
                    worst=max(worst,float(np.linalg.svd(A,compute_uv=False).sum(axis=-1).max()))
                bound=2 if L<=5*ell else 3**ell*((9*(N-1)/N**2)**.25+1/(3**L+1))
                check(worst<=bound+1e-10,'uniform bound')
                print('  support size',ell,'largest error by trace duality',format(worst,'.8f'))
def main():
    for L in range(2,7):run(L)
    print('PASS dense circuit checks.')
if __name__=='__main__':main()
