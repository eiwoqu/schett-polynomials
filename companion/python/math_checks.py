"""Independent exact spot checks of the final manuscript; not a universal proof."""
from functools import lru_cache
from pathlib import Path
from math import comb, factorial
import hashlib, json, sys
import sympy as S

HERE = Path(__file__).resolve().parent
rho,z,x,U,V,W=S.symbols('rho z x U V W')

@lru_cache(None)
def forest(a,b,last=1):
    if a==b==0:
        return ((),)
    out=[]
    for label in range(last,3):
        for aa in range(a+1):
            for bb in range(b+1):
                if aa+bb==0 or (label==1 and aa==0) or (label==2 and (aa or bb==0)):
                    continue
                for child in tree(label,aa,bb):
                    for rest in forest(a-aa,b-bb,label):
                        out.append((child,)+rest)
    return tuple(out)

@lru_cache(None)
def tree(label,a,b):
    if label==1:
        return tuple((1,ch) for ch in forest(a-1,b)) if a else ()
    return tuple((2,ch) for ch in forest(0,b-1,2)) if a==0 and b else ()

def stats(t,depth=0):
    ee=oe=0
    if len(t[1])%2==0:
        if depth%2: oe=1
        else: ee=1
    for child in t[1]:
        e,o=stats(child,depth+1); ee+=e; oe+=o
    return ee,oe

def original(a,b):
    ans={}
    for children in forest(a,b):
        ee,oe=stats((0,children))
        i,j=ee//2,oe//2
        ans[i]=ans.get(i,0)+x**j
    return {i:S.expand(q) for i,q in ans.items()}

def functional(n,p,poly):
    if n<0: return S.Integer(0)
    pp=S.Poly(S.expand(poly),z)
    return S.expand(sum(v*S.rf(p,(n-k[0])//2)/S.factorial((n-k[0])//2)
         for k,v in pp.terms() if k[0]<=n and (n-k[0])%2==0))

def side(a):
    A,alpha=divmod(a,2)
    if alpha:
        P=S.chebyshevu(A,1+x/2)+(S.chebyshevu(A-1,1+x/2) if A else 0)
        f=(P+2*x*S.diff(P,x))/a
    else:
        P=2*S.chebyshevt(A,1+x/2)
        f=2*S.diff(P,x)/a
    return A,alpha,S.Poly(S.expand(P),x),S.Poly(S.expand(f),x)

def hom_source(K,phi,P):
    return S.expand(sum(phi.nth(ell)*P.nth(j)*P.nth(K-ell-j)*2**(K-ell)
       *W**ell*U**j*V**(K-ell-j)
       for ell in range(phi.degree()+1) for j in range(K-ell+1)))

def check_source(a,b,i,Q):
    n=a+b; eps=n%2; d=n//2-i; R=d+eps
    if d<0 or R==0:
        assert Q==0
        return 'impossible'
    A,alpha,P,f=side(a); beta=2*i+1-eps
    t0=(alpha+b)//2; delta=t0+eps-alpha
    az=rho+z; bz=1+rho*z; N=S.expand(az*bz)
    if beta:
        r=max(0,i-delta); K=A-r; gamma=max(delta-i,0); kappa=gamma+alpha
        c=t0+i-r; c0=t0+i-alpha; p=2*(K+kappa)
        phi=S.Poly(sum(comb(c0+r+ell,beta-1)*f.nth(r+ell)*x**ell
                  for ell in range(f.degree()-r+1)),x)
        F=hom_source(K,phi,P)
        om=S.symbols('omega')
        G=S.expand(F.subs({U:az**2,V:bz**2,W:2*(z+om)*N},simultaneous=True))
        H=S.expand(N**kappa*G.subs(om,0))
        J0=S.cancel(N**(kappa-1)*(gamma*G.subs(om,0)+z*S.diff(G,om).subs(om,0)))
        Y=beta*functional(c,p,H)+rho*functional(c,p-1,J0)-4*functional(c-2,p+1,N*J0)
        target=a*beta*2**K*rho**eps*Q.subs(x,rho**2)
        assert S.expand(Y-target)==0,(a,b,i,'positive raw')
        assert K+kappa==R and phi.degree()==K+alpha-1
        assert c==min(t0+i,b) and beta==c-kappa+2*r+1
        assert phi.degree()<=p//2
        return 'positive'
    K=A; c=t0; p=2*(A+c+1)
    F=hom_source(K,f,P)
    G=S.expand(F.subs({U:az**2,V:bz**2,W:2*z*N},simultaneous=True))
    # Raw JN = rho*g - 4*z^2*N/g, avoiding division by N.
    Y0=rho*functional(c,p-1,N**c*G)-4*functional(c-2,p+1,N**(c+1)*G)
    target=a*2**A*rho*Q.subs(x,rho**2)
    assert S.expand(Y0-target)==0,(a,b,i,'zero raw')
    if c:
        NG=S.expand(N*G)
        diff=S.expand(N**c*((1-z**2)*S.diff(NG,z)+4*(A+1)*z*NG))
        differential=functional(c-1,p+1,diff)/c
        assert S.expand(differential-Y0)==0,(a,b,i,'zero differential')
        assert S.degree(diff,z)<2*(p+1)
    else:
        assert S.expand(Y0-rho*F.subs({U:rho**2,V:1,W:0}))==0
    return 'zero'

def kernel_identities():
    M,n,e,xx,a,b,c,r=S.symbols('M n e xx a b c r', nonzero=True)
    L=M-e; D=L-1; h=n+e; g=1+xx**2
    ap=(M*b-(h+1)*a)/xx
    bp=(-(h+1)*a/xx+(M/xx+D*xx)*b+D*c)/g
    cp=(-(h+1)*a+(e+1)*b+D*xx*c)/g
    def deriv(f):
        return S.diff(f,xx)+S.diff(f,a)*ap+S.diff(f,b)*bp+S.diff(f,c)*cp
    UU=M*(xx*b-c)-L*xx*a; VV=M*(b+xx*c)-e*a
    SS=h*a*VV-UU*(ap+M*c)
    EE=h*h*g*L*a*a-h*g*UU*ap-2*h*xx*UU*a+UU*UU
    AA=2*h*h+L*(h-2)-h
    qform=M*h*h*g*a*b+M*M*(h-1)*(xx*b-c)**2-M*xx*AA*a*(xx*b-c)-(M*h*h+L*(h+L)*xx**2)*a*a
    assert S.factor(h*SS-EE-qform)==0
    assert S.factor(deriv(UU)-h*L*a)==0
    assert S.factor(deriv(VV)-L*(ap+M*c))==0
    R=r*r
    null=M*((1+R)*xx**2-r**3*xx+1-R)+n*(-R**2+2*r**3*xx+R*xx**2+R)+(e+1)*(-R**2+3*r**3*xx+R+2*r*xx)
    assert S.factor((xx*g*deriv(a*b+c*c)).subs({a:-R,b:1,c:r})-null)==0
    return 4

def main():
    counts={'positive':0,'zero':0,'impossible':0}; trees=0; cases=0
    for a in range(1,6):
        for b in range(1,6):
            if a+b>7: continue
            qq=original(a,b); trees+=len(forest(a,b))
            for i in range((a+b)//2+2):
                branch=check_source(a,b,i,qq.get(i,S.Integer(0)))
                counts[branch]+=1; cases+=1
    ids=kernel_identities()
    output={'status':'PASS','warning':'Finite exact checks support, but do not prove, universal statements.',
      'original_tree_bound':'1<=a,b<=5; a+b<=7; 0<=i<=floor((a+b)/2)+1',
      'tree_count':trees,'slice_cases':cases,'branches':counts,'symbolic_kernel_identities':ids,
      'manuscript_sha256':hashlib.sha256((HERE.parents[1]/'manuscript.tex').read_bytes()).hexdigest()}
    print(json.dumps(output,indent=2))

if __name__=='__main__': main()
