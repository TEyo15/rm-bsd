# Numerical modular symbols lambda(a/m) for gcd(m,N)=1 via W_N and an FFT over n mod m,
# then the Mazur-Tate-Teitelbaum p-adic L-series by Riemann sums and the p-adic BSD ratio.
import cypari2, numpy as np, sys, time
from fractions import Fraction
pari=cypari2.Pari(); pari.allocatemem(4*10**9)
coef=sys.argv[1]; ps=[int(x) for x in sys.argv[2].split(',')]; n=int(sys.argv[3])
pari('E=ellinit(%s); Nc=ellglobalred(E)[1]; eps=-ellrootno(E); G=ellsaturation(E,ellrank(E)[4],100); r=#G;'%coef)
N=int(pari('Nc')); eps=int(pari('eps')); r=int(pari('r'))
Om=float(pari('real(E.omega[1])'))
print('N',N,'W_N eigenvalue',eps,'rank',r,flush=True)
def symbols(m):
    y=1.0/(m*np.sqrt(N)); nmax=int(m*np.sqrt(N)*6.2)+10
    an=np.array([int(t) for t in pari.ellan(pari('E'),nmax)],dtype=np.float64)
    nn=np.arange(1,nmax+1,dtype=np.float64)
    b=an/nn*np.exp(-2*np.pi*nn*y)
    B=np.zeros(m); np.add.at(B,(np.arange(1,nmax+1)%m),b)
    D=np.fft.ifft(B)*m   # D[k]=sum_j B_j e^{2 pi i jk/m}
    lam={}
    for a in range(m):
        if np.gcd(a,m)!=1: continue
        cp=pow(a*N,-1,m)
        lam[a]=-D[a%m]+eps*D[(-cp)%m]
    return lam
t=time.time()
for p in ps:
    out={}
    for k in (n,n-1):
        L=symbols(p**k)
        out[k]={a:(L[a].real/Om) for a in L}
    # rationalise: values should lie in (1/den)Z with small den
    vals=[v for d in out.values() for v in d.values()]
    best=None
    for den in (1,2,4,8,3,6,12,24):
        err=max(abs(v*den-round(v*den)) for v in vals)
        if err<1e-6: best=den; break
    print('p',p,'symbols at levels',p**n,p**(n-1),'rational with denominator',best,'max dev',
          min(max(abs(v*d-round(v*d)) for v in vals) for d in (1,2,4,8)),' (%.0fs)'%(time.time()-t),flush=True)
    if best is None: continue
    tab={k:{a:Fraction(round(v*best),best) for a,v in out[k].items()} for k in out}
    # pass to PARI as vectors indexed by a
    pn=p**n; pn1=p**(n-1)
    vn='['+','.join(str(tab[n].get(a,0)) for a in range(pn))+']'
    vn1='['+','.join(str(tab[n-1].get(a,0)) for a in range(pn1))+']'
    res=pari('''
my(p=%d,n=%d,K=r+1,NN=30,ap=ellap(E,p),al=polrootspadic(x^2-ap*x+p,p,NN),alpha=0,pn=p^n,pn1=p^(n-1),lg=log(1+p+O(p^NN)),S=vector(K+1,k,0),Vn=%s,Vn1=%s);
for(i=1,#al,if(valuation(al[i],p)==0,alpha=al[i]));
for(a=1,pn-1, if(a%%p,
  my(m = alpha^(-n)*Vn[a+1] - alpha^(-n-1)*Vn1[(a%%pn1)+1]);
  my(u = a+O(p^NN), s = log(u/teichmuller(u))/lg, b=1);
  for(k=0,K, S[k+1]+=m*b; b=b*(s-k)/(k+1))));
my(R=ellpadicregulator(E,p,8,G), e=(1-1/alpha)^2);
[ap, apply(c->if(c==0,"inf",valuation(c,p)),S), S[r+1]/(e*R)*lg^r]'''%(p,n,vn,vn1))
    print('   ap',res[0],'valuations of T^0..T^%d:'%(r+1),res[1],'\n   L*/(eps Reg) log(1+p)^r =',res[2],flush=True)
