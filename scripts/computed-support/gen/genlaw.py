# Tame-level integral law test for a general curve: c_r(l) == kappa * #E(F_l) * det H_l  mod q^e  (q^e || l-1)
# tame height: h(R) = log_g(-a/b mod l)/n^2, nR = (a/d^2, b/d^3), n = lcm(ord_l R, Tamagawa exponent)
import cypari2,sys,itertools,pickle
from math import comb
pari=cypari2.Pari(); pari.allocatemem(6*10**9)
coef=eval(sys.argv[1]); Lmin=int(sys.argv[2]); Lmax=int(sys.argv[3]); tag=sys.argv[4]
E=pari.ellinit(coef); N=int(pari.ellglobalred(E)[0])
r=int(pari.ellanalyticrank(E)[0])
gens=pari.ellsaturation(E,pari.ellrank(E)[3],100) if len(sys.argv)<6 else pari(sys.argv[5])
gens=list(gens)[:r]
print('N',N,'analytic rank',r,'gens',gens,flush=True)
gr=pari.ellglobalred(E); tam=[int(row[3]) for row in pari.ellglobalred(E)[4]] if 0 else None
red=pari.ellglobalred(E); mult=1
for i in range(len(red[3][0]) if len(red[3])>0 else 0): pass
fac=pari.factor(N)
for i in range(len(fac[0])):
    q=int(fac[0][i]); lr=pari.elllocalred(E,q); mult=int(pari.lcm(mult,int(lr[3])))
print('Tamagawa exponent bound',mult,flush=True)
pari('E=ellinit(%s); [M,xpm]=msfromell(E,1);'%str(coef))
idx=list(range(r)); pts={}
for i in idx: pts[(i,)]=gens[i]
for i,j in itertools.combinations(idx,2): pts[(i,j)]=pari.elladd(E,gens[i],gens[j])
out=[]
for l in range(Lmin,Lmax):
    if not pari.isprime(l) or N%l==0 or l<5: continue
    NE=l+1-int(pari.ellap(E,l)); g=int(pari.znprimroot(l))
    fl=pari.factor(l-1); Qs={}
    for i in range(len(fl[0])):
        q=int(fl[0][i]); e=int(fl[1][i])
        if q==2 or NE%q==0: continue
        Qs[q]=q**e
    if not Qs: continue
    El=pari.ellinit(coef,l); raw={}; ok=True
    for k,R in pts.items():
        if int(pari.denominator(R[0]))%l==0: ok=False;break
        Rl=[pari.Mod(pari.numerator(R[0]),l)/pari.denominator(R[0]),pari.Mod(pari.numerator(R[1]),l)/pari.denominator(R[1])]
        o=int(pari.ellorder(El,Rl)); n=int(pari.lcm(o,mult))
        S=pari.ellmul(E,R,n); a=int(pari.numerator(S[0])); b=int(pari.numerator(S[1]))
        if a%l==0 or b%l==0: ok=False;break
        raw[k]=(int(pari.znlog((-a*pow(b,-1,l))%l,pari.Mod(g,l))),n)
    if not ok: continue
    ms=[pari(f'mseval(M,xpm,[{a}/{l},oo])') for a in range(1,l)]
    den=int(pari.denominator(pari.vector(len(ms),ms)))
    m=[int(x*den) for x in ms]; ks=[int(pari.znlog(pari.Mod(a,l),pari.Mod(g,l))) for a in range(1,l)]
    C=[sum(mi*comb(k,j) for mi,k in zip(m,ks)) for j in range(r+1)]
    res={}
    for q,Q in Qs.items():
        if den%q==0 or any(n%q==0 for (_,n) in raw.values()): continue
        h={k:(v*pow(n*n,-1,Q))%Q for k,(v,n) in raw.items()}
        H=[[0]*r for _ in range(r)]
        for i in idx: H[i][i]=h[(i,)]
        for i,j in itertools.combinations(idx,2):
            H[i][j]=H[j][i]=(h[(i,j)]-h[(i,)]-h[(j,)])*pow(2,-1,Q)%Q
        det=int(pari.matdet(pari.matrix(r,r,[H[i][j] for i in range(r) for j in range(r)])))%Q
        low=[c%Q for c in C[:r]]; cr=C[r]%Q; rhs=NE*det%Q
        kap=(cr*pow(rhs,-1,Q))%Q if rhs%q else None
        res[q]=(Q,low,cr,rhs,kap)
    out.append((l,NE,den,res))
    print(l,'#E',NE,'den',den,res,flush=True)
pickle.dump(out,open(f'law_{tag}.pkl','wb'))
