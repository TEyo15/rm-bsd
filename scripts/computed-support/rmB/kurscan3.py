# Kurihara numbers at prime pairs (rank 2) / triples (rank 3) for the scanned curves
import cypari2,ast,sys,itertools,time
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
pari(r'''kurnum(M,xpm,p,ls)=
{ my(n=prod(j=1,#ls,ls[j]),LG,s=0);
  LG=vector(#ls,j,my(l=ls[j],g=znprimroot(l));vector(l-1,a,znlog(Mod(a,l),g)%p));
  for(a=1,n-1,if(gcd(a,n)==1,my(w=prod(j=1,#ls,LG[j][a%ls[j]])%p);if(w,s+=w*mseval(M,xpm,[a/n,oo]))));
  s;
}''')
recs={}
for line in open('scan.txt'):
    if line.startswith('{'):
        d=ast.literal_eval(line[:line.rindex('}')+1]); recs[(d['N'],d['a'])]=d
extra=[{'N':389,'a':'[0, 1, 1, -2, 0]','r':2,'tests':[(5,2,0),(7,2,0)]},{'N':5077,'a':'[0, 0, 1, -7, 6]','r':3,'tests':[(7,3,0),(11,3,0)]}]
todo=[extra[0]]+sorted(recs.values(),key=lambda d:d['N'])
if len(sys.argv)>1: todo=[d for d in todo if d['r']==int(sys.argv[1])]
for d in todo:
    t=time.time()
    pari('E=ellinit(%s); [M,xpm]=msfromell(E,1); N=ellglobalred(E)[1]; T=ellglobalred(E)[3];'%d['a'])
    done=False
    for (p,o,v) in d['tests']:
        ap=int(pari('ellap(E,%d)'%p)); tam=int(pari('T'))
        if ap%p==1 or tam%p==0 or p<5:
            print(d['N'],'p',p,'skipped (anomalous or Tamagawa)',flush=True); continue
        ls=[int(l) for l in pari('select(l->l%%%d==1 && N%%l && (l+1-ellap(E,l))%%%d==0, primes(400))'%(p,p))]
        r=d['r']; tried=0
        for combo in sorted(itertools.combinations(ls[:9 if r==2 else 8],r),key=lambda c:c[0]*c[1]*(c[2] if len(c)>2 else 1)):
            n=1
            for l in combo: n*=l
            if n>(3*10**6 if r==2 else 1.5*10**7): continue
            v=pari('kurnum(M,xpm,%d,%s)'%(p,list(combo)))
            num,den=int(pari.numerator(v)),int(pari.denominator(v))
            if den%p==0: print(d['N'],'p',p,combo,'denominator divisible by p',flush=True); continue
            val=(num*pow(den,-1,p))%p; tried+=1
            if val:
                print({'N':d['N'],'a':d['a'],'r':r,'p':p,'ls':combo,'delta':val,'tried':tried,'sec':int(time.time()-t)},flush=True)
                done=True; break
        if done: break
        print(d['N'],'p',p,'no nonzero value among',tried,flush=True)
    if not done: print('UNRESOLVED',d['N'],d['a'],flush=True)
