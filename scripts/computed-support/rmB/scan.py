# Find curves of analytic rank 2 and 3 with small conductor; test the route's hypotheses and the p-adic order
import cypari2,sys,time
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
NMAX2=int(sys.argv[1]); NMAX3=int(sys.argv[2]); A=int(sys.argv[3]); seed=sys.argv[4] if len(sys.argv)>4 else ''
pari(r'''lpord(E,M,xpm,p,n,K)=
{ my(N=30,ap=ellap(E,p),al,alpha=0,pn=p^n,pn1=p^(n-1),lg=log(1+p+O(p^N)),S=vector(K+1,k,0));
  al=polrootspadic(x^2-ap*x+p,p,N); for(i=1,#al,if(valuation(al[i],p)==0,alpha=al[i]));
  for(a=1,pn-1, if(a%p,
    my(m = alpha^(-n)*mseval(M,xpm,[a/pn,oo]) - alpha^(-n-1)*mseval(M,xpm,[a/pn1,oo]));
    my(u = a+O(p^N), s = log(u/teichmuller(u))/lg, b=1);
    for(k=0,K, S[k+1]+=m*b; b=b*(s-k)/(k+1))));
  for(k=0,K, if(S[k+1]!=0 && valuation(S[k+1],p) < n-k-1, return([k, valuation(S[k+1],p)])));
  [-1,0];
}''')
pari(r'''okprime(E,N,p)=
{ my(ap,F,isog,ram=0);
  if(N%p==0, return(0)); ap=ellap(E,p); if(ap%p==0, return(0));
  isog=ellisomat(E); \\ degrees of rational isogenies in the class
  if(type(isog)=="t_VEC" && #isog>=2, my(D=isog[2]); for(i=1,#D, for(j=1,#D, if(D[i,j]%p==0, return(0)))));
  F=factor(N); for(i=1,#F~, my(q=F[i,1]); if(F[i,2]==1 && valuation(E.disc,q)%p, ram=1));
  ram;
}
''')
seen=set(); found={2:[],3:[]}; t=time.time(); cnt=0
for a1 in (0,1):
 for a3 in (0,1):
  for a2 in (-1,0,1):
   for a4 in range(-A,A+1):
    for a6 in range(-A,A+1):
     if int(pari('#ellinit([%d,%d,%d,%d,%d])'%(a1,a2,a3,a4,a6)))==0: continue
     N=int(pari('ellglobalred(ellinit([%d,%d,%d,%d,%d]))[1]'%(a1,a2,a3,a4,a6)))
     if N>NMAX3: continue
     key=(N,str(pari('ellinit([%d,%d,%d,%d,%d]).j'%(a1,a2,a3,a4,a6))))
     if key in seen: continue
     seen.add(key)
     cnt+=1
     pari('E=ellminimalmodel(ellinit([%d,%d,%d,%d,%d]));'%(a1,a2,a3,a4,a6))
     w=int(pari('ellrootno(E)'))
     # cheap filter: rank-2 needs w=+1 and L(E,1)=0; rank 3 needs w=-1 and L'(E,1)=0
     r=int(pari('ellanalyticrank(E)[1]'))
     if r<2: continue
     if r==2 and N>NMAX2: continue
     coefs=str(pari('E[1..5]'))
     rec={'N':N,'a':coefs,'r':r}
     try: pari('[M,xpm]=msfromell(E,1);')
     except Exception as e:
        print('skip N',N,'msfromell',flush=True); continue
     res=[]
     for p in (5,7,11,13,17,19,23):
        if int(pari('okprime(E,%d,%d)'%(N,p))):
            o=pari('lpord(E,M,xpm,%d,4,%d)'%(p,r+2))
            if int(o[0])==-1: o=pari('lpord(E,M,xpm,%d,6,%d)'%(p,r+2))
            res.append((p,int(o[0]),int(o[1])))
            if len(res)>=2: break
     rec['tests']=res
     found[r].append(rec)
     print(rec,'%.0fs'%(time.time()-t),flush=True)
print('curves examined',cnt,'rank2',len(found[2]),'rank3',len(found[3]))
