# p-adic BSD ratio by Riemann sums (avoids mspadicinit). Compare across p to calibrate the
# modular-symbol normalisation (a rational constant independent of p).
import cypari2,sys,time
pari=cypari2.Pari(); pari.allocatemem(6*10**9)
coef=sys.argv[1]; ps=[int(x) for x in sys.argv[2].split(',')]; n=int(sys.argv[3])
pari('E=ellinit(%s); [M,xpm]=msfromell(E,1); G=ellsaturation(E,ellrank(E)[4],100); r=#G; N=30;'%coef)
for p in ps:
    t=time.time()
    out=pari('''
my(p=%d,n=%d,K=r,ap=ellap(E,p), al=polrootspadic(x^2-ap*x+p,p,N), alpha=0, pn=p^n, pn1=p^(n-1), lg=log(1+p+O(p^N)), S=vector(K+1,k,0));
for(i=1,#al,if(valuation(al[i],p)==0,alpha=al[i]));
for(a=1,pn-1, if(a%%p,
  my(m = alpha^(-n)*mseval(M,xpm,[a/pn,oo]) - alpha^(-n-1)*mseval(M,xpm,[a/pn1,oo]));
  my(u = a+O(p^N), s = log(u/teichmuller(u))/lg, b=1);
  for(k=0,K, S[k+1]+=m*b; b=b*(s-k)/(k+1))));
my(R=ellpadicregulator(E,p,8,G), e=(1-1/alpha)^2);
[S, S[K+1]/(e*R), S[K+1]/(e*R)*lg^K]'''%(p,n))
    S,r1,r2=out
    print('p',p,'n',n,'vals',[pari.valuation(c,p) if not pari('%s==0'%c) else 'inf' for c in S],
          '\n   L*/(eps Reg) =',r1,'\n   L*/(eps Reg) * log(1+p)^r =',r2,' (%.0fs)'%(time.time()-t),flush=True)
