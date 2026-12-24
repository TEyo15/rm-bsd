# p-adic L-series (trivial Teichmuller branch) by Riemann sums of the Mazur-Tate-Teitelbaum measure
import cypari2,sys,time
pari=cypari2.Pari(); pari.allocatemem(10**9)
coef=sys.argv[1]; p=int(sys.argv[2]); n=int(sys.argv[3]); K=int(sys.argv[4]) if len(sys.argv)>4 else 6
pari('E=ellinit(%s); [M,xpm]=msfromell(E,1); p=%d; n=%d; K=%d; N=40;'%(coef,p,n,K))
t=time.time()
out=pari('''
my(ap=ellap(E,p), al=polrootspadic(x^2-ap*x+p,p,N), alpha=0, pn=p^n, pn1=p^(n-1), lg=log(1+p+O(p^N)), S=vector(K+1,k,0));
for(i=1,#al,if(valuation(al[i],p)==0,alpha=al[i]));
for(a=1,pn-1, if(a%p,
  my(m = alpha^(-n)*mseval(M,xpm,[a/pn,oo]) - alpha^(-n-1)*mseval(M,xpm,[a/pn1,oo]));
  my(u = a+O(p^N), s = log(u/teichmuller(u))/lg, b=1);
  for(k=0,K, S[k+1]+=m*b; b=b*(s-k)/(k+1))));
[ap, S]''')
ap,S=out
print('p',p,'n',n,'ap',ap,'time %.0fs'%(time.time()-t))
for k in range(len(S)):
    c=S[k]
    v=pari.valuation(c,p) if not pari('%s==0'%c) else 'inf'
    print(' T^%d: val %s  %s'%(k,v,str(c)[:70]))
