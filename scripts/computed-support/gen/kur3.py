import cypari2,sys,time
pari=cypari2.Pari(); pari.allocatemem(10**9)
coef=sys.argv[1]; p=int(sys.argv[2]); ls=[int(x) for x in sys.argv[3].split(',')]
pari('E=ellinit(%s); [M,xpm]=msfromell(E,1);'%coef)
n=1
for l in ls: n*=l
pari('p=%d; n=%d; ls=%s;'%(p,n,str(ls)))
pari('LG=vector(#ls,j,my(l=ls[j],g=znprimroot(l));vector(l-1,a,znlog(Mod(a,l),g)%p));')
t=time.time()
v=pari('my(s=0);for(a=1,n-1,if(gcd(a,n)==1,my(w=prod(j=1,#ls,LG[j][a%ls[j]])%p);if(w,s+=w*mseval(M,xpm,[a/n,oo]))));s')
num,den=int(pari.numerator(v)),int(pari.denominator(v))
print('p',p,'ls',ls,'delta mod p =', (num*pow(den,-1,p))%p if den%p else 'den', 'time %.0fs'%(time.time()-t),flush=True)
