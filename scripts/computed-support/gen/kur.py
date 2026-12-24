# Kurihara numbers delta_n = sum_{a in (Z/n)^x} prod_{l|n} log_l(a) * [a/n]^+  mod p
import cypari2,sys,itertools
pari=cypari2.Pari(); pari.allocatemem(4*10**9)
coef=eval(sys.argv[1]); p=int(sys.argv[2]); nl=int(sys.argv[3]); Lmax=int(sys.argv[4]); depth=int(sys.argv[5]) if len(sys.argv)>5 else 2
E=pari.ellinit(coef); N=int(pari.ellglobalred(E)[0])
pari('E=ellinit(%s); [M,xpm]=msfromell(E,1);'%str(coef))
K=[l for l in range(3,Lmax) if pari.isprime(l) and N%l and (l-1)%p==0 and (l+1-int(pari.ellap(E,l)))%p==0]
K=K[:nl]; print('p',p,'Kurihara primes',K,flush=True)
def sym(a,n): return pari(f'mseval(M,xpm,[{a}/{n},oo])')
def logs(l):
    g=pari.znprimroot(l); return {a:int(pari.znlog(pari.Mod(a,l),g))%p for a in range(1,l)}
LG={l:logs(l) for l in K}
def delta(ls):
    n=1
    for l in ls: n*=l
    tot=pari(0)
    for a in range(1,n):
        if any(a%l==0 for l in ls): continue
        w=1
        for l in ls: w=w*LG[l][a%l]%p
        if w: tot+=w*sym(a,n)
    den=int(pari.denominator(tot)); num=int(pari.numerator(tot))
    if den%p==0: return 'den'
    return num*pow(den,-1,p)%p
for l in K: print('delta',l,delta([l]),flush=True)
if depth>=2:
    for l1,l2 in itertools.combinations(K,2):
        d=delta([l1,l2]); print('delta',l1,l2,d,flush=True)
        if d not in (0,'den'): print('NONZERO at',l1,l2,flush=True); break
if depth>=3:
    for c in itertools.combinations(K,3):
        d=delta(list(c)); print('delta',c,d,flush=True)
        if d not in (0,'den'): print('NONZERO at',c,flush=True); break
