# tame height from exact denominators: h_l(R) = log_g(unit_l(d(nR)))/n^2, nR = O mod l and nR in E^0 at bad primes (minimal model)
import cypari2
pari=cypari2.Pari(); pari.allocatemem(4*10**9)
def tame_h(E,R,l,g,mult,Q):
    El=pari.ellinit(E[:5],l)
    Rl=[pari.Mod(pari.numerator(R[0]),l)/pari.denominator(R[0]),pari.Mod(pari.numerator(R[1]),l)/pari.denominator(R[1])]
    o=int(pari.ellorder(El,Rl))
    n=int(pari.lcm(o,mult))
    S=pari.ellmul(E,R,n)
    if str(S)=='[0]': return None
    den=pari.denominator(S[0]); d=int(pari.sqrtint(den)); assert d*d==int(den)
    v=0
    while d%l==0: d//=l; v+=1
    u=d%l
    return (int(pari.znlog(u,pari.Mod(g,l)))*pow(n*n,-1,Q))%Q, n
if __name__=='__main__':
    E=pari.ellinit([0,0,0,-41**2,0]); P1=pari('[-9,120]'); P2=pari('[841,24360]')
    for l in [13,19,37,43]:
        g=int(pari.znprimroot(l)); Q=3 if l%3==1 else None
        print(l,'h(2P1)',tame_h(E,P1,l,g,2*4,3), 'h(P1) mult 8 (=h of P1 in E0 sense)')
