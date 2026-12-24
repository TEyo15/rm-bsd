import cypari2,itertools,time
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
exec(open('kurscan.py').read().split("recs={}")[0].split("pari.allocatemem(2*10**9)")[1])
for a in ['[0,0,0,-2,5]','[0,-1,1,-6,12]']:
    pari('E=ellinit(%s); [M,xpm]=msfromell(E,1); N=ellglobalred(E)[1]; T=ellglobalred(E)[3]; ISO=ellisomat(E);'%a)
    print(a,'isogeny class size',pari('#ISO[1]'),'disc',pari('factor(E.disc)'),flush=True)
    done=False
    for p in [11,13,17,19,23,29]:
        ap=int(pari('ellap(E,%d)'%p))
        if int(pari('N%%%d'%p))==0 or ap%p in (0,1) or int(pari('T'))%p==0: continue
        ls=[int(l) for l in pari('select(l->l%%%d==1 && N%%l && (l+1-ellap(E,l))%%%d==0, primes(1500))'%(p,p))]
        for combo in sorted(itertools.combinations(ls[:10],2),key=lambda c:c[0]*c[1]):
            n=combo[0]*combo[1]
            if n>8*10**6: break
            v=pari('kurnum(M,xpm,%d,%s)'%(p,list(combo)))
            num,den=int(pari.numerator(v)),int(pari.denominator(v))
            if den%p: 
                val=(num*pow(den,-1,p))%p
                print(' p',p,combo,'delta',val,flush=True)
                if val: done=True; break
        if done: break
