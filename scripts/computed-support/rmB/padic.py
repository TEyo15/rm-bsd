import cypari2,sys
pari=cypari2.Pari(); pari.allocatemem(int(sys.argv[4]) if len(sys.argv)>4 else 10**9)
coef=sys.argv[1]; ps=[int(x) for x in sys.argv[2].split(',')]; n=int(sys.argv[3]) if len(sys.argv)>3 else 6
pari('E=ellinit(%s); [M,xpm]=msfromell(E,1);'%coef)
for p in ps:
    try:
        s=pari('Mp=mspadicinit(M,%d,%d); mu=mspadicmoments(Mp,xpm); mspadicseries(mu)'%(p,n))
        ser=pari('Vec(mspadicseries(mu))')
        vals=[pari('valuation(%s,%d)'%(c,p)) if str(c)!='0' else 'inf' for c in ser]
        print(p,'ap=',pari('ellap(E,%d)'%p),'coef p-valuations:',vals[:6],flush=True)
        print('   ',s,flush=True)
    except Exception as e:
        print(p,'err',e,flush=True)
