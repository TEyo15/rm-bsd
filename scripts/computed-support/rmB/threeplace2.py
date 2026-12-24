import cypari2,sys
pari=cypari2.Pari(); pari.allocatemem(int(sys.argv[3]))
coef=sys.argv[1]; ps=[int(x) for x in sys.argv[2].split(',')]; n=int(sys.argv[4])
pari('E=ellinit(%s); G=ellsaturation(E,ellrank(E)[4],100);'%coef)
for p in ps:
    try:
        r=pari('B=ellpadicbsd(E,%d,%d)'%(p,n)); reg=pari('R=ellpadicregulator(E,%d,%d,G)'%(p,n))
        print(coef,'p',p,'order',pari('B[1]'),' Lp/Reg_p =',pari('B[2]/R'),flush=True)
    except Exception as e: print(coef,'p',p,'err',str(e)[:80],flush=True)
