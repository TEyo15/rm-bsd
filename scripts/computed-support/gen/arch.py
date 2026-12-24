import cypari2; pari=cypari2.Pari(); pari.allocatemem(2*10**9)
for name,c in [('389a1',[0,1,1,-2,0]),('5077a1',[0,0,1,-7,6])]:
    E=pari.ellinit(c); ar=pari.ellanalyticrank(E); r=int(ar[0]); Lr=ar[1]
    G=pari.ellsaturation(E,pari.ellrank(E)[3],100)
    Reg=pari.matdet(pari.ellheightmatrix(E,G)); bsd=pari.ellbsd(E); w1=E.omega()[0]
    tam=int(pari.ellglobalred(E)[2]); tors=int(pari.elltors(E)[0]); comps=2 if E.disc()>0 else 1
    Lval=Lr/pari.factorial(r)
    print(name,'r',r,'L^(r)/r!',Lval,'Reg_PARI',Reg,'Sha_an',Lval/(bsd*Reg),'comps',comps,'tam',tam,'tors',tors)
    print('   kappa_inf = (L^(r)/r!)/(w1*Reg_S) =', Lval/(w1*Reg/2**r), '  predicted 2^r*comps*tam/tors^2 =', 2**r*comps*tam/tors**2)
