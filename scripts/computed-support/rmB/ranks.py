import cypari2,ast,sys
pari=cypari2.Pari(); pari.allocatemem(10**9)
recs={}
for line in open('scan.txt'):
    if line.startswith('{'):
        d=ast.literal_eval(line[:line.rindex('}')+1]); recs[(d['N'],d['a'])]=d
good=0
for d in recs.values():
    r=pari('my(E=ellinit(%s),R=ellrank(E,3)); [R[1],R[2]]'%d['a'])
    lo,hi=int(r[0]),int(r[1])
    ok = lo==d['r']
    good+=ok
    print(d['N'],d['a'],'r_an',d['r'],'rank bounds',lo,hi,'OK' if ok else 'CHECK',flush=True)
print('rank lower bound (points found) = analytic rank for',good,'of',len(recs))
