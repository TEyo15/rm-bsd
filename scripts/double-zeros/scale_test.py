# Joint test of the Tunnell 2-adic excess v(n) = v_2(a(n)) - (w+1) against the Monsky 2-Selmer rank s(n),
# for all squarefree n <= N with n = 1,2,3 mod 8 (sign +1). BSD (rank 0, #Sha[2^inf] = 4^v, dim Sha[2] = s) predicts:
#   s even;  v >= s/2;  v = 0 <=> s = 0;  a(n) = 0 => s >= 2.
import sys, numpy as np, collections
sys.path.insert(0, '/mnt/project-files/rm-synthesis/bsd/round2')
N = int(sys.argv[1])
def rep2(a, b, M):
    r = np.zeros(M+1, dtype=np.int64); X = int((M/a)**0.5)+1
    for x in range(-X, X+1):
        t = a*x*x
        if t > M: continue
        Y = int(((M-t)/b)**0.5)+1; ys = np.arange(-Y, Y+1); v = t + b*ys*ys; v = v[v <= M]
        np.add.at(r, v, 1)
    return r
def add_z(r, c, M):
    R = r.copy(); z = 1
    while c*z*z <= M: s = c*z*z; R[s:] += 2*r[:M+1-s]; z += 1
    return R
r21 = rep2(2, 1, N); A = add_z(r21, 8, N); B = add_z(r21, 32, N)
M2 = N//2; r41 = rep2(4, 1, M2); C = add_z(r41, 8, M2); D = add_z(r41, 32, M2)
spf = np.zeros(N+1, np.int64)
for p in range(2, N+1):
    if spf[p] == 0:
        spf[p::p][spf[p::p] == 0] = p
def factor(n):
    f = []
    while n > 1:
        p = int(spf[n]); e = 0
        while n % p == 0: n //= p; e += 1
        f.append((p, e))
    return f
def leg(a, p): return 1 if pow(a % p, (p-1)//2, p) == p-1 else 0
def rank_f2(rows, nc):
    rk = 0
    for bit in reversed(range(nc)):
        piv = next((i for i in range(rk, len(rows)) if rows[i] >> bit & 1), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i] >> bit & 1: rows[i] ^= rows[rk]
        rk += 1
    return rk
def selmer(n, ps):
    m = len(ps)
    if m == 0: return 0
    E = [[leg(ps[j], ps[i]) if i != j else 0 for j in range(m)] for i in range(m)]
    for i in range(m): E[i][i] = sum(E[i]) % 2
    d = lambda l: [leg(l, p) for p in ps]
    d2, dm2, dm1 = d(2), d(-2), d(-1)
    rows = []
    def pack(bits): return int(''.join(map(str, bits)), 2)
    for i in range(m):
        TL = [d2[i] if j == i else 0 for j in range(m)]
        TR = [(E[i][j] + (d2[i] if j == i else 0)) % 2 for j in range(m)]
        rows.append(pack(TL + TR))
    for i in range(m):
        if n % 2:
            BL = [(E[i][j] + (dm2[i] if j == i else 0)) % 2 for j in range(m)]
            BR = [d2[i] if j == i else 0 for j in range(m)]
        else:
            BL = [(E[j][i] + (d2[i] if j == i else 0)) % 2 for j in range(m)]
            BR = [dm1[i] if j == i else 0 for j in range(m)]
        rows.append(pack(BL + BR))
    return 2*m - rank_f2(rows, 2*m)
joint = collections.Counter(); viol = collections.Counter(); ex = {}
for n in range(1, N+1):
    if n % 8 not in (1, 2, 3): continue
    f = factor(n)
    if any(e > 1 for p, e in f): continue
    ps = [p for p, e in f if p != 2]; w = len(ps)
    a = int(A[n] - 2*B[n]) if n % 2 else int(C[n//2] - 2*D[n//2])
    s = selmer(n, ps)
    if a == 0:
        joint[('zero', s)] += 1
        if s < 2: viol['a=0 but s<2'] += 1; ex.setdefault('a=0 but s<2', n)
        continue
    v = (abs(a) & -abs(a)).bit_length() - 1 - (w+1)
    joint[(v, s)] += 1
    if s % 2: viol['s odd'] += 1; ex.setdefault('s odd', n)
    if 2*v < s: viol['v < s/2'] += 1; ex.setdefault('v < s/2', n)
    if (v == 0) != (s == 0): viol['v=0 <=> s=0 fails'] += 1; ex.setdefault('v=0 <=> s=0 fails', n)
print(f"N = {N}: sign +1 squarefree n")
print("joint counts (v, s) [v = 'zero' means a(n)=0]:")
for k in sorted(joint, key=lambda t: (str(t[0]), t[1])): print("  ", k, joint[k])
print("violations of BSD predictions:", dict(viol), "first examples:", ex)
