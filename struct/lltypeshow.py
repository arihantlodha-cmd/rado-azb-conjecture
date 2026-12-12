import sys
exec(open('lltype.py').read().split('D = int(sys.argv[1])')[0].replace('return I.solve()', 'r = I.solve(); return (r, I.f, I.psi) if r else (False, None, None)'))
D = int(sys.argv[1])
for m, T in zip(map(int, sys.argv[2::2]), map(int, sys.argv[3::2])):
    r, f, psi = sat(D, T, m)
    print(f"m={m} T={T}: f=", "".join(map(str, f)) if r else "UNSAT", " psi[1..2D]=", "".join(map(str, psi[1:2*D+1])) if r else "")
