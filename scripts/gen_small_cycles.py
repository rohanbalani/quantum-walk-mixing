"""Search for the chain certificates used in QuantumWalkMixing/SmallCycles.lean and print them
as Lean code.

For each odd n with 5 <= n <= 25 this computes
  * the power-basis coordinates of zeta^m (m < n) in Q(zeta_n), and for m >= phi(n) a combination
    of the relations sum_{j<p} zeta^(k + j n/p) = 0 (p prime, p | n) that proves them;
  * a short chain of integer weight vectors w_0, ..., w_N = -w_0 such that consecutive weights
    single out the same extreme monomial of some F_s (strictly, by a unique index k).

Lean re-checks everything (`decide +kernel`), so this script does not need to be trusted.
Requires python-flint (pip install python-flint). Deterministic (fixed random seeds).

Usage:  python scripts/gen_small_cycles.py > certificates.lean
"""
import flint, random
from fractions import Fraction
from collections import deque

def primes_of(n):
    ps=[]; m=n; p=2
    while p*p<=m:
        if m%p==0:
            ps.append(p)
            while m%p==0: m//=p
        p+=1
    if m>1: ps.append(m)
    return ps

def pb_rows(n):
    """P[m] = power-basis coordinates of zeta^m (m < n), reduced mod Phi_n."""
    Phi=[int(c) for c in flint.fmpz_poly.cyclotomic(n).coeffs()]
    d=len(Phi)-1
    P=[]; cur=[1]+[0]*(d-1)
    for _ in range(n):
        P.append(cur[:]); top=cur[-1]; cur=[0]+cur[:-1]
        if top: cur=[cur[i]-top*Phi[i] for i in range(d)]
    return d,P

def relations(n):
    """R_{p,k} = sum_{j<p} x^(k + j n/p), k < n/p, as dicts exponent->1."""
    rels=[]
    for p in primes_of(n):
        for k in range(n//p):
            rels.append(((p,k), [k+j*(n//p) for j in range(p)]))
    return rels

def solve_combo(n, d, P, m, rels):
    """Find rational a with x^m - sum_j P[m][j] x^j = sum a_r R_r (as vectors in Q^n)."""
    target=[Fraction(0)]*n; target[m]+=1
    for j in range(d): target[j]-=P[m][j]
    cols=[]
    for _,ex in rels:
        v=[Fraction(0)]*n
        for e in ex: v[e]+=1
        cols.append(v)
    # least-norm not needed; Gaussian elimination on augmented system
    R=len(cols); A=[[cols[c][i] for c in range(R)]+[target[i]] for i in range(n)]
    piv=[]; row=0
    for c in range(R):
        pr=next((r for r in range(row,n) if A[r][c]!=0),None)
        if pr is None: continue
        A[row],A[pr]=A[pr],A[row]
        inv=1/A[row][c]; A[row]=[x*inv for x in A[row]]
        for r in range(n):
            if r!=row and A[r][c]!=0:
                f=A[r][c]; A[r]=[x-f*y for x,y in zip(A[r],A[row])]
        piv.append(c); row+=1
    for r in range(row,n):
        assert A[r][R]==0, "inconsistent"
    sol=[Fraction(0)]*R
    for r,c in enumerate(piv): sol[c]=A[r][R]
    # verify
    chk=[sum(sol[c]*cols[c][i] for c in range(R)) for i in range(n)]
    assert chk==target
    return {rels[c][0]:sol[c] for c in range(R) if sol[c]!=0}

def tables(n):
    d,P=pb_rows(n)
    T=[[P[k][j]+P[(-k)%n][j] for j in range(d)] for k in range(n)]
    return d,P,T

def dot(w,v): return sum(a*b for a,b in zip(w,v))
def val(T,n,w,s,k): return dot(w,T[(k+s)%n])-dot(w,T[k])
def utop(T,n,w,s):
    vals=[val(T,n,w,s,k) for k in range(n)]
    m=max(vals); idx=[k for k,v in enumerate(vals) if v==m]
    return idx[0] if len(idx)==1 else None

def find_chain(n, T, d, pool_size=400, R=1, density=0.35, seed=0, maxlen=6):
    rng=random.Random(seed)
    pool=[]
    while len(pool)<pool_size:
        w=tuple(rng.randint(-R,R) if rng.random()<density else 0 for _ in range(d))
        if any(w): pool.append(w)
    best=None
    S=range(1,n)
    tops={}
    def tp(w):
        if w not in tops: tops[w]=[utop(T,n,list(w),s) for s in S]
        return tops[w]
    for w0 in pool:
        nw0=tuple(-x for x in w0)
        nodes=[w0]+[w for w in pool if w!=w0 and w!=nw0]+[nw0]
        # BFS
        prev={w0:None}; dq=deque([w0])
        while dq:
            x=dq.popleft()
            if x==nw0: break
            tx=tp(x)
            for y in nodes:
                if y in prev: continue
                ty=tp(y)
                for si,s in enumerate(S):
                    if tx[si] is not None and tx[si]==ty[si]:
                        prev[y]=(x,s,tx[si]); dq.append(y); break
        if nw0 in prev:
            path=[]; y=nw0
            while prev[y] is not None:
                x,s,k=prev[y]; path.append((x,y,s,k)); y=x
            path.reverse()
            cost=(len(path), sum(sum(1 for c in x if c) for x,_,_,_ in path))
            if best is None or cost<best[0]: best=(cost,path)
            if len(path)<=2: break
    return best



def certificate(n):
    d,P,T=tables(n)
    rels=relations(n)
    combos={m:solve_combo(n,d,P,m,rels) for m in range(d,n)}
    best=None
    for seed in range(6):
        b=find_chain(n,T,d,seed=seed)
        if b and (best is None or b[0]<best[0]): best=b
        if best and best[0][0]<=2: break
    cost,path=best
    return dict(d=d,P=P,combos={m:{f"{p},{k}":str(a) for (p,k),a in c.items()} for m,c in combos.items()},
                chain=[dict(w=list(x),s=s,k=k) for x,y,s,k in path], wend=list(path[-1][1]))

C={}
def vec(v): return "![" + ", ".join(str(x) for x in v) + "]"

def gen(n):
    c=C.setdefault(str(n), certificate(n)); d=c['d']; P=c['P']
    rows=[P[m] for m in range(d,n)]
    combos={int(m):{tuple(map(int,k.split(','))):Fraction(a) for k,a in cc.items()} for m,cc in c['combos'].items()}
    rels=sorted({r for cc in combos.values() for r in cc})
    L=[]
    L.append(f"/-! ### `C_{n}` -/\n")
    if n-d==1:
        L.append(f"/-- Power-basis coordinates of `ζ^{d}` in `ℚ(ζ_{n})`. -/")
    else:
        L.append(f"/-- Power-basis coordinates of `ζ^{d}, …, ζ^{n-1}` in `ℚ(ζ_{n})`. -/")
    L.append(f"def red{n} : Fin {n-d} → Fin {d} → ℤ :=")
    L.append("  ![" + ",\n    ".join(vec(r) for r in rows) + "]\n")
    L.append(f"lemma red{n}_spec : ∀ i : Fin ({n} - {d}),")
    L.append(f"    zetaK {n} ^ ({d} + (i : ℕ)) = ∑ j, (red{n} i j : ℚ) • zetaK {n} ^ (j : ℕ) := by")
    for (p,k) in rels:
        L.append(f"  have r{p}_{k} := sum_zetaK_pow {n} {p} (by norm_num) (by norm_num) {k}")
    if rels:
        names=" ".join(f"r{p}_{k}" for p,k in rels)
        L.append(f"  norm_num [Finset.sum_range_succ] at {names}")
    L.append("  intro i")
    L.append("  fin_cases i")
    for m in range(d,n):
        cc=combos[m]
        lc=""
        for (p,k),a in sorted(cc.items(), key=lambda t:(-(t[1]>0), t[0])):
            name=f"r{p}_{k}"
            if a==1: tm=name; sg="+"
            elif a==-1: tm=name; sg="-"
            else:
                assert a.denominator==1; tm=f"{abs(a.numerator)} * {name}"; sg="+" if a>0 else "-"
            if not lc: lc = tm if sg=="+" else f"-{tm}"
            else: lc += f" {sg} {tm}"
        L.append(f"  · simp [Fin.sum_univ_succ, red{n}]")
        line=f"    linear_combination {lc}"
        if len(line)>100:
            # wrap at a term boundary
            cut=line.rfind(" + ",0,98); cut2=line.rfind(" - ",0,98); cut=max(cut,cut2)
            line=line[:cut]+"\n     "+line[cut:]
        L.append(line)
    L.append("")
    ch=c['chain']; w0=ch[0]['w']
    L.append(f"/-- Start weight of the chain for `C_{n}`. -/")
    L.append(f"def w{n} : Fin {d} → ℤ := {vec(w0)}\n")
    L.append(f"/-- A chain of weights from `w{n}` to `-w{n}` for `C_{n}`. -/")
    L.append(f"def chain{n} : List (Fin {n} × Fin {n} × (Fin {d} → ℤ) × Bool) :=")
    steps=[]
    for i,st in enumerate(ch):
        nxt = ch[i+1]['w'] if i+1<len(ch) else None
        if nxt is None:
            steps.append(f"({st['s']}, {st['k']}, -w{n}, false)")
        else:
            steps.append(f"({st['s']}, {st['k']}, {vec(nxt)}, true)")
    L.append("  [" + ",\n   ".join(steps) + "]\n")
    L.append(f"/-- Assuming Schanuel's conjecture, `C_{n}` does not admit uniform mixing. -/")
    L.append(f"theorem no_uniform_mixing_{n} (hS : SchanuelConjecture) :")
    L.append(f"    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition {n} t j ⟨0, by omega⟩) := by")
    L.append(f"  have hd : Nat.totient {n} = {d} := by decide")
    L.append(f"  have hc : chainOK {n} (pTab {n} red{n}) w{n} chain{n} = true := by decide +kernel")
    L.append(f"  exact no_uniform_of_chain {n} hS (by norm_num) hd red{n} red{n}_spec w{n} chain{n} hc rfl\n")
    return "\n".join(L)


if __name__=='__main__':
    print("\n".join(gen(n) for n in range(5,26,2)), end="")
