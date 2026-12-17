"""Independent exact check, by a different method, of the eleven odd cycles 5 <= n <= 25.

The Lean proof handles these cycles with chain certificates (QuantumWalkMixing/SmallCycles.lean);
this script cross-checks them with a gcd computation.

For each odd n, write mu_k = cos(2*pi*k/n) in a Z-basis of the lattice
Lambda_n = Z-span{mu_k}, with integer coordinates c_k, and form

    P_s(u) = sum_k u^(c_{k+s} - c_k)        (a Laurent polynomial with positive coefficients).

Under Schanuel's conjecture, uniform mixing on C_n at a time t > 0 would give a common factor of
all P_s with at least two monomials (this is `AllCycles.exists_common_factor` together with
`AllCycles.exists_algebraicIndependent_of_schanuel` in the Lean files). The script computes
gcd(P_1, P_2) exactly over Z and reports whether it is a single monomial. A monomial gcd rules out
uniform mixing on C_n, assuming Schanuel's conjecture.

Changing the Z-basis of Lambda_n changes the variables by a monomial substitution, which does not
affect whether the gcd is a monomial, so the basis chosen here (Hermite normal form) does not need
to match the one in Lean.

Requires python-flint (pip install python-flint). Runs in well under a second.
"""
import flint


def power_vectors(n):
    """Coordinates of x^j mod Phi_n (j = 0..n-1) in the basis 1, x, ..., x^(phi-1)."""
    Phi = [int(c) for c in flint.fmpz_poly.cyclotomic(n).coeffs()]  # low -> high, monic
    phi = len(Phi) - 1
    vecs, cur = [], [1] + [0] * (phi - 1)
    for _ in range(n):
        vecs.append(cur[:])
        top = cur[-1]
        cur = [0] + cur[:-1]
        if top:
            cur = [cur[i] - top * Phi[i] for i in range(phi)]
    return phi, vecs


def cos_coordinates(n):
    """Integer coordinates c_k of 2*mu_k = zeta^k + zeta^-k in an HNF basis of their Z-span."""
    phi, vecs = power_vectors(n)
    W = [[vecs[k][i] + vecs[(-k) % n][i] for i in range(phi)] for k in range(n)]
    H = flint.fmpz_mat(W).hnf()
    B = [r for r in ([int(H[i, j]) for j in range(H.ncols())] for i in range(H.nrows())) if any(r)]
    piv = [next(j for j in range(phi) if row[j]) for row in B]
    coords = []
    for k in range(n):
        v, c = W[k][:], []
        for row, p in zip(B, piv):
            q, rem = divmod(v[p], row[p])
            assert rem == 0
            c.append(q)
            v = [a - q * b for a, b in zip(v, row)]
        assert not any(v)
        coords.append(tuple(c))
    return len(B), coords


def exponents(coords, s):
    n = len(coords)
    out = {}
    for k in range(n):
        e = tuple(a - b for a, b in zip(coords[(k + s) % n], coords[k]))
        out[e] = out.get(e, 0) + 1
    return out


def gcd_is_monomial(n):
    r, coords = cos_coordinates(n)
    E1, E2 = exponents(coords, 1), exponents(coords, 2)
    shift = [min(e[i] for e in list(E1) + list(E2)) for i in range(r)]
    ctx = flint.fmpz_mpoly_ctx.get(tuple(f"u{i}" for i in range(r)), "lex")

    def poly(E):
        return ctx.from_dict({tuple(a - b for a, b in zip(e, shift)): m for e, m in E.items()})

    g = poly(E1).gcd(poly(E2))
    return r, len(g.monoms()) == 1


if __name__ == "__main__":
    for n in range(5, 26, 2):
        r, ok = gcd_is_monomial(n)
        print(f"n = {n:2d}  rank = {r:2d}  gcd(P_1, P_2) is a monomial: {ok}")
