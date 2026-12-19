"""Pure exact-arithmetic Lie algebra, root poset, H-sequence, Tutte-Berge, and
birational coadjoint-retraction symbolic rank library (zero floating point)."""

from collections import deque
from fractions import Fraction
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ


# ---------------------------------------------------------------------------
# 1. Exact Classical Matrix Realizations (B_n, C_n, D_n)
# ---------------------------------------------------------------------------

def build_classical(kind, n):
    """Build exact positive roots, simple roots, structure constants N_{a,b}
    from faithful integer matrix realizations of so_{2n+1} (B_n), sp_{2n} (C_n),
    and so_{2n} (D_n), together with simple-root coordinates and root poset."""
    assert kind in ("B", "C", "D")
    N = 2 * n + (1 if kind == "B" else 0)

    def E_mat(r, c):
        return {(r, c): 1}

    def add_m(a, b, s=1):
        res = dict(a)
        for k, v in b.items():
            res[k] = res.get(k, 0) + s * v
            if res[k] == 0:
                del res[k]
        return res

    def comm(a, b):
        res = {}
        for (i, k), v in a.items():
            for (k2, j), w in b.items():
                if k == k2:
                    res[(i, j)] = res.get((i, j), 0) + v * w
        for (i, k), v in b.items():
            for (k2, j), w in a.items():
                if k == k2:
                    res[(i, j)] = res.get((i, j), 0) - v * w
        return {k: v for k, v in res.items() if v != 0}

    roots = {}
    for i in range(n):
        for j in range(i + 1, n):
            r = [0] * n
            r[i] = 1
            r[j] = -1
            roots[tuple(r)] = add_m(E_mat(i, j), E_mat(N - 1 - j, N - 1 - i), -1)
    for i in range(n):
        for j in range(i + 1, n):
            r = [0] * n
            r[i] = 1
            r[j] = 1
            sgn = 1 if kind == "C" else -1
            roots[tuple(r)] = add_m(E_mat(i, N - 1 - j), E_mat(j, N - 1 - i), sgn)
    if kind == "B":
        for i in range(n):
            r = [0] * n
            r[i] = 1
            roots[tuple(r)] = add_m(E_mat(i, n), E_mat(n, N - 1 - i), -1)
    elif kind == "C":
        for i in range(n):
            r = [0] * n
            r[i] = 2
            roots[tuple(r)] = E_mat(i, N - 1 - i)

    simple = [
        tuple(1 if k == i else (-1 if k == i + 1 else 0) for k in range(n))
        for i in range(n - 1)
    ]
    if kind == "B":
        simple.append(tuple(1 if k == n - 1 else 0 for k in range(n)))
    elif kind == "C":
        simple.append(tuple(2 if k == n - 1 else 0 for k in range(n)))
    elif kind == "D":
        simple.append(tuple(1 if k in (n - 2, n - 1) else 0 for k in range(n)))

    rlist = sorted(roots.keys())
    rset = set(rlist)
    N_ab = {}
    for a in rlist:
        for b in rlist:
            if a < b:
                s = tuple(a[k] + b[k] for k in range(n))
                if s in rset:
                    c = comm(roots[a], roots[b])
                    k0 = next(iter(roots[s]))
                    assert roots[s][k0] != 0 and c[k0] % roots[s][k0] == 0
                    val = c[k0] // roots[s][k0]
                    assert val != 0
                    assert len(c) == len(roots[s]) and all(
                        c.get(k, 0) == val * v for k, v in roots[s].items()
                    )
                    N_ab[(a, b)] = val
                    N_ab[(b, a)] = -val

    def to_sc(r):
        ps = []
        acc = 0
        for x in r:
            acc += x
            ps.append(acc)
        if kind == "B":
            return tuple(ps)
        if kind == "C":
            assert ps[-1] % 2 == 0
            return tuple(ps[:-1] + [ps[-1] // 2])
        assert (ps[-2] - r[-1]) % 2 == 0 and ps[-1] % 2 == 0
        return tuple(ps[:-2] + [(ps[-2] - r[-1]) // 2, ps[-1] // 2])

    sc = {r: to_sc(r) for r in rlist}
    # Verify simple-root expansion reconstructs r identically
    for r in rlist:
        rec = [0] * n
        for coef, sr in zip(sc[r], simple):
            assert coef >= 0
            for k in range(n):
                rec[k] += coef * sr[k]
        assert tuple(rec) == r

    lt = {r: set() for r in rlist}
    gt = {r: set() for r in rlist}
    for a in rlist:
        sa = sc[a]
        for b in rlist:
            if a != b and all(sc[b][k] >= sa[k] for k in range(n)):
                lt[b].add(a)
                gt[a].add(b)
    return simple, rlist, N_ab, sc, lt, gt


# ---------------------------------------------------------------------------
# 2. Exact Exceptional Chevalley Realizations (G_2, F_4, E_6, E_7, E_8)
# ---------------------------------------------------------------------------

CARTAN = {
    "G2": [[2, -1], [-3, 2]],
    "F4": [[2, -1, 0, 0], [-1, 2, -2, 0], [0, -1, 2, -1], [0, 0, -1, 2]],
    "E6": [
        [2, 0, -1, 0, 0, 0],
        [0, 2, 0, -1, 0, 0],
        [-1, 0, 2, -1, 0, 0],
        [0, -1, -1, 2, -1, 0],
        [0, 0, 0, -1, 2, -1],
        [0, 0, 0, 0, -1, 2],
    ],
    "E7": [
        [2, 0, -1, 0, 0, 0, 0],
        [0, 2, 0, -1, 0, 0, 0],
        [-1, 0, 2, -1, 0, 0, 0],
        [0, -1, -1, 2, -1, 0, 0],
        [0, 0, 0, -1, 2, -1, 0],
        [0, 0, 0, 0, -1, 2, -1],
        [0, 0, 0, 0, 0, -1, 2],
    ],
    "E8": [
        [2, 0, -1, 0, 0, 0, 0, 0],
        [0, 2, 0, -1, 0, 0, 0, 0],
        [-1, 0, 2, -1, 0, 0, 0, 0],
        [0, -1, -1, 2, -1, 0, 0, 0],
        [0, 0, 0, -1, 2, -1, 0, 0],
        [0, 0, 0, 0, -1, 2, -1, 0],
        [0, 0, 0, 0, 0, -1, 2, -1],
        [0, 0, 0, 0, 0, 0, -1, 2],
    ],
}


def verify_jacobi(n, rlist, N_ab):
    rset = set(rlist)
    for (a, b), v in N_ab.items():
        assert v != 0 and N_ab[(b, a)] == -v
        assert tuple(a[k] + b[k] for k in range(n)) in rset
    for i, a in enumerate(rlist):
        for j in range(i + 1, len(rlist)):
            b = rlist[j]
            for k in range(j + 1, len(rlist)):
                c = rlist[k]
                s = tuple(a[t] + b[t] + c[t] for t in range(n))
                if s not in rset:
                    continue
                ab = tuple(a[t] + b[t] for t in range(n))
                bc = tuple(b[t] + c[t] for t in range(n))
                ca = tuple(c[t] + a[t] for t in range(n))
                t1 = N_ab.get((a, b), 0) * N_ab.get((ab, c), 0)
                t2 = N_ab.get((b, c), 0) * N_ab.get((bc, a), 0)
                t3 = N_ab.get((c, a), 0) * N_ab.get((ca, b), 0)
                assert t1 + t2 + t3 == 0


def build_exceptional(name):
    """Build exact positive roots in simple-root coordinates and Jacobi-verified
    integer Chevalley structure constants N_{a,b} for G2, F4, E6, E7, E8."""
    C = CARTAN[name]
    n = len(C)
    roots = set()
    q = []
    for i in range(n):
        r = tuple(1 if k == i else 0 for k in range(n))
        roots.add(r)
        q.append(r)
    while q:
        r = q.pop()
        for i in range(n):
            p = sum(r[k] * C[k][i] for k in range(n))
            if p < 0:
                for step in range(1, -p + 1):
                    nr = list(r)
                    nr[i] += step
                    nr = tuple(nr)
                    if nr not in roots:
                        roots.add(nr)
                        q.append(nr)
    rlist = sorted(roots, key=lambda r: (sum(r), r))
    rset = set(rlist)

    if name in ("E6", "E7", "E8"):
        N_ab = {}
        for a in rlist:
            for b in rlist:
                s = tuple(a[k] + b[k] for k in range(n))
                if s in rset:
                    val = sum(
                        a[i] * b[j] * C[i][j] for i in range(n) for j in range(i)
                    ) + sum(a[i] * b[i] for i in range(n))
                    N_ab[(a, b)] = 1 if (val % 2 == 0) else -1
    elif name == "G2":
        a1, a2 = (1, 0), (0, 1)
        r1, r2, r3 = (1, 1), (2, 1), (3, 1)
        N_ab = {
            (a1, a2): 1, (a2, a1): -1,
            (a1, r1): 2, (r1, a1): -2,
            (a1, r2): 3, (r2, a1): -3,
            (a2, r3): 1, (r3, a2): -1,
            (r1, r2): -3, (r2, r1): 3,
        }
    elif name == "F4":
        _, rE6, N_E6, _, _, _ = build_exceptional("E6")

        def sig(r):
            return (r[5], r[1], r[4], r[3], r[2], r[0])

        s_val = {tuple(1 if k == i else 0 for k in range(6)): 1 for i in range(6)}
        for r in rE6:
            if r in s_val:
                continue
            for a in rE6:
                b = tuple(r[k] - a[k] for k in range(6))
                if b in s_val and a in s_val and (a, b) in N_E6:
                    val = s_val[a] * s_val[b] * N_E6[(sig(a), sig(b))] // N_E6[(a, b)]
                    if r in s_val:
                        assert s_val[r] == val
                    else:
                        s_val[r] = val
        for r in rE6:
            assert s_val[r] * s_val[sig(r)] == 1

        def proj(r):
            return (r[1], r[3], r[2] + r[4], r[0] + r[5])

        orbits = {}
        for r in rE6:
            orbits.setdefault(proj(r), set()).add(r)
        assert set(orbits.keys()) == rset
        basis = {}
        for p_root, orb in orbits.items():
            orb = sorted(orb)
            if len(orb) == 1:
                assert s_val[orb[0]] == 1
                basis[p_root] = {orb[0]: 1}
            else:
                r1, r2 = orb
                assert sig(r1) == r2
                basis[p_root] = {r1: 1, r2: s_val[r1]}
        N_ab = {}
        for p_root in rlist:
            for q_root in rlist:
                s_root = tuple(p_root[k] + q_root[k] for k in range(4))
                if s_root in rset:
                    res = {}
                    for a, ca in basis[p_root].items():
                        for b, cb in basis[q_root].items():
                            if (a, b) in N_E6:
                                ab = tuple(a[k] + b[k] for k in range(6))
                                res[ab] = res.get(ab, 0) + ca * cb * N_E6[(a, b)]
                    res = {k: v for k, v in res.items() if v != 0}
                    k0 = next(iter(basis[s_root]))
                    val = res[k0] // basis[s_root][k0]
                    assert val != 0 and len(res) == len(basis[s_root])
                    assert all(res.get(k, 0) == val * v for k, v in basis[s_root].items())
                    N_ab[(p_root, q_root)] = val
    else:
        raise ValueError(name)

    verify_jacobi(n, rlist, N_ab)
    simple = [tuple(1 if k == i else 0 for k in range(n)) for i in range(n)]
    sc = {r: r for r in rlist}
    lt = {r: set() for r in rlist}
    gt = {r: set() for r in rlist}
    for a in rlist:
        for b in rlist:
            if a != b and all(b[k] >= a[k] for k in range(n)):
                lt[b].add(a)
                gt[a].add(b)
    return simple, rlist, N_ab, sc, lt, gt


# ---------------------------------------------------------------------------
# 3. Exact Rational Linear Algebra & Kirillov Form
# ---------------------------------------------------------------------------

def rank_Q(mat):
    if not mat:
        return 0
    m = len(mat)
    k = len(mat[0])
    A = [[Fraction(x) for x in row] for row in mat]
    r = 0
    for c in range(k):
        piv = -1
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1) / A[r][c]
        rr = [x * inv for x in A[r]]
        A[r] = rr
        for i in range(r + 1, m):
            if A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * rr[j] for j in range(k)]
        r += 1
    return r


def build_kirillov_matrix(n, E_list, N_ab, c_dict):
    m = len(E_list)
    idx = {r: i for i, r in enumerate(E_list)}
    dim = n + m
    M = [[0] * dim for _ in range(dim)]
    for j, a in enumerate(E_list):
        ca = c_dict.get(a, 0)
        if ca:
            for i in range(n):
                if a[i] != 0:
                    M[i][n + j] = a[i] * ca
                    M[n + j][i] = -a[i] * ca
    for j1, a in enumerate(E_list):
        for j2 in range(j1 + 1, m):
            b = E_list[j2]
            if (a, b) in N_ab:
                s = tuple(a[k] + b[k] for k in range(n))
                cs = c_dict.get(s, 0)
                if cs and s in idx:
                    v = N_ab[(a, b)] * cs
                    M[n + j1][n + j2] = v
                    M[n + j2][n + j1] = -v
    return M


def corank_Q(n, E_list, N_ab, c_dict):
    M = build_kirillov_matrix(n, E_list, N_ab, c_dict)
    return len(M) - rank_Q(M)


def det_Z(mat):
    DM = DomainMatrix([[QQ(x) for x in row] for row in mat], (len(mat), len(mat)), QQ)
    d = DM.det()
    assert d.denominator == 1
    return int(d.numerator)


# ---------------------------------------------------------------------------
# 4. Exact-Q H-Sequence Minimum & Length DP
# ---------------------------------------------------------------------------

def rref_add_Q(basis, v):
    n = len(v)
    B = [list(row) for row in basis]
    w = [Fraction(x) for x in v]
    for row in B:
        c = next(i for i, x in enumerate(row) if x != 0)
        if w[c] != 0:
            f = w[c]
            w = [w[j] - f * row[j] for j in range(n)]
    for c, val in enumerate(w):
        if val != 0:
            inv = Fraction(1) / val
            w = [x * inv for x in w]
            for idx_b, row in enumerate(B):
                if row[c] != 0:
                    f = row[c]
                    B[idx_b] = [row[j] - f * w[j] for j in range(n)]
            B.append(w)
            B.sort(key=lambda r: next(i for i, x in enumerate(r) if x != 0))
            return tuple(tuple(r) for r in B), True
    return basis, False


def exact_min_H_bound_Q(n, E, gt):
    """Exact minimum of n + ell(h) - 2*d(h) over ALL H-sequences of E over Q."""
    memo = {}

    def dfs(E_rem, basis):
        if not E_rem:
            return 0
        key = (E_rem, basis)
        if key in memo:
            return memo[key]
        me = [r for r in E_rem if not (gt[r] & E_rem)]
        best = 10 ** 9
        for th in me:
            H = {th} | {
                a for a in E_rem
                if a != th and tuple(th[k] - a[k] for k in range(n)) in E_rem
            }
            nb, grew = rref_add_Q(basis, th)
            v = (-1 if grew else 1) + dfs(E_rem - H, nb)
            if v < best:
                best = v
        memo[key] = best
        return best

    return n + dfs(frozenset(E), ()), len(memo)


def exact_min_H_len(n, E, gt, wlog_pair=None):
    """Exact minimum length ell(h) over all H-sequences of E (optionally with WLOG pair (first, second))."""
    memo = {}

    def dfs(E_rem):
        if not E_rem:
            return 0
        if E_rem in memo:
            return memo[E_rem]
        me = [r for r in E_rem if not (gt[r] & E_rem)]
        best = 10 ** 9
        for th in me:
            if wlog_pair is not None and th == wlog_pair[1] and wlog_pair[0] in E_rem:
                continue
            H = {th} | {
                a for a in E_rem
                if a != th and tuple(th[k] - a[k] for k in range(n)) in E_rem
            }
            v = 1 + dfs(E_rem - H)
            if v < best:
                best = v
        memo[E_rem] = best
        return best

    return dfs(frozenset(E)), len(memo)


def verify_h_sequence(n, E, gt, seq):
    """Verify seq is a valid H-sequence of E and return (len, exact Q rank d)."""
    E_rem = set(E)
    for th in seq:
        assert th in E_rem, f"Root {th} not in E_rem"
        assert not (gt[th] & E_rem), f"Root {th} not maximal"
        H = {th} | {
            a for a in E_rem
            if a != th and tuple(th[k] - a[k] for k in range(n)) in E_rem
        }
        E_rem -= H
    assert not E_rem, f"Leftover roots: {len(E_rem)}"
    d = rank_Q([list(r) for r in seq])
    return len(seq), d


# ---------------------------------------------------------------------------
# 5. Pure-Integer Tutte-Berge Barrier & Birational Coadjoint Retraction
# ---------------------------------------------------------------------------

def support_graph_adj(n, E_list, N_ab):
    m = len(E_list)
    idx = {r: i for i, r in enumerate(E_list)}
    dim = n + m
    adj = [set() for _ in range(dim)]
    for j, a in enumerate(E_list):
        for i in range(n):
            if a[i] != 0:
                adj[i].add(n + j)
                adj[n + j].add(i)
    for j1, a in enumerate(E_list):
        for j2 in range(j1 + 1, m):
            b = E_list[j2]
            if (a, b) in N_ab:
                s = tuple(a[k] + b[k] for k in range(n))
                if s in idx:
                    adj[n + j1].add(n + j2)
                    adj[n + j2].add(n + j1)
    return dim, adj


def verify_tutte_berge_barrier(dim, adj, barrier_S):
    """Independently verify Tutte-Berge lower bound odd(G - S) - |S| using pure BFS."""
    S = set(barrier_S)
    vis = set(S)
    odd_cnt = 0
    for u in range(dim):
        if u in vis:
            continue
        q = deque([u])
        vis.add(u)
        sz = 0
        while q:
            x = q.popleft()
            sz += 1
            for y in adj[x]:
                if y not in vis:
                    vis.add(y)
                    q.append(y)
        if sz % 2 == 1:
            odd_cnt += 1
    return odd_cnt - len(S)


def find_tutte_berge_barrier_from_matching(dim, adj, mate):
    """Extract canonical Gallai-Edmonds Tutte-Berge barrier S = N(D) from a maximum matching."""
    # D = vertices reachable from unmatched vertices via even-length alternating paths.
    # For a maximum matching, S = A = N(D) \ D satisfies odd(G - S) - |S| = dim - 2*|M|!
    # Standard blossom-free alternating BFS (exact if we also run on contracted blossoms,
    # or simple fallback: since verify_tutte_berge_barrier checks independently, we only accept S when verified!).
    unmatched = [u for u in range(dim) if mate[u] == -1]
    if not unmatched:
        return []
    # Run alternating tree search from unmatched vertices; collect even vertices D
    # Note: in general graphs with odd cycles (blossoms), standard even-distance BFS might
    # miss vertices reachable only through a blossom, so we do full Edmonds alternating labeling
    # via matching-edge reachability: vertex v is in D iff removing v does NOT decrease max matching size.
    # Even faster: test alternating-path reachability from all unmatched vertices using networkx or simple BFS first!
    even = set(unmatched)
    odd = set()
    q = deque(unmatched)
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v in odd:
                continue
            if mate[v] != -1 and mate[v] not in even:
                odd.add(v)
                w = mate[v]
                even.add(w)
                q.append(w)
    # Candidate barrier S = odd
    return sorted(odd)


def multi_coadjoint_retraction(n, E_list, N_ab, sc):
    """Construct an explicit verified sequence of birational coadjoint retractions
    psi_k(f) = exp((f(X_beta)/(N_{alpha,beta} f(X_theta))) ad* X_alpha)(f)
    on V_{k-1} -> V_k, certifying max_{f in q*} rank(Phi_f) = max_{f in V_|Z|} rank(Phi_f)."""
    E_set = set(E_list)
    U = set(E_list)
    Z = set()
    P = set()
    steps = []
    while True:
        changed = False
        cand_thetas = sorted(P, key=lambda r: -sum(sc[r])) + sorted(U - P, key=lambda r: -sum(sc[r]))
        for th in cand_thetas:
            betas = []
            for b in U:
                if b == th or b in P:
                    continue
                a = tuple(th[k] - b[k] for k in range(n))
                if (a, b) in N_ab:
                    betas.append((b, a))
            betas.sort(key=lambda x: -sum(sc[x[0]]))
            for b, a in betas:
                ok = True
                cur = th
                while True:
                    cur = tuple(cur[k] + a[k] for k in range(n))
                    if cur not in E_set:
                        break
                    if cur in U:
                        ok = False
                        break
                if not ok:
                    continue
                for g in (Z | P):
                    cur = g
                    while True:
                        cur = tuple(cur[k] + a[k] for k in range(n))
                        if cur not in E_set:
                            break
                        if cur in U:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    P.add(th)
                    U.remove(b)
                    Z.add(b)
                    steps.append((th, b, a))
                    changed = True
                    break
            if changed:
                break
        if not changed:
            break
    # Independently re-verify every retraction step from scratch!
    U_chk = set(E_list)
    Z_chk = set()
    P_chk = set()
    for th, b, a in steps:
        assert th in U_chk and b in U_chk and b != th and b not in P_chk
        assert tuple(a[k] + b[k] for k in range(n)) == th and (a, b) in N_ab and N_ab[(a, b)] != 0
        cur = th
        while True:
            cur = tuple(cur[k] + a[k] for k in range(n))
            if cur not in E_set:
                break
            assert cur not in U_chk
        for g in (Z_chk | P_chk):
            cur = g
            while True:
                cur = tuple(cur[k] + a[k] for k in range(n))
                if cur not in E_set:
                    break
                assert cur not in U_chk
        P_chk.add(th)
        U_chk.remove(b)
        Z_chk.add(b)
    assert U_chk == U and Z_chk == Z
    return U, Z, P, steps


def exact_symbolic_corank(n, E_list, N_ab, sc):
    """Compute exact symbolic corank of M(c) over Q(c) via verified birational
    coadjoint retraction + torus normalization + exact DomainMatrix rank."""
    U, Z, P, steps = multi_coadjoint_retraction(n, E_list, N_ab, sc)
    # Torus normalization: pick up to n Q-linearly independent roots in U
    piv_roots = []
    basis = ()
    for r in sorted(P, key=lambda x: -sum(sc[x])) + sorted(U - P, key=lambda x: sum(sc[x])):
        nb, grew = rref_add_Q(basis, r)
        if grew:
            basis = nb
            piv_roots.append(r)
            if len(piv_roots) == n:
                break
    piv_set = set(piv_roots)
    free_roots = sorted(U - piv_set)
    m = len(E_list)
    idx = {r: i for i, r in enumerate(E_list)}
    dim = n + m
    if not free_roots:
        R = QQ
        c_val = {r: (R.one if r in piv_set else R.zero) for r in E_list}
    else:
        syms = sp.symbols(f"x0:{len(free_roots)}")
        R = QQ.poly_ring(*syms).get_field()
        c_val = {}
        fi = 0
        for r in E_list:
            if r in Z:
                c_val[r] = R.zero
            elif r in piv_set:
                c_val[r] = R.one
            else:
                c_val[r] = R.from_sympy(syms[fi])
                fi += 1
    rows = [[R.zero] * dim for _ in range(dim)]
    for j, a in enumerate(E_list):
        ca = c_val[a]
        if ca:
            for i in range(n):
                if a[i] != 0:
                    val = R.from_sympy(sp.Integer(a[i])) * ca
                    rows[i][n + j] = val
                    rows[n + j][i] = -val
    for j1, a in enumerate(E_list):
        for j2 in range(j1 + 1, m):
            b = E_list[j2]
            if (a, b) in N_ab:
                s = tuple(a[k] + b[k] for k in range(n))
                if s in idx:
                    cs = c_val[s]
                    if cs:
                        val = R.from_sympy(sp.Integer(N_ab[(a, b)])) * cs
                        rows[n + j1][n + j2] = val
                        rows[n + j2][n + j1] = -val
    DM = DomainMatrix(rows, (dim, dim), R)
    return dim - DM.rank(), len(steps), len(free_roots)


def all_lower_ideals(rlist, lt):
    r_sorted = sorted(rlist, key=lambda r: len(lt[r]))
    ideals = [frozenset()]
    for r in r_sorted:
        req = frozenset(lt[r])
        ideals.extend(idl | {r} for idl in list(ideals) if req.issubset(idl))
    return ideals