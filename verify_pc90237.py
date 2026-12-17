"""Exact offline checks for the core and the coefficient arguments.

The polynomial ring below uses rational coefficients. Indices in a
two-slot calculation are arbitrary, including repeated indices when
specified. No sampling of conductances is used to infer a uniform rank.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from math import prod


class Poly(dict):
    """A monomial is a sorted tuple of variable names."""

    def __init__(self, value=0):
        if isinstance(value, dict):
            super().__init__((k, Q(v)) for k, v in value.items() if v)
        elif isinstance(value, str):
            super().__init__({(value,): Q(1)})
        else:
            super().__init__({(): Q(value)} if value else {})

    def __add__(self, other):
        out = dict(self)
        for k, v in Poly(other).items():
            out[k] = out.get(k, 0) + v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + -Poly(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        out = {}
        right = Poly(other)
        for k, v in self.items():
            for j, w in right.items():
                key = tuple(sorted(k + j))
                out[key] = out.get(key, 0) + v*w
        return Poly(out)

    __rmul__ = __mul__

    def diff(self, name):
        out = {}
        for k, v in self.items():
            if name in k:
                i = k.index(name)
                out[k[:i]+k[i+1:]] = v*k.count(name)
        return Poly(out)

    def at(self, values):
        return sum((v*prod(values[x] for x in k) for k, v in self.items()), Q(0))


def symbols(names):
    return tuple(Poly(x) for x in names.split())


def check(expr):
    if expr:
        raise ArithmeticError(repr(expr))


def determinant(rows):
    n = len(rows)
    total = 0
    for perm in permutations(range(n)):
        sign = (-1)**sum(perm[i] > perm[j] for i in range(n) for j in range(i+1, n))
        total += sign*prod(rows[i][perm[i]] for i in range(n))
    return total


def core():
    names = 'a b c d e'
    a, b, c, d, e = coords = symbols(names)
    ground = ((a+c+e, -e), (-e, b+d+e))
    den = determinant(ground)
    numer = [a*(b+d+e)+b*e, b*(a+c+e)+a*e]
    for row, rhs in zip(ground, (a, b)):
        check(sum(t*u for t, u in zip(row, numer))-rhs*den)

    def grad(f):
        return [f.diff(x) for x in names.split()]

    def deriv(field, f):
        return sum(t*u for t, u in zip(field, grad(f)))

    def bracket(f, g):
        return [deriv(f, b0)-deriv(g, a0) for a0, b0 in zip(f, g)]

    u, v = [[den*a0-f*b0 for a0, b0 in zip(grad(f), grad(den))] for f in numer]
    w = bracket(u, v)
    j = bracket(u, w)
    for field in (u, v, w, j):
        check(sum(t*u0 for t, u0 in zip(coords, field)))
    point = dict(zip(names.split(), (Q(t, 5) for t in (3, 4, 2, 1, 0))))
    check(den.at(point)-1)
    check(numer[0].at(point)-Q(3, 5))
    check(numer[1].at(point)-Q(4, 5))
    cols = [[scale*f.at(point) for f in field]
            for field, scale in zip((coords, u, v, w, j), (5, 5, 5, 25, 125))]
    rows = list(zip(*cols))
    expected = [(3, 2, 0, 19, -36), (4, 0, 1, 3, -160), (2, -3, 0, -31, 154),
                (1, 0, -4, -7, 440), (0, 1, -1, 4, 113)]
    if rows != expected:
        raise ArithmeticError(rows)
    check(determinant(rows)+19350)
    print("Core polynomial brackets and determinant -19350 verified")


def coordinates():
    # beta = sqrt(14) R. Eliminate radicals before multiplying out.
    a, b, c, d, f, s = symbols("a b c d f s")
    v, u = Q(3, 5), Q(4, 5)
    delta = u-v
    r = (2, -3, 1)
    check(sum(r))
    check(sum(t*t for t in r)-14)
    beta = 2*a-3*b+d
    k = tuple(x-Q(t, 14)*beta for x, t in zip((a, b, d), r))
    check(sum(x*t for x, t in zip(k, r)))
    check(sum(k)-a-b-d)
    check(sum(x*x for x in k)+Q(1, 14)*beta*beta-a*a-b*b-d*d)
    check(a+c*v+d*u-v*(a+b+c+d)-delta*beta)
    check(2*v*s-3*(1-v)*s)
    # f is the corresponding entry of the inverse matrix times beta.
    check(d*f-d-(k[2]*f+Q(1, 14)*beta*f-k[2]-Q(1, 14)*beta))
    direction = tuple(Q(int(i == 2))-Q(t, 14) for i, t in enumerate(r))
    check(sum(direction)-1)
    check(sum(t*x for t, x in zip(r, direction)))
    check(determinant([(1, 1, 1), r, (0, 0, 1)])+5)
    print("Orthogonal splitting, voltage correction, translation and recovery verified")


def limit_rules():
    # Count epsilon orders in every bracket block. A horizontal term of
    # order 1 is independent of w, so a weak derivative costs another order.
    for left, right in product((1, 2), repeat=2):
        horizontal = min(left+right, max(right, 2), max(left, 2))
        if horizontal < 2:
            raise ArithmeticError("bracket projection")
    # Each column of the inverse weak matrix has a bounded coefficient.
    # A, B, h denote leading horizontal, remaining and correction terms.
    eps, a, b, h, z = symbols("eps a b h z")
    horizontal = eps*a+eps*eps*b-eps*eps*h*z
    check(horizontal-eps*(a+eps*(b-h*z)))
    # Directional inverse identity after left and right multiplication
    # by a diagonal matrix, one arbitrary pair of indices at a time.
    u, v, d, sc, sr = symbols("u v d sc sr")
    check(sc*(-u*d*v)*sr+d + (sc*u-1)*d*v*sr + d*(v*sr-1))
    # Minimum Z degrees in A and the odd part of B, paired with I.
    # Substituting the graph adds at least two degrees to each velocity.
    for z_order, y_order, retained in ((1, 2, 3), (0, 1, 2)):
        if min(z_order+2+1, y_order+2) <= retained:
            raise ArithmeticError("graph displacement")
    print("Weak scaling, cancellation, inverse variation and graph orders verified")


def spectrum():
    # With |t| < 1/8 and 0 < i/(4(h+1)) < 1/4 these are outer bounds.
    lo = 1/(1+Q(1, 4)+Q(1, 8))
    hi = 1/(1-Q(1, 8))
    for signs in product((-1, 1), repeat=3):
        a = sum(min(e*lo, e*hi) for e in signs)
        b = sum(max(e*lo, e*hi) for e in signs)
        if a <= 0 <= b:
            raise ArithmeticError(signs)
    # Linear operator in a single index and the two possible eigenvectors.
    c, r, w = symbols("c r w")
    for e in (-1, 1):
        f = c+e*r
        check(w*(r*f.diff("c")+c*f.diff("r"))-e*w*f)
    check((c+r)*(c-r)-c*c+r*r)
    # Dual Vandermonde elimination at an arbitrary induction step.
    b, u, v, power = symbols("b u v power")
    check(b*(u-v)*power-(b*power*u-v*(b*power)))
    print("Signed cubic weights, quadratic kernel and power elimination verified")


def transport():
    # Use two arbitrary indices. Each coefficient has at most two free
    # indices after contraction with a diagonal inverse matrix.
    a, b = symbols("a b")  # inverse diagonal entries
    c, e, r, f = symbols("c e r f")
    p, u, v, q, x, y, d, g, h = symbols("p u v q x y d g h")
    quadratic = Q(1, 2)*(p*c*c+2*u*c*e+v*e*e+q*r*r+2*x*r*f+y*f*f)
    entries = zip(("c", "e", "r", "f"), (a*r, b*f, a*c, b*e))
    first = sum(velocity*quadratic.diff(coord) for coord, velocity in entries)
    check(first-(a*(p+q)*c*r+b*(v+y)*e*f+(u*b+a*x)*c*f+(u*a+b*x)*e*r))
    # Variation of the inverse matrix with direction [[d,g],[g,h]].
    dc = -(a*a*d*c*r+a*b*g*(c*f+e*r)+b*b*h*e*f)
    check(first+dc-((a*(p+q)-a*a*d)*c*r+(b*(v+y)-b*b*h)*e*f
                    +(u*b+a*x-a*b*g)*c*f+(u*a+b*x-a*b*g)*e*r))
    second = 2*a*r*quadratic.diff("r")+2*b*f*quadratic.diff("f")
    second -= a*a*d*r*r+2*a*b*g*r*f+b*b*h*f*f
    check(second-((2*a*q-a*a*d)*r*r+(2*b*y-b*b*h)*f*f
                  +(2*(a+b)*x-2*a*b*g)*r*f))

    # The odd potential has odd parity after acting on an even term.
    # Track the possible powers of R under either block derivative.
    for parity in (0, 1):
        for i, j in product(range(5), repeat=2):
            if i % 2 == parity and j % 2 == 0:
                for r_derivative in (0, 1):
                    if min(i, j) >= r_derivative:
                        check((i+j-2*r_derivative) % 2-parity)

    # Independent polynomial consequences of the translation equations.
    s, t, z, m, n, rate = symbols("s t z m n rate")
    sigma = s-t
    first_row = sigma*m+(z-t)*n-d
    second_row = (z-t)*m+sigma*n-d
    check(first_row-second_row-(s-z)*(m-n))
    check(((s+z-2*t)*m-d).diff("t")+2*m)
    diag = sigma*(m+n)-d
    derivative = diag.diff("t")+diag.diff("n")*rate
    flow = sigma*sigma*rate+4*sigma*n-2*d
    check(5*diag-flow+sigma*derivative-(4*sigma*m-3*d))
    check((4*sigma*m-3*d).diff("t")+4*m)
    print("Quadratic equations, parity, diagonal and off-diagonal elimination verified")


if __name__ == "__main__":
    core()
    coordinates()
    limit_rules()
    spectrum()
    transport()
