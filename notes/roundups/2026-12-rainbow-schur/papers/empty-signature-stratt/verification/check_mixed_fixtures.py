#!/usr/bin/env python3
"""Finite, positive proof-certificate controls for the StraTT mixed model.

Not a type-inference or consistency algorithm. Conversion here is checked by a
bounded untyped reducer, which suffices on these written-out examples only.
"""
from dataclasses import dataclass

S = ("star",)
B = ("bottom",)


def V(x): return ("var", x)
def G(x): return ("global", x)
def L(x, t): return ("lam", x, t)
def AP(f, a): return ("app", f, a)
def AR(a, b): return ("arrow", a, b)
def PI(j, x, a, b): return ("pi", j, x, a, b)


def fv(t):
    k = t[0]
    if k == "var":
        return {t[1]}
    if k == "lam":
        return fv(t[2]) - {t[1]}
    if k == "pi":
        return fv(t[3]) | (fv(t[4]) - {t[2]})
    if k in {"app", "arrow"}:
        return fv(t[1]) | fv(t[2])
    return set()


def subst(t, x, a):
    k = t[0]
    if k == "var":
        return a if t[1] == x else t
    if k in {"app", "arrow"}:
        return k, subst(t[1], x, a), subst(t[2], x, a)
    if k in {"lam", "pi"}:
        y, b = (t[1], t[2]) if k == "lam" else (t[2], t[4])
        if y != x:
            if y in fv(a):
                forbidden = fv(b) | fv(a) | {x, y}
                fresh = "_"
                while fresh in forbidden:
                    fresh += "_"
                b, y = subst(b, y, V(fresh)), fresh
            b = subst(b, x, a)
        return L(y, b) if k == "lam" else PI(t[1], y, subst(t[3], x, a), b)
    return t


def alpha(t, bound=()):
    k = t[0]
    if k == "var" and t[1] in bound:
        return "bound", bound.index(t[1])
    if k == "lam":
        return k, alpha(t[2], (t[1],) + bound)
    if k == "pi":
        return k, t[1], alpha(t[3], bound), alpha(t[4], (t[2],) + bound)
    if k in {"app", "arrow"}:
        return k, alpha(t[1], bound), alpha(t[2], bound)
    return t


def step(t):
    k = t[0]
    if k == "app" and t[1][0] == "lam":
        return subst(t[1][2], t[1][1], t[2])
    children = {"app": (1, 2), "arrow": (1, 2), "lam": (2,), "pi": (3, 4)}
    for i in children.get(k, ()):
        u = step(t[i])
        if u is not None:
            return t[:i] + (u,) + t[i + 1:]
    return None


def normal(t, limit=50):
    for _ in range(limit):
        u = step(t)
        if u is None:
            return t
        t = u
    raise ValueError("example reduction limit")


def conv(a, b):
    return alpha(normal(a)) == alpha(normal(b))


@dataclass(frozen=True)
class P:
    rule: str
    k: int
    ctx: tuple
    data: tuple = ()


def check(d):
    """A checker for the source rules used by these explicit fixtures."""
    k, ctx, v = d.k, d.ctx, d.data

    def sub(p, j=k, c=ctx):
        assert (p.k, p.ctx) == (j, c)
        return check(p)

    if d.rule in {"star", "bottom"}:
        return (S if d.rule == "star" else B), S
    if d.rule == "var":
        x, = v
        i, a = {n: (j, t) for n, j, t in ctx}[x]
        assert i <= k
        return V(x), a
    if d.rule == "arrow":
        (a, at), (b, bt) = map(sub, v)
        assert at == bt == S
        return AR(a, b), S
    if d.rule == "pi":
        j, x, p, q = v
        assert j < k and x not in {n for n, _, _ in ctx}
        a, at = sub(p, j)
        b, bt = sub(q, k, ctx + ((x, j, a),))
        assert at == bt == S
        return PI(j, x, a, b), S
    if d.rule == "lam-arrow":
        x, p, q, r = v
        assert x not in {n for n, _, _ in ctx}
        a, at = sub(p)
        b, bt = sub(q)
        c, ct = sub(r, k, ctx + ((x, k, a),))
        assert at == bt == S and ct == b
        return L(x, c), AR(a, b)
    if d.rule == "lam-pi":
        j, x, p, q = v
        assert j < k and x not in {n for n, _, _ in ctx}
        a, at = sub(p, j)
        b, bt = sub(q, k, ctx + ((x, j, a),))
        assert at == S
        return L(x, b), PI(j, x, a, bt)
    if d.rule in {"app-arrow", "app-pi"}:
        p, q = v
        f, ft = sub(p)
        if d.rule == "app-arrow":
            assert ft[0] == "arrow"
            _, a, b = ft
            u, ut = sub(q)
            assert a == ut
            return AP(f, u), b
        assert ft[0] == "pi"
        _, j, x, a, b = ft
        assert j < k
        u, ut = sub(q, j)
        assert a == ut
        return AP(f, u), subst(b, x, u)
    if d.rule == "conv":
        p, q = v
        t, a = sub(p)
        b, bt = sub(q)
        assert bt == S and conv(a, b)
        return t, b
    raise AssertionError(d.rule)


def audit(d):
    """Also check sequential formation for every context in the controls."""
    prefix = ()
    for x, k, a in d.ctx:
        assert x not in {n for n, _, _ in prefix}
        contexts = {"star": P("star", k, prefix), "var": P("var", k, prefix, a[1:])}
        assert check(contexts[a[0]]) == (a, S)
        prefix += ((x, k, a),)
    for q in d.data:
        if isinstance(q, P):
            audit(q)
    return check(d)


def use(d, t, a):
    assert audit(d) == (t, a)
    return d


def reject(d):
    try:
        audit(d)
    except AssertionError:
        return
    raise AssertionError("invalid certificate accepted")


def star(k, ctx=()): return P("star", k, ctx)
def var(k, ctx, x): return P("var", k, ctx, (x,))


def main():
    higher = PI(0, "X", S, V("X"))
    x0 = (("X", 0, S),)
    hi = use(P("pi", 1, (), (0, "X", star(0), var(1, x0, "X"))), higher, S)
    # A literal dependent product cannot use this formation rule at level 0.
    # No other source rule concludes it except conversion (which strips away).
    reject(P("pi", 0, (), (0, "X", star(0), var(0, x0, "X"))))

    identity = L("Y", V("Y"))
    arrows = []
    for k in (0, 1):
        y = (("Y", k, S),)
        u = P("lam-arrow", k, (), ("Y", star(k), star(k), var(k, y, "Y")))
        arrows.append(use(u, identity, AR(S, S)))
    floated = AP(identity, higher)
    use(P("app-arrow", 1, (), (arrows[1], hi)), floated, S)
    assert alpha(normal(floated)) == alpha(higher)
    # Same raw lambda, but here the fixed dependent domain is at 0.
    dependent = use(P("lam-pi", 1, (), (0, "Y", star(0), var(1, (("Y", 0, S),), "Y"))),
                    identity, PI(0, "Y", S, S))
    use(P("app-pi", 1, (), (dependent, star(0))), AP(identity, S), S)
    reject(P("app-pi", 1, (), (dependent, hi)))
    print("floating vs fixed-level arguments: 6 accepted certificates, 2 rejected ones")

    # A locally closed term need not itself typecheck to inhabit the same raw
    # beta class as a typed representative. The inert global has no typing rule
    # in the empty signature; both application rules would require typing it.
    erased_global = AP(L("z", S), G("undeclared"))
    assert conv(erased_global, S)
    captures = AP(L("x", L("y", V("x"))), V("y"))
    assert alpha(normal(captures)) == alpha(L("fresh", V("y")))
    aliased = AP(identity, S)
    alias_type = use(P("app-arrow", 0, (), (arrows[0], star(0))), aliased, S)
    use(P("conv", 0, (), (star(0), alias_type)), S, aliased)
    print("beta-class controls: inert constant erased, capture avoided, typed conversion")

    gamma = (("X", 0, S), ("Y", 1, S), ("z", 0, V("X")))
    d = use(var(0, gamma, "z"), V("z"), V("X"))
    restricted = tuple(v for v in gamma if v[1] <= 0)
    use(var(0, restricted, "z"), *check(d))
    use(star(0), S, S)  # both values at level 0, at the substituted types
    terms = check(d)
    low_values = (("X", S), ("z", S))
    for x, a in low_values:
        terms = tuple(subst(t, x, a) for t in terms)
    assert terms == check(star(0))
    assert tuple(subst(t, "Y", erased_global) for t in terms) == terms
    print("mixed-level context: lower substitution remains typed")


if __name__ == "__main__":
    main()
