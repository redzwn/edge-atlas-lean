#!/usr/bin/env python3
"""Independent exact checks against Blue's equation (3.1) and the resultant.

Needs SymPy. This is supplementary arithmetic, outside the trusted proof.
The small expression parser reads only names, integers, and four operations.
"""
from pathlib import Path
import ast
from itertools import combinations_with_replacement
from operator import add, mul, pow, sub
import sympy as sp

root = Path(__file__).resolve().parents[1]
w,x,y,z,t,U = sp.symbols("w x y z t U")
a,b,c,d = sp.symbols("a b c d")
e = sp.symmetric_poly
sigmas = [e(i,w,x,y,z) for i in range(1,5)]


def manuscript(a,b,c,d,u,post=False):
    """Transcribed independently from the displayed equation, PDF p. 6."""
    star = 4*b-a*a
    return (27*u**4
            + (star*a+8*(4*a*b-27*c))*u**3
            - (star*star*b+12*star*(3*a*c-28*d)-48*(9*c*c-16*b*d))*u*u
            + (star**3*c+40*star**(1 if post else 2)*a*d-576*star*c*d+1536*a*d*d)*u
            - d*(star*star-64*d)**2)


def expr(raw,env):
    def visit(node):
        if isinstance(node,ast.Name):
            return env[node.id]
        if isinstance(node,ast.Constant) and type(node.value) is int:
            return sp.Integer(node.value)
        if isinstance(node,ast.BinOp):
            op = {ast.Add:add,ast.Sub:sub,ast.Mult:mul,ast.Pow:pow}[type(node.op)]
            return op(visit(node.left),visit(node.right))
        raise ValueError(ast.dump(node))
    return visit(ast.parse('('+raw.replace('^','**')+')',mode='eval').body)


def lean_source():
    source=(root/'Atlas/Quartic.lean').read_text()
    poly=source.split('def poly (a b c d U : ℝ) : ℝ :=',1)[1].split('def heronQuartic',1)[0].strip()
    f,body=poly.split('\n',1)
    env={str(s):s for s in (a,b,c,d,U)}
    env["f"]=expr(f.split('let f := ',1)[1],env)
    assert sp.expand(expr(body,env)-manuscript(a,b,c,d,U))==0
    raw=source.split('def heronQuartic (W X Y Z U : ℝ) :=',1)[1].split('def sectionPoly',1)[0].strip()
    env={k:sp.Symbol(k) for k in 'WXYZ'}
    for line in raw.splitlines()[:-1]:
        name,term=line.strip().removeprefix('let ').split(' := ')
        env[name]=expr(term,env)
        assert env[name]==env[name.upper()]**2
    params=raw.splitlines()[-1].strip().removeprefix('poly (').removesuffix(') U').split(') (')
    assert len(params)==4
    for i,term in enumerate(params,1):
        assert sp.expand(expr(term,env)-e(i,*(env[k] for k in 'wxyz')))==0
    print("The Lean coefficient expression and four elementary symmetric inputs match PDF (3.1).")


def resultant():
    # Compute in generic coefficients, then specialize. No use of the
    # classical quartic invariants I,J that were used by the Lean proof.
    q=t**4+a*t**3+b*t**2+c*t+d
    res=sp.resultant(q,sp.diff(q,t),t)
    F=(t*t-2*(w+x)*t+(w-x)**2)*(t*t-2*(y+z)*t+(y-z)**2)-4*U*t
    coeffs=sp.Poly(F,t).all_coeffs()[1:]
    value=sp.Poly(res.xreplace(dict(zip([a,b,c,d],coeffs))),w,x,y,z,U)
    expected=sp.Poly(manuscript(*sigmas,U),w,x,y,z,U)
    assert value==-256*expected
    print(f"Resultant equals −256 P identically ({len(expected.terms())} terms in w,x,y,z,U).")
    unit=sp.Rational(64,27)
    assert manuscript(4,6,4,1,unit)==0
    wrong=manuscript(4,6,4,1,unit,post=True)
    assert wrong==-sp.Rational(573440,27)
    print(f"Unit-face check at U = 64/27. PDF residual 0. Unsquared post variant {wrong}.")


def exact_samples():
    accepted=flat=impossible=0
    for areas in combinations_with_replacement(range(1,9),4):
        coeff=[s.subs(dict(zip((w,x,y,z),[v*v for v in areas]))) for s in sigmas]
        p=sp.Poly(manuscript(*coeff,U),U)
        # Exact rational isolating intervals with multiplicities. Remove
        # zero factors before counting strictly positive roots.
        q=p
        while not q.eval(0):
            q=q.exquo(sp.Poly(U,U))
        roots=p.intervals()
        assert sum(m for _,m in roots)==4, areas
        assert roots[-1][1]==1, areas
        assert (p.discriminant()==0)==(len(set(areas))<4), areas
        gap=sum(areas[:-1])-areas[-1]
        assert (roots[-1][0]==(0,0))==(gap==0), areas
        assert q.count_roots(0,sp.oo)==int(gap!=0), areas
        if gap>0: accepted+=1
        elif gap==0: flat+=1
        else: impossible+=1
    print(f"Exact root isolation passed for {accepted} feasible, {flat} boundary and {impossible} infeasible integer quadruples.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    print("SymPy",sp.__version__)
    lean_source()
    resultant()
    exact_samples()
