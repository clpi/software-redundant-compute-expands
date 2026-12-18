"""Exact parity/interval symbolic replay of a small pinned CPython bytecode fragment."""
from dataclasses import dataclass
import hashlib
import marshal
import random
import sys
from bytecode_cut import (ops, branches, seen_ops, observed, old, replacement,
                          omitted_refusal)


@dataclass(frozen=True)
class Cell:
    parity: int
    lo: int | None = None
    hi: int | None = None

    def restrict(self, lo=None, hi=None):
        lo = self.lo if lo is None else lo if self.lo is None else max(lo, self.lo)
        hi = self.hi if hi is None else hi if self.hi is None else min(hi, self.hi)
        return None if lo is not None and hi is not None and lo > hi else Cell(self.parity, lo, hi)

    def point(self):
        return self.lo if self.lo is not None else self.hi if self.hi is not None else 0


@dataclass(frozen=True)
class Aff:
    a: int
    b: int

    def at(self, k):
        return self.a*k + self.b

    def minus(self, q):
        return Aff(self.a-q.a, self.b-q.b)


@dataclass(frozen=True)
class LessThanZero:
    difference: Aff


@dataclass(frozen=True)
class Pair:
    status: Aff
    payload: Aff


def branch(c, value):
    if isinstance(value, Aff):
        return split(c, value, False)
    if isinstance(value, LessThanZero):
        return split(c, value.difference, True)
    raise ValueError('unsupported branch operand')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def split(c, a, strict):
    """Return false and true partitions for a(k)<0, or a(k)!=0."""
    parts = ([], [])
    def put(j, d):
        if d is not None:
            parts[j].append(d)
    if not a.a:
        put(int(a.b < 0 if strict else a.b != 0), c)
    elif strict:
        if a.a > 0:
            n = (-a.b-1)//a.a
            put(1, c.restrict(hi=n))
            put(0, c.restrict(lo=n+1))
        else:
            n = a.b//(-a.a)
            put(0, c.restrict(hi=n))
            put(1, c.restrict(lo=n+1))
    elif a.b % a.a:
        put(1, c)
    else:
        n = -a.b//a.a
        put(0, c.restrict(n, n))
        put(1, c.restrict(hi=n-1))
        put(1, c.restrict(lo=n+1))
    return parts


def resolve(fn):
    code = fn.__code__
    if code.co_argcount != 1 or code.co_varnames != ('x',) or code.co_kwonlyargcount or code.co_flags & ~19:
        raise ValueError('unsupported signature')
    insns = ops(fn)
    if any(i.opname not in seen_ops or (i.opname in branches and
           (i.argval not in insns or i.argval <= i.offset)) for i, _ in insns.values()):
        raise ValueError('unsupported control')
    def integer(x):
        if type(x) is not int:
            raise ValueError('not an exact int')
        return Aff(0,x)
    todo = [(Cell(r),min(insns),(),(),(0,0,0)) for r in (0,1)]
    leaves = []
    while todo:
        c, pc, stack, trace, (n,b,w) = todo.pop()
        i, succ = insns[pc]
        o, v = i.opname, i.argval
        stack = list(stack)
        trace += (pc,)
        count = n+1,b+int(o in branches),w+int(o=='BINARY_OP')
        if o == 'RESUME':
            if pc != min(insns) or i.arg != 0: raise ValueError('noninitial resume')
        elif o == 'LOAD_FAST':
            if v != 'x': raise ValueError('unknown local')
            stack.append(Aff(2,c.parity))
        elif o == 'LOAD_CONST':
            stack.append(integer(v))
        elif o in ('BINARY_OP','COMPARE_OP'):
            y, x = stack.pop(), stack.pop()
            if not isinstance(x,Aff) or not isinstance(y,Aff): raise ValueError('wrong arithmetic operand')
            if o == 'COMPARE_OP':
                if v not in ('<','>'): raise ValueError('bad comparison')
                stack.append(LessThanZero(x.minus(y) if v=='<' else y.minus(x)))
            elif i.argrepr == '+':
                stack.append(Aff(x.a+y.a,x.b+y.b))
            elif i.argrepr == '*' and not (x.a and y.a):
                stack.append(Aff(x.a*y.b+x.b*y.a,x.b*y.b))
            elif i.argrepr == '&' and y == Aff(0,1) and x.a % 2 == 0:
                stack.append(Aff(0,x.b%2))
            else:
                raise ValueError('unsupported arithmetic')
        elif o in branches:
            x = stack.pop()
            for truth, cs in enumerate(branch(c,x)):
                target = v if truth == int(o=='POP_JUMP_IF_TRUE') else succ
                if target not in insns: raise ValueError('missing branch target')
                todo.extend((d,target,tuple(stack),trace,count) for d in cs)
            continue
        elif o == 'BUILD_TUPLE':
            if v!=2: raise ValueError('unsupported tuple')
            y,x=stack.pop(),stack.pop()
            if not isinstance(x,Aff) or not isinstance(y,Aff):
                raise ValueError('noninteger pair component')
            stack.append(Pair(x,y))
        else:
            if o=='RETURN_CONST':
                if type(v) is not tuple or len(v)!=2: raise ValueError('nonpair return constant')
                out = Pair(*map(integer,v))
            else:
                out = stack.pop()
            if stack or not isinstance(out,Pair) or out.status not in (Aff(0,0),Aff(0,1)) or not isinstance(out.payload,Aff):
                raise ValueError('bad observable')
            leaves.append((c,out.status.b,out.payload,trace,count))
            continue
        if succ not in insns: raise ValueError('missing fallthrough')
        todo.append((c,succ,tuple(stack),trace,count))
    # Independent completeness and non-overlap check on integer endpoints.
    for r in (0,1):
        cs=sorted((q[0] for q in leaves if q[0].parity==r),key=lambda x:(x.lo is not None,x.lo))
        if not cs or cs[0].lo is not None or cs[-1].hi is not None or any(
            a.hi is None or b.lo is None or a.hi+1!=b.lo for a,b in zip(cs,cs[1:])):
            raise ValueError('incomplete partition')
    return leaves


def compare(a,b):
    credits=[]; mismatches=[]; pairs=0
    for c,s,f,_,u in a:
        for d,t,g,_,v in b:
            if c.parity!=d.parity or (q:=c.restrict(d.lo,d.hi)) is None: continue
            pairs+=1
            if s!=t or (f!=g and not (q.lo is not None and q.lo==q.hi and f.at(q.lo)==g.at(q.lo))):
                k=q.point()
                if s==t and f.at(k)==g.at(k):
                    k+=-1 if q.hi==k else 1
                require(s!=t or f.at(k)!=g.at(k),'counterexample failed replay')
                mismatches.append((q,2*k+q.parity))
            else:
                credits.append(tuple(y-x for x,y in zip(u,v)))
    return None if mismatches else tuple(map(max,zip(*credits))),mismatches,pairs


def pinned_cuts():
    if sys.implementation.name!='cpython' or sys.version_info[:3]!=(3,12,14):
        raise ValueError('requires pinned interpreter family')
    fs=(old,replacement,omitted_refusal)
    def digest(fn):
        return hashlib.sha256(marshal.dumps(fn.__code__.replace(co_filename="bytecode_cut.py"))).hexdigest()
    require(tuple(map(digest,fs)) == (
        '633f41b85371ec701e537b902f5b66dfa6c027b613ef36a2e4e521a01ee02cb4',
        '06deac68e4b41d278a5c204314e4464ffd831bb8215eb84ce8feb521b11d79b1',
        'd77210745a0471b54fcabb1da9ada5f348272051bb6c1c67bd15e3d14658f5c6',
    ), 'compiled artifact identity mismatch')
    return fs, digest, tuple(map(resolve,fs))


def main():
    fs, digest, cuts = pinned_cuts()
    def nonlinear(x):
        return (0,x*x)
    try:
        resolve(nonlinear)
    except ValueError as why:
        require(str(why)=='unsupported arithmetic','wrong refusal for nonlinear term')
    else:
        raise AssertionError('nonlinear term was not refused')
    def pair_at_branch(x):
        if (x,0): return (1,0)
        return (0,0)
    try:
        resolve(pair_at_branch)
    except ValueError as why:
        require(str(why)=='unsupported branch operand','wrong refusal for pair branch')
    else:
        raise ValueError('unsupported pair branch was accepted')
    def wrong_parity_result(x):
        if x<0: return (1,0)
        if x>255: return (1,0)
        return (0,x*3)
    change, counter, _ = compare(cuts[0],resolve(wrong_parity_result))
    require(change is None and [(c.parity,x) for c,x in counter]==[(1,1)],'wrong-parity control')
    credit,no,pairs=compare(cuts[0],cuts[1])
    removed,broken,bpairs=compare(cuts[0],cuts[2])
    require((credit,no,pairs)==((0,0,1),[],6),'unexpected exact credit')
    require(removed is None and bpairs==6 and [x for _,x in broken]==[257,256],'missing-refusal control')
    for parity in (0,1):
        for a in range(-9,10):
            for b in range(-11,12):
                for strict in (False,True):
                    out=split(Cell(parity,-9,9),Aff(a,b),strict)
                    for k in range(-9,10):
                        hit=[j for j,part in enumerate(out) for c in part if c.lo<=k<=c.hi]
                        require(hit==[int(a*k+b<0 if strict else a*k+b!=0)],'incorrect guard split')
    g=random.Random(742038)
    domain=sorted(set(range(-256,512))|{x for k in range(1,513) for x in (
        (1<<k)+g.randrange(0,257),-((1<<k)+g.randrange(0,257)))})
    completed = 0
    for fn,cut in zip(fs,cuts):
        for x in domain:
            k,r=divmod(x,2)
            [(c,s,f,t,_)]=[q for q in cut if q[0].parity==r and
                           (q[0].lo is None or q[0].lo<=k) and (q[0].hi is None or k<=q[0].hi)]
            # The monitor omits initial RESUME; count only completed matches.
            require(observed(fn,x)==((s,f.at(k)),t[1:]),f'VM mismatch: {fn.__name__}, {x}')
            completed += 1
    require(completed==len(domain)*len(fs),'incomplete VM replay')
    print(sys.version.split()[0], 'cells',list(map(len,cuts)), 'credit',credit,
          'unrepairable witnesses',sorted(x for _,x in broken), 'VM trace/return checks',completed)
    for fn, cut in zip(fs,cuts):
        print(fn.__name__,digest(fn),
              sorted((c.parity,str(c.lo),str(c.hi),s,(f.a,f.b),n) for c,s,f,_,n in cut))


if __name__=='__main__':
    main()
