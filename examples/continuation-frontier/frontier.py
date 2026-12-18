"""Executable reference: contextual Pareto admissibility on finite ordered cuts."""
from dataclasses import dataclass
from types import MappingProxyType

@dataclass(frozen=True)
class Plan:
    left:object
    right:object=None
    def __iter__(self):
        waiting=[self]
        while waiting:
            x=waiting.pop()
            if x.right is None:yield x.left
            else:waiting.extend((x.right,x.left))
    def __lt__(self,other):return tuple(self)<tuple(other)

def freeze(t):
    return MappingProxyType({k:MappingProxyType(v) for k,v in t.items()})

def le(a,b):return all(x<=y for x,y in zip(a,b,strict=True))
def plus(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
def minus(a,b):return tuple(x-y for x,y in zip(a,b,strict=True))
def join(a,b):return tuple(max(x,y) for x,y in zip(a,b,strict=True))

def add(f,c,w):
    if c in f:
        if w<f[c]:f[c]=w
        return
    if any(le(x,c) for x in f):return
    for x in [x for x in f if le(c,x)]: del f[x]
    f[c]=w

def compose(a,b,work=None):
    """Tables (input, output) -> {vector : ordered realization}."""
    idx={}
    for (v,w),f in b.items():idx.setdefault(v,[]).append((w,f))
    c={}
    for (u,v),f in a.items():
        for w,g in idx.get(v,()):
            out=c.setdefault((u,w),{})
            for x,px in f.items():
                for y,py in g.items():
                    if work is not None:work[0]+=1
                    add(out,plus(x,y),Plan(px,py))
    return freeze(c)

def table(rows,n):
    out={}
    for i,j,c,k in rows:
        if len(c)!=n or any(not isinstance(x,int) or x<0 for x in c):
            raise ValueError("expected nonnegative integer costs, with declared arity")
        add(out.setdefault((i,j),{}),c,Plan(k))
    return freeze(out)

def at(t,s):
    return {v:f for (u,v),f in t.items() if u==s}

@dataclass(frozen=True)
class Node:
    lo:int
    hi:int
    profile:dict
    left:object=None
    right:object=None

def build(xs,l=0,r=None,work=None):
    if r is None:r=len(xs)
    if l>=r:raise ValueError("empty cut")
    if r==l+1:return Node(l,r,xs[l])
    m=(l+r)//2
    a=build(xs,l,m,work);b=build(xs,m,r,work)
    return Node(l,r,compose(a.profile,b.profile,work),a,b)

def replace(node,idx,t,work=None):
    if not node.lo<=idx<node.hi:raise IndexError(idx)
    if node.lo==idx and node.hi==idx+1:
        return node if node.profile==t else Node(idx,idx+1,t)
    a,b=node.left,node.right
    if idx<a.hi:a=replace(a,idx,t,work)
    else:b=replace(b,idx,t,work)
    if a is node.left and b is node.right:return node
    return Node(node.lo,node.hi,compose(a.profile,b.profile,work),a,b)

def credit(p,q):
    """Minimal signed credit vectors for replacing q by p.
    None means q has no required result; {} means impossible.
    Full order of behavior belongs in endpoint IDs, if it is observable.
    """
    result=None
    for goal,fs in sorted(q.items()):
        if goal not in p:return {}
        for y in sorted(fs):
            sub={}
            for x in sorted(p[goal]):add(sub,minus(x,y),((goal,y,x),))
            if result is None:result=sub
            else:
                out={}
                for a,wa in result.items():
                    for b,wb in sub.items():add(out,join(a,b),wa+wb)
                result=out
    return result

def check_credit(p,q,c,w):
    """Local certificate checker: need not trust the optimizing join loop."""
    want={(s,y) for s,fs in q.items() for y in fs}
    if len(w)!=len(want) or {(s,y) for s,y,_ in w}!=want:return False
    if not all(x in p.get(s,{}) and le(minus(x,y),c) for s,y,x in w):return False
    if w:
        vals=[minus(x,y) for s,y,x in w]
        return c==tuple(map(max,zip(*vals)))
    return False # no-target sentinel is checked separately

def feasible(f,c):return f is None or any(le(x,c) for x in f)

def refute(p,q,c):
    """A context that permits q under this credit but not p: endpoint + budget."""
    for goal,fs in sorted(q.items()):
        for y in sorted(fs):
            cap=plus(y,c)
            if not any(le(x,cap) for x in p.get(goal,{})):
                return goal,cap,y
    return None
