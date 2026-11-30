"""Persistent exact prefix maxima of signed boundary events."""
from dataclasses import dataclass
from budget import vector


def add(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))


def join(a,b):
    if a is None: return b
    if b is None: return a
    sa,ma,ka=a
    sb,mb,kb=b
    value=add(sa,mb)
    maxima=tuple(max(u,v) for u,v in zip(ma,value,strict=True))
    keys=tuple(x if u>=v else y for u,v,x,y in zip(ma,value,ka,kb,strict=True))
    return add(sa,sb),maxima,keys


@dataclass(frozen=True, slots=True)
class Node:
    k: int
    event: tuple
    left: 'Node | None'
    right: 'Node | None'
    height: int
    first: int
    summary: tuple


def height(n): return n.height if n else 0


def make(k,e,l=None,r=None):
    s=(e,e,(k,)*len(e))
    s=join(l.summary if l else None,s)
    s=join(s,r.summary if r else None)
    return Node(k,e,l,r,1+max(height(l),height(r)),l.first if l else k,s)


def rotate_left(k,e,l,r):
    return make(r.k,r.event,make(k,e,l,r.left),r.right)


def rotate_right(k,e,l,r):
    return make(l.k,l.event,l.left,make(k,e,l.right,r))


def balance(k,e,l,r):
    if height(l)>height(r)+1:
        if height(l.right)>height(l.left):
            l=rotate_left(l.k,l.event,l.left,l.right)
        return rotate_right(k,e,l,r)
    if height(r)>height(l)+1:
        if height(r.left)>height(r.right):
            r=rotate_right(r.k,r.event,r.left,r.right)
        return rotate_left(k,e,l,r)
    return make(k,e,l,r)


def pop_first(n):
    if n.left is None: return n.k,n.event,n.right
    k,e,l=pop_first(n.left)
    return k,e,balance(n.k,n.event,l,n.right)


def update(n,k,delta):
    if not any(delta): return n
    if n is None: return make(k,delta)
    if k==n.k:
        e=add(n.event,delta)
        if any(e): return make(k,e,n.left,n.right)
        if n.left is None: return n.right
        if n.right is None: return n.left
        j,f,r=pop_first(n.right)
        return balance(j,f,n.left,r)
    if k<n.k: return balance(n.k,n.event,update(n.left,k,delta),n.right)
    return balance(n.k,n.event,n.left,update(n.right,k,delta))


def walk(n):
    if n:
        yield from walk(n.left)
        yield n.k,n.event
        yield from walk(n.right)


def at(n,k,z):
    """Aggregate events at keys <= k."""
    while n:
        if k<n.k:
            n=n.left
        else:
            if n.left: z=add(z,n.left.summary[0])
            z=add(z,n.event)
            n=n.right
    return z


def dot(w,d):
    return sum(a*b for a,b in zip(w,d[:3],strict=True))


def events(rows,shift=0,flip=0):
    """Compile one already-verified total partition (not a receipt validator)."""
    if type(shift) is not int or type(flip) is not int or flip not in (0,1) or not rows:
        raise ValueError('unsupported or missing argument transfer')
    per=[{},{}]
    zero=(0,0,0,0)
    for r in rows:
        c=r.cell
        d=(*r.delta,0) if r.delta is not None else (0,0,0,1)
        m=per[c.parity^flip]
        lo=None if c.lo is None else c.lo-shift
        m[lo]=add(m.get(lo,zero),d)
        if c.hi is not None:
            hi=c.hi-shift+1
            m[hi]=add(m.get(hi,zero),tuple(-v for v in d))
    return per


@dataclass(frozen=True, slots=True)
class CapIndex:
    roots: tuple
    base: tuple
    fixed: tuple | None

    @classmethod
    def empty(cls,fixed=None):
        if fixed is not None: vector(fixed,True)
        z=(0,)*(4+int(fixed is not None))
        return cls((None,None),(z,z),fixed)

    def apply(self, differences):
        """Publish a new derived root from checked, coalesced signed events."""
        roots=list(self.roots)
        base=list(self.base)
        for parity,key,d in differences:
            e=d if self.fixed is None else (*d,dot(self.fixed,d))
            if key is None:
                base[parity]=add(base[parity],e)
            else:
                roots[parity]=update(roots[parity],key,e)
        return CapIndex(tuple(roots),tuple(base),self.fixed)

    def point(self,x):
        k,r=divmod(x,2)
        return at(self.roots[r],k,self.base[r])

    def axes(self):
        choices=[]
        for r,(root,base) in enumerate(zip(self.roots,self.base,strict=True)):
            init=0 if root is None else root.first-1
            if root is None:
                choices.append(tuple((v,2*init+r) for v in base))
                continue
            _,best,keys=root.summary
            choices.append(tuple((v+score,2*k+r) if score>0 else (v,2*init+r)
                                for v,score,k in zip(base,best,keys,strict=True)))
        return tuple(max(a,b,key=lambda t:(t[0],-t[1]))
                     for a,b in zip(*choices,strict=True))

    def cap(self,w=None):
        """(exact cap, attaining inputs, failure input); failure beats all costs."""
        if w is not None: vector(w,True)
        a=self.axes()
        if a[3][0]>0: return None,(),a[3][1]
        if w is None: return tuple(t[0] for t in a[:3]),tuple(t[1] for t in a[:3]),None
        if self.fixed==w: return a[4][0],(a[4][1],),None
        best=None
        for r,(root,base) in enumerate(zip(self.roots,self.base,strict=True)):
            v=dot(w,base)
            first=0 if root is None else root.first-1
            if best is None or v>best[0]: best=(v,2*first+r)
            for k,e in walk(root):
                v+=dot(w,e)
                if v>best[0]: best=(v,2*k+r)
        return best[0],(best[1],),None


def changes(before,after):
    """Diff two complete leg event maps once; do not traverse unrelated legs."""
    z=(0,0,0,0)
    for r,(a,b) in enumerate(zip(before,after,strict=True)):
        for k in sorted(a.keys()|b.keys(),key=lambda x:(x is not None,x or 0)):
            d=tuple(y-x for x,y in zip(a.get(k,z),b.get(k,z),strict=True))
            if any(d): yield r,k,d
