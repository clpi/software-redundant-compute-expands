"""Two explicit budget views over the same exact symbolic observations."""
from dataclasses import dataclass
from symbolic_bytecode import split


@dataclass(frozen=True)
class Region:
    cell: object
    delta: tuple | None  # None means a semantic disagreement everywhere.

    @property
    def witness(self):
        return 2*self.cell.point()+self.cell.parity


def align(before, after):
    """Inputs are total partitions from the pinned checker, not external claims."""
    rows = []
    for a,s,f,_,u in before:
        for b,t,g,_,v in after:
            if a.parity != b.parity or (q := a.restrict(b.lo,b.hi)) is None:
                continue
            if s != t:
                rows.append(Region(q,None))
                continue
            yes,no = split(q,f.minus(g),False)
            delta = tuple(y-x for x,y in zip(u,v,strict=True))
            rows.extend(Region(c,delta) for c in yes)
            rows.extend(Region(c,None) for c in no)
    return tuple(rows)


def vector(v, nonnegative=False):
    if type(v) is not tuple or len(v) != 3 or any(type(x) is not int for x in v):
        raise ValueError('expected three exact integer axes')
    if nonnegative and any(x < 0 for x in v):
        raise ValueError('weights must be nonnegative')
    return v


@dataclass(frozen=True)
class Independent:
    caps: tuple

    def __post_init__(self):
        vector(self.caps)

    def excludes(self,d):
        return tuple(i for i,(cap,x) in enumerate(zip(self.caps,d)) if x>cap)


@dataclass(frozen=True)
class Weighted:
    weights: tuple
    cap: int

    def __post_init__(self):
        vector(self.weights,True)
        if type(self.cap) is not int:
            raise ValueError('expected exact integer cap')

    def value(self,d):
        return sum(a*b for a,b in zip(self.weights,d))

    def excludes(self,d):
        return ('weighted-cost',) if self.value(d)>self.cap else ()


def query(rows,policy):
    """Safe regions and (region, reasons, same-input witness) exclusions."""
    if type(policy) not in (Independent,Weighted):
        raise ValueError('unsupported cost policy')
    good,bad = [],[]
    for r in rows:
        reasons = ('semantic-disagreement',) if r.delta is None else policy.excludes(r.delta)
        (bad if reasons else good).append((r,reasons,r.witness) if reasons else r)
    return tuple(good),tuple(bad)


def uniform(rows,policy):
    """Exact signed threshold and attaining witnesses; None for semantic refusal."""
    if type(policy) not in (Independent,Weighted):
        raise ValueError('unsupported cost policy')
    if not rows or any(r.delta is None for r in rows):
        return None
    if type(policy) is Weighted:
        r = max(rows,key=lambda r:policy.value(r.delta))
        return policy.value(r.delta),r.witness
    rs = tuple(max(rows,key=lambda r:r.delta[i]) for i in range(3))
    return tuple(r.delta[i] for i,r in enumerate(rs)),tuple(r.witness for r in rs)
