"""Compare persistent roots with cold region and scan oracles."""
import random
from budget import Region, Independent, Weighted, align, uniform
from correlated import compose
from prefix_index import CapIndex, changes, events, walk
from symbolic_bytecode import Cell, pinned_cuts, require


def contains(c,x):
    k,r=divmod(x,2)
    return c.parity==r and (c.lo is None or c.lo<=k) and (c.hi is None or k<=c.hi)


def check(i,legs,weights):
    rows=compose(legs)
    for r in rows:
        d=i.point(r.witness)
        require((d[3]>0) if r.delta is None else (d[3]==0 and d[:3]==r.delta),'region mismatch')
    for w in (None,*weights):
        cap,hit,bad=i.cap(w)
        oracle=uniform(rows,Independent((0,0,0)) if w is None else Weighted(w,0))
        require(cap==(oracle[0] if oracle is not None else None),'cold threshold mismatch')
        if bad is not None:
            require(i.point(bad)[3]>0 and any(r.delta is None and contains(r.cell,bad) for r in rows),
                    'unwitnessed refusal')
        else:
            for j,x in enumerate(hit):
                [d]=[r.delta for r in rows if contains(r.cell,x)]
                v=d[j] if w is None else sum(a*b for a,b in zip(w,d,strict=True))
                require(v==(cap[j] if w is None else cap),'false attaining input')
    return len(rows)


def identities(n):
    if n is None: return set()
    return {id(n)} | identities(n.left) | identities(n.right)


def valid_tree(n,lo=None,hi=None):
    if n is None:return 0
    require((lo is None or lo<n.k) and (hi is None or n.k<hi),'misordered keys')
    a=valid_tree(n.left,lo,n.k); b=valid_tree(n.right,n.k,hi)
    require(abs(a-b)<=1 and n.height==1+max(a,b),'unbalanced AVL')
    return n.height


def main():
    _,_,(old,new,bad)=pinned_cuts()
    good,broke=align(old,new),align(old,bad)
    w=(1,1,2)
    zero=({}, {})
    i=CapIndex.empty(w)
    for r in (good,broke):
        for flip in (0,1):
            j=i.apply(changes(zero,events(good))).apply(changes(zero,events(r,flip=flip)))
            check(j,((good,0,0),(r,0,flip)),(w,(3,1,8)))
    rng=random.Random(93)
    def leg(j,inject=False):
        rows=[]
        for r in (0,1):
            # Every edit introduces potentially new keys. Nonzero tail deltas
            # exercise negative infinity and concurrent +/- events.
            l=j*101+rng.randrange(-5,6); h=l+rng.randrange(3,43)
            def d(): return tuple(rng.randrange(-4,6) for _ in range(3))
            rows.extend((Region(Cell(r,None,l-1),d()),Region(Cell(r,l,h),None if inject else d()),
                         Region(Cell(r,h+1,None),d())))
        return tuple(rows),rng.randrange(-2,3),rng.randrange(2)
    live=[leg(j) for j in range(24)]
    cur=CapIndex.empty(w)
    for L in live: cur=cur.apply(changes(zero,events(*L)))
    archive=[]; refcells=0; copied=0; boundaries=0; refused=0
    for t in range(320):
        slot=0 if t%13 in (0,1) else rng.randrange(len(live))
        L=leg(slot if t%3 else t+1000,inject=t%13==0)
        delta=tuple(changes(events(*live[slot]),events(*L)))
        prev=cur
        cur=cur.apply(delta)
        boundaries+=sum(k is not None for _,k,_ in delta)
        copied+=sum(len(identities(n)-identities(b)) for n,b in zip(cur.roots,prev.roots,strict=True))
        live[slot]=L
        if t%13==0: archive.append((cur,tuple(live)))
        for n in cur.roots: valid_tree(n)
        refcells+=check(cur,live,(w,(t%7,1,8),(0,0,0)))
        refused+=cur.cap()[2] is not None
    for root,legs in archive: check(root,legs,(w,(0,17,2)))
    # Adversarial ordered insertions and exact cancellation at the same key.
    j=CapIndex.empty()
    for k in range(2048): j=j.apply(((0,k,(1,-1,0,0)),))
    for k in range(0,2048,2):j=j.apply(((0,k,(-1,1,0,0)),))
    require(valid_tree(j.roots[0])<=13 and len(list(walk(j.roots[0])))==1024 and
            j.cap()[0]==(1024,0,0),'ordered insertion or cancellation')
    print(f'320 edited roots and {len(archive)} old roots matched cold composition; {refcells} cold materialized regions')
    require(refused==25,'expected refusal coverage')
    print(f'{refused} edited roots refused')
    print(f'{boundaries} changed finite boundaries; {copied} new retained-path nodes (not total allocations)')
    print('pinned CPython receipts unchanged; ordered insertion, cancellation, refusal and attaining witnesses checked')


if __name__=='__main__':
    main()
