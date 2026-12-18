"""Pointwise differential controls; costs are logical, not hardware timings."""
import dis
from itertools import product
from budget import align, Independent, Weighted, query, uniform
from bytecode_cut import observed
from symbolic_bytecode import Aff,Cell,pinned_cuts,require


def inside(q,x):
    k,r=divmod(x,2)
    return r == q.parity and (q.lo is None or q.lo <= k) and (q.hi is None or k <= q.hi)


def main():
    f,_,cuts=pinned_cuts()
    rows=tuple(align(cuts[0],c) for c in cuts[1:])
    require(tuple(map(len,rows))==(6,6),'partition control')
    xs=tuple(range(-17,289))+(-(1<<384), (1<<384)+1)
    def VM_cost(fn):
        names={i.offset:i.opname for i in dis.get_instructions(fn)}
        def at(x):
            result,trace=observed(fn,x)
            names_in_trace=tuple(names[i] for i in trace)
            return result,(len(trace)+1,
                sum(n.startswith('POP_JUMP_') for n in names_in_trace),
                names_in_trace.count('BINARY_OP'))
        return {x:at(x) for x in xs}
    seen=list(map(VM_cost,f))
    policies=[Independent(c) for c in product(range(-2,2), repeat=3)]
    policies += [Weighted(w,cap) for w in product(range(5),repeat=3) for cap in (-3,-1,0,1,3)]
    policies += [Weighted((1<<383,1<<384,(1<<384)+1),0)]
    count=0
    for p in policies:
        for j,rr in enumerate(rows,1):
            yes,no=query(rr,p)
            threshold=uniform(rr,p)
            if j==1 and type(p) is Weighted:
                require(threshold[0]==max(0,p.weights[2]-p.weights[1]),'scalar formula')
            if j==1 and type(p) is Independent:
                require(threshold[0]==(0,0,1),'independent formula')
            if j!=1: require(threshold is None,'semantic refusal became a budget')
            decisions=[(r,()) for r in yes]+[(r,reason) for r,reason,w in no]
            for r,reason,w in no:
                require(inside(r.cell,w),'witness is outside its cell')
                require((w in xs),'unreplayed fixture witness')
            for x in xs:
                [(region,reason)]=[(r,q) for r,q in decisions if inside(r.cell,x)]
                old,o=seen[0][x]
                new,n=seen[j][x]
                delta=tuple(b-a for a,b in zip(o,n,strict=True))
                if old!=new: expected=('semantic-disagreement',)
                elif type(p) is Weighted:
                    expected=('weighted-cost',) if sum(p.weights[i]*delta[i] for i in range(3))>p.cap else ()
                else: expected=tuple(i for i in range(3) if delta[i]>p.caps[i])
                require(reason==expected,'query differs from VM at same input')
                require(region.delta==(delta if old==new else None),'wrong aligned vector')
                count+=1
    # On an unbounded cell two unequal affine payloads agree at precisely x=6.
    r=align(((Cell(0),0,Aff(1,-3),(),(0,0,0)),),
            ((Cell(0),0,Aff(0,0),(),(0,0,0)),))
    y,n=query(r,Weighted((0,0,0),0))
    require([q.witness for q in y]==[6] and {v for _,_,v in n}=={4,8},'coincidence must not be discarded')
    for weights in ((-1,0,0),(True,0,0),(0.0,0,0),(0,0)):
        try: Weighted(weights,0)
        except ValueError: pass
        else: raise ValueError('invalid weights accepted')
    print(f'{len(policies)} policies, {count} pointwise decisions, {len(f)*len(xs)} actual VM observations')
    for p in (Independent((0,0,0)),Weighted((1,1,1),0),Weighted((1,1,2),0)):
        print(p,'least',uniform(rows[0],p),'excluded',[(q,w) for _,q,w in query(rows[0],p)[1]])
    print('omitted refusal',[(q,w) for _,q,w in query(rows[1],Weighted((0,0,0),10**200))[1]])


if __name__=='__main__':
    main()
