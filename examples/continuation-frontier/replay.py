"""Independent Cartesian enumerator, budget countercontexts and dynamic replay."""
from frontier import *
from itertools import product
from random import Random
from collections import defaultdict
from time import perf_counter_ns
from statistics import median
import json

def oracle(layers,start,d):
    paths=[(start,(0,)*d,())]
    for rs in layers:
        paths=[(end,tuple(a+b for a,b in zip(c,k)),path+(tag,))
               for p,c,path in paths for beg,end,k,tag in rs if p==beg]
    ret=defaultdict(set)
    for s,c,_ in paths:ret[s].add(c)
    return {s:{c for c in f if not any(x!=c and all(a<=b for a,b in zip(x,c)) for x in f)}
            for s,f in ret.items()}

def costs(t,s):return {g:set(f) for g,f in at(t,s).items()}

def independent_credit(p,q):
    # Enumerate every possible matching assignment; optimize only after deriving all maxima.
    choices=[]
    for g,vs in q.items():
        for y in vs:
            choices.append([tuple(a-b for a,b in zip(x,y)) for x in p.get(g,[])])
    if not choices:return None
    c={tuple(map(max,zip(*w))) for w in product(*choices)}
    return {x for x in c if not any(x!=y and all(a<=b for a,b in zip(y,x)) for y in c)}

def rows(r,d,n):
    # Named behavior at boundaries; identical axis dictionaries in all consumers.
    return [(i,j,tuple(r.randrange(7) for _ in range(d)),(n,i,j,c))
            for i in range(3) for j in range(3) for c in range(r.randrange(3))]

def report(key,**d):print(json.dumps(dict(result=key,**d),sort_keys=True))

def controls():
    # Raw route is cheaper at the first boundary. Sparse heat map is cheaper than
    # block index on raw input. Only paired immutable packing+block index wins.
    a=table([('begin','raw',(1,1),'write_raw'),('begin','packed',(3,3),'write_packed')],2)
    b=table([('raw','answer',(9,9),'index_sparse'),('raw','answer',(12,12),'build_then_index_block'),
             ('packed','answer',(1,1),'reuse_block_index'),
             ('packed','wrong-order',(0,0),'drop_order')],2)
    f=at(compose(a,b),'begin')
    assert {k:tuple(p) for k,p in f['answer'].items()}=={(4,4):('write_packed','reuse_block_index')}
    assert {k:tuple(p) for k,p in f['wrong-order'].items()}=={(3,3):('write_packed','drop_order')}
    try:a['invalid']=0
    except TypeError:pass
    else:raise AssertionError('mutable retained profile')
    assert credit(at(b,'raw'),at(b,'packed'))=={}  # wrong-order is a distinct required exact exit
    good={s:v for s,v in at(b,'packed').items() if s=='answer'}
    assert set(credit(at(b,'raw'),good))=={(8,8)}
    assert refute(at(b,'raw'),good,(2,2))==('answer',(3,3),(1,1))
    # An incomparable replacement threshold: neither positive linear search
    # on prefix costs nor an arbitrary scalar credit suffices for all weights.
    p={0:{(0,4):(),(2,3):(),(4,0):()}};q={0:{(5,5):()}}
    z=credit(p,q);assert set(z)=={(-5,-1),(-3,-2),(-1,-5)}
    assert credit(p,{}) is None and credit({},q)=={}
    report('standing controls',joint=[4,4],eager=[10,10],thresholds=sorted(z))

def cases():
    r=Random(20261129)
    n=queries=edges=0
    for d in (1,2,3,5):
        for case in range(90):
            layers=[rows(r,d,i) for i in range(4)]
            ts=[table(x,d) for x in layers]
            saved=build(ts); ix=r.randrange(4); layers[ix]=rows(r,d,ix)
            ts[ix]=table(layers[ix],d); new=replace(saved,ix,ts[ix])
            cold=build(ts)
            assert cold.profile==new.profile
            for s in range(3):
                assert costs(new.profile,s)==oracle(layers,s,d);n+=1
                edges+=sum(len(v) for v in costs(new.profile,s).values())
                for g,f in at(new.profile,s).items():
                    for c,path in f.items():
                        st=s; spent=(0,)*d
                        for rs,k in zip(layers,path,strict=True):
                            (a,b,cost0,_), = [x for x in rs if x[3]==k]
                            assert a==st; st=b; spent=plus(spent,cost0)
                        assert st==g and spent==c
            # Signed thresholds with bounded independent exhaustive witness assignment:
            # Choose goals and small per-goal subsets over first two stages.
            z=compose(ts[0],ts[1]); p={g:dict(list(sorted(f.items()))[:3]) for g,f in at(z,0).items()}
            q={g:dict(list(sorted(f.items()))[:2]) for g,f in at(z,1).items()}
            cf=credit(p,q);ex=independent_credit(p,q)
            assert (None if cf is None else set(cf))==ex
            if cf is not None:
                assert all(check_credit(p,q,c,w) for c,w in cf.items())
            for _ in range(20):
                c=tuple(r.randrange(-12,13) for i in range(d))
                w=refute(p,q,c)
                assert feasible(cf,c)==(w is None)
                if w is not None:
                    g,cap,y=w
                    assert y in q[g] and cap==plus(y,c) and not any(le(x,cap) for x in p.get(g,{}))
                queries+=1
    report('exact independent oracles',ordered_compositions=n,output_points=edges,signed_contexts=queries)

def scalable_case():
    # All endpoints encoded at their actual scope. Every option has a witness tag.
    # Normal form leaves six chains at most; adversarial antichains in other cases above.
    n=256
    def stage(k,b=0):
        return table([(i,i,(1+i,2+(i%2),3+b,4+i),(k,i,b)) for i in range(6)],4)
    ts=[stage(i) for i in range(n)]
    edits=[(i*23%n,stage(i*23%n,b)) for b in (1,2) for i in range(64)]
    def rep(incremental):
        x=ts[:];m=[0]; t=build(ts)
        before=t.profile;out=[]
        for j,v in edits:
            x[j]=v
            t=replace(t,j,v,m) if incremental else build(x,work=m)
            out.append(tuple(tuple(t.profile[(i,i)]) for i in range(6)))
        assert before==build(ts).profile
        return out,m[0]
    med={}; result={}
    for k in (1,0):
        times=[]
        for _ in range(7):
            s=perf_counter_ns(); r,w=rep(k);times.append((perf_counter_ns()-s)/1e6)
        result[k]=(r,w);med[k]=median(times)
    assert result[1][0]==result[0][0]
    report('matched cost-only incremental',stages=n,edits=len(edits),
           compositions_incremental=result[1][1],compositions_cold=result[0][1],
           median_ms_incremental=med[1],median_ms_cold=med[0])

if __name__=='__main__':controls();cases();scalable_case()
