from time import perf_counter_ns
from statistics import median
from random import Random
from frontier import credit,check_credit,refute
from stairs import *

def brute(leaves,work=None):
    # Same balanced tree, an efficient final 2-D normalization on each node;
    # only the cross-product is different, not the tree or output task.
    def go(i,j):
        if i==j:return None
        if i+1==j:return leaves[i].front
        m=(i+j)//2
        a,b=go(i,m),go(m,j)
        if a is None:return b
        if b is None:return a
        if work is not None:work[0]+=len(a)*len(b)
        return normalize({(max(x,u),max(y,v)) for x,y in a for u,v in b})
    return go(0,len(leaves))

def controls():
    huge=10**80
    p={'g':{(0,4):(),(2,3):(),(4,0):()}}
    q={'g':{(5,5):()},'wrong-order':{(0,0):()}}
    n=build(obligations(p,q)); assert n.front==() and countercontext(n,(huge,huge))[0]=='wrong-order'
    assert build(obligations(p,{})).front is None
    r=build(obligations({'g':{(0,huge):(),(huge,0):()}},{'g':{(0,0):()}}))
    assert accepts(r.front,(huge,0)) and not accepts(r.front,(huge-1,0))
    assert intersect(((1,4),(2,1)),((1,3),(2,2)))==((1,4),(2,2))

def seeded():
    rng=Random(391441);decisions=negative=full=oldroots=0
    for cut in range(650):
        p={g:{z:() for z in normalize((rng.randrange(1,35),rng.randrange(1,35)) for _ in range(rng.randrange(0,12)))} for g in range(3)}
        q={g:{z:() for z in normalize((rng.randrange(1,35),rng.randrange(1,35)) for _ in range(rng.randrange(0,8)))} for g in range(3)}
        ls=obligations(p,q);n=build(ls)
        v=credit(p,q);assert n.front==(None if v is None else tuple(sorted(v)))
        assert n.front==brute(ls)
        if ls:
            i=rng.randrange(len(ls)); a=list(ls);a[i]=bound('replacement',(4,7),((0,5),(5,0)))
            updated=replace(n,i,a[i])
            assert updated.front==brute(tuple(a)) and n.front==brute(ls);oldroots+=1
        for _ in range(22):
            c=(rng.randrange(-33,39),rng.randrange(-33,39))
            f=refute(p,q,c); d=countercontext(n,c); decisions+=1
            assert (d is None)==(f is None)==accepts(n.front,c)
            if d:
                g,z,y=d; assert y in q[g] and not accepts(normalize(p[g]),z);negative+=1
            elif ls:
                cert=certificate(n,c)
                # The Pareto checker expects the exact coordinatewise maxima
                # of chosen differences, not nonminimal offered credit c.
                m=tuple(max(x[i]-y[i] for g,y,x in cert) for i in range(2))
                assert check_credit(p,q,m,cert) and m[0]<=c[0] and m[1]<=c[1];full+=1
    print(f'{cut+1} A/B cuts; {decisions} exact signed decisions; {negative} failed-budget witnesses; {full} full positive witnesses; {oldroots} immutable historical roots')

def time(f,n=7):
    a=[];v=None
    for _ in range(n):
        t=perf_counter_ns();v=f();a.append((perf_counter_ns()-t)/1e6)
    return v,median(a)

def timed():
    r=Random(383); ls=[]
    for i in range(128):
        a=tuple((j*3+r.randrange(3)-61,79-j*3+r.randrange(3)) for j in range(64))
        ls.append(bound(i,(i%23,i%31),a))
    wc=[0];ws=[0]; root=build(ls,ws);assert root.front==brute(ls,wc)
    aa,t= time(lambda:build(ls).front);bb,u=time(lambda:brute(ls))
    assert aa==bb
    print(f'dense matched: {len(aa)} exact output points, {ws[0]} events vs {wc[0]} pairs; seven runs Python: sweep {t:.3f} ms, Cartesian {u:.3f} ms')
    c=(800,800); w,ct=time(lambda:certificate(root,c))
    assert len(w)==128; print(f'full positive emission separately: {len(w)} obligations, {ct:.3f} ms median')
    new=[(j*37%128,bound(j,(-4,2),tuple((k,64-k) for k in range(64)))) for j in range(64)]
    def changes(incremental):
        x=ls[:];n=root;out=[]
        for p,v in new:
            x[p]=v;n=replace(n,p,v) if incremental else build(x);out.append(n.front)
        return out
    a,it=time(lambda:changes(True));b,bt=time(lambda:changes(False));assert a==b
    print(f'64 single-obligation changes, same sweep math: persist {it:.3f} ms vs cold {bt:.3f} ms (seven runs; historical materialization excluded)')
if __name__=='__main__':controls();seeded();timed()
