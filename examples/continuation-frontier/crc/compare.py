from random import Random
from time import perf_counter_ns
from statistics import median
from rangeplan import local_front,local_weighted,vector_front
import sys

def greedy(rs,cap,hole):
    if any(e-s>cap for s,e,_ in rs):return None
    out=[]
    for s,e,_ in rs:
        if out and s-out[-1][2]<=hole and e-out[-1][1]<=cap:
            k,x,_=out[-1];out[-1]=(k,x,e)
        else:out.append((0,s,e))
    return (len(out),sum(e-s for _,s,e in out)),tuple(out)

def sweep(rs,cap):
    hs={-1}|{v[0]-u[1] for u,v in zip(rs,rs[1:])}
    return vector_front(x for h in hs if (x:=greedy(rs,cap,h)))

def compare():
    r=Random(20261129)
    losses=missing=cases=0; first=None
    for n in range(3,11):
        for p in range(75):
            end=0; rs=[]
            for i in range(n):
                s=end+r.randrange(8);end=s+r.randrange(1,12);rs.append((s,end,i))
            cap=r.randrange(max(e-s for s,e,_ in rs),end+1)
            exact=local_front(rs,0,cap); approx=sweep(rs,cap);cases+=1
            assert all(any(k<=i and b<=j for k,b in exact) for i,j in approx)
            diff=set(exact)-set(approx)
            if diff:
                losses+=1;missing+=len(diff)
                if first is None:first=(rs,cap,sorted(exact),sorted(approx))
    print('Greedy hole-threshold sweep + identical hard span cap:',cases,'cuts; worse or incomplete at',losses,'cuts;',missing,'missed exact points; first',first)

def timed(fn,harness=7):
    ts=[]; out=None
    for _ in range(harness):
        t=perf_counter_ns();out=fn();ts.append((perf_counter_ns()-t)/1e6)
    return out,round(median(ts),4)

def time():
    r=Random(66)
    for n in (8,32,128,512):
        end=0;rs=[]
        for i in range(n):
            s=end+r.randrange(8);end=s+r.randrange(8,65);rs.append((s,end,i))
        c=275; w=(13,1)
        f,t=timed(lambda:local_front(rs,0,c))
        g,dt=timed(lambda:local_weighted(rs,0,c,*w))
        h,gt=timed(lambda:sweep(rs,c))
        scr=lambda k:(sum(i*j for i,j in zip(k,w)),k)
        assert min(f,key=scr)==g[0]
        print(n,'bodies; full DP',t,'ms; linear weighted',dt,'ms; greedy all thresholds',gt,'ms; score exact/greedy',scr(g[0])[0],min(map(scr,h))[0])

if __name__=='__main__':compare();time()

from rangeplan import WeightedAppend
def append_checks():
    r=Random(913)
    n=0
    for trial in range(100):
        rs=[]; e=0; cap=r.randrange(3,47)
        w=(r.randrange(20),r.randrange(5)); x=WeightedAppend(0,cap,*w)
        wants=[]
        for i in range(16):
            s=e+r.randrange(7);e=s+r.randrange(1,13);rs.append((s,e,i))
            f=local_front(rs,0,cap)
            want=min(f,key=lambda c:(c[0]*w[0]+c[1]*w[1],c)) if f else None
            assert x.append(s,e)==want
            wants.append(want);n+=1
        assert [x.cost(j) for j in range(1,17)]==wants
        for j,want in enumerate(wants,1):
            p=x.plan(j)
            assert (p[0] if p else None)==want
            if p:assert p[0]==(len(p[1]),sum(e-s for _,s,e in p[1]))
    print('ordered append: 1600 finite prefix values and retained predecessor paths')
    r=Random(914); rs=[];e=0
    for i in range(1024):
        s=e+r.randrange(10);e=s+r.randrange(8,60);rs.append((s,e,i))
    def inc():
        x=WeightedAppend(0,275,13,1)
        return [x.append(s,e) for s,e,_ in rs]
    def cold():
        # Same O(k) solver, compare costs only, exclude witness materialization.
        out=[]
        for j in range(1,len(rs)+1):
            x=WeightedAppend(0,275,13,1)
            for i in range(j):
                s,e,_=rs[i];x.append(s,e)
            out.append(x.cost(j))
        return out
    made,fast=timed(inc,5);check,slow=timed(cold,5);assert made==check
    print('1024 growing prefixes, identical scalar costs, five-run medians:',fast,'ms append vs',slow,'ms cold; no I/O or path materialization')
if __name__=='__main__':append_checks()
