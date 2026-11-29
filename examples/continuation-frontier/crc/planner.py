"""Exact body-read cost frontier; no CRC polynomial factorization."""
from observer import gcd, xgcd, div, mul, rem, XZ

def relation(a,b,M):
    g,u,_=xgcd(a,M)
    n=div(M,g)
    if rem(b,g): return None
    return rem(mul(u,div(b,g)),n),n

def intersect(left,right):
    a,m=left; b,n=right
    g,u,_=xgcd(m,n)
    q,r=divrem(a^b,g)
    if r: return None
    v=div(n,g)
    d=mul(m,v)
    return rem(a^mul(m,rem(mul(q,u),v)),d),d

def divrem(a,b):
    from observer import divmod2
    return divmod2(a,b)

def entails(big,small):
    a,m=big;b,n=small
    return rem(m,n)==0 and rem(a^b,n)==0

def included(a,b):
    return all(x<=y for x,y in zip(a,b,strict=True))

def solve(old,new,cost,M=XZ):
    entries=list(zip(old,new,cost,strict=True))
    if not entries: return {(): ((),0)}, 1, 0
    n=len(entries[0][2])
    groups={}
    for i,(a,b,c) in enumerate(entries):
        assert len(c)==n and all(y>=0 for y in c)
        groups.setdefault(relation(a,b,M),[]).append(i)
    states={(0,1)}
    work=0
    for r in sorted(k for k in groups if k is not None):
        nxt=set()
        for s in states:
            work+=1
            j=intersect(s,r)
            if j is not None: nxt.add(j)
        states.update(nxt)
    frontier={}
    for s in sorted(states):
        required=tuple(sorted(i for r,ids in groups.items() if r is None or not entails(s,r) for i in ids))
        c=tuple(sum(cost[i][j] for i in required) for j in range(n))
        key=(required,s[0])
        if c in frontier:
            frontier[c]=min(key,frontier[c])
            continue
        if any(included(d,c) for d in frontier): continue
        for d in [d for d in frontier if included(c,d)]: del frontier[d]
        frontier[c]=key
    return frontier,len(states),work
