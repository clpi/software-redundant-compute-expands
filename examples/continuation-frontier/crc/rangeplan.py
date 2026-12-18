"""Exact range-plan projection of the whole-body polynomial CRC contract."""
from collections import defaultdict, deque
from planner import relation, intersect, entails
from observer import XZ

def vector_front(rows):
    # (number of calls, transferred bytes) minimization; deterministic witness.
    best={}
    for c,w in rows:
        if c not in best or w<best[c]: best[c]=w
    out={}; low=float('inf')
    for (t, b), w in sorted(best.items()):
        if b<low: out[t,b]=w; low=b
    return out

def mandatory_sets(a,b,mod):
    groups=defaultdict(int)
    for i,(x,y) in enumerate(zip(a,b,strict=True)):
        groups[relation(x,y,mod)] |= 1<<i
    states={(0,1)}
    for r in sorted(k for k in groups if k is not None):
        states |= {z for s in states if (z:=intersect(s,r)) is not None}
    need={}
    for s in sorted(states):
        m=0
        for r, bits in groups.items():
            if r is None or not entails(s,r): m|=bits
        need.setdefault(m,s[0])
    minimal={}
    for m in sorted(need,key=lambda m:(m.bit_count(),m)):
        if not any(m & s == s for s in minimal): minimal[m]=need[m]
    return minimal,len(states)

def ordered_objects(layout,caps):
    obj=defaultdict(list)
    for i,(key,s,e) in enumerate(layout):
        if not isinstance(s,int) or not isinstance(e,int) or not 0<=s<e:
            raise ValueError('expected nonempty half-open bodies')
        obj[key].append((s,e,i))
    for key,rs in obj.items():
        rs.sort()
        if key not in caps or not isinstance(caps[key],int) or caps[key]<=0:
            raise ValueError('missing or invalid object span')
        if any(u[1]>v[0] for u,v in zip(rs,rs[1:])):
            raise ValueError('bodies must not overlap')
    return obj

def ranges(parents,rs,key,t,j):
    path=[]
    for depth in range(t,0,-1):
        i=parents[depth][j];path.append((key,rs[i][0],rs[j-1][1])); j=i
    return tuple(reversed(path))

def local_front(rs,key,cap):
    n=len(rs)
    if not n:return {(0,0):()}
    if any(e-s>cap for s,e,_ in rs):return {}
    parents=[None]; prev=[0]+[None]*n
    out={};low=float('inf')
    for t in range(1,n+1):
        q=deque(); cur=[None]*(n+1); par=[None]*(n+1)
        for j,(_,e,_) in enumerate(rs,1):
            i=j-1
            if prev[i] is not None:
                v=prev[i]-rs[i][0]
                while q and v<q[-1][0]: q.pop()
                q.append((v,i))
            while q and e-rs[q[0][1]][0]>cap:q.popleft()
            if q: cur[j]=e+q[0][0];par[j]=q[0][1]
        parents.append(par); prev=cur
        if cur[n] is not None and cur[n]<low:
            low=cur[n];out[t,low]=t
    return {c:ranges(parents,rs,key,t,n) for c,t in out.items()}

class WeightedAppend:
    """Version-prefix cost and witnesses on one sorted required-range stream."""
    def __init__(self,key,cap,call,byte):
        if call<0 or byte<0 or cap<=0:raise ValueError('invalid span or prices')
        self.key=key; self.cap=cap; self.call=call; self.byte=byte
        self.rs=[]; self.dp=[(0,0,0)]; self.par=[None]; self.q=deque()
    def append(self,s,e):
        if not 0<=s<e or (self.rs and self.rs[-1][1]>s):
            raise ValueError('not an ordered right append')
        i=len(self.rs); self.rs.append((s,e)); q=self.q
        if self.dp[i] is not None:
            p,t,b=self.dp[i]; v=(p-self.byte*s,t,b-s)
            while q and v<q[-1][0]:q.pop()
            q.append((v,i))
        while q and e-self.rs[q[0][1]][0]>self.cap:q.popleft()
        if q:
            (p,t,b),i=q[0]; self.dp.append((p+self.call+self.byte*e,t+1,b+e));self.par.append(i)
        else:self.dp.append(None);self.par.append(None)
        return self.cost(len(self.rs))
    def cost(self,j):
        if not 0<=j<=len(self.rs):raise IndexError(j)
        return self.dp[j][1:] if self.dp[j] is not None else None
    def plan(self,j):
        c=self.cost(j)
        if c is None:return None
        path=[]
        while j:
            i=self.par[j];path.append((self.key,self.rs[i][0],self.rs[j-1][1]));j=i
        return c,tuple(reversed(path))

def local_weighted(rs,key,cap,call,byte):
    w=WeightedAppend(key,cap,call,byte)
    for s,e,_ in rs:w.append(s,e)
    return w.plan(len(rs))

def solve(a,b,layout,caps,mod=XZ,weights=None):
    if len(a)!=len(layout) or len(b)!=len(layout):raise ValueError('length')
    if weights is not None and (len(weights)!=2 or any(v<0 for v in weights)):
        raise ValueError('two nonnegative prices required')
    obj=ordered_objects(layout,caps); sets,states=mandatory_sets(a,b,mod)
    out=[]; memo={}
    for m,t in sets.items():
        acc={(0,0):()}
        for key,rs in sorted(obj.items()):
            take=tuple(r for r in rs if m>>r[2]&1)
            k=(key,take)
            if k not in memo:
                if weights is None:memo[k]=local_front(take,key,caps[key])
                else:
                    plan=local_weighted(take,key,caps[key],*weights)
                    memo[k]={plan[0]:plan[1]} if plan else {}
            loc=memo[k]
            acc=vector_front(((u+x,v+y),w+z) for (u,v),w in acc.items() for (x,y),z in loc.items())
            if not acc:break
        out.extend((c,(t,w)) for c,w in acc.items())
    result=vector_front(out)
    if weights is not None and result:
        p,q=weights; c=min(result,key=lambda c:(p*c[0]+q*c[1],c))
        result={c:result[c]}
    return result, (states,len(sets),len(memo))
