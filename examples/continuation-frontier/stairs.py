"""Exact two-axis signed credit; no change to arbitrary-dimensional fallback."""
from dataclasses import dataclass

# None is ALL. Empty tuple is NONE. All finite coordinates are exact integers.
def normalize(points):
    a=[]; low=None
    for x,y in sorted(points):
        if low is None or y<low:
            if a and a[-1][0]==x:a[-1]=(x,y)
            else:a.append((x,y))
            low=y
    return tuple(a)

def intersect(a,b,work=None):
    if a is None:return b
    if b is None:return a
    if not a or not b:return ()
    i=j=0; y=z=None; out=[]
    while i<len(a) or j<len(b):
        x=b[j][0] if i==len(a) else a[i][0] if j==len(b) else min(a[i][0],b[j][0])
        if i<len(a) and a[i][0]==x:
            y=a[i][1];i+=1
            if work is not None:work[0]+=1
        if j<len(b) and b[j][0]==x:
            z=b[j][1];j+=1
            if work is not None:work[0]+=1
        if y is not None and z is not None:
            t=max(y,z)
            if not out or t<out[-1][1]:out.append((x,t))
    return tuple(out)

def floor(a,x):
    # Lexicographic search at arbitrary integer x; no finite numeric sentinel.
    lo=0;hi=len(a)
    while lo<hi:
        m=(lo+hi)//2
        if a[m][0]<=x:lo=m+1
        else:hi=m
    return a[lo-1] if lo else None

def accepts(a,c):
    if a is None:return True
    v=floor(a,c[0])
    return v is not None and v[1]<=c[1]

@dataclass(frozen=True,slots=True)
class Node:
    n:int
    front:tuple|None
    obligation:tuple|None=None
    left:object=None
    right:object=None

def bound(goal,y,p):
    x0,y0=y
    return Node(1,tuple((x-x0,z-y0) for x,z in p), (goal,y))

def obligations(p,q):
    rows=[]
    for g in sorted(q):
        a=normalize(p.get(g,()))
        rows.extend(bound(g,y,a) for y in sorted(q[g]))
    return tuple(rows)

def branch(a,b,work=None):
    return Node(a.n+b.n,intersect(a.front,b.front,work),None,a,b)

def build(leaves,work=None):
    def go(i,j):
        if i==j:return Node(0,None)
        if i+1==j:return leaves[i]
        m=(i+j)//2
        return branch(go(i,m),go(m,j),work)
    return go(0,len(leaves))

def replace(n,i,v,work=None):
    if not 0<=i<n.n:raise IndexError(i)
    if n.n==1:return v
    a,b=n.left,n.right
    if i<a.n:return branch(replace(a,i,v,work),b,work)
    return branch(a,replace(b,i-a.n,v,work),work)

def countercontext(n,c):
    if accepts(n.front,c):return None
    while n.n>1:
        n=n.left if not accepts(n.left.front,c) else n.right
    g,y=n.obligation
    return g,(y[0]+c[0],y[1]+c[1]),y

def certificate(n,c):
    if not accepts(n.front,c):return None
    if not n.n:return ()
    stack=[n];w=[]
    while stack:
        u=stack.pop()
        if u.n>1:
            stack.extend((u.right,u.left));continue
        g,y=u.obligation
        h=floor(u.front,c[0])
        assert h is not None and h[1]<=c[1]
        w.append((g,y,(y[0]+h[0],y[1]+h[1])))
    return tuple(w)
