"""Independent check; checker consumes an external complete graph, never planner edges."""
from collections import defaultdict

def le(a,b):
    return len(a)==len(b) and all(x<=y for x,y in zip(a,b))
def plus(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))
def vector(z,positive=False):
    return isinstance(z,tuple) and len(z)==3 and all(type(x) is int and (x>=0 or not positive) for x in z)

def cover(g,c):
    _,edges,out,_=g
    known={'root'}|out.keys()|{v for x,y,_ in edges for v in (x,y)}
    return (set(c)<=known and all(vector(v,True) for f in c.values() for v in f)
            and (0,0,0) in c.get('root',())
            and all(any(le(z,plus(a,w)) for z in c.get(v,()))
                    for u,v,w in edges for a in c.get(u,())))

def path(g,seq):
    _,edges,out,_=g
    u='root';total=(0,0,0)
    for i in seq:
        if type(i)is not int or not 0<=i<len(edges) or edges[i][0]!=u:return None
        _,u,w=edges[i];total=plus(total,w)
    return (out[u],total) if u in out else None

def check_record(old,new,credit,cert):
    if not vector(credit) or cert.get('pin')!=(old[0],new[0]):return 'unknown'
    typ=cert.get('decision')
    c=cert.get('cover',{})
    if typ=='accept':
        if not cover(old,c):return 'unknown'
        req={(n,z) for n in old[2] for z in c.get(n,())}
        newpaths=cert.get('witness',{})
        if set(newpaths)!=req:return 'unknown'
        for n,z in req:
            got=path(new,newpaths[n,z])
            if got is None or got[0]!=old[2][n] or not le(got[1],plus(z,credit)):return 'unknown'
        return 'accept'
    if typ=='reject':
        if not cover(new,c):return 'unknown'
        got=path(old,cert.get('oldpath',()))
        if got is None:return 'unknown'
        ob,z=got; cap=plus(z,credit)
        if any(name==ob and any(le(x,cap) for x in c.get(n,())) for n,name in new[2].items()):return 'unknown'
        return 'reject'
    return 'unknown'

def make(g):
    # Synthesizer for these functional example cuts. Not imported into the
    # proof checker; the checker above can accept many different covers.
    go=defaultdict(list)
    for i,(u,v,w) in enumerate(g[1]):go[u].append((v,w,i))
    c={'root':((0,0,0),)}; paths={'root':()}; pending=['root']
    while pending:
        u=pending.pop()
        for v,w,i in go[u]:
            if v in paths:raise ValueError('fixture not functional after input choice')
            c[v]=(plus(c[u][0],w),);paths[v]=paths[u]+(i,);pending.append(v)
    return c,paths

def check(old,new,credit,cert):
    try:return check_record(old,new,credit,cert)
    except (AttributeError,TypeError,KeyError,IndexError,ValueError):return 'unknown'
