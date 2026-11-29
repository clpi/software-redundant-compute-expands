from random import Random
from itertools import product
from collections import Counter
from observer import *
from planner import solve,relation
def rank(xs):
    p={}
    for x in xs:
        while x:
            i=x.bit_length()-1
            if i not in p: p[i]=x;break
            x^=p[i]
    return len(p)

def columns(a,b,d,M):
    u=[];v=[]
    for _ in range(d):
        u.append(a);v.append(a|b<<d)
        a<<=1;b<<=1
        if a>>d: a^=M
        if b>>d: b^=M
    return u,v

def oracle(a,b,cost,M):
    # Independent dense binary columns. Only unbought latent bits may vary.
    span=[columns(x,y,M.bit_length()-1,M) for x,y in zip(a,b,strict=True)]
    out=set()
    for s in range(1<<len(a)):
        ao=[];no=[]
        for j,(x,y) in enumerate(span):
            if not (s>>j&1):ao+=x;no+=y
        if rank(ao)==rank(no):
            out.add(tuple(sum(x[k] for j,x in enumerate(cost) if s>>j&1) for k in range(len(cost[0]))))
    return {c for c in out if not any(d!=c and all(v<=w for v,w in zip(d,c)) for d in out)}

def verify(a,b,c,M,rng):
    f,n,w=solve(a,b,c,M)
    assert set(f)==oracle(a,b,c,M)
    for price,(read,t) in f.items():
        assert price==tuple(sum(c[i][j] for i in read) for j in range(len(c[0])))
        for k in range(4):
            d=M.bit_length()-1
            body=[rng.randrange(1<<d) for _ in a]
            old=dot(a,body,M)
            correction=dot([b[i]^rem(mul(t,a[i]),M) for i in read],[body[i] for i in read],M)
            assert rem(mul(t,old),M)^correction==dot(b,body,M)
    return n,w

R=0xc96c5795d7870f42
def row(t):
    for _ in range(8):t=(t>>1)^(R if t&1 else 0)
    return t
TAB=[row(x) for x in range(256)]
MASK=(1<<64)-1
def crc(bs):
    x=MASK
    for b in bs:x=(x>>8)^TAB[(x^b)&255]
    return x^MASK
def layout(t,l):
    out=(0,{},0)
    for a in t:
        out=join(out,(l[a],{a:1},0) if isinstance(a,int) else literal(a))
    n,m,c=out
    const=c^rem(mul(shift(n),MASK),XZ)
    return [m.get(i,0) for i in range(len(l))],const
def text(t,z):return b"".join(z[a] if isinstance(a,int) else a for a in t)

import os,sys,tempfile,json
from rangeplan import solve as plan, local_front, local_weighted

def probe(a,b,m,mod):
    da=[];db=[]
    for i,(ai,bi) in enumerate(zip(a,b)):
        if not m>>i&1:
            x,y=columns(ai,bi,mod.bit_length()-1,mod);da+=x;db+=y
    return rank(da)==rank(db)

def footprint_oracle(a,b,where,caps,mod):
    # Enumerate every trimmed physical range regardless of which subset is algebraically useful.
    # Then enumerate coverage masks by count, checking binary rank directly.
    ranges={}
    for k,s,_ in where:
        for l,_,e in where:
            if l!=k or not 0<e-s<=caps[k]: continue
            m=sum(1<<i for i,(j,x,y) in enumerate(where) if j==k and s<=x<y<=e)
            if m:ranges[m]=min(ranges.get(m,e-s),e-s)
    good={m for m in range(1<<len(a)) if probe(a,b,m,mod)}
    dp={0:0}; points={}; low=float('inf')
    for n in range(len(a)+1):
        q=[v for m,v in dp.items() if m in good]
        if q and min(q)<low:low=min(q);points[n]=low
        new={}
        for s,v in dp.items():
            for m,k in ranges.items():
                z=s|m
                if z!=s:new[z]=min(new.get(z,v+k),v+k)
        dp=new
    return set(points.items())

def fit(rows,R):
    return sum(1<<i for i,(x,s,e) in enumerate(rows) if any(x==y and a<=s<e<=b for y,a,b in R))

def choose(rng,n,bodies=None):
    rows=[]; pos=[0,0]
    for j in range(n):
        o=rng.randrange(2); s=pos[o]+rng.randrange(16)
        e=s+(rng.randrange(1,16) if bodies is None else len(bodies[j]))
        rows.append((o,s,e));pos[o]=e
    return rows,{o:rng.randrange(1,x+9) for o,x in enumerate(pos)}

def validate(a,b,rows,caps,M):
    f,stat=plan(a,b,rows,caps,M)
    assert set(f)==footprint_oracle(a,b,rows,caps,M),(a,b,rows,caps,f)
    for (nr,nb),(t,R) in f.items():
        assert nr==len(R) and nb==sum(e-s for _,s,e in R)
        assert all(e-s<=caps[o] for o,s,e in R)
        m=fit(rows,R)
        assert probe(a,b,m,M)
        assert all(rem(mul(t,x),M)==y for j,(x,y) in enumerate(zip(a,b)) if not (m>>j&1))
    for weights in [(0,0),(1,0),(0,1),(1,1),(20,1),(1,7)]:
        one,_=plan(a,b,rows,caps,M,weights)
        exp={min(f,key=lambda k:(sum(i*j for i,j in zip(k,weights)),k))} if f else set()
        assert set(one)==exp
    return f

def acquire(blobs,a,b,ao,bo,old,new,rows,f):
    cold=crc(text(new,blobs))
    oldr=rev(crc(text(old,blobs))^MASK,64)^ao
    with tempfile.TemporaryDirectory() as root:
        fd={}
        try:
            for o in {o for o,_,_ in rows}:
                path=os.path.join(root,str(o))
                with open(path,'wb') as w:
                    for j,(k,s,e) in enumerate(rows):
                        if k==o:w.seek(s);w.write(blobs[j])
                fd[o]=os.open(path,os.O_RDONLY)
            for (nr,nb),(t,R) in f.items():
                seen={}; total=0
                for o,s,e in R:
                    buf=os.pread(fd[o],e-s,s);total+=len(buf)
                    assert len(buf)==e-s
                    for j,(k,x,y) in enumerate(rows):
                        if k==o and s<=x<y<=e: seen[j]=literal(buf[x-s:y-s])[2]
                p=rem(mul(t,oldr),XZ)
                for j in sorted(seen):p^=rem(mul(b[j]^rem(mul(t,a[j]),XZ),seen[j]),XZ)
                assert total==nb and (rev(p^bo,64)^MASK)==cold
        finally:
            for x in fd.values():os.close(x)

rng=Random(0x20261129)
for M in (3,5,0x15,0x101,0x11b,0x151,0x126,XZ):
    for j in range(64):
        d=M.bit_length()-1; n=rng.randrange(0,8)
        a=[rng.getrandbits(d) for _ in range(n)]
        b=[rem(mul(x,rng.randrange(8)),M) if j%2 else rng.getrandbits(d) for x in a]
        rows,caps=choose(rng,n)
        validate(a,b,rows,caps,M)
print('independent binary-rank/range enumeration: 512 abstract cuts; six price vectors per cut')

obs=0;bytesread=0
for j in range(96):
    n=rng.randrange(2,8)
    blobs=[rng.randbytes(rng.randrange(8,48)) for _ in range(n)]
    old=list(range(n))+[rng.randrange(n) for _ in range(3)]
    new=old[:]; new.insert(rng.randrange(len(old)+1),rng.randbytes(rng.randrange(1,16)))
    a,ao=layout(old,list(map(len,blobs)));b,bo=layout(new,list(map(len,blobs)))
    rows,caps=choose(rng,n,blobs)
    if j%2:
        caps={k:max([c]+[y-x for o,x,y in rows if o==k]) for k,c in caps.items()}
    f=validate(a,b,rows,caps,XZ)
    acquire(blobs,a,b,ao,bo,old,new,rows,f)
    obs+=len(f); bytesread+=sum(k[1] for k in f)
print('CRC-64/XZ physical layouts: 96; local pread plan receipts:',obs,'transferred bytes:',bytesread)

blobs=[rng.randbytes(8) for _ in range(7)]
old=list(range(7)); new=old[:4]+[b'!']+old[4:]
rows=[(0,s,s+8) for s in [100,108,116,124,0,200,400]]
a,ao=layout(old,[8]*7);b,bo=layout(new,[8]*7)
f=validate(a,b,rows,{0:500},XZ)
assert set(f)=={(1,32),(3,24)}
assert set(solve(a,b,[(1,8)]*7)[0])=={(3,24)}
acquire(blobs,a,b,ao,bo,old,new,rows,f)
print('real-file pre-pruning regression: additive only (3 calls, 24 bytes); exact',sorted(f))

# Placement-only edit: same observer rows, moved positions, physical front changes.
move=[(0,s,s+8) for s in [100,190,220,360,0,8,16]]
g=validate(a,b,move,{0:500},XZ)
assert set(g)=={(1,24)}
acquire(blobs,a,b,ao,bo,old,new,move,g)
print('placement-only control:',sorted(g))
for invalid in [[(0,0,3),(0,2,4)],[(0,1,1)]]:
    try:plan([0]*len(invalid),[0]*len(invalid),invalid,{0:4})
    except ValueError:pass
    else:raise AssertionError('accepted invalid layout')
