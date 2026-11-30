"""Exact observer compiler over GF(2)[x]/M, whole independent latent residues."""
from functools import cache
from dataclasses import dataclass
from itertools import chain

XZ = 0x142f0e1eba9ea3693

def mul(a,b):
    out=0
    while b:
        lead=b&-b
        out ^= a << (lead.bit_length()-1)
        b ^= lead
    return out

def divmod2(a,b):
    if not b: raise ZeroDivisionError
    q=0
    while a.bit_length()>=b.bit_length():
        i=a.bit_length()-b.bit_length()
        q ^= 1<<i
        a ^= b<<i
    return q,a

def rem(a,b): return divmod2(a,b)[1]
def div(a,b):
    q,r=divmod2(a,b)
    if r: raise ValueError("nonexact division")
    return q

def gcd(a,b):
    while b:
        a,b=b,rem(a,b)
    return a

def xgcd(a,b):
    s,t,u,v=1,0,0,1
    while b:
        q,r=divmod2(a,b)
        a,b=b,r
        s,u=u,s^mul(q,u)
        t,v=v,t^mul(q,v)
    return a,s,t

def dot(a,b,M):
    out=0
    for x,y in zip(a,b,strict=True): out ^= mul(x,y)
    return rem(out,M)

@dataclass(frozen=True)
class Plan:
    M:int
    g:int
    h:int
    c:int
    @property
    def bits(self): return self.M.bit_length()-self.h.bit_length()
    def baseline(self,old): return rem(mul(self.c,div(old,self.g)),self.M)
    def encode(self,old,new): return div(new^self.baseline(old),self.h)
    def recover(self,old,extra):
        if extra<0 or extra.bit_length()>self.bits: raise ValueError("coordinate outside ideal")
        return self.baseline(old)^mul(extra,self.h)

def plan(old,new,M=XZ):
    d=M.bit_length()-1
    assert d>0 and len(old)==len(new) and all(0<=a<(1<<d) for a in chain(old,new))
    g,c=M,0
    for a,b in zip(old,new):
        if not a: continue
        if g==1: break
        g,u,v=xgcd(g,a)
        c=rem(mul(u,c)^mul(v,b),M)
    h=gcd(M,mul(c,div(M,g)))
    for a,b in zip(old,new):
        if h==1: break
        h=gcd(h,b^mul(c,div(a,g)))
    return Plan(M,g,h,c)

@cache
def shift(n,M=XZ):
    assert n>=0
    return 1 if n==0 else rem(mul(shift(n//2,M),shift(n//2,M)) << (8 if n&1 else 0),M)

def join(l,r,M=XZ):
    ln,L,lc=l;rn,R,rc=r
    s=shift(rn,M)
    out=R.copy()
    for i,a in L.items():
        v=out.get(i,0)^rem(mul(s,a),M)
        if v: out[i]=v
        else: out.pop(i,None)
    return ln+rn,out,rc^rem(mul(s,lc),M)

def rev(x,n):
    return int(f"{x:0{n}b}"[::-1],2)

def literal(bs):
    r=0
    for b in bs: r=rem((r^rev(b,8)<<56)<<8,XZ)
    return len(bs),{},r

def rank_specialized(a,b,M=XZ):
    if len(a)==len(b)==1:
        h=gcd(M,mul(b[0],div(M,gcd(M,a[0]))))
        return M.bit_length()-h.bit_length()
    return plan(a,b,M).bits
