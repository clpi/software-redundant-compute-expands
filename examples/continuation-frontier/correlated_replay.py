"""Check real two-call wrappers, ordered arguments, returns and logical work."""
import dis
import sys
from itertools import product
from budget import Independent, Weighted, align, uniform
from correlated import compose
from symbolic_bytecode import pinned_cuts, require


def opposite(f,g,x):
    return f(x),g(x ^ 1)


def same(f,g,x):
    return f(x),g(x)


def shifted(f,g,x):
    return f(x),g(x+2)


def reverse(f,g,x):
    y=g(x ^ 1)
    return f(x),y


def observed(wrapper,f,g,x):
    codes={i.__code__ for i in (wrapper,f,g)}
    names={co:{i.offset:i.opname for i in dis.get_instructions(co)} for co in codes}
    events=[]; args=[]
    def profile(frame,event,arg):
        if event=='call' and frame.f_code in (f.__code__,g.__code__):
            args.append((frame.f_code,frame.f_locals['x']))
    def record(co,offset):
        events.append((co,offset))
    m=sys.monitoring; tid=5
    require(m.get_tool(tid) is None and sys.getprofile() is None,'observation channel already in use')
    m.use_tool_id(tid,'ordered wrapper oracle')
    ev=m.events.INSTRUCTION
    m.register_callback(tid,ev,record)
    for co in codes: m.set_local_events(tid,co,ev)
    sys.setprofile(profile)
    try: result=wrapper(f,g,x)
    finally:
        sys.setprofile(None)
        for co in codes: m.set_local_events(tid,co,0)
        m.register_callback(tid,ev,None)
        m.free_tool_id(tid)
    own=tuple(o for co,o in events if co==wrapper.__code__)
    instructions=[names[co][offset] for co,offset in events]
    return result,tuple(args),own,(len(instructions)+3,
        sum(n.startswith('POP_JUMP_') for n in instructions),instructions.count('BINARY_OP'))


def within(c,x):
    k,r=divmod(x,2)
    return r==c.parity and (c.lo is None or c.lo<=k) and (c.hi is None or k<=c.hi)


def main():
    (f,g,bad),_,(a,b,c)=pinned_cuts()
    good,broke=align(a,b),align(a,c)
    cases=((opposite,0,1,g,good),(same,0,0,g,good),
           (shifted,1,0,g,good),(opposite,0,1,bad,broke))
    domain=tuple(range(-32,289))+(-(1<<384),-(1<<384)+1,1<<384,(1<<384)+1)
    ds=[]
    for wrapper,s,k,right,rightrows in cases:
        rows=compose(((good,0,0),(rightrows,s,k)))
        ds.append(rows)
        for x in domain:
            y=(x^k)+2*s
            old,oa,ot,oc=observed(wrapper,f,f,x)
            new,na,nt,nc=observed(wrapper,g,right,x)
            require(ot==nt and ot,'unmatched wrapper trace')
            require(oa==((f.__code__,x),(f.__code__,y)) and
                    na==((g.__code__,x),(right.__code__,y)),'wrong argument transfer or order')
            [r]=[r for r in rows if within(r.cell,x)]
            delta=None if old!=new else tuple(j-i for i,j in zip(oc,nc,strict=True))
            require(delta==r.delta,'complete wrapper delta mismatch')
    require(uniform(ds[0],Independent((0,0,0)))[0]==(0,0,1),'opposite bound')
    require(uniform(ds[1],Independent((0,0,0)))[0]==(0,0,2),'same bound')
    require(uniform(ds[2],Independent((0,0,0)))[0]==(0,0,2),'shift bound')
    require(uniform(ds[3],Weighted((0,0,0),10**300)) is None and
        sorted(r.witness for r in ds[3] if r.delta is None)==[256,257],'semantic refusal')
    for w in product(range(16),repeat=3):
        require(uniform(ds[0],Weighted(w,0))[0]==max(0,w[2]-2*w[0]-2*w[1]),'weighted law')
    require(uniform(ds[1],Weighted((1,1,2),0))[0]==2,'same parity restores weighted cost')
    # Final value equality does not qualify differently ordered effects.
    v=observed(opposite,f,f,40)
    z=observed(reverse,f,f,40)
    require(v[0]==z[0] and v[1]!=z[1],'order-erasure damage control')
    print(len(cases)*len(domain)*2+2,'executed wrappers;',len(cases)*len(domain),'paired main cases')
    print('opposite, same, shifted credits:',[uniform(r,Independent((0,0,0)))[0] for r in ds[:3]])
    print('4096 weight checks; missing refusal witnesses 256, 257; reversed order detected')


if __name__=='__main__':
    main()
