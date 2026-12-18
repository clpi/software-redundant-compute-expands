"""Resolved cut of actual CPython bytecode for a deliberately small language."""
import dis
import hashlib
import marshal
import operator
import sys
from collections import defaultdict

def old(x):
    if x<0:return (1,0)
    if x>255:return (1,0)
    if x&1:return (0,x*3+1)
    return (0,x*3)

def replacement(x):
    if x<0:return (1,0)
    if x>255:return (1,0)
    return (0,x*3+(x&1))

def omitted_refusal(x):
    if x<0:return (1,0)
    return (0,x*3+(x&1))

def ops(f):
    if f.__closure__ or f.__defaults__ or f.__code__.co_exceptiontable:raise ValueError('outside cut')
    a=tuple(dis.get_instructions(f,adaptive=False,show_caches=False))
    return {x.offset:(x,a[i+1].offset if i+1<len(a) else None) for i,x in enumerate(a)}

arith={'+':operator.add,'*':operator.mul,'&':operator.and_}
cmp={'<':operator.lt,'>':operator.gt}
branches={'POP_JUMP_IF_FALSE','POP_JUMP_IF_TRUE'}
seen_ops={'RESUME','LOAD_FAST','LOAD_CONST','COMPARE_OP','BINARY_OP','BUILD_TUPLE','RETURN_CONST','RETURN_VALUE'}|branches

def graph(f,domain):
    """Inputs are part of seam IDs. Reject unknown opcodes, jumps or stack forms."""
    a=ops(f)
    for ins,_ in a.values():
        if ins.opname not in seen_ops:raise ValueError(('unsupported op',ins.opname))
        if ins.opname in branches and (ins.argval not in a or ins.argval<=ins.offset):raise ValueError('requires a finite forward cut')
    digest=hashlib.sha256(marshal.dumps((sys.version,f.__code__,tuple(domain)))).hexdigest()
    edges=[('root', (x,min(a)), (0,0,0)) for x in domain]
    terminals={}; traces={}
    def intv(x):
        if type(x) is not int:raise ValueError('integer required')
        return x
    for x in domain:
        i=min(a); s=[]; trace=[]
        while True:
            ins,j=a[i]; o=ins.opname; v=ins.argval
            trace.append(i)
            take=None
            if o=='RESUME':pass
            elif o=='LOAD_FAST':
                if v!='x':raise ValueError('unknown local')
                s.append(intv(x))
            elif o=='LOAD_CONST':s.append(intv(v))
            elif o in ('COMPARE_OP','BINARY_OP'):
                y=intv(s.pop());z=intv(s.pop())
                s.append(cmp[v](z,y) if o=='COMPARE_OP' else arith[ins.argrepr](z,y))
            elif o in branches:
                yes=bool(s.pop()); take=yes if o=='POP_JUMP_IF_TRUE' else not yes
                if take:j=v
            elif o=='BUILD_TUPLE':
                if v!=2:raise ValueError('required pair')
                y=intv(s.pop());z=intv(s.pop());s.append((z,y))
            else:
                result=v if o=='RETURN_CONST' else s.pop()
                if s or type(result) is not tuple or len(result)!=2 or result[0] not in (0,1) or any(type(z) is not int for z in result):raise ValueError('bad return or refusal')
                j='end'
                terminals[(x,j)]=(x,result)   # input, outcome class and payload
            w=(1,int(o in branches),int(o=='BINARY_OP'))
            edges.append(((x,i),(x,j),w))
            if j=='end':break
            if j not in a or j<=i:raise ValueError('unknown successor or cycle')
            i=j
        traces[x]=tuple(trace)
    return digest,tuple(edges),terminals,traces

def observed(f,x):
    run=[]
    def record(code,offset):
        if code is f.__code__:run.append(offset)
    m=sys.monitoring; tid=5; ev=m.events.INSTRUCTION
    if m.get_tool(tid) is not None:raise ValueError('monitoring slot already in use')
    m.use_tool_id(tid,'independent bytecode oracle')
    m.register_callback(tid,ev,record)
    m.set_local_events(tid,f.__code__,ev)
    try:y=f(x)
    finally:
        m.set_local_events(tid,f.__code__,0)
        m.register_callback(tid,ev,None)
        m.free_tool_id(tid)
    return y,tuple(run)
