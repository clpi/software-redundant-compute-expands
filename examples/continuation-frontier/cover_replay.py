import sys
from bytecode_cut import graph,ops,observed,old,replacement,omitted_refusal
from cover import *
if sys.version_info[:2]!=(3,12):
    raise SystemExit('this bytecode import qualification is pinned to CPython 3.12')

# Refusals below and above bounded valid domain are explicit and distinct
# from the same integer coming back as a successful output.
domain=tuple(range(-256,512))
a=graph(old,domain);b=graph(replacement,domain);m=graph(omitted_refusal,domain)
data=[]
for f,g in ((old,a),(replacement,b),(omitted_refusal,m)):
    p=ops(f)
    for x in domain:
        y,tr=observed(f,x)
        expected=g[3][x]
        # CPython does not fire a trace callback for the initial RESUME.
        assert tuple(i for i in expected if p[i][0].opname!='RESUME')==tr
        assert g[2][x,'end']==(x,y)
    data.append((g[0],len(g[1]),len(g[2])))

ca,pa=make(a);cb,pb=make(b);cm,pm=make(m)
accept=lambda g,pp:{'pin':(a[0],g[0]),'decision':'accept','cover':ca,
                    'witness':{(n,v):pp[n] for n in a[2] for v in ca[n]}}
pos=accept(b,pb)
assert check(a,b,(3,0,2),pos)=='accept'
diff=[tuple(x-y for x,y in zip(cb[n][0],ca[n][0])) for n in a[2]]
limits=tuple(map(max,zip(*diff)))
assert check(a,b,limits,pos)=='accept'
assert check(a,m,(100,100,100),accept(m,pm))=='unknown'
for axis in range(3):
    d=list(limits);d[axis]-=1
    n=max(a[2],key=lambda x:cb[x][0][axis]-ca[x][0][axis])
    neg={'pin':(a[0],b[0]),'decision':'reject','cover':cb,'oldpath':pa[n]}
    assert check(a,b,tuple(d),neg)=='reject'
ref={'pin':(a[0],m[0]),'decision':'reject','cover':cm,'oldpath':pa[256,'end']}
assert check(a,m,(100,100,100),ref)=='reject'
tampered={**ca};del tampered[256,'end']
assert check(a,b,limits,{**pos,'cover':tampered})=='unknown'
assert check(a,b,limits,{**pos,'pin':(a[0],m[0])})=='unknown'
shortened={**pos,'witness':{k:v for k,v in pos['witness'].items() if k[0]!=(256,'end')}}
assert check(a,b,limits,shortened)=='unknown'
print('CPython',sys.version.split()[0],':',data)
print(len(domain)*len(data),'independent VM trace/return matches; exact threshold',limits,
      'for (executed opcodes incl. initial RESUME, conditional branches, arithmetic ops)')
print('same-exit certificates pass; three axis-specific tighter budgets refuted; omitted/or swapped refusal and stale source controls refuse')
assert check(a,b,limits,None)=='unknown'
assert check(a,b,limits,{**pos,'cover':{'root':None}})=='unknown'
# Zero cycle at a resolved state: the edge-cover induction still closes.
z=('loop-fixture',(('root',1,(0,0,0)),(1,1,(0,0,0)),(1,2,(1,1,0))),{2:('return',7)},{})
zc={'root':((0,0,0),),1:((0,0,0),),2:((1,1,0),)}
ok={'pin':(z[0],z[0]),'decision':'accept','cover':zc,'witness':{(2,(1,1,0)):(0,1,1,2)}}
assert check(z,z,(0,0,0),ok)=='accept'
assert check(z,z,(0,0,0),{**ok,'cover':{'root':((0,0,0),)}})=='unknown'
print('malformed evidence and zero-cycle controls pass')
