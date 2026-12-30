"""Audit the legacy 321 propositional tests without reusing the legacy parser.
Derive Lean types from the compact formulas. Audit 641 Grid and 348 Measure
headers and optionally ask Lean to check all reconstructed types in context.
"""
import argparse,shutil
from itertools import product,combinations
from common import *

OPS='=>|&!'
OPN={'=':'iffB','>':'impB','|':'orB','&':'andB','!':'bnot'}

def parse(s):
    """Shunting yard. All operators are right associative."""
    out=[]; stack=[]; term=True
    def pop():
        op=stack.pop()
        require(op in OPS and len(out)>=(1 if op=='!' else 2),s)
        b=out.pop()
        out.append((op,b) if op=='!' else (op,out.pop(),b))
    for c in s:
        if c in 'abcd':
            require(term,s);out.append(c);term=False
        elif c=='(':
            require(term,s);stack.append(c)
        elif c==')':
            require(not term,s)
            while stack and stack[-1]!='(':pop()
            require(stack and stack.pop()=='(',s)
        else:
            require(c in OPS and (c=='!')==term,s)
            while stack and stack[-1]!='(' and OPS.index(stack[-1])>OPS.index(c):pop()
            stack.append(c);term=True
    while stack:pop()
    require(not term and len(out)==1,s)
    return out[0]

def fold(xs,op='&'):
    return xs[0] if len(xs)==1 else (op,xs[0],fold(xs[1:],op))

def render(t,names):
    if isinstance(t,str):return names[t]
    return '('+OPN[t[0]]+' '+' '.join(render(v,names) for v in t[1:])+')'

def mask(t,val,allbits):
    if isinstance(t,str):return val[t]
    op=t[0]; a=mask(t[1],val,allbits)
    if op=='!':return allbits^a
    b=mask(t[2],val,allbits)
    return {'=':allbits^(a^b),'>':(allbits^a)|b,'|':a|b,'&':a&b}[op]

def powerset(seq):
    return [xs for i in range(len(seq)+1) for xs in combinations(seq,i)]

def lean_types(m,vs,prem,goal,good,bad):
    """Independent specification: use parentheses for every non-atom."""
    prefix=m['id'];names={x:x for x in vs}
    p=fold(prem); implication=('>',p,goal)
    vspec=' '.join(vs)+' : bool'
    tests={}
    def add(name,header,typ):
        require(name not in tests,name)
        tests[name]=dict(header='theorem '+name.split('.')[1]+header+' :=',typ=typ)
    def some(suffix,t):
        typ='∃ '+vspec+', '+render(t,names)+' = tt'
        add('Grid.'+prefix+suffix,' : '+typ,typ)
    if not bad:
        result=render(implication,names)+' = tt'
        add('Grid.'+prefix,' ('+vspec+') : '+result,'∀ '+vspec+', '+result)
        some('_sat',p)
    else:
        some('',('&',p,('!',goal)))
        if good:some('_joint',('&',p,goal))
    tup=' × '.join(['bool']*len(vs))
    projections={x:'z'+'.2'*i+('.1' if i<len(vs)-1 else '') for i,x in enumerate(vs)}
    lam='(λ z : '+tup+', '
    def observer(slice_):
        parts=[render(p,projections)]+[projections[v] for v in slice_]
        value=parts.pop()
        while parts:value='('+parts.pop()+', '+value+')'
        return lam+value+')'
    for th in m['proofs']:
        read=th.endswith('_read')
        code=m['solution'] if read else th.split('_loss_')[1].replace('base','')
        typ=('Reads ' if read else 'Clash ')+observer(code)+' '+lam+render(implication,projections)+' = tt)'
        add('Measure.'+th,' : '+typ,typ)
    return tests
