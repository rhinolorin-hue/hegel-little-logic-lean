"""Public replication from the encoded questions. Python >= 3.10. Optional Lean 3.42.1."""
from formula import *
from collections import defaultdict

def truth(r,source,decl):
    k=r['id']
    pre,goal=r['code'].split(':')
    vs=''.join(sorted(set(r['code'])&set('abcd')))
    require(vs==r['variables'],k)
    ts=[parse(x) for x in pre.split(',')]
    gt=parse(goal)
    points=[''.join(x) for x in product('01',repeat=len(vs))]
    def val(t,bits):
        if isinstance(t,str):return bits[vs.index(t)]=='1'
        p=val(t[1],bits)
        if t[0]=='!':return not p
        q=val(t[2],bits)
        return {'=':p==q,'>':not p or q,'&':p and q,'|':p or q}[t[0]]
    permitted=[x for x in points if all(val(t,x) for t in ts)]
    good=[x for x in permitted if val(gt,x)]
    bad=[x for x in permitted if not val(gt,x)]
    require(permitted and [int(r[f]) for f in ['total','satisfies','true_goal','false_goal']]==
            list(map(len,[points,permitted,good,bad])),k+' counts')
    require(r['positive']==next(iter(good),'') and r['negative']==next(iter(bad),''),k+' witnesses')
    require(('两可' if good and bad else '排斥' if bad else '蕴涵')==r['entailment'],k+' answer')
    def seen(x,y,obs):return all(x[vs.index(v)]==y[vs.index(v)] for v in obs)
    def readable(obs):return not any(seen(x,y,obs) for x in good for y in bad)
    category='恒真' if not bad else '恒假' if not good else '补看后可答' if readable(r['allowed']) else '全给仍不够'
    require(r['category']==category,k+' observation')
    names=json.loads(r['types'])
    proofs=[n.split('.')[1] for n in names if n.startswith('Measure.')]
    for n in proofs:
        if n.endswith('_read'):
            require(set(r['selected'])<=set(r['allowed']) and readable(r['selected']),k+' read')
        else:
            obs=n.split('_loss_')[1].replace('base','')
            require(set(obs)<=set(r['allowed']) and not readable(obs),k+' loss')
    headers=lean_types(dict(id=k,proofs=proofs,solution=r['selected']),vs,ts,gt,good,bad)
    require(set(headers)==set(names),k+' signatures')
    for n,h in headers.items():require(source[decl[n]-1]==h['header'],n+' Lean type')
    # A paired countermodel must keep the values of ALL premise atoms fixed.
    mentioned=set(pre)&set(vs)
    fresh=''.join(sorted(set(vs)-mentioned))
    pair=next(((x,y) for x in good for y in bad if seen(x,y,mentioned)),None)
    drop=[i+1 for i in range(len(ts)) if not bad and
          all(val(gt,x) or not all(val(t,x) for t in ts[:i]+ts[i+1:]) for x in points)]
    return headers,dict(id=k,variables=vs,fresh=fresh,paired=' '.join(pair or ()),
                        deletable=' '.join(map(str,drop)))

def run_audit(lean=None):
    source=read(ROOT/'HegelCommunity.lean')
    decl=declarations(source);lines=source.splitlines()
    late=declarations(read(ROOT/'LittleLogic3.lean'))
    require((len(decl),len(late))==(1139,675),'named declarations')
    sections=table(DATA/'sections.csv')
    require([int(r['section']) for r in sections]==list(range(1,245)),'order')
    tasks=table(DATA/'logic.csv')
    lookup={r['id']:r for r in tasks}
    require(len(lookup)==len(tasks)==321,'questions')
    types={};pairs=[]
    for r in tasks:
        h,meta=truth(r,lines,decl)
        require(not set(h)&set(types),r['id'])
        types.update(h)
        if r['group']=='首轮':pairs.append(meta)
    require(set(types)=={n for n in decl if n.split('.')[0] in ('Measure','Grid')} and len(types)==989,'type set')
    outcomes=Counter();shifts=Counter();open_kinds=Counter()
    old=table(DATA/'v2-lines.csv')
    focus={r['line']:r for r in old}
    def check_question(row,name,status,formula):
        item=lookup[name]
        require(row['uid']==item['uid'] and row['mapping']==item['mapping'] and
            row[formula]==item['formula'] and row[status]==('成立' if item['entailment']=='蕴涵' else '反例'),name)
    for r in sections:
        n='S%03d'%int(r['section']);a='A'+n[1:]
        k=r['kind'];name=r['primary']
        require(focus[str(int(r['uid'][4:]))]['primary']==name,n+' main')
        if k=='命题逻辑':
            require(name=='Grid.'+n,n)
            check_question(r,n,'status','formula')
        elif k=='专项模型':
            require(name=='Audit.'+n and name in decl and r['status'] in ('成立','反例'),n)
        else:
            require(not name and r['status']=='待判',n);open_kinds[k]+=1
        if a in lookup:
            check_question(r,a,'revised_result','revised_formula')
            same=lookup[n]['code'].split(':')[1]==lookup[a]['code'].split(':')[1]
            shifts[('same goal' if same else 'different goal',r['status'],r['revised_result'])]+=1
        else:require(not r['alternative'],n)
        outcomes[r['status']]+=1
    require(outcomes=={'成立':70,'反例':84,'待判':90},outcomes)
    first=[r for r in tasks if r['group']=='首轮']
    compare={r['id']:r for r in pairs}
    require(len(first)==len(compare)==135,'Boolean subset')
    forced=[r for r in first if r['entailment']=='蕴涵']
    independent=[r for r in pairs if r['paired']]
    exceptions=[r['id'] for r in first if r['negative'] and not compare[r['id']]['paired']]
    require(len(forced)==58 and len(independent)==73 and
        exceptions==['S086','S131','S173','S222'],'pair audit')
    require(sum(shifts.values())==43 and sum(v for (g,a,b),v in shifts.items() if a!=b)==34,'sensitivity')
    current=table(DATA/'coverage.csv');edges=table(DATA/'links.csv')
    require(len(old)==len(current)==len(set(x['uid'] for x in current))==510,'passages')
    refs=defaultdict(set);roles=defaultdict(set)
    for x in edges:
        ns=x['theorems'].split()
        require(bool(ns)==(x['role']!='C') and [late[n] for n in ns]==list(map(int,x['combined_lines'].split())),x['id'])
        refs[x['uid']].update(ns);roles[x['uid']].add(x['role'])
    require(len(edges)==262 and len(set.union(*refs.values()))==445,'links')
    for row in current:
        x=focus[row['line']];uid=row['uid']
        gap=not (x['primary'] or x['example_proofs'])
        expected=next((k for k in ('D','B','RD','RB') if k in roles[uid]),'N' if gap else 'R0')
        require(gap==(row['v2']=='gap') and expected==row['level'] and
            set(row['named_refs'].split())==refs[uid] and bool(row['question'])==(expected=='N'),uid)
    require(Counter(r['level'] for r in current)==dict(D=56,B=76,N=149,RD=29,RB=36,R0=164),'coverage')
    report=dict(first_round=outcomes,open_categories=open_kinds,
        boolean_primary=len(first),distinct_codes=len({r['code'] for r in first}),
        valid=len(forced),paired=len(independent),remaining=exceptions,
        changes={' / '.join(key):v for key,v in sorted(shifts.items())},
        all_boolean=len(tasks),valuations=sum(int(r['total']) for r in tasks),
        reconstructed_types=len(types))
    print(json.dumps(report,ensure_ascii=False,indent=2),flush=True)
    require(report['valuations']==2304,'valuation count')
    if lean:
        require(check_exe(lean)==VERSION,'Lean release')
        bridge=read(ROOT/'Measure.lean')
        extra=declarations(bridge)
        checks='namespace Reconstructed\nopen Tension Grid Measure\n'+''.join(
            'example : '+z['typ']+' := @'+n+'\n' for n,z in types.items())+'end Reconstructed\n'
        query=''.join('#eval "@'+n+'"\n#print axioms '+n+'\n' for n in extra)
        extension=source+'\n'+bridge+'\n'+checks+'\n'+query
        with tempfile.TemporaryDirectory() as d:
            save(Path(d)/'Recheck.lean',extension)
            output=run([lean,'-j1','Recheck.lean'],d)
        require(len(extra)==4 and output==''.join('"@'+n+'"\nno axioms\n' for n in extra),output[:200])
        dump(EV/'type-check.json',dict(version=VERSION,types=len(types),bridge=list(extra),
            generated_sha256=digest(extension.encode()),output=output))
        print('989 Lean type assignments and 4 supporting results OK')
    return pairs,report

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean')
    p.add_argument('--write',action='store_true')
    a=p.parse_args()
    pairs,report=run_audit(Path(shutil.which(a.lean) or a.lean).resolve() if a.lean else None)
    if a.write:
        write_csv(DATA/'sensitivity.csv',pairs);dump(EV/'counts.json',report)
    else:
        require(table(DATA/'sensitivity.csv')==pairs and load(EV/'counts.json')==report,'stored results')
