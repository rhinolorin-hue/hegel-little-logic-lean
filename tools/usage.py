"""Audit references in the Lean 3.42.1 low-level exports and replay both with leanchecker.
This is a project-specific audit. It does not infer relevance, necessity or authorial intent.
"""
from common import *
from collections import defaultdict,deque
import argparse,shutil
AX={'propext','quot.sound','classical.choice'}
def parse(path):
    # Split name / expression namespaces. Keep terms as a sharing DAG.
    names=['']; terms=[]; defs={}; axioms=set()
    def refs(start):
        todo=[start];seen=set();out=set()
        while todo:
            n=todo.pop()
            if n in seen:continue
            seen.add(n)
            x=terms[n]
            if isinstance(x,str):out.add(x)
            else:todo.extend(x)
        return out
    with path.open(encoding='utf8') as f:
        for i,line in enumerate(f,1):
            t=line.split(); typ=t[0]
            if typ=='#DEF':
                k=names[int(t[1])];require(k not in defs,k)
                defs[k]=(refs(int(t[2])),refs(int(t[3])))
            elif typ=='#AX':
                k=names[int(t[1])];axioms.add(k)
                defs[k]=(refs(int(t[2])),set())
            elif typ=='#IND':
                k=names[int(t[2])];arity=int(t[4])
                deps=refs(int(t[3]));members=[k,k+'.rec']
                for j in range(arity):
                    a=names[int(t[5+2*j])];members.append(a)
                    deps|=refs(int(t[6+2*j]))
                for a in members:defs[a]=(deps-set(members),set())
            elif typ in ('#QUOT','#INFIX','#PREFIX','#POSTFIX'):continue
            else:
                require(typ.isdigit(),str(i)+' '+line[:160])
                tag=t[1]
                if tag in ('#NS','#NI'):
                    require(int(typ)==len(names) and len(t)==4,line)
                    names.append((names[int(t[2])]+'.'+t[3]).lstrip('.'))
                elif tag in ('#UP','#UM','#UIM','#US'):continue
                else:
                    require(int(typ)==len(terms),line)
                    if tag=='#EC':v=names[int(t[2])]
                    elif tag in ('#ES','#EV'):v=()
                    elif tag in ('#EP','#EL'):v=tuple(map(int,t[4:6]))
                    elif tag=='#EA':v=tuple(map(int,t[2:4]))
                    elif tag=='#EZ':v=tuple(map(int,t[3:6]))
                    else:raise ValueError(line)
                    require(type(v)==str or all(0<=n<len(terms) for n in v),line)
                    terms.append(v)
    require(axioms==AX,'unexpected axioms '+str(axioms))
    return defs

def audit(version,path):
    defs=parse(path)
    inputs=table(EV/(version+'-theorems.csv'))
    named={r['theorem'] for r in inputs}
    known=load(EV/(version+'-summary.json'))
    require(named<=set(defs) and len(named)==known['theorems'],version+' declaration set')
    refs=defaultdict(set)
    if version=='v2':
        for r in table(DATA/'v2-lines.csv'):
            for n in (r['primary']+' '+r['example_proofs']).split():refs[n].add(int(r['line']))
    else:
        for r in table(DATA/'links.csv'):
            for n in r['theorems'].split():refs[n].add(int(r['line']))
    require(set(refs)<=named and len(set.union(*refs.values()))==(229 if version=='v2' else 197),
            version+' seed blocks')
    lookup={k:a|b for k,(a,b) in defs.items()}
    unknown=set().union(*(lookup.values()))-set(defs)
    # Some built-ins (e.g. quotient) are registered by the primitive directive.
    require(unknown<={'quot','quot.mk','quot.lift','quot.ind'},sorted(unknown)[:30])
    reverse=defaultdict(set)
    for caller,dep in lookup.items():
        for callee in dep:reverse[callee].add(caller)
    def reverse_walk(seeds):
        todo=deque(sorted(seeds))
        why={n:[n] for n in todo}
        while todo:
            n=todo.popleft()
            for caller in sorted(reverse[n]):
                if caller not in why:
                    why[caller]=[caller]+why[n];todo.append(caller)
        return why
    ax={a:reverse_walk([a]) for a in AX}
    # Paths follow the term/type references OUTWARD FROM the selected source-linked roots.
    todo=deque(sorted(refs));paths={n:[n] for n in todo}
    while todo:
        caller=todo.popleft()
        for k in sorted(lookup.get(caller,set())):
            if k not in paths:
                paths[k]=paths[caller]+[k];todo.append(k)
    def first_named(items):
        pending=list(items);seen=set();hits=set()
        while pending:
            elem=pending.pop()
            if elem in seen:continue
            seen.add(elem)
            if elem in named:hits.add(elem)
            else:pending.extend(lookup.get(elem,[]))
        return hits
    rows=[];names_by_kind=Counter();nindirect=0
    graph={};rev=defaultdict(set)
    for n in sorted(named):
        flat=first_named(lookup[n]);graph[n]=flat
        for k in flat:rev[k].add(n)
    def join(xs):return ' '.join(sorted(xs))
    for r in inputs:
        n=r['theorem'];seen={a for a in AX if n in ax[a]}
        expected=set() if r['axioms']=='no axioms' else set(r['axioms'].split())
        require(expected==seen,n+' dependencies '+str(seen)+' vs '+str(expected))
        selected=n in refs
        kind='selected' if selected else 'support' if n in paths else 'outside'
        names_by_kind[kind]+=1
        route=paths.get(n,[])
        require(not route or (route[0] in refs and route[-1]==n and
            all(b in lookup[a] for a,b in zip(route,route[1:]))),n+' route')
        ty,term=defs[n]
        hidden=graph[n]-lookup[n]
        nindirect+=bool(hidden)
        rows.append(dict(version=version,theorem=n,kind=kind,
            selected_lines=' '.join('L'+str(i) for i in sorted(refs.get(n,()))),
            direct_type=join(ty&named),direct_proof=join(term&named),via_nonindexed=join(hidden),
            referenced_by=join(rev[n]),example_path=' '.join(route) if kind=='support' else '',
            axiom_paths=' | '.join(' '.join(ax[a][n]) for a in sorted(seen))))
    stats=dict(indexed=len(named),by_role=dict(names_by_kind),type_references=sum(len(x['direct_type'].split()) for x in rows),
        proof_references=sum(len(x['direct_proof'].split()) for x in rows),
        referring_through_nonindexed=nindirect,selected_blocks=len(set.union(*refs.values())),
        support_max_distance=max([len(p)-1 for n,p in paths.items() if n in named],default=0),
        axioms_reconstructed_for=len(rows),elaborated_axioms=sorted(AX),source_sha256=known['source_sha256'])
    print(version,stats,flush=True)
    return rows,stats

FILES={'v2':V2/'HegelCommunity.lean','v3':ROOT/'LittleLogic3.lean'}

def write(checked,rows):
    require(len(rows)==1814==len({r['theorem'] for r in rows}),'named total')
    write_csv(DATA/'proof-usage.csv',rows)
    dump(EV/'usage.json',dict(lean=VERSION,checker='leanchecker from the same distribution',
        versions=checked,table_sha256=digest((DATA/'proof-usage.csv').read_bytes()),
        tool_sha256=digest(Path(__file__).read_bytes()),
        method='Exported term and type references. For support, one shortest path outward from a selected theorem. No new attribution to Hegel follows.',
        selected='v2 main and proved examples only. v3 explicit links with D, B, RD or RB. No implicit model inheritance.',
        limit='Core declarations and generated names are replayed but excluded from the indexed-theorem count. A reference is neither a necessity proof nor a citation.'))
def one(v,export,log):
    rows,stats=audit(v,export)
    require(re.fullmatch(r'checked \d+ declarations',log.strip()),log)
    require(digest(FILES[v].read_bytes())==stats['source_sha256'],v+' source checksum')
    stats['replay']=log.strip()
    return rows,stats

def main(lean,jobs=1):
    from concurrent.futures import ThreadPoolExecutor
    require(check_exe(lean)==VERSION,'wrong compiler')
    checker=lean.parent/'leanchecker'
    require(checker.is_file(),'run with Lean 3.42.1 and leanchecker side by side')
    stats={};rows=[]
    with tempfile.TemporaryDirectory() as tmp:
        def inspect(v):
            path=FILES[v]
            out=Path(tmp)/(v+'.export')
            run([lean,'-j1','--export='+str(out),path.name],path.parent,clean=True)
            log=run([checker,out],tmp)
            print(v,log.strip(),flush=True)
            return one(v,out,log)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            tasks={v:pool.submit(inspect,v) for v in FILES}
            for v in FILES:
                addition,stats[v]=tasks[v].result()
                rows.extend(addition)
    write(stats,rows)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('lean',nargs='?',default='lean')
    ap.add_argument('--jobs',type=int,choices=[1,2],default=1)
    args=ap.parse_args()
    main(Path(shutil.which(args.lean) or args.lean).resolve(),args.jobs)
