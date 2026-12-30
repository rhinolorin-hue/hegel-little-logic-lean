"""Cross-check public evidence, source locations and internal Markdown links."""
from common import *
from collections import defaultdict

def sha(f):
    return digest((ROOT/f).read_bytes())

def paths():
    usage=load(EV/'usage.json')
    require(usage['table_sha256']==sha('data/proof-usage.csv') and
            usage['tool_sha256']==sha('tools/usage.py'),'usage fingerprints')
    rows=table(DATA/'proof-usage.csv')
    require(len(rows)==1814,'usage size')
    for v,file in [('v2','HegelCommunity.lean'),('v3','LittleLogic3.lean')]:
        stats=usage['versions'][v]; summary=load(EV/(v+'-summary.json'))
        loc=declarations(read(ROOT/file))
        refs=table(EV/(v+'-theorems.csv'))
        require(loc=={x['theorem']:int(x['line']) for x in refs},v+' lines')
        require(stats['source_sha256']==summary['source_sha256']==sha(file),v+' source')
        require(usage['lean']==summary['lean']==VERSION,v+' version')
        require(len(loc)==stats['indexed']==stats['axioms_reconstructed_for']==summary['theorems'],v)
        require(re.fullmatch(r'checked \d+ declarations',stats['replay']),v+' replay')
        ax={x['theorem']:x['axioms'] for x in refs}
        log=''.join('"@'+k+'"\n'+(a if a=='no axioms' else a.replace(' ','\n'))+'\n' for k,a in ax.items())
        require(log==read(EV/(v+'-axioms.log')),v+' log')
        items={r['theorem']:r for r in rows if r['version']==v}
        require(set(items)==set(loc) and Counter(r['kind'] for r in items.values())==stats['by_role'],v+' roles')
        seeds=defaultdict(set)
        for r in table(DATA/('v2-lines.csv' if v=='v2' else 'links.csv')):
            ns=r['primary']+' '+r['example_proofs'] if v=='v2' else r['theorems']
            for n in ns.split():seeds[n].add('L'+r['line'])
        graph={n:set((r['direct_type']+' '+r['direct_proof']+' '+r['via_nonindexed']).split())
               for n,r in items.items()}
        visit=set(seeds);stack=list(visit)
        while stack:
            k=stack.pop()
            for i in graph[k]-visit:stack.append(i);visit.add(i)
        for n,r in items.items():
            role='selected' if n in seeds else 'support' if n in visit else 'outside'
            require(r['kind']==role and set(r['selected_lines'].split())==seeds.get(n,set()),n)
            path=r['example_path'].split()
            require(bool(path)==(role=='support'),n+' path')
            if path:
                require(path[0] in seeds and path[-1]==n and
                        all(b in graph[a] for a,b in zip(path,path[1:])),n+' chain')
            roots={q.split()[-1] for q in r['axiom_paths'].split(' | ') if q}
            require(roots==(set() if ax[n]=='no axioms' else set(ax[n].split())),n+' axioms')
        print(v,stats['by_role'],stats['replay'])
    for r in table(DATA/'claims.csv'):
        require(int(r['combined_line'])==loc[r['theorem']] and ax[r['theorem']]==r['axioms'],r['theorem'])

def links():
    total=0
    for folder in [ROOT,ROOT/'docs',ROOT/'guide']:
        for md in folder.glob('*.md'):
            for link in re.findall(r'\]\(([^)]+)\)',read(md)):
                if link.startswith('https://'):continue
                name,_,fragment=link.partition('#')
                p=(md.parent/name).resolve() if name else md
                require(p.is_relative_to(ROOT) and p.is_file(),(md.name,link))
                if fragment:
                    if p.suffix=='.lean':
                        require(re.fullmatch(r'L\d+(-L\d+)?',fragment) and
                            all(1<=int(h[1:])<=len(read(p).splitlines()) for h in fragment.split('-')),link)
                    else:require('\n## '+fragment.upper()+'\n' in read(p),link)
                total+=1
    print(total,'internal Markdown links OK')

def main():
    paths();links()
    ft=load(EV/'finite-tests.json')
    require(len(ft['tests'])==34 and ft['source_sha256']==sha('LittleLogic3.lean') and
        ft['tool_sha256']==sha('tools/cases.py'),'finite checks')
    require(len(table(DATA/'edition-links.csv'))==44,'editions')
    require(len(list((ROOT/'docs').glob('T*.md')))==22,'studies')
    sec=table(DATA/'sections.csv')
    require(Counter((r['group'],r['status']) for r in sec)[('转述','反例')]==14,'reported')
    require(Counter(r['code'] for r in table(DATA/'logic.csv') if r['group']=='首轮')['a:b']==33,'repeated pattern')
    print('Source and reference checks passed')

if __name__=='__main__':main()
