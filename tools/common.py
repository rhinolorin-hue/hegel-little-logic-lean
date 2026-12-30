"""Shared, fail-closed checks for this pinned project, not a general Lean parser."""
from pathlib import Path
import csv, hashlib, json, os, re, subprocess, tempfile
from collections import Counter
ROOT=Path(__file__).resolve().parents[1]
def require(ok,reason):
    if not ok:raise ValueError(reason)
def digest(buf):return hashlib.sha256(buf).hexdigest()

V2 = ROOT
EV = ROOT/'evidence'
DATA = ROOT/'data'
VERSION = 'Lean (version 3.42.1, commit 68455b087d87, Release)'
def read(path):
    return Path(path).read_text(encoding='utf-8-sig')
def dump(path,x):
    Path(path).write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
def save(path,text):
    Path(path).write_text(text,encoding='utf8',newline='\n')
def load(path):
    return json.loads(read(path))
def write_csv(path,rows):
    with Path(path).open('w',encoding='utf-8-sig',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
def table(path):
    with Path(path).open(encoding='utf-8-sig',newline='') as f:
        return list(csv.DictReader(f))
def run(cmd, cwd, clean=False):
    env=dict(os.environ,PYTHONUTF8='1',PYTHONDONTWRITEBYTECODE='1')
    env.pop('LEAN_PATH',None)
    env.pop('PYTHONOPTIMIZE',None)
    result=subprocess.run([str(x) for x in cmd], cwd=cwd, env=env,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8',timeout=1200)
    require(result.returncode==0 and (not clean or not result.stdout.strip()),
            'error running '+str(cmd[0])+'\n'+result.stdout[:3500])
    return result.stdout
def check_exe(lean):
    version=run([lean,'--version'],ROOT).strip()
    require('version 3.42.1' in version,version)
    return version

def declarations(text):
    # The checked sources use named namespaces/sections and theorem declarations.
    stack=[]
    result={}
    for i,line in enumerate(text.splitlines(),1):
        if line.startswith(('namespace ','section ')):
            stack.append(line.split()[:2])
        elif line.startswith('end '):
            require(stack and stack.pop()[1]==line.split()[1],line)
        elif re.match(r'^theorem ',line):
            name='.'.join([k for t,k in stack if t=='namespace']+[line.split()[1]])
            require(name not in result and re.fullmatch(r'\w+(\.\w+)+',name),name)
            result[name]=i
    require(not stack and result,'namespace mismatch')
    return result

def axiom_audit(lean, src, label, expect=None):
    version=check_exe(lean)
    s=read(src)
    decls=declarations(s)
    clean=re.sub(r'/\-.*?\-/','',s,flags=re.S)
    clean=re.sub(r'--.*','',clean)
    bad=re.search(r'\b(sorry|admit|axiom|axioms|constant|constants|meta|unsafe|import|noncomputable)\b',clean)
    require(bad is None,'unreviewed source token '+str(bad))
    require(len(re.findall(r'\btheorem\b',clean))==len(decls),'unindexed theorem')
    with tempfile.TemporaryDirectory() as tmp:
        file=Path(tmp)/'NamedChecks.lean'
        save(file,s+'\n'+'\n'.join('#eval "@'+n+'"\n#print axioms '+n for n in decls)+'\n')
        report=run([lean,'-j1',file.name],tmp)
    groups={}; flat=[]
    for line in report.splitlines():
        m=re.fullmatch(r'"@(\w+(?:\.\w+)+)"',line)
        if m:
            key=m[1]; require(key not in groups,key); groups[key]=[]
        else:
            require(line in ('no axioms','propext','quot.sound','classical.choice'),line)
            groups[key].append(line)
            flat.append(line)
    require(list(groups)==list(decls),'missing declaration outputs')
    require(all(g and ('no axioms' not in g or g==['no axioms']) for g in groups.values()),'ambiguous report')
    if expect:
        require(flat==read(expect).splitlines(),'pinned ungrouped axiom report differs')
    save(EV/(label+'-axioms.log'),report)
    write_csv(EV/(label+'-theorems.csv'),[dict(theorem=n,line=i,axioms=' '.join(groups[n])) for n,i in decls.items()])
    return dict(lean=version,source_sha256=digest(Path(src).read_bytes()),theorems=len(groups),
        by_namespace=dict(Counter(n.split('.')[0] for n in groups)),axiom_counts=dict(Counter(flat)),
        dependencies={n:g for n,g in groups.items() if g!=['no axioms']},
        named_axiom_queries_ok=True)
