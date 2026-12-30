"""Optional upstream downloads. Neither normal verification nor the reader accesses a network."""
from common import *
import argparse, shutil
BASE='https://www.e-rara.ch/download/pdf/'
SOURCES={
'26271565': ('二序',6,30,'d6e1bfd0bd17e9f6d30f02b472ed899c4a63a106b18935db85875299b74de2ac'),
'26271566': ('一序',36,6,'64b0215951620a344035e6b57c4141257a56bca496f49e60e0d9be7408584465'),
'26271567': ('三序',42,12,'e7b864ef460cfbb9ba0dc823a2356057bef24661c74d0592a05483f1050126d5'),
'26271569': ('导论',60,26,'660b0963ced0fe8d0dc775d4bfc64ce8839dee06ed3d8d6b752bf65d47661a4e'),
'26271603': ('逻辑',86,196,'8384bcac88334316e5cb4d522a613db0854fc245ae7a1f7d51feb71f5adc1da3')}
LEANFILE='lean-3.42.1-linux.tar.gz'
RELEASE='https://github.com/leanprover-community/lean/releases/download/v3.42.1/'+LEANFILE
LEANSHA='a07ba9d459204ae21f3d873e950318f84e5aec4e4ac69b1d86ff7c93e9941e7d'
MANIFEST='https://www.e-rara.ch/i3f/v20/26175933/manifest'
MSHA='6b1f550ced49e1c191f152af916dc2b1238ad4b8597458af6652aa061b4aca31'
def fetch(url,path,sha):
    if not path.exists():
        with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
            f=Path(tmp)/'payload'
            run(['curl','-fsSL','--max-time','300','--proto','=https','--proto-redir','=https',url,'-o',f],tmp)
            require(digest(f.read_bytes())==sha,'unexpected upstream digest for '+path.name)
            f.rename(path)
    require(digest(path.read_bytes())==sha,'digest mismatch '+path.name)
    print('verified',path.name,sha,flush=True)
def witnesses(where,online=False):
    where.mkdir(parents=True,exist_ok=True)
    rows=load(DATA/'witnesses.json')
    for f in rows:
        path=where/f['file']
        require(path.name==f['file'] and f['url'].startswith(('https://www.e-rara.ch/download/pdf/','https://api.digitale-sammlungen.de/iiif/')),path.name)
        if online:
            fetch(f['url'],path,f['sha256'])
        require(path.stat().st_size==f['bytes'] and digest(path.read_bytes())==f['sha256'],'witness changed '+path.name)
    m=load(where/'goethe-manifest.json')
    for r in rows[2:]:
        n,width=map(int,Path(r['file']).stem.split('-')[1:])
        c=m['sequences'][0]['canvases'][n+33]
        require(c['label']==r['passages'] and c['label'].startswith(str(n)+' '),r['file']+' page')
        require(c['images'][0]['resource']['service']['@id']+'/full/'+str(width)+',/0/default.jpg'==r['url'],r['file']+' IIIF')
    print('§140 other witnesses OK')

def editions(where,online=False):
    where.mkdir(parents=True,exist_ok=True)
    rows=load(DATA/'editions.json')
    require([r['id'] for r in rows]==['V1817','V1827','V1840','V1845','V1874','V1892','V1830C'],'edition inventory')
    for r in rows:
        path=where/r['file']
        require(path.name==r['file'] and
            (r['url']=='https://hegel.net/hegelwerke/'+path.name and path.name.endswith('.pdf') or
             r['url']=='https://www.e-rara.ch/download/webcache/1000/26176595' and r['id']=='V1830C'),r['file'])
        if online:
            fetch(r['url'],path,r['sha256'])
        require(path.stat().st_size==r['bytes'] and digest(path.read_bytes())==r['sha256'],'edition changed '+path.name)
        require(all(type(n)==int and n>0 for n in r['pdf_pages']),r['file']+' coords')
    print('Other editions and corrigenda OK')

def parallel(where,online=False):
    where.mkdir(parents=True,exist_ok=True)
    rows=load(DATA/'parallel.json')
    require(len({r['id'] for r in rows})==len(rows) and
            all('GPVI-'+str(n) in [r['id'] for r in rows] for n in (607,608,615,616,620)),
            'comparative witnesses')
    for r in rows:
        path=where/r['file']
        require(path.name==r['file'] and
                r['url'].startswith(('https://thumb.wikimedia.org/wikipedia/commons/thumb/',
                   'https://api.digitale-sammlungen.de/iiif/image/v2/bsb00009134_',
                   'https://api.digitale-sammlungen.de/iiif/presentation/v2/bsb00009134/')),
                'comparative source URL')
        if online:
            fetch(r['url'],path,r['sha256'])
        require(path.stat().st_size==r['bytes'] and digest(path.read_bytes())==r['sha256'],
                'comparative witness changed '+path.name)
    index={r['id']:r for r in rows}
    m=load(where/index['A1811-0']['file'])
    require('Adelung' in m['label'] and any(o['value']=='1811' for o in m['metadata']),
            'Adelung catalogue record')
    for k,width in [(1,640),(565,1080),(566,1080),(677,1080),(679,1080)]:
        src=m['sequences'][0]['canvases'][k-1]['images'][0]['resource']['service']['@id']
        require(src+'/full/'+str(width)+',/0/default.jpg'==index['A1811-'+str(k)]['url'],
                'Adelung IIIF '+str(k))
    print('Comparative witnesses OK')

BSB='https://api.digitale-sammlungen.de/iiif/'
def other_witnesses(where,online=False):
    where.mkdir(parents=True,exist_ok=True)
    inventory=load(DATA/'other-originals.json')
    checked=0
    def cached(entry,url):
        f=where/entry['file']
        require(re.fullmatch(r'[a-z0-9-]+\.(?:json|jpg)',entry['file']),entry['file'])
        if online:fetch(url,f,entry['sha256'])
        require(f.stat().st_size==entry['bytes'] and digest(f.read_bytes())==entry['sha256'],f.name+' witness changed')
        return f
    for key,book in inventory.items():
        b=book['bsb']
        require(re.fullmatch(r'bsb\d{8}',b) and
            book['catalogue']=='https://www.digitale-sammlungen.de/de/details/'+b,key)
        m=load(cached(book['manifest'],BSB+'presentation/v2/'+b+'/manifest'))
        require(book['rights']==m.get('license',''),key+' license')
        pages=book['pages']
        require(pages and [p['no'] for p in pages]==sorted(set(p['no'] for p in pages)),key+' page order')
        for p in pages:
            i=p['no']; width=p['width']
            c=m['sequences'][0]['canvases'][i-1]
            service=c['images'][0]['resource']['service']['@id']
            require(i>0 and c['label']==p['label'] and type(width)==int and width>0
                and re.fullmatch(re.escape(BSB+'image/v2/'+b+'_')+r'\d{5}',service),key+' page '+str(i))
            file=cached(p,service+f'/full/{width},/0/default.jpg')
            require(file.read_bytes().startswith(b'\xff\xd8'),file.name)
            checked+=1
    print('Additional witnesses OK',len(inventory),'titles,',checked,'images')

def external(where,online=False):
    """Locally pinned Latin comparanda for the two preface and §76 notes."""
    where.mkdir(parents=True,exist_ok=True)
    inventory=load(DATA/'external-editions.json')
    expected={'30452826.pdf':BASE+'30452826.pdf','30452844.pdf':BASE+'30452844.pdf',
        'descartes-z.json':'https://www.e-rara.ch/i3f/v20/30431050/manifest',
        'spinoza-op.pdf':'https://spinozaweb.org/uploads/op.pdf'}
    for p in (62,73,74):
        expected[f'des-{p}.jpg']='https://www.e-rara.ch/download/webcache/1000/'+str(30431073+p)
    require({r['file']:r['url'] for r in inventory}==expected and len(inventory)==len(expected),
            'unexpected Latin comparator')
    for r in inventory:
        path=where/r['file']
        if online:fetch(r['url'],path,r['sha256'])
        require(path.stat().st_size==r['bytes'] and digest(path.read_bytes())==r['sha256'],
                'external witness changed '+path.name)
        require(r['pages']==sorted(set(r['pages'])) and all(type(p)==int and p>0 for p in r['pages']),r['id'])
    m=load(where/'descartes-z.json')
    require(m['@id']==expected['descartes-z.json'] and 'Des-Cartes' in m['label'],'Descartes volume')
    for r in inventory:
        if r['file'].endswith('.jpg'):
            c=m['sequences'][0]['canvases'][r['canvas_zero_based']]
            require([int(c['label'])]==r['pages'] and c['images'][0]['resource']['@id']==r['url'],
                    r['id']+' not at reported page')
    print('Latin witnesses OK',len(inventory),'files')

def citations(where,online=False):
    """Verify the §7 journal title and two printings of Kant's §88."""
    where.mkdir(parents=True,exist_ok=True)
    ref=load(DATA/'citations.json')
    seen={}
    roots={'A1819':'https://archive.org/download/bub_gb_KWc7AQAAIAAJ/bub_gb_KWc7AQAAIAAJ.pdf',
        'K1790-0':BSB+'presentation/v2/bsb11273291/manifest',
        'K1793-0':'https://www.e-rara.ch/i3f/v20/7756457/manifest'}
    require(len(ref)==len(set(x['id'] for x in ref))==15,'citation inventory')
    for x in ref:
        path=where/x['file']; k=x['id'];u=x['url']
        require(path.name==x['file'] and k not in seen,k)
        if k in roots:require(roots[k]==u,k)
        else:
            book,label=k.split('-')
            c=seen[book+'-0']['sequences'][0]['canvases'][x['canvas_zero_based']]
            o=c['images'][0]['resource']
            expect=o['service']['@id']+'/full/1000,/0/default.jpg' if book=='K1790' else o['@id']
            require(expect==u and u.startswith((BSB+'image/v2/bsb11273291_','https://www.e-rara.ch/download/webcache/1000/')),k)
            require(c['label']==x['label'] and c['@id']==x['canvas_url'] and
                (label=='T' or x['label'].split(' ')[0]==label),k+' canvas')
        if online:fetch(u,path,x['sha256'])
        require(path.stat().st_size==x['bytes'] and digest(path.read_bytes())==x['sha256'],k+' changed')
        seen[k]=load(path) if path.suffix=='.json' else True
    print('§7 and §60 witnesses OK',len(ref),'files')

def identity(where,online=False):
    """Cross-reference the two Kant printings independently by canvas and image."""
    where.mkdir(parents=True,exist_ok=True)
    ref=load(DATA/'identity.json')
    sources={'KA':BSB+'presentation/v2/bsb00073694/manifest',
             'KIII':'https://www.e-rara.ch/i3f/v20/7834525/manifest'}
    seen={}
    require([x['id'] for x in ref]==['KA','KA-T',*(f'KA-{p}' for p in range(361,367)),
        'KIII','KIII-T',*(f'KIII-{p}' for p in range(406,413))],'§47 inventory')
    for x in ref:
        path=where/x['file']; k=x['id'];u=x['url']
        require(path.name==x['file'] and not path.is_symlink() and k not in seen,k)
        if k in sources:require(sources[k]==u,k)
        else:
            book,p=k.split('-')
            i=x['canvas_zero_based']
            c=seen[book]['sequences'][0]['canvases'][i]
            o=c['images'][0]['resource']
            if book=='KA':
                width=920 if p in ('T','363') else 720
                expect=o['service']['@id']+f'/full/{width},/0/default.jpg'
                require(i==(8 if p=='T' else int(p)+31) and c['label']==f'({i+1:04d})'
                    and u.startswith(BSB+'image/v2/bsb00073694_'),k)
            else:
                width=1000; expect=o['@id']
                require(i==(4 if p=='T' else int(p)+47) and c['label']==('[5]' if p=='T' else p)
                    and u.startswith('https://www.e-rara.ch/download/webcache/1000/'),k)
            require(u==expect and x['width']==width and x['printed']==p
                and c['label']==x['label'] and c['@id']==x['canvas_url'],k+' canvas')
        if online:fetch(u,path,x['sha256'])
        data=path.read_bytes()
        require(len(data)==x['bytes'] and digest(data)==x['sha256'],k+' changed')
        if k in sources:
            seen[k]=load(path)
            require(seen[k]['@id']==u and 'reinen Vernunft' in seen[k]['label'],k+' title')
        else:
            require(data.startswith(b'\xff\xd8'),k+' image')
            seen[k]=True
    print('§47 witnesses OK',len(ref),'files')

def obtain(where,lean,pages):
    where.mkdir(parents=True,exist_ok=True)
    if lean:
        fetch(RELEASE,where/LEANFILE,LEANSHA)
        binary=where/'lean-3.42.1-linux/bin/lean'
        if not binary.parent.parent.exists():
            run(['tar','xzf',LEANFILE],where)
        require(check_exe(binary.resolve())==VERSION,'wrong binary')
    if pages:
        fetch(MANIFEST,where/'hegel_manifest.json',MSHA)
        for doc,(_,_,_,sha) in SOURCES.items():
            fetch(BASE+doc+'.pdf',where/(doc+'.pdf'),sha)
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--dir',type=Path,default=ROOT/'.cache')
    ap.add_argument('--lean-linux-x64',action='store_true')
    ap.add_argument('--scans',action='store_true')
    ap.add_argument('--poetry',action='store_true',help='also fetch five listed external witnesses for §140')
    ap.add_argument('--check-poetry',action='store_true',help='verify local §140 witnesses only')
    ap.add_argument('--editions',action='store_true',help='fetch historical witnesses and the 1830 Corrigenda')
    ap.add_argument('--check-editions',action='store_true',help='verify historical witnesses in --dir')
    ap.add_argument('--other',action='store_true',help='fetch selected original sources in other-originals.json')
    ap.add_argument('--check-other',action='store_true',help='verify those external sources locally')
    ap.add_argument('--parallel',action='store_true',help='fetch Leibniz and Adelung witnesses')
    ap.add_argument('--check-parallel',action='store_true',help='check comparative witnesses locally')
    ap.add_argument('--external',action='store_true',help='fetch specified Latin comparanda from e-rara and The Spinoza Web')
    ap.add_argument('--check-external',action='store_true',help='check Latin comparanda locally')
    ap.add_argument('--citations',action='store_true',help='fetch the §7 journal and two Kant IIIF witnesses')
    ap.add_argument('--check-citations',action='store_true',help='verify §7 and §60 witnesses locally')
    ap.add_argument('--identity',action='store_true',help='fetch Kant 1781 and 1790 for §47')
    ap.add_argument('--check-identity',action='store_true',help='verify §47 IIIF witnesses locally')
    args=ap.parse_args()
    require(args.identity or args.check_identity or args.citations or args.check_citations or args.external or args.check_external or args.other or args.check_other or args.parallel or args.check_parallel or args.editions or args.check_editions or args.scans or args.lean_linux_x64 or args.poetry or args.check_poetry,'choose a resource set')
    if args.identity or args.check_identity:
        identity(args.dir.resolve(),args.identity)
    if args.citations or args.check_citations:
        citations(args.dir.resolve(),args.citations)
    if args.external or args.check_external:
        external(args.dir.resolve(),args.external)
    if args.other or args.check_other:
        other_witnesses(args.dir.resolve(),args.other)
    if args.parallel or args.check_parallel:
        parallel(args.dir.resolve(),args.parallel)
    if args.editions or args.check_editions:
        editions(args.dir.resolve(),args.editions)
    if args.poetry or args.check_poetry:
        witnesses(args.dir.resolve(),args.poetry)
    obtain(args.dir.resolve(),args.lean_linux_x64,args.scans)
