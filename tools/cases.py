"""Independent finite reconstructions of selected LL3 specifications, not theorem proofs."""
from itertools import product, permutations, combinations
from functools import reduce
from collections import Counter
from operator import or_, and_
from common import *

X2=range(2); X3=range(3); X4=range(4)
def subsets(n):
    return tuple(frozenset(i for i in range(n) if a>>i&1) for a in range(1<<n))
def relations(n,m):
    pairs=list(product(range(n),range(m)))
    return tuple(frozenset(pairs[k] for k in p) for p in subsets(n*m))
def partitions(n):
    # Canonical restricted-growth strings, one per partition including the empty one.
    r=[()]
    for _ in range(n):
        r=[a+(b,) for a in r for b in range(max(a,default=-1)+2)]
    return r
def masks(n):
    return range(1<<n)
def test(ok,name,point):
    if not ok:raise ValueError(f'{name} counterexample {point!r}')
def row(n,criteria,domain,unit,count,**more):
    return dict(model=f'LL3-M{n:02d}',theorems=[f'LL3M{n:02d}.'+k for k in criteria.split()],
                finite_domain=domain,unit=unit,checked=count,**more)

def m07():
    # All subsets as possible subject predicates. Empty sets and empty families included.
    checks=valid=fixed=0
    hist={}
    for n in range(5):
        hist[n]=[0,0]
        for size in range(4):
            for f in product(masks(n),repeat=size):
                joint=reduce(and_,f,2**n-1)
                rule=all(not all(a&t for t in f) or (a&joint) for a in masks(n))
                strongest=any(all(t&g==t for g in f) for t in f)
                test(rule==strongest,'M07',f)
                checks+=1; valid+=int(rule); hist[n][0]+=1;hist[n][1]+=int(rule)
                # For A = universe, joint feasibility can hold with no strongest conjunct.
                if joint and not strongest:fixed+=1
    g=(0b101,0b110)
    test((g[0]&g[1])==0b100 and (g[0]&g[1]) not in g,'M07 fixed subject',g)
    return row(7,'uniform_test finite_control fixed_subject',
        '0 至 4 个位置，0 至 3 条有次序的规定。主词遍历所在域全部子集。另验两规定各排除不同的一点。','规定列',checks,
        rule_valid=valid,counts_and_valid_by_domain_size=hist,
        all_subject_feasible_without_strongest=fixed,concrete_masks=g)

def m70():
    # A concrete successor set at a single source has to match all three prescribed
    # projections *exactly*. Independent choices at the two sources make the full relation.
    n=2; sides=range(3)
    views=list(product(X2,repeat=n))
    ps=list(product(views,repeat=3))
    wants=list(product(masks(2),repeat=3))
    # Brute-force all 4 possible successor sets at each source first.
    hits=Counter(); total=0; forced_rows=0
    for p in ps:
        local={}
        for allowed in wants:
            answers=[]
            for r in masks(n):
                shown=tuple(reduce(or_,(1<<p[i][y] for y in X2 if (r>>y)&1),0) for i in sides)
                if shown==allowed:answers.append(r)
            greatest=sum(1<<y for y in X2 if all((allowed[i]>>p[i][y])&1 for i in sides))
            realizes=all(any((greatest>>y)&1 and p[i][y]==v for y in X2)
                          for i in sides for v in X2 if (allowed[i]>>v)&1)
            need=all(any(all(z==y or p[i][z]!=p[i][y] for z in X2 if (greatest>>z)&1)
                         for i in sides) for y in X2 if (greatest>>y)&1)
            test(bool(answers)==realizes,'M70 cover',(p,allowed))
            if answers:
                test(greatest in answers and all(r&greatest==r for r in answers),'M70 maximal',(p,allowed))
                test((len(answers)==1)==need,'M70 forced',(p,allowed))
                forced_rows+=int(need)
            local[allowed]=len(answers),realizes,need
        for ts in product(masks(4),repeat=3):
            def pick(x):return local[tuple((ts[i]>>(2*p[i][x]))&3 for i in sides)]
            a,b=pick(0),pick(1)
            number=a[0]*b[0]
            test((number>0)==(a[1] and b[1]) and (not number or (number==1)==(a[2] and b[2])),
                 'M70 global',(p,ts))
            hits[number]+=1; total+=1
    return row(70,'maximum uniqueness','2 个具体状态，3 面各有 2 个符号，映射及各面转移表全取。逐起点枚举终点集后取两行直积。',
               '三映射及三关系的组合',total,counts_by_solutions=dict(sorted(hits.items())),
               single_source_unique_among_all_demands=forced_rows)

def m72():
    n=4; xs=range(n); ps=list(permutations(xs)); yes=checks=0
    for p in product(X2,repeat=n):
        for f in ps:
            q=[None]*n
            for x in xs:q[f[x]]=p[x]
            options=[g for g in ps if all(q[g[x]]==p[x] for x in xs)]
            for k in subsets(n):
                possible=[g for g in options if all(g[x]==f[x] for x in k)]
                require(bool(possible),'M72 empty candidates')
                for x in xs:
                    actual=all(g[x]==f[x] for g in possible)
                    test(actual==(x in k or all(y==x or y in k or p[x]!=p[y] for y in xs)),
                         'M72',(p,f,k,x))
                    checks+=1;yes+=actual
    return row(72,'criterion','各 4 个对象，两种标签。取全部左侧标签、真双射、已核子集和待查点。右侧按真双射给标签，遍历 24 个候选。',
               '待辨位置及其上下文',checks,identifiable=yes)

def m73():
    # index z=2*s+w, relation t is stored as four two-bit rows.
    pairs=list(product(X2,repeat=2))
    tabs=list(product(masks(2),repeat=4))
    hits=Counter(); examples={}; quality={}
    for c in masks(4):
        def ok(s,w):return bool(c>>(2*s+w)&1)
        # Compute the global assumptions for all 256 choices on each side separately.
        def properties(t,left):
            good=idle=True
            for s,w in pairs:
                for k in X2:
                    if not t[2*s+w]>>k&1:continue
                    if not (ok(k,w) if left else ok(s,k)):good=False
                    if ok(s,w) and k!=(s if left else w):idle=False
            return int(good)+2*int(idle)
        ll=[(t,properties(t,True)) for t in tabs]
        aa=[(t,properties(t,False)) for t in tabs]
        for l,lc in ll:
            for a,ac in aa:
                tag=lc&ac
                for z,(s,w) in enumerate(pairs):
                    mask=tag+(4 if l[z] and a[z] else 0)
                    if mask not in (3,5,6,7):continue
                    # Cartesian successor traces in the two orders, no soundness shortcut.
                    x={(u,v) for u,v in pairs if l[z]>>u&1 and a[2*u+w]>>v&1}
                    y={(u,v) for u,v in pairs if a[z]>>v&1 and l[2*s+v]>>u&1}
                    match=bool(x&y)
                    if mask==7:
                        test(match==ok(s,w),'M73',(c,l,a,z))
                        hits['all']+=1; hits['meeting']+=match
                    elif match!=ok(s,w):
                        omit={3:'available',5:'idle',6:'sound'}[mask]
                        hits[omit]+=1
                        # Prefer a nonconstant target with many available choices, and
                        # two complete traces when the missing premise permits them.
                        rank=(0<c<15, bool(x) and bool(y), sum(bool(t) for t in l+a),
                              bool(l[z])+bool(a[z]), match, -sum(t.bit_count() for t in l+a))
                        if omit not in examples or rank>quality[omit]:
                            examples[omit]=dict(C=c,L=l,A=a,start=[s,w],meet=match,agree=ok(s,w),
                                                learn_first=sorted(x),act_first=sorted(y))
                            quality[omit]=rank
    require(set(examples)=={'available','idle','sound'},'M73 mutations')
    return row(73,'criterion','两边各 2 点。检查全部 16 × 256 × 256 张表上 4 个起点。正例计入三个假设齐备者。每删一项另找反例。',
               '满足三个假设的表和起点',hits.pop('all'),tally=dict(hits),omission_witnesses=examples,
               legend='C 的位号是 2s+w。L、A 的四项按同序排列，值 1、2、3 分别允许 0、1、任一，0 无后继。')

def m74():
    count=nonempty=0
    for r in relations(3,3):
        active={x for x,y in r if x!=y}
        reach=[]
        for x in X3:
            s={x}
            while True:
                more=s|{b for a,b in r if a in s}
                if more==s:break
                s=more
            reach.append(s)
        for g in subsets(3):
            points={x for x in X3 if reach[x]<=g&active}
            domains=[d for d in subsets(3) if d<=g&active and all(b in d for a,b in r if a in d)]
            test(points in domains and points==set().union(*domains),'M74',(r,g))
            nonempty+=bool(points);count+=1
    return row(74,'upper largest criterion','3 点全部有向关系和目标集。分别算可达闭包与所有合格范围，再核最大者。','关系与目标集',count,nonempty_maximum=nonempty)

def m75():
    checks=valid=0
    for f in product(X2,repeat=4):
        candidates=[sum((q>>f[i]&1)<<i for i in X4) for q in masks(2)]
        for g,d,p in product(masks(4),repeat=3):
            fits=[h for h in candidates if not ((h^p)&g&d)]
            safe=bool(fits) and all(not ((h^p)&g) for h in fits)
            constant=all(f[x]!=f[y] or not ((p>>x^p>>y)&1) for x in X4 for y in X4
                         if (g>>x)&(g>>y)&1)
            seen={f[x] for x in X4 if (g&d)>>x&1}
            covered=all(f[x] in seen for x in X4 if g>>x&1)
            test(safe==(constant and covered),'M75',(f,g,d,p))
            valid+=safe;checks+=1
    return row(75,'criterion','4 对象 2 个标志值。属、考察集、目标和标志映射全取，逐一验四种候选定义。','属、考察集、目标、映射组合',checks,guaranteed=valid)

def m76():
    count=ok=0
    for n in range(6):
        for f,g in product(partitions(n),repeat=2):
            xs=range(n)
            family=[{x for x in xs if a[x]==v} for a in (f,g) for v in set(a)]
            laminar=all(not x&y or x<=y or y<=x for x,y in combinations(family,2))
            u={(x,y) for x,y in product(xs,repeat=2) if f[x]==f[y] or g[x]==g[y]}
            trans=all((a,d) in u for a,b in u for c,d in u if b==c)
            test(laminar==trans,'M76',(f,g));count+=1;ok+=trans
    return row(76,'forward criterion','0 到 5 对象的全部有序划分对。按类包含和关系传递性分别检查。','划分对',count,nested=ok)

def m77():
    checks=all_ok=0
    fails=Counter()
    labels=['construct','forward','recognize','transport']
    for a,b,c in product(product(X2,repeat=2),repeat=3):
        for right in subsets(2):
            make=all(any((a[r],b[r])==(a[t],b[t]) for r in right) for t in X2)
            transport=all(t in right or (a[r],b[r],c[r])!=(a[t],b[t],c[t]) for r in right for t in X2)
            for sq in product(X2,repeat=2):
                recognize=sq[0]!=sq[1]
                for plus in product(X2,repeat=4):
                    eq={t for t in X2 if sq[c[t]]==plus[2*sq[a[t]]+sq[b[t]]]}
                    forward=right<=eq
                    backward=eq<=right
                    conditions=(make,forward,recognize,transport)
                    checks+=1
                    if all(conditions):
                        test(backward,'M77 converse',(a,b,c,right,sq,plus));all_ok+=1
                    if forward and backward:test(transport,'M77 recovered',(a,b,c,right,sq,plus))
                    if not backward and sum(conditions)==3 and right:
                        fails[labels[conditions.index(False)]]+=1
    require(set(labels)==set(fails),'M77 independent omissions')
    return row(77,'converse recovered','图、边长、面积各两符号。遍历三条边、直角集、平方面积与相加表。删项反例要求直角集非空。',
               '六个输入的组合',checks,all_conditions=all_ok,failures_under_one_omission=dict(fails))

def m78():
    # Bounded parity and solution search. This cannot test a nonzero descent example.
    n=256
    solutions=[]
    for a,b in product(range(n+1),repeat=2):
        test((a*a)%2==a%2,'M78 parity',a)
        if a*a==2*(b*b):
            solutions.append([a,b])
            test(a%2==b%2==0 and (a//2)**2==2*(b//2)**2,'M78 halving',(a,b))
    test(solutions==[[0,0]],'M78 only_zero',solutions)
    return row(78,'only_zero','m、n 取 0 到 256 的整数，含端点。','数对',(n+1)**2,solutions=solutions)

def m79():
    hits=count=edge=0
    for a,x,y in product(range(13),range(-48,49),range(-32,33)):
        # Directly use signed coordinates and the vertical directrix.
        d=abs(x+a)
        equidistant=(x-a)**2+y**2==d*d
        test(equidistant==(y*y==4*a*x),'M79 signed',(a,x,y))
        if x<=0:test(equidistant==(y==0 and (a==0 or x==0)),'M79 west',(a,x,y))
        count+=1;hits+=equidistant;edge+=(a==0 and equidistant)
    return row(79,'equation west_exact','a 取 0 到 12，x 取 −48 到 48，y 取 −32 到 32，均为整数并含端点。以有符号坐标直接算两距离的平方。',
               '参数和有符号格点',count,solutions=hits,degenerate_solutions=edge)

def m80():
    count=agree=all_match=0
    for r in relations(3,3):
        marks=[{j for i,j in r if i==x} for x in X3]
        cases=[{i for i,j in r if j==f} for f in X3]
        matched=set();strongest=set()
        for x,f in product(X3,repeat=2):
            ext={y for y in X3 if marks[x]<=marks[y]}
            intent={j for j in X3 if cases[f]<=cases[j]}
            t=(x,f) in r and all((y,j) in r for y in cases[f] for j in marks[x])
            test((ext==cases[f])==(intent==marks[x])==t,'M80',(r,x,f))
            if t:matched.add(x)
            if f in marks[x] and all(cases[f]<=cases[j] for j in marks[x]):strongest.add(x)
            count+=1; agree+=t
        test(matched==strongest,'M80 strongest',r)
        all_match+=len(matched)==3
    return row(80,'by_case by_mark strongest','3 个对象、3 项标志，512 种关联表。检查所有对象与标志的配对。','表与配对',count,
               agrees=agree,tables_with_match_for_every_object=all_match)

def m81():
    # Generate the full algebra of extents under complement, conjunction and disjunction.
    counts=with_name=expressible=0
    for a,b in product(masks(4),repeat=2):
        known={0,15,a,b}
        while True:
            more=known|{x^15 for x in known}|{x&y for x in known for y in known}|{x|y for x in known for y in known}
            if more==known:break
            known=more
        for p in masks(4):
            compatible=all((a>>i^a>>j)&1 or (b>>i^b>>j)&1 or not ((p>>i^p>>j)&1)
                           for i,j in product(X4,repeat=2))
            test(compatible==(p in known),'M81',(a,b,p))
            with_name+=p==a or p==b; expressible+=p in known; counts+=1
    return row(81,'finite','4 个对象、2 个二值读数。由读数和常量对非、且、或求闭包，另查所有新谓词对同读对象是否同判。',
               '读数列和新谓词',counts,expressible=expressible,single_name=with_name)

def m82():
    count=both=left_only=right_only=forced_pairs=0
    xs=range(3); pairs=list(product(xs,repeat=2))
    eqs=partitions(3)
    stable={p:[s for s in subsets(3) if all((x in s)==(y in s) for x,y in pairs if p[x]==p[y])] for p in eqs}
    for e,f in product(eqs,repeat=2):
        for r in relations(3,3):
            reads=[(p,q) for p in stable[e] for q in stable[f] if all((a in p)==(b in q) for a,b in r)]
            left={p for p,q in reads}==set(stable[e])
            right={q for p,q in reads}==set(stable[f])
            ok=all((e[x]==e[u])==(f[y]==f[v]) for x,y in r for u,v in r)
            test((left and right)==ok,'M82 criterion',(e,f,r))
            test((len(reads)==len(stable[e])*len(stable[f]))==(len(r)==0),'M82 arbitrary',(e,f,r))
            count+=1;both+=ok;left_only+=left and not right;right_only+=right and not left
            if ok:
                for a,b in pairs:
                    forced=all((a in p)==(b in q) for p,q in reads)
                    path=any(e[a]==e[x] and f[y]==f[b] for x,y in r)
                    test(forced==path,'M82 closure',(e,f,r,a,b))
                    forced_pairs+=forced
    return row(82,'criterion closure arbitrary','两边各 3 个元素，5 × 5 个等价关系对与 512 个跨边表。分别枚举两边的合法判断。',
               '等价对和跨边表',count,both=both,left_only=left_only,right_only=right_only,
               forced_pairs_in_compatible_tables=forced_pairs)

def m83():
    # Finite test on the explicit method in injective_maps, NOT a search over all methods.
    count=injective=bad=0;first=None
    for n,m in product(range(1,4),repeat=2):
        for f,g,h in product(product(range(n),repeat=n),product(range(m),repeat=m),product(range(m),repeat=n)):
            if any(h[f[i]]!=g[h[i]] for i in range(n)):continue
            inj=len(set(h))==n
            test_at=lambda f,i:i if f[f[i]]==i else f[i]
            for x in range(n):
                ok=h[test_at(f,x)]==test_at(g,h[x])
                if inj:test(ok,'M83 injection',(f,g,h,x))
                if not ok and first is None:first=dict(f=f,g=g,h=h,x=x)
                count+=1;injective+=inj;bad+=not ok
    require(first is not None,'M83 should reject some non-injections')
    return row(83,'injective_maps obstruction','两域各 1 至 3 点，全部后继规则和保后继映射。仅验走两步返回时停留的指定方法。',
               '映射、规则及起点',count,injective=injective,failures_of_full_naturality=bad,witness=first)

def m84():
    count=same=asymmetric=0;preorders=0;eqs=0
    pairs=list(product(X3,repeat=2));rels=relations(3,3)
    for e in rels:
        if any((i,i) not in e for i in X3) or any((i,v) not in e for i,j in e for u,v in e if j==u):
            continue
        preorders+=1
        if all((j,i) in e for i,j in e):eqs+=1
        tests=[q for q in subsets(3) if all(i not in q or j in q for i,j in e)]
        for r in rels:
            for x in X3:
                out={y for i,y in r if i==x}; into={y for y,i in r if i==x}
                actual=all(bool(q&out)==bool(q&into) for q in tests)
                both=all(any((i,j) in e for j in b) for a,b in [(out,into),(into,out)] for i in a)
                test(actual==both,'M84 criterion',(e,r,x))
                if len(e)==3:test(actual==(out==into),'M84 names',(r,x))
                count+=1;same+=actual;asymmetric+=actual and out!=into
    require(preorders==29 and eqs==5,'M84 finite inventory')
    return row(84,'criterion exact_names','3 点全部 29 个自反传递关系，含 5 个等价关系。观照取全部 512 张有向关系表。逐点检查全体向上封闭的条件。',
               '预序、有向关系、起点',count,agrees=same,agrees_despite_asymmetry=asymmetric)

def m85():
    count=passes=complete=essential=vacuous=empty=unique=0
    for n in range(5):
        for rows in product(subsets(4),repeat=n):
            covered=lambda k:all(r&k for r in rows)
            usable=frozenset().union(*rows)
            exclusive=lambda k:usable<=k
            total=all(rows)
            valid=all(not covered(k) or exclusive(k) for k in subsets(4))
            need=all(frozenset({j}) in rows for j in usable)
            test(all(not exclusive(k) or (covered(k)==total) for k in subsets(4)),'M85 existence',rows)
            test(valid==(not total or need),'M85 equivalence',rows)
            count+=1; passes+=valid; complete+=total; essential+=need
            empty+=not total;vacuous+=not total and not need
            unique+=valid and total and any(len(r)>1 for r in rows)
    return row(85,'needs_existence finite_criterion missing','0 至 4 个方面，4 种说明。每张表枚举全部 16 个筛选，允许空行。',
               '说明关系表',count,exchange=passes,available=complete,essential=essential,
               rows_with_empty=empty,vacuous_without_essential=vacuous,
               complete_valid_despite_some_nonunique=unique)


def m86():
    checked=0; minimal={}; both=0
    for g in (1,2,3,4):
        for a in range(5):
            k=0
            acts=frozenset(range(a))
            for rows in product(subsets(a),repeat=g):
                limited=not any(all(x in r for r in rows) for x in acts)
                independent=bool(reduce(frozenset.intersection,rows))
                choice=any(len(r)>=2 for r in rows)
                excluded=all(not (i!=j and i in r and j in r) for r in rows for i,j in product(acts,repeat=2))
                test(independent!=limited,'M86 nonempty conditions',rows)
                dilemma=(limited and not choice) or independent
                if limited:test(dilemma==excluded,'M86 exclusion',rows)
                if limited and choice:
                    both+=1
                    test(not dilemma,'M86 neither',rows)
                if limited and all(len(r)>=2 for r in rows):
                    test(a>=3 and (g!=2 or a>=4),'M86 lower bounds',rows)
                    k+=1
                checked+=1
            minimal[(g,a)]=k
    require(minimal[2,4] and minimal[3,3],'tightness')
    return row(86,'hinges neither three_needed four_needed','1 至 4 种条件和 0 至 4 项行动，穷举每一张可能性表。条件域非空。',
        '条件与选项表',checked,neither=both,limited_and_every_row_has_choices={str(key):v for key,v in minimal.items() if v})


def m87():
    direct=counts=valid=miss=0; at_least_one=0
    for n in range(1,5):
        domain=frozenset(range(n))
        for b,a in product(subsets(n),repeat=2):
            eligible={0}|(b&a)
            allg=all(not (eligible<=g) or g==domain for g in subsets(n))
            test(allg==(domain-{0}<=b and domain-{0}<=a),'M87 two conditions',(n,b,a))
            direct+=1;valid+=allg
            miss+=domain<=b and not allg
        for f,g in product(product(range(n),repeat=n),subsets(n)):
            counts+=1
            if len(set(f))==n and set(f)<=g:
                test(g==domain,'M87 counting',(f,g))
                at_least_one+=1
    return row(87,'pointwise existence_alone finite_count','共同论域 1 至 4 个对象，固定 0 为本原。直接读法在每对存在、行动谓词上试所有类。计数读法另试所有自映射和类。',
        '两种试验的输入组',direct+counts,direct=dict(tests=direct,forall=valid,missing_despite_own_being=miss),
        counting=dict(tests=counts,premises_sat=at_least_one))


def m88():
    # Unsaid, positive, negative. The source is consistent by construction.
    count=valid=negative_loss=0
    for s,r,k in product(product(range(3),repeat=3),product(range(3),repeat=3),subsets(3)):
        if not all(r[i]==0 or r[i]==s[i] for i in X3):continue
        proper=all(r[i]==1 or s[i]==2 for i in k)
        complete=all(s[i]!=0 for i in k)
        saved=lambda mark:all(s[i]!=mark or r[i]==mark for i in k)
        faithful=all(r[i]==s[i] for i in k)
        test(proper==(complete and saved(1)),'M88 criterion',(s,r,k))
        test(faithful==(saved(1) and saved(2)),'M88 record',(s,r,k))
        count+=1;valid+=proper;negative_loss+=proper and not faithful
    return row(88,'criterion record negative_loss','三件事各取未说、肯定、否定，原话一致，摘录逐项可靠。问题范围遍历全部子集。',
        '原话、摘录与范围',count,silence_safe=valid,despite_negative_omission=negative_loss)

def m89():
    checked=backward=0
    for lt,taken in product(relations(3,3),subsets(3)):
        eventual=lambda f:all(any((t,u) in lt for u in taken) for t in f)
        criterion=all(not eventual(f) or f<=taken for f in subsets(3))
        down=all(u not in taken or t in taken for t,u in lt)
        test(criterion==down,'M89 back',(lt,taken))
        checked+=1;backward+=criterion
    determinate=0;common=0;fleeting=0
    for fam in product(subsets(4),repeat=3):
        keep=all(v in a for a in fam for u in a for v in X4 if u<=v)
        for t in range(3):
            each=all(any(t<u for u in a) for a in fam)
            date=any(t<u and all(u in a for a in fam) for u in X4)
            if keep:test(each==date,'M89 finite_dates',(fam,t))
            determinate+=1;common+=keep and each;fleeting+=each and not date
    return row(89,'back finite_dates exhaustive fleeting','任意 3 时点关系与领受谓词，再遍历线性 4 时点上 3 人的记录和非末起点。有限试验不覆盖无穷反例。',
        '关系与记录或名单与起点',checked+determinate,backward_cases=checked,downward=backward,
        roster_cases=determinate,retained_and_concurrent=common,each_but_not_concurrent=fleeting)

def m90():
    checks=cases_total=chosen=0
    for i,e in product(subsets(4),repeat=2):
        transfer=all(not (i<=a) or e<=a for a in subsets(4))
        alternative=any(i<=a and e-a for a in subsets(4))
        test(transfer==(e<=i) and alternative==bool(e-i),'M90 quantifiers',(i,e))
        if i and i<=e:
            for a in subsets(4):
                if i<=a and e-a:
                    test(e&a and e-i,'M90 fixed',(i,e,a));chosen+=1
        checks+=1
    mixed=licensed=0
    for fam in subsets(8):
        sets=[subsets(3)[k] for k in fam]
        closed=0 in fam and all(p|q in sets for p,q in product(sets,repeat=2))
        for i,y in product(subsets(3),X3):
            common=any(i<=p and y not in p for p in sets)
            separate=all(any(x in p and y not in p for p in sets) for x in i)
            test((not common or separate) and (not closed or common==separate),'M90 finite union',(sets,i,y))
            cases_total+=1;mixed+=separate and not common;licensed+=closed
    return row(90,'fixed transfer positive_gap necessary finite_union not_shared','4 种做法上所有内外范围，遍历全部活动。另在 3 种做法上穷举允许表达的内容族、内层集合和一个测试点。',
        '范围对或内容族与测试条件',checks+cases_total,pairs=checks,fixed_instances=chosen,restricted=cases_total,
        with_empty_and_union=licensed,separate_only=mixed)

def m91():
    counts=sync=comp=first=second=only=0
    pairs=tuple(product(X3,repeat=2))
    ranks={frozenset((x,y) for x,y in pairs if noise[x]<=noise[y]) for noise in product(X3,repeat=3)}
    require(len(ranks)==13,'weak order count')
    for i,g in product(product(X3,repeat=3),repeat=2):
        lock=all((i[x]<i[y])==(g[x]<g[y]) for x,y in pairs)
        joint={(x,y) for x,y in pairs if i[x]<=i[y] and g[x]<=g[y]}
        comparable=all((x,y) in joint or (y,x) in joint for x,y in pairs)
        both={(x,y) for x,y in pairs if i[x]<i[y] and g[x]<g[y]}
        one={(x,y) for x,y in joint if i[x]<i[y] or g[x]<g[y]}
        backwards={(y,x) for x,y in joint}
        ok=True
        for q in ranks:
            counts+=1
            if not q&both:
                first+=1;ok&=q<=backwards
                test(all(i[y]<=i[x] or g[y]<=g[x] for x,y in q),'M91 one_grade',(q,i,g))
            if not q&one:
                second+=1
                test((q<=backwards)==comparable,'M91 second',(q,i,g))
        test(ok==lock,'M91 all_rankings',(i,g))
        if comparable:test(frozenset(backwards) in ranks and not backwards&one,'M91 realised',(i,g))
        sync+=lock;comp+=comparable;only+=comparable and not lock
    return row(91,'one_grade all_rankings second realised ties','3 份批评，两种指标各 3 级，外在声音遍历全部 13 种完全预序。',
        '指标与预序',counts,strict_both=first,strict_one=second,lockstep_profiles=sync,comparable_profiles=comp,comparable_not_lockstep=only)

def m92():
    positive=weak=checks=rels=source=only=0
    for r,w,s in product(subsets(3),subsets(3),[False,True]):
        permitted=[a for a in subsets(3) if a<=r and a<=w]
        no_case=all(s or not a for a in permitted)
        positive_rule=all(not a or s for a in permitted)
        test(no_case==positive_rule==(s or not (r&w)),'M92 criterion',(r,w,s))
        positive+=positive_rule;weak+=not s and not (r&w) and bool(r) and bool(w)
        checks+=1
    for v,w,q in product(relations(3,3),subsets(3),subsets(3)):
        crit=all(x not in w or y in q for x,y in v)
        licensed=lambda c:any(x in w and y in c for x,y in v)
        rule=all(not licensed(c) or q&c for c in subsets(3))
        test(crit==rule,'M92 witnesses',(v,w,q))
        rels+=1;source+=rule
    for a,b in product(subsets(3),repeat=2):
        only+=a<=b and bool(b) and not a
    require(only==7,'M92 all nonempty broad classes')
    return row(92,'exclusion positive negative decided witnesses empty_subclass','3 位观察者，两项个人条件和公共条件的全部赋值。再遍历 3 位可能的敬重者和目击关系。只模拟可判的经典情形。',
        '条件组合、目击关系及广狭类对',checks+rels+64,narrow_broad_pairs=64,profiles=checks,allowed=positive,each_separately=weak,source_cases=rels,
        source_licensed=source,strict_class_empty_broad_nonempty=only)

def m93():
    tests=old=valid=extra=0
    for k,j in [(1,1),(1,2),(2,1),(2,2),(2,3),(3,2)]:
        ps,ms=range(k),range(j)
        for f,c in product(relations(k,j),relations(j,k)):
            absorptive=all((a,n) in f for a,m in f for h,b in c for d,n in f if m==h and b==d)
            same=True
            for b in subsets(k):
                known=set(b)
                start={m for p,m in f if p in b}
                while True:
                    made={m for p,m in f if p in known}
                    step={p for m,p in c if m in made}
                    if step<=known:break
                    known|=step
                test(start<=made and (not made or b),'M93 roots',(f,c,b))
                same&=start==made;tests+=1;extra+=len(made-start)
            test(same==absorptive,'M93 collapse',(f,c))
            old+=1;valid+=same
    return row(93,'entrance no_start collapse relay','中间者、产物各 1 至 3 种，二者数目之积不超过 6。遍历两张关系表，分别检查每个起点集的有限闭包。',
        '两表与起点集',tests,pairs_of_tables=old,never_expands=valid,extra_targets=extra)

def m94():
    groups=0;cntr=[];samples=0;back=0
    for grants in product(X2,repeat=5):
        c=0;d=0
        for s,o,h,e,k in product(X2,repeat=5):
            rules=[s,not s or not o,not s or o or h,h==e,not k or not e]
            usable=all(not flag or rule for flag,rule in zip(grants,rules))
            samples+=1
            c+=bool(usable and k)
            d+=bool(usable and k and not h)
        groups+=1
        test((c==0)==all(grants),'M94 five rules',grants)
        test((d==0)==all(grants[:3]),'M94 extra paraphrase',grants)
        if sum(grants)==4:cntr.append(dict(omitted=['d6','p6','step','d1','a7'][grants.index(0)],countermodels=c))
        back+=d==0
    frame=0;blocked=0
    for r,here in product(subsets(3),X3):
        succeeds=True
        for p in subsets(3):
            absent=any(w not in p for w in r)
            test((not absent)==(r<=p),'M94 complement',(r,p))
            succeeds&=absent or here in p
            frame+=1;blocked+=int(not absent and here not in p and bool(r))
        test(succeeds==(here in r),'M94 transfer',(r,here))
    return row(94,'seventh first_proof shorter exact_support checklist unpack actual_test positive_test missed_now',
        '5 个许可位和 5 个句子位。另取 3 种情形，遍历可想范围、当前点和实例分布。只涵盖可判的情形。','许可与句子组合或情形组合',samples+frame,
        permission_sets=groups,valid_sets_with_extra_rule=back,single_deletion=cntr,frames_tested=frame,missed_now_nonempty=blocked)

def m95():
    checks=pairs=both=0;sep=0;up_only=0;unique_only=0
    for f,c in product(relations(2,3),repeat=2):
        full_f={y for y in X3 if all((a,y) in f for a in X2)}
        full_c={y for y in X3 if all((a,y) in c for a in X2)}
        limit=len(full_f&full_c)<=1
        inj=len({tuple((i,y) in c for i in X2) for y in X3})==3
        test(not inj or limit,'M95 separation',(f,c))
        sep+=inj
        for e in full_f&full_c:
            ok=all(e==x for x in full_f)
            lifted=all((i,x) in c for x in full_f for i in X2 if (i,x) in f)
            test(ok==(lifted and limit),'M95 all',(f,c,e))
            both+=ok
            up_only+=lifted and not limit
            unique_only+=limit and not lifted
            for x in full_f:
                if limit:
                    test((e==x)==(x in full_c),'M95 pair',(f,c,e,x))
                    pairs+=1
            checks+=1
    require(up_only and unique_only,'M95 nonvacuity')
    return row(95,'at_pair test_all stronger partial two_roles only_here',
        '2 种属性，3 个候选项，遍历全部 4096 对表达表和构成表。全称检验只计可作本质角色的锚点。','表对与合格锚点',checks,
        eligible_pairs_under_limit=pairs,all_valid=both,lift_only=up_only,limited_only=unique_only,globally_injective_tables_with_any_f=sep)

def m96():
    def learn(l,rs):
        return l.union(*(v for u,v in rs if u<=l))
    tables=one=stuck=two=0
    rs=list(product(subsets(3),repeat=2))
    for d,(a,u) in product(subsets(3),rs):
        h=learn(d,[(a,u)])
        test(learn(h,[(a,u)])==d|(u if a<=d else set()),'M96 one',(d,a,u))
        one+=1
    for d,r1,r2 in product(subsets(3),rs,rs):
        rules=r1,r2
        stages=[d]
        for _ in range(4):stages.append(learn(stages[-1],rules))
        final=stages[-1]
        test(all(a<=b for a,b in zip(stages,stages[1:])) and final==stages[3],'M96 convergence',stages)
        for bad in subsets(3):
            if bad&d or not bad or any(u&bad and not a&bad for a,u in rules):continue
            test(not (bad&final),'M96 barrier',(d,r1,r2,bad))
            stuck+=1
        for i in X3:
            if all(i not in u or i in a for a,u in rules):
                test((i in d)==(i in final),'M96 self',(d,r1,r2,i))
        tables+=1
        two+=bool(stages[2]-stages[1])
    return row(96,'one_rule later barrier needs_itself two_steps',
        '3 例，1 或 2 条有次序的原则，穷举初始根据、学习材料和可用范围，包括空集。',
        '带初始根据的规则表',one+tables,one_principle=one,two_principles=tables,nonempty_barriers=stuck,new_at_second_step=two)

def m97():
    checks=valid=nontrivial=0
    pre=[t for t in relations(3,3) if all((i,i) in t for i in X3)
        and all((i,j) not in t or (j,k) not in t or (i,k) in t for i,j,k in product(X3,repeat=3))]
    require(len(pre)==29,'M97 preorders')
    for t in pre:
        keep=[p for p in subsets(3) if all(i not in p or j in p for i,j in t)]
        for w,b,s in product(X3,subsets(3),subsets(3)):
            if w not in s:continue
            fragile=all(w not in p or b<=p or not s<=p for p in keep)
            reached=all(any((x,y) in t for x in s) for y in b)
            test(fragile==reached,'M97 limited',(w,b,s,t))
            if len(t)==3:test(fragile==(b<=s),'M97 full',(w,b,s))
            valid+=fragile;checks+=1
            nontrivial+=fragile and not b<=s and any(w in p and not b<=p for p in keep)
    require(nontrivial>0,'M97 no vacuity witness')
    return row(97,'criterion sufficient no_restriction constrained',
        '3 个情形，29 个带标号的自反传递关系，遍历当前点、一般范围和含当前点的同感受范围。对照所有保真的判断。',
        '关系与三项参数',checks,valid=valid,properly_restricted_with_a_real_failure=nontrivial)

def m98():
    pairs=all_ok=weak=maps=one=0
    def project(r):
        return ({x for x,k in r},{k for x,k in r})
    rs=relations(2,3)
    shelves={}
    for u in rs:
        a,b=project(u)
        shelves.setdefault((tuple(sorted(a)),tuple(sorted(b))),[]).append(u)
    for r,c in product(rs,repeat=2):
        a,b=project(c);ra,rb=project(r)
        same=shelves[tuple(sorted(a)),tuple(sorted(b))]
        actual=all(u<=r for u in same)
        test(actual==all((x,y) in r for x in a for y in b),'M98 rectangle',(r,c))
        weak+=a==ra and b==rb and not c<=r
        all_ok+=actual;pairs+=1
    def reads(f,g):
        return all(any(all((f[i] in q)==(g[i] in p) for i in X3)
            for q in subsets(3)) for p in subsets(3))
    for f,g in product(list(product(X3,repeat=3)),repeat=2):
        actual=reads(f,g)
        test(actual==all(f[i]!=f[j] or g[i]==g[j] for i,j in product(X3,repeat=2)),
            'M98 decisions',(f,g))
        one+=actual and not reads(g,f)
        maps+=1
    return row(98,'every_assignment reversed criterion witness dichotomy',
        '2 位主体，3 种内容，枚举符合相同两张名单的全部配对。另取 3 个例子，各语言有 3 个可能记号，枚举所有肯定问题和答案。',
        '两关系或两表示函数',pairs+maps,relation_pairs=pairs,universal=all_ok,same_margins_but_not_inside=weak,records=maps,strictly_one_way=one)

def m99():
    tests=single=0;sole=empty=0
    for A in subsets(5):
        for a in A:
            one=all(A-{x}=={a} for x in A-{a})
            test(one==(len(A)<=2),'M99 wrong item',(A,a))
            single+=one;empty+=len(A)==1
            for e in subsets(5):
                if a in e:continue
                test((A-e=={a})==((A-{a})<=e),'M99 list',(A,a,e))
                sole+=A-e=={a}
                tests+=1
    for p,q in product(subsets(5),repeat=2):
        test((p==q)==(set(range(5))-p==set(range(5))-q),'M99 duality',(p,q))
    return row(99,'affirmative stable record single binary triple',
        '5 个候选项，子集为允许范围，真答案在内且未被排除。另遍历 5 个问题的成对真值表。否定按普通二值补集。',
        '真答案及排除记录或两真值表',tests+1024,records=tests,identifying=sole,single_suffices=single,single_vacuous=empty)

def m100():
    entries=valid=nontrivial=pairs=0
    owner=(0,1)
    for who in product(X2,repeat=3):
        if len(set(who))<2:continue
        qualified=tuple(d for d in subsets(3) if all(any(who[a]==x for a in d) for x in X2))
        for r,m in product(subsets(2),relations(3,2)):
            def seen(d,e,M):
                return any(who[a]==owner[e] and (a,e) in M for a in d)
            always=all(seen(d,e,m) for d in qualified for e in r)
            all_local=all((a,e) in m for a in X3 for e in r if who[a]==owner[e])
            test(always==all_local,'M100 personal participation',(who,r,m))
            entries+=1;valid+=always
            nontrivial+=not always and any(all(seen(d,e,m) for e in r) for d in qualified)
            for n in relations(3,2):
                lhs=all(not seen(d,e,m) or seen(d,e,n) for e in r for d in subsets(3))
                rhs=all((a,e) in n for a,e in m if e in r and who[a]==owner[e])
                test(lhs==rhs,'M100 reflection',(who,r,m,n))
                pairs+=1
    return row(100,'person_to_event reflect distinct',
        '2 位合资格主体各有 1 项感情，3 种活动的归属覆盖两人，遍历感情范围以及所有参与表和反思表。',
        '归属及活动表或双表',entries+pairs,formation=entries,formation_forced=valid,
        formation_dependent_on_selection=nontrivial,reflection_tests=pairs)

def m101():
    tests=active=escapes=0
    for u,c in product(subsets(3),relations(3,3)):
        internal=all(y in u for y,x in c if x in u)
        for clock in product(X3,repeat=3):
            tests+=1
            links={(y,x) for y,x in c if x in u and clock[y]<clock[x]}
            if not all(any(x==a for y,x in links) for a in u):continue
            test(not internal or not u,'M101 no_first',(u,c,clock))
            active+=bool(u)
            for a in u:
                reached={a}
                while True:
                    more=reached|{y for y,x in links if x in reached}
                    if more==reached:break
                    reached=more
                test(any(y not in u and clock[y]<clock[a] for y in reached),'M101 escape',(u,c,clock,a))
                escapes+=1
    require(active and escapes,'M101 no active narrow sample')
    return row(101,'earlier escape no_first narrower',
        '3 次活动，任意受检子集和检查关系，时刻标为 0、1、2，允许同时。',
        '受检集、关系、时间表',tests,nonempty_screened=active,active_chains=escapes)

def m102():
    # Use all monotone deflationary maps on a two-atom powerset.
    def le(a,b):return a&b==a
    fs=[f for f in product(X4,repeat=4) if all(le(f[x],x) for x in X4)
        and all(not le(x,y) or le(f[x],f[y]) for x,y in product(X4,repeat=2))]
    steps=settled=skip=counter=idemp=0
    for f,g in product(fs,repeat=2):
        turn=lambda x:g[f[x]]
        family=[f,g]
        def fixed(x):return f[x]==x==g[x]
        is_idemp=all(t[t[x]]==t[x] for t in family for x in X4)
        invariant=all(turn(s[x])==turn(x) for s in family for x in X4)
        all_steps=True
        for x in X4:
            z=turn(x);steps+=1
            test(le(z,x) and ((z==x)==fixed(x)),'M102 fixed',(f,g,x))
            reachable={x}
            for _ in range(4):reachable|={s[y] for y in reachable for s in family}
            ok=all(turn(y)==z for y in reachable)
            all_steps&=ok;skip+=ok
            if fixed(z):
                settled+=1
                test(ok,'M102 skip',(f,g,x))
            elif not ok:
                counter+=1;idemp+=is_idemp
            limit=x
            for _ in range(x.bit_count()):limit=turn(limit)
            test(fixed(limit) and all(le(w,limit) for w in X4 if le(w,x) and fixed(w)),
                'M102 terminating',(f,g,x))
        test(all_steps==invariant,'M102 singleton',(f,g))
    require(idemp>0,'M102 counterexample expected')
    return row(102,'singleton below ordered fixed invariant greatest skip terminates pair',
        '两个标记的幂集，穷举保包含且不增的两条有序操作和各起点。用可达闭包核对任意长度的前缀。',
        '两张函数表及起点',steps,operators=len(fs),stable_after_one_round=settled,
        prefix_never_matters_at_input=skip,changed=counter,changed_even_with_idempotent_steps=idemp)

def m103():
    # Read terminal evidence as a set of event numbers. Subject names never
    # enter that set. Compare all histories within each report class.
    from collections import defaultdict
    total=tables=classes=mixed=full=shifts=0
    by_step={}
    for size in (1,2,3):
        for R in relations(size,size):
            tables+=1
            for n in range(5):
                groups=defaultdict(set)
                accepts=[True]*size
                for b in product(range(size),repeat=n+1):
                    reports=[{0}]
                    for j in range(1,n+1):
                        reports.append({j}|(reports[-1] if (b[j-1],b[j]) in R else set()))
                    x=b[-1]
                    s=(x,x) in R
                    active=all(p in R for p in zip(b,b[1:]))
                    complete=len(reports[-1])==n+1
                    fixed=len(set(b))==1
                    groups[x,tuple(sorted(reports[-1]))].add(fixed)
                    if complete and not fixed:accepts[x]=False
                    test((0 in reports[-1])==active==complete,'M103 first/record',(R,b))
                    test(not fixed or not s or complete,'M103 keeps',(R,b))
                    if n==1:test((0 in reports[-1])==(b in R),'M103 previous',(R,b))
                    if n and len(set(b[1:]))==1 and s and (b[0],x) in R:
                        test(all(a==set(range(j+1)) for j,a in enumerate(reports)),
                            'M103 receives',(R,b))
                        shifts+=int(b[0]!=x)
                    if n>=2 and len(set(b[1:]))==1 and (not s or (b[0],x) in R):
                        test(reports[-1]==(set(range(n+1)) if s else {n}),'M103 masked',(R,b))
                    total+=1;full+=int(complete)
                classes+=len(groups)
                ambiguous=Counter(x for (x,report),a in groups.items() if len(a)>1)
                mixed+=sum(ambiguous.values())
                for x in range(size):
                    s=(x,x) in R
                    iso=all(y==x or (y,x) not in R for y in range(size))
                    test(not iso or accepts[x],'M103 back',(R,n,x))
                    if n and s:test(accepts[x]==iso,'M103 guarantee',(R,n,x))
                    if n==0:expect=True
                    elif n==1:expect=all(y==x or s!=((y,x) in R) for y in range(size))
                    else:expect=all(y==x or (s and (y,x) not in R) for y in range(size))
                    discern=ambiguous[x]==0
                    test(discern==expect,'M103 discern',(R,n,x))
                    if n>=2 and not s:test(discern==(size==1),'M103 interruption',(R,n,x))
                    if size==2 and R=={(0,1),(1,0)}:test(discern==(n<=1),'M103 sharp',(n,x))
                    counts=by_step.setdefault(n,[0,0])
                    counts[0]+=1;counts[1]+=int(discern)
    require(mixed and shifts,'M103 missing controls')
    return row(103,'first record back keeps receives guarantee indistinguishable masked transport exact_reading interruption previous one_change sharp',
        '1 至 3 位承担者，全部二元关系、0 至 4 次过渡的所有历史。按末位和最终认领的时刻集分组比较。',
        '关系及非空承担者列',total,relations=tables,complete_reports=full,nonconstant_complete_shifts=shifts,
        report_classes=classes,ambiguous_classes=mixed,ends_and_discernible_by_step=by_step)

def main():
    out=[];decls=declarations(read(ROOT/'LittleLogic3.lean'))
    for fn in (m07,m70,m72,m73,m74,m75,m76,m77,m78,m79,m80,m81,m82,m83,m84,m85,m86,m87,m88,m89,m90,m91,m92,m93,m94,m95,m96,m97,m98,m99,m100,m101,m102,m103):
        item=fn()
        require(all(n in decls for n in item['theorems']),item['model']+' names')
        require(item['checked']>0,item['model'])
        out.append(item)
        print(item['model'],item['checked'],flush=True)
    dump(EV/'finite-tests.json',dict(tool_sha256=digest(Path(__file__).read_bytes()),
        source_sha256=digest((ROOT/'LittleLogic3.lean').read_bytes()),tests=out,
        limit='手工另写的有限版规约，以有限枚举核对。未自动提取 Lean 的语义，不能代替定理、无穷域证明或原文解释。各项的计数单位不同。'))
if __name__=='__main__':main()
