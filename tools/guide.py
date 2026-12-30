"""Build the public reading guide from the release data."""
from common import *
import argparse

def make():
    questions=table(DATA/'sections.csv')
    lines={r['uid']:r for r in table(DATA/'coverage.csv')}
    old=declarations(read(ROOT/'HegelCommunity.lean'))
    new=declarations(read(ROOT/'LittleLogic3.lean'))
    variables={r['id']:r for r in table(DATA/'logic.csv')}
    flips={r['id']:r for r in table(DATA/'one-flip.csv')}
    saved={r['id']:r for r in table(DATA/'sensitivity.csv')}
    dst=ROOT/'guide'
    pages={}
    for part,i,j in [('导论',1,18),('预备概念',19,83),('存在论',84,111),('本质论',112,159),('概念论',160,244)]:
        rs=questions[i-1:j]
        require(all(r['part']==part for r in rs),part)
        out=[f'# {part} · §§{i}–{j}', '[研究首页](../README.md) · [讨论](../DISCUSSION.zh.md) · [原典校读](../docs/index.md)',
            '每节列一个选定问题。标记对应这一读法，另列的试验不改变首轮判定。每个字母只在本题中有定义。下列 1 表示真，0 表示假。']
        for status in ['成立','反例','待判']:
            xs=[int(r['section']) for r in rs if r['status']==status]
            out.append('**'+status+' · '+str(len(xs))+'**　'+'　'.join(f'[§{n}](#s{n:03})' for n in xs))
        for q in rs:
            n=int(q['section']);tag='S%03d'%n
            line=lines[q['uid']]
            intro=f"**§{n}　{q['status']}**　{q['kind']}　·　{q['uid']}　·　[1830 年印本 {line['pages'].replace(' ','、')} 页]({line['url']})"
            if q['primary']:
                t=q['primary']
                intro+=f'　·　[{t}](../HegelCommunity.lean#L{old[t]})'
            out+=['## '+tag,intro,q['reading']]
            if q['mapping']:out.append(q['mapping'])
            if q['formula']:
                r=variables[tag]
                out.append('`'+q['formula']+'`')
                note=f"按 `{r['variables']}` 排列，满足前提的赋值有 {r['satisfies']} 组，其中 {r['false_goal']} 组使结论为假。"
                if tag in flips:
                    w=flips[tag]
                    note+=f"只改 `{w['flipped']}`，由 `{w['zero']}` 到 `{w['one']}`，结论从 {w['goal_zero']} 变为 {w['goal_one']}。"
                elif r['negative']:
                    note+=f"反例为 `{r['negative']}`，结论同真例为 `{r['positive']}`。结论的每个字母在前提中都已出现。"
                if saved[tag]['deletable']:
                    note+='可单独删去的前提编号为 '+saved[tag]['deletable']+'。'
                out.append(note)
            if q['alternative']:
                alt='A%03d'%n
                change='改动前提' if variables[tag]['code'].split(':')[1]==variables[alt]['code'].split(':')[1] else '改动结论'
                out.append(f"**[{alt}](../HegelCommunity.lean#L{old['Grid.'+alt]})　{change}　{q['revised_result']}**　"+q['alternative']+'　`'+q['revised_formula']+'`')
            out.append('**解释边界**　'+line['boundary'])
            if line['named_refs']:
                out.append('同一行的后续试验　'+' · '.join(f'[{k}](../LittleLogic3.lean#L{new[k]})' for k in line['named_refs'].split()))
            if (ROOT/('docs/T%03d.md'%n)).is_file():
                out.append('[查看本节校读](../docs/T%03d.md)'%n)
        pages[dst/(f'{i:03}-{j:03}.md')]='\n\n'.join(out)+'\n'
    return pages

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--write',action='store_true')
    args=a.parse_args()
    for name,s in make().items():
        if args.write:
            name.parent.mkdir(exist_ok=True)
            save(name,s)
        require(read(name)==s,name)
    print('244 entries checked')
