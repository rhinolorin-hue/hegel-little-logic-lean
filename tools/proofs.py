"""Recheck both Lean files with per-theorem axiom queries. Writes evidence/."""
from common import *
from concurrent.futures import ThreadPoolExecutor
import argparse,shutil

def verify(v,lean):
    src=ROOT/('HegelCommunity.lean' if v=='v2' else 'LittleLogic3.lean')
    stats=axiom_audit(lean,src,v)
    require(stats['lean']==VERSION and (stats['theorems'],stats['axiom_counts']['no axioms'])==
            ((1139,1130) if v=='v2' else (675,674)),v)
    dump(EV/(v+'-summary.json'),stats)
    print(v,stats['theorems'],stats['axiom_counts'],flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('lean',nargs='?',default='lean')
    ap.add_argument('--jobs',type=int,choices=[1,2],default=1)
    args=ap.parse_args()
    lean=Path(shutil.which(args.lean) or args.lean).resolve()
    require(check_exe(lean)==VERSION,VERSION)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures=[pool.submit(verify,v,lean) for v in ['v2','v3']]
        for f in futures:f.result()
