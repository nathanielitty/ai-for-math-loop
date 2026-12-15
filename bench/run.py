#!/usr/bin/env python3
"""Generate deterministic instances, run independent processes, check tours."""
from pathlib import Path
from fractions import Fraction
from statistics import median
import argparse,csv,gzip,hashlib,json,os,platform,random,subprocess,sys,urllib.request
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tests'))
from check import encode,validate
SOLVERS=['pool3','pool4','hk','stoian','memo','enumerate']
HK=['hk','stoian','memo']
URL='https://comopt.ifi.uni-heidelberg.de/software/TSPLIB95/atsp/br17.atsp.gz'
SHA='c7c2d57154aab6204aa6e4c07ff48a0857a014cfb4009c690d77bfe84fe677f1'
def graph(n,d,seed):
    r=random.Random(1267+seed+n*10)
    cycle=list(range(n));r.shuffle(cycle)
    succ=dict(zip(cycle,cycle[1:]+cycle[:1]))
    a=[[None]*n for _ in range(n)]
    for i in range(n):
        for j in [succ[i]]+r.sample([x for x in range(n) if x!=i and x!=succ[i]],d-1):
            a[i][j]=r.randrange(1024)
    return a
def instances(args):
    for n in ([6] if args.quick else [5,6,7,8]):
        for i in range(1 if args.quick or n==8 else 5):
            yield 'dense',i,graph(n,n-1,i)
    for n in ([12] if args.quick else [12,16,18,20,22]):
        for i in range(1 if args.quick else 5):
            yield 'sparse3',i,graph(n,3,i)
    if args.quick:return
    if not args.skip_tsplib:
        raw=args.br17.read_bytes() if args.br17 else urllib.request.urlopen(URL,timeout=20).read()
        if hashlib.sha256(raw).hexdigest()!=SHA:raise ValueError('TSPLIB br17 checksum')
        vals=list(map(int,gzip.decompress(raw).decode().split('EDGE_WEIGHT_SECTION')[1].split()[:289]))
        yield 'br17',0,[vals[i*17:i*17+17] for i in range(17)]
def summary(rows,path):
    columns=['family','n','cases','both_complete','pool3_wins','pool4_wins']+SOLVERS+['best_hk','ratio3','ratio4']
    with path.open('w') as f:
        w=csv.DictWriter(f,fieldnames=columns);w.writeheader()
        for category,n in dict.fromkeys((t['family'],t['n']) for t in rows):
            g=[t for t in rows if t['family']==category and t['n']==n]
            ok=[t for t in g if t['pool3'] and t['pool4']]
            r=dict(family=category,n=n,cases=len(g),both_complete=len(ok))
            for mode in SOLVERS+['best_hk']:
                vals=[t[mode] for t in g if t[mode] is not None]
                r[mode]=median(vals) if len(vals)==len(g) else None
            for mode in ['pool3','pool4']:
                ok=[t for t in g if t[mode]]
                r[mode+'_wins']=sum(t[mode]<t['best_hk'] for t in ok) if ok else None
                r['ratio'+mode[-1]]=round(median(t[mode]/t['best_hk'] for t in ok),3) if ok else None
            w.writerow(r)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--binary',type=Path,default=Path('atsp'))
    ap.add_argument('--out',type=Path,default=Path('run'))
    ap.add_argument('--cpu',type=int)
    ap.add_argument('--br17',type=Path,help='local copy of original br17.atsp.gz')
    ap.add_argument('--skip-tsplib',action='store_true')
    ap.add_argument('--quick',action='store_true')
    args=ap.parse_args()
    if args.cpu is not None:os.sched_setaffinity(0,{args.cpu})
    binary=args.binary.resolve(); out=args.out
    out.mkdir(exist_ok=True,parents=True)
    if (out/'raw.jsonl').exists():raise FileExistsError('choose a fresh --out directory')
    info={'platform':platform.platform(),'cpu':next((s.split(':')[-1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if 'model name' in s),'unknown'),
          'affinity':sorted(os.sched_getaffinity(0)), 'python':sys.version,'tsplib_url':URL,
          'binary_sha256':hashlib.sha256(binary.read_bytes()).hexdigest(),
          'sources':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(Path('src').glob('*'))},
          'g++':subprocess.check_output(['g++','--version'],text=True).splitlines()[0]}
    (out/'environment.json').write_text(json.dumps(info,indent=2)+'\n')
    rows=[];rand=random.Random(20261214)
    with (out/'raw.jsonl').open('w') as log:
        for label,i,a in instances(args):
            data=encode(a);n=len(a)
            row=dict(family=label,n=n,case=i)
            times=22 if n<=6 else 6
            order=SOLVERS.copy(); rand.shuffle(order)
            status={}; answers=[]
            for mode in order:
                seed=20261214+i
                rec={'label':label,'case':i,'n':n,'mode':mode,'input_sha256':hashlib.sha256(data.encode()).hexdigest()}
                try:
                    proc=subprocess.run([binary,mode,str(times)],input=data,text=True,capture_output=True,
                                  timeout=30,env={**os.environ,'ATSP_SEED':str(seed)})
                    if proc.returncode:
                        if proc.returncode!=2 or not any(x in proc.stderr for x in ('capacity','limit','cap')):
                            raise RuntimeError((rec,proc.stderr))
                        rec['error']=proc.stderr.strip()
                    else:
                        response=json.loads(proc.stdout)
                        assert response['solver']==mode and len(response['ns'])==times
                        val=validate(a,response)
                        assert val is not None
                        if label=='br17':assert val==39
                        answers.append(val);rec['result']=response
                        row[mode]=median(response['ns'][1:])
                        if mode=='enumerate':row['tours']=response['family']
                except subprocess.TimeoutExpired:
                    rec['error']='timeout after 30 s'
                if 'error' in rec:
                    status[mode]=rec['error'];row[mode]=None
                log.write(json.dumps(rec)+'\n');log.flush()
            if len(set(answers))!=1 or any(row[k] is None for k in HK):
                raise RuntimeError((row,status,answers))
            row['best_hk']=min(row[k] for k in HK)
            row['cost']=str(answers[0]);row['status']=json.dumps(status,sort_keys=True)
            rows.append(row)
            print(label,n,i,row.get('tours'),*(row[k] for k in SOLVERS),status,flush=True)
    with (out/'cases.csv').open('w') as f:
        w=csv.DictWriter(f,fieldnames=['family','n','case','cost','tours']+SOLVERS+['best_hk','status'])
        w.writeheader();w.writerows(rows)
    summary(rows,out/'summary.csv')
if __name__=='__main__':main()
