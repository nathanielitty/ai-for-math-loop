#!/usr/bin/env python3
"""Independent rational permutation oracle and differential checks."""
import argparse,itertools,json,random,subprocess,os
from fractions import Fraction
from collections import Counter
from pathlib import Path

MODES='hk tensor stoian memo enumerate pool3 pool4'.split()
def encode(a):
    return str(len(a))+'\n'+'\n'.join(' '.join('x' if x is None else str(x) for x in r) for r in a)+'\n'
def score(a,t):
    if len(t)==1: return 0
    return sum(a[x][y] for x,y in zip(t,t[1:]+t[:1]))
def oracle(a):
    def valid(t):
        return all(a[x][y] is not None for x,y in zip(t,t[1:]+t[:1]))
    if len(a)==1:return 0
    return min((score(a,t) for p in itertools.permutations(range(1,len(a)))
                if valid(t:=(0,)+p)),default=None)
def validate(a,x):
    t=x['tour']
    if x['cost'] is None:
        assert t==[]
        return None
    assert t[0]==0 and sorted(t)==list(range(len(a)))
    assert score(a,t)==Fraction(x['cost'])
    return Fraction(x['cost'])
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('binary',type=Path)
    ap.add_argument('--quick',action='store_true')
    args=ap.parse_args()
    binary=args.binary.resolve()
    counts=Counter()
    rng=random.Random(20261214)
    def check(a,brute=True,force_pool=False):
        data=encode(a); n=len(a)
        val=oracle(a) if brute else None
        for mode in MODES:
            if mode in ['enumerate','pool3','pool4'] and n>7 and not force_pool:continue
            res=subprocess.run([binary,mode],input=data,capture_output=True,text=True,timeout=20)
            if res.returncode:raise ValueError((mode,data,res.stderr))
            x=json.loads(res.stdout)
            v=validate(a,x)
            if not brute and mode=='hk':val=v
            assert v==val,(mode,x,val,data)
            counts[mode]+=1; counts[x['width']]+=1
            counts['pool steps']+=x['pool_steps']
            counts['unsampled hits']+=x['unsampled']
        counts['graphs']+=1
        if brute:counts['bruteforce']+=1
    if not __debug__:raise RuntimeError("run without -O")
    check([[None]])
    check([[None,-5],[3,None]])
    check([[None,None],[1,None]])
    for n in [4,6,7,10]:
        check([[0 if i!=j else None for j in range(n)] for i in range(n)],n<9)
        check([[i-j if i//2==j//2 and i!=j else None for j in range(n)] for i in range(n)],n<9,True)
    for k in range(20 if args.quick else 230):
        n=rng.randrange(2,9)
        def cost(i,j):
            if i==j or rng.random()>[.22,.52,.85,1][k%4]: return None
            v=rng.randint(-12,17)
            if k%6==0:return Fraction(v,rng.choice([2,3,7,23]))
            if k%6==1:return Fraction(v*2**101+1,rng.choice([17,29,37]))
            if k%6==2:return v*2**33
            if k%6==3:return rng.randrange(2)
            return v
        check([[cost(i,j) for j in range(n)] for i in range(n)])
    for k in range(4 if args.quick else 64):
        n=rng.randint(9,15)
        a=[[rng.randint(-2000,2000) if i!=j and rng.random()<(.2,.5,1)[k%3] else None
            for j in range(n)] for i in range(n)]
        check(a,False)
    n=12
    check([[2**110+17*i if j==(i+1)%n else None for j in range(n)] for i in range(n)],False,True)
    # Sparse masks past the first word of packed counters. Compare both
    # pool constructions to independently tabulated Held-Karp.
    for n in range(8,17):
        for d in [2,3]:
            A=[[None]*n for _ in range(n)]
            for i in range(n):
                for j in [(i+1)%n]+rng.sample([j for j in range(n) if j!=i and j!=(i+1)%n],d-1):
                    A[i][j]=rng.randint(-100,100)
            check(A,n==8,True)
    # Exercise the residual search under multiple proposal orders.
    reg=Path(__file__).with_name("regression7.txt").read_text()
    for seed in range(3 if args.quick else 12):
        res=subprocess.check_output([binary,"pool3"],input=reg,text=True,
              env={**os.environ,"ATSP_SEED":str(seed)},timeout=20)
        assert json.loads(res)["cost"]=="-283467841536"
        counts["seed replays"]+=1
    for bad in ['0','2 x 1/0 3 x','2 x 2 x','1 0 0']:
        assert subprocess.run([binary,'pool3'],input=bad,text=True,capture_output=True).returncode==2
    print('PASS',dict(counts))
if __name__=='__main__':main()
