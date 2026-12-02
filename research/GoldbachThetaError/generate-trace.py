"""Generate integer certificates and Lean modules for the finite scalar estimate."""
from bisect import bisect_right
from math import gcd, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUTPUT = HERE / 'power'
LIMIT = 5_000_000
SCALE = 16_000_000_000
PER_MODULE = 12

def log_bounds(v):
    k = (v**16).bit_length()-1
    return k*693147180, (k+1)*693147181

def bounds(s):
    return '⟨' + ', '.join(map(str,s)) + '⟩'

def header(module):
    return f'import {module}\nnamespace GoldbachPrimeBlocks\nset_option maxRecDepth 50000\nset_option maxHeartbeats 0\n\n'

def render(name, lines):
    (OUTPUT / (name+'.lean')).write_text('\n'.join(lines)+'\nend GoldbachPrimeBlocks\n')

def chain(names):
    if len(names) == 1:
        return names[0]
    middle = len(names)//2
    return f'(span_trans {chain(names[:middle])} {chain(names[middle:])})'

def main():
    OUTPUT.mkdir(exist_ok=True)
    sieve = bytearray([1])*(LIMIT+1)
    sieve[:2] = bytes(2)
    for i in range(2,isqrt(LIMIT)+1):
        if sieve[i]:
            sieve[i*i::i] = bytes((LIMIT-i*i)//i+1)
    primes = [i for i in range(2,LIMIT+1) if sieve[i]]
    def prim(a,b):
        return prod(primes[bisect_right(primes,a):bisect_right(primes,b)])
    def advance(s,b):
        a,lo,hi = s
        dl,du = log_bounds(prim(a,b))
        return b,lo+dl,hi+du
    weights = [0]
    for d in range(1,isqrt(LIMIT)+1):
        add = 0
        if d>=2 and d%2:
            phi = sum(gcd(d,x)==1 for x in range(1,d+1))
            add = log_bounds(d)[1]//phi+1
        weights.append(weights[-1]+add)

    lines=[header('FiniteTracePower'), 'theorem wheel2 : 2 = primorial 2 := primorial_two.symm']
    wheel=2
    for b,t in [(2,7),(7,47),(47,2236)]:
        wheel *= prim(b,t)
        lines.append(f'def wheelValue{t} : ℕ := {wheel}')
        lines.append(f'theorem wheel{t} : wheelValue{t} = primorial {t} :=\n'
                     f'  next_wheel wheel{b} (by decide) (by decide) (by decide) (by decide +kernel)\n')
    s=(2236,*log_bounds(wheel))
    lines.append(f'theorem start2236 : ({bounds(s)} : Bounds).valid :=\n'
                 '  initial_bounds wheel2236 (by decide +kernel) (by decide +kernel)')
    while s[0]<50000:
        u=advance(s,min(s[0]+1024,50000))
        lines.append(f'theorem start{u[0]} : ({bounds(u)} : Bounds).valid :=\n'
                     f'  seed_step (s := {bounds(s)}) (len := {u[0]-s[0]}) wheel2236 (by decide) '
                     f'(by decide) (by decide) (by decide +kernel) start{s[0]}')
        s=u
    root=s
    render('FiniteSeed',lines)
    rows=[]
    while s[0] < LIMIT:
        a=s[0]; b=min(a+8192,LIMIT)
        while True:
            w=weights[isqrt(b//isqrt(isqrt(a)))]
            mid=s; count=0; covered=True
            while mid[0]<b:
                u = advance(mid, min(b, mid[0]+max(8,mid[0]//2500)))
                x,l,h=mid; y,L,H=u
                if max(24*y*SCALE*w-24*l*w,24*H*w-24*x*SCALE*w)>x*SCALE**2:
                    covered=False
                    break
                count += 1; mid=u
            if covered: break
            if b<=a+1: raise ArithmeticError((s,b,w))
            b=a+(b-a)//2
        rows.append((s,mid,w,count))
        s=mid
    max_d=max(isqrt(b[0]//isqrt(isqrt(a[0]))) for a,b,_,_ in rows)
    weights_proof=[header('FiniteSeed'), 'theorem wt0 : weightBound 0 = 0 := rfl']
    for i in range(1,max_d+1):
        weights_proof.append(f'theorem wt{i} : weightBound {i} = {weights[i]} := weight_tick wt{i-1} (by decide +kernel)')
    render('FiniteWeights',weights_proof)
    modules=[]; names=[]
    for j in range(0,len(rows),PER_MODULE):
        name=f'FinitePart{j//PER_MODULE:03d}'
        block=rows[j:j+PER_MODULE]
        inputs=[header('FiniteWeights')]
        parts=[]
        for start,end,w,num in block:
            f=f'cert{start[0]}'
            parts.append(f)
            ds=isqrt(end[0]//isqrt(isqrt(start[0])))
            mid=start[0]; trace=[]
            while mid<end[0]:
                y=min(end[0],mid+max(8,mid//2500))
                trace.append(f'({y},{(prim(mid,y)**16).bit_length()-1})')
                mid=y
            data='['+','.join(trace)+']'
            inputs.append(f'private theorem {f} : Span {bounds(start)} {bounds(end)} :=\n'
              f'  span_trace (rows := {data}) wheel2236 (by decide) (by decide) (by decide)\n'
              f'    (weight_at (by decide +kernel) wt{ds}) (by decide +kernel)\n')
        lemma=f'span{j//PER_MODULE:03d}'
        names.append(lemma); modules.append(name)
        inputs.append(f'theorem {lemma} : Span {bounds(block[0][0])} {bounds(block[-1][1])} :=\n  {chain(parts)}')
        render(name,inputs)
    inputs=['\n'.join(f'import {name}' for name in modules),'namespace GoldbachPrimeBlocks',
        f'theorem finite_span : Span {bounds(root)} {bounds(s)} :=\n  {chain(names)}',
        'theorem checked_finite (n : ℕ) (ha : 50000 < n) (hb : n ≤ 5000000) : target n :=\n'
        '  (finite_span start50000).2 n ha hb',
        '#print axioms checked_finite']
    render('FiniteAll',inputs)
    print('shards',len(rows),'modules',len(modules),'intervals',sum(r[3] for r in rows))
if __name__=='__main__':
    main()
