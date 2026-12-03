"""Choose norm-27 frames with an extremal first output throughout the sorted cone."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path

spec=spec_from_file_location('cones', Path(__file__).with_name('even-cones.py'))
cones=module_from_spec(spec); spec.loader.exec_module(cones)
dot=cones.dot


def select():
    d=27
    face=next(cones.triangles(1))
    left={(v,r) for v in product(range(1,16,2),repeat=3) for r in (11,19)
          if (d*d*dot(v,v)-r)%32==0}
    options=[]
    for raw in cones.frames.matrices(d):
        for which in range(3):
            mat=(raw[which],raw[(which+1)%3],raw[(which+2)%3])
            p,q,r=[[dot(row,v) for v in face] for row in mat]
            lower=cones.squared_le(p,q) and cones.squared_le(p,r)
            upper=cones.squared_le(q,p) and cones.squared_le(r,p)
            if not (lower or upper):continue
            bucket=set()
            for v,shift in left:
                sq=[dot(t,v)**2%32 for t in mat]
                if sq[0]<16 and min(sq[1:])>=16 and sum(e%16 for e in sq)==shift:
                    bucket.add((v,shift))
            options.append((mat,lower,bucket))
    result=[]
    while left:
        mat,lower,hit=max(options,key=lambda t:len(left & t[2]))
        if not left & hit:raise ArithmeticError('uncovered')
        result.append((mat,lower)); left-=hit
    return result


if __name__=='__main__':
    for mat,lower in select():
        print('min' if lower else 'max', *mat)
