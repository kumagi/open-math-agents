"""Check sorted odd-median coverage on a rational triangular grid of directions."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from sys import argv

spec=spec_from_file_location("frames",Path(__file__).with_name("choose-dilations.py"))
frames=module_from_spec(spec);spec.loader.exec_module(frames)
dot=frames.dot


def triangles(h):
    for y in range(h):
        for x in range(y+1):
            a,b,c=(x,y,h),(x,y+1,h),(x+1,y+1,h)
            yield (a,b,c)
            if x<y:
                yield (a,(x+1,y,h),c)


def squared_le(a,b):
    # a and b are the row values at the three generators of a cone.
    minus=[y-x for x,y in zip(a,b)]
    plus=[y+x for x,y in zip(a,b)]
    return (min(minus)>=0 and min(plus)>=0) or (max(minus)<=0 and max(plus)<=0)


def check(d,h,detail=False):
    mats=frames.matrices(d)
    for matrix in mats:
        columns=list(zip(*matrix))
        for i in range(3):
            for j in range(3):
                assert dot(columns[i],columns[j]) == (d*d if i==j else 0)
    faces=list(triangles(h))
    assert len(faces)==h*h
    all_faces=(1<<len(faces))-1
    cover={}
    for j,mat in enumerate(mats):
        masks=[0,0,0]
        for i,face in enumerate(faces):
            val=[[dot(row,point) for point in face] for row in mat]
            for k in range(3):
                other=[u for u in range(3) if u!=k]
                if all(squared_le(val[k],val[u]) for u in other) or all(squared_le(val[u],val[k]) for u in other):
                    masks[k]|=1<<i
        for k,mask in enumerate(masks):
            cover[j,k]=mask
    all_valid=[]
    for r in (3,11,19,27):
        tested=0;failed=0
        for v in product(range(1,16,2),repeat=3):
            if (d*d*dot(v,v)-r)%32:continue
            tested+=1
            mask=0
            for j,mat in enumerate(mats):
                sq=[dot(row,v)**2%32 for row in mat]
                if sum(t%16 for t in sq)!=r:continue
                even=[k for k,t in enumerate(sq) if t<16]
                if len(even)==1:
                    mask |= cover[j,even[0]]
                    if mask==all_faces:break
            if mask!=all_faces:failed+=1
        if failed==0:all_valid.append(r)
        if detail:print('shift',r,'classes',tested,'failures',failed)
    print('scale',d,'grid',h,'matrices',len(mats),'valid shifts',all_valid,flush=True)
    return all_valid


if __name__=='__main__':
    if len(argv)==1:
        for d,h,shifts in [(9,16,[11,19]),(17,4,[19]),(27,1,[11,19]),(45,4,[3,11,19,27])]:
            assert check(d,h)==shifts
    else:
        for d in map(int,argv[2:]):
            check(d,int(argv[1]))
