"""Build an explicit consecutive block excluding the largest square floors."""
from hashlib import sha256
from math import gcd, isqrt

WEIGHTS = ((1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,8),(1,9),(2,2),(2,3))


def merge(a, m, b, k):
    assert gcd(m,k) == 1
    return a+m*((b-a)*pow(m,-1,k) % k), m*k


def prime(p):
    return p >= 2 and all(p % d for d in range(2,isqrt(p)+1))


def build(width, depth, forms):
    entries = [(b,c,j,i,r) for b,c in forms for j in range(width)
               for i in range(depth)
               for r in sorted({b*x+c*y for x in (1,9) for y in (1,9)})]
    # Greedily choose a residue killing as many unresolved tests as possible.
    residual = set(range(len(entries)))
    a,m = 0,1
    used = []
    p = 2
    while residual:
        p += 1
        if not prime(p):
            continue
        square = p*p
        options = {}
        inverse = pow(16,-1,square)
        for k in sorted(residual):
            b,c,j,i,r = entries[k]
            if pow((-b*c)%p,(p-1)//2,p) != p-1:
                continue
            u = 1-2*i
            base = ((u*u-u*u%16-r-16*j)*inverse) % square
            # Set the target equal to p modulo p^2.
            value = (base+p*inverse)%square
            options.setdefault(value,[]).append(k)
        if not options:
            continue
        value, bucket = max(options.items(),key=lambda kv:len(kv[1]))
        a,m = merge(a,m,value,square)
        residual.difference_update(bucket)
        used.append((p,bucket))

    root = 16*m+1
    top = root*root//16
    n = top+a
    assert (root+2)**2//16 > n+width-1 and top<=n
    for p,bucket in used:
        for k in bucket:
            b,c,j,i,r = entries[k]
            t = (root-2*i)**2//16
            target = 16*(n+j-t)+r
            assert target>0 and target%p == 0 and target%(p*p) != 0
            assert pow((-b*c)%p,(p-1)//2,p) == p-1
    digest = sha256(n.to_bytes((n.bit_length()+7)//8,'big')).hexdigest()
    print(f"width={width} depth={depth} forms={len(forms)} tests={len(entries)} primes={len(used)} "
          f"n_bits={n.bit_length()} sha256_unsigned_big_endian={digest}")
    if n.bit_length() <= 256:
        print(f"first_input={n}")


if __name__ == "__main__":
    build(1,4,((1,1),))
    build(4,24,((1,1),))
    build(3,16,WEIGHTS)
