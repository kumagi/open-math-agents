"""An explicit 3-adic cutoff for arbitrarily negative periodic offsets."""
from pathlib import Path
import runpy
import sys

mod=runpy.run_path(str(Path(__file__).with_name('periodic-decision.py')))


def vp3(x):
    def order(n):
        a=0
        while n%3==0:
            a+=1
            n//=3
        return a
    return order(x.numerator)-order(x.denominator)


def cutoff(hi):
    even,odd=mod['components'](hi+1)
    least=min(vp3(row[2]) for table,last in ((even,hi),(odd,hi+1))
              for c in range(1,last+1) for row in table[c] if row[2])
    # 1-2m < least for m greater than this cutoff.
    return least,max(0,(1-least)//2)


if __name__=='__main__':
    hi=int(sys.argv[1])
    least,bound=cutoff(hi)
    print('positive offset T valuation >=',least,'even upper bound',hi,'finite lower bound',-bound)
