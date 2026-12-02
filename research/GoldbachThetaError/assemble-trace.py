"""Emit self-contained proof files for the two elementary/finite child statements."""
from pathlib import Path
import sys
src=Path(__file__).resolve().parent
out=Path(sys.argv[1])
out.mkdir(parents=True,exist_ok=True)
pid='GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H2.R1'
ns='OMA.R_'+pid.replace('.','_')
module='OMAReductions.'+ns[4:]
def contents(path,numeric=False):
    lines=[]
    for line in path.read_text().splitlines():
        if line.startswith(('import ', '#print ', 'set_option ')):
            continue
        if numeric and line.startswith(('theorem ','private theorem ')):
            lines.extend(('set_option maxHeartbeats 0 in','set_option maxRecDepth 50000 in'))
        lines.append(line)
    return '\n'.join(lines).strip()+'\n'
hdr=f'import {module}\nimport Mathlib\n\n'
odd=hdr+contents(src/'OddTotients.lean')+f'\ntheorem OMA.solution : {ns}.H3 := GoldbachOddTotients.sum_odd_inverse_totients\n'
(out/(pid+'.H3.lean')).write_text(odd)
common=['PrimeBlocks','FiniteBounds','FiniteWeight','FiniteJoin','FiniteTracePower']
num=src/'power'
parts=[num/'FiniteSeed.lean',num/'FiniteWeights.lean',*sorted(num.glob('FinitePart*.lean')),num/'FiniteAll.lean']
finite=hdr+'\n'.join(contents(src/(m+'.lean')) for m in common)+'\n'
finite+='\n'.join(contents(f,True) for f in parts)
finite+=f'\ntheorem OMA.solution : {ns}.H1 := fun n hn hb _ => GoldbachPrimeBlocks.checked_finite n hn hb\n'
(out/(pid+'.H1.lean')).write_text(finite)
print('finite file bytes',len(finite.encode()),'odd file bytes',len(odd.encode()))
