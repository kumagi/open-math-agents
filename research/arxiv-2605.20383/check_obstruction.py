from random import Random

def w(k):
    return k + (1 if k % 2 else -1)

def mm(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]

def shape(word):
    rows = []
    for x in word:
        for row in rows:
            for i, y in enumerate(row):
                if x < y:
                    row[i], x = x, y
                    break
            else:
                row.append(x)
                break
        else:
            rows.append([x])
    return [len(row) for row in rows]

rng = Random(6813)
for d in range(1, 13):
    inds = [k for k in range(2, 2*d+4) if w(k) <= 2*d+1]
    assert len(inds) == 2*d
    assert shape(map(w, inds)) == [d+1] + ([d-1] if d > 1 else [])
    for _ in range(5):
        blocks = [[[rng.randrange(-3, 4) for b in range(2)] for a in range(2)] for j in range(d)]
        def value(a, b):
            gap = (b-1)//2 - (a-1)//2
            return blocks[gap-1][(a-1)%2][(b-1)%2] if gap > 0 else 0
        a = [[value(x,y) for y in inds] for x in inds]
        mat_power = a
        coeff_power = blocks[0]
        for _ in range(d-1):
            mat_power = mm(mat_power, a)
            coeff_power = mm(coeff_power, blocks[0])
        assert mat_power[0][-1] == coeff_power[1][1]
        assert sum(value != 0 for row in mat_power for value in row) <= int(mat_power[0][-1] != 0)
print('Checked the rank obstruction with exact integers for d=1..12, five choices of all blocks each.')
