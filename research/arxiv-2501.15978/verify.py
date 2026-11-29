"""Verify the eight-triangle obstruction using only the Python standard library."""

from itertools import permutations
from pathlib import Path

LABELS = tuple(range(8))
COLORS = tuple(range(3))
SOURCE = "10543276 23016745 04561237"
TARGET = "10452376 23016745 03217654"


def parse(line):
    return tuple(tuple(map(int, part)) for part in line.split())


def orbit(surface, colors, root):
    reached = {root}
    frontier = [root]
    for vertex in frontier:
        for color in colors:
            nxt = surface[color][vertex]
            if nxt not in reached:
                reached.add(nxt)
                frontier.append(nxt)
    return reached


def shear(surface, i, j, root):
    """The right-multiplication formula in Section 2.2."""
    component = orbit(surface, (i, j), root)
    twist = tuple(surface[i][surface[j][x]] if x in component else x for x in LABELS)
    return tuple(
        tuple(surface[color][twist[x]] if color in (i, j) else surface[color][x]
              for x in LABELS)
        for color in COLORS
    )


def relabeling(source, target):
    """Try every possible image of triangle 0. All other images are forced."""
    for root_image in LABELS:
        images = {0: root_image}
        frontier = [0]
        for x in frontier:
            for color in COLORS:
                y = source[color][x]
                image = target[color][images[x]]
                if y in images:
                    if images[y] != image:
                        break
                else:
                    images[y] = image
                    frontier.append(y)
            else:
                continue
            break
        else:
            if len(images) == len(set(images.values())) == len(LABELS):
                return tuple(images[x] for x in LABELS)
    return None


def profile(surface):
    face = tuple(surface[0][surface[1][surface[2][x]]] for x in LABELS)
    unseen = set(LABELS)
    parts = []
    while unseen:
        start = x = min(unseen)
        count = 0
        while True:
            unseen.remove(x)
            count += 1
            x = face[x]
            if x == start:
                break
        parts.append(count)
    folds = sum(p[x] == x for p in surface for x in LABELS)
    return sorted(parts), folds


def check():
    representatives = tuple(
        parse(line) for line in Path(__file__).with_name("orbit.txt").read_text().splitlines()
    )
    source, target = parse(SOURCE), parse(TARGET)
    assert len(representatives) == 36
    assert source in representatives
    for s in (*representatives, target):
        assert len(s) == len(COLORS)
        assert all(tuple(sorted(p)) == LABELS and all(p[p[x]] == x for x in LABELS)
                   for p in s)
        assert orbit(s, COLORS, 0) == set(LABELS)
        assert profile(s) == ([1, 1, 6], 2)
    assert all(relabeling(target, s) is None for s in representatives)

    transitions = 0
    for s in representatives:
        for i, j in permutations(COLORS, 2):
            unseen = set(LABELS)
            while unseen:
                x = min(unseen)
                unseen -= orbit(s, (i, j), x)
                after = shear(s, i, j, x)
                assert shear(after, j, i, x) == s
                assert any(relabeling(after, t) is not None for t in representatives)
                transitions += 1
    return transitions


if __name__ == "__main__":
    print(f"Verified 36 representatives, {check()} transitions, and target exclusion.")
