"""Check both readings of §4.2.13 on exact lotteries over three outcomes."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from checker import trial


def menu(kind, t):
    x, y, z = t
    if kind == "finite":
        if z:
            return (0, 1, 0), (0, 0, 0), 0
        if x:
            return (0, 0, 1), (0, 1, 1), 0
        return (1, 0, 0), (1, 1, 2), 0
    if kind == "nonlinear":
        # Reweight the lottery and add the same convexity correction to all three values.
        d = 1 + x
        x, y, z = 2*x/d, y/d, z/d
    v = (x + 2*z, 2*x + y, 2*y + z)
    if kind == "matrix":
        return t, v, 0
    common = (1 + sum((a*d)**2 for a in v)) / (2*d)
    return (x, y, z), tuple(a + common + 3*i for i, a in enumerate(v)), 3*y + 6*z


def verify(path, kind, grid, triples):
    lotteries, values, prices = zip(*(menu(kind, t) for t in grid))
    assert all(min(p) >= 0 and sum(p) == 1 for p in lotteries)
    u = [[sum(x*y for x, y in zip(v, p)) for p in lotteries] for v in values]
    arc = [[u[t][t] - u[t][r] for t in range(len(grid))] for r in range(len(grid))]
    assert all(arc[i][j] + arc[j][k] == arc[i][k] for i, j, k in triples)
    x, y, z = [grid.index(e) for e in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    if kind == "finite":
        # The three vertices represent every distinct value and assignment pair.
        assert len(set(zip(lotteries, values))) == 3
        assert arc[x][y] + arc[y][z] + arc[z][x] == -1
        assert not trial(path, [values[i] for i in [x, y, z]], [2, 0, 1], [Q(0)]*3)
        cost = -1
    else:
        assert arc[x][z] + arc[z][y] + arc[y][x] == -3
        assert not trial(path, u, range(len(grid)), list(prices), grid_cycle=(Q(1), [x, y, z]))
        cost = -3
    print(f"{kind} · {len(grid)} types, {len(set(lotteries))} different awards, "
          f"{len(triples)} collinear detours tie the direct cost, triangle cost {cost}.")


if __name__ == "__main__":
    grid = [(Q(i, 8), Q(j, 8), Q(8-i-j, 8)) for i in range(9) for j in range(9-i)]
    triples = [(i, j, k) for i, j, k in product(range(len(grid)), repeat=3)
               if (grid[i][0]-grid[j][0])*(grid[k][1]-grid[j][1]) ==
                  (grid[i][1]-grid[j][1])*(grid[k][0]-grid[j][0])]
    with TemporaryDirectory() as tmp:
        for kind in ("matrix", "nonlinear", "finite"):
            verify(Path(tmp) / "table.txt", kind, grid, triples)
    print("The checker found a profitable cycle in each case.")
