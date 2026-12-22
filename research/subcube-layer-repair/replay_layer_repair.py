from itertools import combinations, permutations
from time import monotonic


def cube(dimension):
    vertices = range(2**dimension)
    edges = frozenset((x, y) for x, y in combinations(vertices, 2)
                      if bin(x ^ y).count("1") == 1)
    squares = set()
    for cycle in permutations(vertices, 4):
        square = frozenset(tuple(sorted((cycle[i], cycle[(i + 1) % 4])))
                           for i in range(4))
        if square <= edges:
            squares.add(square)
    return edges, squares


def defects(edges, squares, chosen):
    return frozenset(edge for edge in edges - chosen
                     if all(not square <= chosen | {edge} for square in squares))


def saturated(edges, squares, chosen):
    return all(not square <= chosen for square in squares) and not defects(
        edges, squares, chosen)


def scan(dimension):
    edges, squares = cube(dimension)
    counts = 0
    minimum = len(edges)
    min_count = 0
    for size in range(len(edges) + 1):
        for members in combinations(sorted(edges), size):
            if saturated(edges, squares, frozenset(members)):
                counts += 1
                if size < minimum:
                    minimum = size
                    min_count = 0
                if size == minimum:
                    min_count += 1
    return edges, squares, counts, minimum, min_count


if __name__ == "__main__":
    start = monotonic()
    try:
        base, base_squares, count2, min2, min_count2 = scan(2)
        host, host_squares, count3, min3, min_count3 = scan(3)
        print(f"Q2 candidates={2**len(base)} squares={len(base_squares)} "
              f"saturated={count2} minimum={min2} minimizers={min_count2}")
        print(f"Q3 candidates={2**len(host)} squares={len(host_squares)} "
              f"saturated={count3} minimum={min3} minimizers={min_count3}")

        left = frozenset({(0, 1), (2, 3)})
        right = frozenset({(0, 2), (1, 3)})
        crossing = {(x, x + 4) for x in range(4)}
        witness = left | {(x + 4, y + 4) for x, y in right} | crossing
        assert witness <= host and saturated(host, host_squares, witness)
        assert len(witness) == min3
        left_defects = defects(base, base_squares, left)
        right_defects = defects(base, base_squares, right)
        assert left_defects == right and right_defects == left
        assert saturated(base, base_squares, left | {(0, 2)})
        assert saturated(base, base_squares, right | {(0, 1)})
        print(f"witness edges={len(witness)} crossing={len(crossing)} "
              f"left_defects={sorted(left_defects)} right_defects={sorted(right_defects)}")
        print(f"two-layer minimum={2 * min2} initial horizontal edges={len(left) + len(right)} "
              f"trace symmetric difference={len(left ^ right)} actual repair cost=2")
        print("reason=all subsets checked and the explicit witness replayed")
    finally:
        print(f"elapsed_seconds={monotonic() - start:.3f}")
