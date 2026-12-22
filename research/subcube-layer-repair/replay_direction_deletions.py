from collections import Counter
from itertools import combinations
from math import comb
from random import Random


def cube(d):
    edges = {(v, i) for v in range(1 << d) for i in range(d) if not v & (1 << i)}
    squares = {
        frozenset(((v, i), (v, j), (v | (1 << i), j), (v | (1 << j), i)))
        for i, j in combinations(range(d), 2)
        for v in range(1 << d)
        if not v & ((1 << i) | (1 << j))
    }
    return edges, squares


def saturated(edges, squares, present):
    return (
        all(not face <= present for face in squares)
        and all(any(face <= present | {edge} for face in squares) for edge in edges - present)
    )


d, k, seed = 5, 2, 1702
edges, squares = cube(d)
order = sorted(edges)
Random(seed).shuffle(order)
present = set()
for edge in order:
    if all(not face <= present | {edge} for face in squares):
        present.add(edge)
assert saturated(edges, squares, present)
missing = edges - present

witness = {}
for edge in sorted(missing):
    witness[edge] = {
        next(i for _, i in face if i != edge[1])
        for face in squares
        if edge in face and face - {edge} <= present
    }
    assert witness[edge]

smaller_edges, smaller_squares = cube(d-k)
smaller_min = next(
    size for size in range(len(smaller_edges)+1)
    if any(saturated(smaller_edges, smaller_squares, set(fs))
           for fs in combinations(sorted(smaller_edges), size))
)

predicted = sum(comb(d-1-len(w), k-len(w)) for w in witness.values() if len(w) <= k)
retained_sum = loss_sum = 0
for cut in combinations(range(d), k):
    directions = set(cut)
    retained = {edge for edge in present if edge[1] not in directions}
    faces = {face for face in squares if all(i not in directions for _, i in face)}
    candidates = {
        edge for edge in missing
        if edge[1] not in directions
        and not any(edge in face and face - {edge} <= retained for face in faces)
    }
    assert candidates == {
        edge for edge in missing if edge[1] not in directions and witness[edge] <= directions
    }
    assert 2**k * smaller_min <= len(retained) + len(candidates)
    for edge in sorted(candidates):
        if all(not face <= retained | {edge} for face in faces):
            retained.add(edge)
    host = {edge for edge in edges if edge[1] not in directions}
    assert saturated(host, faces, retained)
    retained_sum += sum(edge[1] not in directions for edge in present)
    loss_sum += len(candidates)

assert retained_sum == len(present) * comb(d-1,k)
assert loss_sum == predicted
print("dimension", d, "deleted directions", k, "seed", seed, "retained", len(present))
print("missing edges by number of witness directions", sorted(Counter(map(len,witness.values())).items()))
print("cuts", comb(d,k), "smaller minimum", smaller_min)
print("retained edges across cuts", retained_sum, "predicted and counted lost edges", predicted, loss_sum)
print("summed layer minimum", comb(d,k)*2**k*smaller_min, "budget", retained_sum+loss_sum)
