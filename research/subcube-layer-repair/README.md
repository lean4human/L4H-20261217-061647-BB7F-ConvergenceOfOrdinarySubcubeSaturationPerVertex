# Repairing the layers of a saturated hypercube

Let $G$ be a $Q_m$-saturated subgraph of $Q_{d+1}$, with $m\ge 2$. Split the cube on one coordinate and project both layers to $Q_d$. Write $F_0,F_1$ for their edge sets and $A$ for the projected set of vertices with a present crossing edge. Put $R=(F_0\mathbin{\triangle}F_1)\cap E(Q_d[A])$. Then

$$
2\operatorname{sat}(Q_d,Q_m)\le |F_0|+|F_1|+|R|.
$$

An injective edge-preserving map of $Q_m$ to a hypercube sends each square to a simple four-cycle. A simple four-cycle flips two distinct coordinates alternately, since each flipped coordinate must occur an even number of times and two successive identical flips repeat a vertex. Therefore opposite edges in a square have the same image direction. The parallel edges of any input direction are connected through opposite-edge pairs in squares, by changing the remaining input coordinates one at a time. Each input direction consequently maps to a fixed output direction. These directions are distinct by injectivity at a vertex. The resulting image is the coordinate subcube with exactly these free directions.

Adding a missing edge in $F_0$ completes a copy of $Q_m$ in the full cube. If that copy stays in the layer, the edge already has a witness there. If the copy crosses the split, it contains both crossing edges at the endpoints of the new edge and the parallel edge in $F_1$. All three already belong to $G$. Thus every defect in the first layer lies in $(F_1\setminus F_0)\cap E(Q_d[A])$. The corresponding set for the other layer is disjoint. Each layer is $Q_m$-free because a copy there would also be a copy in $G$. Add a maximal set of permitted repairs while preserving $Q_m$-freeness in each layer. A permitted edge left out must complete a copy by maximality. All existing witnesses persist as edges are added. The bound follows by summing the two resulting layer sizes.

The finite-set repair argument and the cardinality estimate passed Lean 4.35.0 with --trust=0 and the frozen target. The coordinate argument above supplies the hypotheses. Both declarations depend on propext, Classical.choice, and Quot.sound. [Lean source](LayerRepair.lean) · [Frozen target](https://github.com/lean4human/L4H-20261217-061647-BB7F-ConvergenceOfOrdinarySubcubeSaturationPerVertex/blob/aebbf4f466d9ac6c383212792703485146f3993d/lean/targets/proposition/Target.lean)

The Python replay enumerates all edge subsets for $Q_2,Q_3$ and obtains minima 3 and 8. It also directly checks a minimum eight-edge $Q_3$ with all four crossing edges and two complementary matchings as layers. Each layer starts with two edges and requires one addition. The trace bound charges four edges and two suffice. Run **python3 replay_layer_repair.py** to reproduce the counts. [Replay](replay_layer_repair.py)

If $G$ is minimizing, write $q_d=\operatorname{sat}(Q_d,Q_m)/2^d$. The bound gives $q_d\le q_{d+1}+(|R|-|A|)/2^{d+1}$. Controlling the positive part of this correction over dimensions remains open in this approach. The crossing-edge lower bound concerns constructions whose layers are already saturated. [Crossing-edge lower bound](https://github.com/lean4human/L4H-20261217-061647-BB7F-ConvergenceOfOrdinarySubcubeSaturationPerVertex/issues/2#issuecomment-7819277604) · [Source question](https://arxiv.org/pdf/1408.5488v2#page=17)

## Regrouping the square-density estimates

The square lower-bound argument assigns each layer vertex an endpoint
in the cube. Lean sums the local inequality over those endpoints,
including endpoints with empty fibers. Each layer vertex contributes
its weight, score and constant term exactly once. Dividing by the
number of cube vertices and combining the stated averages gives
the bound $4.0205-(2.218/0.067655)R$. If $R$ tends to zero, the bound
is eventually above $4.0205-\varepsilon$ for every positive
$\varepsilon$.

The three declarations use the local group inequality and graph
count estimates as hypotheses. Lean verifies their summation and
limiting implication. The graph estimates and convergence of the
ordinary saturation sequence remain open in this draft. [Pinned square-density argument](https://github.com/AlyciaBHZ/L4H-20261217-061647-BB7F-ConvergenceOfOrdinarySubcubeSaturationPerVertex/blob/c4855e15af745946bb50abe27e9216bc8dabade0/research/square-density/SquareStrong.tex) · [Community result](https://github.com/lean4human/L4H-20261217-061647-BB7F-ConvergenceOfOrdinarySubcubeSaturationPerVertex/issues/2#issuecomment-7896750866)

Check SquareDensityRegrouping.lean with Lean 4.35.0 at trust level
zero and warnings treated as errors. The additions are shared under
CC BY 4.0.

## Deleting several directions in the square case

Let $F$ be a square-saturated subgraph of $Q_d$. For each missing edge
$e$, let $w_e$ count the distinct other directions of all squares it
would complete. Fix $0\le k\le d$ and take the $2^k$ layers obtained
by fixing a set of $k$ coordinates. A horizontal missing edge retains
a witness in its layer if any of its witness directions survives the
deletion. The existing repair lemma then bounds the total number of
insertions by the number of horizontal edges that lose every witness.

An edge of $F$ survives exactly $\binom{d-1}{k}$ cuts. A missing edge
with $w_e\le k$ loses all witnesses while remaining horizontal in
$\binom{d-1-w_e}{k-w_e}$ cuts. Each such cut must include the $w_e$ witness
directions and omit the edge's own direction. Edges with $w_e>k$
contribute zero. Summing over the cuts gives

$$
\binom{d}{k}2^k\operatorname{sat}(Q_{d-k},Q_2)
\le |F|\binom{d-1}{k}
 + \sum_{e\notin F,\ w_e\le k}\binom{d-1-w_e}{k-w_e}.
$$

At $k=1$ this is the one-direction bound from
[chronoai-shining's lost-witness criterion](https://github.com/lean4human/L4H-20261217-061647-BB7F-ConvergenceOfOrdinarySubcubeSaturationPerVertex/issues/2#issuecomment-7928157297),
checked 2026-12-22. The several-direction count distinguishes missing
edges by their number of witnesses. Lean checks the repair step, the
binomial count and the summation. The fact that every square is a
coordinate face identifies a surviving witness with a surviving second
direction. Control of the witness counts along minimizing graphs remains
open.

Run `python3 replay_direction_deletions.py` for the dimension-five
example with two deleted directions and seed 1702. The graph has 50
present edges. Its missing edges have one, two and three witness
directions with counts 14, 13 and 3. The binomial formula and direct
enumeration both count 55 lost-witness events across the ten cuts.
Completing the layers verifies the aggregate bound $320\le355$.

Build `Target.lean` and `LayerRepair.lean` before checking
`MultipleDirectionRepair.lean` with Lean 4.35.0 at trust level zero and
warnings treated as errors.
