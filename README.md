# Bipartite equality in the spanning-tree leaf bound of DeLaViña and Waller

Ronak Patel (Avon Labs) · Apache-2.0

Let *L* be the maximum number of leaves in a spanning tree, *b* the largest order of an induced bipartite subgraph, and α the independence number. DeLaViña and Waller asked which connected graphs attain *L* + *b* = 2α + 1. For a bipartite graph of order at least two, equality holds exactly when one color class has maximum vertex degree at most two and every vertex of the opposite class is a cut vertex. The degrees here are taken in the original graph. [Theorem 3 and the equality question on page 14](https://doi.org/10.37236/757)

Lemańska classified the trees in 2007. An earlier Lean proof by vjdad4m formalizes the tree criterion and degree identity. This result extends them to connected bipartite graphs containing cycles. [Earlier tree classification](https://ajc.maths.uq.edu.au/pdf/37/ajc_v37_p067.pdf) · [Earlier Lean formalization](https://github.com/vjdad4m/maths/blob/5da8db1597ad19c2288ac32956783cd92c6daf1f/graffiti-177/TreeEquality.lean)

For an arbitrary connected graph of order *n* ≥ 2, the same condition characterizes *L* + *n* = 2α + 1. Under the condition, the low-degree class is a maximum independent set and every spanning tree has the same number of leaves. The manuscript gives the proof and examples. [Manuscript](paper.pdf)

## Lean statements

| Declaration in `LeafEquality` | Content |
| --- | --- |
| `order_equality_iff` | Equality with the order of an arbitrary connected graph |
| `bipartite_equality_iff` | Equality in the DeLaViña–Waller bound on connected bipartite graphs |

Both declarations are in `Solution.lean`. The standalone `Challenge.lean` also proves them directly from Mathlib. The tree degree identity and equality conditions are in `LeafCount.lean`. The spanning-tree extension lemmas are in `LeafVertices.lean`.

## Verification

With the toolchain in `lean-toolchain`, run

```sh
sha256sum -c SHA256SUMS.txt
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.Bipartite Mathlib.Combinatorics.SimpleGraph.Clique Mathlib.Combinatorics.SimpleGraph.Star
lake build
lake env leanchecker -v LeafCount LeafVertices Solution Challenge
lake env leanchecker --fresh -v Solution
lake env lake comparator --paranoid
```

Both declarations use `propext`, `Classical.choice`, and `Quot.sound`. The accompanying Python checker enumerates spanning trees and independent sets directly. It found 23 equality graphs among the 252 connected bipartite graphs on three through eight vertices. The cut-vertex test agreed on all 252. To reproduce the check, pass the path to nauty’s geng executable to `python3 check_examples.py`.

## Related work

On a tree of order at least three, a weakly connected dominating set is a vertex cover. Under this identification, Lemańska’s equation for the weakly connected domination number gives precisely the tree case.

Our proof applies the earlier tree identity across the spanning trees of a connected graph. Keeping a full vertex star in a spanning tree forces the degree condition in the original graph, and a vertex can occur as a spanning-tree leaf exactly when its deletion preserves connectivity. [Earlier Lean identity and tree characterization](https://github.com/vjdad4m/maths/blob/5da8db1597ad19c2288ac32956783cd92c6daf1f/graffiti-177/TreeEquality.lean)

Fajtlowicz’s 1996 maximum-matching bound specializes to the same numerical inequality on bipartite graphs by Kőnig’s theorem. [Written on the Wall II, entry 1](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

Montgomery, Pavez-Signé and Yan use the degree sum of a color class of a tree to bound the number of its leaves in Lemma 2.10. Here the degree identity for an independent set applies to every spanning tree of the given graph. Extending vertex stars to spanning trees and checking which vertices may be leaves gives the graph-level characterization. [Ramsey numbers of trees](https://arxiv.org/abs/2509.07934)

An AI assistant helped develop the argument, write and check the Lean proof, and prepare the manuscript.
