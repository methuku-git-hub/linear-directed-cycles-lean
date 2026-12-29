# A linear bound for directed cycles in vertex-transitive digraphs

This repository contains a Lean 4 and Mathlib formalisation of **Theorems 1.1 and 1.2** of the paper by **Bowen Li and Abhishek Methuku**. Both the upper-bound constructions in Theorem 1.1 and the universal linear lower bound in Theorem 1.2 are **unconditional**.

[Paper abstract](#paper-abstract) · [Exact Lean statements and proofs](#exact-lean-statements-and-proofs) · [Proof guide](PROOF_GUIDE.md) · [Build and check](#build-and-check) · [Verification record](VERIFICATION.md)

## The mathematical statements

Let $c(X)$ be the number of vertices in a longest directed cycle of $X$. Throughout, $X$ is a finite connected vertex-transitive digraph of order $n\ge 2$. Connectivity refers to the underlying undirected graph. Loops are excluded, opposite arcs are allowed and digons count as cycles. Paths and cycles are simple.

**Theorem 1.1 (upper bounds).** The following examples exist.

* For every $m\ge 1$ there is a digraph on $n=12m$ vertices with $c(X)\le 11m$.
* For every $m\ge 2$ there is a two-generator Cayley digraph on $n=6m^2$ vertices with $c(X)=5m^2$ for even $m$ and $c(X)=5m^2+3$ for odd $m$. Thus a longest directed cycle misses exactly $n/6$ or $n/6-3$ vertices, respectively. Every directed path in these digraphs has at most $5m^2+20m$ **vertices**.

**Theorem 1.2 (lower bound).** There is an absolute real constant $\delta>0$ such that every such digraph satisfies $c(X)\ge\delta n$. The same $\delta$ works for every order and every digraph.

### Exact Lean statements and proofs

| Result | Statement in the Challenge | Proof in the Solution |
| --- | --- | --- |
| Theorem 1.1, both parts | [CycleGap.perimeter](CycleGap/Challenge.lean#L43-L68) | [CycleGap.perimeter](CycleGap/Solution.lean#L49-L108) |
| Theorem 1.2 | [CycleGap.linear](CycleGap/Challenge.lean#L30-L37) | [CycleGap.linear](CycleGap/Solution.lean#L27-L44) |

The [Comparator configuration](comparator.json) selects precisely these two declarations. The Challenge states them using Mathlib alone. The proofs use [the imported modules](DirectedCycles) of the earlier project, including its proved structural results. Their only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The library also proves that the [fraction missed by a longest path tends to $1/6$](LinearCycles/Deficit.lean#L43) in the Cayley examples. Further consequences are a [linear undirected cycle bound and a comparison of path and cycle lengths](LinearCycles/DirectedLinear.lean#L54). The local audit covers these consequences. The two numbered theorems are the targets for Palomar.

### Context

The theorem numbers refer to the revised manuscript, intended to replace [arXiv:2607.05807v2](https://arxiv.org/abs/2607.05807v2). The constructions and the universal bound settle Conjectures 4.1 and 4.2 of [Bucić, Hendrey, Mohar, Steiner and Yepremyan](https://arxiv.org/abs/2602.16333), respectively. The linear lower bound has the same order as [Ma and Zhao’s bound for undirected graphs](https://arxiv.org/abs/2610.02053).

## Paper abstract

The search for Hamiltonian cycles in vertex-transitive graphs and digraphs is a classical problem at the interface of graph theory and group theory. In the undirected setting, this goes back to the well-known conjectures of Lovász and Thomassen concerning Hamiltonian paths and cycles in connected vertex-transitive graphs. Dating back to Rankin’s 1946 work, the directed analogue has an even longer history, linking the search for long cycles to classical group-rearrangement problems.

Trotter and Erdős showed in 1978 that connected vertex-transitive digraphs need not be Hamiltonian. In light of this result, Alspach asked in 1981 whether there exist connected vertex-transitive digraphs whose longest directed cycle misses arbitrarily many vertices. This question was only recently resolved by Bucić, Hendrey, Mohar, Steiner and Yepremyan, who constructed connected vertex-transitive digraphs on $n$ vertices whose longest directed cycle omits at least $(1-o(1))\log n$ vertices. They conjectured that the number of omitted vertices can grow linearly with $n$, remarking that it would already be interesting to improve their logarithmic lower bound to a polynomial bound. In this paper, we confirm their conjecture in a strong form by constructing infinitely many connected vertex-transitive digraphs on $n$ vertices whose longest directed cycle omits exactly $n/6$ vertices. In fact, our examples are Cayley digraphs with two generators in which a longest directed path also omits $(1+o(1))n/6$ vertices, answering a further question of Bucić et al.

In the same work, Bucić, Hendrey, Mohar, Steiner and Yepremyan also proved that every connected vertex-transitive digraph on $n\ge 2$ vertices contains a directed cycle of length $\Omega(n^{1/3})$, giving the first lower bound for this problem that grows with $n$. We improve this to $\Omega(n)$, confirming a second conjecture of Bucić et al. and matching the order of the recent bound of Ma and Zhao for undirected vertex-transitive graphs.

## Proof of Theorem 1.2

There is a real constant $\delta>0$ such that every finite connected vertex-transitive digraph of order $n\ge 2$ contains a simple directed cycle of length at least $\delta n$.

In [CycleGap.linear](CycleGap/Solution.lean#L27) the quantifier for $\delta$ precedes the vertex type, order and graph. The arc relation is loopless. Connectivity refers to the underlying undirected graph. A vertex permutation must preserve adjacency in both directions. The vertices of the cycle form an injective cyclic enumeration, so the closing arc counts and a digon has length two.

[DirectedLinear.lean](LinearCycles/DirectedLinear.lean) proves the bound even allowing loops, then specializes it to the manuscript convention. Its theorem `linear_consequences` also proves, with the **same** constant,

* a cycle of length at least $\max(3,\delta n)$ in every connected vertex-transitive simple undirected graph of order $n\ge3$,
* a longest directed path of length at most $1/\delta$ times the circumference in every finite loopless vertex-transitive digraph, including disconnected ones. Both lengths count arcs and are zero for an edgeless digraph.

The [undirected argument](LinearCycles/Undirected.lean) replaces each edge by the two arcs and handles cycles of length two separately. The [component argument](LinearCycles/Component.lean) passes to the component containing the path.

### How the proof closes

1. [PackingAlternative](LinearCycles/PackingAlternative.lean) reduces the theorem to a choice of paths. If the cycle bound fails, the construction produces a tour with a separate family of options at each occurrence of a path interior. Any choice of positive mass that is disjoint on the unreserved sites gives a long simple cycle by [PackedCycle](LinearCycles/PackedCycle.lean).
2. [TourLists](LinearCycles/TourLists.lean) and [TourMetric](LinearCycles/TourMetric.lean) normalize those options and transfer the site and pair estimates. [TourMoments](LinearCycles/TourMoments.lean) checks the two exponential moments. [TourCloseSet](LinearCycles/TourCloseSet.lean) and [TourLocation](LinearCycles/TourLocation.lean) bound the neighborhoods needed for the local choices.
3. [Calibration](LinearCycles/Calibration.lean) chooses the geometric constants, then the exponents, then a sufficiently small positive density. [CalibrationScale](LinearCycles/CalibrationScale.lean) supplies a threshold independent of the graph. The scale of the sampled tour exceeds this threshold.
4. [TourSelection](LinearCycles/TourSelection.lean) verifies every hypothesis of the [disjoint selection theorem](LinearCycles/SelectionTheorem.lean). Its conclusion supplies the packing whose absence was required in the alternative. This eliminates the second case and gives the uniform bound.

The proof establishes existence without optimizing $\delta$. The [module guide](PROOF_GUIDE.md) describes the reductions, sampling estimates, comparison argument and selection rounds in detail.

## Proof of Theorem 1.1

[CycleGap.perimeter](CycleGap/Solution.lean#L49) proves both constructions. The perimeter gap is the number of vertices omitted by a longest directed cycle. All the graphs below are finite, loopless, connected after forgetting arc orientations, and vertex-transitive. A directed cycle has distinct vertices and includes its closing arc. Digons count. A simple directed path may start and end anywhere.

| Order | Range | Perimeter gap | Additional properties |
| --- | --- | --- | --- |
| $12m$ | $m\ge 1$ | At least $m$ | Every cycle length is divisible by $m$ |
| $6m^2$ | Even $m\ge 2$ | Exactly $m^2$ | Two-generator Cayley digraph |
| $6m^2$ | Odd $m\ge 3$ | Exactly $m^2-3$ | Two-generator Cayley digraph |

In both Cayley rows every simple directed path has at most $5m^2+20m$ **vertices**. Breaking a cycle gives the lower bound $5m^2$ on the maximum number of path vertices. Thus the number missed by a longest path is between $m^2-20m$ and $m^2$, and the missed fraction tends to $1/6$. The finite inequalities and the unboundedness assertion are in [Examples.lean](LinearCycles/Examples.lean). The [limit theorem](LinearCycles/Deficit.lean) uses the maximum path length in arcs and adds one to count vertices.

### Proof guide

* [Layered](LinearCycles/Layered.lean) and [Perimeter](LinearCycles/Perimeter.lean) encode the twelve states of a layer by a Klein four-group element and a label. A phase constraint forces divisibility of cycle lengths. A permutation following the arcs is even, whereas a spanning cycle would be odd.
* [Honeycomb](LinearCycles/Honeycomb.lean) replaces each node of the toroidal hexagonal graph by a directed triangle. One of the two moves is reversible. An automorphism fixing one vertex fixes both its successors, and hence the entire graph. [TwoGenerators](LinearCycles/TwoGenerators.lean) identifies the vertices with a group by evaluation. The proof gives **right multiplication** by two distinct nonidentity elements and proves that their monoid closure is the full group.
* [Projection](LinearCycles/Projection.lean) expresses twice the directed cycle length as five times the polygon length plus its signed turn sum. Short cycles are handled separately. [Ray](LinearCycles/Ray.lean), [Chords](LinearCycles/Chords.lean), [Winding](LinearCycles/Winding.lean) and [Lift](LinearCycles/Lift.lean) use an integer embedding. Signed crossings of a ray cancel around elementary chord squares. Telescoping gives zero total turn for nonzero displacement and absolute turn sum at most six in the closed case.
* [HoneycombTour](LinearCycles/HoneycombTour.lean) constructs disjoint five-vertex blocks for every $m$. For even $m$, a longer cycle would give a zero-displacement Hamiltonian polygon. Its two alternating matchings have equal displacement. [MatchingSign](LinearCycles/MatchingSign.lean) determines their signs by ordering moving sites on each coordinate-sum level. Equal signs contradict the sign of a full cycle in [EvenCase](LinearCycles/EvenCase.lean).
* For odd $m$, [Parents](LinearCycles/Parents.lean) and [FaceTree](LinearCycles/FaceTree.lean) order selected hexagons so each after the first meets the earlier faces along a single side. [Boundary](LinearCycles/Boundary.lean) replaces that side by five sides. The four new turns contribute four, while the old endpoints can lose at most four together. [OddCase](LinearCycles/OddCase.lean) expands the resulting boundary to a cycle of length $5m^2+3$.
* [PathVisits](LinearCycles/PathVisits.lean) sets aside the two end visits to triangles. [Return](LinearCycles/Return.lean) closes the projected route with at most $2m+1$ edges. [RouteTurns](LinearCycles/RouteTurns.lean) charges the turn bound for a closed walk to edges on which an integer height fails to increase.

## Build and check

Use the committed Lake manifest, Lean 4.35.0, Git and Python 3. With the pinned Lean toolchain available, run the following from the project root.

```sh
lake exe cache get
lake build LinearCycles CycleGap.Solution CycleGap.Challenge
lake env lean Audit.lean
sh scripts/check.sh --fresh
```

The script rebuilds the targets, checks the source and comparison configuration, and verifies the axiom dependencies of the declarations in [Audit.lean](Audit.lean). It also checks every project library module and the Solution with [CheckLibrary.lean](scripts/CheckLibrary.lean), including private and generated declarations. The optional `--fresh` flag replays [CycleGap.Solution](CycleGap/Solution.lean) and all its imports, including the whole library, in a fresh Lean environment. This is a substantial build. Cache retrieval covers Mathlib. The two local libraries, DirectedCycles and LinearCycles, are built from source.

The two deliberate `sorry` placeholders are confined to the independent [Challenge](CycleGap/Challenge.lean), which imports Mathlib alone. The proof tree has no placeholders, additional axioms or native evaluation shortcuts. Both comparison targets use only `propext`, `Classical.choice` and `Quot.sound`. The Solution never imports the Challenge.

For a sandboxed comparison on Linux with Bubblewrap and working namespaces, use the pinned toolchain and [configuration](comparator.json).

```sh
lake comparator --config comparator.json
```

## Provenance and scope

The [verification record](VERIFICATION.md) reports local checks. Official Palomar verification and registration are separate steps.

The [earlier project](https://github.com/methuku-git-hub/Nearly-linear-directed-cycles-in-vertex-transitive-digraphs/tree/16f43c7731a2d973e989c5e9006b62088dd3068d/directed-cycles-lean) supplies the graph definitions and proved library results, including finite tripling structure and cycle assembly. The [DirectedCycles](DirectedCycles) directory contains precisely the 1,049 Lean modules imported from that revision, copied without changes. The build reads them directly from this repository. The [source audit](scripts/audit.py) checks their combined digest and the [axiom audit](scripts/CheckLibrary.lean) includes their private declarations. The [October 2026 Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-10-27-000007&version=1) concerns the earlier near-linear theorem only.

The mathematical source is the manuscript by Bowen Li and Abhishek Methuku, reviewed in December 2026. This repository formalizes the stated results. Some arguments and numerical constants differ from those in the manuscript. The formal checks apply to the Lean declarations and do not certify each line of the manuscript. The manuscript is outside this repository. No separate priority or novelty claim is made for the formalization.

The Lean development was produced with OpenAI Codex under Abhishek Methuku’s direction. [Metadata](formalization.yaml) records the source, adaptations, automation and review status. The software is licensed under [Apache-2.0](LICENSE).
