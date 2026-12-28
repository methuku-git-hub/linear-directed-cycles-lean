# A linear bound for directed cycles in vertex-transitive digraphs

**Bowen Li and Abhishek Methuku** · Lean 4

[Statement of Theorem 1.1](CycleGap/Challenge.lean) · [Proof](CycleGap/Solution.lean) · [Scope of the lower-bound work](#theorem-12) · [Build and check](#build-and-check)

This repository proves **Theorem 1.1 in full**. The proof of **Theorem 1.2 remains incomplete**. The comparison target is `CycleGap.perimeter`. It covers both constructions and the path bound. The repository makes no claim of an official Palomar verification or registration for this version.

## Theorem 1.1

The perimeter gap is the number of vertices omitted by a longest directed cycle. All the graphs below are finite, loopless, connected after forgetting arc orientations, and vertex-transitive. A directed cycle has distinct vertices and includes its closing arc. Digons count. A simple directed path may start and end anywhere.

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

## Theorem 1.2

The target is a single real $\delta>0$ working for every order $n\ge 2$ and every connected vertex-transitive digraph of that order. The strongest general reduction proved here is [large_forward](LinearCycles/LargeForward.lean). For **every sufficiently large integer** $u$, there exists $\delta_u>0$ such that every graph in the theorem has either a simple directed cycle of length at least $\delta_u n$ or **more than** $\exp(u^{40})$ vertices in its closed forward ball of radius $u^{60}$ about any root. The choices of $u$ and $\delta_u$ precede the order and graph. This is the ball scale $x=u^{40}$ used in the manuscript.

The following are proved independently of the unfinished steps.

| File | Proved statement |
| --- | --- |
| [SmallGrowth](LinearCycles/SmallGrowth.lean) | For an absolute $\epsilon>0$ and every sufficiently large fixed $s$, an underlying ball of size at most $\epsilon s^3$ implies a cycle of length at least $\delta_s n$ for some $\delta_s>0$ independent of the graph. |
| [FixedScale](LinearCycles/FixedScale.lean) | A finite reduction using two growth estimates. At arbitrarily large fixed scales there is a linear cycle, a large forward ball, or a specified violation of the slow-step inequality. |
| [SlowKernel](LinearCycles/SlowKernel.lean) | In the last alternative, a uniform forward-ball kernel passes the row and conditional middle-vertex estimates. |
| [Middle](LinearCycles/Middle.lean) and [Pruned](LinearCycles/Pruned.lean) | Propagation of exceptional mass under preceding and following steps. Invariant pruning gives at most $8\tau^3$ loss per row and column when the initial failure mass is at most $\tau^4$. |
| [FixedNetwork](LinearCycles/FixedNetwork.lean) | The same alternative gives balanced fractional arc weights of total at least $(1-2\tau)n$ on the sampled centers. Positive arcs have walks of length at most $6r$. Each nontrivial cut has weight at least $B/1000$ across the two orientations. |
| [Balance](LinearCycles/Balance.lean) | A cut inequality suffices to retain every mandatory arc and exactly balance the graph using a subset of the other arcs. The proof uses Hall’s theorem. |
| [Join](LinearCycles/Join.lean), [TourOrder](LinearCycles/TourOrder.lean) and [Routing](LinearCycles/Routing.lean) | Two passes join the circuits of a balanced connected graph into one tour. Every arrival moves at most two exit positions. With a compatible assignment and at least four arcs, trimming gives a simple directed cycle at least as long as the tour. |
| [Lopsided](LinearCycles/Lopsided.lean), [Switching](LinearCycles/Switching.lean) and [Patterns](LinearCycles/Patterns.lean) | A local lemma for counting measure with inequalities under conditioning. Prescribing $s$ distinct cells of a permutation matching arrivals to exits costs at most $t^{-s}$ when the relevant centers have at least $t+s-1$ exits, even after excluding patterns with disjoint rows and columns. |
| [Compatible](LinearCycles/Compatible.lean), [ShortTour](LinearCycles/ShortTour.lean) and [Incident](LinearCycles/Incident.lean) | The fixed-scale matching and trimming step from per-arc bounds. A direct permutation argument avoids the intermediate sampling of assignments in this step. The resulting simple cycle has length at least the number of first-color arcs. |
| [Local](LinearCycles/Local.lean) and [Sampling](LinearCycles/Sampling.lean) | Local choice for arbitrary finite independent variables and sparse sampling of weighted tests. |
| [CostChoice](LinearCycles/CostChoice.lean) | Conditioning on the local avoidance events increases the expected cost of a local test by at most two under the neighborhood bounds. The selected outcome has positive mass. |
| [Code](LinearCycles/Code.lean), [SparseCode](LinearCycles/SparseCode.lean) and [LocalPayment](LinearCycles/LocalPayment.lean) | A sparse record for each region of mixed vertices. Each draw stores a grid level, bit and optional nearby center. The decoder is independent of the cut. It marks every required vertex and estimates the score within $1/20$ at every marked vertex. Only nearby crossings pay for the record. |
| [Cover](LinearCycles/Cover.lean), [RecordCount](LinearCycles/RecordCount.lean) and [FixedCover](LinearCycles/FixedCover.lean) | At the fixed scale, every cut has a partition into local directed lists. The combined weight of a part with $s$ locations is at least $Bs/(10^{12}L)$. At most $\exp(5Ls)$ possible records of size $s$ have a location within $100r$ of a specified vertex. The same decoder works for all cuts. |
| [FixedCenters](LinearCycles/FixedCenters.lean) | The slow-step alternative is strengthened to give actual pruned triples and a center set passing all five sampling tests, including the relative test. The tolerance is fixed before the scale. |
| [Allocate](LinearCycles/Allocate.lean), [Products](LinearCycles/Products.lean) and [Deletion](LinearCycles/Deletion.lean) | Greedy deletion below unit capacity. With expected weighted incidence at most $u/10$, the probability that any feasible allocation reaches $u$ is at most $\exp(-u/(2k^2 r_*))$. |
| [Bands](LinearCycles/Bands.lean), [SampleLists](LinearCycles/SampleLists.lean) and [TestIndex](LinearCycles/TestIndex.lean) | Local choice by record size. Given the rank, locality, incidence, count and size bounds, one two-color sample with deletions preserves both counts on each list to within $T/20$. Including the center tests gives at most $\exp(6Ls)$ lists of size $s$ near a given vertex. |
| [Sampled](LinearCycles/Sampled.lean), [BalanceInput](LinearCycles/BalanceInput.lean) and [TourScale](LinearCycles/TourScale.lean) | Simultaneous list estimates on the actual network imply the needed cut, degree and mandatory arc counts. |
| [ChargeCycle](LinearCycles/ChargeCycle.lean) | Given a local law for the endpoints and turns, with per-color probability $pW_{ij}$ and expected incident charge at most $pW_{ij}/1000$, the cycle has length at least $pn/2$. The charges are $10^6/(pB)$ per failure and $10^{12}/(pB)^2$ per ordered intersection on four distinct arcs. The theorem uses $L\ge 10^{18}$ and $pB\ge L^3$. |
| [Visit](LinearCycles/Visit.lean), [Joint](LinearCycles/Joint.lean) and [TrafficCost](LinearCycles/TrafficCost.lean) | Bounds on the expected incident charge from the two marginal sums, the pruned triple estimates and a stationary visit bound. Independence is used only on disjoint pairs of turns in the intersection estimate. |
| [SymmetricRoute](LinearCycles/SymmetricRoute.lean) | A uniform automorphism translates an arbitrary system of bounded simple paths. The resulting expected visit profile satisfies the required pointwise stationary bound by mass transport. |
| [ArcCosts](LinearCycles/ArcCosts.lean) and [WalkCycle](LinearCycles/WalkCycle.lean) | In the fixed-scale cover, the actual arc law and translated walks satisfy all hypotheses of the tour argument. For $p=1/((10r)^2 L^2)$ the original digraph has a simple cycle of length at least $pn/2$. |
| [Sperner](LinearCycles/Sperner.lean), [Shrink](LinearCycles/Shrink.lean) and [CommonPoint](LinearCycles/CommonPoint.lean) | Parity for any number of subdivisions, coordinate diameter decay, and a common point for continuous costs with a pointwise bound on their weighted average. |
| [OrbitLaw](LinearCycles/OrbitLaw.lean) and [CommonRows](LinearCycles/CommonRows.lean) | The lazy orbit law and the common choice of probabilities given continuity and the average bound. Coordinates may index individual arcs, with repeated orbit laws. |
| [BestRoute](LinearCycles/BestRoute.lean), [SlotWeights](LinearCycles/SlotWeights.lean) and [SlotReach](LinearCycles/SlotReach.lean) | With the manuscript’s symmetrized slot coefficients, the supremum of products along walks gives the exponentiated negative distance. It is continuous, has total weight at most two per row and gives the raw displacement bound. An integral radius $t$ costs at most $tM$ underlying steps when every piece costs at most $M$. |
| [InformationLoss](LinearCycles/InformationLoss.lean), [LossBounds](LinearCycles/LossBounds.lean) and [StopRows](LinearCycles/StopRows.lean) | For a provisional law, the retained mass satisfies the tag-weighted endpoint bound and the terminal mass satisfies the score restriction. The proof includes criteria for zero and forced stopping, and continuity of weighted contributions even when earlier survival vanishes. The interval estimates establishing the criteria for the constructed laws are a separate step. |
| [OrderedLoss](LinearCycles/OrderedLoss.lean), [WordPartition](LinearCycles/WordPartition.lean) and [SplitInduction](LinearCycles/SplitInduction.lean) | Insert the crossing tests in increasing order of interval length. Isolate the two ends and retain all proper internal tests. If the charges are bounded by $r_l$ relative to each split, $4\sum l r_l\le\epsilon$ suffices for the splitting inequality. |
| [RecursiveTest](LinearCycles/RecursiveTest.lean), [RecursiveCost](LinearCycles/RecursiveCost.lean) and [UntilStop](LinearCycles/UntilStop.lean) | The recursive information test on independent words, its normalization and its cost under the provisional law. Given the bounds for earlier tests, the induction proves positivity and the split estimate through the provisional law at the first certain stop. |
| [MultipleBlocks](LinearCycles/MultipleBlocks.lean), [TagJoint](LinearCycles/TagJoint.lean) and [SpacingBudget](LinearCycles/SpacingBudget.lean) | Disjoint block tests have joint cost at most $(4p)^j$ for $j$ blocks of isolated cost $p$. The total charge from tag spacing is at most $124416/m$ for sizes above $m$ with tail at most $2/H^{20}$. |
| [Divergence](LinearCycles/Divergence.lean), [ChainCost](LinearCycles/ChainCost.lean) and [TwoSided](LinearCycles/TwoSided.lean) | The finite entropy and variation bounds for observed lazy steps in terms of two comparisons with reference laws for the entire trajectory. The construction of a family satisfying the hypotheses is separate. |
| [CutWeights](LinearCycles/CutWeights.lean), [ShiftedCost](LinearCycles/ShiftedCost.lean) and [CutSmooth](LinearCycles/CutSmooth.lean) | Tilted weights from suffix minima, the cost of shifting the cut and the summed entropy cost. The average variation is at most $10^{-6}$ under explicit density, score and exceptional-mass hypotheses. Those inputs for the terminal walk construction remain to be proved. |
| [Guess](LinearCycles/Guess.lean) and [GuessMix](LinearCycles/GuessMix.lean) | Bounds for short lists of guesses for a middle vertex are preserved by mixing and appending further walks. They control the exceptional mass directly. |
| [LengthLoss](LinearCycles/LengthLoss.lean), [CommonLength](LinearCycles/CommonLength.lean) and [Junction](LinearCycles/Junction.lean) | For continuous weighted endpoint laws with the averaged row estimate, a common choice of orbit probabilities works even after discarding lengths of weight below $1/S^2$ and normalizing. The two list tests and the support and maximum-entry estimates then imply the kernel bounds used in the cover. |
| [DiffuseCenters](LinearCycles/DiffuseCenters.lean) and [DiffuseCycle](LinearCycles/DiffuseCycle.lean) | A kernel meeting the stated finite bounds gives a cover with any invariant exclusion mask of sufficiently small mass. Taking the empty mask gives a simple cycle of length at least $n/(200r^2L^2)$. |
| [UnboundedScales](LinearCycles/UnboundedScales.lean) | For each fixed $\gamma>0$ the walk-scale kernel bounds with $r=R^4$, $L=R^7$ and $D=\exp(R^\gamma)$ give a cycle of length at least $n/(200R^{22})$ for large $R$. For every sufficiently large $u$ and every fixed $M$ one can either take a uniform linear cycle or force both a large forward ball and $R>M$ for every such walk scale with $4R\ge u^{40}$. Existence of this kernel in every large-ball graph is still open in this development. |
| [Transport](LinearCycles/Transport.lean) | Two-sided stopped concentration for simultaneous finite martingales with the exponent constant $1/(32(C+1))$. |
| [Tilt](LinearCycles/Tilt.lean) and [Windows](LinearCycles/Windows.lean) | The conditional exposure identity, mean absolute change, six-coordinate comparison and cost of adding a window in Section 5.5. |
| [Reservations](LinearCycles/Reservations.lean) and [HitMass](LinearCycles/HitMass.lean) | Concentration of families of path tests given the initial, budget and joint jump bounds. The jump outside the event supports is at most three times the maximum hit mass. |
| [Oscillation](LinearCycles/Oscillation.lean) and [OscTail](LinearCycles/OscTail.lean) | The jump and variance bounds for an arbitrary coordinate oscillation estimate, with an exponential upper tail using a looser absolute constant. |
| [Correction](LinearCycles/Correction.lean), [Comparison](LinearCycles/Comparison.lean) and [Variance](LinearCycles/Variance.lean) | The single-contact feedback inequality, comparison drift and clipped update given the stated error allowances, and the variance calculation for the distant sum. |
| [Degree](LinearCycles/Degree.lean) | A linear cycle whenever the minimum indegree is at least a fixed positive fraction of the order. |
| [Consequence](LinearCycles/Consequence.lean) | The path ratio for possibly disconnected graphs and the undirected bound at a fixed small-growth scale. The unrestricted implications of a uniform bound are in [Component](LinearCycles/Component.lean) and [Undirected](LinearCycles/Undirected.lean). |
| [Marks](LinearCycles/Marks.lean) | Simultaneous marked trimming and an explicit positive cycle fraction when the requisite cyclic walks and mark counts are available. |

The covering proof uses slightly different constants from the manuscript. A uniform grid suffices for encoding small weights. The record also stores the rounded score at each location. If two cuts share a record, their scores stay within half a unit along underlying walks of length at most $16r$ from a location. This determines nearby center colors. Each arc has a realization of length at most $6r$, so one can recover both lists by inspecting tails within $10r$ of a location. The location set is connected at range $42r$.

In `Tour.incident_cycle` one starts with two colors of arcs, at least four mandatory arcs, a cut condition for balancing and a mandatory arc across each nontrivial directed cut. Each occupied center has at least $t+1$ mandatory exits and at most $M$ exits in total. For each incoming or outgoing arc, the sum of failure costs $k+1$ and intersection counts on four distinct arcs must be at most $a(k+1)$. The proof uses $t\ge4$, $160(a+1)\le t$ and $1600Mk\le t^2$. It makes no assumption that a compatible matching already exists. The data are constructed for the fixed-scale cover in `Tests.covered_cycle`.

The small-growth proof uses the earlier proved finite tripling structure theorem, a central commutator count and lifting from free abelian actions. It introduces no structural axiom. The fixed-scale case is complete. The translated path law only guarantees one retained vertex per turn. A positive fraction of the whole order when the required scale grows calls for additional estimates. The growing-scale kernel, graph-specific bounds for simultaneous reservations and iterative disjoint selection needed for the large-growth argument have not been established here. The general target is defined as `LinearCycles.DirectedLinear`. The implications using `LinearBound δ` do not prove the existence of δ. None of these assertions is assumed by the proof of Theorem 1.1.

## Build and check

Use Lean 4.35.0 and the committed Lake manifest. The pinned [earlier Lean project](https://github.com/methuku-git-hub/Nearly-linear-directed-cycles-in-vertex-transitive-digraphs/tree/16f43c7731a2d973e989c5e9006b62088dd3068d/directed-cycles-lean) supplies the graph definitions and existing library results. The [earlier Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-10-27-000007&version=1) concerns the near-linear theorem only.

```sh
lake exe cache get
lake build LinearCycles CycleGap.Solution
lake env lean Audit.lean
sh scripts/check.sh --fresh
```

The last command also builds the separate comparison statement. Its one deliberate placeholder is confined to `CycleGap/Challenge.lean`. The proof tree has no placeholders or additional axioms. The audit checks that each listed declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. Fresh replay may take several minutes.

On Linux with Bubblewrap and working namespaces, run the [Comparator configuration](comparator.json) with the pinned toolchain.

```sh
lake comparator --config comparator.json
```

The Challenge imports Mathlib alone. The two modules have distinct names under `CycleGap` to avoid collisions with the pinned dependency. [Metadata](formalization.yaml) records provenance and scope. The mathematical manuscript is not part of this repository.

The Lean development was produced with OpenAI Codex under Abhishek Methuku’s direction. The software is licensed under [Apache-2.0](LICENSE).
