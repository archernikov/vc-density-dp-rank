# A guide to the proof

This guide covers the two rank identities. For the failure of the endpoint
bound in Section 10, see the [graph construction](ENDPOINT.md).

The most useful place to start is the short proof of
[`countable_growth`](VCdensity/DensityRank.lean#L23). Read it as a contradiction argument. An excess
of traces gives many independent products. These yield a sequence of
finite samples with incompatible properties. The rest of the development
proves each of those implications. All declaration links below are in
the `VC` namespace.

| Step in the working manuscript | Lean entry points |
|---|---|
| §1, the lower bound and the two statements | [`Depth.lower`](VCdensity/Patterns.lean#L120), [`density_of_rank`](VCdensity/DensityRank.lean#L50), [`home_rank`](VCdensity/Subadditivity.lean#L599) |
| §2, large families of products | [`manyProducts_of_not_growth`](VCdensity/Finite/Compression.lean#L397), [`ManyProducts.peak`](VCdensity/Samples/Maximality.lean#L152) |
| §2, nested partitions and matching | [`Tower.Best.effective`](VCdensity/Walk/Entropy.lean#L446), [`Peak.samples`](VCdensity/Samples/Matching.lean#L323) |
| §3, selection at a cut | [`Samples.cuts`](VCdensity/Selection/Avoidance.lean#L225), [`Samples.cast_exists`](VCdensity/Selection/Object.lean#L52), [`Samples.Cast.picked`](VCdensity/Selection/Object.lean#L513) |
| §§4–5, replacement and independence | [`Home.strong`](VCdensity/Types/Replacement.lean#L317), [`Home.geom`](VCdensity/Geometry/Matroid.lean#L588), [`Home.indep_iff`](VCdensity/Geometry/Matroid.lean#L598) |
| §6, decomposition and deletion | [`Home.decompose_over`](VCdensity/Geometry/Decomposition.lean#L367), [`Home.delete`](VCdensity/Geometry/Separation.lean#L129) |
| §7, line and path arguments | [`Home.line`](VCdensity/Geometry/Propagation.lean#L222), [`Home.Path.transmit`](VCdensity/Geometry/Separation.lean#L231), [`Home.Picked.no_path`](VCdensity/Geometry/Separation.lean#L283) |
| §8, short routes from resampling | [`Exponents.schedule`](VCdensity/Graph/Paths.lean#L495), [`graph_theorem`](VCdensity/Graph/Conclusion.lean#L128) |
| §9, applying both arguments to the same sample | [`finish`](VCdensity/Graph/Conclusion.lean#L254), [`Samples.exclude`](VCdensity/Selection/Object.lean#L525) |
| Auxiliary arguments on rank and coding | [`subadditivity`](VCdensity/Subadditivity.lean#L591), [`coding`](VCdensity/Samples/Coding.lean#L154), [`jointDensity_eq`](VCdensity/Conventions.lean#L97) |

The ordering of the modules follows dependencies. For example, the
argument on resampling in §2 is reused in §8, and the selection of §3
is assembled last. The guide describes the mathematical interfaces
between these parts. The complete proofs are in the linked sources.

## 1. Two elementary reductions

Suppose $p(x)$ has an ICT pattern of depth $r>0$. Tag the row formulas
by equality patterns on additional parameters. One formula now has
at least $N^r$ distinct traces on $rN$ positions, because the trace
recovers the choice in every row. That proves the lower bound even
when the row formulas originally had different parameter lengths.
For $r=0$ the lower bound is automatic. In the absence of depth one
there is even a common finite bound on the number of realizations,
by the equality test. See [`tag`](VCdensity/Patterns.lean#L59), [`positive_depth_witness`](VCdensity/Density.lean#L83) and
[`bounded_of_not_depth_one`](VCdensity/Patterns.lean#L366).

For the reverse inequality, exclude depth $r+1$ and fix one formula
$\varphi$. We can reduce to a countable language **while preserving
that exclusion**. For each proposed common formula for the rows there
is a finite length for which the grid is impossible. Compactness
gives a finite conjunction from $p$ already forbidding it. Its
symbols need not be in the current sublanguage. Adjoin their supports
for each candidate and iterate countably often. Each formula in the
union occurs at some stage. The reduct theory retains the relevant
sentences, and any original realization still realizes the reduced
type. This is the content of [`finite_grid_fragment`](VCdensity/Patterns.lean#L301), [`Reduct.preserve`](VCdensity/Reduct.lean#L303)
and [`growth_of_rank`](VCdensity/DensityRank.lean#L34).

An auxiliary fact needed throughout is **finite subadditivity**.
If the two projections of a type have ranks bounded by $u$ and $v$,
the joint rank is bounded by $u+v$. The proof works with finite
blocks. Mark one position in each row, then evaluate the possible
second-coordinate witnesses to all tests on short blocks. Product
Ramsey makes the answers depend only on the positions of the marks
relative to the blocks. A maximal family of rows on which the answers
stay unchanged can have size at most $v$, since all its configurations
then occur in a single fiber. Each other row admits a change detected
using that row and the unchanged rows. Pairing the two tests gives the
remaining pattern on the first projection. The finite obstruction on
the second projection uses one finite fragment of its type.
See [`Block.split`](VCdensity/Subadditivity.lean#L355), [`Fiber.coding`](VCdensity/Subadditivity.lean#L497) and [`subadditivity`](VCdensity/Subadditivity.lean#L591).
Together with [`Depth.unary_copies`](VCdensity/Patterns.lean#L382), this gives the factor $m$ in
the home-sort assertion.

## 2. Why one degree suffices

On the truth vectors over $n$ positions consider the real columns

$$
F_S(u)=\mathbf 1_{S\subseteq u}.
$$

Down-compress the family of truth vectors until it is a lower set.
The containment matrix of this lower set is unitriangular. The
independence of the chosen columns survives undoing each compression.
Subtract the two rows of each surviving pair to isolate the columns
containing the compressed coordinate, then use the projection for the
other columns. The number of supports is the original trace count
and the degrees are bounded by a fixed VC dimension $D$. This is
[`compression_basis`](VCdensity/Finite/Compression.lean#L132).

Write $\partial H$ for the immediate lower shadow of $H$. If every
subfamily in degree $r+1$ satisfies $|H|\le C|\partial H|$, the same
inequality holds in all higher degrees. Take the links at each
coordinate and sum their sizes. At degree $t+1$ each set contributes
$t+1$ times on the left and its shadow has multiplicity at most $t$
on the right. This proves [`propagate_shadow`](VCdensity/Finite/Compression.lean#L219) without ordering the
supports. The total is at most $(D+1)n^r C^D$ for $C\ge1$.
Consequently failure of an $O(n^{r+\varepsilon})$ bound gives some
$a>0$ and arbitrarily large samples with an independent family of
degree $r+1$ satisfying

$$
|H|>n^a |\partial H|.
$$

This is the predicate [`ManyProducts`](VCdensity/Finite/Compression.lean#L361). Its strict inequality
also ensures nonemptiness.

The labels may initially lie in a sort on which formulas have
unbounded VC dimension. We recode them on a finite set of realizing
objects that preserves linear independence. In any finite subclass
of traces a bounded number of bits isolates some member. Use a
bounded sample of the error sets to force agreement with a target.
Isolation inside that restriction gives a weak predictor. Repeat
with weights doubled on the errors and use a bounded sample of
predictors to preserve the majority. Existence of an instance with
the prescribed bits is first-order. Equality tags combine the finite
choices. Thus all new parameters are fixed-length tuples of
realizations of $p$. See [`Teaching.isolate`](VCdensity/Finite/Majority.lean#L144), [`Boost.ensemble`](VCdensity/Finite/Majority.lean#L251),
[`majority`](VCdensity/Finite/Majority.lean#L298) and [`coding`](VCdensity/Samples/Coding.lean#L154). This finite argument avoids a minimax step.

## 3. Freezing rows and matching the remaining labels

Set $k=r+1$. Maximize the number $s$ of ICT rows retained together
with $d=k-s$ active labels. For each choice $q$ of one entry per
row, consider the region where exactly those entries hold. On that
region require linear independence of columns indexed by a fixed
finite set $V$,

$$
Z_q(v)(x)\prod_{i=1}^d F_{A_i(v)}(x),\qquad v\in V.
$$

A convenient simplification in [`Rack`](VCdensity/Samples/Coding.lean#L190) is that **different vertices
can carry the same active tuple**. All the inactive factors are
absorbed into a function $Z_q(v)$. There is no need to make the
number of completions of each active tuple constant. The projection
that drops coordinate $i$ retains $Z_q(v)$. [`Rich`](VCdensity/Samples/Coding.lean#L238) says we can
ask for any fixed power $g^t$ of gain over the size of each
projection while keeping $|V|\le g^K$ for a fixed $K$ depending
on $t$. The scale $g$ can be arbitrarily large for each row length.
The initial family supplies $s=0$. Independence implies realizability
of all choices, so $s\le r$ and $d>0$. See [`ManyProducts.peak`](VCdensity/Samples/Maximality.lean#L152) and
[`Peak.forbid`](VCdensity/Samples/Maximality.lean#L228).

There are three further requirements on the sequence of samples.

1. **One resampling estimate for all deletions.** Refine the active
   deletion maps $A_{-i}$ by nested partitions $C_i$. For a partition
   $P$ write $L(P)=\sum_{v\in V}\log|P(v)|$, with $P(v)$ the cell of
   $v$. Minimize the finite sum

   $$
   \sum_i \bigl[L(A_{-i})-L(A_{-i}\vee C_i)+\tau L(C_i)\bigr].
   $$

   Here $\vee$ records both values. A rectangle violating the desired
   mixing bound gives a bit by which to split the current and all
   subsequent partitions. Two estimates on log fiber sizes contradict
   minimality. The cost also bounds how many first-level cells a
   deletion can meet after a small exceptional part is removed.
   A choice of one cell preserves enough gain. See [`Tower.optimal`](VCdensity/Walk/Entropy.lean#L248),
   [`Tower.Best.rect`](VCdensity/Walk/Entropy.lean#L379) and [`Tower.improve_root`](VCdensity/Walk/Projections.lean#L344).

   The resulting walk averages successively within the refined
   deletion fibers. Lean uses reciprocal exponents. For $0<q<p<1$
   and $f\ge0$, [`Improves`](VCdensity/Walk/Resampling.lean#L379) supplies $g\ge0$ with
   $\mathbb E g\le\mathbb E f$ and
   $T(f^p)\le C(\mathbb E f)^{p-q}g^q$.
   This gives a uniform $L^{1/p}$ to $L^{1/q}$ estimate.
   Combining the local gains with Hölder and pruning poorly
   represented fibers gives [`Spread`](VCdensity/Walk/Projections.lean#L338) and [`spread_sparse`](VCdensity/Samples/Matching.lean#L262).
   In particular, for a sufficiently small set, its mass is at
   most an arbitrarily small constant times the sum of the masses
   of its deletion cylinders.

2. **Few small truth cells.** For each $q$ take a square invertible
   evaluation matrix. A partition of its rows into truth cells
   permits an allocation of equally many columns to each cell
   giving invertible diagonal blocks. Call a cell eligible for a
   deletion value when it receives a sufficient fraction of that
   fiber. If many small cells carry substantial total mass, either
   the preceding sparsity estimate fails or many distinct cells
   are eligible together. In the latter case a dense box of choices
   and a Ramsey argument on distinct truth strings isolate a new
   row by exclusive disjunction, contradicting maximality. The
   threshold on cell size is independent of the number of instances
   in a fixed list. See [`Minor.allocate`](VCdensity/Finite/Allocation.lean#L101), [`Rack.Assignment.install`](VCdensity/Samples/Maximality.lean#L471)
   and [`Peak.small_cells`](VCdensity/Samples/Boxes.lean#L528).

3. **A rare comparison that succeeds on matched pairs.** Replace each
   active factor by its difference from a close representative on
   the evaluation sets. Each error term loses one coordinate and
   its rank is controlled by the corresponding projection count.
   One nonzero term of a determinant on a large minor matches
   columns to distinct objects where the differences are nonzero.
   Complete this to a permutation. For each coordinate the comparison
   fails with probability at most $1/\ell$ on the matching, and
   succeeds with probability at most $1/\ell$ against each fixed
   actual label, for row length $\ell$. See [`Minor.differ`](VCdensity/Finite/Allocation.lean#L210),
   [`Rack.Matched`](VCdensity/Samples/Matching.lean#L81) and [`match_bound`](VCdensity/Samples/Matching.lean#L136).

[`Peak.samples`](VCdensity/Samples/Matching.lean#L323) packages all three requirements with $\ell\to\infty$.

## 4. Selecting the object, rows and labels together

Use a nonprincipal ultraproduct $M$ of the sample models, inside
a larger elementary extension $\Omega$. The proof constructs the
saturation and homogeneity it uses. See [`large_extension`](VCdensity/Model/Extension.lean#L524),
[`diagonal`](VCdensity/Model/Ultraproduct.lean#L22), [`Limit.sat`](VCdensity/Model/Ultraproduct.lean#L131) and [`port`](VCdensity/Model/Ultraproduct.lean#L223). A `Pack` is a countable set
of elements of $\Omega$. [`Low`](VCdensity/Model/LocalRank.lean#L69) bounds a pack by enclosing it in
a finite tuple satisfying a partial type of bounded rank. [`Tame`](VCdensity/Model/LocalRank.lean#L73)
asks for a finite bound separately on each element. Finite tame
packs have a common finite bound by subadditivity.

The following distinctions are important for the geometry.

* [`Home.Inv`](VCdensity/Types/Invariance.lean#L33) means that the type over $M$ is invariant over some
  countable part of $M$. [`Home.Co`](VCdensity/Types/Invariance.lean#L35) for $a,b$ means that $b$ can
  be moved into $M$ by an automorphism fixing $a$ and any prescribed
  countable part of $M$.
* [`Home.Free`](VCdensity/Types/Invariance.lean#L38) for $a,b$ requires both invariance of $a$ and this
  movement of $b$. We say that $a$ is free over $b$. [`Home.Indep`](VCdensity/Types/Independence.lean#L29)
  requires freeness in both directions.
* [`Home.Distant`](VCdensity/Types/Independence.lean#L26) for $a,b$ allows us to move $a$ over $M$ first,
  obtaining $a'$ free over $b$ and satisfying `Co` in the reverse
  direction. When both types are invariant, this expresses
  commutation of the two products. The actual pair may still be
  dependent.
* [`Home.Cross`](VCdensity/Types/Independence.lean#L429) over $C$ requires each member of a finite family
  to be free over $C$ together with all the others. If all fail
  freeness over $C\cup X$ and $X$ has rank at most $r$, there are
  at most $r$ members. The proof produces rows and converts their
  failures to an ICT pattern. See [`Home.Cross.bound`](VCdensity/Types/Powers.lean#L629) and [`Rows.pattern`](VCdensity/Types/Powers.lean#L401).

There is a useful **replacement lemma**. Suppose a finite tame $a$
is free over $B$, distant from $t$, and fails freeness over $t$.
For any tame $C$ one can keep the two freeness conditions and
replace $a$ by a finite tame $d$ distant from $C$. The proof marks
a maximal number of broken pieces in an indiscernible word and
uses a limit at a cut between long buffers. Failure of replacement
would make it possible to introduce another break. Local finite
rank controls both the number of breaks and alternation at the
cut. See [`Home.fresh_cut`](VCdensity/Types/Cuts.lean#L430) and [`Home.strong`](VCdensity/Types/Replacement.lean#L317).

### A finite record argument

The selection needs two properties at once. A finite list of
truth values must predict the object's type with a fixed margin.
Events involving the matched labels must also retain positive
mass when more instances are specified. In Lean these follow from
one choice of ultrafilter.

First choose the row indices. The avoidance argument in
[`Unlikely.avoid`](VCdensity/Selection/Array.lean#L216) and [`Samples.cuts`](VCdensity/Selection/Avoidance.lean#L225) arranges the small-cell
estimate along the selected indices while allowing the required
moves of the rows. For a fixed formula scheme, give the small
cells a total allowance $c>0$ and let $\delta>0$ be the resulting
threshold. Call an event $E$ **tiny** if for every $\eta>0$ there
is a finite list of instances such that eventually every cell of
mass greater than $\delta$ meets $E$ in mass less than $\eta$.
Here and below "eventually" refers to the ultrafilter on the
sample indices.

1. Tiny events for one scheme are closed under finite unions by
   common refinement. There are at most $1/\delta$ large cells,
   so the union has mass at most $c$ up to an arbitrarily small
   error. Assign the countably many schemes allowances with total
   less than one. The complements of all their tiny events have
   the finite intersection property. Extend them to an ultrafilter
   $U$ on sampled points. See [`Slice.Tiny`](VCdensity/Selection/Records.lean#L80), [`Slice.Tiny.bound`](VCdensity/Selection/Records.lean#L114)
   and [`Slice.select`](VCdensity/Selection/Records.lean#L196).
2. Fix the truth assignment chosen by $U$ for one scheme. Take a
   finite restriction whose cell can lose less than $\delta$ in
   any further finite refinement along the chosen answers.
   Existence follows simply by counting the number of possible
   drops of size $\delta$. For $E\in U$, its intersection with
   this cell is still in $U$ and hence cannot be tiny. On every
   refinement some large cell meets this intersection in uniformly
   positive mass. It must be the chosen cell, since any other
   large cell inside the restriction would cost more than
   $\delta$. This proves [`Slice.Selects.support`](VCdensity/Selection/Records.lean#L313).
3. Apply the same small-drop argument with a fraction of the
   positive lower bound. A fixed finite restriction now separates
   the mass of agreements from the mass of errors for **each**
   further instance. Bounded sampling gives a predictor, which
   yields invariance and commutation with the approximated label
   type. See [`Slice.Selects.margin`](VCdensity/Selection/Records.lean#L338), [`Slice.classify`](VCdensity/Selection/Support.lean#L332),
   [`Slice.Shows.inv`](VCdensity/Selection/Prediction.lean#L276) and [`Predicts.commute`](VCdensity/Selection/Labels.lean#L262).

The joint choice in [`Samples.cast_exists`](VCdensity/Selection/Object.lean#L52) gives a tuple $X$,
an independent family of $s$ rows, and a label tuple $h$ of
length $d$ in blocks. The row tests and the rare matched comparisons
show failure of freeness over $X$ for each row and each label
block. The whole label tuple is distant from $X$ and independent
of the rows. See [`Samples.Cast.picked`](VCdensity/Selection/Object.lean#L513). The positive mass
conclusion survives for tests involving the joint tuple by
[`Samples.Cast.protects`](VCdensity/Selection/Object.lean#L85).

## 5. Why the selected labels cannot reach a free endpoint

Work over an additional countable base $C$. A [`Home.Witness`](VCdensity/Geometry/Placement.lean#L254)
for $a$ is a finite tame $d$ free over $C$, distant from
$C\cup a$, but failing freeness over $C\cup a$. A [`Home.Probe`](VCdensity/Geometry/Placement.lean#L251)
is a finite tame tuple free over and distant from $C$.
A [`Home.Point`](VCdensity/Geometry/Placement.lean#L391) has witnesses, but cannot have two independent
ones, with this latter condition persisting over the extensions
specified by [`Home.Safe`](VCdensity/Geometry/Placement.lean#L388). A point is in the [`Home.region`](VCdensity/Geometry/Placement.lean#L397)
of $u$ if every one of its witnesses fails freeness over $C\cup u$.

A finite family of points is independent if one can choose
witnesses simultaneously satisfying `Cross` over $C$. The
intersection argument [`Home.Joint.inter`](VCdensity/Geometry/Matroid.lean#L470) leads to exchange and
augmentation. The resulting [`Home.geom`](VCdensity/Geometry/Matroid.lean#L588) is a Mathlib matroid.
The region of a probe is a finite-rank flat by [`Home.Probe.finite`](VCdensity/Geometry/Orbits.lean#L175)
and [`Home.Probe.closed`](VCdensity/Geometry/Orbits.lean#L210).

The following three steps explain the use of this matroid.

1. **Decomposition.** Over an allowed extension $C$ find an
   independent family $I$ of points in the region of $X$ whose
   size bounds every independent witness family for $X$.
   One maximizes the length of witness lists and arranges for
   their members to witness points. Stabilization uses countable
   unions of allowed extensions. The result is a basis by
   [`Home.Frame.basis`](VCdensity/Geometry/Decomposition.lean#L327). Importantly, [`Home.decompose_over`](VCdensity/Geometry/Decomposition.lean#L367)
   allows $C$ to be chosen free over $X$ together with a specified
   countable tuple. We can thus choose $C$ **after** a path has
   been proposed.
2. **Deletion.** Start with the $s$ rows and $d$ labels, with
   $s+d=r+1$. If a point of $I$ is missing from the region of
   the accumulated rows and all labels except one, use this
   failure to add a new row and discard that label. Every
   nonempty remaining block of labels provides one further
   independent witness. Thus after $t$ deletions,
   $s+t+1\le r$, leaving at least two labels. Maximize the
   row count. Writing $D$ for the accumulated rows and $H$
   for the remaining indices, the conclusion of [`Home.delete`](VCdensity/Geometry/Separation.lean#L129)
   is

   $$
   I\subseteq\operatorname{region}_C(D\cup h_{H\setminus\{i\}})
   \qquad\text{for every }i.
   $$

   In particular this works for moves changing a coordinate
   outside $H$ as well.
3. **Propagation.** In an indiscernible sequence of points over
   $M\cup C$ lying in the region of one probe, the first two
   cannot be independent. Otherwise the argument in
   [`Home.Scene.panel`](VCdensity/Geometry/Frame.lean#L428) and [`Home.Panel.bound`](VCdensity/Geometry/Propagation.lean#L203) would give
   arbitrarily many broken rows against a fixed finite rank
   bound. This is [`Home.line`](VCdensity/Geometry/Propagation.lean#L222). It gives equality of singleton
   closures in [`Home.Linked.parallel`](VCdensity/Geometry/Propagation.lean#L250).

A step joins the first two terms of an indiscernible sequence
over $M$, in either orientation, with all but one coordinate
block shared. Lift the step over the fresh base using [`Step.lift`](VCdensity/Types/Lifting.lean#L212).
The deletion condition puts each point in a flat defined using
only the unchanged coordinates and the auxiliary probe. Propagation
through the path now follows from the parallelism result. If the
endpoint were free over $X$, [`Home.Path.copies`](VCdensity/Geometry/Separation.lean#L186) would give
arbitrarily many disjoint translates of $I$ inside a jointly
independent set, fixing $C$ and the retained block of the initial
tuple. By [`Home.Copies.bound`](VCdensity/Geometry/Frame.lean#L84) their number is at most the rank
bound of that block. Hence [`Home.Path.transmit`](VCdensity/Geometry/Separation.lean#L231) and
[`Home.Picked.no_path`](VCdensity/Geometry/Separation.lean#L283).

For a fixed length $\ell$, compactness turns the conclusion into
a finite test. Start with a countable set $Y$ of approximating
labels in $M$, chosen by [`stock`](VCdensity/Samples/Lists.lean#L131). There are finitely many tests
$B$ for a step and a formula $\chi(X,z)$ over $M$ which holds on
all endpoints of length-$\ell$ routes from $h$ using the relaxed
relation [`Arc`](VCdensity/Geometry/Formulas.lean#L191), and fails on all of $Y$. Otherwise a genuine
path would reach an endpoint approximated over $M\cup X$ by $Y$,
and that endpoint would be free. See [`Home.Picked.separator`](VCdensity/Geometry/Separation.lean#L367).

## 6. Why resampling forces short routes

The order of the quantifiers in [`graph_theorem`](VCdensity/Graph/Conclusion.lean#L128) closes the
argument. Given the exponents, number of coordinates and a bound
on the rank of the label type, it gives **one radius** before
choosing the graph formula, its parameters, a positive-mass subset
or even its lower mass bound. Suppose a definable reflexive
symmetric graph on labels joins the labels in each deletion
fiber on that subset. Then the masses of balls of this radius
cannot all tend uniformly to zero there.

Here are the steps of the contrapositive argument.

* Hold the set of starting points at positive mass. Use the
  sparsity estimates to find common scales for the growth of
  neighborhoods, as in [`Spread.levels`](VCdensity/Graph/Volumes.lean#L307). The sizes of the
  levels may depend on the sample.
* A relation with small sections and controlled VC dimension
  is unlikely between the two ends of a sufficiently improving
  reversed and forward walk. The proof [`Improves.separate`](VCdensity/Graph/Chaining.lean#L532)
  uses successively finer finite approximations and sums the
  errors. Apply it to the relation of being close. In
  [`rendezvous`](VCdensity/Graph/Fans.lean#L642), the selected centers are far apart and admit
  paths to a common endpoint. A portion of each path can avoid
  a small exceptional set that depends on the selected centers.
  [`Exponents.schedule`](VCdensity/Graph/Paths.lean#L495) puts these choices together at the
  required scales under the assumption of uniformly small balls.
* Pass to the ultraproduct. At one end there is an indiscernible
  sequence of separated centers. Following paths towards a
  common endpoint, use the first change in a test on blocks
  of the sequence. The change gives a new row of bounded
  multiplicity while preserving all choices in the old rows
  within a controlled ball. See [`first_change`](VCdensity/Graph/Tests.lean#L479), [`flat_block`](VCdensity/Graph/Tests.lean#L315),
  [`Flat.insert_row`](VCdensity/Graph/Rows.lean#L349) and [`Prepared.succ`](VCdensity/Graph/Rows.lean#L502). Iterating gives
  [`Schedule.rows`](VCdensity/Graph/Conclusion.lean#L40).
* Bounded multiplicity on the type suffices. For each choice
  fix a realizing tuple. Sample a finite subarray independently.
  For a specified unwanted extra hit, the offending cell can be
  varied without changing the chosen tuple. Only boundedly many
  values hit, so a union bound removes all extra hits at once.
  This is [`Jointly.depth`](VCdensity/Graph/Conclusion.lean#L71), contradicting the rank bound for
  the labels.

For the application, a finite set of tests $B$ need not make
every pair from a deletion fiber adjacent in the relaxed graph.
A bounded list of centers per fiber permits a finite coloring.
Points of the same color in a fiber share an intermediate
neighbor. Pass to a single color vector on a positive fraction
and use the square of the relation. Thus the fixed radius can
be doubled **before** choosing $B$. This is [`Retains.heavy`](VCdensity/Graph/Conclusion.lean#L168).

Now choose $B$ and $\chi$ by the separator of §5 at this doubled
radius. The record argument gives a fixed positive fraction of
vertices whose sections miss any prescribed finite sublist of
$Y$. For each $\eta>0$, some finite sublist meets all sections
of mass greater than $\eta$. Thus the same positive fraction
can have section masses at most $\eta$, however small $\eta$
is. This is precisely the property ruled out in the preceding
paragraph. See [`Avoids.light`](VCdensity/Graph/Conclusion.lean#L233), [`finish`](VCdensity/Graph/Conclusion.lean#L254) and [`Samples.exclude`](VCdensity/Selection/Object.lean#L525).

## 7. Reading the result in other conventions

These arguments can be checked independently of the upper bound.

* [`depth_iff_ict`](VCdensity/Equivalences.lean#L32) puts all countably infinite rows and all their
  paths in one ultraproduct. Conversely, restricting the rows gives
  the finite configurations. [`RealizesLimits.typeGrowth_iff`](VCdensity/Equivalences.lean#L284)
  compares indexed samples to type counts on finite sets, including
  the conversion from eventual growth to a bound for every positive
  length.
* [`depth_iff_mutual`](VCdensity/Mutual.lean#L194) identifies the same depth using mutually
  indiscernible rows broken by one realization. In the forward
  direction a single Ramsey thinning on the lexicographic sum of
  the rows gives [`mutual_limit`](VCdensity/Mutual.lean#L72). In the reverse direction the
  witnessing blocks might overlap. Compare both with one later
  block and retain one disagreement, as in [`Interrupt.disjoint`](VCdensity/Mutual.lean#L116).
  For the chosen cell use this disagreeing pair. At every other
  cell take two equal truth values from a triple. The test for
  a change now isolates the chosen cell. See [`Rows.select`](VCdensity/Types/Powers.lean#L349).
* [`Inp.depth`](VCdensity/Burden.lean#L41) uses mutual indiscernibility to go from
  row-inconsistent inp-patterns to ICT. Conversely under NIP on
  $p$, a finite fragment of $p$ already forbids the relevant
  shattering. Thin the row and test a positive followed by a
  negative instance together with that fragment. Too many such
  pairs would force the forbidden shattering. This yields actual
  row inconsistency, even for tuples outside $p$. See [`Inp.thin`](VCdensity/Burden.lean#L105)
  and [`NIPOn.depth_iff_inp`](VCdensity/Burden.lean#L169).

Finally [`density_le_nat_iff`](VCdensity/DensityRank.lean#L42) and [`density_eq_depth_sup`](VCdensity/Equivalences.lean#L336)
express the result without a choice of an exact rank witness.
The integer bound in [`least_integer_bound`](VCdensity/Conventions.lean#L223) uses the estimate
with $\varepsilon=1$ and leaves the question of attainment at
$r$ for a given type separate from the numerical equality.
