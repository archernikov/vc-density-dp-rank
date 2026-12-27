# Why the exponent need not be attained

The [first two theorems](PROOF.md) identify a numerical infimum. The
third theorem, [`sharp`](Solution.lean#L51), shows how far a bound at the infimum can fail.
For each $h\ge 1$ satisfying $h(n)\le n^\varepsilon$ eventually for
every $\varepsilon>0$, we construct a countably infinite simple graph
$X$ with $\omega$-stable theory of unary dp-rank one and

$$
\lim_{n\to\infty}\frac{\pi^*_{E,X}(n)}{n h(n)}=\infty.
$$

The graph may vary with $h$. Its only relation is adjacency $E(x;y)$.
[`shatter`](Endpoint.lean#L1808) counts the largest number of different neighbor sets on a
sample of size $n$ in this very graph. Repeated entries are allowed.
One can always enlarge the underlying set to size $n$ without reducing
the count, since $X$ is infinite.

All links below point into the `VC.Endpoint` namespace. The proof of
[`construction`](Endpoint.lean#L1840) gives everything above without using the general
VC-density bound. The last step [`equality`](Solution.lean#L40) uses that bound to identify
the density of the **particular formula** $E$ as one. A density below
one would give a linear bound. For $h=1$, [`not_linear`](Solution.lean#L67) gives an
example where the least integer exponent valid for every unary formula
is two, with a separate constant for each formula.

## Finite graphs with many different traces

Section 10 of the manuscript uses random graphs and their incidence
structures. Here the graph is explicit. Its vertices all play the same
role. Two layers supply the parameter sample and need no predicate in
the language.

Fix $d=D+2$ colors and an integer $g=b+2$. For $0\le i<d$ the
integral linear involution [`Reflection.turn`](Endpoint.lean#L1205) sends

$$
(u,v)\longmapsto(v+4i w,w),\qquad w=u-4i v.
$$

Apply a word in the involutions to $(1,0)$. A reduced word has no two
consecutive letters equal. For a nonempty reduced word the result lies
in the cone $v\ne 0$, $|u-4iv|\le |v|$ for the last letter applied.
These cones are disjoint. Recover the letter and cancel the involution
to prove [`Reflection.inject`](Endpoint.lean#L1260).

For words of length at most $g$, both coordinates have absolute value
at most $B^g$, where $B=(4d+2)^2$. Reduction modulo $Q=2B^g+1$ preserves
the distinction between all these words by [`Reflection.separate_mod`](Endpoint.lean#L1337).
Use as base set $P$ all ordered pairs spanning $(\mathbb Z/Q)^2$ as a
module. There are at most $Q^4$ such pairs. If two words agree on both
members of any one pair, linearity makes them agree on $(1,0)$.

The vertex set is $P\times\mathbb Z/d$. Move $i$ acts on both vectors
and sends the layer $j$ to $i-j$. Thus each vertex has one neighbor in
each layer. From any vertex, distinct reduced words of length at most
$g$ have distinct endpoints by [`Reflection.short_free`](Endpoint.lean#L1432). In particular
the graph has no loops or four-cycles.

Mark all vertices in layers $0$ and $1$. Two vertices with equal traces
would have both marked neighbors in common, so they coincide by
[`Stages.determined`](Endpoint.lean#L1580). We have $d|P|$ traces on $2|P|$ marks. The proof
of [`Stages.trace_bound`](Endpoint.lean#L1594) counts these in disjoint copies and allows
the sample to be padded to the desired length.

## Choosing the scales for every large sample size

At stage $n$, try $b\le n$ and put
$D=\lceil 4(b+1)h(n)\rceil$. Say $b$ fits if $2Q^4\le n$ for
the corresponding $d,g$. For fixed $b$ the left side has a polynomial
upper bound in $h(n)$. The subpolynomial hypothesis therefore implies
[`Subpower.fits_eventually`](Endpoint.lean#L1674). Choose the largest fitting $b=b(n)$, using
zero if none fits. Then $b(n)\to\infty$ by [`Subpower.radius_high`](Endpoint.lean#L1693).
This uses no monotonicity of $h$.

Take the disjoint union of $n+1$ copies at each stage $n$. For large
$n$, put $k=\lfloor n/(2|P|)\rfloor\ge1$ and sample the two layers in
$k$ copies of stage $n$. The estimate $n\le4k|P|$ gives

$$
\pi^*_{E,X}(n)\ge k|P|d\ge (b(n)+1)n h(n).
$$

This is [`Subpower.many_traces`](Endpoint.lean#L1743). The estimate holds for every large
$n$, which gives the limit in [`Subpower.diverges`](Endpoint.lean#L1768) and [`limits`](Endpoint.lean#L1821).

## Why the resulting theory has rank one

Give a vertex at stage $n$ height $H=b(n)+2$. Each fixed height
threshold leaves only finitely many vertices below it. Heights are
constant along paths. Each vertex has at least $H$ neighbors. Two
geodesics from $x$ starting with distinct edges concatenate through
$x$ to a shortest path if their lengths sum to at most $H$. A shorter
path would give a collision of two short reduced words. These are the
key properties packaged in [`Forest`](Endpoint.lean#L39), proved using [`Moves.forest`](Endpoint.lean#L1165).
The name records a local property. Finite pieces can contain long cycles.

**Locality.** For each formula on a finite tuple there is a radius $r$
such that its truth is determined by the exact distances up to $r$
among the entries, together with the identities of entries below
height $r$. A missing distance includes the disconnected case.
Here is the quantifier step of [`Forest.local_form`](Endpoint.lean#L438).

* For a tuple indexed by $I$, begin at radius $s=4r+2+|I|$.
  A new point of height below $s$ can be copied literally. A high point
  outside all radius-$r$ balls can be matched at a height above all
  the entries of the other tuple.
* Otherwise follow a path of length at most $r$ from a nearby tuple
  entry. At each step the path moves toward some still relevant
  entry, or it moves toward none. In the first case, a second entry
  uses the same first edge precisely when the distance between the two
  is strictly smaller than the sum of their distances from the current
  point. The radius and height bounds guarantee this test. In the
  second case there are enough neighbors to avoid every used branch.
  See [`Forest.step`](Endpoint.lean#L211), [`Forest.follow`](Endpoint.lean#L286) and [`Forest.Compare.extend`](Endpoint.lean#L303).

**Excluding depth two.** A putative ICT pattern can be written with
one formula by tagging the two rows. [`original_grid`](Endpoint.lean#L502) transfers each
finite grid into $X$ itself. Let $r$ be the formula's locality radius.
The finite product Ramsey theorem, applied in [`Forest.choose_rows`](Endpoint.lean#L603),
gives two columns per row. All four choices of one column from each row
have identical parameter data up to $6r$.

Choose $x$ picking the first column in each row. To change truth value
within a row, the distance from $x$ to some coordinate must change, with
one value at most $r$. Call those two coordinates in the first row
$a_0,a_1$ and in the second $b_0,b_1$. The four cross-distances
$d(a_i,b_j)$ all have one value $d\le 2r$ by the triangle inequality
and homogeneity. Every endpoint is now within $3r$ of $x$. Its height
is the same as that of $x$, at least $6r$, since otherwise the low
identities would forbid the change. This is [`Forest.forbid`](Endpoint.lean#L580).

Order the pairs by increasing distance to $x$. Then
$d\le d(x,a_0)+d(x,b_0)$. For any cross-pair using a farther endpoint
the route through $x$ is strictly too long. By [`Forest.together`](Endpoint.lean#L68)
the geodesics from $x$ to the four endpoints can all start with the
same edge. Moving one step decreases all four distances and preserves
the strict inequalities. Descent gives the contradiction
[`Forest.rectangle`](Endpoint.lean#L85). This proves [`Forest.no_two`](Endpoint.lean#L623). Infinitude gives
the lower bound, completing [`Forest.rank`](Endpoint.lean#L649).

## Counting types in elementary extensions

The last issue is $\omega$-stability. Counting points of the countable
graph alone would say little about the types of its theory.
[`OmegaStable`](Endpoint.lean#L905) quantifies over every model, every countable parameter
tuple and witnesses in arbitrary elementary extensions.

By [`omegaStable_of_realized`](Endpoint.lean#L909) it suffices to count the realized types
in every model over countable parameter tuples. A common sufficiently
saturated model realizes the extensions after copying the tuple.
For a model $A$ of the theory, [`diagram`](Endpoint.lean#L463) gives an ultrafilter on maps
from $A$ to $X$ preserving each fixed formula instance almost everywhere.
Fix a countable tuple $(p_i)_{i\in I}$ of parameters and think of its
images and the image of $x$ as functions into $X$.

* If the height of $x$ stays bounded on a large set, then $x$ is almost
  everywhere a single vertex by [`Forest.standard`](Endpoint.lean#L850).
* Otherwise record the profile of all $(i,m)$ for which $x$ has distance
  $m$ from $p_i$ almost everywhere. Besides the empty profile, there
  are only countably many possibilities. Fix an anchor $p_i$ and
  distance $m$. Induct on $m$. To pass from a previous point to its
  neighbor, record one parameter approached by the step and its new
  distance, or record that no parameter is approached. The previous
  profile and this tag determine the next profile by the common
  first-edge test. Thus each of countably many profiles has at most
  countably many successors. See [`Forest.child`](Endpoint.lean#L774), [`Forest.profiles_count`](Endpoint.lean#L811)
  and [`Forest.profiles_all`](Endpoint.lean#L834).

Together these give a countable range of codes by [`Forest.count_addresses`](Endpoint.lean#L863).
Each formula uses only finitely many parameters and a finite radius, so
equality of codes gives agreement almost everywhere on its locality
test. No countable intersection of large sets is needed.
[`Forest.agree`](Endpoint.lean#L939) and [`Forest.stable`](Endpoint.lean#L973) finish the argument.
