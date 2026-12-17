# The price of a feedback round

[Overview](../README.md) · [Lean proofs](../formal/README.md) · [Sign test](sign-test.md) · [Exact benchmark](protocol.md)

A reviewer reads votes in a public order and stops as soon as the result
is certain. Suppose a second reviewer may choose any voter, but must
return the same result and never spend more on any assignment of votes.
With equal prices, **both reviewers must buy exactly the same set of
votes on every assignment**. The second reviewer can still save hundreds
of waits by ordering some of those votes together.

Three questions lead to this result and its extension to a positive
spending allowance.

1. [How far can the next order go?](#the-last-safe-endpoint)
2. [What does a deadline cost?](#the-price-of-a-deadline)
3. [Which IDs can a buyer safely request?](#what-if-buyers-can-choose-any-ids)

## The last safe endpoint

Freeze a panel of $m$ units, the purchase order and a verdict $D(x)$ on
each feasible word of answers $x$. Write $y\sim_t x$ when the first $t$
answers agree. A prefix **forces** the verdict when all its completions
agree. The first such prefix ends at

$$
T(x)=\min\{t:\forall y\sim_t x,\ D(y)=D(x)\}.
$$

An earlier stop would fail on some completion. Write $P(t)$ for the
cumulative price of the first $t$ units, with $P(0)=0$ and positive
integer increments. In round $i$, starting at zero, order at most
$k_i>0$ fresh consecutive units before reading any of their answers.
For a prefix buyer the contract is

$$
P(T(x))\le\operatorname{bill}(x)\le P(T(x))+e
\quad\text{for every }x.
$$

The integer allowance $e\ge0$ applies once per run. At an open prefix
of length $t$, define the earliest stop still possible and the farthest
position affordable from a given stop,

$$
b(x,t)=\min_{y\sim_t x} T(y),\qquad
F_e(s)=\max\{j\le m:P(j)\le P(s)+e\}.
$$

**Order through the last safe endpoint**

$$
\boxed{J_i(x,t)=\min\{t+k_i,F_e(b(x,t))\}.}
$$

Any longer order exceeds capacity or overspends on a completion
attaining $b$. Every endpoint from $t+1$ through $J_i$ is safe, since
every compatible serial bill covers $P(b)$. Serial purchase can always
finish the job. Stop at the first decisive response. At $e=0$ the last
order ends exactly at $T$.

For the [sign test](sign-test.md#how-two-gaps-determine-the-next-order),
$b=t+\min(g_+,g_-)$. The [finite sequence proof](../formal/SameVerdict/Panel.lean)
derives the gaps from all possible completions. The [dispatch proof](../formal/SameVerdict/Dispatch.lean)
connects their computed endpoints, bill and verdict to the abstract rule.

## The price of a deadline

Could ordering less now finish the job sooner? On a fixed word, $J_i$
is nondecreasing in $t$ while the decision stays open. The capacity
bound advances and compatible completions can only disappear. Thus a
buyer behind greedy cannot overtake it before greedy finishes.

To certify that **every** legal prefix buyer misses round $r$, exhibit
a chain

$$
0=s_0<s_1<\cdots<s_r<T(x),\qquad
J_i(x,s_i)\le s_{i+1}\quad(i<r).
$$

Induction bounds every buyer's progress after $i$ rounds by $s_i$.
Conversely, when greedy misses, its endpoints give such a chain.
Crossing strictly past $u$ from $t$ in round $i$ costs at least

$$
p_i(x,t,u)=
\begin{cases}
\infty & t+k_i\le u,\\
[P(u+1)-P(b(x,t))]_+ & t+k_i>u,
\end{cases}
\qquad [a]_+=\max(a,0).
$$

A chain blocks the deadline exactly while $e$ lies below its cheapest
crossing. The strongest chain therefore gives the least allowance for
finishing by round $r$ on this word,

$$
\boxed{e_r(x)=
\max_{0=s_0<\cdots<s_r<T(x)}
\min_{0\le i<r} p_i(x,s_i,s_{i+1}).}
$$

An empty maximum is zero and an empty minimum is infinity. Constant
rules are free. Zero rounds cannot settle an open decision.
[The chain proof](../formal/SameVerdict/Deadline.lean) also allows nested
views of arbitrary worlds and individual caps covering serial purchase.
Replace $P(b)$ by the least compatible cap.

### One policy for all probabilities

For any law on a finite set of words,

$$
\max_A\Pr\{R_A\le r\}=\Pr\{e_r(X)\le e\}.
$$

Every policy must respect the cap even on zero-probability words. One
greedy policy attains every feasible deadline on every word. A hard
guarantee takes the maximum price. A probability target takes a quantile.
For several possible populations, take the largest of their quantiles.
[The price proof](../formal/SameVerdict/Price.lean) uses nonnegative
weights. [The population proof](../formal/SameVerdict/Counting/Population.lean)
turns the price comparison into the [benchmark count](protocol.md#pricing-a-deadline).

### How much feedback is enough?

An evaluator may report a summary computed from purchased answers.
Include enough memory to recover earlier summaries, and signal a
decision as soon as it is forced. The restricted greedy trajectory
matches full feedback exactly when each reachable open prefix has
the same next endpoint as every open prefix with the same length and
summary. [The feedback proof](../formal/SameVerdict/Feedback.lean)
gives both directions.

In a four-of-seven vote at zero allowance, the first four votes may
split 3–1 or 2–2. Both require “continue”, but the largest next orders
have sizes one and two. The evaluator can report that size. A dispatcher
receiving only “continue” must use fixed checkpoints.

With constant capacity, each open prefix contributes an integer window
$[t+1,J(x,t)]$. The order crossing $t$ starts no later than $t$, so a
safe schedule must hit this window. Conversely, hitting every required
window makes each order safe. Repeatedly choosing the least right
endpoint leaves a disjoint family of witness windows. This is
[Gallai's interval theorem, recorded by Gyárfás and Lehel](https://users.renyi.hu/~gyarfas/Cikkek/23_GyarfasLehel_CoveringAndColoringProblemsForRelativesOfIntervals.pdf).
One path gives adaptive greedy. The union over all paths gives fixed
checkpoints. The chain proof also covers varying capacity.

## One number determines the hard deadline

Take a nonempty alphabet $\mathcal A$. Allow every word in
$\mathcal A^m$ and let the verdict depend only on its multiset of
answers. Neither the alphabet nor the set of verdicts needs to be
finite. No monotonicity is required.

A **certificate** is a multiset $C$ of at most $m$ answers such that
every full word containing it has the same verdict. Let $d$ be the
smallest certificate size. For an open history with multiset $H$,
write $H\vee C$ for the componentwise maximum of multiplicities. Then

$$
b(x,t)=\min_C |H\vee C|
      =t+\min_C\sum_{a\in\mathcal A}[C(a)-H(a)]_+.
$$

A deciding extension contains a certificate. Conversely, append the
missing letters of a minimizing certificate in any order. They fit
because a full completion is itself a candidate. Adding one observation
changes each union size by zero or one. Thus

$$
0\le b(x,t+1)-b(x,t)\le1.
$$

After a decision $b$ stays at $T(x)$. The remaining distance to a
possible decision never grows. [The word proof](../formal/SameVerdict/Decision.lean)
uses only permutations and prefix agreement.

### One word makes every checkpoint tight

When $d=0$ the verdict is constant. Otherwise, for **all** prices,
capacities and allowances, one word $x_*$ satisfies

$$
T(x_*)=m,\qquad b(x_*,t)=\max(d,t+1)\quad(0\le t<m).
$$

**Proof.** Remove one letter from a shortest certificate. The remainder
is open by minimality. Start with those $d-1$ letters and complete to a
different verdict. At any later proper prefix, appending the removed
letter would restore the certificate. Hence no proper prefix decides.
Before position $d$, the original certificate can still be completed at
$d$. The reverse bound follows from minimality and openness.

Every open prefix has $b\ge\max(d,t+1)$. Therefore the best fixed
checkpoints start at $t_0=0$ and obey

$$
t_{i+1}=\min\{t_i+k_i,F_e(\max(d,t_i+1))\}.
$$

Even full feedback follows these checkpoints on $x_*$. Consequently
the hard deadline is attainable exactly when $t_r=m$.
[The frontier proof](../formal/SameVerdict/Frontier.lean) treats both
kinds of feedback. For example, on three bits both majority and “all
equal” have $d=2$, although only one is monotone. Parity has $d=m$ and
can always buy the whole panel in one round if capacity permits.

With unit prices, unlimited capacity and $r\ge1$, put $E=e+1$. Then

$$
R_{\rm fixed}(x)=\left\lceil\frac{T(x)-d+1}{E}\right\rceil,\quad
R^*(e)=\left\lceil\frac{m-d+1}{E}\right\rceil,\quad
e_{\min}(r)=\left\lceil\frac{m-d+1}{r}\right\rceil-1.
$$

For the [64-label test](../formal/SameVerdict/Example.lean), $d=26$.
A three-round guarantee costs 12 extra labels. At 11 the hard word
reaches only 37, 49 and 61. At 12 it reaches 38, 51 and 64. Six rounds
cost six extra labels.

### Check the remaining deadline during a run

Fix an open prefix of length $t$. The verdict on the unread suffix is
again symmetric. Its serial stop is $T-t$, its minimum certificate size
is $b(x,t)-t$ and its price function is $P(t+j)-P(t)$. Subtracting the
same sunk cost from both bills leaves the original allowance unchanged.
[`Decision.minimum_after`](../formal/SameVerdict/Decision.lean) supplies
the new minimum. Keep the original rule and use the remaining capacities.

For unit prices and unlimited capacity this gives a live feasibility test,

$$
\boxed{m+1-b(x,t)\le r(e+1)}
$$

for $r$ further rounds. After 10 wins and 16 losses in the 64-label
example, the nearest decision is 10 labels away. Thus $b=36$ and three
more rounds need $e\ge9$. This calculation checks the frozen budget.
It does not authorize changing the test or buying more labels.

### When round capacity varies

At unit price, cross out the first $d-1$ slots in the calendar. In each
round count at most $e+1$ of the slots left. The deadline is feasible
exactly when the count reaches $m-d+1$. In symbols,

$$
K_i=\sum_{h<i}k_h,\qquad
L_i=[k_i-[d-1-K_i]_+]_+,\qquad
C_r=\sum_{i<r}\min(e+1,L_i).
$$

Indeed, put $a=d-1$. Before $a$, the fixed schedule fills every
available slot. Once it reaches $a$, each round can use at most $e+1$
further slots, including any left in the crossing round. Induction gives

$$
[a-t_r]_+=[a-K_r]_+,\qquad [t_r-a]_+=\min(m-a,C_r).
$$

For $m=6,d=3$, capacities $(4,2)$ leave $(2,2)$, so $e=1$ suffices.
Reversing the same capacities leaves $(0,4)$ and requires $e=3$.

**If you can move capacity, put larger rounds first.** This never delays
greedy on any word when the individual prices are nondecreasing. To
see why, put $G(t)=F_e(b(x,t))$. Moving a block to
earlier, cheaper positions preserves affordability. Hence $F_e$ advances
by at most one per position, and so does $G$. For capacity $k$ write
$f_k(t)=\min(t+k,G(t))$. If $a\le c$,

$$
f_c(f_a(t))\le f_a(f_c(t)).
$$

Both sides are bounded by $t+a+c$. The left side is also at most
$G(f_a(t))$, which is no larger than either $G(f_c(t))$ or $G(t)+a$.
These three bounds give exactly the right side. If a first order already
decides, the larger first order also decides. Otherwise later orders
preserve the comparison by monotonicity. Repeated [adjacent exchanges](../formal/SameVerdict/Schedule.lean)
give the claim.

Prices matter. With prices $(1,2,1)$, an OR and $e=1$, the first order
can buy only one item. On all zeros, capacities $(1,2)$ finish in two
rounds while $(2,1)$ miss that deadline.

For arbitrary positive prices, the checkpoints increase weakly with $e$.
At $P(m)-P(d)$ only capacity can prevent a finish, exactly when
$\sum_{i<r}k_i<m$ for a nonconstant rule.
[`Decision.extraFor_eq`](../formal/SameVerdict/Price.lean) equates the
inverse to the maximum chain price. The [Python scheduler](../src/sameverdict/schedule.py)
uses constant capacity and binary search. It raises an error if capacity
makes the deadline impossible.

## What if buyers can choose any IDs?

Keep the symmetric verdict and the full space of feasible words. Number
IDs in public order, from 1 to $m$, with **nondecreasing positive prices**.
A buyer may request any fresh IDs. Each block is fixed before any answer
in it arrives. Fix any independent random seed. There is no other label
information. In particular, histogram counts used to evaluate a buyer
are hidden from it.

Write $y$ for the answers in query order and $z=\phi(y)$ for the public
assignment obtained by putting each answer at its requested ID. List any
unused IDs in a fixed order. For $Q$ purchases, exactness and the public
cap imply

$$
P(T(y))\le P(Q)\le\operatorname{bill}(z)\le P(T(z))+e.
$$

Indeed, any completion of the query prefix can be played through the
same buyer, and symmetry preserves the verdict. Thus $Q\ge T(y)$. The
first $Q$ public positions are the cheapest $Q$ IDs.

### Moving a certificate into public order

Suppose $t$ answers have arrived and $b=b(y,t)$. Take a query completion
that decides at $b$. Keep every purchased answer at its actual public
ID. In the first $b$ public positions, copy in each answer purchased
outside that prefix and fill the remaining $b-t$ vacancies with the
deciding extension. The public prefix now contains the same certificate.

Replaying this assignment produces the same first $t$ responses and
therefore the same next order. If that order takes the total to $j$,
it must satisfy $P(j)\le P(b)+e$. Capacity gives the other bound on
$J_i$. The earlier chain argument now applies **in query order**.
[The placement proof](../formal/SameVerdict/Placement.lean) constructs
the assignment and the replay explicitly.

The witness may depend on the IDs. A single completion deciding by $b$
under **every** permutation exists for [ternary cutoffs](../formal/SameVerdict/Panel.lean)
by repeating the nearer extreme. It need not exist in general. For
“all equal” on three bits, $b=2$ initially, yet every completed word
has a permutation beginning with two equal bits, still open at two.

### Comparing buyers on the same population

The map $\phi$ is injective. Given a public assignment, replay the buyer
to recover the first requested ID and its answer, then the second, and
so on. Symmetry of the _law_ enters here. On each fixed histogram the
map permutes a finite set. A uniform public assignment therefore gives
a uniform query stream.

Under this coupling greedy meets every deadline that the competitor
meets. It follows that greedy maximizes the probability of finishing by
every round under uniform placements, or any mixture of them. The two
buyers can face different public assignments. At positive allowance
even their bills can reverse on one assignment. For a two-bit OR with
unit prices and $e=1$, asking ID 2 first saves a label on $(0,1)$ and
costs one more on $(1,0)$.

### Zero allowance forces the same IDs

**Exact characterization.** At an open history of $t$ purchases let $b$
be the earliest possible stop in query order. A zero-allowance buyer
may order **any nonempty subset of the unpurchased IDs in**
$\{1,\ldots,b\}$, subject to capacity. It must stop at the first
certificate. Every such buyer buys exactly the public serial prefix as
a set on each assignment.

**Necessity.** At $e=0$ the two outer bounds in the bill inequality have
equal sums over each histogram because $\phi$ is a bijection. All gaps
are nonnegative, so every inequality is an equality on every word.
Strict increase of $P$ gives $T(y)=Q=T(\phi(y))$.

Take a completion attaining $b$. The first $b-1$ answers are open, so
some completion of them gives a different verdict. Restore the original
$b$-th answer on this dissenting completion. That single change restores
the original verdict. By permuting the $b-t$ new answers, any position in
the next block can be made pivotal at $b$. The block cannot extend past
$b$ because the buyer must stop at $b$ on this completion. If a pivotal
answer were assigned to a public ID beyond $b$, changing it could not
alter the verdict forced by the first $b$ public answers. Contradiction.

**Sufficiency.** Suppose all purchases so far lie in the public serial
prefix. Reorder that certificate to begin with the observed answers.
Then $b\le T(z)$, so the next block stays in the public prefix. Induction
gives the bill bound even for unsorted prices. With sorted prices the
equality above forces the same number of IDs and hence the same set.

Previous purchases are inside the first $b$ positions because $b$ never
decreases. With enough capacity there is a unique largest order, all
$b-t$ remaining IDs in that prefix. See [the pivotal-letter and inclusion
proofs](../formal/SameVerdict/Placement.lean) and [the bill identities](../formal/SameVerdict/Order.lean).

### Comparing rounds on one assignment

With zero allowance and enough capacity, greedy finishes no later than
any exact buyer on **the same public assignment**. After each round its
prefix contains all IDs the other buyer has requested, until greedy
finishes. To see the induction step, take the earliest certificate
extending the greedy history. It contains the other buyer's observations,
so their earliest stop is no later. Their next order therefore lies in the
next greedy prefix. See [`Decision.covers_ids`](../formal/SameVerdict/Placement.lean).

A binding capacity changes this conclusion. Consider a three-of-five
vote $(+,+,-,+,-)$ with capacity two. Both orders below respect the
zero-allowance cap on all assignments. The second simply interchanges
IDs 2 and 3 inside the first three positions.

| Buyer        | First order | Second order | Third order |
| ------------ | ----------- | ------------ | ----------- |
| Public order | 1, 2        | 3            | 4           |
| Reordered    | 1, 3        | 2, 4         | Done        |

Both buy the same four IDs. Seeing a split first makes the larger second
order safe. The uniform-placement comparison still holds.

### The minimum price of an exact decision

Drop the cap. The lower bound $P(T(y))$ still holds. Under uniform
placements it has the public serial bill's law. Zero-allowance batching
therefore minimizes the mean and every cost quantile. This accounts for
the work of **locating** a certificate when its positions are unknown.

Under an exchangeable law giving positive mass to every word, equality
of mean costs forces the lower bound on every query stream. Greedy then
minimizes rounds among mean-cost minimizers.
[The mean-cost proof](../formal/SameVerdict/Rounds/Optimality.lean)
uses full support in this last step. On an OR supported only on all
zeros, buying everything at once attains the minimum mean cost.

### When the panel is sampled

Draw $m$ IDs uniformly without replacement from $N$. For a fixed
population histogram, fix the draw of IDs and average over assignments
of answers to the $N$ IDs. A competitor using those IDs still faces
uniform placements. Its worst assignment has miss probability at least
its average. Greedy has the same miss probability on every assignment,
so it is minimax. The [population proof](../formal/SameVerdict/Counting/Population.lean)
specializes this argument to the ternary benchmark.

**Limits.** With prices $(1,3,1,1)$, capacity two, $e=2$ and an OR,
prefix buyers need three rounds on all zeros. Querying IDs 1 and 3, then
2 and 4 if needed, takes two. The second order implies public $T\ge2$,
so its bill of six is safe. Prefix optimality still holds for unsorted
prices. Side information or a restricted space of possible words can
also change the comparison.

## How many rounds under a random order?

Assume unit prices, unlimited capacity, $0\le e<m$ and
$\rho=d/(m+1)\ge\delta>0$. For binary panels, or for ternary cutoffs with
the [tie regularity bound](sign-test.md#how-much-can-ties-move-a-cutoff),
the worst mean over uniformly shuffled histograms $H$ is

$$
\min_B\max_H\mathbb E_H R_B
=\max_H\mathbb E_H R_{\rm adaptive}
=\frac{\log(m/(e+1))}{-\log(1-\rho)}+O(1).
$$

The same critical histogram that makes fixed checkpoints take
$\Theta(m/(e+1))$ rounds gives the matching logarithmic lower bound.
For odd majority and the finite sign test at fixed level the leading
term is $\log_2(m/(e+1))$. The [round proof](rounds.md) gives finite
tail inequalities and an all-tie counterexample without regularity.

## Prior work

[Curtailed inspection](https://doi.org/10.1080/00401706.1972.10488988)
and [Corlay and Enttsel, Proposition 2](https://arxiv.org/abs/2609.21813)
address early decisions. [Model-choice certificates](https://arxiv.org/abs/2609.18622)
and [instance complexity](https://arxiv.org/abs/2309.15026) study information
sufficiency with hindsight. Related objectives include
[expected query cost](https://arxiv.org/abs/2208.03810),
[round competitiveness](https://doi.org/10.1007/s00453-022-01035-6)
and [batch setup costs](https://optimization-online.org/wp-content/uploads/2024/06/sequential_batch_testing.pdf).
Here the comparator is an executable serial procedure with a price
guarantee on each input. The derivations make no claim of priority.
