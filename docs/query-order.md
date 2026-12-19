# Can choosing the IDs save more labels?

[Public order](scheduling.md) · [Shuffled orders](rates.md) · [Lean](../formal/README.md)

Suppose some cases look more informative than others. Can we label
them first and use fewer labels? The answer depends on what the
spending guarantee must cover.

- With **no extra spending on any input**, every exact buyer purchases
  the same set of IDs as serial review. The order can differ.
- With an **allowance**, choosing IDs can move cost between inputs.
  [Buying a prescribed block first](#the-cost-of-a-prescribed-first-block)
  has an exact price, even when individual prices vary arbitrarily.
- Under **uniform placement** of a fixed tally with nondecreasing
  prices, no choice of IDs beats greedy prefix review in probability
  of finishing by a deadline. A [particular assignment](#comparing-rounds-on-one-assignment)
  can still favor a different order.

Fix a [symmetric decision](scheduling.md#one-number-determines-the-hard-deadline) on $m$
answers. Allow every assignment of answers to IDs. Write
$[s]=\{1,\ldots,s\}$ for the first $s$ public IDs, with $[0]=\varnothing$.
Write $T$ for the [serial stop](scheduling.md#the-last-safe-endpoint),
$P$ for the cumulative public price and $e$ for the extra allowance.
A buyer chooses fresh IDs using only purchased answers. Each block is
committed before its answers arrive. Fix any independent random seed.

Read one run in two orders.

- $z$ lists the answers in **public order**. The cap is $P(T(z))+e$,
  and the bill sums the prices of the IDs actually purchased.
- $y$ lists the same answers in **query order**. The buyer can decide
  after $Q$ purchases exactly when $Q\ge T(y)$.

To see the second claim, fix the observed answers. Any public assignment
consistent with the purchases can be reordered to start with those
answers. Conversely, every continuation in query order can be realized
by placing its answers at the IDs the buyer requests. Symmetry preserves
the verdict in both directions.

Complete a stopped run by listing unused IDs in public order. Placing
answers defines a map $z=\phi(y)$. Replaying the buyer on $z$ recovers
$y$ one answer at a time, since each next ID depends only on earlier
answers. These operations are inverses. In particular, $\phi$ is a
bijection within each histogram. See [`Order.bijective` and
`Order.forced_iff`](../formal/SameVerdict/Order.lean).

Let $b(y,t)$ be the earliest serial stop among continuations of the first
$t$ queried answers, and let $d=b(y,0)$ be the size of a shortest
certificate. The following argument connects query order to public cost.

## Forcing a public prefix

> **Forcing lemma.** Suppose $t$ answers have been observed and the
> verdict is open. Pick $b(y,t)\le s\le m$. If all purchases so far
> lie in $[s]$, some completion makes the public reviewer stop by $s$
> and forces the buyer to purchase **all** of $[s]$.

Use the [single replacement](scheduling.md#one-word-makes-every-checkpoint-tight)
at position $s$. It gives two completions with different verdicts that
agree everywhere except at $s$. Write $w$ for the edited word, which
decides at $s$.

For each request inside $[s]$, give the next of the first $s$ letters
of $w$ in order of arrival. For each request outside $[s]$, give the
letter of $w$ at that public ID. The first $t$ answers are unchanged.
The public prefix of length $s$ is a permutation of the certificate,
so the public reviewer stops by $s$.

Until the last inside request, both completions have given identical
answers. The buyer therefore asks the same questions on both and
cannot distinguish their verdicts. This proves the lower bound even
for adaptive ID choices. [`Order.force_prefix`](../formal/SameVerdict/Rigidity.lean)
constructs the corresponding public assignment.

## The cost of a prescribed first block

Let $B$ be a set of IDs that fits in the first batch. Subsequent
requests may be singletons. With positive prices $p_i$ in **any order**,
the exact allowance needed to buy $B$ first is

$$
\boxed{e_{\min}(B)=\sum_{i\in B\setminus[d]}p_i.}
$$

For three-of-five majority, $d=3$. With prices $(10,10,10,1,1)$ the
first three IDs cost 30 and need zero allowance. The last two cost
only 2 but need 2 extra. On `+++--`, seeing the two losses first leaves
all three wins necessary. The final bill is 32 and the serial bill is 30.

### A proof for general costs

Let $C(A)$ be the cost of a set $A$,
nondecreasing under inclusion. Let $G(s)$ be a nondecreasing cap
when the public reviewer stops at $s$. Buying $B$ first is feasible
exactly when

$$
C(B\cup[s])\le G(s)\quad\text{for every attainable }s.
$$

- **Necessity.** For each attainable $s>0$, apply the forcing lemma
  at the empty history. On the resulting assignment $z$ the buyer's
  final set $A$ contains $B\cup[s]$ and $T(z)\le s$. Hence
  $C(B\cup[s])\le C(A)\le G(T(z))\le G(s)$. This argument only needs
  a promise to buy $B$ at some point on every input.
- **Sufficiency.** Buy $B$, then request missing IDs in public order
  until the verdict is forced. If $T(z)=s$, the buyer stops no later
  than the moment it has all of $[s]$. Thus $A\subseteq B\cup[s]$.
  For a constant rule the sole attainable stop is zero and the test
  reduces directly to $C(B)\le G(0)$.

For additive prices and $G(s)=P(s)+e$, subtract the serial bill.

$$
C(B\cup[s])-P(s)=\sum_{i\in B\setminus[s]}p_i.
$$

The sum can only decrease as $s$ grows. Its maximum is at the earliest
attainable stop $d$, proving the formula. See [`first_block_iff` and
`first_bill_iff`](../formal/SameVerdict/Commitment.lean).

The formula also prices the next request **after an open public prefix**
of length $t$. Apply it to the unread suffix with minimum $b(x,t)-t$.
Write $b=b(x,t)$ in the original numbering. Only requested IDs beyond
$b$ count against the allowance. For a consecutive block ending at $j$,

$$
e_{\min}(\{t+1,\ldots,j\})=[P(j)-P(b)]_+.
$$

Requiring this excess to be at most $e$ and imposing capacity recovers
the [last safe endpoint](scheduling.md#the-last-safe-endpoint). Freedom to choose
later IDs cannot make a longer first batch safe.
[`Decision.first_endpoint_iff`](../formal/SameVerdict/Commitment.lean)
proves the initial case. The reduction to a suffix requires that all
earlier purchases form a public prefix.

## Zero allowance forces the same IDs

**Dichotomy.** An exact buyer either buys the serial set $[T(z)]$ on
every assignment $z$, or buys a strict superset of it on some assignment.
Thus every strictly increasing set cost gives the same zero-allowance
contract, including positive prices in any order.

Strict increase here means that adding any fresh ID raises the cost.
The contract has a local form. After $t$ purchases at an open history,
compute $b=b(y,t)$ in **query order**. Request any nonempty subset of
the unpurchased IDs in $[b]$ that fits capacity. Stop at the first
decisive response.

**Why this is necessary.** Consider the first batch containing an
ID outside the current $[b]$. All earlier IDs lie inside because $b$
never decreases. Force the public prefix with $s=b$. The history is
unchanged, so the buyer commits to the same batch. It must buy all of
$[b]$ as well as the outside ID, a strict superset of the serial set.

**Why this suffices.** Let $s=T(z)$ and $u=T(y)$. We prove equality
by two inclusions.

1. Suppose the purchases so far lie in $[s]$. Reorder this public
   certificate to start with the observed answers. It witnesses $b\le s$,
   so the next purchases stay inside $[s]$. Induction from the empty
   history shows that the buyer decides within $s$ purchases, so $u\le s$.
2. Before a decision, $b\le u$ because $y$ itself is a completion.
   Thus every committed batch lies in $[u]$. The buyer must purchase
   at least $u$ distinct IDs to decide. It therefore buys exactly
   $[u]$, and this public prefix forces the verdict, so $s\le u$.

Any extra purchase after deciding would itself give a strict superset.
This proves both the local rule and the dichotomy.

With enough capacity the unique largest zero-allowance order takes all $b-t$
unread IDs in $[b]$. See [`Order.rigidity`, `zero_iff` and `block_subset`](../formal/SameVerdict/Rigidity.lean).

### Comparing rounds on one assignment

At zero allowance and unlimited capacity the public greedy prefix
contains **every ID** the other buyer has bought after each round,
on the same assignment. For the induction step, take a fastest
completion of the greedy history. Its certificate contains all the
other buyer's observations by the induction hypothesis. Their earliest
stop is therefore no later, so their next request lies in the next greedy
prefix. After greedy finishes, the identical final sets give the same
inclusion. Hence greedy finishes no later. See
[`Order.covers_ids`](../formal/SameVerdict/Rigidity.lean).

A binding capacity changes this conclusion. Consider a three-of-five
vote $(+,+,-,+,-)$ with capacity two. Both orders below respect the
zero-allowance cap on all assignments. The second simply interchanges
IDs 2 and 3 inside the first three positions.

| Buyer        | First request | Second request | Third request |
| ------------ | ------------- | -------------- | ------------- |
| Public order | 1, 2          | 3              | 4             |
| Reordered    | 1, 3          | 2, 4           | Done          |

Both buy the same four IDs. Seeing a split first makes the larger second
order safe. The comparison under uniform placements still holds for nondecreasing prices.

## Moving a certificate into public order

For the deadline and mean-cost comparisons that follow, assume
**nondecreasing prices per ID**. The first $Q$ IDs are the cheapest
$Q$, so exactness and the spending cap give

$$
P(T(y))\le P(Q)\le\operatorname{bill}(z)\le P(T(z))+e.
$$

The [forcing argument](#forcing-a-public-prefix) assumed the earlier
purchases lay inside the prefix. At positive allowance some may lie
outside it. To bound the next request, take a continuation of the current
$t$ answers that decides at $b=b(y,t)$. Keep every purchased answer at
its actual public ID. Copy each outside answer into a vacant position
in $[b]$, then fill the remaining $b-t$ vacancies with that deciding
continuation. The first $b$ public answers now contain the certificate.

Replay produces the same first $t$ responses and the same next request.
If the request brings total purchases to $j$, then $P(j)\le P(b)+e$.
Capacity supplies the other bound on $J_i$. The [chain argument](scheduling.md#the-price-of-a-deadline)
therefore applies **in query order**.
[`Word.transfer`](../formal/SameVerdict/Placement.lean) constructs the
assignment and the replay.

This assignment can depend on the buyer. For [ternary cutoffs](../formal/SameVerdict/Panel.lean)
repeating the nearer extreme gives a single completion that decides
by $b$ under **every** permutation of the entire word. For “all equal”
on three bits, $b=2$ initially, yet every word has a permutation
beginning with two equal bits, still open at two.

## Comparing buyers on the same population

A uniform public assignment gives a uniform query stream on the same
histogram $H$ because $\phi$ is a bijection. For every $y$, if buyer
$A$ finishes by round $r$ on $\phi(y)$, greedy finishes by $r$ on $y$.
Counting successful words gives

$$
\Pr_H(R_A\le r)\le\Pr_H(R_{\rm greedy}\le r).
$$

The comparison holds for each histogram and any mixture of their
uniform distributions. In fact, let $V$ be the full verdict and let
$\ell(v,r)$ be any cost nondecreasing in $r$ for each fixed $v$.
The paired assignments have the same verdict, so they satisfy
$\ell(V(y),R_{\rm greedy}(y))\le\ell(V(\phi(y)),R_A(\phi(y)))$.
Average within each histogram and maximize over any nonempty finite
family $\mathcal H$ to get

$$
\boxed{\min_A\max_{H\in\mathcal H}\mathbb E_H\,\ell(V,R_A)
=\max_{H\in\mathcal H}\mathbb E_H\,\ell(V,R_{\rm greedy}).}
$$

The same schedule works for all these objectives. Use $\ell(v,r)=r$
for the mean or $\ell(v,r)=\mathbf 1\{r>h\}$ for a deadline $h$.
For timely approval, charge one unless the verdict is approval **and**
$r\le h$. Minimizing that cost maximizes the worst chance of approving
on time. [`Order.minimax`](../formal/SameVerdict/Rounds/Optimality.lean)
allows any alphabet and any fixed calendar of capacities.

This comparison can pair different public assignments. At positive
allowance the bills can reverse on a single assignment. For a
two-bit OR with unit prices and $e=1$, asking ID 2 first saves a label
on $(0,1)$ and costs one more on $(1,0)$.

## The minimum price of an exact decision

Keep prices sorted and remove the spending cap. The lower bound
$P(T(y))$ still holds. Under uniform placements it has the same distribution as the
public serial bill. Zero-allowance batching therefore minimizes the mean and every cost
quantile. This accounts for the work of **locating** a certificate when
its positions are unknown. See also [instance complexity](references.md#early-decisions-and-certificates).

Under an exchangeable law giving positive mass to every word, the
nonnegative excess over $P(T(y))$ can have mean zero only if it vanishes
on every stream. Such a buyer obeys the serial cap in query order.
Greedy therefore minimizes mean rounds among mean-cost minimizers.
[The mean-cost proof](../formal/SameVerdict/Rounds/Optimality.lean)
uses full support in this last step. On an OR supported only on all
zeros, buying everything at once attains the minimum mean cost.

## When the panel is sampled

Draw an ordered panel of $m$ distinct IDs uniformly from $N$. Fix the
population histogram and a nondecreasing price list indexed by panel
position, common to all draws. For an assignment $z$ of the answers
to the $N$ IDs, let $L_A(z)$ be the probability over draws that buyer
$A$ misses round $r$.

First fix the drawn IDs and their order. Average over a uniform
assignment $Z$ to all $N$ IDs. Conditional on the resulting panel
histogram, the panel is uniformly ordered. The preceding comparison
applies even if $A$ uses the identities of the drawn IDs. Now average
over draws. Greedy's risk is the same for every assignment because
shuffling the IDs erases their original order. Thus for any $z_0$,

$$
\max_z L_A(z)\ge \mathbb E_Z L_A(Z)
\ge \mathbb E_Z L_{\rm greedy}(Z)=L_{\rm greedy}(z_0).
$$

The same comparison holds if success means obtaining a verdict in a
chosen set by round $r$. The coupling pairs two permutations of the
same answers, so it preserves the verdict as well as the implication
about finishing times. Count a late response or a verdict outside
the set as a failure. [`Decision.sample_minimax`](../formal/SameVerdict/Counting/Population.lean)
proves this for any alphabet and symmetric decision. It covers
[approval by a deadline](benchmarks.md#will-the-challenger-pass-by-the-deadline)
by taking approval as the only desired verdict.

**Limits.** With prices $(1,3,1,1)$, capacity two, $e=2$ and an OR,
prefix buyers need three rounds on all zeros. Querying IDs 1 and 3, then
2 and 4 if needed, takes two. The second request implies public $T\ge2$,
so its bill of six is safe. Prefix optimality still holds for unsorted
prices. Side information or a restricted space of possible words can
also change the comparison.
