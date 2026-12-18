# The price of a feedback round

[Overview](../README.md) · [Lean proofs](../formal/README.md) · [Sign test](sign-test.md) · [Exact benchmark](protocol.md)

A serial reviewer reads one answer at a time, in a public order.
The reviewer stops as soon as the unread answers cannot affect the
verdict. A batch buyer pays for a whole request before seeing any of
its answers. How many rounds of feedback can batching save?

| Question                                                                    | Assumptions                                                       | Result                                               |
| --------------------------------------------------------------------------- | ----------------------------------------------------------------- | ---------------------------------------------------- |
| [How far can the next request go?](#the-last-safe-endpoint)                 | Fixed order, any terminal rule                                    | The earliest compatible stop sets the budget.        |
| [Can we guarantee a deadline?](#one-number-determines-the-hard-deadline)    | Symmetric verdict, all inputs possible                            | One input tests every deadline.                      |
| [Can we request specific IDs first?](#the-cost-of-a-prescribed-first-block) | All inputs, symmetric verdict, free choice of IDs                 | Only IDs beyond the shortest certificate cost extra. |
| [How often will we finish on time?](#when-the-panel-is-sampled)             | Same decision model, uniform ordered sample, nondecreasing prices | Greedy minimizes the worst miss probability.         |

## The last safe endpoint

Fix a panel of $m$ units. A **word** $x=(x_1,\ldots,x_m)$ lists their
answers in public order. The terminal rule $D$ assigns a verdict to each
feasible word. Write $y\sim_t x$ if the first $t$ answers agree. The
prefix is **open** if two feasible completions give different verdicts.
The serial stopping position is

$$
T(x)=\min\{t:\forall y\sim_t x,\ D(y)=D(x)\}.
$$

An **exact** buyer must return $D(x)$ on every feasible word.
In round $i$, starting at zero, a **prefix** buyer requests at most
$k_i>0$ consecutive unread units in public order. The buyer must reach
$T(x)$ to be exact. Let $P(t)$ be the cumulative price of the first
$t$ units, with $P(0)=0$ and positive integer increments. The budget
contract for a prefix buyer is

$$
P(T(x))\le\operatorname{bill}(x)\le P(T(x))+e
\quad\text{for every }x.
$$

The integer allowance $e\ge0$ applies once per run. At an open prefix
of length $t$, every completion is still possible. The next endpoint
$j$ must satisfy $P(j)\le P(T(y))+e$ for **every** $y\sim_t x$.
Since $P$ is increasing, the tightest constraint comes from the
earliest possible stop. Define

$$
b(x,t)=\min_{y\sim_t x} T(y),\qquad
F_e(s)=\max\{j\le m:P(j)\le P(s)+e\}.
$$

Combining the budget and capacity bounds gives the **last safe endpoint**

$$
\boxed{J_i(x,t)=\min\{t+k_i,F_e(b(x,t))\}.}
$$

Every endpoint from $t+1$ through $J_i$ is feasible. After that request
the buyer can stop if the verdict is forced, or proceed one at a time to
$T(x)$. Going farther violates capacity or overspends on a completion
attaining $b$. With $e=0$, exactness and the cap force the final endpoint
to equal $T(x)$.

For the [sign test](sign-test.md#how-two-gaps-determine-the-next-order),
$b=t+\min(g_+,g_-)$. The [finite sequence proof](../formal/SameVerdict/Panel.lean)
derives the gaps from all possible completions. The [dispatch proof](../formal/SameVerdict/Dispatch.lean)
connects their computed endpoints, bill and verdict to the abstract rule.

## The price of a deadline

**Greedy** always chooses $J_i$ and stops at the first decisive response.
For fixed $x$ and $i$, the endpoint $J_i(x,t)$ is nondecreasing in $t$
while the prefix stays open. The capacity bound advances, and observing
more answers only removes candidate completions from the minimum for $b$.

To certify that **every** legal prefix buyer misses round $r$, exhibit
a chain

$$
0=s_0<s_1<\cdots<s_r<T(x),\qquad
J_i(x,s_i)\le s_{i+1}\quad(i<r).
$$

Indeed, let $q_i$ be a legal buyer's endpoint after $i$ rounds.
Starting from $q_0=0$, the induction step is

$$
q_i\le s_i\quad\Longrightarrow\quad q_{i+1}\le J_i(x,q_i)\le J_i(x,s_i)\le s_{i+1}.
$$

Thus $q_r<T(x)$. Conversely, if greedy misses, its own endpoints form
such a chain. This proves that no legal prefix buyer can finish earlier.

To **price** a chain, ask when an order starting at $t$ can cross a
mark $u$ with $t<u<T(x)$. It must reach at least $u+1$. The minimum
allowance for this jump is

$$
p_i(x,t,u)=
\begin{cases}
\infty & t+k_i\le u,\\
[P(u+1)-P(b(x,t))]_+ & t+k_i>u,
\end{cases}
\qquad [a]_+=\max(a,0).
$$

The chain blocks the deadline if every jump is blocked, equivalently
if $e<\min_{i<r}p_i(x,s_i,s_{i+1})$. To meet the deadline, the
allowance must break at least one link in **each** chain. The least
such allowance is therefore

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

Write $R_A(x)$ for the number of rounds used by a legal prefix buyer $A$.
If $A$ finishes by round $r$ on $x$, then $e_r(x)\le e$. Greedy achieves
the converse on every word simultaneously. Thus for any distribution on
a finite set of words,

$$
\max_A\Pr\{R_A(X)\le r\}=\Pr\{e_r(X)\le e\}.
$$

The cap still applies to feasible words of probability zero. To guarantee
a deadline on every input, take the largest path price. To meet it with
probability at least $p$, take the smallest $e$ for which the right side
is at least $p$. With several possible populations, take the largest of
these quantiles. See [`Audit.quantile`](../formal/SameVerdict/Price.lean)
and the [six-round calculation](protocol.md#pricing-a-deadline).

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

Any deciding extension contains both $H$ and a certificate $C$, so its
length is at least $|H\vee C|$. Conversely, append exactly the missing
copies of each letter of a minimizing certificate. They fit because a
full completion is itself a candidate. The resulting prefix forces the
verdict by symmetry. At $t=0$ this gives $b(x,0)=d$.

Adding one answer increases each candidate union size by zero or one.
Taking the minimum preserves both bounds, so

$$
0\le b(x,t+1)-b(x,t)\le1.
$$

Once the verdict is forced, $b$ stays at $T(x)$. The remaining distance
$[b(x,t)-t]_+$ never increases. [The word proof](../formal/SameVerdict/Decision.lean)
uses only permutations and prefix agreement.

### One word makes every checkpoint tight

Fix any open prefix of length $t$ and write $b=b(x,t)$. There is a
completion $z$ that requires all $m$ answers. A single replacement
letter $a$ realizes **every possible earlier stop** and can also change
the verdict at the last position. Write $z^{s\gets a}$ for $z$ with
position $s$ replaced by $a$. For one fixed verdict $v$,

$$
T(z)=m,\qquad T(z^{s\gets a})=s,\qquad
D(z^{s\gets a})=v\ne D(z)\quad(b\le s\le m).
$$

For three-of-five majority, start with `++---`. Replace one of the
last three votes by `+`. The verdict changes from no to yes at position
3, 4 or 5, according to which vote changed.

**Proof.** Take a completion that decides at $b$ with verdict $v$.
Keep its first $b-1$ answers and call its next answer $a$. The retained
prefix still admits a different verdict. Choose such a completion $z$.
Writing $a$ at any $s\ge b$ restores the deciding certificate by symmetry.
No earlier prefix can decide because it still agrees with $z$. Taking
$s=m$ proves that $z$ itself needs all $m$ answers.
See [`Decision.pivotal_path`](../formal/SameVerdict/Decision.lean).

Consequently every stop in $[b,m]$ is attainable. At every later
checkpoint, $z$ minimizes the next possible stop among continuations
that are still open. The exact value is

$$
b(z,j)=\max(b,j+1)\qquad(t\le j<m).
$$

The prefix remains open at $j$ and retains the original history, giving
both lower bounds. Replace the answer at $\max(b,j+1)$ to attain them.
See [`tight_completion` and `attainable_iff`](../formal/SameVerdict/Decision.lean).

### From a single word to a worst-case guarantee

A constant verdict has $d=0$ and needs no purchases. Suppose $d>0$.
A dispatcher receiving only “continue” at length $t$ knows that the
serial stop is at least $\max(d,t+1)$. The construction above, started
at the empty prefix, shows that equality is possible at every $t<m$.
The largest safe fixed checkpoints therefore satisfy

$$
t_0=0,\qquad
t_{i+1}=\min\{t_i+k_i,F_e(\max(d,t_i+1))\}\quad(t_i<m).
$$

These checkpoints suffice on every input once $t_r=m$. Conversely,
on $z$ even greedy with full feedback follows exactly these checkpoints
and needs the last answer. Hence **$r$ rounds suffice on all inputs
if and only if $t_r=m$**, taking $t_i=m$ after exhaustion. The same
$z$ attains the [maximum path price](../formal/SameVerdict/Price.lean)
for every deadline, price list and capacity calendar.

For example, on three bits both majority and “all equal” have $d=2$.
Their worst-case deadlines coincide even though “all equal” is
nonmonotone. Parity has $d=m$, so the whole panel fits the serial budget immediately.

With unit prices and unlimited capacity, $F_e(s)=\min(m,s+e)$.
The first request reaches $\min(m,d+e)$. Each subsequent request can
advance $E=e+1$ places until the panel ends. Thus for $r\ge1$,

$$
t_r=\min(m,d-1+rE).
$$

Solving $t_r\ge T(x)$ gives the fixed round count. Substituting $m$
for $T(x)$ gives the optimal worst-case count, even with full feedback.
Solving the same inequality for $e$ gives the minimum allowance.

$$
\begin{aligned}
R_{\rm fixed}(x)&=\left\lceil\frac{T(x)-d+1}{E}\right\rceil,\\
R^*(e)&=\left\lceil\frac{m-d+1}{E}\right\rceil,\\
e_{\min}(r)&=\left\lceil\frac{m-d+1}{r}\right\rceil-1.
\end{aligned}
$$

For the [64-label test](../formal/SameVerdict/Example.lean), $d=26$.
A three-round guarantee costs 12 extra labels. At 11 the worst input
reaches only 37, 49 and 61. At 12 it reaches 38, 51 and 64. A six-round
guarantee costs six extra labels.

### Check the remaining deadline during a run

Fix an open prefix of length $t$. The verdict on the unread suffix is
again symmetric. Its serial stop is $T-t$, its minimum certificate size
is $b(x,t)-t$ and its price function is $P(t+j)-P(t)$. Subtracting the
same sunk cost from both bills leaves the original allowance unchanged.
[`Decision.minimum_after`](../formal/SameVerdict/Decision.lean) supplies
the new minimum. Keep the original rule and use the remaining capacities.

For unit prices and unlimited capacity, substitute $m-t$ for the panel
size and $b-t$ for the minimum. The two occurrences of $t$ cancel.
[`Decision.remaining_iff`](../formal/SameVerdict/Frontier.lean) gives the
exact test for $r$ more rounds.

$$
\boxed{m+1-b(x,t)\le r(e+1)}.
$$

After 10 wins and 16 losses in the 64-label example, the nearest decision
is 10 labels away. Thus $b=36$ and three further rounds require
$29\le3(e+1)$, or [at least nine extra labels](../formal/SameVerdict/Example.lean).
Use this calculation to check the frozen allowance. A tight deadline
does not change the test or authorize extra spending.

### When round capacity varies

At unit price, cross out the first $d-1$ slots in the calendar. In each
round count at most $e+1$ of the slots left. The deadline is feasible
exactly when the count reaches $m-d+1$. In symbols,

$$
K_i=\sum_{h<i}k_h,\qquad
L_i=[k_i-[d-1-K_i]_+]_+,\qquad
C_r=\sum_{i<r}\min(e+1,L_i).
$$

To see why, put $a=d-1$. The checkpoint recurrence becomes

$$
t_{i+1}=\min\{m,t_i+k_i,\max(a,t_i)+e+1\}.
$$

Before position $a$, every slot can be used. The first $[a-K_i]_+$
slots still needed to reach $a$ leave $L_i$ slots in round $i$ beyond
that point. At most $e+1$ of those slots can be used. Tracking the
shortfall and the progress past $a$ separately gives

$$
[a-t_r]_+=[a-K_r]_+,\qquad [t_r-a]_+=\min(m-a,C_r).
$$

For $m=6,d=3$, capacities $(4,2)$ leave $(2,2)$, so $e=1$ suffices.
Reversing the same capacities leaves $(0,4)$ and requires $e=3$.

**If you can move capacity, put larger rounds first.** This never delays
greedy on any word when the individual prices are nondecreasing. To
see why, put $G(t)=F_e(b(x,t))$. If $F_e(s+1)=j$, the block from
$s+2$ through $j$ costs at most $e$. Shifting it one place earlier
cannot raise its price, so $F_e(s)\ge j-1$. Both $F_e$ and $b$ advance
by at most one per step, hence so does $G$. For capacity $k$ write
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
At $e=P(m)-P(d)$ only capacity can prevent a finish, exactly when
$\sum_{i<r}k_i<m$ for a nonconstant rule.
[`Decision.extraFor_eq`](../formal/SameVerdict/Price.lean) identifies
the least sufficient allowance with the maximum path price.
The [Python scheduler](../src/sameverdict/schedule.py)
uses constant capacity and binary search. It raises an error if capacity
makes the deadline impossible.

## What if buyers can choose any IDs?

Keep the symmetric verdict and allow all assignments. Write
$[s]=\{1,\ldots,s\}$ for the first $s$ public IDs, with $[0]=\varnothing$.
A buyer chooses fresh IDs using only purchased answers. Each block is
committed before its answers arrive. Fix any independent random seed.

There are two orders to track.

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

### Forcing a public prefix

> **Forcing lemma.** Suppose $t$ answers have been observed and the
> verdict is open. Pick $b(y,t)\le s\le m$. If all purchases so far
> lie in $[s]$, some completion makes the public reviewer stop by $s$
> and forces the buyer to purchase **all** of $[s]$.

**Proof.** Use the [single replacement](#one-word-makes-every-checkpoint-tight)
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

### The cost of a prescribed first block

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

**Proof for general costs.** Let $C(A)$ be the cost of a set $A$,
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

The formula also prices the next order **after an open public prefix**
of length $t$. Apply it to the unread suffix with minimum $b(x,t)-t$.
Write $b=b(x,t)$ in the original numbering. Only requested IDs beyond
$b$ count against the allowance. For a consecutive block ending at $j$,

$$
e_{\min}(\{t+1,\ldots,j\})=[P(j)-P(b)]_+.
$$

Requiring this excess to be at most $e$ and imposing capacity recovers
the [last safe endpoint](#the-last-safe-endpoint). Freedom to choose
later IDs cannot make a longer first batch safe.
[`Decision.first_endpoint_iff`](../formal/SameVerdict/Commitment.lean)
proves the initial case. The reduction to a suffix requires that all
earlier purchases form a public prefix.

### Zero allowance forces the same IDs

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

With enough capacity the unique largest safe order takes all $b-t$
unread IDs in $[b]$. See [`Order.rigidity`, `zero_iff` and `block_subset`](../formal/SameVerdict/Rigidity.lean).

### Comparing rounds on one assignment

At zero allowance and unlimited capacity the public greedy prefix
contains **every ID** the other buyer has bought after each round,
on the same assignment. For the induction step, take a fastest
completion of the greedy history. Its certificate contains all the
other buyer's observations by the induction hypothesis. Their earliest
stop is therefore no later, so their next order lies in the next greedy
prefix. After greedy finishes, the identical final sets give the same
inclusion. Hence greedy finishes no later. See
[`Order.covers_ids`](../formal/SameVerdict/Rigidity.lean).

A binding capacity changes this conclusion. Consider a three-of-five
vote $(+,+,-,+,-)$ with capacity two. Both orders below respect the
zero-allowance cap on all assignments. The second simply interchanges
IDs 2 and 3 inside the first three positions.

| Buyer        | First order | Second order | Third order |
| ------------ | ----------- | ------------ | ----------- |
| Public order | 1, 2        | 3            | 4           |
| Reordered    | 1, 3        | 2, 4         | Done        |

Both buy the same four IDs. Seeing a split first makes the larger second
order safe. The comparison under uniform placements still holds for sorted prices.

### Moving a certificate into public order

For the deadline and mean-cost comparisons that follow, assume
**nondecreasing prices per ID**. The first $Q$ IDs are the cheapest
$Q$, so exactness and the spending cap give

$$
P(T(y))\le P(Q)\le\operatorname{bill}(z)\le P(T(z))+e.
$$

The [forcing argument](#forcing-a-public-prefix) assumed the earlier
purchases lay inside the prefix. At positive allowance some may lie
outside it. To bound the next order, take an extension of the current
$t$ answers that decides at $b=b(y,t)$. Keep every purchased answer at
its actual public ID. Copy each outside answer into a vacant position
in $[b]$, then fill the remaining $b-t$ vacancies with the deciding
extension. The first $b$ public answers now contain the certificate.

Replay produces the same first $t$ responses and the same next order.
If the order brings total purchases to $j$, then $P(j)\le P(b)+e$.
Capacity supplies the other bound on $J_i$. The earlier chain argument
therefore applies **in query order**.
[`Word.transfer`](../formal/SameVerdict/Placement.lean) constructs the
assignment and the replay.

This assignment can depend on the buyer. For [ternary cutoffs](../formal/SameVerdict/Panel.lean)
repeating the nearer extreme gives a single completion that decides
by $b$ under **every** permutation. For “all equal” on three bits,
$b=2$ initially, yet every word has a permutation beginning with two
equal bits, still open at two.

### Comparing buyers on the same population

A uniform public assignment gives a uniform query stream on the same
histogram $H$ because $\phi$ is a bijection. For every $y$, if buyer
$A$ finishes by round $r$ on $\phi(y)$, greedy finishes by $r$ on $y$.
Counting successful words gives

$$
\Pr_H(R_A\le r)\le\Pr_H(R_{\rm greedy}\le r).
$$

The comparison holds for each histogram separately and therefore for
any mixture of these uniform distributions.

This comparison can pair different public assignments. At positive
allowance even the bills can reverse on a single assignment. For a
two-bit OR with unit prices and $e=1$, asking ID 2 first saves a label
on $(0,1)$ and costs one more on $(1,0)$.

### The minimum price of an exact decision

Keep prices sorted and remove the spending cap. The lower bound $P(T(y))$ still
holds. Under uniform placements it has the public serial bill's law.
Zero-allowance batching therefore minimizes the mean and every cost
quantile. This accounts for the work of **locating** a certificate when
its positions are unknown.

Under an exchangeable law giving positive mass to every word, the
nonnegative excess over $P(T(y))$ can have mean zero only if it vanishes
on every stream. Such a buyer obeys the serial cap in query order.
Greedy therefore minimizes mean rounds among mean-cost minimizers.
[The mean-cost proof](../formal/SameVerdict/Rounds/Optimality.lean)
uses full support in this last step. On an OR supported only on all
zeros, buying everything at once attains the minimum mean cost.

### When the panel is sampled

Draw an ordered panel of $m$ distinct IDs uniformly from $N$. Fix the
population histogram and a nondecreasing price list indexed by panel
position, common to all draws. For an assignment $z$ of those answers to the
$N$ IDs, let $L_A(z)$ be the probability over draws that buyer $A$
misses round $r$.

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

This proves minimax optimality. [`Decision.sample_minimax`](../formal/SameVerdict/Counting/Population.lean)
allows any alphabet and any symmetric verdict. The [benchmark](../formal/SameVerdict/Counting/Benchmark.lean)
specializes the count to wins, ties and losses.

**Limits.** With prices $(1,3,1,1)$, capacity two, $e=2$ and an OR,
prefix buyers need three rounds on all zeros. Querying IDs 1 and 3, then
2 and 4 if needed, takes two. The second order implies public $T\ge2$,
so its bill of six is safe. Prefix optimality still holds for unsorted
prices. Side information or a restricted space of possible words can
also change the comparison.

## How many rounds under a random order?

Assume unit prices, unlimited capacity, $0\le e<m$ and
$\rho=d/(m+1)\ge\delta>0$. For binary threshold rules, or for ternary
cutoffs satisfying the [tie regularity condition](rounds.md#the-result),
the worst mean over uniformly shuffled histograms $H$ is

$$
\min_B\max_H\mathbb E_H R_B
=\max_H\mathbb E_H R_{\rm adaptive}
=\frac{\log(m/(e+1))}{-\log(1-\rho)}+O(1).
$$

One critical histogram gives the matching logarithmic lower bound
while forcing fixed checkpoints to take $\Theta(m/(e+1))$ rounds on
average.
For odd majority and the finite sign test at fixed level the leading
term is $\log_2(m/(e+1))$. The [round proof](rounds.md) gives finite
tail inequalities and an all-tie counterexample without regularity.

## Prior work

[Curtailed inspection](https://doi.org/10.1080/00401706.1972.10488988)
and [Corlay and Enttsel, Proposition 2](https://arxiv.org/abs/2609.21813)
address early decisions. [Model-choice certificates](https://arxiv.org/abs/2609.18622)
and [instance complexity](https://arxiv.org/abs/2309.15026) study how
much information suffices with hindsight.

Related work on symmetric Boolean functions studies
[competitive ratios](https://arxiv.org/abs/1006.4136) and
[expected query cost](https://arxiv.org/abs/2111.08793).
Other models study [adaptivity gaps](https://arxiv.org/abs/2208.03810),
[round competitiveness](https://doi.org/10.1007/s00453-022-01035-6)
and [batch setup costs](https://optimization-online.org/wp-content/uploads/2024/06/sequential_batch_testing.pdf).
Here the spending limit depends on what a serial reviewer would buy
on that same assignment.
