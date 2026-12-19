# The price of a feedback round

[Overview](../README.md) · [Lean proofs](../formal/README.md) · [Test design](power.md) · [Exact benchmark](benchmarks.md)

Fix the panel, its order and the decision rule. Imagine a reviewer
asking for one answer at a time and stopping as soon as the verdict
cannot change. We want that verdict with fewer rounds of feedback.

**How far can we go without ever buying an extra label?** If the
batch has room, we can reach the earliest stop still possible. In a
four-of-seven vote, two wins and two losses leave both sides two votes
short. The earliest stop is vote six. Buying votes five and six together
is safe. Buying vote seven would waste a vote on some continuations.

This local choice also minimizes the number of rounds on **each input**
among policies that buy consecutive prefixes. The result holds for
any fixed order. Randomness enters only when we ask how often a
particular input or order occurs.

| What is fixed?                   | What can we infer?                                                                                   |
| -------------------------------- | ---------------------------------------------------------------------------------------------------- |
| A prefix and the rule            | [Largest safe request](#the-last-safe-endpoint) at the current prices and capacity                   |
| One complete input               | [Minimum allowance](#the-price-of-a-deadline) to finish by a deadline                                |
| Two inputs under symmetric rules | [Timing comparison](#when-is-one-review-faster-on-every-schedule) across schedules                   |
| A symmetric rule on all inputs   | [Exact worst case](#one-number-determines-the-hard-deadline) from a single shortest certificate size |

The prefix restriction matters. If a reviewer can choose which IDs
to buy next, [separate arguments](query-order.md) give the conditions
for the same guarantees.

## The last safe endpoint

Fix a panel of $m$ units. A **word** $x=(x_1,\ldots,x_m)$ lists their
answers in public order. The terminal rule $D$ assigns a verdict to each
feasible word. Write $y\sim_t x$ if the first $t$ answers agree. The
prefix is **open** if two feasible completions give different verdicts.
The [curtailed inspection](references.md#early-decisions-and-certificates)
rule stops at

$$
T(x)=\min\{t:\forall y\sim_t x,\ D(y)=D(x)\}.
$$

Call a policy a **buyer**. It is exact if it returns $D(x)$ on every
feasible word. A **prefix buyer** takes consecutive units in public
order. In round $i+1$, it chooses up to $k_{i+1}>0$ unread units
using only the first $i$ replies. The entire request is paid for
before the next reply arrives. Stopping before $T(x)$ would give
the same verdict on two indistinguishable completions that require
different verdicts.

Let $P(t)$ be the cumulative price of the first $t$ units, with $P(0)=0$
and positive integer increments. A prefix buyer must satisfy

$$
P(T(x))\le\operatorname{bill}(x)\le P(T(x))+e
\quad\text{for every }x.
$$

The integer allowance $e\ge0$ applies once per run. At an open prefix
of length $t$ the next endpoint $j$ must satisfy $P(j)\le P(T(y))+e$
for **every** $y\sim_t x$.
Since $P$ is increasing, the tightest constraint comes from the
earliest possible stop. Define

$$
b(x,t)=\min_{y\sim_t x} T(y),\qquad
F_e(s)=\max\{j\le m:P(j)\le P(s)+e\}.
$$

Combining the budget and capacity bounds gives the **last safe endpoint**

$$
\boxed{J_i(x,t)=\min\{t+k_{i+1},F_e(b(x,t))\}.}
$$

To compute it, find the earliest compatible stop $b(x,t)$, add as
many further units as $e$ can buy, then cap the batch at $k_{i+1}$.

Every endpoint from $t+1$ through $J_i$ is feasible. After that request
the buyer can stop if the verdict is forced, or proceed one at a time to
$T(x)$. Going farther violates capacity or overspends on a completion
attaining $b$. With $e=0$, exactness and the cap force the final endpoint
to equal $T(x)$.

For the [sign test](sign-test.md#how-two-gaps-determine-the-next-request),
$b=t+\min(g_+,g_-)$. The [finite sequence proof](../formal/SameVerdict/Panel.lean)
derives the gaps from all possible completions. The [dispatch proof](../formal/SameVerdict/Dispatch.lean)
connects their computed endpoints, bill and verdict to the abstract rule.

## The price of a deadline

**Greedy** always chooses $J_i$ and stops at the first decisive response.
For fixed $x$ and $i$, the endpoint $J_i(x,t)$ is nondecreasing in $t$
while the prefix stays open. The capacity bound advances, and observing
more answers only removes candidate completions from the minimum for $b$.

This monotonicity is the key to the proof. Getting farther in one
round can only improve the options in the next. To certify that
**every** legal prefix buyer misses round $r$, exhibit a chain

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

To **price** a chain, ask when a request starting at $t$ can cross a
mark $u$ with $t<u<T(x)$. It must reach at least $u+1$. Writing
$[a]_+=\max(a,0)$, the minimum allowance for this jump is

$$
p_i(x,t,u)=
\begin{cases}
\infty & t+k_{i+1}\le u,\\
\bigl[P(u+1)-P(b(x,t))\bigr]_+ & t+k_{i+1}>u.
\end{cases}
$$

All jumps in the chain are blocked exactly when
$e<\min_{i<r}p_i(x,s_i,s_{i+1})$. Meeting the deadline requires
breaking at least one link in **each** chain. The least such allowance is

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
and the [six-round calculation](benchmarks.md#pricing-a-deadline).

### How much feedback is enough?

An evaluator may report a summary computed from purchased answers.
Include enough memory to recover earlier summaries, and signal a
decision as soon as it is forced. The restricted greedy trajectory
matches full feedback exactly when each reachable open prefix has
the same next endpoint as every open prefix with the same length and
summary. [The feedback proof](../formal/SameVerdict/Feedback.lean)
gives both directions.

In a four-of-seven vote at zero allowance, the first four votes may
split 3–1 or 2–2. Both require “continue”, but the largest safe batches
have sizes one and two. The evaluator can report that size. A dispatcher
receiving only “continue” must use the same next request in both cases.

With constant capacity, each open prefix contributes an integer window
$[t+1,J(x,t)]$. The request crossing $t$ starts no later than $t$, so a
safe schedule must hit this window. Conversely, hitting every required
window makes each request safe. Repeatedly choosing the least right
endpoint leaves a disjoint family of witness windows. This is
[Gallai’s interval theorem](references.md#query-costs-and-feedback).
One path gives adaptive greedy. The union over all paths gives fixed
checkpoints. The chain proof also covers varying capacity.

## When is one review faster on every schedule?

How much timing information does $b_x(t)=b(x,t)$ retain? Take two
words $x,y$ of length $m$. They can come from **different** symmetric
rules, even on different alphabets. Use the same price list, capacities
and allowance for both. Write $\sigma$ for this schedule, $R_x(\sigma)$
for its greedy round count and $T_x$ for the serial stop.

$$
\boxed{
\begin{gathered}
R_x(\sigma)\le R_y(\sigma)\quad\text{for every }\sigma\\
\Updownarrow\\
T_x\le T_y\quad\text{and}\quad
b_x(t)\ge\min\{T_x,b_y(t)\}\quad(0\le t<T_x).
\end{gathered}
}
$$

To see sufficiency, clip each purchase at its own serial stop. Until
$x$ finishes it has read at least as many units as $y$.
Indeed, if $y$ is at $i$ and $x$ at $j\ge i$, the capacity on $x$
reaches at least as far. Its price allowance covers a base of at least
$\min(T_x,b_y(i))$ by monotonicity. This suffices to match the
next endpoint of $y$ up to $T_x$.
Induction gives the comparison.

**Any failure can be witnessed by round two.** Pick $0\le t\le k\le m$.
Charge one per unit with a single surcharge of $m$ at position $k+1$
if it exists. Allow $m$ extra. Start with capacity $t$ if $t>0$, then
allow the whole panel in a round. Skip the opening request when $t=0$.

1. After the opening, a word has finished exactly if $T\le t$.
   Taking $t=T_y$ and $k=m$ detects $T_x>T_y$.
2. If $T>k$, the next request finishes exactly if $b(t)>k$. Moving
   from $k$ to $k+1$ alone costs $m+1$. Once the base includes
   the surcharge, the remaining units together cost at most $m$.

Thus if $T_x\le T_y$ but the path inequality fails at $t$, take
$k=b_x(t)$. Both stops exceed $k$. Only $y$ finishes on the next
request. These are comparison schedules for a proof. The allowance
in the actual review stays fixed. See [`Decision.rounds_le_all_iff`
and `Decision.probes_iff`](../formal/SameVerdict/Rounds/Timing.lean).

**At a common stop $s$**, the criterion reduces to $b_x\ge b_y$.
There is a direct check using unit prices and zero allowance. Buy
one at a time, except for one unrestricted request after $t<s$
answers. The review takes

$$
R=t+1+s-b(t).
$$

So the path determines the round count under every schedule, and
these simple schedules recover every point of the path. A log meant
to replay all deadlines exactly must distinguish different paths.
With [coarser logs](serial-logs.md) we can still give sharp ranges.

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
Every shorter prefix agrees with $z$, whose verdict differs. It must
remain open. Taking $s=m$ proves that $z$ itself needs all $m$ answers.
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
t_{i+1}=\min\{t_i+k_{i+1},F_e(\max(d,t_i+1))\}\quad(t_i<m).
$$

These checkpoints suffice on every input once $t_r=m$. Conversely,
on $z$ even greedy with full feedback follows exactly these checkpoints
and needs the last answer. Hence **$r$ rounds suffice on all inputs
if and only if $t_r=m$**, taking $t_i=m$ after exhaustion. The same
$z$ attains the [maximum path price](../formal/SameVerdict/Price.lean)
for every deadline, price list and capacity calendar.

For example, on three bits both majority and “all equal” have $d=2$.
Their worst-case deadlines coincide even though “all equal” is
nonmonotone. Parity has $d=m$, so the whole panel fits the serial
budget immediately.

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

For the [64-label test](../formal/SameVerdict/Example.lean) on 512
disagreements at level 5% and zero margin, $c_{64}=39$. A sequence of
39 wins forces approval, and 26 losses force retention. Thus $d=26$.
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

For a vote cutoff, a prefix with $a$ wins and $\ell$ losses leaves another
cutoff on the suffix. If the suffix contains $h$ non-ties, it needs

$$
c^{a,\ell}_h=[c_{h+a+\ell}-a]_+
$$

wins. This follows by adding back the observed counts. Shifting the row,
subtracting $a$ and clipping at zero preserve the unit slope. Thresholds
above $h$ all reject that row, so replacing them by $h+1$ also preserves
the rule and its slope. The same path bounds apply from any open
prefix, with the new minimum equal to the smaller current gap.
See [`Cutoff.given_decision` and `Cutoff.given_minimum`](../formal/SameVerdict/Panel.lean).
By symmetry we can also fix the **suffix** and test the prefix. Fixing
only losses or only wins gives the [two sums for the serial law](benchmarks.md#a-shortcut-for-serial-and-fixed-schedules).

For unit prices and unlimited capacity, substitute $m-t$ for the panel
size and $b(x,t)-t$ for the minimum. The two occurrences of $t$ cancel.
[`Decision.remaining_iff`](../formal/SameVerdict/Frontier.lean) gives the
exact test for $r$ more rounds.

$$
\boxed{m+1-b(x,t)\le r(e+1)}.
$$

After 10 wins and 16 losses in the 64-label example, the nearest decision
is 10 labels away. Thus $b=36$ and three further rounds require
$29\le3(e+1)$, or [at least nine extra labels](../formal/SameVerdict/Example.lean).
This is a check against the agreed allowance. If it is too small,
continue past the deadline with the same rule.

## Capacity, logs and random order

Choose the next step by the information available before dispatch.

- A [capacity calendar](capacity.md) limits each request. It can protect
  every finish, just selected deadlines, or the worst-case finish.
- A [serial log](serial-logs.md) gives bounds without a model of order.
  Under exchangeability a few fields can determine the whole cost law.
- Under a uniform shuffle, the [placement argument](query-order.md#comparing-buyers-on-the-same-population)
  compares buyers even when they can choose the next IDs. For a 512–511
  majority with no allowance the worst order takes 512 rounds. The
  shuffled mean is 11.60. See the [finite bounds](finite-rounds.md),
  [growth rates](rates.md) and [exact counts](benchmarks.md).
