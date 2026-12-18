# The price of a feedback round

[Overview](../README.md) · [Lean proofs](../formal/README.md) · [Test design](design.md) · [Exact benchmark](protocol.md)

A serial reviewer reads one answer at a time, in a public order.
The reviewer stops as soon as the unread answers cannot affect the
verdict. A batch buyer pays for a whole request before seeing any of
its answers. How many rounds of feedback can batching save given a
limit on what it can spend beyond the serial bill?

| Question                                                                                  | Assumptions                                                       | Result                                               |
| ----------------------------------------------------------------------------------------- | ----------------------------------------------------------------- | ---------------------------------------------------- |
| [How far can the next request go?](#the-last-safe-endpoint)                               | Fixed order, any terminal rule                                    | The earliest compatible stop sets the budget.        |
| [Can we guarantee a deadline?](#one-number-determines-the-hard-deadline)                  | Symmetric verdict, all inputs possible                            | One input tests every deadline.                      |
| [Can we request specific IDs first?](query-order.md#the-cost-of-a-prescribed-first-block) | All inputs, symmetric verdict, free choice of IDs                 | Only IDs beyond the shortest certificate cost extra. |
| [How often will we finish on time?](query-order.md#when-the-panel-is-sampled)             | Same decision model, uniform ordered sample, nondecreasing prices | Greedy minimizes the worst miss probability.         |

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

An **exact** buyer must return $D(x)$ on every feasible word.
In round $i$, starting at zero, a **prefix** buyer requests at most
$k_i>0$ consecutive unread units in public order. Each request can use
only the answers already purchased. Stopping before $T(x)$ would give
the same verdict on two indistinguishable completions that require
different verdicts.

Let $P(t)$ be the cumulative price of the first $t$ units, with $P(0)=0$
and positive integer increments. A prefix buyer must satisfy

$$
P(T(x))\le\operatorname{bill}(x)\le P(T(x))+e
\quad\text{for every }x.
$$

The integer allowance $e\ge0$ applies once per run. At an open prefix
of length $t$, every compatible word remains possible. The next endpoint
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
[Gallai’s interval theorem](references.md#query-costs-and-feedback).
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

For the [64-label test](../formal/SameVerdict/Example.lean), $d=26$.
A three-round guarantee costs 12 extra labels. At 11 the worst input
reaches only 37, 49 and 61. At 12 it reaches 38, 51 and 64. A six-round
guarantee costs six extra labels.

### What if we already have a log of serial stops?

In four-of-seven majority, both `++--++-` and `+++--+-` approve on
vote six. With no extra labels and unlimited capacity the first split
is 2–2 or 3–1. Greedy can buy two more votes together only after the
2–2 split. The same tally, verdict and serial stop can take **two or
three rounds**.

Suppose the log gives $H(t)=\Pr(T\le t)$. For a nonconstant vote
cutoff, we can give **sharp bounds at every deadline**. Keep the fixed
checkpoints $t_i$ above. Define a second sequence starting at $u_0=0$,

$$
B(t)=\min\left(t+d,\left\lfloor\frac{m+1+t}{2}\right\rfloor\right),
\qquad u_{i+1}=\min\{u_i+k_i,F_e(B(u_i))\}.
$$

Then

$$
\boxed{H(t_r)\ \le\ \Pr(R_{\rm greedy}\le r)\ \le\ H(u_r).}
$$

For example, suppose every logged run of the 64-label test needed the
last answer. With unit prices, unlimited capacity and zero allowance,
$u_i$ visits $26,45,55,60,62,63,64$. The same serial log is compatible
with every run taking **seven rounds** or every run taking **39**.

#### The slow end works for every symmetric decision

Greedy covers all words with $T\le t_r$. For any $s\in[d,m]$, change
answer $s$ of the [pivotal word](#one-word-makes-every-checkpoint-tight)
to the restoring letter. Greedy still follows the fixed checkpoints
through the request crossing $s$, which now settles the verdict.
Thus one word with $T=s$ finishes by round $r$ exactly when $s\le t_r$,
for **all** prices, capacities and allowances. See
[`Decision.hard_at_stop` and `Decision.covers_iff`](../formal/SameVerdict/Frontier.lean).

#### Which paths can a vote cutoff follow?

Fix $T=s$ and write $b_t=b(x,t)$ through $s$. For a [vote cutoff](sign-test.md#how-two-gaps-determine-the-next-order)
the following conditions characterize all possible integer paths for $d\le s\le m$.

$$
b_0=d,\quad b_s=s,\qquad
t<b_t,\quad b_{t+1}-b_t\in\{0,1\},\quad 2b_t\le m+1+t
\quad(0\le t<s).
$$

The endpoints and unit increments follow from symmetry and the
definition of $T$. For the last inequality, the remaining quotas sum to
$m+1-t$ while the prefix is open. Their minimum is $b_t-t$, at most
half the sum.

Conversely start with the two quotas $c_m$ and $m+1-c_m$. Each win
reduces the first by one, each loss the second. If $b_{t+1}=b_t$,
reduce a smaller quota. If $b_{t+1}=b_t+1$, reduce the larger quota.
In the latter case equality of the quotas would violate the next
ceiling. Thus their minimum always equals $b_t-t$, first reaching
zero at $s$. Fill the remaining slots arbitrarily with wins or losses.
**Every possible path has a tie-free realization.** The paths depend only
on $m,d$, even though path probabilities depend on the population
and the cutoff table. See [`path_of_panel` and `panel_of_path`](../formal/SameVerdict/Rounds/Paths.lean).

#### The fast end preserves the verdict too

The unit increments and the ceiling give $b_t\le\min(s,B(t))$. This
upper path satisfies all the conditions. By monotonicity, greedy cannot
reach beyond $u_r$. On the upper path it follows $u_i$ until the first
request crossing $s$. Clipping $B(t)$ to $s$ cannot change that crossing.
When $B(t)\ge s$ the price cap already covers $s$, so only capacity
can prevent reaching it.

We can even choose the original verdict. Let $q$ be its initial quota
and $q'=m+1-q$ the other one. Each observation reduces exactly one quota
by one, so $s\ge q$. If $q>q'$, first consume $q-q'$ units of $q$.
During this stretch the smaller gap stays at $d=q'$ and $b_t=t+d$.
Now the desired quota is a minimum. In the construction above, whenever
the quotas tie and the minimum must drop, consume the desired quota.
It stays a minimum and hits zero at $s$. See
[`Cutoff.quota_le_stop` and `Cutoff.fast_at_stop`](../formal/SameVerdict/Rounds/Paths.lean).

Place the mass of each stop on its slow witness or its fast witness.
Each choice attains one bound for **all deadlines at once**. The fast
construction also works separately within each verdict. Thus a log
with verdicts gives a [sharp upper bound on timely approvals](design.md#a-fixed-test).
These conclusions use only the stated log information and require
policies to be legal on all words. The witness laws need not preserve
a given tally or a uniform shuffle.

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
subtracting $a$ and clipping at zero preserve the unit slope. Thus the
same path bounds apply from any open prefix, with the new minimum equal
to the smaller current gap. See [`Cutoff.given_decision` and
`Cutoff.given_minimum`](../formal/SameVerdict/Panel.lean).
By symmetry we can also fix the **suffix** and test the prefix. Fixing
only losses or only wins gives the [two sums for the serial law](protocol.md#a-shortcut-for-serial-and-fixed-schedules).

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

## When order is random

The hard deadline applies to every order. Under a uniform shuffle,
the [placement argument](query-order.md#comparing-buyers-on-the-same-population)
compares the entire distribution of round counts, including buyers
that choose their own IDs. For a 512–511 majority and no allowance,
the worst order takes 512 rounds. The shuffled mean is 11.60.

Use the [finite bounds](finite-rounds.md) for binary thresholds,
the [growth rate](rounds.md) for general cutoff tables with ties,
or [exact counts](protocol.md) for a specific panel design.
