# How many labels can support a decision?

[Classifier comparison](sign-test.md) · [Deadlines](theory.md) · [Exact calculation](../benchmarks/power.py) · [Lean](../formal/SameVerdict/Sign/Power.lean)

Suppose two classifiers disagree on **512 rows**. A challenger that
saves at least 64 errors on the whole batch should pass with probability
at least 80%. We allow at most 5% false approvals. How large a panel
must we be prepared to label?

| Null hypothesis         | Smallest panel with conditional control | Smallest panel with overall control | Minimum power at the latter size | Extra for six guaranteed rounds |
| ----------------------- | --------------------------------------: | ----------------------------------: | -------------------------------: | ------------------------------: |
| Saves at most 0 errors  |                                     232 |                             **228** |                         80.2755% |                              20 |
| Saves at most 16 errors |                                     303 |                             **303** |                         80.2818% |                              27 |

These minima are over deterministic tests of win, tie and loss counts
that preserve approval whenever a loss becomes a tie or a tie becomes
a win. The panels are uniform samples without replacement. The last
column uses unit prices, unlimited capacity and the [serial bill](theory.md#the-last-safe-endpoint)
for each test as its baseline. It is an allowance for batching. Total
purchases still cannot exceed the panel size.

The [default rule](sign-test.md) controls **conditional size**. It keeps
the false approval rate within 5% at each possible number of sampled
non-ties. **Overall control** (unconditional size) requires the same
limit after averaging over that count for each null population. The
two tests can disagree. Choose the test, margin and panel size before
seeing any labels. Every schedule then preserves the chosen decision.

Run `uv run --locked python -W error -m benchmarks.power` for the calculation.
It uses integers and fractions. Percentages here are rounded.

## One sum for size and power

Let $W,Z,L$ count wins, ties and losses among $N$ disagreements. Write
$G=W-L$. The null is $G\le k$. Plan for all alternatives $G\ge g$,
where $0\le k<g\le N$. Both $k$ and $g$ count errors. An improvement of
at least $\delta$ in error rate on $B$ rows corresponds to
$g=\lceil B\delta\rceil$, including the rows where predictions agree.

A size-$m$ panel with $h$ non-ties passes at $c_h$ wins. With the
[upper-tail counts](sign-test.md#the-terminal-test), the number of
approving subsets and the probability of approval are

$$
A_c(W,Z,L)=\sum_{h=0}^m \binom{Z}{m-h}
  \sum_{i=c_h}^h \binom Wi\binom L{h-i},\qquad
P_c(W,Z,L)=\frac{A_c(W,Z,L)}{\binom Nm}.
$$

The sample is uniform. Within a selected set, even an unfavorable order
gives the same verdict. [`Cutoff.audit_count`](../formal/SameVerdict/Sign/Sampling.lean)
proves the count for any monotone cutoff table and any ordering of
each subset. [Classification](../formal/SameVerdict/Sign/Classification.lean)
identifies the vote counts with differences of real error sets. Changing
the schedule alone preserves **both** size and power.

To find the largest false approval rate and smallest power, check two
one-dimensional boundaries. Put $H_j(b)=(j+b,N-2j-b,j)$. Then

$$
\max_{G\le k}P_c=\max_{2j+k\le N}P_c(H_j(k)),\qquad
\min_{G\ge g}P_c=\min_{2j+g\le N}P_c(H_j(g)).
$$

Couple populations by drawing the same IDs. Changing one loss to a tie
or one tie to a win preserves every approval because $c_{h+1}-c_h$
is zero or one. From below $k$, make such changes until reaching $k$.
From above $g$, reverse them until reaching $g$. Each change moves the
gain by exactly one. This proves [both reductions](../formal/SameVerdict/Sign/Power.lean),
including odd totals.

The gain alone does not determine power. With $m=64$ and $k=0$ the
default test passes **25.12%** of panels at $(288,0,224)$ and **92.86%**
at $(64,448,0)$. Both populations save 64 errors. The worst case is
**22.92%** at $(282,12,218)$. Even a perfectly executed six-round
schedule cannot remedy that lack of power.

## Choosing a panel also prices its deadlines

At fixed $m$ the conditional test takes the smallest
valid cutoff on every row. Every other conditionally valid upper-tail
test approves a subset of those panels. Thus the first $m$ at which
the minimum power meets the target is the smallest feasible panel.
Scan in increasing order. A single counterexample eliminates a size.
A census always passes every alternative.

Power can fall when $m$ increases. At $k=0$, moving from 232 to 233
raises the no-tie cutoff from 126 to 127 and **reduces** minimum power
from 80.2680% to 79.2831%. Binary search on power can skip a solution.

The no-tie cutoff $q_m=c_m$ behaves better. For a nonconstant test
with $q_m>m/2$, the minimum certificate is $d_m=m+1-q_m$.
At unit prices and unlimited capacity, the
[hard deadline](theory.md#one-number-determines-the-hard-deadline) is

$$
r(e+1)\ge m-d_m+1=q_m.
$$

At fixed $N,k,\alpha$, the default $q_m$ is nondecreasing in $m$.
Consider a cutoff passing for $m+1$ draws. In every compatible null
urn with at least $m+1$ items, the first $m$ draws have no more wins
than the first $m+1$. An urn with exactly $m$ items has at most
$\lfloor(m+k)/2\rfloor$ wins, below the passing cutoff by the null
census condition. Thus the same cutoff passes for $m$ draws.

**The first feasible conditional panel minimizes the necessary allowance
for every hard deadline.** This holds for a common list of nondecreasing
prices per position and a common calendar of capacities. For a
competing panel of size $n\ge m$ with positive power and conditional
control, its cutoff is at least $q_m$. Hence $d_n\le d_m+(n-m)$.
If the larger panel's checkpoint is at most $n-m$ slots ahead, its next
budget reference $\max(d_n,t_n+1)$ is also at most $n-m$ ahead.
Shifting a paid block to earlier slots cannot increase its cost.
Capacity gives the same comparison, so induction preserves the lead
bound. If the larger panel finishes, so does the smaller one. See
[`Schedule.checkpoint_shift`](../formal/SameVerdict/Frontier.lean)
and [`Level.design_optimal`](../formal/SameVerdict/Sign/Power.lean).

The guarantee covers every input and order, relative to each rule's own
serial bill. Expected labels and random-order quantiles are different
objectives.

For a deadline that can be missed, the probability of [approval by the
deadline](protocol.md#will-the-challenger-pass-by-the-deadline) depends
on the joint distribution of verdict and stopping round.

## What conditional control costs

At 64 labels we can quantify the price of controlling size separately
on each row. The overall test below preserves every approval of the
default test and adds selected cells.

| Margin $k$ | Test at $m=64$ | Maximum false approval | Minimum power | Power at $(64,448,0)$ | $c_{64}$ |
| ---------: | -------------- | ---------------------: | ------------: | --------------------: | -------: |
|          0 | Conditional    |                4.0867% |      22.9234% |              92.8598% |       39 |
|          0 | Overall        |                4.9699% |  **25.1203%** |              97.4081% |       39 |
|         16 | Conditional    |                1.1096% |       0.0233% |               0.0233% |       42 |
|         16 | Overall        |                4.8929% |  **17.3044%** |              84.4414% |       40 |

At $k=16$, a panel with no losses needs 18 wins under conditional
control and six under the overall test. Consider a null population of
16 wins and 496 ties. Given six non-ties, all six must be wins. The
chance of drawing at least six non-ties in the first place is only
about **0.882%**. Overall control can use that information. Even its
optimal worst-case power here, 17.3044%, falls well short of 80%.

### Constructing an enlargement

Each cell $(a,b)$ specifies the panel's wins and losses. Ties fill the
remaining slots. Accepting it forces approval of every cell with at
least $a$ wins and at most $b$ losses. The smallest enlargement of a
given table has cutoffs

$$
c'_h=\min(c_h,\max(a,h-b)).
$$

Thus a cell can be added to some valid enlargement exactly when this
one passes the size check. [`Cutoff.relax_feasible`](../formal/SameVerdict/Sign/Unconditional.lean)
formalizes that equivalence.

The [benchmark](../benchmarks/power.py) visits cells by decreasing
$a-b$, breaking ties by fewer losses. Each immediate improvement has
already been considered. Skip a cell if a feasible immediate improvement
is missing. Otherwise adding this cell costs exactly
$\binom Wa\binom Lb\binom Z{m-a-b}$ additional approvals at each null
boundary population. Add it if all counts remain within
$\lfloor\alpha\binom Nm\rfloor$. Once rejected for cost, a cell stays
unaffordable. The final table is maximal by inclusion among level
tests containing the starting table.

To reproduce the first row of the opening table, choose the rule
before asking for labels. This uses the repository's benchmark helpers.

```python
from fractions import Fraction

from benchmarks.power import approval, boundary, design, enlarge

target = Fraction(4, 5)
assert design(512, 64, target).size == 232
rule = enlarge(512, 228)
assert min(approval(rule, h) for h in boundary(512, 64)) >= target
```

The order of cell additions is a design choice. For
$N=15,m=10,k=0,\alpha=1/20$, adding
$(4,1)$ to the default gives size $1/33$ and adding $(5,2)$ alone gives
$47/1001$. Their union already reaches $151/3003>1/20$ at $(5,5,5)$.
No single level test contains every feasible enlargement. We establish
optimality only when an independent upper bound is attained.

## How to rule out a smaller budget

For any cell $(a,b)$ define two rules.

- $C^+$ accepts exactly the improvements of that cell, including itself.
  Its cutoff at $h$ is $\min(h+1,\max(a,h-b))$.
- $C^-$ rejects exactly the cell and everything worse. Its cutoff is
  $\min(a+1,\max(0,h+1-b))$.

If $P_{C^+}(H)>\alpha$ at even one null population $H$, **every** level
test must reject the cell. It can therefore have power at most
$P_{C^-}(H')$ on any proposed alternative $H'$. A single null, alternative
and cell can disprove a budget. See
[`Cutoff.power_bound`](../formal/SameVerdict/Sign/Unconditional.lean).

### Two tails decide feasibility without ties

Let $u=\lfloor(N+k)/2\rfloor$, the largest
possible null win count. A monotone test accepting $q$ wins with no
ties must accept any panel with at least $q$ wins. Thus the smallest
possible no-tie cutoff is exactly

$$
q=\min\left\{a:
\sum_{i=a}^m\binom ui\binom{N-u}{m-i}
\le\alpha\binom Nm\right\}.
$$

The null $(u,0,N-u)$ always works, even when $N+k$ is odd. In that
case its gain is $k-1$. The pure win threshold $q$ controls size at
**every** null, including those with ties, because its approval
probability depends only on $W$ and increases with $W$.

Now put $v=\lceil(N+g)/2\rceil$. Among no-tie alternatives,
$(v,0,N-v)$ has the fewest wins. For target power $\pi$, the second
and final check is

$$
\sum_{i=q}^m\binom vi\binom{N-v}{m-i}\ge\pi\binom Nm.
$$

This is necessary because any level test uses a no-tie cutoff at least
$q$. It is sufficient because the pure win threshold attains the bound
at $v$ and does at least as well on every other no-tie alternative.
[`Cutoff.binary_design_iff`](../formal/SameVerdict/Sign/Unconditional.lean)
allows ties under the null. The restriction concerns only the alternatives
whose power we promise.

For binary classification with exactly one correct class, disagreements
cannot tie. The minimum panel at $k=16$ is then **299**. Whether ties
are possible must follow from the task definition before labels are
observed.

### A single panel tie can change the answer

With ties allowed on both sides, the second tail is still an upper
bound on minimum power. This rules out every $m<228$ at $k=0$.
The enlargement at 228 attains it.

Why does conditional control cost four more labels? Below 232, only
228 and 230 survive the no-tie check. On the same population
$(287,2,223)$ the default conditional tests have power **79.0430%**
and **79.6606%** respectively. Every other conditionally valid table
has weakly larger cutoffs on every row. Neither size can reach 80%.

At $k=16$, the no-tie check rules out every $m<303$ except 299 and 301.
Test the cell $(q-1,m-q)$ with a single tie using the null $(263,2,247)$
and alternative $(287,2,223)$.

| $m$ | $q$ | No-tie power ceiling | Size witness for $C^+$ | Power ceiling from $C^-$ |
| --: | --: | -------------------: | ---------------------: | -----------------------: |
| 299 | 164 |             80.1502% |                5.1375% |             **78.9242%** |
| 301 | 165 |             80.8074% |                5.1719% |             **79.6079%** |
| 303 | 166 |             81.4545% |                5.2054% |             **80.2818%** |

The conditional test already attains the last bound. Both the enlarged
test at $k=0,m=228$ and the conditional test at $k=16,m=303$ attain the
no-tie cutoff floor. That floor cannot decrease with panel size, by the
same nested draws in the one fixed urn. The [deadline comparison](../formal/SameVerdict/Sign/Unconditional.lean)
therefore extends to **all** monotone level tests meeting the target in
these examples. The finite searches and numerical equalities are checked
by Python. Lean proves the implications used to certify them.

Allowing ties raises the minimum from 299 to 303 at $k=16$. The
obstruction is a panel with a **single tie**, witnessed by populations
with **two ties**. Checking only the largest possible number of
non-ties would miss it.

## Which budget buys timely approval?

A hard deadline promises a verdict on every order. In a model comparison
we may instead want at least 80% probability of **approving a sufficiently
good challenger by round six**. In general this [joint event](protocol.md#will-the-challenger-pass-by-the-deadline)
can lose monotonicity. With no ties in the alternatives, one population
again suffices.

Keep the opening example with 512 disagreements, target gain 64 and
level 5%. Use a uniform ordered sample, unit prices and unlimited
capacity. The table shows the first two panel sizes at which ordinary
power can reach 80% for each margin. Each entry under $e$ is the
**least allowance for timely approval** at that panel size.

| Margin | Panel | No-tie cutoff |   $e$ | Timely power at $e-1$ | Timely power at $e$ | Allowance for a hard deadline |
| -----: | ----: | ------------: | ----: | --------------------: | ------------------: | ----------------------------: |
|      0 |   228 |           124 | **5** |              79.9240% |            80.2150% |                            20 |
|      0 |   230 |           125 | **4** |              78.9017% |            80.5098% |                            20 |
|     16 |   299 |           164 | **6** |              79.6237% |            80.0201% |                            27 |
|     16 |   301 |           165 | **5** |              78.7234% |            80.2728% |                            27 |

Two more panel slots **reduce the allowance by one** in both examples.
They also change the serial baseline, so the smaller allowance alone
does not imply fewer labels bought.

### Why one population suffices

Fix an attainable no-tie cutoff $a$, allowance $e$ and deadline $r$.
Let $F_a(i)$ be the fraction of uniform orders of $i$ wins and $m-i$
losses that approve on time. It is zero for $i<a$. Above the cutoff,
the [binary tail comparison](finite-rounds.md#the-exact-worst-binary-tallies)
says that the chance of missing the deadline can only fall as $i$
increases. Hence $F_a$ is nondecreasing over the entire row. This
argument allows nondecreasing prices and a fixed capacity calendar.

In a binary population of $W$ wins, the probability of timely approval is

$$
J_a(W)=\frac{1}{\binom Nm}
\sum_{i=0}^m \binom Wi\binom{N-W}{m-i} F_a(i).
$$

Mark the first $W$ IDs as wins and couple populations using the same
uniform subset. Increasing $W$ can only increase the number of marks
in that subset. Averaging $F_a$ proves $J_a(W)\le J_a(W+1)$. In fact
this argument lifts [any statistic with nondecreasing conditional
means](../formal/SameVerdict/Sign/Timely.lean) from shuffled panels to
sampled populations. A pointwise comparison of two particular orders
would fail.

### A necessary and sufficient check

For the same $u$ and $v$ as in the [two-tail criterion](#two-tails-decide-feasibility-without-ties),
the deadline target $\pi$ is attainable exactly when some win threshold
$a$ satisfies both

$$
T_{u,N-u}(m,a)\le\alpha\binom Nm,\qquad J_a(v)\ge\pi.
$$

To see necessity, take any valid monotone table with no-tie cutoff $a$.
The null with $u$ wins forces the first inequality. On a binary path
the two gaps always use row $m$, so [every batch](../formal/SameVerdict/Dispatch.lean)
matches that of the pure threshold. Greedy is optimal under the
[spending cap](query-order.md#when-the-panel-is-sampled), including
against buyers choosing their own IDs when the guarantee must hold
on every assignment. For sufficiency, the pure threshold controls size
even with ties under the null, and the least favorable binary alternative
has $v$ wins. See [`Cutoff.timely_design_iff`](../formal/SameVerdict/Sign/Timely.lean).

The [integer calculation](../benchmarks/power.py) checks that at each
size in the table even ordinary power at the next higher cutoff falls
below 80%. For example, raising 124 to 125 at $m=228$ leaves only
74.93% power. This forces the cutoff before the deadline calculation.
For a fixed rule, each order has a [minimum allowance](theory.md#the-price-of-a-deadline)
to finish by $r$, so checking adjacent allowances proves minimality.
We do not assume that changing the cutoff preserves this ordering.

## Can a larger allowance overcome limited capacity?

**Six rounds at 37 units each cannot reach the 80% target. At 38 they
can.** This threshold holds at zero margin with overall size control,
even if the designer can change the panel size and the test. It also
allows ties. The spending allowance must be free to increase.

### A fixed test

Couple all panel sizes by taking prefixes of the same shuffled population.
Let $B_r$ be the sum of the first $r$ capacities, $t=\min(m,B_r)$ and
$u=m-t$. After seeing $a$ wins and $b$ losses in $t$ observations, the
test must approve under **every** completion exactly when

$$
a\ge c_{a+b+u}.
$$

Filling the $u$ unread slots with losses is the least favorable
completion. Thus the event $F_t$ of forced approval is itself an
ordinary test on $t$ observations, with [shifted cutoff](theory.md#check-the-remaining-deadline-during-a-run)
$c^{0,u}_{h}=c_{h+u}$.
A cutoff above $h$ rejects that row. This test inherits the slope
condition. It is a way to count the event, never a change to the
verdict of an unfinished run.

Write $A$ for terminal approval. Let $s_r$ and $u_r$ be the
[fixed and fastest endpoints](theory.md#what-if-we-already-have-a-log-of-serial-stops)
at round $r$. For any allowance, on the same order,

$$
\underbrace{F_{s_r}}_{\text{fixed on time}}
\subseteq \underbrace{A\cap\{R_{\rm greedy}\le r\}}_{\text{adaptive on time}}
\subseteq F_{u_r}\subseteq F_t\subseteq A.
$$

Greedy meets every deadline the fixed schedule meets. Conversely,
finishing by round $r$ requires $T\le u_r\le t$. Thus a log of serial
stops **with verdicts** can bound timely approval before we replay
any adaptive batches. The [fast witness](theory.md#the-fast-end-preserves-the-verdict-too)
preserves both fields for every entry, so $\Pr(F_{u_r})$ is the exact
upper bound given only that joint log. A uniform ordering imposes
additional constraints.

If $s_r=t$, both schedules attain $F_t$. An allowance covering the
difference between the full panel and the minimum serial bill suffices.
See [`Cutoff.byRound_bounds` and `Cutoff.byRound_eq`](../formal/SameVerdict/Sign/Capacity.lean).

Write $J$ for the probability of adaptive approval by round $r$.
Feedback rescues exactly $J-\Pr(F_{s_r})$ of all draws. The remaining
gap to ordinary approval splits into two nonnegative parts.

$$
\Pr(A)-J =
\underbrace{\Pr(A)-\Pr(F_t)}_{\text{lost to capacity}}
+\underbrace{\Pr(F_t)-J}_{\text{recoverable with more allowance}}.
$$

For the 228-slot binary threshold of 124, capacity 37 leaves 222 slots.
At the boundary of 288 wins and 224 losses, even unlimited spending
can approve by round six with probability at most **59.7780%**.
This number applies to that fixed test.

### Choosing the test as well

Let $m_*$ be the smallest ordinary panel meeting both the false
approval and power requirements in the chosen family. Then

$$
\boxed{\text{Some design attains the timely power target}
\quad\Longleftrightarrow\quad B_r\ge m_* .}
$$

**Necessity.** Shorten any proposed test to $t$ as above. Its ordinary
approval event $F_t$ contains every timely approval and is contained
in $A$. Hence it has at least the required power and at most the
allowed overall size. This gives an ordinary feasible panel of size
$t\le B_r$. The argument never assumes that power increases with panel
size.

**Sufficiency.** Use the first feasible panel. At allowance
$P(m_*)-P(d)$ above the serial bill, take every available slot until
the decision is forced. All verdicts arrive on time. This allowance
is sufficient and can often be reduced.

The proof works for any test family closed under shortening and any
common law on ordered populations under each hypothesis.
[`Cutoff.capacity_iff`](../formal/SameVerdict/Sign/Capacity.lean)
allows separate monotone constraints on approval events. For **conditional
size**, the conditioning row changes, so we need a second argument.
On row $h$ of the shorter panel compare $h$ draws with $h+u$ draws
in the same effective population of size $h+N-t$.
[Critical-count monotonicity](#choosing-a-panel-also-prices-its-deadlines)
makes the shorter critical count at most $c_{h+u}$. See
[`Level.shorten_valid`](../formal/SameVerdict/Sign/Capacity.lean).
The shortened table remains conditionally valid. It can be stricter
than the default table. Choosing the smallest valid cutoffs on the
shorter panel can only increase power.

For $r>0$ rounds of equal capacity the minimum per round is $\lceil m_*/r\rceil$.
For the opening example the corresponding six-round requirements are

| Margin | Overall, binary alternatives | Overall, ties allowed | Conditional, ties allowed |
| -----: | ---------------------------: | --------------------: | ------------------------: |
|      0 |                  38 from 228 |           38 from 228 |               39 from 232 |
|     16 |                  50 from 299 |           51 from 303 |               51 from 303 |

When the allowance is fixed, the timing of capacity can matter. For
binary alternatives, zero margin and capacity 64, the [same exact
calculation](../benchmarks/power.py) as above gives

| Panel | Least extra for 80% by round six | Timely power with one less | Timely power at that allowance | Extra to guarantee a verdict |
| ----: | -------------------------------: | -------------------------: | -----------------------------: | ---------------------------: |
|   228 |                                7 |                   79.9360% |                       80.1945% |                           24 |
|   230 |                                6 |                   79.4306% |                       80.4899% |                           25 |

The larger panel reduces the allowance for timely approval while
**increasing** the allowance for a guaranteed verdict. These comparisons
use each test's own serial bill.

## Scope

The [matched-pairs literature](references.md#power-and-paired-tests)
motivates comparing conditional and unconditional size. Here both
predictions and labels are fixed. Sampling without replacement gives
the discrete boundaries and integer certificates above. Randomized
tests, weighted losses and claims about future batches need separate
analyses.
