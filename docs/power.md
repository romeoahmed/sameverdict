# How many labels give the test enough power?

[Classifier comparison](sign-test.md) · [Deadlines](scheduling.md) · [Exact calculation](../benchmarks/power.py) · [Lean](../formal/SameVerdict/Sign/Power.lean)

Two classifiers disagree on **512 rows**. We want at least 80% power
whenever the challenger saves 64 or more errors on the whole batch.
Under each null population, the chance of a false approval must stay
at or below 5%. How many labels should we budget?

For the default test at zero margin, a panel of 64
[finishes within six rounds](benchmarks.md#pricing-a-deadline) on at
least 99% of uniform ordered draws with two extra labels available,
unit prices and unlimited capacity. Its minimum power is just **22.92%**.
On some populations most reviews retain the incumbent even when the
challenger saves 64 errors.

The [default sign test](sign-test.md) controls **conditional size**.
For every null population it bounds the false approval probability
at each possible number of sampled non-ties. **Overall size** applies
the same limit after averaging over that count, still separately for
each null population. The table gives the smallest feasible panels
when ties are possible. A panel limit counts the labels available to
the test. Early stopping can leave some of them unused.

| Null hypothesis         | Conditional panel | Overall panel | Minimum power, overall | Extra for six rounds |
| ----------------------- | ----------------: | ------------: | ---------------------: | -------------------: |
| Saves at most 0 errors  |               232 |       **228** |               80.2755% |                   20 |
| Saves at most 16 errors |               303 |       **303** |               80.2818% |                   27 |

The last column gives the least allowance above the [serial bill](scheduling.md#the-last-safe-endpoint)
for the overall design to guarantee **either verdict** on every order,
with unit prices and unlimited capacity. [Approval by round six](#which-budget-buys-timely-approval)
is a different objective.

We compare deterministic tests of win, tie and loss counts that
preserve approval when a loss becomes a tie or a tie becomes a win.
Choose the test, margin and panel size before drawing a uniform
sample without replacement. Every legal schedule preserves the verdict.
Run `uv run --locked python -W error -m benchmarks.power` to reproduce
the calculations. Percentages are rounded from exact counts.

## One sum for size and power

Let $W,Z,L$ count wins, ties and losses among the $N$ disagreements.
Write $G=W-L$. Test the null $G\le k$ and plan for all alternatives
$G\ge g$, where $0\le k<g\le N$. The margin $k$ and target gain $g$
both count errors saved. The test controls false approvals through $k$,
and the design promises power from $g$ onward. Between them neither
requirement applies. A reduction of at least $\delta$ in error rate on
$B$ rows means $g=\lceil B\delta\rceil$, including rows with identical
predictions. Write $\alpha$ for the false approval limit.

With $h$ non-ties in a panel of size $m$, approve at $c_h$ wins.
Using the [hypergeometric tail counts](sign-test.md#the-terminal-test),
the probability of approval is

$$
P_c(W,Z,L)=\frac{1}{\binom Nm}\sum_{h=0}^m
\binom{Z}{m-h}\underbrace{\sum_{i=c_h}^h\binom Wi\binom L{h-i}}_{T_{W,L}(h,c_h)}.
$$

Choose the ties, then the remaining wins and losses. Each subset
contributes the same verdict in [every order](../formal/SameVerdict/Sign/Sampling.lean).
Only the subset must be uniform for this calculation.

Both extremes reduce to one-dimensional searches. Write
$H_j(b)=(j+b,N-2j-b,j)$ for the population with gain $b$ and $j$ losses.
Then

$$
\max_{G\le k}P_c=\max_{2j+k\le N}P_c(H_j(k)),\qquad
\min_{G\ge g}P_c=\min_{2j+g\le N}P_c(H_j(g)).
$$

Couple populations by sampling the same IDs. Changing a loss to a tie
or a tie to a win increases $G$ by one and preserves every approval.
Repeat until a null at lower gain reaches $k$. Reverse the changes
until an alternative at higher gain reaches $g$. This proves
[both boundary reductions](../formal/SameVerdict/Sign/Power.lean).

**Equal gains can have very different power.** At $m=64,k=0$ the
default test approves **25.12%** of panels at $(288,0,224)$ and
**92.86%** at $(64,448,0)$. Both populations save 64 errors.
The minimum, **22.92%**, occurs at $(282,12,218)$.

## Choosing a panel also prices its deadlines

At fixed $m$ the default test uses the smallest conditionally valid
cutoff on every row. It approves every panel that any conditionally
valid test in this class can approve. Scan $m$ in increasing order,
eliminating a size as soon as one alternative misses the target.
A census passes every alternative.

A larger panel can **reduce** power because the cutoff moves in whole wins.
At $k=0$, moving from 232 to 233 raises the no-tie cutoff from 126 to 127. Minimum power falls from
80.2680% to 79.2831%, so binary search can miss the first solution.

The default no-tie cutoff $q_m=c_m$ is nondecreasing in $m$ at fixed
$N,k,\alpha$. Here $h=m$ and $h+U=N$, with $U=N-m$ disagreements
left outside the panel.
[Reducing the draw size](sign-test.md#the-terminal-test) preserves
validity, so the smallest valid cutoff cannot increase on a smaller panel.

When $m/2<q_m\le m$, the shortest certificate has
$d_m=m+1-q_m$ observations. At unit prices and unlimited capacity,
the [hard deadline](scheduling.md#one-number-determines-the-hard-deadline)
of $r$ rounds is feasible with allowance $e$ exactly when

$$
r(e+1)\ge m-d_m+1=q_m.
$$

**The first feasible conditional panel minimizes the allowance for
every hard deadline.** This holds with any common capacity calendar
and nondecreasing prices by position. A competing conditional design
of size $n\ge m$ meeting the same positive power target needs a
no-tie cutoff at least $q_m$, so $d_n\le d_m+n-m$. If its checkpoint
$t_n$ leads $t_m$ by at most $n-m$, then $\max(d_n,t_n+1)$ leads
$\max(d_m,t_m+1)$ by at most the same amount. Shifting the next
block back by $n-m$ slots cannot increase its cost or violate capacity.
Induction preserves the lead bound. Whenever the larger panel finishes,
the smaller one can too. See [`Schedule.checkpoint_shift`](../formal/SameVerdict/Frontier.lean)
and [`Level.design_optimal`](../formal/SameVerdict/Sign/Power.lean).

## What conditional control costs

At 64 labels we can enlarge the default approval region while keeping
overall size below 5%.

| Margin $k$ | Test at $m=64$ | Maximum false approval | Minimum power | Power at $(64,448,0)$ | $c_{64}$ |
| ---------: | -------------- | ---------------------: | ------------: | --------------------: | -------: |
|          0 | Conditional    |                4.0867% |      22.9234% |              92.8598% |       39 |
|          0 | Overall        |                4.9699% |  **25.1203%** |              97.4081% |       39 |
|         16 | Conditional    |                1.1096% |       0.0233% |               0.0233% |       42 |
|         16 | Overall        |                4.8929% |  **17.3044%** |              84.4414% |       40 |

For $k=16$ and no sampled losses, conditional control requires 18 wins.
The enlarged test needs six. In a null population of 16 wins and
496 ties, six sampled non-ties must all be wins. Yet drawing at least
six non-ties has probability only **0.882%**. Overall control can use
that information. Even its optimal minimum power of 17.3044% here is
far below 80%.

### Constructing an enlargement

A cell $(a,b)$ records the panel's wins and losses. Approving it
forces approval with at least $a$ wins and at most $b$ losses. The
[smallest enlargement](../formal/SameVerdict/Sign/Unconditional.lean)
that includes it has cutoffs

$$
c'_h=\min(c_h,\max(a,h-b)).
$$

The [benchmark](../benchmarks/power.py) visits cells by decreasing
$a-b$, breaking ties by fewer losses. It adds a cell only if all
its strict improvements already pass. Then at each null boundary
population the cost is exactly
$\binom Wa\binom Lb\binom Z{m-a-b}$ additional approving subsets.
Keep the cell if every count stays within $\lfloor\alpha\binom Nm\rfloor$.

The result is maximal by inclusion. A rejected cell stays unaffordable
and blocks every worse cell. The order of additions can matter. For $N=15,m=10,k=0,\alpha=1/20$, adding $(4,1)$ to the
default gives size $1/33$, and adding $(5,2)$ alone gives $47/1001$.
Their union reaches $151/3003>1/20$ at $(5,5,5)$. We claim optimal
power only when a separate upper bound matches the construction.

## How to rule out a smaller budget

A single cell $(a,b)$ can certify that no level test reaches the
power target. Consider two extreme rules.

- $C^+$ approves the cell and all its improvements, with cutoffs
  $\min(h+1,\max(a,h-b))$.
- $C^-$ rejects the cell and everything worse, approving all other
  cells. Its cutoffs are $\min(a+1,\max(0,h+1-b))$.

If $P_{C^+}>\alpha$ at one null population, every level test must
reject the cell. Its power on any alternative is then
[bounded by $P_{C^-}$](../formal/SameVerdict/Sign/Unconditional.lean).

### Two tails decide feasibility without ties

Let $u=\lfloor(N+k)/2\rfloor$ be the largest null win count.
The null $(u,0,N-u)$ has gain $k$ or $k-1$, depending on parity.
It forces the no-tie cutoff of any overall level test to be at least

$$
q=\min\left\{a:T_{u,N-u}(m,a)\le\alpha\binom Nm\right\}.
$$

The pure threshold of $q$ wins controls size at **every** null, including
those with ties. Its approval probability depends only on $W$ and is
nondecreasing in $W$.

Among no-tie alternatives the fewest possible wins are
$v=\lceil(N+g)/2\rceil$. A target power $\pi$ is therefore attainable
[if and only if](../formal/SameVerdict/Sign/Unconditional.lean)

$$
T_{v,N-v}(m,q)\ge\pi\binom Nm.
$$

Necessity follows by testing $(v,0,N-v)$ at the cutoff floor.
Sufficiency follows because the pure threshold does at least as well
on every other no-tie alternative. In binary classification with a
single correct class, a disagreement cannot tie. At $k=16$ the minimum
panel is then **299**. Make this restriction before sampling.

### A single panel tie can change the answer

With ties allowed, the binary calculation still bounds minimum power
from above. At $k=0$ it rules out every $m<228$. The enlargement at
228 attains the bound. Below 232 only 228 and 230 survive the binary
check. At $(287,2,223)$ their default conditional tests reach just
**79.0430%** and **79.6606%**, explaining the four extra labels.

At $k=16$ the binary check rules out every $m<303$ except 299 and 301.
Test the single-tie cell $(q-1,m-q)$ against the null $(263,2,247)$
and alternative $(287,2,223)$.

| $m$ | $q$ | No-tie power ceiling | Size witness for $C^+$ | Power ceiling from $C^-$ |
| --: | --: | -------------------: | ---------------------: | -----------------------: |
| 299 | 164 |             80.1502% |                5.1375% |             **78.9242%** |
| 301 | 165 |             80.8074% |                5.1719% |             **79.6079%** |
| 303 | 166 |             81.4545% |                5.2054% |             **80.2818%** |

The cell costs too much to approve in all three rows. The power
ceiling after rejecting it eliminates 299 and 301. At 303 the
conditional test attains the ceiling. Allowing ties raises the minimum
from **299 to 303**. A panel with one tie and populations with two
are enough to prove the difference.

Both the enlargement at $(k,m)=(0,228)$ and the default at $(16,303)$
attain the no-tie cutoff floor. That floor cannot decrease as $m$
grows, by nested draws from the same null urn. The
[hard deadline comparison](../formal/SameVerdict/Sign/Unconditional.lean)
therefore extends to all monotone overall level tests meeting the
target in these examples. Lean proves the implications. Python checks
the finite searches and numerical equalities.

## Which budget buys timely approval?

Let $A$ be approval and $R$ the completion round. A deadline leads to
three probabilities, each answering a different planning question.

| Quantity          | Planning question                                          |
| ----------------- | ---------------------------------------------------------- |
| $\Pr(R\le r)$     | How often do we get either verdict by round $r$?           |
| $\Pr(A)$          | How often does the challenger pass, however long it takes? |
| $\Pr(A,\ R\le r)$ | How often can we approve the challenger by round $r$?      |

On an alternative the third quantity is **timely power**. It can [lose monotonicity](benchmarks.md#will-the-challenger-pass-by-the-deadline)
when ties are possible. For no-tie alternatives one population suffices.

Take a uniform ordered sample from each binary alternative and use greedy
review with unit prices and unlimited capacity. The table gives the first
two feasible panel sizes under overall control and the least allowance $e$ for 80%
timely power by round six.

| Margin | Panel | No-tie cutoff |   $e$ | Timely power at $e-1$ | Timely power at $e$ | Allowance for a hard deadline |
| -----: | ----: | ------------: | ----: | --------------------: | ------------------: | ----------------------------: |
|      0 |   228 |           124 | **5** |              79.9240% |            80.2150% |                            20 |
|      0 |   230 |           125 | **4** |              78.9017% |            80.5098% |                            20 |
|     16 |   299 |           164 | **6** |              79.6237% |            80.0201% |                            27 |
|     16 |   301 |           165 | **5** |              78.7234% |            80.2728% |                            27 |

Two more panel slots reduce the allowance by one in each example.
The serial baseline changes too, so this need not reduce total labels.

### Why one population suffices

Fix a win threshold $a$, allowance $e$ and deadline $r$. Let $f_a(i)$
be the fraction of uniform orders of $i$ wins and $m-i$ losses that
approve on time. It is zero below $a$. For $i\ge a$ the
[binary tail comparison](finite-rounds.md#the-exact-worst-binary-tallies)
shows that the chance of missing the deadline cannot increase with
$i$. This holds for nondecreasing prices and any fixed capacity calendar.

For a binary population with $W$ wins, write the timely power as

$$
J_a(W,e,r)=\frac{1}{\binom Nm}
\sum_{i=0}^m\binom Wi\binom{N-W}{m-i}f_a(i).
$$

Mark the first $W$ IDs as wins and use the same uniform subset as $W$
increases. Its win count can only increase. Since $f_a$ is nondecreasing,
$J_a(W,e,r)\le J_a(W+1,e,r)$. The [argument](../formal/SameVerdict/Sign/Timely.lean)
requires monotonicity only after averaging over orders.

### A necessary and sufficient check

Keep the panel size fixed and the prices nondecreasing. A single test
can face several deadlines, with **binary alternatives** and ties still
allowed under the null. Let $\pi(e,r)$ be the target
probability of approval by round $r$ at allowance $e$, with zero for
unspecified pairs. Using $u,v$ from the
[two-tail criterion](#two-tails-decide-feasibility-without-ties),
[all targets are feasible](../formal/SameVerdict/Sign/Timely.lean)
exactly when **one threshold** $a$ satisfies

$$
T_{u,N-u}(m,a)\le\alpha\binom Nm,\qquad
J_a(v,e,r)\ge\pi(e,r)\quad\text{for every }e,r.
$$

Every valid table passes the first check at its no-tie cutoff $a$.
On binary paths both gaps use row $m$, so the table and the pure
threshold dispatch identical batches under [greedy review](query-order.md#when-the-panel-is-sampled).
Conversely the pure threshold controls size even with ties under the
null, and the same binary alternative with $v$ wins is worst for every
pair. A target at $r=m$ specifies ordinary power since all reviews
finish by then.

For each size above, raising the cutoff by one drops even ordinary
power below 80%. For instance a threshold of 125 on 228 draws gives 74.93%.
This forces the cutoff. For a fixed rule, increasing the allowance
can only [advance completion](scheduling.md#the-price-of-a-deadline),
so checking adjacent allowances proves minimality.

## Can a larger allowance overcome limited capacity?

**Six rounds of 37 slots cannot reach the 80% target. Six rounds of
38 can.** At zero margin and overall level 5% this holds even if
we can change the panel size and test, allow ties and spend freely.

### A fixed test

Take prefixes of the same ordered population. Let $A$ be terminal
approval, $T$ the serial stop and $F_j=A\cap\{T\le j\}$. After $j\le m$
observations with $a$ wins and $h$ non-ties, approval is forced if
and only if $a\ge c_{h+m-j}$. The worst completion fills all $m-j$
unread slots with losses. Thus $F_j$ is an ordinary test on a shorter
panel with cutoff $c_{h+m-j}$, capped at $h+1$ in
[Python](../benchmarks/power.py). Capping leaves the event unchanged.

Write $B_r$ for cumulative capacity by round $r$ and $t=\min(m,B_r)$.
Let $s_r$ and $u_r$ be the fixed and fastest checkpoints. The guaranteed
checkpoint $g_r^+$ covers exactly those approving stops for which
**every** order with the same stop and verdict finishes by round $r$.
For any allowance, prices and capacity calendar, [`Cutoff.byRound_bounds`](../formal/SameVerdict/Sign/Capacity.lean)
gives the following inclusions on the same draw.

$$
\underbrace{F_{s_r}}_{\text{fixed}}
\subseteq\underbrace{F_{g_r^+}}_{\text{guaranteed}}
\subseteq\underbrace{A\cap\{R_{\rm greedy}\le r\}}_{\text{actual}}
\subseteq\underbrace{F_{u_r}}_{\text{fastest}}
\subseteq\underbrace{F_t}_{\text{capacity}}
\subseteq A.
$$

A [serial log](serial-logs.md) containing only stops and verdicts gives
**sharp bounds** $\Pr(F_{g_r^+})$ and $\Pr(F_{u_r})$ for each deadline.
The lower endpoint counts approvals guaranteed on time. By
[`Cutoff.guaranteed_iff`](../formal/SameVerdict/Rounds/Serial.lean),
every other approving entry admits a late order. At the upper endpoint
every approval with $T\le u_r$ admits a timely order. These witnesses
preserve the log, but can change the tally and the distribution of orders.

**When does greedy attain the ceiling?** Write $q=c_m$. For
$0<q\le t$, [equality on every ordered input](../formal/SameVerdict/Sign/Capacity.lean)
is equivalent to reaching $t$ at the guaranteed checkpoint.

$$
A\cap\{R_{\rm greedy}\le r\}=F_t\quad\Longleftrightarrow\quad t\le g_r^+.
$$

The inclusions give sufficiency. For necessity, $q-1$ wins and $t-q$
losses followed by a win force approval exactly at $t$. If $g_r^+<t$,
some order with that stop and verdict is late. When $q=0$ approval
is immediate. When $q>t$ the capacity event is empty.

For example, require four wins in five votes. With unit prices, zero
allowance and two slots per round, the first two fixed checkpoints
are 2 and 3. After two opening wins greedy buys two more votes, approving
every order starting with four wins. It attains $F_4$ even though
$s_2=3$.

An allowance covering the full panel price minus the minimum serial
bill gives $s_r=t$ for every round of a nonconstant test. This
[single allowance](../formal/SameVerdict/Sign/Capacity.lean) attains
the entire capacity curve. For adaptive approval probability $J$ by
round $r$, feedback gains $J-\Pr(F_{s_r})$ over fixed review. The
remaining gap splits exactly.

$$
\Pr(A)-J =
\underbrace{\Pr(A)-\Pr(F_t)}_{\text{lost to capacity}}
+\underbrace{\Pr(F_t)-J}_{\text{recoverable with more allowance}}.
$$

For the 228-slot threshold of 124 wins, capacity 37 leaves 222 slots
by round six. At $(288,0,224)$ even unlimited spending gives at most
**59.7780%** timely power for this test.

### Choosing the test as well

Let $m_*$ be the smallest panel meeting the size and power targets
without a deadline. If the test family permits shortening by losses and
we can choose the allowance freely, then

$$
\boxed{\text{Some design attains the timely power target}
\quad\Longleftrightarrow\quad B_r\ge m_* .}
$$

**Necessity.** Shorten a proposed test to $t$. Since $F_t$ contains
every timely approval and lies inside $A$, it meets the power target
and preserves overall size control. This gives a feasible ordinary
panel of size $t\le B_r$ without assuming power increases with panel size.

**Sufficiency.** Use the first feasible panel and allow
$P(m_*)-P(d)$ above its serial bill, where $P$ is cumulative price
and $d$ its shortest certificate. Every slot can be used until the
verdict is forced. All orders finish on time.

[`Cutoff.capacity_iff`](../formal/SameVerdict/Sign/Capacity.lean) allows
any law on ordered populations shared across panel sizes under each
hypothesis. The size constraint must survive shrinking an approval
event and the power constraint must survive enlarging it.

For **conditional size** the conditioning row changes. Row $h$ of
the shorter test and row $h+m-t$ of the original have the same upper
bound $h+N-t$ on population non-ties. The [row comparison](sign-test.md#the-terminal-test)
shows that $c_{h+m-t}$ stays valid for $h$ draws.
[Shortening preserves conditional size](../formal/SameVerdict/Sign/Capacity.lean),
and using the least valid cutoffs can only increase power.

For $r>0$ rounds of equal capacity the minimum per round is
$\lceil m_*/r\rceil$.
In the opening example this gives the following six-round requirements.

| Margin | Overall, binary alternatives | Overall, ties allowed | Conditional, ties allowed |
| -----: | ---------------------------: | --------------------: | ------------------------: |
|      0 |                  38 from 228 |           38 from 228 |               39 from 232 |
|     16 |                  50 from 299 |           51 from 303 |               51 from 303 |

With a fixed allowance, the timing of capacity can matter. For binary
alternatives at zero margin, [limiting each round to 64 slots](../benchmarks/power.py)
changes the allowances for both targets.

| Panel | Least extra for 80% by round six | Timely power with one less | Timely power at that allowance | Extra to guarantee a verdict |
| ----: | -------------------------------: | -------------------------: | -----------------------------: | ---------------------------: |
|   228 |                                7 |                   79.9360% |                       80.1945% |                           24 |
|   230 |                                6 |                   79.4306% |                       80.4899% |                           25 |

The larger panel needs less allowance for timely approval but more
to guarantee a verdict. Each uses its own serial bill. For the separate
problem of keeping a fixed test on time with no extra spending, see
[capacity reservations](capacity.md).

## Scope

The [paired-test literature](references.md#power-and-paired-tests)
motivates the comparison of conditional and overall size. Here the
labels and predictions are fixed. Only the sampled IDs and their order
are random. Randomized decisions, weighted losses and performance on
future batches require separate analyses.
