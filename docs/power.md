# How many labels give the test enough power?

[Classifier comparison](sign-test.md) · [Deadlines](scheduling.md) · [Exact calculation](../benchmarks/power.py) · [Lean](../formal/SameVerdict/Sign/Panels.lean)

Two classifiers disagree on **512 rows**. We want at least 80% power
whenever the challenger saves 64 or more errors on the whole batch.
How small can the panel be if the false approval rate must stay at
or below 5% for every null population?

At zero margin the default 64-label test has just **22.92%** minimum
power. Yet with two extra labels, unit prices and unlimited capacity,
it [finishes within six rounds](benchmarks.md#pricing-a-deadline) on
at least 99% of uniform ordered draws.

The [default sign test](sign-test.md) controls **conditional size** at
each possible count of sampled non-ties. **Overall size** applies the
same 5% limit after averaging over that count, still separately for each
null population. With ties allowed, each minimum below is attained by
a simple rule. Approve when sampled wins minus losses reach the required lead.

| Null margin $k$ | Size control | Minimum panel | Required lead | Minimum power | Extra for six rounds |
| --------------: | ------------ | ------------: | ------------: | ------------: | -------------------: |
|               0 | Overall      |       **228** |            19 |      80.2755% |                   20 |
|               0 | Conditional  |       **232** |            20 |      80.2680% |                   20 |
|              16 | Either       |       **303** |            29 |      80.2818% |                   27 |

The null allows the challenger to save up to $k$ errors on the **whole
batch**. The lead counts net wins in the **sample**. For example,
`Rule.lead(228, 19)` controls overall size at zero margin here.
The same lead can exceed the 5% limit in other designs.

At each of these sizes the rule maximizes the minimum power even
among tests subject only to the overall size limit. The default
conditional test at 232 or 303 has the same minimum and can do better
on individual populations. With 15 non-ties at $k=0,m=232$ it needs
12 wins. A lead of 20 is impossible on that row.

The last column gives the least allowance above the [serial bill](scheduling.md#the-last-safe-endpoint)
that guarantees **either verdict** by round six on every order, at unit
prices and unlimited capacity. [Approval by round six](#which-budget-buys-timely-approval)
is a separate objective.

These optima cover deterministic tests of win, tie and loss counts
that preserve approval when a loss becomes a tie or a tie becomes a win.
Fix the test, margin and panel size before sampling uniformly without
replacement. [Lean](../formal/SameVerdict/Sign/Panels.lean) proves the
optimality criteria for arbitrary panel sizes. The [Python benchmark](../benchmarks/power.py)
checks the counts for this design and rounds percentages for display.
Run `uv run --locked python -W error -m benchmarks.power` to reproduce them.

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
The minimum of **22.92%** occurs at $(282,12,218)$.

### Checking the counts

The [benchmark](../benchmarks/power.py) updates one tail per row using
the [recurrence proved in Lean](../formal/SameVerdict/Sign/Counts.lean). Put
$t_h=T_{W,L}(h,c_h)$, $a=c_h$ and $M=\binom Wa\binom L{h+1-a}$.
For $h<W+L$, each approving $h$-subset can be extended by a non-tie
in $W+L-h$ ways.
Count the extensions by marking the new item in the larger subset.

$$
(h+1)t_{h+1}=(W+L-h)t_h+
\begin{cases}
aM & c_{h+1}=a,\\
-(h+1-a)M & c_{h+1}=a+1.
\end{cases}
$$

Only the subsets with exactly $a$ wins need a correction. For a fixed
cutoff, add back the marked wins whose deletion loses approval. For a
rising cutoff, remove the marked losses whose deletion leaves an
approving subset. Start with $t_0=\mathbf 1\{c_0=0\}$. At each row
add $t_h\binom Z{m-h}$ to the total. This evaluates the entire sum in
one pass, with exact integer division at each step.

## Choosing a panel also prices its deadlines

The default test uses the smallest conditionally valid cutoff on each
row, so it maximizes power at fixed $m$. Scan $m$ in increasing order,
discarding a size as soon as one alternative misses the target.
A census passes every alternative.

A larger panel can **reduce** power because the cutoff moves in whole wins.
At $k=0$, moving from 232 to 233 raises the no-tie cutoff from 126 to 127.
Minimum power falls from 80.2680% to 79.2831%, so binary search can
miss the first solution.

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

Start with the smallest possible approval region. If any sample can
pass, then an all-win sample must pass. For $m=k+1<N$ and $k>0$, the
[least level allowing any approval](../formal/SameVerdict/Sign/Panels.lean)
is

$$
\alpha_{\rm overall}=
\frac{\binom{\lfloor(N+k)/2\rfloor}{m}}{\binom Nm},
\qquad
\alpha_{\rm conditional}=\frac{1}{k+2}.
$$

Overall control counts all-win subsets in the null with the most wins.
Conditional control must allow for [an urn with just one loss](sign-test.md#which-urn-maximizes-the-tail).
At $N=512,k=16$, the first level is below $0.001\%$ and the second
exceeds $5\%$. This comparison concerns the possibility of approval.
It gives no guarantee of high power.

At 64 labels we can enlarge the default approval region while keeping
overall size below 5%.

| Margin $k$ | Test at $m=64$ | Maximum false approval | Minimum power | Power at $(64,448,0)$ | $c_{64}$ |
| ---------: | -------------- | ---------------------: | ------------: | --------------------: | -------: |
|          0 | Conditional    |                4.0867% |      22.9234% |              92.8598% |       39 |
|          0 | Overall        |                4.9699% |  **25.1203%** |              97.4081% |       39 |
|         16 | Conditional    |                1.1096% |       0.0233% |               0.0233% |       42 |
|         16 | Overall        |                4.8929% |  **17.3044%** |              84.4414% |       40 |

For $k=16$ and no sampled losses, the same $1/18$ obstruction applies
to 17 wins and 47 ties. The conditional test needs 18 wins, while the
enlarged test needs six. In a null population of 16 wins and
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
and blocks every worse cell. Order matters. For $N=15,m=10,k=0,\alpha=1/20$,
adding $(4,1)$ alone gives size $1/33$ and adding $(5,2)$ alone gives
$47/1001$. Their union reaches $151/3003>1/20$ at $(5,5,5)$. Optimal
power requires a matching upper bound.

## How to rule out a smaller panel

A single cell $(a,b)$ can certify that no level test reaches the
power target. Consider two extreme rules.

- $C^+$ approves the cell and all its improvements, with cutoffs
  $\min(h+1,\max(a,h-b))$.
- $C^-$ rejects the cell and everything worse, approving all other
  cells. Its cutoffs are $\min(a+1,\max(0,h+1-b))$.

When must every admissible test reject $(a,b)$? There are two
[exact criteria](../formal/SameVerdict/Sign/Panels.lean).

- Under overall control, some null boundary population must have
  $P_{C^+}>\alpha$. Otherwise $C^+$ itself is a valid test accepting the cell.
- Under conditional control, $a$ wins must fail the row test at $h=a+b$.
  Otherwise the calibrated test accepts the cell.

In either case every admissible test $c$ has $P_c(V)\le P_{C^-}(V)$
on every alternative $V$. A single alternative can settle two questions.

1. **Can we rule out this panel size?** If $P_{C^-}(V)$ falls below
   the target, no admissible test can meet it. To certify a minimum,
   exhibit a feasible test and exclude each smaller size. The cell
   and the alternative may vary with the size.
2. **Can any test improve the minimum power?** If a valid test $c_\star$
   guarantees at least $P_{C^-}(V)$ on every alternative, then for every admissible
   $c$ and every alternative $H$,

   $$
   P_c(V)\le P_{C^-}(V)=P_{c_\star}(V)\le P_{c_\star}(H).
   $$

   This makes $(V,c_\star)$ a saddle point. The common value is the
   largest guaranteed power. A single cell need not give a sharp bound
   in every design.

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

With ties allowed, the binary calculation still gives a ceiling.
For $1\le q\le m$, a net-win rule with no-tie cutoff $q$ has exactly
[two possible leads](../formal/SameVerdict/Sign/Unconditional.lean).
Indeed $\lceil(m+d)/2\rceil=q$ gives $d=2q-m-1$ or $d=2q-m$.

Put $a=q-1$ and $b=m-q$. The cell $(a,b)$ has one tie. On a population
with at most two ties, only three rows can occur. The two extreme
rules from the [cell argument](#how-to-rule-out-a-smaller-panel)
have the following win cutoffs on those rows.

| Rule                        | $h=m$ | $h=m-1$ | $h=m-2$ | Equivalent lead |
| --------------------------- | ----: | ------: | ------: | --------------: |
| $C^+$, forced by acceptance |   $q$ |   $q-1$ |   $q-1$ |        $2q-m-1$ |
| $C^-$, allowed by rejection |   $q$ |     $q$ |   $q-1$ |          $2q-m$ |

Write $P_d$ for the approval probability at lead $d=2q-m-1$.
For any two populations $U,V$ with at most two ties each,
[every monotone test](../formal/SameVerdict/Sign/Unconditional.lean) satisfies

$$
P_c(U)<P_d(U)\quad\Longrightarrow\quad P_c(V)\le P_{d+1}(V).
$$

Indeed, approving the cell would give at least $P_d(U)$. Rejecting it
bounds approval by $P_{d+1}(V)$ on every such $V$.

The [general criterion](../formal/SameVerdict/Sign/Unconditional.lean)
depends on which rows can occur. For any cell $(a,b)$ put $s=a+b$.
If

$$
[\max(0,m-Z),\min(m,W+L)]\subseteq [s-1,s+1],
$$

then $C^+$ and $C^-$ agree with leads $a-b$ and $a-b+1$ on every
possible draw. Substituting the three rows in the cutoff formulas
proves this directly. Even with many ties, the condition can hold
when sampling nearly the whole population. Outside these rows the
identities can fail.

Use the null $(255,2,255)$ at $k=0$ or $(263,2,247)$ at $k=16$ and the
alternative $(287,2,223)$. The last column is a power ceiling whenever
the test must reject the cell. All comparisons use exact counts.

| $k$ | $m$ | $q$ | No-tie ceiling | Null approval, $C^+$ | Alternative approval, $C^-$ |
| --: | --: | --: | -------------: | -------------------: | --------------------------: |
|   0 | 228 | 124 |       80.2755% |            4.971962% |                    79.0430% |
|   0 | 230 | 125 |       80.8714% |            4.986846% |                    79.6606% |
|   0 | 232 | 126 |       81.4566% |        **5.000626%** |                **80.2680%** |
|  16 | 299 | 164 |       80.1502% |            5.137489% |                    78.9242% |
|  16 | 301 | 165 |       80.8074% |            5.171883% |                    79.6079% |
|  16 | 303 | 166 |       81.4545% |            5.205368% |                **80.2818%** |

**Zero margin.** Below 232, only 228 and 230 pass the binary check.
At 228, a lead of 19 controls overall size and attains the no-tie
ceiling at $(288,0,224)$. Under conditional control, consider panels
with one tie drawn from $(255,2,255)$. Accepting the one-tie cell
gives a minimum conditional false approval rate of 5.4331% at 228 and
5.4480% at 230. Rejecting it puts both below 80% power.

At 232, approving 125 wins, one tie and 106 losses raises the minimum
overall false approval rate at $(255,2,255)$ to **5.000626%**.
Rounding to two decimals hides the violation. A lead of 20 rejects
that cell and attains the resulting power ceiling.

**Margin 16.** Below 303, only 299 and 301 pass the binary check.
At both sizes accepting the cell violates overall size and rejecting
it misses the power target. At 303 a lead of 29 attains the ceiling.

The [benchmark](../benchmarks/power.py) checks each proposed rule on
the full null and alternative boundaries. The three leads attain their
respective ceilings, so [the saddle-point argument](#how-to-rule-out-a-smaller-panel)
applies even when competitors need only control overall size.

At each margin the smallest feasible overall design attains the no-tie
cutoff floor. Nested draws from the same null urn show that this floor
cannot decrease with $m$. The [hard deadline comparison](../formal/SameVerdict/Sign/Unconditional.lean)
therefore extends to all monotone overall level tests meeting the target.

## Which budget buys timely approval?

Let $A$ denote approval and $R$ the completion round.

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
