# How many slots should we reserve?

[Scheduling](scheduling.md) · [Serial logs](serial-logs.md) · [Offline report](experiments.md#explore-the-results) · [Lean proofs](../formal/SameVerdict/Rounds/Calendar.lean)

A slot is room for one unit in a particular round. We reserve slots
before the review and decide how many to use after each reply. Unused
slots add nothing to the label bill.

A review has $m$ units in a fixed order. Let $d>0$ be the shortest
prefix that can force a verdict and put $M=m+1-d$. With **zero extra
budget**, the slowest review takes $M$ rounds at unlimited capacity.
Write $k_r$ for the slots in round $r$, starting at one.

Take the [64-vote test](sign-test.md#dispatch-from-a-partial-panel)
with $d=26$. The slowest finish is round 39. Protecting **round 30 alone**
requires 78 slots. Keeping every earlier finish as well requires 128.

| Goal                                           | Through round 6 | Through round 30 |
| ---------------------------------------------- | --------------: | ---------------: |
| Keep every finish time up to this round        |        80 slots |        128 slots |
| Keep the same reviews on time at this deadline |        80 slots |         78 slots |
| Finish every review                            |      Impossible |       Impossible |

These are minimum **reservations** summed over rounds. No review buys
more than 64 votes. Different inputs can need the largest batches in
different rounds. In a paired-score review each slot holds both scores.
In the [interactive report](experiments.md#explore-the-results), choose
an Arena panel with minimum 26 and protect round 30 to inspect the
reservations in this example.

## What the guarantees cover

Compare greedy with and without the capacity limit on the **same word**.
Write $R_k$ and $R$ for their round counts. The calendar is fixed in
advance, each round has positive capacity, and each additional unit
has positive cost. Prices may vary. A constant decision needs no orders.

At an open prefix of length $t$, let $b(t)$ be the
[earliest compatible serial stop](scheduling.md#the-last-safe-endpoint).
The unlimited buyer goes to $b(t)$. The limited buyer goes to
$\min(b(t),t+k_r)$. Both stay put once decided. Since $b$ is
nondecreasing, the limited buyer can never get ahead. In particular,
$R_k\ge R$.

The guarantees cover **all possible words**, including orders and
tallies absent from the study. For a known population they can be conservative.
For example, unrestricted four-of-seven majority on an all-win
population finishes in one round. A positive allowance or a free next unit can permit
a purchase past $b(t)$. For instance, with one extra vote allowed,
unlimited four-of-seven majority buys five at once. A first capacity
of four delays an input deciding at five. See
[the general endpoint](scheduling.md#the-last-safe-endpoint).

## Keep every finish time

For a [vote cutoff](sign-test.md#how-two-gaps-determine-the-next-request),
the largest unrestricted request in round $r$ is

$$
P_r=\min\!\left(d,\left\lfloor\frac{M}{r}\right\rfloor\right).
$$

We have $R_k=R$ on all inputs exactly when $k_r\ge P_r$ in every
round. To keep all finishes through $H$, impose
these inequalities only for $r\le H$. A zero peak means that the
unrestricted buyer has already finished on every input.

**Upper bound.** Write $g_r$ for the unrestricted endpoint after round
$r$, with $g_0=0$. The first width is $d$. Suppose round $r\ge2$ buys
$w>0$. All previous widths were at least $w$ by the
[staircase property](scheduling.md#one-number-determines-the-hard-deadline).
Both remaining quotas are at least $w$. Hence

$$
m+1\ge g_{r-1}+2w\ge d+(r-2)w+2w=d+rw.
$$

Covering every peak therefore reproduces the unrestricted trace.

**Necessity.** For any symmetric decision, a calendar must accommodate
every unrestricted request if it is to preserve all finish times.
Suppose it cannot serve a request. Keep the answers up to its start
and choose a completion that first decides at its endpoint. The
unrestricted buyer finishes in that round. The limited buyer starts
no farther ahead and cannot reach that endpoint. This proves the
[general criterion](../formal/SameVerdict/Rounds/Calendar.lean).
For cutoffs the construction below attains each positive peak. Taking
$H=r$ gives $K_r(r)=P_r$ since $(r-1)(P_r-1)\le M-r$.

## Keep one deadline

Suppose earlier finishes may slip. We only require

$$
R\le H\quad\Longleftrightarrow\quad R_k\le H
$$

on each word. For a vote cutoff and $1\le H\le M$, the least
capacities are

$$
\boxed{
K_1(H)=d,\qquad
K_r(H)=\min\!\left(P_r,\ 1+\left\lfloor\frac{M-H}{r-1}\right\rfloor\right)
\quad(2\le r\le H).
}
$$

There is no restriction after $H$ beyond positive capacity. For
$m=64,d=26$, the first six peaks are $26,19,13,9,7,6$.
Protecting round 30 alone reduces them to $26,10,5,4,3,2$.

### Why these slots suffice

Follow both buyers up to the first clipped request, say in round $r$.
If none occurs through $H$, both agree at the deadline. Otherwise
$r\ge2$ and the requested width is at least $k_r+1$. The peak bound
then forces $k_r\ge 1+\lfloor(M-H)/(r-1)\rfloor$. After the clipped
purchase the limited buyer has read at least

$$
d+(r-2)(k_r+1)+k_r
=d+(r-1)k_r+r-2
\ge m-(H-r)
$$

units. The inequality uses $(r-1)k_r\ge M-H+1$. Even one unit per
remaining round suffices. In particular a calendar satisfying these
bounds cannot turn an on-time review into a late one.

### Why a missing slot matters

Fix a round $r\le H$ and set $w=K_r(H)$. Construct a word with
unrestricted widths

$$
d,\quad\underbrace{w,\ldots,w}_{r-1},\quad
\underbrace{1,\ldots,1}_{H-r}.
$$

Put $u=d+(r-1)w$ and $s=u+H-r$. The two width bounds give
$u+w\le m+1$ and $s\le m$. Use the [least path](serial-logs.md#from-one-entry-to-every-possible-round-count)
reaching $u$ by $u-w$, clipped at $s$,

$$
b(t)=\min\{s,A_{u,w}(t)\},\qquad
A_{u,w}(t)=\max\{d,t+1,\min(u,t+w)\}.
$$

The [same construction](../formal/SameVerdict/Rounds/Paths.lean)
handles both the slot requirement and the slowest orders in a serial
log. Here $w\le d$ and $u+w\le m+1$ keep it below the quota ceiling,
so wins and losses suffice.

The unrestricted buyer reaches $u$ in round $r$ and finishes in $H$.
If $k_r<w$, the limited buyer reaches at most $u-1$ in round $r$.
Since $b(t)\le\max(u,t+1)$, it remains at least one answer short at
the deadline, even with unlimited capacity in every other round.

### Combining deadlines

Suppose several deadlines up to $M$ matter. In each round $r$, use
the slots for the **next protected deadline** at or after $r$.
Indeed, protecting all the deadlines requires the maximum of their
individual bounds. For fixed $r$, $K_r(H)$ never increases with
$H\ge r$. The next deadline therefore sets that maximum.

In the example, protecting rounds 6 and 30 together costs **108 slots**.
Keep the first six peaks (80 slots), then follow the round-30 plan
from round 7 onward (28 more). Protecting every round recovers the
peak plan because $K_r(r)=P_r$.

## Finish every review

For **any symmetric decision**, let $j=\max(0,H-(m-d))$. The exact
hard deadline condition is

$$
\boxed{\quad R_k\le H\text{ on all words}\quad\Longleftrightarrow\quad
\sum_{r=1}^{j} k_r\ge d.\quad}
$$

Before reaching $d$, every unit up to $d$ is safe. With enough early
capacity the buyer can reach $d$ by round $j$, then buy at least one
unit per remaining round until done. Conversely, a
[tight word](scheduling.md#one-word-makes-every-checkpoint-tight) needs all
$m$ units and has $b(t)=\max(d,t+1)$ before its stop. Falling short of
$d$ at round $j$ leaves too little time, by the same argument as above.

For $H<M$ this goal is impossible. At $H=M$ it only requires a first
batch of $d$. For $H>M$ every unrestricted review is already on time,
so preserving this deadline also reduces to the cumulative condition.
For example, a 40-round guarantee in the 64-vote example needs 26
slots **across the first two rounds**. They can be split in different ways.

The [Lean proof](../formal/SameVerdict/Rounds/Calendar.lean) indexes
capacities from zero. See `Cutoff.no_delay_iff`, `Cutoff.by_deadline_iff`
and `Decision.zero_deadline_iff`.

## When round capacity varies

An allowance changes the hard deadline. Assume unit prices, a
nonconstant symmetric decision and a total allowance $e$. Cross out
the first $d-1$ slots of the calendar. In each round count at most
$e+1$ surviving slots. The deadline is feasible exactly when this
count reaches $m-d+1$.

Write $K_i=\sum_{j=1}^{i}k_j$ for the slots available through round
$i$. After crossing out the first $d-1$ slots, let $L_i$ count those
left in round $i$ and $C_r$ the usable total through round $r$.

$$
L_i=[k_i-[d-1-K_{i-1}]_+]_+,\qquad
C_r=\sum_{i=1}^r\min(e+1,L_i).
$$

Put $a=d-1$. The [checkpoint recurrence](scheduling.md#from-a-single-word-to-a-worst-case-guarantee)
becomes

$$
t_i=\min\{m,t_{i-1}+k_i,\max(a,t_{i-1})+e+1\}.
$$

Until reaching $a$, no slot is lost to the spending cap. In round
$i$ exactly $[a-K_{i-1}]_+$ more positions are needed to reach $a$.
Any slots left can advance at most $e+1$ positions beyond the later
of $a$ and $t_{i-1}$. Induction gives

$$
[a-t_r]_+=[a-K_r]_+,\qquad [t_r-a]_+=\min(m-a,C_r).
$$

Thus $t_r=m$ exactly when $C_r\ge m-a$. At $e=0$, only the number of
rounds with $L_i>0$ matters, which recovers the cumulative condition
above.

### Price the calendar in one pass after sorting

When $K_r<m$, capacity alone rules out the deadline. Otherwise sort
the **surviving** widths $L_{(1)}\le\cdots\le L_{(r)}$ and put
$A_j=\sum_{i=1}^j L_{(i)}$, with $A_0=0$. For $r>0$,

$$
\boxed{e_{\min}=\max_{0\le j<r}
\left\lceil\frac{M-A_j}{r-j}\right\rceil-1,\qquad M=m+1-d.}
$$

Indeed $C_r$ is the minimum of $A_j+(r-j)(e+1)$ over $0\le j\le r$.
Every split upper-bounds the capped sum. Splitting just after the
last width at most $e+1$ attains equality. The term $j=r$ merely asks
for $A_r\ge M$, already guaranteed by $K_r\ge m$. Solving the remaining
inequalities gives the price. Sort only after removing the first
$d-1$ slots in calendar order.
[`Decision.calendar_price_iff`](../formal/SameVerdict/Rounds/Calendar.lean)
proves the equivalent inequalities $M\le A_j+(r-j)(e+1)$, including
the capacity check at $j=r$.

For $m=6,d=3$, capacities $(4,2)$ leave $(2,2)$, so $e=1$ suffices.
Reversing them leaves $(0,4)$. The split $j=1$ forces $e\ge3$,
and $e=3$ works.

### When capacity can move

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
These three bounds give exactly the right side. If a first request already
decides, the larger first request also decides. Otherwise later requests
preserve the comparison by monotonicity. Repeated [adjacent exchanges](../formal/SameVerdict/Schedule.lean)
give the claim.

Prices matter. With prices $(1,2,1)$, an OR and $e=1$, the first request
can buy only one item. On all zeros, capacities $(1,2)$ finish in two
rounds while $(2,1)$ miss that deadline.

For arbitrary positive prices, the checkpoints increase weakly with $e$.
At $e=P(m)-P(d)$ only capacity can prevent a finish, exactly when
$\sum_{i=1}^r k_i<m$ for a nonconstant rule.
[`Decision.extraFor_eq`](../formal/SameVerdict/Price.lean) identifies
the least sufficient allowance with the maximum path price.
The [Python scheduler](../src/sameverdict/schedule.py)
uses constant capacity and binary search. It raises an error if capacity
makes the deadline impossible.
