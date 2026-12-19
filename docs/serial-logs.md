# What can a serial log tell us about batching?

[Scheduling](scheduling.md) · [Exact counts](benchmarks.md) · [Experiments](experiments.md) · [Capacity](capacity.md)

A log says that the [64-vote sign test](sign-test.md#dispatch-from-a-partial-panel)
approved on vote 60. At unit prices, unlimited capacity and no extra
spending, fixed review takes 35 rounds. Adaptive review can take
**anywhere from 4 to 23**. The log certifies at least 12 rounds saved
without telling us the original order.

Why a range? Consider two orders of the [seven-vote majority](../README.md#try-it).
Both approve on vote six.

| Vote order | First four | Adaptive batches | Rounds |
| ---------- | ---------- | ---------------- | -----: |
| `++--++-`  | 2–2        | 4 + 2            |      2 |
| `+++--+-`  | 3–1        | 4 + 1 + 1        |      3 |

The first split permits two more votes at once. In the second, a
single win could decide. Logging only the final stop loses that distinction.

| What survives in the log?                                                      | What can we recover?                                                                          |
| ------------------------------------------------------------------------------ | --------------------------------------------------------------------------------------------- |
| [Serial stop $T$](#when-only-the-stop-is-known)                                | Bounds on completion by each round                                                            |
| [Stop and verdict $V$](#two-checkpoints-per-verdict)                           | Sharp bounds by verdict, including approval by a deadline                                     |
| [A mixture of these records](#which-completion-curves-are-possible)            | A test for a proposed distribution of round counts                                            |
| [Also the tie count through $T$](#why-there-are-no-gaps)                       | A fixed prefix histogram and, under either ordering condition, an interval of possible rounds |
| [The same entry under exchangeability](#when-the-log-determines-a-probability) | Conditional probabilities of rounds and purchases                                             |

Fix a [vote cutoff](sign-test.md#how-two-gaps-determine-the-next-request),
panel size $m$, public order, prices, positive round capacities and
allowance. A constant rule needs no purchases. Otherwise put $n=m+1$
and $d=\min(c_m,n-c_m)>0$.

**Compatibility** keeps the recorded fields and the rule fixed.
It allows unrecorded answers and even the final tally to change.
When we refer to probabilities from logs, take the recorded distribution
as given. No assumption on order is needed until we ask for a
[conditional law](#when-the-log-determines-a-probability).

## When only the stop is known

Let $H(s)=\Pr(T\le s)$ and $R$ be the greedy round count. Given a
path $b(t)$ of earliest possible stops, use the [last safe endpoint](scheduling.md#the-last-safe-endpoint)
to advance from $x_0=0$ by

$$
x_{r+1}=\min\{x_r+k_{r+1},F_e(b(x_r))\}.
$$

Hold the endpoint at $m$ once reached. Write $s_r,u_r$ for the
endpoints of the following two paths on $0\le t<m$.

$$
B_-(t)=\max(d,t+1),\qquad
B_+(t)=\min\left(t+d,\left\lfloor\frac{n+t}{2}\right\rfloor\right).
$$

Then

$$
\boxed{H(s_r)\le\Pr(R\le r)\le H(u_r).}
$$

The lower checkpoints $s_r$ are exactly the fixed schedule. For
**any symmetric decision**, the [pivotal word](scheduling.md#one-word-makes-every-checkpoint-tight)
can be changed at any $s\ge d$ to stop there while following those
checkpoints through the last request. See [`Decision.hard_at_stop`](../formal/SameVerdict/Frontier.lean).
The upper checkpoints use the two-quota structure below.

For $m=64$ and $c_{64}=39$, unit prices, no allowance and unlimited
capacity, $u_r$ visits $26,45,55,60,62,63,64$. Even if every serial
review used all 64 votes, every adaptive review could take **seven**
rounds or every one could take **39**.

### Which paths can a vote cutoff follow?

Fix $T=s$. Name the initial quota for the recorded verdict $q$ and the
other one $p$. Thus $q=c_m$ for approval, $q=n-c_m$ for retention
and $p=n-q$. Each answer consumes one unit of one quota. A tie in
position $j$ among ties consumes approval credit if
$c_{m-j+1}-c_{m-j}=1$, and retention credit otherwise.
The deciding quota reaches zero at $s$, so $q\le s$.

Write $b_t=b(x,t)$ for $0\le t\le s$. A path can end at $s$ with the
recorded verdict **if and only if** $b_0=d$, $b_s=s$ and

$$
\begin{gathered}
t<b_t,\quad b_{t+1}-b_t\in\{0,1\},\quad 2b_t\le n+t
\quad(0\le t<s),\\
q\le p\quad\text{or}\quad 2b_j=n+j\ \text{ for some } j<s.
\end{gathered}
$$

Indeed, the remaining quotas are $b_t-t$ and $n-b_t$ in increasing
order. They sum to $n-t$. Their minimum stays put or falls by one.
If the larger side ultimately decides, the quotas must meet.

Conversely, spend from the smaller quota when $b$ stays flat and
from the larger when $b$ rises. At equality the next step must be
flat by the ceiling. Choose the deciding side as the smaller one
from a meeting onward, or from the start if $q\le p$. Spend each
unit with a win or a loss. This [realizes the entire path](../formal/SameVerdict/Rounds/Paths.lean)
without ties. Thus $B_-$ and $B_+$, clipped at $s$, are attainable
extremes when the verdict is unknown. The upper path even preserves
the verdict. If $q>p$ it meets the ceiling at $j=q-p$.

For timing we can run an unclipped path once for all stops. Clipping
its values at $s$ clips each endpoint at $s$. If the base exceeds
$s$, the first $s$ units are affordable either way. Otherwise the
price bound is unchanged. This [argument](../formal/SameVerdict/Rounds/Checkpoints.lean)
preserves the stopping round. Charge the full last request when
computing the bill.

## From one entry to every possible round count

The easiest way to delay a verdict with $q\le p$ is to follow $B_-$.
For $q>p$ this may miss the required meeting. Fix its height
$a=b_j$, so $j=2a-n$ and the two quotas there both equal $w=n-a$.
The staircase gives $q\le a\le s$. Use

$$
\begin{aligned}
I_s &=
\begin{cases}
\{q\} & q\le p,\\
\{q,q+1,\ldots,s\} & q>p,
\end{cases}
\qquad w_a=\min(d,n-a),\\[2pt]
A_{a,w}(t)&=\max\{d,t+1,\min(a,t+w)\}.
\end{aligned}
$$

**One construction gives all slow witnesses.** For $a\in I_s$, clip
$A_{a,w_a}$ at $s$. This is the least path reaching height $a$ by
$t=a-w_a$. Before then it needs $b_t\ge t+w_a$ to climb fast enough.
Afterwards it must stay at least $a$. The floor $\max(d,t+1)$ always
applies while open. The resulting path has unit steps and meets the
ceiling constraint since $a+w_a\le n$. It reduces to $B_-$ when
$a=q=d$. This is also the [capacity construction](capacity.md#why-a-missing-slot-matters).

Every path with the recorded verdict dominates one of these paths
and lies below the fast path. By the [timing order](scheduling.md#when-is-one-review-faster-on-every-schedule)
the same witnesses work across **all** schedules. For example, to
test whether several schedules can all miss their respective deadlines
on the same order, check those deadlines on each single candidate.
This works for any event preserved by increasing the round counts.
See [`Cutoff.delay_iff`](../formal/SameVerdict/Rounds/Serial.lean).

### Two checkpoints per verdict

Run each $A_{a,w_a}$ to horizon $m$ once and write $x_r(a)$ for its
endpoint. A pivot $a$ can delay only stops $s\ge a$. Its first
possible miss is at $\max\{a,x_r(a)+1\}$. Thus, for verdict $v$, set

$$
g_r^v=\min_{a\in I_m}\max\{a-1,x_r(a)\},\qquad
H_v(t)=\Pr(V=v,T\le t).
$$

The [guaranteed checkpoint](../formal/SameVerdict/Rounds/Serial.lean)
and the fastest checkpoint give the sharp bounds

$$
\boxed{H_v(g_r^v)\le\Pr(V=v,R\le r)\le H_v(u_r).}
$$

For approval this sharpens the [fixed-schedule lower bound](power.md#a-fixed-test).
For a given schedule, place each entry's mass on a slowest compatible
word or on the fastest one. Either choice attains the corresponding
bound for **all deadlines at once**. The area between a completion
curve and the fixed curve gives mean rounds saved. The [study](experiments.md)
uses these bounds without assuming the hidden orders are uniform.

A fastest word works for every schedule. A **single slowest word**
exists across schedules [exactly when](../formal/SameVerdict/Rounds/Serial.lean)

$$
q\le p\qquad\text{or}\qquad s=q\qquad\text{or}\qquad s=m.
$$

The first two cases have only one pivot. At $s=m$, $B_-$ itself
meets the ceiling at $m-1$. Otherwise each slow path meets the ceiling
only at its own pivot. A path below all of them cannot meet it at all.
For $m=9,q=7,s=8$ the two pivots take five and four rounds with
capacity two and no allowance. With unlimited capacity and one extra
vote they take two and three. Maximizing each separately would combine
incompatible orders.

### Why the slow end has two terms

At unit prices, zero allowance and unlimited capacity write $h=n-s$.
Fixed review takes $s-d+1$ rounds. The [exact adaptive range](../formal/SameVerdict/Rounds/Quotas.lean) is

$$
\boxed{
\min\{r:u_r\ge s\}\ \le R\le\
\max\left\{\left\lceil\frac{q}{h}\right\rceil,
\left\lceil\frac{q}{p}\right\rceil+p-h\right\}.
}
$$

For $q>p$, put $w=n-a\in[h,p]$. The first request buys $p$ votes.
The path then advances by $w$ up to $a$, shortening the last such
step if needed. Beyond $a$ it advances by one. The total is

$$
1+\left\lceil\frac{a-p}{w}\right\rceil+s-a
=\left\lceil\frac{q}{w}\right\rceil+w-h.
$$

The real function $q/w+w-h$ is convex. Taking ceilings preserves
its maximum at an endpoint. For $q\le p$ the only slow path takes
$p-h+1$ rounds, the second term. It dominates the first since
$q\le p\le h(p-h+1)$.

On a 64-vote panel with $c_{64}=39$ and $T=60$, fixed review takes
35 rounds. For approval, $(q,p,h)=(39,26,5)$. The [fast path](#when-only-the-stop-is-known)
first reaches 60 at round 4. The two candidate upper bounds are
$\lceil39/5\rceil=8$ and $\lceil39/26\rceil+26-5=23$. For retention the
quotas swap and the upper bound rises to 35. The verdict field alone
changes the guaranteed saving from zero to 12 rounds.

With extra spending the endpoint shortcut can fail. For
$m=21,q=15,s=18,e=1$, the four pivots in order take $3,4,3,3$ rounds.

### Why there are no gaps

**For any symmetric decision**, fix the multiset of answers through
the first decisive position $s$. Keep any suffix after $s$. If
marginal prices or round capacities are nondecreasing, the possible
round counts fill an integer interval. In particular, a fixed capacity
allows arbitrary prices. The [proof](../formal/SameVerdict/Rounds/Interpolation.lean)
needs no distribution on answers.

Fix the final answer. Every permutation of the first $s-1$ answers
keeps that prefix open and the next answer decisive. Adjacent swaps
connect all those permutations. To change the final answer, bring
another eligible answer next to it and exchange the two. Both choices
leave the preceding prefix open. This connects all admissible orders.

A swap can change the multiset of at most **one** prefix, at position
$k$. On an open prefix, permuting the answers preserves the earliest
possible stop because the same deciding extension works. Thus the
two paths $b,f$ agree except possibly at $k$. Let $x_i,y_i$ be their
endpoints after $i$ rounds, clipped at $s$.

- **Ordered prices.** A lead of one position cannot grow. If
  $y_i\le x_i+1$, then $f(y_i)\le b(x_i)+1$. Indeed, the paths agree
  at $x_i$ or at $x_i+1$ and have unit steps. Shifting an affordable
  block one place earlier cannot raise its price. Both the price and
  capacity limits therefore give $y_{i+1}\le x_{i+1}+1$.
- **Ordered capacities.** A lead of one round cannot grow. Suppose
  $y_i\le x_{i+1}$. If $x_{i+1}=k$, the runs have agreed up to this
  point. Otherwise $f(y_i)\le f(x_{i+1})=b(x_{i+1})$. The later
  order has at least as many slots, so $y_{i+1}\le x_{i+2}$.

In either case the slower run needs at most one more round. Along
the chain of swaps the count cannot skip an integer.

For a vote cutoff, even when we know only the **stop and verdict**,
the fastest and slowest witnesses can both use just wins and losses.
They have the same stopped histogram, so the argument fills the
whole range. If we also know the number of ties through the stop,
[the histogram is fixed](#what-cancels) and the interval may shrink.

Both order conditions can fail. To reach two wins in four votes,
take prices $(1,1,2,1)$, allowance one and capacities $(1,3,1,1)$.
Conditional on approval at four, a first win gives endpoints
$1,2,3,4$ and a first miss gives $1,4$. Three rounds are impossible.
The two bounds still hold.

## Which completion curves are possible?

The band in the [offline report](experiments.md#explore-the-results)
gives the sharp range at each round. A proposed curve can lie inside
the band yet be impossible. The same records must account for every
point on the curve.

Keep the stop and verdict. Write $G(r)$ for a proposed cumulative
distribution on rounds $1,\ldots,m$.

- For an equally weighted log propose one slot per record and match
  each record to a distinct slot. Several slots can name the same round.
- With probability weights, a record may split its mass across
  compatible orders. The weights can be arbitrary real numbers.

Under either no-gap condition the [same criterion](../formal/SameVerdict/Counting/Replay.lean)
answers both questions. For all $0\le a<b\le m$, require

$$
\boxed{G(b)-G(a)\ \ge\ \sum_v
  \bigl[H_v(g_b^v)-H_v(u_a)\bigr]_+.}
$$

The left side is the proposed mass in rounds $a+1,\ldots,b$. A record
is confined to that interval precisely when $u_a<T\le g_b^V$. The
positive part counts this mass for each verdict. For a mixture,
compute the right side within each design and take the weighted average.

For any set of rounds the proposed mass must cover every record
confined to it. Split the set at each missing round. Each confined
record belongs to one piece, so the interval inequalities cover
every set. In a finite log the union of the choices of any collection
of records now contains at least that many slots. [Hall's theorem](references.md#what-can-be-reconstructed-from-a-log)
gives the matching. The weighted case follows from the distance formula
below.

**One verdict.** Within one design and verdict the two deadline bounds
alone suffice. Subtract the upper bound at $a$ from the lower one at
$b$ and use monotonicity of $G$. This also works separately for each
verdict if the proposed curves retain it.

**Mixed verdicts.** Require six wins in eight votes at unit prices,
zero allowance and unlimited capacity. Retention at six permits rounds
2 through 4. Approval at seven forces round 3. With one record of each
kind, assigning one completion to round 2 and one to round 4 passes
every deadline bound but leaves no slot in round 3.

Apply the same test to **rounds saved** by transforming each record.
If fixed review takes $F$ rounds and adaptive review takes $l$ through
$h$, the possible savings are $[F-h,F-l]$, including zero when $F=h$.
The [report](experiments.md#explore-the-results) shows bounds at each
saving threshold.

### How far is a proposed law from the log?

Require nine wins in 15 votes at unit prices, zero allowance and
unlimited capacity. Two equally likely approvals stop at votes 9 and 14.
Fixed review finishes in rounds **3 and 8**. The adaptive choices
are **2** and **4 through 7**. At any one deadline the completion
probabilities differ by at most half. Yet the two laws have **disjoint
support**. No compatible adaptive review finishes in either fixed round.

Let record $i$ have probability $p_i$ and nonempty set of possible outcomes
$X_i$. Use one column for every outcome, including those with target
mass zero. Write $Q$ for the target law, $P$ for a compatible law and
$C(B)=\sum_{i:X_i\subseteq B}p_i$ for the mass forced into a set $B$.
For any finite outcome space, even with gaps,

$$
\boxed{
\min_P d_{\rm TV}(P,Q)=\max_B \{C(B)-Q(B)\}.
}
$$

The example takes $B=\{2,4,5,6,7\}$. The distance is one. It measures
the least probability mass that must change columns in the aggregate
histogram. A [paired saving](#how-early-can-we-certify-a-saving)
instead compares the two times on the same input.

**One fit works at every threshold.** A single $P$ attains
the following minimum for every real $c$.

$$
\min_P\sum_j[P_j-Q_j-c]_+
=\max_B\{C(B)-Q(B)-c|B|\}.
$$

At $c=0$ the positive excess is total variation because the two laws
have equal mass. For any $B$, summing residuals over $B$ gives the
lower bound since $P(B)\ge C(B)$.

For equality choose an allocation minimizing $\sum_j(P_j-Q_j)^2$.
The feasible matrices form a nonempty compact set. Each record sends
mass only to choices of least residual $P_j-Q_j$. Otherwise
moving a small amount to a lower residual reduces the sum of squares.
Consequently every record sending mass into $B=\{j:P_j-Q_j>c\}$
has all its choices in $B$. Thus $P(B)=C(B)$, giving equality for every $c$.
See [the finite proof](../formal/SameVerdict/Counting/Allocation.lean)
and [the connection to majorization](references.md#what-can-be-reconstructed-from-a-log).

**Computing the distance.** For interval choices let
$\Delta(a,b)=C([a,b])-Q([a,b])$ on inclusive integer intervals.
Let $D_b$ be the largest deficit of any set of rounds before $b$.
A maximizing set for $D_{b+1}$ either omits $b$ or ends with a run
$[a,b]$. Runs separated by a missing round have additive deficits.
Merging adjacent runs can only increase their combined deficit. Thus

$$
D_0=0,\qquad
D_{b+1}=\max\left\{D_b,\ \max_{0\le a\le b}\bigl(D_a+\Delta(a,b)\bigr)\right\}.
$$

The increments $D_{b+1}-D_b$ tell us where to add mass to cover
every interval. They are nonnegative and sum to at least $\Delta(a,b)$
on $[a,b]$. Whenever an increment is positive, some interval ending
there is tight. Hence any other feasible additions must have prefix
sums at least $D_b$ by induction.

[One compatible law](../formal/SameVerdict/Counting/Intervals.lean)
attains these positive excesses at every round. Indeed, use the enlarged
target masses as upper bounds on each column. All interval constraints
hold. The positive excess of the resulting law cannot be smaller at
even one column, since that would violate a tight interval. This choice
optimizes every time prefix. It can differ from the least-squares fit,
which optimizes every residual threshold. The [counter](../benchmarks/deadlines.py)
uses quadratic time and linear working space in the number of rounds.

Use index zero for a decision made before any purchase.

```python
from fractions import Fraction

from benchmarks.deadlines import minimum_distance

half = Fraction(1, 2)
choices = {(2, 2): half, (4, 7): half}
fixed = [Fraction()] * 9
fixed[3] = fixed[8] = half
assert minimum_distance(choices, fixed) == 1
```

## When the log determines a probability

The bounds above allow arbitrary orders compatible with the log.
Fixing the tally can narrow them. In a six-vote census testing
wins against losses, approval at six with four ties forces two wins
and gives exactly three rounds at zero allowance. Without ties,
`--++++` also approves at six and takes four.

Now suppose the panel law is **exchangeable** after fixing the public
design. Uniform ordered sampling without replacement suffices. The
population counts may be unknown. Record $E=(T,V,Z_T)$, with ties
counted through the first decisive answer even when the proposed
batch would [buy beyond it](references.md#what-can-be-reconstructed-from-a-log).

### What cancels

At a positive stop $s$ the deciding quota is hit exactly. Its opponent
has $h=n-s$ units left. Thus $E=(s,v,z)$ fixes all three counts
through the stop, with $a$ wins, $z$ ties and $b$ losses.

$$
a=c_{m-z}-h\,\mathbf{1}\{v=\mathrm{retain}\},\qquad b=s-z-a.
$$

Permuting this prefix while keeping the suffix fixed preserves
probability. Keep only permutations whose **first** decision is at
$s$. Given $s$, the first $s-1$ answers determine every batch endpoint.
The [last endpoint](../formal/SameVerdict/Rounds/Serial.lean) is chosen
before seeing answer $s$.

Let $K_E(r,j)$ count the compatible vote prefixes taking $r$ rounds
and buying $j$ units, including the entire final request. Conditional on
an entry of positive probability, the joint law and bill are

$$
\boxed{\Pr(R=r,J=j\mid E)=\frac{K_E(r,j)}{\sum_{i,k}K_E(i,k)},
\qquad \mathrm{bill}=P(J).}
$$

For a uniform draw from $(W,Z,L)$ each prefix has
$(W)_a(Z)_z(L)_b(N-s)!$ extensions to a full permutation of the
$N$ IDs. Here $(n)_i$ denotes a falling factorial. This common
factor cancels. [Lean](../formal/SameVerdict/Counting/Replay.lean)
proves the identity for any nonnegative integer weight on $(R,J)$.

Average the conditional laws within each design using the frequencies
of the entries. Finite logs estimate those frequencies. Selection by
order or censoring slow reviews can bias the mixture. No formula
recovers the particular order that occurred.

### A larger allowance can lower the bill

For binary four-of-seven majority conditional on approval at six,
the sixth answer is a win. Three of the first five votes are wins. Six of the
ten possible placements split the first four evenly.

| Extra votes allowed | Batches          | Votes bought |
| ------------------- | ---------------- | -----------: |
| 0                   | $4+2$ or $4+1+1$ |            6 |
| 1                   | $5+2$            |            7 |
| 2                   | $6$              |            6 |

```python
from fractions import Fraction

from benchmarks.counting import purchases_given_stop
from sameverdict import Rule, Schedule

rule = Rule.threshold(7, 4)
assert purchases_given_stop(rule, 6, True, 0) == {
    (2, 6): Fraction(3, 5),
    (3, 6): Fraction(2, 5),
}
schedule = Schedule((1,) * 7, extra=1)
assert purchases_given_stop(rule, 6, True, 0, schedule=schedule) == {(2, 7): 1}
```

The [counter](../benchmarks/counting.py) advances within a paid
batch to the next possible decision without charging another round.
Python uses a fixed capacity. The counting identity also holds for
varying capacities.

### Computing the entry probabilities

For a feasible positive stop in a uniform ordered sample, count the $u$
eligible final votes. Removing one must reopen the decision. Include
all $a$ wins for approval or all $b$ losses for retention. If $z>0$,
include all $z$ ties when $c_{m-z+1}-c_{m-z}$ is one for approval or
zero for retention. Any order of the other
$s-1$ votes then stays open, since an earlier decision would persist.

$$
\Pr(E=(s,v,z))=
\frac{\binom{W}{a}\binom{Z}{z}\binom{L}{b}}{\binom{N}{s}}\frac{u}{s}.
$$

To sample even a rare entry directly, choose uniformly among the $u$
eligible copies and shuffle the remainder of the prefix. Every allowed
labelled ordering has probability $1/(u(s-1)!)$. Reuse the **same**
prefix to compare costs across policies on paired draws.

Every compatible prefix has positive conditional probability.
Under either [no-gap condition](#why-there-are-no-gaps) its support
in rounds is therefore [an entire interval](../formal/SameVerdict/Rounds/Serial.lean).

### When can we omit a field?

Within a recorded event, group all qualifying prefixes of fixed length
$s$ by histogram. A conditional distribution is the same for **every**
population of size $N\ge m$ on which the event can occur **exactly when**
the uniform distributions of the quantity of interest agree across all
nonempty groups.

Sufficiency follows by mixing. Conversely, let $p$ be the common
probability of one outcome. For histogram $h=(a,z,b)$, let $A_h$
count qualifying prefixes with that outcome and $B_h$ all qualifying
prefixes. For every population,

$$
\sum_h (W)_a(Z)_z(L)_b (A_h-pB_h)=0.
$$

Use population $(a,z,b+N-s)$ to isolate $h$. Its weight is positive.
Every other term with positive weight has fewer wins plus ties.
Induction gives $A_h=pB_h$ for each group. This [finite proof](../formal/SameVerdict/Counting/Replay.lean)
of [completeness](references.md#what-can-be-reconstructed-from-a-log)
extends to any finite alphabet by padding with a single letter.
A restricted set of populations can admit a coarser record.

- **Threshold on wins.** Ties and losses are both misses. Once $T,V$
  fix the binary histogram, each binary prefix has the same number
  of refinements at any given tie count. The tie field can be dropped.
- **Conditional sign test.** At $N=128,m=8$ and level 5%, the cutoffs
  $(c_5,c_6,c_7,c_8)$ are $(5,6,7,7)$. Five wins with three ties and
  six wins with two ties both approve at eight in every order. Greedy
  saves a round precisely when both initial votes are wins. The two
  probabilities are $10/28$ and $15/28$. The field matters.

If the stop itself is missing, extend each qualifying first-stop
prefix to a common depth, at most $m$, by **all** continuations.
No such prefix extends another. Apply the same criterion to the new
histograms, so short and long records receive the correct weights.

## How early can we certify a saving?

Return to unit prices, no extra purchases and unlimited capacity.
Now let the decision be **any nonconstant symmetric rule** on all words
of length $m$. Write $d$ for its minimum certificate size and
$b(x,t)$ for the [earliest compatible stop](scheduling.md#the-last-safe-endpoint).
The greedy endpoints satisfy $g_0=0$, $g_1=d$ and $g_{i+1}=b(x,g_i)$.
By the [staircase property](scheduling.md#one-number-determines-the-hard-deadline)
batch widths never increase. Each unit beyond the first in a follow-up
batch saves one round. Thus

$$
S=F-R=\sum_{i=1}^{R-1}(g_{i+1}-g_i-1),
\qquad S>0\ \Longleftrightarrow\ b(x,d)>d+1.
$$

For a vote cutoff, count the first $d$ answers $(a,z,b)$. Let $g$ be
the smaller remaining quota. Under a uniform draw,

$$
\Pr(S>0)=
\frac{\displaystyle\sum_{a+z+b=d,\ g>1}
  \binom{W}{a}\binom{Z}{z}\binom{L}{b}}{\binom{N}{d}}.
$$

No simulation or further batches are needed. More generally, for
integer $k\ge0$ the **first $\min(m,d+2k)$ answers** determine whether
$S>k$.
Before the first request certifying this, at most $k$ rounds have
been saved. Every preceding follow-up request must have width at least
two, since a singleton rules out all future savings. Those requests
therefore consumed at most $2k$ answers in total. The next width is
known before buying its answers. See [the prefix proof](../formal/SameVerdict/Rounds/Saving.lean).

The prefix length is sharp in general. Take majority with $d=2k+4$
and $m=2d-1$. Give two panels the common prefix of $d-2$ wins followed
by $2k+1$ losses. End one with `-+-+` and the other with `+--+`.
Both approve on the last answer with identical tallies. After the first
batch and $k$ two-vote batches, their remaining quotas are $(2,2)$ and
$(1,3)$. They save $k+1$ and $k$ rounds respectively. Their answers agreed
through position $d+2k-1$.
