# Deadlines for a shuffled panel

[Scheduling](scheduling.md) · [Exact benchmark](benchmarks.md) · [Rounds and spending](rates.md) · [Lean](../formal/README.md)

A majority of 1,023 binary votes can take **512 rounds** at unit prices,
unlimited capacity and zero extra spending. Under a uniform shuffle,
**17 rounds** cover at least 99% of orders at every tally. The 512–511
split attains both the worst 99th percentile and the largest mean
(**11.60 rounds**).

For a nonconstant binary threshold, check just [one tally on each side
of the cutoff](#the-exact-worst-binary-tallies). For large odd majorities
we can [price a deadline](#pricing-seven-rounds) or [bound the round count](#finite-bounds-for-every-odd-majority)
without enumerating orders.

We use greedy batching with a fixed allowance above the serial bill.
The insertion and tally arguments allow nondecreasing prices by position
and any positive capacities fixed in advance. Numerical examples use
unit prices and unlimited capacity.

## A missed deadline survives insertion

For a symmetric verdict on all length-$m$ words, write $T(x)$ for the
serial stop and $G_i(x)$ for the greedy endpoint after $i$ rounds.
An open prefix is one from which more than one verdict is still possible.

**Insertion lemma.** Suppose the answers seen on $x$ after $r$ rounds
occur, in order, inside an open prefix of $y$. Then $G_r(y)<T(y)$.

More generally let an open prefix of $y$ of length $j$ contain the first
$t$ answers of $x$ in order, and put $d=j-t$. For $G_i(x)\le t$,

$$
G_i(y)\le G_i(x)+d.
$$

To see this, set $s=G_i(x)$. The first $s+d$ answers on $y$ contain the
first $s$ on $x$. If $a$ further observations could force a decision
on $x$, appending those same observations to the longer prefix still
forces it whenever they fit. Indeed the old certificate is present and
order does not affect the verdict. If they do not fit, the full panel
decides sooner. The earliest possible endpoint on $y$ at $s+d$
is thus at most the one on $x$ at $s$, plus $d$.

Induct from zero. An earlier endpoint on $y$ only lowers this budget
reference. Shifting a block left by $d$ cannot raise its cost or change the
round’s capacity. The [next endpoint](scheduling.md#the-last-safe-endpoint)
therefore satisfies the same comparison. Take $t=G_r(x)$ for the
[lemma](../formal/SameVerdict/Rounds/Insertion.lean).

## The exact worst binary tallies

Consider a nonconstant binary decision requiring $q$ wins out of $m$.
Equivalently it retains on $m+1-q$ losses. This also describes the
no-tie panels of any [monotone cutoff table](sign-test.md#how-two-gaps-determine-the-next-request)
with $q=c_m$. Let $p_r(w)$ be the probability of missing round $r$ on
a uniform ordering of $w$ wins and $m-w$ losses. Then

$$
\boxed{p_r(0)\le\cdots\le p_r(q-1),\qquad
       p_r(q)\ge\cdots\ge p_r(m).}
$$

For each deadline take the larger of the two middle probabilities.
For odd majority they coincide by symmetry. One distribution therefore
gives the worst quantiles and, by summing tails, the worst mean.
More generally, a nondecreasing cost of the number of rounds has its
largest mean on one of these two tallies. To see this, write the cost as
its value at zero plus the sum of its increments over missed deadlines.
Every increment is nonnegative. See [`Cutoff.binary_score`](../formal/SameVerdict/Rounds/Binary.lean).

**Proof.** Mark the sign that decides the verdict. Its quota is $a=q$
for wins and $a=m+1-q$ for losses. Score a partial word by one if it has
a completion missing round $r$, zero otherwise. Appending a symbol can
only lower this score. Once the partial word contains $a$ marks,
inserting an unmarked sign anywhere cannot lower it, provided the new
word fits. In a completion that misses the deadline, the observed
prefix ends before the $a$-th mark. After insertion it still embeds
in a prefix before that mark. The opposite quota is unreachable, so the insertion lemma applies.

Write $F(p,b)$ for the mean score over uniform words with $p\ge a$
marks and $b$ other signs. Inserting one other sign at a uniform slot
produces a uniform longer word. Each output has $b+1$ possible
deletions. Thus $F(p,b)\le F(p,b+1)$. Also

$$
F(p+1,b)\le F(p,b).
$$

Induct on $b$ by deleting the last sign. If it is marked the remaining
word has mean $F(p,b)$. Otherwise the mean is
$F(p+1,b-1)\le F(p,b-1)\le F(p,b)$. Deletion cannot lower the score,
and at $b=0$ only the first case occurs. Combining both inequalities
at total length $m$ proves the claim.
[`Words.binary_mean_le`](../formal/SameVerdict/Counting/Binary.lean)
clears the denominators. [`Cutoff.binary_tail` and `lateCount_law`](../formal/SameVerdict/Rounds/Binary.lean)
apply the comparison to the dispatcher and to permutations of real IDs.

The comparison is distributional. With a two-of-seven threshold and
zero allowance, `LLLLLWW` takes four rounds and `WLLLLWW` takes five.
Turning a loss into a win can slow a particular order.

### Pricing seven rounds

For an odd majority with unit prices and unlimited capacity, the
[deadline tests](rates.md#pricing-a-deadline) bound the minimum allowance
for 99% coverage. On **1,000,001 votes** the minimum for seven rounds
lies between **3,309 and 4,386**. Here $\rho=1/2$, $A=0$ and

$$
Y_r(e)^2=\frac{m+2e}{2^r},\qquad Z=2z,\qquad
\Delta_+(z)^2=\frac{(1+\sqrt2)^2(z+1+\sqrt2)}2,\qquad
\Delta_-(z+1)^2=4\Delta_+(z+1)^2.
$$

The [integer search](../benchmarks/tails.py) uses $\sqrt2<99/70$
in both errors. For nonnegative inputs, $\sqrt x>\sqrt y+\sqrt d$
holds precisely when $g=x-y-d>0$ and $g^2>4yd$. Both comparisons use
rational arithmetic. By the inverse formulas each test changes truth
value at most once as the allowance grows. The search ends at the
[hard price](scheduling.md#from-a-single-word-to-a-worst-case-guarantee)
$\lfloor(m-1)/(2r)\rfloor$.

At $e=3308$, the test with $z=1.17$ rules out 99% coverage on the
critical tally. At $e=4386$, $z=5.76$ certifies it on every tally.
[`Cutoff.budget_bracket`](../formal/SameVerdict/Rounds/Budget.lean)
proves the two implications. [Python](../benchmarks/tails.py) checks
the numerical premises. It bounds $\exp(x)$ from below for $x>0$ by a
finite Taylor sum, giving an upper bound on
$2/[(1-1/\exp(1))\exp(z)]$ using only fractions.
The same calculation gives a [range of allowances](rates.md#planning-a-deadline)
for which almost every critical order takes exactly seven rounds.

## A finite bound with ties or other alphabets

For a nonconstant symmetric rule, consider the multisets of $m-1$
answers that still leave the decision open. Shuffle such a multiset
uniformly and append one last answer. The final answer cannot change
the round count. The largest miss probability among these experiments
bounds the miss probability on **every** uniformly ordered full multiset.

Indeed condition on $T$ and the multiset of the first $T-1$ answers.
Their order is uniform. Any permutation preserves the open prefix
at $T-1$ and the deciding prefix at $T$. An earlier decision would
have persisted. The [pivotal path](scheduling.md#one-word-makes-every-checkpoint-tight)
extends this open multiset to an open one of size $m-1$. Shuffle all
$m-1$ positions, retaining the induced order on the original items.
Every missed deadline on the shorter open history survives in the
longer one. Average over the conditioning. [`Decision.longest_open`](../formal/SameVerdict/Rounds/OpenPrefix.lean)
proves the comparison by counting permutations.

For ternary cutoffs there are at most $m$ open multisets to consider.
With $z$ ties, the other counts must be $c_{m-z}-1$ wins and
$m-z-c_{m-z}$ losses, since both gaps must equal one. Discard negative
counts. This bound need not be attained by a uniformly shuffled full
panel. The exact binary comparison can fail with ties. For example,
use cutoffs $(1,2,2,2,3,4,5,6)$ with six ties and zero allowance.
Replacing the only loss by a win leaves the verdict at retention and
raises the four-round completion probability from $5/7$ to $1$. The
tally closer to approval is faster.

## Finite bounds for every odd majority

Let $R$ be the number of adaptive rounds on a uniformly shuffled binary
majority of odd size $m$. Assume unit prices, unlimited capacity and
$0\le e<m$. Put $E=e+1$ and $L=\lceil\log_2(m/E)\rceil$. Then

$$
\boxed{\mathbb E R<L+2.5,\qquad \Pr(R>L+7)<0.01.}
$$

The correction of **seven rounds** is the smallest integer that works
for all $m,e$. At $m=1023,e=0$, a 512–511 split misses round $L+6=16$
with probability above 1.09%. We make no sharpness claim for the mean.

| Votes at $e=0$ | Mean bound | 99th percentile bound | [Hard limit](scheduling.md#from-a-single-word-to-a-worst-case-guarantee) |
| -------------: | ---------: | --------------------: | -----------------------------------------------------------------------: |
|          1,023 |    $<12.5$ |                    17 |                                                                      512 |
|      1,000,001 |    $<22.5$ |                    27 |                                                                  500,001 |

Always take the smaller of the probabilistic bound and the hard limit
$\lceil(m+1)/(2E)\rceil$. If $E=m$, one round suffices.

The [square-root contraction](rates.md#one-contraction-for-both-directions)
bounds the unread length after a chosen round $j$. Exact counts for
fair bits control the cost of a short suffix. A likelihood ratio
transfers those counts to the one-vote majority. Neither step assumes
independence between stages.

### What remains after a round?

By the binary comparison, mark the winning sign and take exactly
$(m+1)/2$ marks. Let $X(u)$ count marks among the last $u$ signs.
A prefix with $u$ unread signs needs $X(u)$ marks or $u+1-X(u)$
non-marks to decide. Its next unread length is

$$
F_e(u)=\left[\max\{u-X(u),X(u)-1\}-e\right]_+ .
$$

Continue iterating even after the last mark disappears. All subsequent
suffixes have zero marks. Thus with $F_e^r$ denoting iteration,

$$
f_e(u)=\min\{r:X(F_e^r(u))=0\},\qquad R=f_e(m).
$$

Both $X(u)$ and $u-X(u)$ are nondecreasing, so $F_e$ and $f_e$ are
nondecreasing in length. Both decrease weakly with $e$. While at least one mark
remains, a step removes at least $E$ positions or finishes. Consequently

$$
f_e(u)\le\lceil u/E\rceil,\qquad f_e(u+sE)\le f_e(u)+s
$$

whenever the longer suffix fits. The [Lean reduction](../formal/SameVerdict/Rounds/Suffix.lean)
proves these comparisons and the equality with the actual round count.

### Control a random length using deterministic ones

Fix $1\le j\le L$ and write $x=m/2^j$. We will use $x\le1024E$.
Define a deterministic suffix length

$$
H=\left[\min\left(\left\lfloor m/2\right\rfloor,
 \left\lfloor(\sqrt x+B_j)^2\right\rfloor\right)-e\right]_+,
\qquad
B_j=\begin{cases}
0&j=1,\\
3&j=2,3,\\
29/5&j\ge4.
\end{cases}
$$

For $U=F_e^j(m)$ and every integer $t\ge0$ we claim

$$
\Pr\{U>H+35tE\}\le 2^{-t}/2000. \tag{1}
$$

Start with $e=0$ and write $F=F_0$. The first step leaves exactly
$(m-1)/2$. At any **fixed** length $u$, the means of $u-X(u)$ and
$X(u)-1$ are at most $u/2$. The [two-sided sampling bound](rates.md#one-deviation-bound-for-all-checkpoints)
gives, for $\lambda>0$,

$$
\Pr\{F(u)>u/2+\sqrt{\lambda u/2}\}\le2\exp(-\lambda).
$$

When $\sqrt{F^{i-1}(m)}\le a$ for a deterministic $a$, monotonicity
bounds the next length by $F(\min(m,\lfloor a^2\rfloor))$. Squaring
shows that $a/\sqrt2+\sqrt\lambda/2$ bounds the next square root
except on a set of probability at most $2\exp(-\lambda)$. This is
the same [one-step estimate](../formal/SameVerdict/Rounds/Contraction.lean)
used for general cutoffs, with multiplier $1/\sqrt2$.

Take $\lambda=9+t+j-i$ at step $i=2,\ldots,j$. The total failure
probability is at most $\kappa\exp(-9-t)\le4\exp(-9-t)<2^{-t}/2000$,
with the [same geometric factor](rates.md#one-contraction-for-both-directions).
We keep the exact finite recursion to exploit the deterministic first step.
The center halves in length at each round, with square-root error

$$
A_1(t)=0,\qquad A_i(t)=A_{i-1}(t+1)/\sqrt2+\sqrt{9+t}/2.
$$

The first two nonzero errors satisfy $A_i(t)^2\le9+3t$ by direct
substitution and $(a+b)^2\le2(a^2+b^2)$. For every $i\ge2$,

$$
A_i(t)^2\le\tfrac7{10}A_{i-1}(t+1)^2+\tfrac78(9+t)
\le (29/5)^2+3t.
$$

For the first inequality, call the two summands in the recursion
$a$ and $b$. The difference between the two sides is $(2a-5b)^2/10$.
The second follows by induction. Hence
$A_j(t)^2\le B_j^2+3t$ and $A_j(t)\le B_j+t/2$, since $B_j\ge3$
when $j>1$. The resulting increase in length is at most

$$
(\sqrt x+A_j(t))^2-(\sqrt x+B_j)^2\le (3+\sqrt x)t\le35tE.
$$

Finally $F_e\le F$ gives $F_e^j(m)\le[F^j(m)-e]_+$ for $j\ge1$.
Since $F^j(m)\le(m-1)/2$, rounding down gives (1). See [`Panel.unread_tail`](../formal/SameVerdict/Rounds/Envelope.lean).

### Transfer a suffix bound to the whole run

We have $R\le j+f_e(U)$. On $U\le H+35tE$ this is at most
$j+f_e(H)+35t$. Thus, for every $r\ge0$,

$$
\begin{aligned}
\Pr(R>j+r)&\le 1/2000+\Pr(f_e(H)>r),\\
\mathbb E R&\le j+r+\mathbb E[(f_e(H)-r)_+]+35/1000.
\end{aligned} \tag{2}
$$

For the tail take $t=0$ and use the union bound. For the mean,
charge 35 rounds per crossed layer in (1) and sum
$\sum_{t\ge0}2^{-t}/2000=1/1000$. Both suffix terms in (2) use the
**unconditional** law of the last $H$ positions.

Compare this law with independent fair bits. Write
$p(n)=2^{-n}\binom n{\lfloor n/2\rfloor}$ for their largest binomial
mass and $w(n)=4\lceil n/2\rceil+1$. A **particular** suffix of
length $u$ with $y$ marks has $\binom{m-u}{(m+1)/2-y}$ compatible
prefixes. Its likelihood ratio to the fair-bit probability $2^{-u}$
satisfies

$$
2^u\frac{\binom{m-u}{(m+1)/2-y}}{\binom m{(m+1)/2}}
\le \frac{p(m-u)}{p(m)}
\le \sqrt{\frac{w(m)}{w(m-u)}}.
$$

The first bound replaces that count by the largest binomial
coefficient. For the second, $w(n)p(n)^2$ increases weakly. Odd to
even gives equality. From $2k$ to $2k+1$, the mass ratio is
$(2k+1)/(2k+2)$ and the cleared difference is exactly

$$
(4k+5)(2k+1)^2-(4k+1)(2k+2)^2=1.
$$

This [Wallis ratio calculation](references.md#sampling-and-concentration)
works for either central tally of any length. The ratio bounds the
expectation of **every nonnegative suffix score**. Its square is at most
2 for $2u\le m$. See [`Words.central_suffix`](../formal/SameVerdict/Counting/Suffix.lean).

### One recursion for both scores

Under fair bits, use $\phi(n)=\mathbf 1\{n>r\}$ for a miss or
$\phi(n)=(n-r)_+$ for the mean excess. Let $C_\phi(u,y)$ sum
$\phi(f_e(u))$ over length-$u$ words with $y$ marks. For $y=0$
the sum is $\phi(0)$. Otherwise set
$d=\min(u,\min(y,u+1-y)+e)$. Splitting off the first $d$ bits gives

$$
C_\phi(u,y)=\sum_{z=\max(0,y-d)}^{\min(y,u-d)}
  \binom d{y-z} C_{\phi(\,\cdot+1)}(u-d,z).
$$

For each shorter suffix, the binomial coefficient counts compatible
prefixes. The average over fair bits is $2^{-u}\sum_y C_\phi(u,y)$.
At $r=0$, the excess on each nonempty path is one plus the excess
on the shorter suffix. This avoids summing many individual tails.

### Checking many tallies with one multiplication

Let $y(x)$ count the marks in a binary word $x$. For a nonnegative
integer score $g$ on length-$u$ words, encode the totals by tally as

$$
A_g(B)=\sum_x g(x)B^{y(x)},\qquad B=2^s.
$$

Choose $s$ so that $B-1>u\,2^u$. All scores used at this length lie
between zero and $u$, so their entire sum fits below $B-1$. No digit
can carry. Divide by $B^y$ using integer division and reduce modulo $B$
to read the total at tally $y$. Reducing the whole integer modulo $B-1$
gives the sum over all tallies, since $B\equiv1\pmod{B-1}$.

Prepending $d$ free bits multiplies the encoding by $(1+B)^d$.
The digit at $y$ is precisely the binomial convolution above.
The actual prefix length depends on $y$. To reuse a product, group
tallies whose unread lengths lie in $[v_0,v_1]$. On the **same word**,
the suffix round count is nondecreasing in suffix length. Evaluating
the remaining score at $v_1$ therefore gives an upper bound throughout
the group, and $v_0$ gives a lower bound. Keep just the group's digits.
At the outermost tallies one may instead charge $u$ for excess or one
for a miss, or zero for a lower bound.

[`Words.Packed`](../formal/SameVerdict/Counting/Packed.lean) proves the
digit identities. The [planner](../formal/SameVerdict/Rounds/Table.lean)
groups tallies and reuses shorter rows. [`Words.Query.step`](../formal/SameVerdict/Rounds/Bands.lean)
checks the direction of each bound at both ends of the group.
The digit at $(u,y)=(1023,512)$ divided by $\binom{1023}{512}$ gives
the lower bound on missing round 16.

### Finite checks

Write $b=L-j$. For a row of the table let $V$ bound $H$ and $Q$
bound $w(m)/w(m-H)$. For fair bits of length $V$, let $P$ be the
miss probability after $b+7$ rounds and $D$ the expected excess above
$b+a$ rounds. Use $a=1$ for $E=1$ and $a=2$ otherwise. We check

$$
Q P^2 \le (93/10000)^2,\qquad Q D^2 \le (49/20-a)^2.
$$

The comparisons use integers. Read the table's $Q$ at the actual
length $H$, then increase the fair suffix length to $V$ and decrease
the allowance to the listed value. [Monotonicity](../formal/SameVerdict/Rounds/Suffix.lean)
justifies both replacements.

| Case              |     $V$ |                   $b$ | Allowance in the check |   $Q$ |
| ----------------- | ------: | --------------------: | ---------------------: | ----: |
| $E=1,\ j=1$       |   $2^b$ |         $3,\ldots,10$ |                      0 |     2 |
| $E=1,\ j=2,3$     |    1225 |                    10 |                      0 | $3/2$ |
| $E=1,\ j\ge4$     |    1428 |                    10 |                      0 | $9/8$ |
| $2\le E<64,\ b=k$ |     292 |          $1,\ldots,6$ | $\lfloor64/2^b\rfloor$ |     2 |
| $2\le E<64,\ b<k$ | $2^b E$ | $3\le b,\ 2^b E\le64$ |                  $E-1$ |     2 |

### Why these five rows cover every size

Use the least integer $L\ge0$ with $m\le2^L E$. At $L=0$ the whole
panel fits in one round. For $L>0$ we choose $j$ first. Whenever $j=1$,
$H\le m/2\le2^b E$. For $b\le2$ this gives $f_e(H)\le2^b\le b+2$
without any calculation on fair bits.

**$E=1$.** Set $j=\max(1,L-10)$. When $j=1$ the first row suffices.
Otherwise $b=10$ and $512<x\le1024$. The length bounds follow by
substituting $\sqrt x\le32$. To control the ratio use

$$
H\le(\sqrt x+B_j)^2\le\tfrac65 x+6B_j^2,\qquad
2n+1\le w(n)\le2n+3.
$$

The second inequality for $H$ is $(\sqrt x-5B_j)^2\ge0$.

- At $j=2,3$, $m>2048$ and $H\le3m/10+54$. Hence $3H+2\le m$,
  which gives $w(m)/w(m-H)\le3/2$.
- At $j\ge4$, $m>8192$ and $H\le3m/40+202$. Hence $9H+8\le m$,
  which gives $w(m)/w(m-H)\le9/8$.

**$2\le E<64$.** Let $k$ be the first integer with $2^k E>64$.
Then $1\le k\le6$ and $2^k E\le128$. Set $j=\max(1,L-k)$.
If $b=k$, then $e\ge\lfloor64/2^b\rfloor$ and
$x\le128$, so $H\le\lfloor(\sqrt{128}+5.8)^2\rfloor=292$.
If $b<k$, then $j=1$ and $2^b E\le64$.

**$E\ge64$.** Use $j=L$. Since $x\le E$ and
$(\sqrt E+5.8)^2<3E$, subtracting $e=E-1$ gives $H\le2E$.
Two rounds suffice on the suffix.

[`Words.majorityTable`](../formal/SameVerdict/Rounds/Table.lean) proves
all 27 pairs of inequalities. With the [parameter split](../formal/SameVerdict/Rounds/Dyadic.lean),
(2) gives a miss probability at most $0.0093+0.0005<0.01$ and a mean
at most $L+2.45+0.035<L+2.5$. [`Cutoff.majority_bounds` and
`Cutoff.majority_offset_iff`](../formal/SameVerdict/Rounds/Majority.lean)
give the bounds and the sharp integer correction for the deadline.

For an independent calculation run `uv run --locked python -W error -m benchmarks.tails`.
The [Python counter](../benchmarks/tails.py) uses the exact unread length
on each expanded row and bounds the scores of pruned branches. It gives
$\sqrt Q P<0.920\%$ and $a+\sqrt Q D<2.395$ before the first-stage error.
