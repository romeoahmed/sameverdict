# Deadlines for a shuffled panel

[Scheduling](theory.md) · [Exact benchmark](protocol.md) · [Asymptotic analysis](rounds.md) · [Lean](../formal/README.md)

With 1,023 binary votes, equal prices, unlimited capacity and zero
allowance, a majority can take **512** adaptive rounds. Under a uniform
shuffle, **17** rounds cover at least 99% of orders for every tally.
The largest mean is **11.60** rounds, rounded. Both statistics come
from one tally, 512 against 511. We explain why that tally suffices
and how to bound the same quantities on much larger panels.

Use greedy batches with a fixed allowance above the serial bill.
The first three results allow nondecreasing prices and any calendar
of positive capacities fixed in advance. Prices belong to positions.
The numerical bounds at the end use unit prices and unlimited capacity.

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
round’s capacity. The [next endpoint](theory.md#the-last-safe-endpoint)
therefore satisfies the same comparison. Take $t=G_r(x)$ for the
[lemma](../formal/SameVerdict/Rounds/Insertion.lean).

## The exact worst binary tallies

Consider a nonconstant binary decision requiring $q$ wins out of $m$.
Equivalently it retains on $m+1-q$ losses. This also describes the
no-tie panels of any [monotone cutoff table](sign-test.md#how-two-gaps-determine-the-next-order)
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
word fits. In a late completion, the observed prefix ends before the
$a$-th mark. After insertion it still embeds in a prefix before that
mark. The opposite quota is unreachable, so the insertion lemma applies.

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

## A finite bound with ties or other alphabets

For a nonconstant symmetric rule, consider the multisets of $m-1$
answers that still leave the decision open. Shuffle such a multiset
uniformly and append one last answer. The final answer cannot change
the round count. The largest miss probability among these experiments
bounds the miss probability on **every** uniformly ordered full multiset.

Indeed condition on $T$ and the multiset of the first $T-1$ answers.
Their order is uniform. Any permutation preserves the open prefix
at $T-1$ and the deciding prefix at $T$. An earlier decision would
have persisted. The [pivotal path](theory.md#one-word-makes-every-checkpoint-tight)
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

The **seven** is the smallest integer correction that works
for all $m,e$. At $m=1023,e=0$, a 512–511 split misses round $L+6=16$
with probability above 1.09%. We make no sharpness claim for the mean.

| Votes at $e=0$ | Mean bound | 99th percentile bound | [Hard limit](theory.md#from-a-single-word-to-a-worst-case-guarantee) |
| -------------: | ---------: | --------------------: | -------------------------------------------------------------------: |
|          1,023 |    $<12.5$ |                    17 |                                                                  512 |
|      1,000,001 |    $<22.5$ |                    27 |                                                              500,001 |

Always take the smaller of the probabilistic bound and the hard limit
$\lceil(m+1)/(2E)\rceil$. If $E=m$, one round suffices.

The proof has two parts. While many votes remain, simultaneous control
of a few deterministic suffix lengths is enough. Once the suffix is
short, we can afford to count its orders. We join the bounds without
assuming the two stages are independent.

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
nondecreasing in length. Both decrease weakly with $e$. A nonempty
step removes at least $E$ positions or finishes. Consequently

$$
f_e(u)\le\lceil u/E\rceil,\qquad f_e(u+sE)\le f_e(u)+s
$$

whenever the longer suffix fits. The [Lean reduction](../formal/SameVerdict/Rounds/Suffix.lean)
proves these comparisons and the equality with the actual round count.

### Control a random length using deterministic ones

Fix $1\le j\le L$ and write $x=m/2^j$. We will use $x\le1024E$.
Define a deterministic suffix length

$$
H=\min\left(\left\lfloor m/2\right\rfloor,
 \left[\left\lfloor(\sqrt x+B_j)^2\right\rfloor-e\right]_+\right),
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
$X(u)-1$ are at most $u/2$. The [two-sided sampling bound](rounds.md#one-deviation-bound-for-all-checkpoints)
gives, for $\lambda>0$,

$$
\Pr\{F(u)>u/2+\sqrt{\lambda u/2}\}\le2\exp(-\lambda).
$$

Suppose $\sqrt{F^{i-1}(m)}\le a$ for a deterministic $a$. Monotonicity
bounds the next length by $F(\min(m,\lfloor a^2\rfloor))$. Outside a
set of probability at most $2\exp(-\lambda)$ the new square root is at
most $a/\sqrt2+\sqrt\lambda/2$, as squaring shows. This implication
holds on the original sample space. Conditioning on success so far
could change the law of the suffix.

Take $\lambda=9+t+j-i$ at step $i=2,\ldots,j$. The union bound costs
at most $4\exp(-9-t)<2^{-t}/2000$. The deterministic center halves in
length at every step. Its square-root error $A_i(t)$ satisfies

$$
A_1(t)=0,\qquad A_i(t)=A_{i-1}(t+1)/\sqrt2+\sqrt{9+t}/2.
$$

The first two nonzero errors satisfy $A_i(t)^2\le9+3t$ by direct
substitution and $(a+b)^2\le2(a^2+b^2)$. For every step,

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
Rounding down proves (1). See [`Panel.unread_tail`](../formal/SameVerdict/Rounds/Envelope.lean).

### Transfer a suffix bound to the whole run

We have $R\le j+f_e(U)$. On $U\le H+35tE$ this is at most
$j+f_e(H)+35t$. Thus, for every $r\ge0$,

$$
\begin{aligned}
\Pr(R>j+r)&\le 1/2000+\Pr(f_e(H)>r),\\
\mathbb E R&\le j+r+\mathbb E[(f_e(H)-r)_+]+35/1000.
\end{aligned} \tag{2}
$$

For the mean, charge 35 rounds per crossed layer in (1) and sum
$\sum_{t\ge0}2^{-t}/2000=1/1000$. Both suffix terms in (2) use the
**unconditional** law of the last $H$ positions.

Compare this law with independent fair bits. For a suffix of length $u$
with $y$ marks, the likelihood ratio is

$$
2^u\frac{\binom{m-u}{(m+1)/2-y}}{\binom m{(m+1)/2}}
\le \frac{p(m-u)}{p(m)}
\le \sqrt{\frac{w(m)}{w(m-u)}},\qquad
p(n)=2^{-n}\binom n{\lfloor n/2\rfloor},\quad w(n)=4\lceil n/2\rceil+1.
$$

The first bound replaces the prefix count by the largest binomial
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

The [counter](../benchmarks/tails.py) can stop expanding a branch early.
For an upper bound it charges every word there the maximum score allowed
by $f_e(u)\le\lceil u/E\rceil$. For a lower bound it charges zero.
These deterministic bounds remain valid regardless of which branches
are shortened. The same recursion started at $(1023,512)$, divided by
$\binom{1023}{512}$, gives the lower bound for round 16.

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

Running `uv run --locked python -W error -m benchmarks.tails` gives upper bounds
below 0.920% for $\sqrt Q P$ and below 2.395 for $a+\sqrt Q D$.
Equation (2) yields a miss probability below $0.0093+0.0005<0.01$
and a mean below $L+2.45+0.035<L+2.5$.

[`Cutoff.majority_bounds`](../formal/SameVerdict/Rounds/Majority.lean)
proves the two bounds for any $L\ge0$ with $m\le2^L E$, assuming the
[27 pairs of integer inequalities](../formal/SameVerdict/Rounds/Certificates.lean)
in the five rows. Lean covers the [parameter split](../formal/SameVerdict/Rounds/Dyadic.lean),
the [recurrence](../formal/SameVerdict/Rounds/Suffix.lean) and the
reduction of a proposed bound to a single tally (`majority_score_iff`).
Python checks the inequalities and the separate counterexample to
$L+6$, including the bounds used to shorten the recursion.
