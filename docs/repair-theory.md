# Finite-population repair: guarantees and limits

The target is a fixed, initially unlabeled Deployment batch. This note proves
the certificate in [the frozen protocol](repair-protocol.md), its equivalent
one-tail implementation, and the ordering of two classical comparators. The
arguments use elementary finite-population sampling; academic priority is not
claimed. [Results](repair-results/README.md) concern these exact boundaries.

## Target and observations

Condition on the batch, its fixed classifier errors, and acceptance sets of equal
size $q>0$. Freeze their $r$ outgoing/incoming pairs before querying labels.
For pair $j$, define

$$
Z_j=e_{o_j}-e_{i_j}\in\{-1,0,1\},\qquad
D=\sum_{j=1}^r Z_j,\qquad T=\sum_{j=1}^r Z_j^2.
$$

Shared accepted observations cancel, so $R_0-R_1=D/q$. A positive $D$ means the
whole replacement strictly improves batch risk. It says nothing about an unseen
batch. Queried labels never replace the frozen classifier's predicted labels.

Draw $m$ whole pairs uniformly without replacement. Let $A,B$ count sampled
positive/negative differences and $H=A+B$. If the population has $K$ positive
and $T-K$ negative pairs, then conditional on any attainable $H=h$,

$$
A\mid H=h\sim\operatorname{Hypergeom}(T,K,h),\qquad
h\le T\le r-m+h.
$$

Here $\operatorname{Hypergeom}(N,K,n)$ counts successes in $n$ draws from $N$
items with $K$ successes. Under the null $D\le0$, $K\le\lfloor T/2\rfloor$.
Thus, for observed $a>b$, define

$$
p_{\rm exact}(a,b;m,r)
=\max_{t\in\{h,\ldots,r-m+h\}}
P\{\operatorname{Hypergeom}(t,\lfloor t/2\rfloor,h)\ge a\}.
$$

Return one for $a\le b$, including no observed discordance. Monotonicity in $K$
and inclusion of the true $T$ make this at least the ordinary upper-tail p-value
under every null. Consequently

$$
P_{D\le0}(p_{\rm exact}\le\alpha\mid H=h)\le\alpha.
$$

Averaging over $H$ gives unconditional validity. At a census, the sole feasible
population has no uncertainty: the convention returns zero for strict improvement
and one otherwise. A zero-size replacement is never an improvement.

This conditional argument concerns the number of discordant pairs, rather than
separate outgoing and incoming error-rate estimates. Here _discordant_ means
that exactly one member of a pair is misclassified; concordant pairs have $Z_j=0$.

Paired proportions and sign-based inference are classical, including
[McNemar's 1947 work](https://doi.org/10.1007/BF02295996) and earlier
[finite-population sign inference](https://www.tandfonline.com/doi/full/10.1080/03610920500498915).
These citations establish relevant prior work; the conditional finite-batch
argument above is written out rather than attributed to an unread theorem.

## One-tail evaluation of the supremum

For $a>b$, set $U=r-m+h$ and $t_*=2\lfloor U/2\rfloor$. Then

$$
p_{\rm exact}=\begin{cases}
P\{\operatorname{Hypergeom}(t_*,t_*/2,h)\ge a\},&t_*\ge h,\\
0,&t_*<h.
\end{cases}
$$

**Odd totals.** A population with $t=2k+1$ has $k$ successes and $k+1$ failures.
It is a balanced $2k$ population plus one failure. Couple samples by assigning
random priorities to all items. Adding the failure can only replace one of the
original first $h$ items, so its upper tail cannot exceed the preceding even
total's tail when $2k\ge h$. If $t=h$ is odd, the sample is a census and its
upper tail is zero for $a>h/2$.

**Even totals.** Write $f_k(j)=P\{\operatorname{Hypergeom}(2k,k,h)=j\}$ for
$2k\ge h$. On the common support of $f_k$ and $f_{k+1}$,

$$
\frac{f_{k+1}(j)}{f_k(j)}
=\frac{(k+1)^2(2k+2-h)(2k+1-h)}
{(k+1-j)(k+1-h+j)(2k+2)(2k+1)}.
$$

The only $j$-dependent denominator is
$(k+1-h/2)^2-(j-h/2)^2$. Therefore the ratio is nondecreasing with distance
from $h/2$. Both distributions are symmetric about $h/2$, their supports expand
only at the extremes, and both have unit total mass. The signed mass difference
can consequently change from negative to positive at most once as distance
increases. Its outer-tail sums are nonnegative. By symmetry, the one-sided upper
tail at every integer $a>h/2$ is nondecreasing in $k$.

All feasible totals are therefore dominated by the largest feasible even one.
If none exists, $U=h$ is an odd census. This proves the formula, including the
support boundary. It replaces $r-m+1$ tail evaluations and their temporary
array by one call to SciPy's survival function. This is exact algebraic reduction,
not an approximation or a claim that the numerical tail routine has constant
runtime. The former supremum is retained as an independent combinatorial test.

## Classical comparators and repeated looks

As $k\to\infty$ at fixed $h$, the balanced hypergeometric law converges to
$\operatorname{Binomial}(h,1/2)$. The monotonicity proof therefore yields, for
$a>b$,

$$
p_{\rm exact}\le p_{\rm binomial}
:=P\{\operatorname{Binomial}(h,1/2)\ge a\}
\le p_{\rm conditional}
:=\exp\{-h\,\mathrm{KL}(a/h\Vert1/2)\}.
$$

Here $\mathrm{KL}(x\Vert1/2)=x\log(2x)+(1-x)\log(2(1-x))$, with $0\log0=0$.
The last inequality is the optimized exponential Markov bound. Independently,
[Hoeffding (1963), Theorem 4](https://www.cs.rpi.edu/academics/courses/spring06/random/hoefding.pdf)
bounds the without-replacement exponential moment by its independent-sampling
counterpart. Both comparators return one when $a\le b$. They receive the same
exact census override in the simulations.

The binomial comparator isolates finite-population information; the KL comparison
also includes tail-bound looseness. Conditioning on discordance is already common
to all three. Finite-population concentration itself is established work; see
[Bardenet and Maillard (2015)](https://arxiv.org/abs/1309.4029),
[Greene and Wellner (2017)](https://doi.org/10.3150/15-BEJ800), and
[George (2024 preprint)](https://arxiv.org/abs/2405.06722).
The last record is discussed only as related tail-bound work, not as support for
this particular endpoint identity.

For deterministic looks $m_1,\ldots,m_L$ and allocated levels
$\alpha_1,\ldots,\alpha_L$, a union bound limits false adoption by
$\sum_\ell\alpha_\ell$. Independence between looks is unnecessary. Allocate
again over multiple coverage settings. This is a finite menu, not an anytime-valid
process. Refit proposals, adapt matching to purchased labels, or choose between
algorithms after examining their audits, and this stated guarantee no longer
applies without a new analysis.

With identical looks, thresholds, and census overrides, exact certification
occurs no later than binomial certification, which occurs no later than KL
certification, on every sampled history. Savings $W_i$ relative to either
comparator lie in $[0,2r_i]$. This is weak dominance against these bounds, not
against every valid test or the other implemented comparators.

## Conditional label costs and matching

Conditional on fixed fitted batches, independent audit repetitions permit a
Hoeffding Monte Carlo interval for mean label savings. With $N$ repetitions,
possibly from different fixed batches, its two-sided 95% radius is

$$
\epsilon=\sqrt{\frac{\log(2/0.05)}{2N^2}
\sum_{i=1}^N(2r_i)^2}.
$$

This follows from the bounded-independent-variable Hoeffding inequality and
allows nonidentical ranges. Clip the lower endpoint to zero. The expectation is
only over independently drawn audit orders conditional on all fitted data;
overlapping data splits do not turn it into an interval for dataset generalization.
It is a marginal interval for each reported setting, without simultaneous
coverage across all settings. Deterministic seeded simulations approximate these
randomizations in the usual pseudorandom Monte Carlo sense.

For $r>1$ and $1\le m\le r$, the usual unbiased estimator of total gain is
$\widehat D=(r/m)\sum_{j\in S}Z_j$. Under uniform sampling,

$$
\operatorname{Var}(\widehat D)
=\frac{r^2}{m}\left(1-\frac mr\right)
\frac{T-D^2/r}{r-1}.
$$

This follows by expanding the variance using inclusion probabilities
$m/r$ and $m(m-1)/(r(r-1))$, or from the simple-random-sampling variance formula.
Pairing preserves $D$ and both marginal error totals. It changes $T$, so it
changes this variance. The smallest possible discordance for known binary
labels is $|D|$, attained by matching as many errors with errors as possible.
That oracle matching is unavailable before querying labels.

For independent Bernoulli errors with fixed probabilities $p_{o_j},p_{i_j}$,
expected discordance is
$\sum_j(p_{o_j}+p_{i_j}-2p_{o_j}p_{i_j})$. Its first two sums do not depend on
the matching. The rearrangement inequality maximizes the product sum when
both probability sequences have the same sorted order. This proves an oracle
expected-discordance result. It does not prove that estimated-score matching
lowers realized discordance, or that any lower variance strictly raises the
power of the discrete conditional test. The randomized matching control is
therefore essential.

## A budget limitation for rare improvements

Consider any level-$\alpha$ test based on at most the first $m$ pairs of a
uniform permutation, with all non-label information fixed. Compare a null
population with no positive or negative differences to an alternative obtained
by changing exactly $d$ zero pairs into positive pairs. Couple the experiments
using the same permutation and internal test randomness. Their observations
are identical unless one of those $d$ pairs is encountered. Consequently,

$$
P_{\rm alt}(\text{adopt by }m)
\le \min\left\{1,\alpha+1-
\frac{\binom{r-d}{m}}{\binom rm}\right\}.
$$

Use a zero numerator when $m>r-d$. The inequality follows by splitting the
alternative's rejection event into the coupled null's rejection event and the
event of sampling at least one changed pair. It applies to sequential decisions
made by the fixed budget as well. For one changed pair it becomes
$P_{\rm alt}(\text{adopt by }m)\le\alpha+m/r$; high power can require examining
most of the population. This is a weak but algorithm-independent limitation
under the stated uniform sampling design, not a tight minimax bound. Features
that identify changed pairs and nonuniform sampling change the experiment.

The controlled study's `rare_gain` has $d=r/32$, so only its $r=32$ case is the
single-pair example. None of these results imply that every practical repair
can be certified cheaply. All queried endpoints count as annotation cost.

## Numerical verification

The test suite enumerates small finite null populations and all attainable
sample outcomes using exact combinatorial probabilities; it checks more than
individual p-values. Separate hypergeometric confidence endpoints are checked
against their own finite-population coverage. Controlled Monte Carlo experiments
then evaluate larger nulls and alternatives with repeated looks. Monte Carlo
agreement supplements the proof and does not replace it.
