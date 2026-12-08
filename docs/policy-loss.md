# Auditing changes in coverage and classification loss

## One label per changed row

An incumbent accepts five rows and makes one mistake. A challenger rejects
four of them, including the mistake, and predicts the same class on the fifth.
The switch saves one error and adds four rejections. At a rejection price of
$1/8$ it saves $1/2$ unit of total loss. At $1/4$ it breaks even. At $1/2$
it costs one extra unit. An accepted-error count alone cannot decide this switch.

Freeze a batch of size $n>0$, both accepted-ID maps, a common rejection price
$0<\lambda<1$, and a classification loss $0\le\ell(y,f)\le1$. A policy pays
$\ell$ on each accepted row and $\lambda$ on each rejected row. Define $R$ as
the sum of those losses divided by **all $n$ rows**. The zero-one case uses Chow's reject-option loss. Its denominator differs from risk conditional on acceptance
in the [equal-coverage study](theory.md). [Chow (1970)](https://doi.org/10.1109/TIT.1970.1054406)

Shared rejections and identical predictions cancel. Each remaining row contributes the incumbent's loss minus the challenger's.

| Changed rows | Gain $Z_i$ | Gain under zero-one classification loss |
| --- | --- | --- |
| $S$, both accept with different predictions | $\ell(y,f_0)-\ell(y,f_1)$ | $-1,0,+1$ (binary disagreements give only $-1,+1$) |
| $O$, only the incumbent accepts | $\ell(y,f_0)-\lambda$ | $-\lambda,1-\lambda$ |
| $I$, only the challenger accepts | $\lambda-\ell(y,f_1)$ | $\lambda-1,\lambda$ |

These disjoint contributions give $n(R_0-R_1)=\sum_{S\cup O\cup I}Z_i$
for every labeling, even if either accepted map is empty. Each contribution
uses one label. A uniform permutation of the $N=|S|+|O|+|I|$ changed IDs
therefore offers exactly $\min(B,N)$ affordable draws. A sequential audit can
return earlier. A full census settles ties by retaining the incumbent.

For equal coverage, $|O|=|I|$ and their price terms cancel at any common
constant $c$. Frozen pair matching and unpaired purchases target exactly
the same total. With unequal coverage the price contributes
$\lambda(|I|-|O|)$ to the gain. Changing it changes the decision being tested.
Freeze it as a deployment cost before sampling.

## Use the support of each action

The labels are unknown, but all attainable gains for an action are known.
Let $l_i$ be the minimum over possible truths. Subtract it row by row to get
$Y_i=Z_i-l_i$. The sharp question remains $\sum_iY_i>H=-\sum_i l_i$.
Compute $g$, the rational greatest common divisor of all positive attainable
$Y_i$, by clearing denominators. Every feasible sum is a multiple of $g$, so
the exact same null is $\sum_iY_i\le g\lfloor H/g\rfloor$. Constant gains
need no division. The integer reduction uses the full frozen class domain
and applies before the first purchase. For $(s,o,i)=(2,4,1)$, zero-one
loss and $\lambda=1/2$, the cap tightens from $9/2$ to 4. Three shifted
draws $(2,1,1)$ remain compatible with a nonpositive gain. At this look the five-stake portfolio rises from
$15886091/2764800$ to $52441/5120$, crossing 10 only with the lattice
correction. At level 5% neither value suffices.

For zero-one loss and $S$ empty, $Y$ is the outgoing error or incoming
correctness indicator. The unknown total is one integer $K$ and the null is

$$ K\le \lfloor \lambda|O|+(1-\lambda)|I|\rfloor. $$

A single fixed uniform sample thus has an ordinary exact hypergeometric
endpoint at any coverage. For binary shared disagreements, $Y$ has jumps
of two. With both shared and exclusive rows the jumps can be one or two.
A bounded uniform-draw test still applies. Conditioning purchases on
stratum instead requires a test for that acquisition design.

The policy API accepts an exact truth-by-prediction matrix. It derives
the attainable gains, including ties or different costs when both predictions
are wrong. `run_chow` offers a single terminal look by default and an
`anytime` alternative. Both work from the same uniformly ordered IDs.
`verify_chow_design` rebuilds the plan from the original policies and loss.
`verify_chow` checks the purchases and first eligible decision against that
plan and the source labels. [Direct batch-loss checks](../tests/test_chow.py)

## When matching reduces variance

Let $x_i$ and $y_j$ be the frozen finite populations of outgoing and incoming
losses, each of length $r>1$. For a frozen bijection $\pi$, use sample variances
$V_x,V_y$ and covariance $C_\pi$ with denominator $r-1$. For a uniform
sample of $k$ pairs, the unbiased estimator of the total gain is $r$ times
the sample mean of $x_i-y_{\pi(i)}$. Its variance is

$$r^2(1/k-1/r)(V_x+V_y-2C_\pi).$$

For independent uniform samples of $m_x,m_y>0$ IDs the estimator is $r$
times the difference of sample means. Its variance is

$$r^2[(1/m_x-1/r)V_x+(1/m_y-1/r)V_y].$$

Both identities follow from the single-urn total variance
$r^2(1/k-1/r)V$. For a random subset the inclusion probability is $k/r$ and
the joint probability for distinct IDs is $k(k-1)/[r(r-1)]$. Expanding the
variance gives that identity. With $m_x=m_y=k<r$, pairing strictly reduces
variance exactly when $C_\pi>0$. A uniform random bijection has expected
covariance zero. An ID ordering can have either sign.

At budget $2k$, unconstrained continuous variance minimization gives
$m_x:m_y=\sqrt{V_x}:\sqrt{V_y}$. Freeze counts using source information in
an actual audit. For an oracle comparison, clip the minimizer to the
feasible interval $\max(1,2k-r)\le m_x\le\min(r,2k-1)$ and evaluate the two
neighboring integers. A single zero variance puts the optimum at a boundary.
For an interior continuous optimum the paired design wins exactly when

$$C_\pi>\frac{(\sqrt{V_x}-\sqrt{V_y})^2}{4(1-k/r)}.$$

This follows by substituting the minimizing allocation in the two variances.
With integer or capped counts, compare the original formulas. Within these
design classes a good match can achieve a reduction that independent
purchases with the same budget cannot reproduce. A purchaser free to query
arbitrary IDs can always buy both members of each frozen pair.

Sorting by source-estimated error probability is one way to seek positive
covariance. Under a model with conditional independence across distinct
endpoints and calibrated conditional error probabilities, expected paired
cross-products equal products of the probabilities. Matching like ranks
maximizes their sum by the rearrangement inequality. Finite-batch covariance
uses the actual errors. A proxy can misorder them, especially under shift.
`freeze(old, new, match_by=(old_difficulty, new_difficulty))` sorts the
exclusive IDs by the two frozen scores, breaking ties by ID.

**Pooling individual IDs.** Center the contributions as $x_i-c$ and
$c-y_j$. Their sum is the same for every $c$. For one uniform sample of
$2k$ from all $2r$ IDs the total variance is
$2r^2(1/k-1/r)V_{\rm pool}$, where

$$V_{\rm pool}=\frac{(r-1)(V_x+V_y)+(r/2)(\bar x+\bar y-2c)^2}{2r-1}.$$

This is the within- plus between-group sum of squares. Its oracle minimizer
is $c=(\bar x+\bar y)/2$. Choosing it from deployment outcomes would reveal
labels before sampling. A fixed-count stratified estimate cancels $c$
identically. For 0–1 losses, subtracting each type's known lower bound gives
$x_i$ and $1-y_j$, a single zero/one urn with null total $r$ for every $c$.

## Exact power can reverse the variance order

The following finite-population alternatives were chosen to examine the
boundaries of the methods. They have no shared disagreements, use level
$1/20$, and differ only in which endpoint errors are matched within a row
group. For paired units the endpoint is the conditional signed hypergeometric
test and the anytime test bets on discordant signs. For pooled individual
IDs the endpoint is exact binary hypergeometric and the anytime test uses
the original four-stake bounded mixture in this historical comparison. Each endpoint spends the full budget.
Sequential power is the probability of crossing by that budget.
The fixed-stratum results use the exact test below.

| Number of pairs, old/new errors, labels | Both ends wrong | Covariance | Paired endpoint | Paired anytime | Unpaired pooled endpoint | Unpaired pooled anytime |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 8, 4/2, 14 | 0 | −1/7 | 1/2 | 1/2 | 5/8 | 643/1001 |
| | 1 | 0 | 5/8 | 5/8 | 5/8 | 643/1001 |
| | 2 | +1/7 | 3/4 | 3/4 | 5/8 | 643/1001 |
| 6, 3/2, 10 | 0 | −1/5 | 1/3 | 1/3 | 5/33 | 137/792 |
| | 1 | 0 | 1/6 | 1/6 | 5/33 | 137/792 |
| | 2 | +1/5 | 0 | 0 | 5/33 | 137/792 |

For outgoing/incoming error counts $a,b$ and overlap $j$, the pair population
has $a-j$ positive, $b-j$ negative and $r-a-b+2j$ zero gains. These counts
determine the exact power of the specified pair tests. Under a uniform
bijection $j$ is hypergeometric with population $r$, successes $a$ and draws
$b$. Averaging the rows gives paired powers $5/8$ and $1/6$ respectively.
At six pairs, the most positively matched population contains one positive
and five zeros. A null adding one negative remains plausible whenever just
five pairs are observed. Both paired tests retain on every path despite the
lowest estimator variance. At eight pairs, fixed independent counts (out,
in) of (6, 8), (7, 7), (8, 6) yield $11/14,5/8,13/28$. At six pairs the
powers for (4, 6), (5, 5), (6, 4) are $1/5,1/6,1/15$. The direction of the
variance comparison alone gives no finite-budget power ordering. The exact
boundary can be computed from just the margins and overlap for these tests.
Write $n=(a-j,b-j,r-a-b+2j)$ and let $I(v)$ indicate a rejecting paired
terminal histogram of $k$ exchanges. Pairing wins at the fixed horizon
exactly when
$$
\sum_{|v|=k} I(v)\,\frac{\prod_{i=1}^3\binom{n_i}{v_i}}{\binom rk}
> \Pr\{A\ge a_*\},\qquad A\sim\mathrm{HG}(2r,r+a-b,2k).
$$
Here $a_*$ is the first success count at which the binary upper tail under
$\mathrm{HG}(2r,r,2k)$ is at most $\alpha$ (an unattainable count gives
zero). These are multivariate and ordinary hypergeometric subset counts.
For a sequential rule, give each first-crossing ordered word with histogram
$v$ mass $\prod_i(n_i)_{v_i}/(\sum_i n_i)_{|v|}$, where the parentheses
denote falling factorials. Sum once per word up to the horizon in each
design. This includes order-sensitive bets, and gives the strict or tied
power comparison without any asymptotic variance approximation.
[Reproduce every row with `uv run python -m experiments.matching`](../experiments/matching.py)

## One fixed endpoint for bounded gains

Let $w_i$ be each row's largest shifted gain. Under the null, $0\le y_i\le
w_i$ and $\sum_i y_i\le H$. For $H\ge0$ put $h=\min(H,\sum_i w_i)$.
Fill the largest widths first to total $h$, leaving at most one partially
filled row. The resulting $y^*$ is the worst population for every
increasing convex function of a uniformly sampled sum.

**Proof.** Sort widths in descending order. The first $k$ sorted coordinates
of any feasible $y$ sum to at most $\min(h,\sum_{i=1}^k w_{(i)})$, exactly
the $k$th prefix sum of $y^*$. If $\sum y_i<h$, increase coordinates within
their boxes until the total reaches $h$. Now $y^*$ majorizes the resulting
vector, which is a convex combination of permutations of $y^*$.
For any increasing convex $f$, the average of $f(\sum_{i\in J}y_i)$ over
uniform size-$m$ subsets is symmetric, increasing and convex, since each
summand is convex in $y$. Monotonicity followed by Jensen's inequality proves
the claim. The same extremizer attains **all** stop-loss moments in the
continuous box relaxation. A discrete policy alphabet may omit the partial
entry. [Related uniform-bound result of Greene and Wellner](https://arxiv.org/abs/1507.08298)

For observed shifted sum $x$ and extremal sample sum $X^*$, report
$$
p(x)=\min\left(1,\inf_{t<x}\frac{\mathbb E[(X^*-t)_+]}{x-t}\right).
$$
The positive-part ratio bounds the indicator of a sum at least $x$.
With widths $(1,3/4,1/2,1/4)$, $H=1$, $m=1$ and $x=3/8$, at most two
of four feasible values can reach $x$, and two can. The sharp tail is
$1/2$ while the stop-loss bound is $2/3$. For global two-point support
$\{0,W\}$ use the exact hypergeometric upper tail at
$K_0=\min(\#\{w_i=W\},\lfloor H/W\rfloor)$ instead.

**Computation.** Clear rational denominators once. A group of $n$ filled
rows of integer width $d$ adds $j$ draws, score $jd$ and multiplicity
$\binom nj$ to the dynamic program. Complete each state with zero rows and
with or without the one partial row. For common widths this is the familiar
sum of two hypergeometric masses. The derivative of the stop-loss ratio
between knots has the sign of $\mathbb E[X^*\mid X^*>t]-x$; this tail
mean increases. Search the sorted knots once per query using cached integer
tail counts and moments. Designs with many incommensurable widths can
produce many distinct sums.

At $N=512$, $m=128$, the synthetic benchmark used 104 widths of $4/3$,
168 of 1 and 240 of $1/3$, with $H=1963/6$. On 512 matched ranks the
row-wise bound approved 48 times and the common maximum width approved 16.
A local Python 3.15 arm64 run took 0.29 and 0.24 seconds respectively,
including initial construction, decoding and scoring all ranks. The
[benchmark](../experiments/endpoint_benchmark.py) runs with
`uv run python -m experiments.endpoint_benchmark`. The [endpoint tests](../tests/test_endpoint.py)
compare the optimized result with subset counts and every supporting knot.

## Fixed independent samples from S, O and I

Freeze positive counts $m_h$ for nonempty strata, their sizes $N_h$ and each
allowed gain alphabet. Let $J_h$ denote the sampled IDs in stratum $h$.
Use the statistic $W=\sum_h(N_h/m_h)\sum_{j\in J_h}Z_j$.
For each possible null population composition compatible with
the observed histograms, compute $\Pr(W'\ge W)$ under the independent subset
draws. In each stratum the number of subsets with category counts $k_j$ is
$\prod_j\binom{n_j}{k_j}$. Multiply the independent multiplicities and sum
over the tail. Take the largest tail over compatible nonpositive totals,
or zero if none exist. The true null is always among the completions.
The envelope is pointwise exact for this statistic over those completions.
Other orderings of the sample space can have different power. Offsets simply
shift the null total. This calculation applies to rational asymmetric losses
with specified finite alphabets as well as the two shifted binary exchange urns.

Enumeration grows with the number of unknown category counts. For alphabet
size $d_h$ there are $\binom{N_h-m_h+d_h-1}{d_h-1}$ possible completions
per stratum. The three-stratum small-population diagnostic in the
[prospective draft](protocol-v0.3.md) caps the number of difference IDs at 24.
The one-dimensional pooled bound remains available at larger sizes.
[Implementation](../src/knowwhen/endpoint.py) · [Independent subset enumeration](../tests/test_endpoint.py)

For a synthetic unequal-coverage example set $(s,o,i)=(3,5,2)$ and
$\lambda=1/4$. After subtracting each stratum's known lower gain, the
populations are $(2,2,0)$, $(1,1,1,0,0)$ and $(1,0)$. The shifted null
total is at most $23/4$, equivalently at most five, and the true gain is
$9/4$. At seven labels the original common-width pooled bound has exact power $8/15$. The
three-stratum test has power $2/5$ with counts (2, 3, 2) and $17/20$ with
(3, 3, 1). At eight labels pooled power is $4/5$ and the fixed counts
(2, 4, 2) and (3, 4, 1) give $3/5$ and one. Using the original rational
null threshold gives the same pooled approval counts here. These allocations
are separate tests with the same label budget.

## The sequential decision

Let $g$ be the sum purchased so far, $R$ the remaining IDs, $M=|R|$,
$V=\sum_{i\in R}w_i$ and $U=\max_{i\in R}w_i$. Each quantity is
known before the next purchase. If $g>H$ then improvement is certain.
If $g+V\le H$ even the best completion cannot improve the batch. An
anytime audit ends immediately at either boundary. With enough budget
for a census, only these exact decisions can stop it early. A terminal
audit checks logical feasibility before buying and at its sole endpoint.
For example, with widths $(1,1,0,\ldots,0)$ on 100 IDs and $H=1$,
observing 0 and 1 on the two variable rows proves a tie. A tail based
only on the purchased sum would give $1/50$.

**Futility preserves power path by path.** On a genuinely improving batch
$g+V$ always exceeds $H$. On a null batch the guard may remove a false
approval. With widths $(1,1,0,\ldots,0)$ on 151 IDs and $H=1$, buy a
width-one row returning zero. Retention is certain. If the auditor keeps
betting and next buys the only width-one success, the five-stake wealth
becomes the mean of $(1-f)(1+149f)$, above 20. All completions of the
first purchase are null. On eight outgoing rows with rejection price
$3/4$ and budget seven, exact enumeration gives mean costs of $2$,
$18/7$ and $23/4$ at zero, two and six outgoing errors, with no approvals.
Six errors is the break-even case.

**General bounded gains.** At a live prefix the next conditional mean is
at most $b=\min(U,(H-g)/M)$ since the next ID is uniform over *all* remaining
IDs. For $b>0$ multiply each account by $1-f+fY/b$. For $b=0$ a feasible
null can yield only zero; a positive observation rules it out. Select the
fractions before drawing and remove the realized row width only after
updating. Each factor is nonnegative and has conditional expectation at most
one under every null. An equally weighted sum of these supermartingales can
reach $1/\alpha$ with probability at most $\alpha$ by Ville's inequality.
Since $H-g<V\le MU$ at a live prefix, the clipping at $U$ cannot itself
explain a power gain. The remaining widths matter for the logical stop.

The general portfolio puts one fifth of the initial capital on each of
$1/16,1/8,1/4,1/2,3/4$. The fractions are dimensionless and are unchanged
when all losses and the cap are multiplied by the same positive constant.
Each account survives a zero, and the total wealth is at least one fifth
of the best of the five individual wealths. This gives a wealth guarantee;
it places no uniform lower bound on power relative to a different test.
[Finite-population betting framework of Waudby-Smith and Ramdas](https://doi.org/10.1093/jrsssb/qkad009)

**Two-point specialization.** If the frozen shifted alphabet is $\{0,W\}$,
write $k=\lfloor H/W\rfloor$, $a$ for purchased hits and $b$ for misses.
Mix the ordered-draw likelihoods of strict alternative urns $j=k+1,\ldots,N$
with equal weights. A Beta$(1,1)$ prior on the binomial proportion induces
a uniform prior on the finite count before truncation. Divide by the
boundary-urn likelihood. On feasible boundary histories the result is
$$
E_{a,b}=\frac{\sum_{j=k+1}^N\binom ja\binom{N-j}b}
{(N-k)\binom ka\binom{N-k}b}.
$$
For each surviving $j>k$ the next success likelihood multiplier exceeds
the failure multiplier, and their conditional mean at $k$ is one (at
a support boundary, at most one). A true $K\le k$ makes a hit only less
likely, with probability $(K-a)/(N-a-b)$ even given the paid IDs and widths.
The ratio is therefore a nonnegative supermartingale on null-feasible
histories. Excess hits rule out the null; excess misses preclude an
alternative. Deterministic zero-width rows strengthen the feasibility
guard. The numerator can also be counted as $(a+b+1)$-subsets of
$\{0,\ldots,N\}$ whose $(a+1)$st smallest element is above $k$.
This gives a short exact sum over how many selected elements lie in
$\{0,\ldots,k\}$. The package chooses this specialization from the
frozen support before any purchase.

## Matched synthetic comparison before protocol signature

The study uses $N=240$, $\alpha=1/20$ and the same 256 synthetic orders
per composition at four nested budgets. Binary populations have 130,
144 or 192 successes against $k=120$. The asymmetric populations have
80 rows at each width $1/3,2/3,1$, with 35, 40 or 56 high outcomes and
16 midpoints in each group. Their shifted totals are 86, 96 and 128
against $H=80$. These are mechanism checks on six populations.

| Frozen support and signal | Approved at 12 | At 32 | At 64 | At 128 | Mean labels at 128 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Binary, weak | 6 | 16 | 23 | 38 | 117.00 |
| Binary, moderate | 11 | 40 | 83 | 186 | 84.66 |
| Binary, strong | 105 | 229 | 256 | 256 | 17.00 |
| Asymmetric, weak | 1 | 5 | 8 | 26 | 123.54 |
| Asymmetric, moderate | 8 | 22 | 55 | 161 | 95.22 |
| Asymmetric, strong | 71 | 227 | 256 | 256 | 18.94 |

On binary populations the Laplace rule approved more often than the
five-stake grid in nine of twelve cells and tied in two. At moderate
signal and budget 128 it approved 186 times against 189 while using
84.66 labels on average against 87.77. It used fewer labels in all twelve
cells. On asymmetric populations, extending the grid with $1/64,1/32,7/8$
diluted the moderate-signal result at budget 128 from 161 to 152.
Projected ONS with initial stake $1/16$ yielded 132 (133 at initial
$1/2$). The experiment uses rational curvature rounded up and next stake
rounded down on a $1/256$ grid. These are project choices.

The old four-account grid approved 105 strong asymmetric paths at budget
12 versus 71 for the new grid. At budget 128 the grids tied at 161 for
moderate signal and the old grid led 28 to 26 for weak signal. The case
for the five-stake design is its small-stake coverage, solvency and simple
proof. These data do not establish higher power overall. On 144 rows with
72 widths each of 1 and $1/3$, cap 48, budget 128 and seven successes in
each group, futility reduced mean cost from 128 to 80.20 with no approvals.
At 36 successes per group the batch tied, and both rules made eight false
approvals with mean cost 124.96. Exact control is over the random order;
it allows some false approvals on a fixed null population.

At size six, all 12 null histograms on $\{0,5/4,2\}$ under cap six and
all their orders gave maximum rejection probabilities $(0,0,1/5)$ for the
general portfolio at nominal $(1/20,1/5,1/2)$. For the binary rule on
six rows with cap three the respective maxima were $(0,1/20,3/10)$.
At $N=10$, cap five and eight purchases, the binary rule's rejection
probability was $1/252$ at five successes and $13/24$ at seven.
The independent likelihood, one-step wealth and pathwise tests use exact
fractions. Run `uv run python -m experiments.stake_study` for every
comparator's approval count and mean cost. [Synthetic designs](../experiments/stake_study.py) · [Exact checks](../tests/test_bounded.py)

## Historical prototype controls

The original exhaustive checks covered every null histogram of size six on
$\{-1,1/4,1\}$ and every order through census. At level $1/5$ the largest
crossing probability over those 12 nulls is $1/20$ for each law. All three
have zero false crossings at $1/20$ on this small grid. At $1/2$
the maxima are $13/60$ for mixture and Kelly and $4/15$ for ONS.
For a binary population of ten, null cap five, budget eight and level
$1/20$, the table integrates all ordered paths by enumeration. The first row gives pointwise size at five successes. At that boundary
the fixed upper tail first rejects at six observed successes,
an impossible outcome there. The anytime tests spend some of the unused
size on early paths. The prototype implementation is archived in local commit `a69cfa2`.

| Population successes | Mixture | Kelly | ONS | Exact binary endpoint |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 1/252 | 1/42 | 1/252 | 0 |
| 7 | 13/24 | 17/30 | 13/24 | 8/15 |

The following engineering comparisons use 256 matched synthetic permutations,
budget 12 and level $1/20$. The first two columns reuse exactly the same
outcomes. There are 14 outgoing IDs with 11 baseline errors and ten incoming
IDs with two candidate errors. Changing $\lambda$ changes the required
benefit. The last column has eight shared disagreements (six truths favor
the candidate), nine outgoing IDs (five baseline errors) and six incoming
IDs (two candidate errors). The baseline predicts zero and the candidate
predicts one whenever they accept. A false negative costs one, a false
positive costs $1/3$, and rejection costs $1/3$. The three total gains are
8, 6 and $26/3$, respectively.

| Test | Exchange, $\lambda=1/4$ | Exchange, $\lambda=3/4$ | Asymmetric loss |
| --- | ---: | ---: | ---: |
| Mixture on raw gains | 145 | 73 | 225 |
| Mixture on shifted gains | 186 | 122 | 234 |
| Kelly on shifted gains | 168 | 86 | 234 |
| ONS on shifted gains | 178 | 117 | 236 |
| Pooled endpoint | 252 | 218 | 232 |
| Exact fixed stratum counts | 215 | 130 | 252 |
| Legacy pooled, fixed stake | 0 | 0 | 0 |
| Legacy eight boxes, fixed or adaptive stake | 0 | 0 | 0 |

The pooled endpoint uses the exact binary tail in the exchange columns and
the bounded stop-loss envelope in the asymmetric column. The stratified
endpoint draws 7 outgoing and 5 incoming IDs, or 4 shared, 5 outgoing and
3 incoming in the last column. It uses independent within-stratum orders
projected from the same permutation. The legacy comparisons feed raw gains
on exactly the same single-label purchases to the older mathematical kernel.
The box comparison splits outgoing IDs from the rest. The one-stratum
comparison removes the box penalty while preserving the old fixed stake and
$[-1,1]$ bounds. Both still missed every improvement here. These are
same-stream tests of inference and exclude the acquisition effect of charging
two labels for an exchange.

For the shifted mixture the mean numbers of labels spent, including failures,
were 9.184, 10.641 and 7.355. Both fixed endpoints always spent 12.
The exact stratified endpoint led on the asymmetric example and lost to the
pooled binary tail on both exchanges. The three stake rules also exchanged
positions. These ranks describe sampling variation on three development
cases. At the prototype revision, replaying its three single-stream bets and the pooled endpoint through
the policy API reproduced all 3,072 individual decisions and costs
in these three cells. Regenerate the tables with
`uv run python -m experiments.bounded_study`.
