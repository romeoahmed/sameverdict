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
draws $(2,1,1)$ remain compatible with a nonpositive gain. At this look the four-account
mixture below rises from $21725/1728$ to $797/32$, crossing 20 only with
the lattice correction.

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
are wrong. `run_chow` uses a uniform permutation, a census when affordable,
and a single terminal look by default. It uses an exact two-point tail or a
conservative fixed-look bound. For earlier decisions select
`method="mixture"`, `"kelly"` or `"ons"`. Purchase transcripts can be replayed with only the bought
source labels. The [independent policy tests](../tests/test_chow.py) compare
census decisions with losses evaluated directly on the full batch and
enumerate mixed binary nulls after lattice rounding.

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
the four-stake bounded mixture. Each endpoint spends the full budget.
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

For a uniform sample of $m$ without replacement, let $x$ be its observed sum.
All population values lie in $[l,u]$ and their total under the null is at
most $H$. Seeing $x+(N-m)l>H$ rules out the null. Otherwise raise population
coordinates until the total equals $H$ (if $H\ge Nu$, return one). Among
such populations form an extreme vector with
$K=\lfloor(H-Nl)/(u-l)\rfloor$ upper endpoints, at most one interior value
$l+H-Nl-K(u-l)$, and all remaining values $l$. Let $X_*$ be the sum from a
uniform subset of this vector. For any increasing convex $f$, the expected
$f$ of the sample sum is maximized at the extreme vector. Indeed, moving
two interior coordinates apart at fixed sum increases this expectation.
Subsets containing both or neither give identical contributions. Subsets
containing just one can be paired by exchanging those coordinates, and
convexity increases the sum of their two contributions. Iterate until one
interior coordinate remains at most. This finite-sampling convex ordering
is related to results of Greene and Wellner. [Original paper](https://arxiv.org/abs/1507.08298)

For $t<x$, the indicator of a sum at least $x$ is bounded by its positive
part above $t$ divided by $x-t$. A valid upper-tail p-value is thus

$$p(x)=\min\left\{1,\inf_{t<x}\frac{\mathbb E(X_*-t)_+}{x-t}\right\}.$$

The extreme population attains the numerator for every $t$. The tail
majorant may be conservative. For $x$ above the largest possible sum return
zero. Otherwise the ratio is fractional linear between successive knots, so
the infimum is attained at a support point below $x$ or in the limit $t\to-\infty$.
Enumerating selection of the possible interior value and the number
of upper endpoints gives at most $2(m+1)$ support points. One sorted pass
suffices, using integer subset counts and rational arithmetic. If the entire
population is known to use just $l,u$, the exact largest null tail is instead
the hypergeometric upper tail at $K$. Replacing any lower endpoint by an
upper endpoint increases the sample sum under a common subset draw. Declare
two-point support before purchases.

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
$9/4$. At seven labels the pooled bound has exact power $8/15$. The
three-stratum test has power $2/5$ with counts (2, 3, 2) and $17/20$ with
(3, 3, 1). At eight labels pooled power is $4/5$ and the fixed counts
(2, 4, 2) and (3, 4, 1) give $3/5$ and one. Using the original rational
null threshold gives the same pooled approval counts here. These allocations
are separate tests with the same label budget.

## A one-dimensional anytime certificate

Fix a batch of $N$ rational values in $[L,U]$ and a rational cap $H$. Draw
uniformly without replacement. After $t$ draws with observed sum $g$,
the next conditional mean under $\sum Y_i\le H$ is at most
$b=\min(U,(H-g)/(N-t))$. For $L<b$, select a fraction $f\in[0,1]$ before
observing $Y$ and multiply capital by

$$1+f X,\qquad X=(Y-b)/(b-L).$$

Since $X\ge-1$ and $E[X\mid\mathcal F_t]\le0$, this factor is nonnegative
and its conditional expectation is at most one. The largest solvent linear
stake is $f=1$ whenever the next gain could be $L$. If $b=L$, a compatible
null has only lower endpoints left. An observation above $L$ then rules it
out exactly. At each purchase check whether $g+(N-t)L>H$ already proves
improvement or $g+(N-t)U\le H$ precludes it. A complete census decides ties exactly. For every fixed null these support checks can add no false
approvals. The remaining approvals require a nonnegative test
supermartingale started at one to cross $1/\alpha$, so their probability
over the entire purchase path is at most $\alpha$. These statements require
a uniform pooled order. A targeted next-stratum purchase changes the mean
bound.

Three stake laws use the same observation and threshold.

- **Mixture.** Give a quarter of the initial capital to each fixed
  fraction $1/4,1/2,3/4,1$. Sum their evolving capitals. The mixture always
  has at least one quarter of the capital of the best of these four accounts.
  This bound applies to wealth and gives no constant-factor power guarantee.
- **Plug-in Kelly.** Shrink the past mean toward two pseudo-observations,
  $U$ and $H/N$, giving $a=(g+U+H/N)/(t+2)$. Fit a distribution on the two
  endpoints with mean $a$. For $L<b<U$ the fraction maximizing its
  one-step expected log capital is $f=[(a-b)/(U-b)]_0^1$, from setting
  the derivative to zero or taking the boundary maximum. At $b=U$ use zero.
  Concavity of log wealth places its chord below the graph, so the endpoint
  law has the smallest expected log wealth among laws with the same mean.
  If the proposed mean differs from the true remaining mean, growth can
  suffer. Predictability still gives size control.
- **Online Newton step (ONS).** Start at $f=1/2$, curvature $A=1$. Update
  using the realized log-wealth gradient $v=X/(1+fX)$. Add
  $\lceil256v^2\rceil/256$ to $A$, then round $f+v/A$ down to a multiple
  of $1/256$ and project onto $[0,3/4]$. Projection keeps gradients finite.
  The grid bounds adaptive-state denominators. Wealth and threshold
  comparisons remain exact. Size control follows from predictability for
  this discretized update.

The implementation keeps four rational wealths or one, and updates them
once per purchase. Integer bit lengths still grow with horizon. The proof
specializes finite-population betting to the transformed policy gains. The
three stake choices are prototype designs. [Waudby-Smith and Ramdas,
*Estimating means of bounded random variables by betting*](https://doi.org/10.1093/jrsssb/qkad009)

## Controlled comparisons

The exhaustive tests cover every null histogram of size six on
$\{-1,1/4,1\}$ and every order through census. At level $1/5$ the largest
crossing probability over those 12 nulls is $1/20$ for each law. All three
have zero false crossings at $1/20$ on this small grid. At $1/2$
the maxima are $13/60$ for mixture and Kelly and $4/15$ for ONS.
For a binary population of ten, null cap five, budget eight and level
$1/20$, the table integrates all ordered paths by enumeration. The first row gives pointwise size at five successes. At that boundary
the fixed upper tail first rejects at six observed successes,
an impossible outcome there. The anytime tests spend some of the unused
size on early paths. [Exact checks](../tests/test_bounded.py)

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
cases. Replaying the three single-stream bets and the pooled endpoint through
the public policy API reproduced all 3,072 individual decisions and costs
in these three cells. Regenerate the tables with
`uv run python -m experiments.bounded_study`.
