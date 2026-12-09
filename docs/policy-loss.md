# Comparing policies at any coverage

## What one label can tell you

Suppose a challenger rejects four more rows than the incumbent and avoids one
error. Under 0–1 classification loss it saves $1-4\lambda$ units of
loss. At a rejection price of $1/8$ it improves the batch, at $1/4$ it ties,
and at $1/2$ it makes the batch worse.

Freeze both policies, a price $0<\lambda<1$ and a common classification loss
$0\le\ell(y,f)\le1$. For policy $j$, let $L_j(i)$ be its classification loss on
an accepted row and $\lambda$ on a rejected row. Its reject-option risk is
$R_j=\sum_i L_j(i)/n$ over **all** $n>0$ rows. The row gain is
$Z_i=L_0(i)-L_1(i)$, so $n(R_0-R_1)=\sum_i Z_i$ for every labeling.
Shared rejections and identical predictions contribute zero. The paired
audit instead measures errors per accepted prediction. [Paired risk](theory.md) · [Chow (1970)](https://doi.org/10.1109/TIT.1970.1054406)

| Changed action | Old loss minus new loss | Under 0–1 loss |
| --- | --- | --- |
| $S$, both accept with different predictions | $\ell(y,f_0)-\ell(y,f_1)$ | $-1,0,1$ (only $-1,1$ for binary classes) |
| $O$, only incumbent accepts | $\ell(y,f_0)-\lambda$ | $-\lambda,1-\lambda$ |
| $I$, only challenger accepts | $\lambda-\ell(y,f_1)$ | $\lambda-1,\lambda$ |

**Remove everything already known.** For each changed row compute the least
and greatest attainable gain, $l_i,u_i$, over the frozen class domain.
Write $Y_i=Z_i-l_i$ and $w_i=u_i-l_i$. Every row contributes its floor to
the known offset. Only rows with $w_i>0$ enter the draw. For example, a
prediction costing $5/8$ for every truth, replaced by rejection at $1/2$,
adds $1/8$ to total gain before a label is bought.

Let $H_0=-\sum_i l_i$ include **all** changed rows. Improvement means
$\sum_{w_i>0}Y_i>H_0$. When the pool is empty, $H_0<0$ approves and
$H_0\ge0$ retains, both with zero purchases. Otherwise the rational gcd
$d$ of all positive attainable shifted gains divides every possible total.
Use $H=d\lfloor H_0/d\rfloor$ as the null cap. A draw is uniform over the
$N$ informative IDs, so a budget $B$ buys up to $\min(B,N)$ labels.

At equal coverage, centering outgoing and incoming rows at any common price
$c$ leaves their shifted gains and total cap unchanged. Under 0–1 loss
they become the outgoing error and incoming correctness indicators. More
generally, with no shared disagreements and possibly unequal coverage, the
exact null is a binary urn with at most
$\lfloor\lambda |O|+(1-\lambda)|I|\rfloor$ successes. Unequal coverage
makes the price part of the scientific question.

Check the identity and folded gains with `uv run pytest tests/test_chow.py`.

## One decision at a fixed budget

Among populations satisfying the width and total bounds, concentrating gain
on the widest rows maximizes the *stop-loss moments*, the expected excesses
$\mathbb E[(X-t)_+]$ of a uniform sample sum $X$ above threshold $t$. For $H\ge0$,
fill widths in decreasing order to $h=\min(H,\sum w_i)$, leaving at
most one partial entry. Call this vector $y^*$ and its size-$m$ sample sum
$X^*$. For observed sum $x$, use

$$
p(x)=\min\left(1,\inf_{t<x}\frac{\mathbb E[(X^*-t)_+]}{x-t}\right).
$$

**Why it controls error.** Increase any feasible null vector within its row
bounds to total $h$. Its $k$ largest entries sum to at most
$\min(h,\sum_{j\le k}w_{(j)})$, the corresponding sum for $y^*$. Thus $y^*$
**majorizes** the augmented vector. The expected excess over uniform subsets
is symmetric and convex in the population, hence **Schur-convex**. It also
increases weakly in each coordinate. Its value at $y^*$ therefore bounds
its value at the original vector, even if the partial entry is unattainable.
Dividing the excess by $x-t$ bounds the upper-tail indicator. For global two-point support $\{0,W\}$ use the
exact hypergeometric tail under $K=\lfloor H/W\rfloor$ when $0\le H<\sum_i w_i$.
[Related finite-population bounds](https://arxiv.org/abs/1507.08298)

The moment bound need not equal the worst tail. At widths $(1,3/4,1/2,1/4)$,
cap 1, one draw and $x=3/8$, the sharp tail is $1/2$ and the bound is $2/3$.
Computation groups equal filled widths on an integer lattice, adds the
partial row last and caches the tail masses and moments. Between adjacent
knots the derivative has the sign of $\mathbb E[X^*\mid X^*>t]-x$.
The conditional tail mean increases, allowing a binary search. Many distinct
widths can make the distribution expensive to construct.

At $N=512$, $m=128$, with 104 widths of $4/3$, 168 of 1, 240 of $1/3$ and
$H=1963/6$, the row-width bound approved **48/512** matched ranks versus
**16/512** with one common maximum width. Run
`uv run python -m experiments.synthetic endpoint` for counts and local timing.
[Independent subset and knot enumeration](../tests/test_endpoint.py)

## Buying labels one at a time

At each purchase, ask whether *any* completion could still change the
decision. Let $g$ be the shifted gain already bought, $R$ the remaining
IDs and $V=\sum_{i\in R}w_i$. If $g>H$, the batch must improve. If
$g+V\le H$, even its best completion cannot improve. This last check
preserves every approval on a truly improving batch. With census funding
the anytime method uses only these exact boundaries. The terminal method
checks the bounds before sampling and vetoes an impossible improvement at
its single look.

Even positive-width rows need that veto. Of 100 outgoing rows, two have
width 1 and 98 have width $1/196$. Let $H=3/2$ and buy the two wide rows,
observing 0 and 1. The sample-sum bound is at most $3/100$ (use $t=0$),
but $g+V=1+98/196=3/2$. The batch can at best tie. On eight outgoing
0–1 rows with rejection price $3/4$ and budget seven, mean labels
over every order are $2,18/7,23/4$ at zero, two and six errors respectively,
with zero approvals. Six errors is the tie.

**General bounded gains.** While $g\le H<g+V$, let $M=|R|$ and $U=\max_{i\in R}w_i$.
Under the null, the conditional mean of the next uniform draw is at most
$\mu=\min(U,(H-g)/M)$.
For $\mu>0$, each account multiplies its wealth by $1-f+fY/\mu$. Its stake
is fixed before the next ID is seen, so the factor is nonnegative with
null conditional mean at most one. At $\mu=0$ a positive draw disproves the
null. Split capital equally over $f=1/16,1/8,1/4,1/2,3/4$. Ville's inequality
bounds the chance of ever reaching $1/\alpha$ by $\alpha$. All five accounts
survive a zero, and their mean is at least one fifth of the best account.
Since $H-g<V\le MU$, clipping the mean bound at $U$ adds no power.
[Waudby-Smith and Ramdas, author preprint](https://arxiv.org/abs/2010.09686)

**Two-point gains.** For $Y\in\{0,W\}$, put $k=\lfloor H/W\rfloor$.
After $a$ hits and $b$ misses compare the uniform mixture of alternative
success counts $j=k+1,\ldots,N$ to the boundary null:

$$
E_{a,b}=\frac{\sum_{j=k+1}^N\binom ja\binom{N-j}b}
{(N-k)\binom ka\binom{N-k}b}.
$$

For each surviving alternative the hit multiplier exceeds the miss
multiplier. Their conditional mean at the boundary is at most one, and
a true $K\le k$ has a weakly lower next hit probability
$(K-a)/(N-a-b)$. Mixing preserves the supermartingale inequality. Excess
hits settle improvement, excess misses settle retention. The numerator
counts $(a+b+1)$-subsets of $\{0,\ldots,N\}$ whose $(a+1)$st smallest
element exceeds $k$. Counting by how many entries fall below or at $k$
gives a short integer sum. The frozen support selects the betting rule.

At nominal levels $(1/20,1/5,1/2)$, exact enumeration at $N=6$, $H=6$ on
$\{0,5/4,2\}$ gives worst null crossing rates $(0,0,1/5)$. For binary rows
at $N=10$, cap five, eight draws and level $1/20$, the probabilities are
$1/252$ at five successes and $13/24$ at seven.
Run `uv run pytest tests/test_bounded.py tests/test_chow.py`.

## What the synthetic orders show

Each cell reuses 256 orders of the same 240 rows at level $1/20$.
Binary populations have 130, 144 or 192 successes against cap 120.
For asymmetric gains, each width $1/3,2/3,1$ occurs 80 times with 35, 40
or 56 upper endpoints, 16 midpoints and the rest zero. The corresponding
shifted totals are 86, 96 and 128 against cap 80.

| Support and signal | Approved at 12 labels | At 32 | At 64 | At 128 | Mean labels at 128 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Binary, weak | 6 | 16 | 23 | 38 | 117.00 |
| Binary, moderate | 11 | 40 | 83 | 186 | 84.66 |
| Binary, strong | 105 | 229 | 256 | 256 | 17.00 |
| Asymmetric, weak | 1 | 5 | 8 | 26 | 123.54 |
| Asymmetric, moderate | 8 | 22 | 55 | 161 | 95.22 |
| Asymmetric, strong | 71 | 227 | 256 | 256 | 18.94 |

The two-point likelihood used fewer labels than the five-stake grid in
all 12 binary cells. It won nine approval comparisons, tied two and lost
at moderate signal with budget 128 (186 versus 189, at mean cost 84.66
versus 87.77). At the same budget and signal on asymmetric gains, the eight
stakes $\{1/64,1/32,1/16,1/8,1/4,1/2,3/4,7/8\}$ approved 152 switches.
Discretized online Newton step starting at $1/16$ approved 132, against
161 for five stakes. The four stakes $\{1/4,1/2,3/4,1\}$ beat five stakes
**105 to 71** at strong signal and budget 12, and **28 to 26** at weak signal
and budget 128.

On a harmful 144-row population with 72 widths each of 1 and $1/3$, seven
hits per width and $H=48$, exact futility cut mean cost from 128 to 80.20
at budget 128, with zero approvals. With 36 hits per group the batch tied.
Both rules approved 8/256 times and used 124.96 labels on average.
Run `uv run python -m experiments.synthetic bets` for all counts and costs.

## Pair matching at equal coverage

A good match reduces the variance of a *paired estimate*. It can still make
a switch harder to certify. Let $x,y$ be the outgoing and incoming losses
of $r>1$ IDs on each side, with sample variances $V_x,V_y$ and covariance
$C_\pi$ under a frozen matching (denominator $r-1$). Drawing $k$ pairs or
independent samples of sizes $m_x,m_y$ gives total-gain variances

$$
r^2(1/k-1/r)(V_x+V_y-2C_\pi),\qquad
r^2[(1/m_x-1/r)V_x+(1/m_y-1/r)V_y].
$$

These follow by expanding the variance of a uniform subset total using
inclusion probabilities $k/r$ and $k(k-1)/(r(r-1))$. With $m_x=m_y=k<r$,
positive covariance favors pairing. At budget $2k$ the continuous optimum
allocates in proportion to the two standard deviations. Substitution gives
the paired advantage threshold
$C_\pi>(\sqrt{V_x}-\sqrt{V_y})^2/[4(1-k/r)]$ for an interior optimum.
For integer counts or an exhausted stratum, evaluate feasible counts
bracketing the clipped optimum. Matching source-estimated error ranks
maximizes expected cross-products under calibrated, conditionally independent
endpoint errors. Pass the two score maps to `freeze(..., match_by=(old_scores,
new_scores))`. Actual batch covariance can have either sign.

For a uniform sample of $2k$ individual IDs the centered gains $x_i-c,c-y_j$
sum to the same total. The variance is $2r^2(1/k-1/r)V_{\rm pool}$, where
$V_{\rm pool}$ is the sample variance of all $2r$ centered gains, with
denominator $2r-1$. In particular,
$(2r-1)V_{\rm pool}=(r-1)(V_x+V_y)+(r/2)(\bar x+\bar y-2c)^2$ by the
within- and between-group decomposition. The label-dependent minimizing
center is unavailable before purchase. Row-minimum shifting removes the
chosen constant from the actual audit.

| Pairs, old/new errors, label budget | Both wrong | Covariance | Paired terminal | Paired sign anytime | Individual terminal | Individual Laplace anytime |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 8, 4/2, 14 | 0 | −1/7 | 1/2 | 1/2 | 5/8 | 643/1001 |
| | 1 | 0 | 5/8 | 5/8 | 5/8 | 643/1001 |
| | 2 | +1/7 | 3/4 | 3/4 | 5/8 | 643/1001 |
| 6, 3/2, 10 | 0 | −1/5 | 1/3 | 1/3 | 5/33 | 47/264 |
| | 1 | 0 | 1/6 | 1/6 | 5/33 | 47/264 |
| | 2 | +1/5 | 0 | 0 | 5/33 | 47/264 |

These are exact approval probabilities at level $1/20$. For error margins
$a,b$ and overlap $j$, the paired counts are $(a-j,b-j,r-a-b+2j)$ for
positive, negative and zero gains. For terminal power, weight each rejecting
histogram by its multivariate hypergeometric mass. For anytime power sum
the probabilities of first-crossing words. A random bijection gives
hypergeometric overlap and mean paired powers $5/8$ and $1/6$ respectively.
With six pairs and maximal overlap, five sampled pairs can never rule out
a compensating negative at this level. Both paired tests have zero power here.

**Fixed stratum counts.** At fixed positive sample sizes $m_h$ in nonempty
strata of sizes $N_h$, use the weighted sum $\sum_h(N_h/m_h)\sum_{j\in J_h} Z_j$.
Multiply the independent subset probabilities and maximize its upper tail
over all compatible null histograms. The true null is among them. This
gives the exact envelope for this statistic, with combinatorial cost in
the stratum sizes and alphabets. At eight pairs, outgoing/incoming counts
$(6,8),(7,7),(8,6)$ give powers $11/14,5/8,13/28$. At six pairs the counts
$(4,6),(5,5),(6,4)$ give $1/5,1/6,1/15$.

At unequal coverage under 0–1 loss, take the shifted gains in strata
$S,O,I$ to be $(2,2,0),(1,1,1,0,0),(1,0)$ respectively, with $\lambda=1/4$. The raw cap is
$23/4$ and the true gain $9/4$. With seven labels the row-width terminal bound has power $8/15$. Stratified
counts $(2,3,2)$ and $(3,3,1)$ yield $2/5$ and $17/20$. With eight labels
the pooled power is $4/5$, versus $3/5$ and $1$ at $(2,4,2)$ and $(3,4,1)$.
Run `uv run python -m experiments.matching` to enumerate all comparisons.

For paired endpoint and sequential certificates, see the [equal-coverage theory](theory.md).
