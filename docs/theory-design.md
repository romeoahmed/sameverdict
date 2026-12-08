# Acquisition and fixed-budget tests

## One randomization for all designs

For stratum sizes `s,r`, uniformly draw a rank below `(s+r)!`. The low
factorial digits specify independent within-stratum permutations, as in the
original audit. Divide out `s!r!` to get an independent, uniformly ranked
choice of the singleton positions among all interleavings. Each labeled-unit
permutation has exactly one decomposition. A shared rank therefore couples
fixed-budget and sequential comparisons without changing their marginal
randomizations. Store the integer in lowercase hexadecimal. The digit cap on
Python's decimal conversion is immaterial to this lossless representation.

## Schedules with a fixed budget

Take the exact difference census first whenever affordable. Otherwise the
following actions and schedules are available at level $\alpha$.

| Method | $s\le B$ | $s>B$ |
|---|---|---|
| Terminal | Census $S$, then one shifted-tail look at $\lfloor(B-s)/2\rfloor$ pairs | One pooled two-price terminal test |
| Scheduled | Census $S$, double pair looks from eight and include the last affordable pair count | One pooled two-price terminal test |
| Doubling | Census $S$, then only affordable power-of-two pair looks from eight | Only doubled pooled label budgets from 16 |
| Pooled | Single pooled two-price terminal test | Same |
| Fixed | Preallocated stratified draws and one joint conditional test | Same |

A singleton census can already settle the sign when $D_S-r>0$ or
$D_S+r\le0$. With $s>B$, the pooled rule draws a uniformly ordered unit
only while the balance is at least two. With one label remaining, stop
before inspecting the next stratum. At a single terminal look apply the
nonrandomized sign-tail envelope to the combined observations. Its two-price
validity proof is in [Theory](theory.md#what-a-two-price-terminal-budget-actually-does).
For the doubling comparator, the prefix at each frozen label budget has the
same law as a separate terminal test at that budget. Resume on the same
pooled order after a nonrejection. Allocate $\alpha/J$ to each of the $J$
affordable looks. When there are no looks, spend no further labels. The
pooled doubling extension is defined here for the mixed-price regime.

The anytime design can follow the identical pooled order and terminal
spending rule. Determine affordability before releasing membership, then
reveal the selected stratum before its gain. Conditional on the membership
order, both stratum permutations remain independently uniform, so the joint
anytime guarantee also applies. A proportional design instead chooses the
affordable stratum maximizing $N_h/(m_h+1)$, with singleton priority at ties.
These counts depend only on the sizes and budget. A singleton-first design
finishes available cost-one observations before moving to pairs.

## A joint fixed-allocation benchmark

Preallocate proportional draws as above. For a candidate null split $d$ use
the sharp shifted sign-tail p-values $p_S(d)$ for $D_S\le d$ and
$p_P(-d)$ for $D_P\le-d$. Under this rectangle, the two p-values are
independent and superuniform, since each depends only on its own uniform
subset of a fixed size. Set

$$
t=\alpha/4,\qquad u=t+\sqrt{\alpha-2t+t^2}.
$$

Reject a rectangle if $\min p_h\le t$ or $\max p_h\le u$. These thresholds
allow rejection on a single extreme result or on two moderately small ones.
Under independent uniforms, the rejection region has area
$2t-t^2+(u-t)^2=\alpha$. Its coordinatewise lower-set property gives an
upper bound of $\alpha$ under independent superuniform p-values, by the
quantile coupling. The areas and thresholds are specified a priori. No
independence between *different* splits is needed. Every true null belongs
to a rectangle with integer $-\min(s,r)\le d\le\min(s,r)$: choose $d$
between $D_S$ and $-D_P$ inside this range. Certify only if every rectangle
rejects. When either stratum is fully observed, use its gain as the exact
offset in the other at the full level.

As $d$ increases, $p_S(d)$ increases weakly and $p_P(-d)$ decreases weakly.
Binary search finds the contiguous interval on which both exceed $t$. If
nonempty, check $p_S$ at its right endpoint and $p_P$ at its left endpoint.
Compare $(p-t)^2$ with $\alpha-2t+t^2$ to avoid a rounded square root.
Independent replay inverts each marginal test at both thresholds using a
direct enumeration over discordant population totals. The fixed test makes no
general power ordering with the pooled terminal test. For $s=12,r=2,B=10$
and $\alpha=1/20$, with only binary signs, eight singleton positives and zero
pair positives yield powers $1/15$ (fixed) and $5/143$ (pooled). Six
singleton positives and two pair positives yield $0$ and $21/572$,
respectively. Both totals improve by two. These probabilities sum the
uniform-subset masses over all feasible terminal count pairs. At cost
$B-1$ all final prices are feasible; at cost $B$ the last unit must cost
two. [Exact enumeration](../tests/test_design.py)

## A predictable test-oriented allocation

The information rule approximates the locally least favorable null in the
space of **remaining means**. It uses all actual purchases for the evidence
and a separate, lightly smoothed alternative for acquisition. In each
stratum add two positive and one negative pseudocount to the observed
gains, with mean $\mu_h$ and population variance $v_h$ of this empirical
law. Denote the observed sign total by $g_h$, the observed count by $m_h$,
and the remaining size by $R_h$. If
$G=\sum_h(g_h+R_h\mu_h)\le0$, use the variance allocation. Otherwise find
displacements from the favorable plug-in model to a feasible null boundary:

$$
\min_{0\le d_h\le 1+\mu_h}
\sum_h (m_h+1)d_h^2/(2v_h),\qquad \sum_hR_hd_h=G .
$$

The weights penalize large changes to a well-measured, low-variance mean.
The quadratic is a local approximation to the cost of a mean displacement.
For one convex constraint the solution is
$d_h=\min(1+\mu_h,\lambda R_hv_h/(m_h+1))$. Solve the linear equation in
$\lambda$, clip any saturated coordinates, and redistribute the remainder.
A completed stratum has zero displacement. If every possible continuation
already has strictly positive total gain, no null is feasible; capping both
coordinates still defines a predictable acquisition score, and the certifier
can exclude the null by support alone.

For each affordable stratum with candidate null mean $b_h=\mu_h-d_h$, the
factor $1+\gamma(Z-b_h)$ has mean at most one for a law with mean at most
$b_h$. Its expected log under the plug-in alternative is bounded below by
$\gamma d_h-\gamma^2(v_h+d_h^2)$ for $0\le\gamma\le1/4$, because
$\log(1+x)\ge x-x^2$ on $[-1/2,1/2]$. Set
$\gamma_h=\min(1/4,d_h/[2(v_h+d_h^2)])$. Acquire the stratum with the
largest lower bound divided by its label price. This calculation, including
ties, uses rational arithmetic. The proxy null and stakes select the next
purchase only. Certification continues to test all compatible null
compositions under the actual random design. The rule optimizes a
one-step lower bound using a quadratic surrogate for the binding null.
A subsequent purchase can change that null, the remaining budget and the
set of affordable actions; this derivation gives no guarantee of optimal
finite-horizon power.
