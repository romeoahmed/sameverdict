# Certifying finite-batch policy updates

## Target, information and cost

Freeze one finite batch, its unknown labels, two deterministic prediction maps
and acceptance sets of the same size $q>0$. Use zero-one loss $e_a(x)$ under
policy $a$. Common accepted IDs with identical predictions cancel. Let $S$
contain the other jointly accepted IDs, and $P$ any frozen matching of the
equally many old-only and new-only IDs. Then

$$
q(R_0-R_1)=D_S+D_P
=\sum_{x\in S}[e_0(x)-e_1(x)]
+\sum_{(o,i)\in P}[e_0(o)-e_1(i)].
$$

Each term is $-1,0,+1$. A binary prediction disagreement excludes zero;
in multiclass classification both predictions can be wrong. Each ID belongs to
at most one unit. Thus a census costs $s+2r$ labels, for $s=|S|,r=|P|$.
The executor takes a census whenever affordable and approves exactly for a
positive total, including retention when the difference is empty.
Pairing affects partial policies and sampling power. The complete sum is
invariant to matching. A cross-model exchange deploys the candidate class on
the incoming ID; a shared change deploys it on that same accepted ID.

The error guarantee is over the audit randomization conditional on frozen
inputs and fixed outcomes. The auditor sees only past purchases, the
unlabeled plan and balance. The sampling device privately holds two uniform
permutations. Uniformly drawing one integer below $(s+r)!$ supplies independent
uniform Fisher–Yates digits in both strata and an independent uniform rank
among the possible stratum interleavings. The within-stratum digits occupy
the low-order part of the rank. This representation also supplies a uniform
pooled permutation for a terminal two-price design. A saved
rank replays that draw. Searching ranks for a favorable audit, exposing
future indices to the allocation rule, or changing the plan after purchases
changes the design. No assumption on independent labels or absence of
covariate shift is needed on this batch. A later batch has its own risk.

## What a two-price terminal budget actually does

Pool the frozen units in a single uniform permutation. At each step draw
the next unit only if the remaining budget is at least two. At termination
use the ordinary **nonrandomized one-sided** signed hypergeometric p-value
once. Against $D\le0$, this particular terminal test controls type I error,
even though its sample size $M$ and observed stratum mix are dependent.
Conditioning on $M=m$ as though the sample were simple random is invalid.
The following direct ordering argument supplies the missing justification.

Fix any null population. Write $T$ for the total number of nonzero gains
and $K$ for its positive count. Condition on the positions and identities
of every zero in the pooled permutation and on the within-sign orders of
the positive and negative identities (hence their costs). By uniform
permutation symmetry the remaining sequence of signs is uniformly drawn
from the $T$ signs with $K$ positives. This is a proof device only. The
audit need not know these latent classes.

If the budget exceeds the full census cost by at least one, every order
finishes the census. For a smaller positive budget, every terminal path
has cost $B-1$ or $B$, even if it ends in a census. Zero budget gives no
observations. Consider two attainable terminal count pairs $(a,b)$ and
$(a',b')$ in this conditional experiment. They cannot satisfy *both*
$a'>a$ and $b'>b$. The larger pair would include one more item in each
of the two fixed within-sign orders, costing at least two extra labels.
It must include every previously counted zero: its number of discordant
draws is strictly larger, and the positions of zeros have been fixed.
Thus its cost would exceed the smaller terminal cost by at least two.

Order terminal count pairs by increasing $a$ and decreasing $b$. The
preceding exclusion makes this a total order (ties in either coordinate
are harmless). For a nonempty set of rejecting paths, its least count
pair $(a_*,b_*)$ belongs to a rejecting path, with terminal size $m_*$
and $h_*=a_*+b_*$. This point is fixed **in the conditional experiment
over all possible paths**. For that path, the true composition is one of
the nulls in the computed envelope, giving

$$
\Pr\{\mathrm{HG}(T,K,h_*)\ge a_*\}
\le p(a_*,b_*;m_*,N)\le\alpha.
$$

On every rejecting path, at least $a_*$ positives arrive before the
$(b_*+1)$st negative. Equivalently, the first $h_*$ discordant signs
contain at least $a_*$ positives (extend the order after stopping if
needed). Its conditional probability is the left side above. Averaging
over the conditioning proves the bound. At a nontrivial level $a_*=0$
cannot reject under a true null. The same argument applies to the
nonrandomized shifted upper-tail envelope under its stated integer null.

The two-price terminal rule and single inspection matter. The proof
does not authorize stopping at earlier favorable p-values or accepting
the next item selectively after seeing its price. Deciding at time $t$
by reading the price of item $t+1$ need not be a stopping time in the
observed-prefix filtration. It neither justifies an optional-stopping
argument nor, by itself, proves that a particular procedure inflates
size. A simultaneous time-uniform bound for a fixed target, if already
proved for the pooled design, still bounds its crossing at any displayed
index by set inclusion. Conditioning on future prices changes the law
and requires its own argument. For example, let the next of two uniformly
ordered units be cheap with gain $+1$ or expensive with gain $-1$. The
one-step capital starting at one and ending at two or zero is fair. With
one label left, retrospectively reporting the post-draw capital only on
the cheap outcome, and the initial capital otherwise, has expectation
$3/2$. This directly exhibits the failure of the stopped-expectation argument.

For a counterexample with a different fixed-look test, take one cheap negative
and three expensive units with signs $+,+,-$, and budget five. At a fixed
$m$ use the exact randomized upper tail $P(X>a)+U P(X=a)$ with independent
uniform $U$ and $X$ hypergeometric for two positives among four units.
It is uniform at each fixed size on this balanced null. Two expensive positives
first have probability $1/6$ and conditional rejection probability $3/10$
at level $1/20$. The cheap unit among the first two with both other observations
positive among the first three has probability $1/6$ and rejects with
probability $1/10$. Other paths do not reject. Terminal size is thus
$1/15>1/20$. This does not contradict the nonrandomized terminal result;
a randomized boundary can reject without its ordinary upper tail being below
the threshold. [Randomized counterexample](../tests/test_certificates.py) ·
[Enumeration of ordinary terminal tails](../tests/test_pooled.py)

## Joint certificate for a frozen change

Generate independent uniform random permutations **within** strata. Select an
affordable stratum using the observed history, then reveal its next unit.
Suppose its population vector $v$ gives counts of the possible gain categories,
and $n$ gives the observed counts. Under this simple null the next gain has
probabilities $p_j=(v_j-n_j)/(N-m)$. Use the predictive alternative
$u_j=(1+n_j)/(k+m)$ for $k$ possible categories. Multiply by $u_j/p_j$ for
the observed category in the selected stratum. Conditional on the history and
the chosen stratum the expected factor is
$\sum_{j:p_j>0}u_j\le 1$. Paths inconsistent with a null can discard it.
The product across strata thus starts at one and is a nonnegative test
supermartingale under that particular null. Predictable interleaving changes
neither this conditional calculation nor the cost accounting.

Let $E_t$ be the **infimum** of these products over null population pairs
with total gain at most zero, taking an empty infimum as infinity. For every
true null, $E_t$ is pointwise bounded by its corresponding supermartingale.
Ville's inequality then gives $P(\exists t:E_t\ge 1/\alpha)\le\alpha$,
including every budget-feasible stopping time. This domination establishes an
e-process; it does not require the infimum itself to be a supermartingale.
There is no division of alpha between strata. Binary shared disagreements use
$k=2$ and include only feasible two-category populations. There is a pointwise tightening for the specific
predictive law used here. On a singleton path of length $m_S$ without zeros,
the two-category **ordered** predictive likelihood is $(m_S+2)/2$ times the
three-category likelihood. Restricting the null to zero-free singleton
populations can only decrease the maximized ordered null likelihood. Thus the
binary evidence is at least $(m_S+2)/2$ times the ternary evidence on the
same path (with an impossible null certified directly). With identical draws
and looks it passes no later when the ternary version passes. This relies on
the binary domain having been fixed before observing any labels. Model-comparison audits implement a
stratified union-of-intersections construction already studied in sequential
inference. The particular integer profile below follows from the specified
predictive probabilities. [Spertus, Sridhar and Stark, abstract, v5](https://arxiv.org/abs/2409.06680v5)

### Exact profile

For each stratum the likelihood ratio on the ordered draws equals the ratio
on their histogram by exchangeability. Its numerator on histograms is
$1/\binom{m+k-1}{k-1}$ (multiply the predictive probabilities, then multiply
by the multinomial coefficient). Its denominator is
$\prod_j\binom{v_j}{n_j}/\binom Nm$. Maximize the product of denominators
subject to the joint null, with all observations feasible. At a fixed gain
$d$, write $(v_-,v_+,v_0)=(h,h+d,N-2h-d)$. The feasible interval is
$\max(n_-,n_+-d)\le h\le\lfloor (N-d-n_0)/2\rfloor$. Each binomial
factor as a function of its upper argument is log-concave on positive
support: $\binom{u+1}{a}/\binom ua=(u+1)/(u+1-a)$ decreases in $u$.
Its log-concavity persists on an arithmetic progression and under reversal.
The product is log-concave in $h$. Compare adjacent integer masses in a
binary search to find a maximum, including plateaus. For binary observations
the only allowed $h$ makes $v_0=0$ and has the required parity.

Profile every feasible integer gain once per stratum. Scan $d_S$ downwards,
maintaining the maximum paired profile over $d_P\le-d_S$ as this set grows.
This gives exactly the joint maximum in linear time *after* profiling, with no
endpoint assumption on the outer gain. A single look costs
$O((s+r+1)\log(2+\max(s,r)))$ combinatorial mass evaluations and $O(s+r+1)$
profile entries. Large-integer bit costs and repeated looks are additional.
The implementation uses exact integer binomials and rational thresholds;
large-cohort throughput remains an empirical question.

## General bounded losses

For asymmetric losses with gains normalized to $[-1,1]$, freeze the loss,
normalization and policies before any queries. Equal loss on an observation
may cancel exactly; a prediction agreement alone cancels only when it entails
equal loss. The signed-category likelihood applies specifically to signed unit
gains. For general rational gains, consider a stratum of size $N$ with null
total at most $T$. After $t<N$ draws with sum $h$, the remaining conditional
mean is at most $b=\min(1,(T-h)/(N-t))$. A compatible null has $b\ge-1$.
The nonnegative factor $1+(Z-b)/4$ has conditional expectation at most one.
Discard an upper bound when $h-(N-t)>T$, since its population is impossible.

For joint inference, cover $[-s,s]$ by finitely many preselected closed
intervals $[l,u]$. On each interval use the product of the two betting
capitals for upper bounds $D_S\le u$ and $D_P\le-l$. Every true null lies
in one of these rectangles. Their minimum therefore obeys the same crossing
bound. Checking only grid **points** would miss intermediate nulls. Wider
rectangles can reduce power. At a census take the exact sum. The code uses
equal-width rectangles. The optional predictable stake and its constraints
are described with the [directional test](theory-directional.md). This gives an explicit finite computation even for continuous
null parameter ranges. The bounded finite-population confidence-sequence
literature supplies alternative betting and concentration constructions.
[Waudby-Smith and Ramdas, NeurIPS 2020](https://proceedings.neurips.cc/paper/2020/hash/e96c7de8f6390b1e6c71556e4e0a4959-Abstract.html)


## A sharp fixed-look test after a stratum census

Suppose the singletons have been fully labeled with observed gain $c$.
For a strict improvement the pair null is $D_P\le d=-c$. To certify at
least $\delta$ integer errors avoided, use $d=\delta-1-c$. Condition on
the initial census and the remaining frozen design. Among $m$ uniform
pair draws from $n$ pairs, let $a,b$ be the observed positive and negative
counts, $h=a+b$. Fix the unknown pair-population discordance $t$ and positive
count $k$. Given $h$, the positive count has the hypergeometric law
$\mathrm{HG}(t,k,h)$. Feasible discordance totals range from $h$ to
$n-m+h$, and the composite null imposes $2k-t\le d$.

For any fixed $t$, upgrading one failure to a success can only increase
the upper tail. Thus use $k=\min(t,\lfloor(t+d)/2\rfloor)$ and omit totals
with $k<0$. The maximum of the resulting tails is the *sharp envelope of
these conditional upper tails*. At the true null composition it dominates
a superuniform p-value, conditionally on every attainable $h$. This does
not assert optimality over all tests. An empty feasible null gives zero.
A census gives exactly zero or one.

**At most two tail evaluations suffice, but the v1 endpoint does not
generalize.** With $n=10,m=h=a=6,d=4$, the boundary totals $6,8,10$
have tails $0,1/28,1/30$. The interior total 8 maximizes the null tail.
Using only 10 would give conditional size $1/28>1/30$ at level $1/30$
when $t=8,k=6$ and $h=6$.

Here is the reduction used by the implementation. Write $F(t)$ for the
tail at the maximizing $k$. Set $l=\max(h,-d)$, $u=n-m+h$.
Handle the empty domain first. For $a=0$ or $h\le d$ the sharp envelope
is one. Otherwise the cap $k\le t$ is inactive. On the parity class with
$t+d$ odd, the population has one more failure than at the preceding
total, or one fewer success than at the following total. Coupling by random
priorities shows that either feasible neighbor dominates. If the only
feasible total has this parity, use it directly.

On the remaining parity class let $k=(t+d)/2$, $L=t-k$. Passing from
$t$ to $t+2$ adds one success and one failure. Adding a success increases
the tail only when an old sample with $a-1$ successes has a failure
replaced, with probability $(h-a+1)/(t+1)$ given its count. Adding a
failure next decreases it only when the intermediate sample with $a$
successes has a success replaced, with probability $a/(t+2)$. Taking
their difference and canceling binomial coefficients gives

$$
F(t+2)-F(t)=
\frac{\binom{k}{a-1}\binom{L}{h-a}}
 {2(t+1)(t+2)\binom{t}{h}}
\big[(t+2)(2a-h-1-2d)+d(h+1)\big].
$$

Binomial coefficients outside support are zero. This identity consequently
covers plateaus at the support boundaries. If the affine bracket has
nonnegative slope, its sign can only change from negative to positive, so
one of the two feasible parity endpoints maximizes the tail. If its slope
is negative, take the first parity-compatible total with nonpositive
bracket, clipped to the endpoints. When the bracket is zero both adjacent
totals tie. All rounding, sums of counts and final comparisons can be done
with integers or rational numbers. The number of tails is bounded; summing
one tail still costs up to $O(h)$ integer mass terms. At $d=0,a>b$ the
bracket is nonnegative and the largest even feasible total recovers the
original endpoint result, including its possible ties.

For homogeneous unit cost $w$, freeze the distinct doubling looks
$8,16,\ldots$ below $M=\min(n,\lfloor B/w\rfloor)$, then include $M$
itself if positive. With $J$ looks, testing each at $\alpha/J$ controls
the probability of any false adoption by the union bound; a census can
instead decide by its known total directly. An empty schedule makes no
statistical decision. This correction is across *times* in the fixed-look
baseline, separate from the composite-null construction across strata.


## Allocation under heterogeneous prices

For fixed stratum sample counts $m_h>0$, simple random sampling within each
stratum gives an unbiased total estimator $\sum_h N_h\bar Z_h$. Let
$V_h$ be the finite-population variance with denominator $N_h-1$
(zero for singletons). Independence of permutations gives variance

$$
\sum_h N_h^2 V_h(1/m_h-1/N_h).
$$

At a continuous interior optimum under $\sum_h c_hm_h=B$,
differentiation yields $m_h\propto N_h\sqrt{V_h/c_h}$, with exhausted strata
capped and the balance reallocated. For one more observation at fixed counts,
the variance decrease per label is $N_h^2V_h/[c_h m_h(m_h+1)]$.
This is an oracle criterion for estimating a total. It neither proves minimum
expected cost of a test nor preserves unbiasedness of a stopped sample mean.

The implemented predictable allocation uses one artificial positive and one
negative sign in estimating the variance (these never enter the evidence).
For $m$ purchases with sign sum $g$ and squared-sign sum $a$, it estimates
variance by $(a+2)/(m+2)-(g/(m+2))^2$. Rank the affordable, nonexhausted
strata by $N_h^2$ times this variance divided by $c_h(m+1)(m+2)$, choosing
the singletons at ties. The regularization also defines the first draw.
For a specified alternative and point null the expected log likelihood-ratio
increment is instead a conditional KL divergence: summing
$p(z)\log[p(z)/p_0(z)]$ over the next outcomes and dividing by $c_h$
gives an oracle **one-step** information criterion. A composite null can
change its least favorable composition after each purchase. Neither local
criterion gives universal optimal power. The scheduled comparator spends on the singleton census first when affordable.
Otherwise it uses the pooled two-price terminal design proved above.

## Decisions, looks and prefix selection

1. **Whole switch.** Freeze the complete challenger and adopt only with evidence
   against $D_S+D_P\le0$, or after an improving census. A scheduled test and
   a time-uniform test can target the same action.
2. **One fixed prefix.** Freeze both the unit order and a prefix before buying
   labels. Purchase every unit in that prefix and deploy its specified changes
   exactly when their sum is positive. This is a deterministic decision after
   the census with zero probability of adopting a nonimproving prefix.
3. **Best completed prefix.** After complete purchases in a frozen order, the
   sum for every completed prefix is known exactly. Include the zero prefix,
   and take the earliest maximum. The returned hybrid was chosen using
   deployment labels; its exact gain applies only to those changes on this
   batch. Shared predictions and entire exchange pairs are the atomic changes,
   so acceptance count is preserved even for a hybrid.
4. **Selection among partially observed prefixes.** Freeze a family of $J$
   prefixes before acquiring labels. Reuse the observations from the whole
   policy's randomized audit. In each stratum the relative order on a fixed
   subset is a uniform permutation independent of the membership pattern and
   the relative order of its complement. Condition on those ancillary orders
   and patterns, leaving the within-prefix permutations random. Predictable
   interleaving and termination therefore preserve the prefix e-process bound.
   Test each prefix at $\alpha/J$; the union bound controls **any** false
   certification across the family, even when prefixes overlap. Every fully
   observed prefix can be decided exactly. The caller may choose among the
   certified prefixes. If the full switch is also eligible, include it in
   that family or allocate it a share of the total error budget. The projected
   sign test depends only on counts. Deterministically revealing a preferred
   prefix and treating its initial segment as a random sample would change its
   null distribution.

The scheduled comparator decides immediately after the singleton census if
$[c-r,c+r]$ already fixes the sign decision. Otherwise it includes the last
affordable look. It spends its
level only across predeclared times; the joint method pays for flexibility
through its predictive likelihood and composite-null profile. A time-uniform
claim alone gives no ranking of power. For a concrete comparison take 16
pairs, no singletons, 16 labels and $\alpha=1/20$. The schedule has one look
at eight pairs. If all gains are positive the joint test first passes after
seven pairs, saving two labels with the same decision. With ten positive and
six negative pairs, enumeration of the first eight signs gives approval
probabilities $3/286$ (joint) and $17/286$ (scheduled). A method can save
labels on a strong alternative yet lose fixed-budget power on a weaker one.
With mixed prices, the two procedures can additionally spend on different
strata. Report that design effect separately from the effect of checking
more often. [Exact enumeration](../tests/test_power.py)

## Prior work and scope

Waudby-Smith and Ramdas give time-uniform inference under sampling without
replacement, including prior-to-posterior ratios and bounded means.
Spertus and Stark use products of stratum test supermartingales and a
union of intersection nulls in stratified audits. These are direct precedents
for the joint construction. Learn then Test frames selection among candidates
as multiple testing in a different risk-control setting. The derivations here
specialize finite-population inference to frozen policy differences, unequal
label prices and explicit deployment actions. The shifted-tail reduction is
proved here; no priority claim follows from this source check.
[Finite-population confidence sequences](https://proceedings.neurips.cc/paper/2020/hash/e96c7de8f6390b1e6c71556e4e0a4959-Abstract.html) ·
[Stratified union-intersection tests](https://link.springer.com/chapter/10.1007/978-3-031-15911-4_7) ·
[Learn then Test](https://arxiv.org/abs/2110.01052)


## Choosing the next purchase for power

The [directional sign test](theory-directional.md) gives the new betting law,
its finite-population reference and exact limits on eight-pair power. The
[design comparison](theory-design.md) specifies the information allocation,
pooled terminal baseline and fixed-stratum test. Both allocations can be
benchmarked against an exact finite-horizon power ceiling.

Fix an alternative histogram in each stratum, budget and certificate. At an
observed histogram state $x$, set $V(x)=1$ if the certificate has crossed and
$V(x)=0$ if it has not crossed and no purchase is affordable. At other states,

$$
V(x)=\max_{h:c_h\le B_{\rm left},n_h<N_h}
\sum_z \frac{N_{hz}-n_{hz}}{N_h-n_h}V(x+e_{hz}).
$$

The optimal continuation can be chosen separately for each observed successor.
Backward induction therefore proves optimality among all predictable stratum
allocations for **this** certificate, horizon and alternative. Randomizing
between choices cannot improve their maximum. For a specified rule, replace
the maximum with its chosen stratum to obtain exact power. The value function
uses the true composition to design an oracle and gives an attainable upper
bound for that alternative. A deployment allocator has no access to this
composition. Storage grows with the product of the feasible histogram-state
counts. These small calculations motivate the field comparison.

Both strata below have eight units. The first two rows use seven positives
and one negative in S, five positives and three negatives in P. The last two
interchange these compositions. There are no zeros and the declared domain
permits zero. The level is 1/20. Entries are exact approval probabilities for
the directional test, integrating over every possible draw.

| Stronger stratum | Budget | S first | Proportional | Variance | Information | Oracle |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| S | 10 | 0 | 25/224 | 5/56 | 15/112 | 15/112 |
| S | 14 | 5/7 | 67/224 | 19/56 | 75/224 | 5/7 |
| P | 10 | 0 | 25/224 | 5/112 | 3/224 | 25/224 |
| P | 14 | 0 | 13/32 | 23/112 | 23/64 | 25/56 |

At budget ten the information rule attains the oracle on the shared-led
alternative. Interchanging the two compositions leaves it with 3/224 against
an available 25/224. At budget fourteen census proximity changes the optimal
continuation. A one-step expected-growth criterion and a terminal crossing
objective can prefer different purchases even on the same observed history.
The executable also includes zero-rich cases.
[Exact allocation calculation](../experiments/allocation_oracle.py)
