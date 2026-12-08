# Auditing a policy change on one finite batch

## What a label buys

Two frozen policies each accept $q>0$ IDs. Let $R_i$ be the fraction of
accepted predictions that are wrong. Shared accepted IDs with the same
prediction cancel. A shared ID with different predictions contributes one
unit to $S$. Pair each outgoing ID with an incoming ID in a frozen order to
form $P$. Write $s=|S|$, $r=|P|$ and $Z=$ old error minus new error for a
whole unit. The identity

$$q(R_0-R_1)=\sum_{S}Z+\sum_{P}Z=D_S+D_P$$

holds for every labeling and every such matching. Each $Z$ is $-1,0,+1$.
A binary singleton has no zero outcome. An exchange requires two labels.
A census costs $s+2r$ and gives the exact decision, including retention at
a tie. Matching matters for the power of a sample and for partial updates.

The guarantee concerns one candidate and this batch. Freeze the maps, class
domain, matching, budget, allocation and test before purchases. Draw a rank
uniformly below $(s+r)!$. Its two low-order factorial ranks give independent
uniform within-stratum permutations. Its remaining rank chooses one of the
$\binom{s+r}{s}$ interleavings uniformly. Together they encode a uniform
pooled permutation. The allocation may see past purchases and unit prices.
Keep future draws hidden. A saved hexadecimal rank reproduces the draw.

## Which information to use

Think of shuffling all changed units face down. A card costs one or two
labels. With one label left, stop before turning over the next card. Its
price can predict its gain perfectly and the card is still a uniform draw
from the remainder. An anytime test of the combined gains can use this
stopping rule. Choosing which pile to draw from changes the draw law.
The stratified test then has to allow every way the two piles could add to
a nonpositive total. If it ignores how often zeros occur, it can explain
away observed gains by putting many unseen losses in the other pile, even
after drawing an unusually large number of zeros there.

| Choice | Where the evidence comes from | What it gives up |
| --- | --- | --- |
| One terminal look | A sharp conditional upper tail, using the entire level at the planned endpoint | Savings from a favorable early sequence |
| Uniform pooled sign process | One predictive law for the signs in the combined urn, checked after every purchase | Freedom to choose the next stratum and much of the information in price or zero frequency |
| Stratified sign process | Separate sign bets and support restrictions, with a joint null allowing gains in one layer to offset losses in the other | Evidence against implausible discordance frequencies |
| Stratified full histogram | Predict signs and the appearance of zeros jointly. The symmetric and rate-aware tests use the same null likelihood | Capital spent learning the discordance frequency |
| Equal mixture of neutral and rate-aware capital | At least half the larger component capital at each look | A component which just crosses on its own may fail in the mixture |

**A discrete endpoint can leave level unused.** At level $1/20$, after 8
of 16 exchanges with no observed zeros, the ordinary upper tail is $283/4290$
at six positives and $1/198$ at seven. The endpoint requires at least seven.
The one-sided sign process crosses if the first five are positive or at least
seven of the eight are positive. It keeps every endpoint success. With ten
positives in the population, histories that start with five positives and end
with only five or six contribute another $1/143+15/572=19/572$ probability.
At the balanced null, those extra histories also spend $14/1287$ probability.
Equal nominal level therefore permits different power on this alternative.

| Population $(+,-,0)$ | Exchanges affordable | Symmetric anytime | Directional anytime | Terminal |
| --- | ---: | ---: | ---: | ---: |
| $(8,8,0)$ | 8 | $1/1430$ | $41/2574$ | $1/198$ |
| $(10,6,0)$ | 8 | $3/286$ | $53/572$ | $17/286$ |
| $(6,1,9)$ | 10 | $1277/11440$ | $3/22$ | $213/572$ |

On the moderate example, changing only the old sign prior gives $15/572$.
Changing only the zero bet gives $3/44$. With all 16 positive, approvals need
7, 5 and 8 exchanges respectively. A rule is free to wait until the endpoint.
The real constraint comes from a requirement to approve *particular* early
paths. [Exact power and frontier](../tests/test_power.py)

**Why stratification can reverse the result.** In one urn with $T>0$
discordances and $K$ positives, $D\le0$ requires $K/T\le1/2$ for every
$T$. In two strata the null is $2K_S-T_S+2K_P-T_P\le0$. The *numbers* of
discordances matter. A test that bets only on signs can allow the unsampled
part of one layer to be almost entirely discordant and the other almost
entirely zero. The observed zero counts constrain support but carry no
likelihood penalty for how rarely they would arise. A favorable-only sign
predictor can also lose on a negative stratum of a beneficial change.
The guarded sign prior retains a fixed share of two-sided predictive mass.

**Deployment choice.** A whole-policy certificate concerns the full sum.
Buying every unit in a predeclared prefix gives the exact gain of that prefix.
Selecting the earliest best *completed* prefix, including length zero, gives
a label-selected hybrid with known gain on this batch. Selecting among
partially observed prefixes requires simultaneous inference, as proved below.
These actions preserve $q$ because every exchange is indivisible.

## Proofs

### Uniform pooled draws with observable prices

Fix the entire population of marked units $(c_u,Z_u)$, with prices one or two.
Let $C_t$ be the cost of the first $t$ units in its uniform permutation, and
$\mathcal G_t$ the purchased history including their prices. With exhaustion
at $N=s+r$, for $t<N$ the event $\{\tau\le t\}$ is exactly $\{B-C_t<2\}$.
This covers $B<2$ before the first purchase. Given the observed IDs the next
unit is uniform on the remainder. Even when only prices and gains are
observed, each compatible set of remaining IDs has the same remaining sign
counts. If the original count of category $j$ is $n_j$, its next probability
is $(n_j-a_j)/(N-t)$, with $a_j$ observed. Prices and gains may be perfectly
correlated across units.

A gain-only test supermartingale thus satisfies the same one-step inequality
in the price-enlarged filtration. More generally, take any gain-only
e-process valid at all gain stopping times under each pooled null. Independently
permute the marked identities within each sign and attach the next identity
from that list whenever the sign occurs. The independent lists and uniform
sign word generate exactly the marked permutation. Conditional on the lists,
every marked stopping rule becomes a gain stopping rule. Integrating the
stopped-expectation bound proves the lifting claim. A predictable choice to
sample a particular stratum changes the sampling law and requires the
stratified construction below.

### A single pooled sign test

Write $(a,b,z)$ for observed positive, negative and zero counts and $h=a+b$.
Given a discordant purchase in urn $(T,K)$, its positive probability is
$(K-a)/(T-h)$ when $T>h$. Replace that conditional law with the posterior
predictive from a uniform prior on $[1/2,1]$, leaving the zero probability
unchanged. A zero has factor one. Summing the predictive probabilities on the
true null's support bounds the expected next likelihood-ratio factor by one.
Ordered sign likelihoods can be multiplied by $\binom{h}{a}$ on both sides.
The resulting alternative and null histogram masses are

$$
Q_+=2\binom{h}{a}\int_{1/2}^1 p^a(1-p)^b\,dp
=\frac{\sum_{j=0}^{a}\binom{h+1}{j}}{(h+1)2^h},
\qquad L_0(T,K)=\frac{\binom{K}{a}\binom{T-K}{b}}{\binom{T}{h}} .
$$

The integral identity follows by differentiating the binomial partial sum
with respect to its cutoff. For the pooled test, maximize $L_0$ over
$a\le K\le T-b$, $2K\le T$, $h\le T\le N-z$. At fixed $T$ and $h>0$ the
ratio of adjacent masses reaches its upper mode at
$\lfloor a(T+1)/h\rfloor$, clipped to the permitted range. Scan compatible
$T$ with integer comparisons. Approve if the maximum is at most $\alpha Q_+$.

For binary singletons, $T\ge s+h_P$, where $h_P$ is the number of *observed*
nonzero exchanges. Restricting to these compatible urns pathwise always
retains the true null. For $s=10,r=1$, three positive singletons and one
positive exchange rule out $T=10$. The largest null mass falls from $1/42$
to $1/66$ at $T=11$, crossing the $31/1600$ cutoff. A zero-free sample alone
does not justify declaring the class domain binary. [Enumeration](../tests/test_predictors.py)

### Stratified likelihoods and the price of a neutral zero

Within each stratum sample uniformly without replacement. For a fixed
null composition, predict the next category before seeing it. The ratio of
predictive to null probability has conditional mean at most one. Multiply
the factors in the stratum chosen using the observed past. The joint capital
is a nonnegative test supermartingale for every simple joint null. Taking its
infimum over $D_S+D_P\le0$ gives a process bounded by the true null's
supermartingale. Ville's inequality controls the probability of *any*
crossing at $1/\alpha$. This also holds under uniform pooled interleaving,
by conditioning on the independent membership order. The infimum need not
itself be a supermartingale. No level is split between strata.

The symmetric Dirichlet predictor gives every observed histogram mass
$1/\binom{m+k-1}{k-1}$ for $m$ draws and $k$ categories. On a binary path
its two-category ordered mass is $(m+2)/2$ times the ternary mass. Restricting
the null support can only strengthen this improvement. The neutral test
instead uses $Q_+/L_0$ separately in each stratum. In its joint optimization
a cap $D_S\le d$ gives a monotone likelihood envelope $M_S(d)$, and the
other cap gives $M_P(-d)$. For $l\le d\le u$ the joint maximum is bounded
above by $M_S(u)M_P(-l)$. Split or prune intervals until the supremum is
determined. An actual feasible high-likelihood urn can end a failed look early.

The rate-aware predictor uses independent priors for discordance and its
conditional sign. Take $v\sim\mathrm{Beta}(1,1)$ for discordance and
$p\sim(3/4)\mathrm U[1/2,1]+(1/4)\mathrm U[0,1]$ for the positive fraction.
For $m=h+z$, its complete histogram masses are

$$
Q_r=\frac{3Q_++1/(h+1)}{4(m+1)},\qquad
L_r=\frac{\binom K a\binom{T-K} b\binom{N-T}z}{\binom N m}.
$$

The uniform beta-binomial histogram mass for $h$ of $m$ is $1/(m+1)$.
Omit that factor for binary singletons, whose discordance is deterministic.
Learning both rates can still cost two factors when $h$ grows with $m$.
The old ternary Dirichlet assigns mass $(h+1)/\binom{m+2}{2}$ to the
discordance count. Which prior pays less depends on the observed density.
The guarded sign mass is at least $1/[4(h+1)]$ and at least $3Q_+/4$.
On $h$ negative signs the half prior assigns $2^{-h}/(h+1)$ to the
observed histogram, a factor $2^{-h}$ below the full uniform sign prior. The mixture weights were chosen in the exploratory analysis.

For either full-histogram predictor, at fixed gain $d$ let $k$ be the negative
count and $w=N-2k-d$ the zero count. The null numerator is
$\binom{k}{b}\binom{k+d}{a}\binom{w}{z}$. Its adjacent ratio on positive
support is

$$
\frac{k+1}{k+1-b}\frac{k+d+1}{k+d+1-a}
\frac{(w-z)(w-z-1)}{w(w-1)} .
$$

Each factor is nonincreasing with $k$. Binary-search the mode with integer
cross-products, enforcing binary parity where applicable. Scan singleton
gains against cumulative exchange maxima up to $-d$. The two profiles need
$O((s+r+1)\log(2+\max(s,r)))$ integer comparisons and mass evaluations
per look, with additional bit costs. Ordered-path tests enumerate complete
urns independently of these reductions.

Let $E_j=\inf_\theta M^j_t(\theta)$ be the neutral or rate-aware capital.
The equal mixture $(E_0+E_r)/2$ is dominated under each true null by the
corresponding half-mixture of test supermartingales. It retains optional
stopping and gives at least $\max(E_0,E_r)/2$ at each look. That guarantee
is on capital. Approval at a fixed threshold can still be missed. Mixing
*before* minimizing also works and is pointwise at least as large, since
$\inf(f+g)\ge\inf f+\inf g$. It requires minimizing a sum of ratios at a
shared nuisance composition. The implementation mixes after minimization
to keep two exact, separable searches.

### Sharp conditional tails and scheduled looks

After a singleton census with known gain $c$, the pair null is $D_P\le d=-c$.
For a target of at least $\delta$ fewer errors set $d=\delta-1-c$. At a
fixed look of $m$ among $n$ pairs, condition on $h=a+b$ nonzeros. At fixed
discordance total $t$ and positive count $k$, $a\sim\mathrm{HG}(t,k,h)$.
Maximize the upper tail over $t$ from $\max(h,-d)$ to $n-m+h$ and
$k=\min(t,\lfloor(t+d)/2\rfloor)$ by monotonicity in successes. At every true
null this envelope dominates the true conditional p-value. The empty null
has p-value zero.

At most two tails need evaluation. When $a=0$ or $h\le d$ a nonempty
envelope is one. Otherwise $k\le t$ is inactive. When $t+d$ is odd, either
adjacent even-parity choice dominates if feasible, by adding a success or
removing a failure. Evaluate an isolated odd total directly. On the other
parity let $F(t)$ be the maximizing tail and $L=t-k$. From $t$ to $t+2$,
first add one success, then one failure. Only an old sample with $a-1$
successes can cross up on the first insertion, with probability
$(h-a+1)/(t+1)$. Only an intermediate sample with $a$ successes can cross
down on the second insertion, with probability $a/(t+2)$. Subtracting and
cancelling the binomial masses gives

$$
F(t+2)-F(t)=
\frac{\binom{k}{a-1}\binom{L}{h-a}}{2(t+1)(t+2)\binom{t}{h}}
[(t+2)(2a-h-1-2d)+d(h+1)] .
$$

Off-support masses are zero. For nonnegative slope of the bracket the
maximum is at an endpoint. For negative slope take the first feasible
parity point with nonpositive bracket, clipped to the endpoints. At $d=0$,
$a>b$, the largest even feasible total suffices when present. At
$n=10,m=h=a=6,d=4$, totals 6, 8 and 10 give $0,1/28,1/30$. The interior
maximum matters for validity. [Exhaustive tail checks](../tests/test_tails.py)

**Why the ordinary pooled terminal tail works.** With prices one and two,
a non-census endpoint spends $B-1$ or $B$. Condition on the positions and
identities of every zero, and on the within-sign identity orders. The
remaining $T$ signs form a uniform sign sequence. No two attainable terminal
pairs $(a,b)$ can have *both* coordinates strictly larger in the second
pair. It would have purchased at least two more labels from the fixed sign
lists and included all zeros encountered before the earlier pair, exceeding
the one-label range. Order terminal pairs by increasing $a$ and decreasing
$b$. Among rejecting paths let $(a_*,b_*)$ be the least pair in this order.
Every rejecting path has reached $a_*$ positives before the $(b_*+1)$st
negative. Its probability is bounded by the probability of at least $a_*$
positives in the first $a_*+b_*$ discordances. That hypergeometric tail for
the true urn is at most the computed envelope on the path attaining the
least pair, hence at most $\alpha$. Average over the conditioning. This
argument covers the single nonrandomized endpoint. It does not condition on
the random completed sample size as if it were a uniform fixed-size sample.

For one cheap negative and three expensive signs $(+,+,-)$ at $B=5$,
randomizing the tail at its boundary gives size $1/15$ at level $1/20$.
In two disjoint events of probability $1/6$ each, rejection probabilities
are $3/10$ and $1/10$. All other paths retain. Likewise, peeking at the next
price can invalidate stopped expectations. With one cheap positive and one
expensive negative, a fair one-draw capital pays two or zero. Reporting
two only on a cheap first draw and the initial one otherwise has expectation
$3/2$. [Terminal enumeration](../tests/test_pooled.py) · [Randomized boundary](../tests/test_certificates.py)

For $J$ prespecified scheduled looks, use $\alpha/J$ at each. Pair doubling
starts at eight after a singleton census. Pooled doubling starts at label
budget 16, with the no-peeking rule at every checkpoint. The scheduled
method includes the last affordable pair count when $s\le B$, and uses a
single pooled endpoint when $s>B$. Actual designs and tied endpoints
are specified in the [frozen protocol](protocol.md).

**Fixed independent stratum purchases.** For prespecified proportional counts
let $p_S(d),p_P(-d)$ be the marginal shifted tails. Under each null rectangle
these are independent superuniform p-values. Put $t=\alpha/4$ and
$u=t+\sqrt{\alpha-2t+t^2}$. Reject if $\min p_h\le t$ or $\max p_h\le u$.
The lower rejection set has area $2t-t^2+(u-t)^2=\alpha$ for independent
uniforms, an upper bound for superuniforms by quantile coupling. Require
rejection for every split $|d|\le\min(s,r)$, covering every joint null.
If either stratum is censused, use its exact offset at the full level.
The interval where both p-values exceed $t$ is found by monotonicity and
binary search. Check its two endpoints against $u$ by squaring exactly.
For $s=12,r=2,B=10$ the fixed and pooled powers are $1/15,5/143$ with
eight singleton and zero pair positives, and $0,21/572$ with six and two,
respectively. All units here have nonzero sign. [Exact comparison](../tests/test_design.py)

### Power, allocation and partial actions

For the 16-pair example, compare the simple zero-free null with eight
positives to the alternative with ten at horizon eight. The likelihood
ratio increases with terminal positive count $a$. Randomizing at six
positives after rejecting larger counts yields maximum power $699/2912$
at size $1/20$ for these two simple populations. Requiring adoption after
$k$ initial positives spends null probability $\binom8k/\binom{16}k$.
At each terminal $a$ subtract the already-rejected fraction
$\binom ak/\binom8k$ and spend the rest on the largest likelihood ratios.
The maxima at $k=5,4$ are $7353/32032,5757/32032$. At $k=3$ the required
null event already costs $1/10$. These are upper bounds for any procedure
also valid for the full composite null.

For stratum size $N_h$, price $c_h$, finite-population variance $V_h$ and
fixed count $m_h>0$, the unbiased total estimate has variance
$\sum_h N_h^2V_h(1/m_h-1/N_h)$. Its one-draw variance reduction per label
is $N_h^2V_h/[c_hm_h(m_h+1)]$. The variance allocator regularizes with
one positive and one negative sign and ranks strata using denominators
$c_h(m_h+1)(m_h+2)$. These observations never enter the evidence.

The information allocator estimates the remaining mean $\mu_h$ and variance
$v_h$ with two positive and one negative pseudo-observation. Let $R_h=N_h-m_h$,
$g_h$ be observed gain, $G=\sum_h(g_h+R_h\mu_h)$. Use variance allocation
when $G\le0$. Otherwise project the estimated means onto a feasible null by
minimizing $\sum_h(m_h+1)d_h^2/(2v_h)$ subject to $\sum_hR_hd_h=G$ and
$0\le d_h\le1+\mu_h$. The interior solution scales as $R_h v_h/(m_h+1)$.
Clip saturated coordinates and redistribute. An impossible null saturates
all remaining coordinates. Set $\gamma=\min(1/4,d_h/[2(v_h+d_h^2)])$.
The score $[\gamma d_h-\gamma^2(v_h+d_h^2)]/c_h$ bounds expected one-step
log growth under the estimated alternative against that fitted mean.
This follows from $\log(1+x)\ge x-x^2$ on $[-1/2,1/2]$.

For a known alternative histogram and a fixed certificate, the actual
finite-horizon optimum follows Bellman's recursion. At state $x$, assign
value one after approval, zero on exhausted nonapproval. Otherwise maximize
$\sum_z (N_{hz}-n_{hz})V(x+e_{hz})/(N_h-m_h)$ over affordable strata.
Backward induction optimizes over predictable allocations for *that*
alternative. At $s=r=8$, budget 10, strata with seven and five positives,
the information rule attains the oracle power $15/112$ when the cheaper
stratum is stronger. Reversing the strata gives $3/224$ against the oracle's
$25/224$. Pseudocounts, projection and ties affect purchases only.
[Finite-horizon calculation](../experiments/allocation_oracle.py)

For a family of $J$ frozen prefixes, project the randomized purchases onto
each prefix. Within a stratum its relative member order is uniform and
independent of the membership pattern and complement order. Conditioning on
the latter permits the same predictable allocation and optional stopping
argument for that prefix. A level $\alpha/J$ for each incomplete member
controls any false adoption across the family. Every completed member
has a known sum. An additional eligible full switch must also be covered.
A deterministic prefix census alone supplies no random sample of the unseen
suffix. [Familywise checks](../tests/test_prefix.py)

**Bounded losses.** For frozen rational gains in $[-1,1]$, a stratum null
with total at most $T$ bounds the next mean by $b=\min(1,(T-g)/(N-m))$.
A compatible null has $b\ge-1$. The factor $1+\lambda(Z-b)$ is nonnegative
with conditional expectation at most one for predictable $0\le\lambda\le1/2$.
Use $1/4$ or the clipped ratio $(1+\sum_{i<t}x_i)/(4+\sum_{i<t}x_i^2)$
of past residuals $x_i=Z_i-b_i$. Cover $[-s,s]$ by finitely many intervals
$[l,u]$, combine capitals for upper totals $(u,-l)$ and take the minimum.
An incompatible rectangle drops out by support. At a census decide exactly.
This standalone calculation is available in [bounded.py](../src/knowwhen/bounded.py).

Waudby-Smith and Ramdas develop finite-population confidence sequences.
Spertus, Sridhar and Stark study sequential stratified tests using products
and unions of intersection hypotheses. The price-stopped designs, integer
reductions and numerical comparisons above specialize these ideas to frozen
policy differences. [Finite-population confidence sequences](https://proceedings.neurips.cc/paper/2020/hash/e96c7de8f6390b1e6c71556e4e0a4959-Abstract.html) · [Sequential stratified inference](https://arxiv.org/abs/2409.06680v5)
