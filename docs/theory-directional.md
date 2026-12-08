# Predicting signs under a finite label budget

## A one-sided process that can abstain on zeros

Consider one frozen stratum of size $N$. Let $T$ be the population count of
nonzero gains and $K$ its positive count. After observing $a$ positive,
$b$ negative and $z$ zero gains, write $h=a+b$. Conditional on the next
gain being nonzero under this particular urn, the positive probability is
$(K-a)/(T-h)$ whenever $T>h$. The audit can retain the urn's own probability
for a zero and replace only the conditional sign prediction. Choose a single
prior $p\sim\mathrm{Uniform}[1/2,1]$ per stratum before sampling. Use its
posterior predictive probability for the next nonzero sign, with likelihood
$p^a(1-p)^b$. The prior is a betting choice. The true signs can have any
composition and need not be IID.

A zero has factor one. For either sign use predictive sign probability divided
by its conditional urn probability. Conditional on any past and an affordable
chosen stratum, the expected factor is at most one: on nonzero outcomes sum the
predictive probabilities on the null's support, and on the zero outcome retain
the null probability. If all remaining units have zero gain, the factor is one
almost surely. A purchase incompatible with the urn rules it out. The
likelihood-ratio product is therefore a test supermartingale for each fixed
joint null even under predictable stratum selection. The infimum across
$D_S+D_P\le0$ is dominated by the product for the true null.
Ville's inequality establishes the crossing guarantee at the whole level
$\alpha$. This argument uses the indicator of nonzero gain only **after**
making the purchase. Every zero costs its full label price.

For computation multiply both ordered-path likelihoods by $\binom{h}{a}$.
Integration over the positive half and the integer beta-binomial identity give

$$
Q(a,b)=2\binom{h}{a}\int_{1/2}^1p^a(1-p)^b\,dp
=\frac{\sum_{j=0}^a\binom{h+1}{j}}{(h+1)2^h},
\quad
L(T,K)=\frac{\binom{K}{a}\binom{T-K}{b}}{\binom{T}{h}}.
$$

The binomial identity follows by differentiating the binomial partial sum
as a function of the cutoff and integrating at the endpoints. A feasible urn
satisfies $h\le T\le N-z$, $a\le K\le T-b$, and has gain $2K-T$.
Binary singleton disagreements impose $T=N$.
Approve if the largest joint null product $L_SL_P$ is at most
$\alpha Q_SQ_P$. The empty null set passes.
Zeros remove incompatible populations without a prediction penalty for the
number of zeros. Forgoing bets on the frequency of discordance also gives up
information. An opposing-sign stratum can fit poorly under the positive prior.
The crossing bound survives both cases.

### Exact search and independent replay

For the single-stratum cap $2K-T\le d$, maximize $L$ for each $T$.
The ratio of the mass at $K$ to the preceding mass is at least one exactly
when $Kh\le a(T+1)$ on the positive support. For $h>0$ clip
$\lfloor a(T+1)/h\rfloor$ to the feasible interval, including the cap.
Scan the remaining $T$ values to obtain $M(d)$. If $h=0$ every compatible
conditional sign probability is one. The joint supremum is the maximum over
integer splits of $M_S(d)M_P(-d)$. For $l\le d\le u$ it is bounded above by
$M_S(u)M_P(-l)$. Splitting intervals proves approval once every interval is
below threshold. A single feasible null above threshold ends a failed look.
All comparisons include equality exactly.

Independent replay parametrizes the urn by its complete positive and negative
counts $p,n$. For fixed $p$, the directional mass at $n+1$ is at least the
mass at $n$ when $a(n+1)\le bp$. The corresponding condition in the symmetric
three-sign likelihood is $(b+z)(n+1)\le b(N-p+1)$. These inequalities give
modes clipped to an arbitrary interval of allowed gains; a constant mass can
use either endpoint. Binary support further fixes $n=N-p$. Scan $p$ to obtain
the maximizing mass and its gain. For a region $l\le D_S\le u$ the two
strata can first be maximized independently with $D_P\le-l$. A compatible
joint maximizer is an exact rejection witness against certification. If its
gains $d,e$ violate $d+e\le0$, splitting at $\lfloor(d-e)/2\rfloor$ strictly
shrinks the interval because $l\le-e<d\le u$. Prune when the product upper
bound meets the approval criterion. This uses $O((s+1)(s+r+1))$ urn evaluations
per look in the worst case. The small-population reference enumerates the
Cartesian product of all complete urns. Replay integrates $Q$ independently
by substituting $p=(1+x)/2$ and expanding $(1+x)^a$. The tests also calculate
ordered-path capital one purchase at a time. [Enumeration](../tests/test_directional.py)

## The price of an early decision

Each entry gives the exact probability of approving among 16 pairs and no
singletons at $\alpha=1/20$. Columns show the symmetric and directional
certificates checked after every pair and the nonrandomized one-look sign
test at the horizon. Each pair costs two labels. The probabilities weight
each possible next sign by its remaining count. [Exact tests](../tests/test_power.py)

| Complete composition $(+,-,0)$ | Pairs affordable | Symmetric | Directional | Terminal |
|---|---:|---:|---:|---:|
| $(8,8,0)$, boundary null | 8 | $1/1430$ | $41/2574$ | $1/198$ |
| $(10,6,0)$ | 8 | $3/286$ | $53/572$ | $17/286$ |
| $(6,1,9)$ | 10 | $1277/11440$ | $3/22$ | $213/572$ |

The symmetric ternary Dirichlet prior factorizes into independent
$\mathrm{Beta}(2,1)$ discordance frequency and $\mathrm{Beta}(1,1)$
positive-sign frequency. The histogram mass for $h$ discordances among $m$
draws is $(h+1)/\binom{m+2}{2}$. After the protocol freeze and before reviewing field outcomes, we
computed two one-factor ablations on the historical moderate fixture. Restricting just the sign prior yields $15/572$ power;
keeping the uniform sign prior and making just the zero bet neutral yields
$3/44$. Both changes together yield $53/572$. Even a sample containing no
zeros costs the old model evidence for predicting the discordance frequency.

With all 16 gains positive the three procedures require exactly 7, 5 and 8
pairs. On the moderate alternative the directional test wins at the common
nominal level and spends more of its allowed error probability on the displayed
null. In the sparse example the terminal test has greatest power. The example
was used in method development; the frozen mechanism study uses separate
population designs.

A horizon alone entails no universal time-uniform power tax: a procedure can
always wait for its single fixed look. A requirement to approve particular
histories early can entail a strict tax. At horizon eight, any early crossing
is a rejection event measurable in the first eight signs (and any independent
randomization). Under the two simple zero-free compositions $K_0=8$ and
$K_1=10$, their eight-sign likelihood ratio increases with the terminal
positive count $A$. The maximum power at size $1/20$ therefore rejects
$A\ge7$ and randomizes at $A=6$ with probability $1157/1568$. It achieves
$699/2912$ (24.00%). This is an upper bound on every composite-null rule;
attainment here refers only to the stated two simple compositions.

If the first $k$ signs are positive and immediate approval is required, those
histories have already spent null probability $\binom{8}{k}/\binom{16}{k}$.
At each terminal $A=a$ subtract the early fraction
$\binom{a}{k}/\binom{8}{k}$ from both distributions, then spend the remaining
level on the largest remaining likelihood ratios. This gives a sharp frontier
for the two-point experiment. At $k=7$ there is no loss, at $k=5$ the maximum
falls to $7353/32032$ (22.96%), and at $k=4$ to $5757/32032$ (17.97%).
Approval at three initial positives already costs $1/10$ under the null and
is infeasible at this level. These limits distinguish spending error early
from the additional loss incurred by a particular predictive law.

## Optional predictable bets for bounded gains

For a compatible stratum upper null and its remaining-mean bound $u_i$ from
the [bounded-loss argument](theory.md#general-bounded-losses), let
$x_i=Z_i-u_i$. The optional adaptive version starts at the same bet $1/4$
and uses the fraction

$$
\lambda_t=\min\{1/2,\max\{0,(1+\sum_{i<t}x_i)/(4+\sum_{i<t}x_i^2)\}\}.
$$

This regularized slope uses only past residuals in that stratum. Each factor
$1+\lambda_t x_t$ is nonnegative because $x_t\ge-2$, and its conditional
expectation is at most one. The same rectangle cover certifies the composite
null. The fixed bet remains available; bounded losses are outside the two
signed-gain experiments.

The stratified product and union of intersection nulls have direct prior
work. The conditional sign prior, integer nuisance searches and finite power
frontier above are derivations for this audit. They carry no priority claim.
[Spertus, Sridhar and Stark, v5](https://arxiv.org/abs/2409.06680v5)
