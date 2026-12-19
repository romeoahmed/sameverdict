# Trading extra labels for rounds under a uniform shuffle

[Finite deadlines](finite-rounds.md) · [Scheduling](scheduling.md) · [Cutoff estimates](regularity.md) · [Lean](../formal/README.md)

How many extra votes does a majority of **1,000,001 binary votes**
need to finish within **seven rounds** at unit prices and unlimited
capacity?

| Required coverage                              |                            Minimum extra allowance for the whole run |
| ---------------------------------------------- | -------------------------------------------------------------------: |
| Every vote order                               | [71,428](scheduling.md#from-a-single-word-to-a-worst-case-guarantee) |
| At least 99% of uniform shuffles at each tally |                       [Between 3,309 and 4,386](#pricing-a-deadline) |

The [leading estimate](#the-result) for 99% coverage is 3,937.
The exact minimum is unknown. Even at a **single tally** of 500,001
wins and 500,000 losses, the guarantees differ sharply. With 5,000
extra votes one order takes 100 rounds. Under a uniform shuffle the
chance of taking anything other than seven rounds is below $3\times10^{-17}$.

The [proof](#one-contraction-for-both-directions) shifts the remaining
distance before taking its square root. The resulting geometric decay
with bounded error lets us [bound rounds](#planning-a-deadline) for
a given allowance or [price a deadline](#pricing-a-deadline).

## The result

Fix a table of [monotone cutoffs](sign-test.md#how-two-gaps-determine-the-next-request).
Use unit prices, unlimited capacity and an integer allowance $0\le e<m$.
An evaluator fixes a histogram $H$ of wins, ties and losses totaling
$m$ votes, then shuffles them uniformly. Buyers do not know $H$. They must
be exact on every input and respect the [serial spending cap](scheduling.md#the-last-safe-endpoint).

Let $T$ be the serial stopping position, $R_B$ the number of batches
requested by buyer $B$ and $R$ the greedy batch count. The smaller of
the two initial quotas, $d=\min(c_m,m+1-c_m)$, controls the rate.
Write $E=e+1$ and assume $\rho=d/(m+1)\ge\delta>0$. Set

$$
q=1-\rho,\qquad
r_0=\frac{\log(m/E)}{-\log q}.
$$

The predicted number of rounds $r_0$ solves $q^{r_0}m=E$. In the
idealized trajectory each batch leaves a fraction $q$ of the previous
distance. Once at most $E$ positions separate the buyer from $T$, the next
batch finishes the review.

To control ties, assume that their accumulated credit is nearly linear.
For some $0\le\theta\le1$ and $A\ge0$, require

$$
|c_{m-i}-c_{m-j}-\theta(j-i)|\le A\sqrt{j-i}
$$

whenever $0\le i\le j\le H_{\rm tie}$ and $c_{m-j}\le m-j$.
Here $H_{\rm tie}$ counts ties. If $c_{m-j}>m-j$, even winning every
remaining vote cannot secure approval. Binary panels qualify with $A=0$.
The [conditional sign test](regularity.md) qualifies for **every margin**
with $\theta=1/2$ and $A=6C+1$, where
$C=\lfloor\sqrt{4+1/(2\alpha)}\rfloor+1$.

Mark the sign with initial quota $d$, choosing wins if the quotas agree.
The **critical histogram** $H_\star$ has exactly $d$ marks, no ties and
$m-d$ copies of the other sign. Fix a family containing $H_\star$.
If every histogram in it is regular with the same $\theta,A$, then

$$
\boxed{\min_B\max_H\mathbb E_H R_B
=\max_H\mathbb E_H R=r_0+O_{\delta,A}(1).}
$$

Buyers may choose any fresh IDs. The [placement argument](query-order.md#comparing-buyers-on-the-same-population)
gives the equality. [`Cutoff.worstMean_bounds`](../formal/SameVerdict/Rounds/Mean.lean)
bounds the greedy mean above on every qualifying histogram and below
on $H_\star$ alone. The additive constant is uniform in $m$ and $e$
for fixed $\delta,A$. Individual tallies can be faster. An all-win majority
finishes in one request.

**The inverse question.** For a positive integer deadline $r$ and
$0<\eta<1$, let $e_r^\star$ be the least allowance that lets a buyer
finish by $r$ with probability at least $1-\eta$ on **each** histogram
in the family. Applying the same comparison to the indicator of missing
$r$ shows that greedy attains this minimum. Define

$$
\pi_r=\frac{\rho m q^r}{1-q^r}=\frac{m}{\sum_{i=1}^r q^{-i}}.
$$

Uniformly over all positive deadlines,

$$
\boxed{|\sqrt{e_r^\star}-\sqrt{\pi_r}|=O_{\delta,A,\eta}(1),\qquad
e_r^\star=\pi_r+O_{\delta,A,\eta}(\sqrt{\pi_r}+1).}
$$

The relative error vanishes when $\pi_r\to\infty$. At small budgets
an additive error of one unit can matter, so use the finite tests below.
For odd majorities $\pi_r=m/[2(2^r-1)]$. At a fixed deadline this
leading cost is linear in panel size. Each extra round cuts it by
at least half.

## Planning a deadline

Fix $z\ge0$. Each of the following tests has failure probability at
most $\kappa\exp(-z)$, where $\kappa=2/(1-\exp(-1))\approx3.164$.
Use $z=\log(\kappa/\eta)$ for one test or $z=\log(2\kappa/\eta)$ for
two. Choose all parameters before seeing the answers.

Write $a=\sqrt q$, $h=e/\rho$ and $\bar h=E/\rho$. The two shifts account
for allowances one vote apart. Define the trajectory and its errors by

$$
\begin{aligned}
C_r(w)&=a^r\sqrt{m+w},&Y_r(e)&=C_r(e/\rho),\\
b(z)&=\sqrt{z/2},&D(z)&=\sqrt{\frac{z+a/(1-a)}2},\\
\Delta_+(z)&=\frac{2A+D(z)}{2a(1-a)},&
\Delta_-(z)&=\frac{D(z)}{a(1-a)}.
\end{aligned}
$$

With $Z=(b(z)/\rho)^2$, compare the trajectory at $e$ and $E=e+1$
to the following thresholds.

$$
\begin{aligned}
Y_r(e)<F&=\sqrt h-\Delta_+(z)
&&\Longrightarrow \Pr_H(R>r)\le\kappa\exp(-z),\\
Y_r(E)>P&=\sqrt{\bar h+Z}+\Delta_-(z+1)
&&\Longrightarrow \Pr_{H_\star}(R\le r)\le\kappa\exp(-z).
\end{aligned}
$$

The first test covers **every regular histogram**. The second
uses the **critical histogram**. Both comparisons are strict.

- **A window of rounds and allowances.** On $H_\star$ use $A=0$.
  Take allowances $e_0\le e_1$. Test for finishing by round $r$ at
  $e_0$ and for still being open after round $k-1$ at $e_1$, where $k\ge1$.
  If both tests pass, then
  $k\le R(e)\le r$ **simultaneously for every** $e_0\le e\le e_1$
  except on a fraction at most $2\kappa\exp(-z)$ of orders. On the
  same order, increasing the allowance can only decrease the round count.
  Thus only the two endpoints contribute to the failure bound.
  See [`Cutoff.critical_window`](../formal/SameVerdict/Rounds/Tails.lean).
- **Two adjacent counts.** Still on $H_\star$, if $aP<F$,
  take the first $k\ge0$ with
  $Y_k(E)\le P$. Then $Y_{k+1}(e)\le aY_k(E)\le aP<F$, giving the window $\{k,k+1\}$
  even when the crossing is close to an integer. At $k=0$ the lower
  bound is automatic. For fixed $\delta,z$, this test succeeds for
  all sufficiently large $E$, since both thresholds divided by
  $\sqrt{\bar h}$ tend to one and $a\le\sqrt{1-\delta}<1$.
- **Unequal quotas.** For 65,535 binary votes with quota 16,384,
  $e=255$ and $z=6$, we get $\rho=1/4$ and $Y_{18}(e)\approx19.37<F\approx21.18$.
  Thus 18 rounds suffice with probability above 99% on every tally.
  The [hard deadline](scheduling.md#from-a-single-word-to-a-worst-case-guarantee)
  is $\lceil(m-d+1)/E\rceil=192$.

**Exactly seven rounds.** For the million-vote example use $z=40$
at both endpoints.

| Allowance | Test on the critical tally  | Comparison                                    |
| --------: | --------------------------- | --------------------------------------------- |
|     4,995 | Finish by round seven       | $Y_7(4995)\approx88.8288 < F\approx88.8323$   |
|     5,280 | Stay open through round six | $Y_6(5281)\approx125.6585 > P\approx125.6561$ |

Except on a single set of orders of probability at most
$2\kappa\exp(-40)<3\times10^{-17}$, **all 286 allowances** in this
[interval](../benchmarks/tails.py) give
exactly seven rounds. The interval may extend further.

**Small allowances.** At $e=0$ the threshold $F$ is nonpositive.
Use the more general upper test. For any $0\le w\le h$ and integers
$r,j\ge0$,

$$
[C_r(w)+\Delta_+(z)]^2<w+jE
\quad\Longrightarrow\quad
\Pr_H(R>r+j)\le\kappa\exp(-z).
$$

Taking $w=h,j=0$ gives the first test.
With $w=0$ take $j=\lfloor[C_r(0)+\Delta_+(z)]^2/E\rfloor+1$.
For example, at $r=\lceil r_0\rceil$ just two more rounds suffice
if $\Delta_+(z)<(\sqrt2-1)\sqrt E$. At zero allowance an odd majority
also has a [sharper suffix bound](finite-rounds.md#finite-bounds-for-every-odd-majority).

See [Tails](../formal/SameVerdict/Rounds/Tails.lean) for the finite tests
and their integer windows.

## Pricing a deadline

First ignore the two error terms and the one-vote shift. Squaring
the ideal crossing $Y_r(e)=\sqrt h$ gives

$$
q^r(m+e/\rho)=e/\rho
\quad\Longleftrightarrow\quad
e=\frac{\rho m q^r}{1-q^r}=\pi_r.
$$

To restore the errors, put $t=a^r<1$ and
$f_M(x)=x-t\sqrt{M+x^2}$ for $M\ge0$.
By the triangle inequality in the plane, the distance from $(x,0)$
to $(0,\sqrt M)$ changes by at most $|x-y|$ when $x$ moves to $y$.
Thus for $x\ge y$,

$$
f_M(x)-f_M(y)\ge(1-t)(x-y).
$$

The unique solution to $f_M(x)=d'$ for any signed $d'$ is

$$
B_t(M,d')=\frac{d'+t\sqrt{(1-t^2)M+(d')^2}}{1-t^2}.
$$

After squaring, take the branch with $x\ge d'$. Since $f_M$ is
strictly increasing, the [two tests](../formal/SameVerdict/Rounds/Budget.lean)
are equivalent to comparisons with this root.

$$
\begin{aligned}
Y_r(e)<F&\iff \sqrt h>B_t(m,\Delta_+(z)),\\
Y_r(E)>P&\iff \sqrt{\bar h+Z}<B_t(m-Z,-\Delta_-(z+1))\quad(Z\le m).
\end{aligned}
$$

When $Z>m$ the second test cannot succeed. Keep the sign of the root
in the second comparison. If it is negative, squaring both sides
would admit spurious budgets.

**The two risks differ.** To certify an allowance, bound the risk of
missing $r$ by $\kappa\exp(-z_+)\le\eta$. To rule one out, it suffices
to bound the chance of finishing by $\kappa\exp(-z_-)<1-\eta$ on the
critical tally. Each conclusion uses one test.

If the upper test succeeds at $u$ and the lower test rules out
$\ell-1$ (or $\ell=0$), then $\ell\le e_r^\star\le u$.
[`Cutoff.budget_bracket`](../formal/SameVerdict/Rounds/Budget.lean)
uses monotonicity in the allowance to show that exactly the budgets
$e\ge e_r^\star$ meet the target on every histogram in the family.

For the million-vote majority, $\pi_7\approx3937$. At 3,308 extra
votes, $z_-=1.17$ bounds the chance of finishing by round seven on
$H_\star$ by less than 98.20%. At 4,386, $z_+=5.76$ bounds the risk
of missing that round by less than 0.997% at **every** binary tally.
This gives the [integer bracket](finite-rounds.md#pricing-seven-rounds).

The [hard price](scheduling.md#from-a-single-word-to-a-worst-case-guarantee)
is $\lceil(m-d+1)/7\rceil-1=71{,}428$. A [single order in $H_\star$](../formal/SameVerdict/Rounds/Budget.lean)
attains the hard deadline for every allowance. In particular it takes
$\lceil500001/5001\rceil=100$ rounds at $e=5000$.

**Why the price law is uniform.** Put $X=B_t(m,0)=\sqrt{\pi_r/\rho}$.
We have $f_m(X)=0$, $f_m(\sqrt h)=\sqrt h-Y_r(e)$ and likewise
for $\bar h,E$. Using $\sqrt{\bar h+Z}-\sqrt{\bar h}\le\sqrt Z$
in the slope bound gives

$$
\begin{aligned}
(1-t)(\sqrt h-X)&>\Delta_+(z) &&\Longrightarrow Y_r(e)<F,\\
(1-t)(X-\sqrt{\bar h})&>\sqrt Z+\Delta_-(z+1) &&\Longrightarrow Y_r(E)>P.
\end{aligned}
$$

At $e=e_r^\star$ the second inequality must fail for $z_-$, since
the critical tally must meet the deadline with probability at least
$1-\eta$. If $e_r^\star>0$, minimality rules out the first inequality
for $z_+$ at $e=e_r^\star-1$. Changing an integer by one changes its
square root by at most one. Thus

$$
\left|\sqrt{e_r^\star}-\sqrt{\pi_r}\right|
\le 1+\frac{\sqrt\rho}{1-t}
\max\left\{\Delta_+(z_+),\,b(z_-)/\rho+\Delta_-(z_-+1)\right\}.
$$

For fixed $\delta,A,\eta$ choose the two exponents once. Since
$1-t\ge1-\sqrt{1-\delta}$, the bound is uniform in $m,r$.
[`Cutoff.budget_estimate`](../formal/SameVerdict/Rounds/Budget.lean)
proves the displayed inequality for the least integer allowance.
Multiplying by $\sqrt{e_r^\star}+\sqrt{\pi_r}$ gives the error bound
in votes.

## One deviation bound for all checkpoints

The next batch depends on the data. At each step we test **one
deterministic length** and use monotonicity to cover the random
checkpoint. This keeps the square-root scale of the sampling error.

Center scores in $[0,1]$ by the mean of each word of length $n$.
The centered scores $X_i$ sum to zero, lie in an interval of width one
on each word, and are exchangeable under a uniform shuffle. For a
fixed set $I$ of $u>0$ positions we use [Hoeffding's bound](references.md#sampling-and-concentration)

$$
\Pr\left(\left|\sum_{i\in I} X_i\right|>y\right)
\le2\exp(-2y^2/u),\qquad y\ge0.
$$

The finite-sum proof also works for mixtures of words.

1. **One word.** For the sum $M(t)=\sum_i\exp(tX_i)$,
   $\log M(t)-\log M(0)\le t^2/8$. One can integrate the variance
   under exponential weighting, bounded by $1/4$ since the scores lie
   in an interval of width one. The [Lean proof](../formal/SameVerdict/Rounds/Hoeffding.lean)
   uses finite differences. At step $h>0$ each factor
   $\exp(hX_i)$ lies in $[w,w\exp h]$. Multiply the two distances to
   the endpoints and sum with weights $\exp(tX_i)$. With
   $U,V,W=M(t),M(t+h),M(t+2h)$, this gives
   $W+w^2\exp(h)U\le w(1+\exp h)V$. Completing the square yields
   $UW/V^2\le1+(\exp h-1)^2/(4\exp h)$. Taking logs and summing the
   second differences on a mesh $h=t/N$ gives $t^2/8$ in the limit.
   The first increment is $O(h^2)$ by centering.
2. **A sample.** Put $Y_i=\exp(tX_i)$ and $Z=\prod_{i\in I}Y_i$.
   For $j\notin I$, swap $i,j$ and write $Z'$ for the new product.
   If $i\in I$, $(Y_i-Y_j)(Z-Z')$ is a square times the other factors.
   Otherwise it vanishes. Exchangeability gives
   $2\mathbb E[(Y_i-Y_j)Z]\ge0$. Average over $i$ to obtain
   $\mathbb E[Y_jZ]\le\mathbb E[M(t)Z/n]\le\exp(t^2/8)\mathbb E Z$.
   Induction bounds the expected product by $\exp(ut^2/8)$.
   Apply Markov's inequality with $t=4y/u$ to both signs.

Write $S(t)$ for the uncentered score through position $t$. For
a fixed suffix length $u=n-t>0$, setting $y=b(z)\sqrt u$ gives

$$
\left|S(t)-\frac tn S(n)\right|\le b(z)\sqrt u
\qquad\text{except with probability at most }2\exp(-z).
$$

Besides $n=m$, we may take $n=T-1$, the **last open prefix**.
When $T=1$ that prefix is empty and no deviation estimate is needed.
Given $T$, any swap in this prefix preserves the open state at $n$
and the decision at $n+1$. Any earlier decision would have persisted.
Thus the conditional law remains exchangeable. A deterministic distance
from $n$ specifies one length in each such group, clipped to $n$ when
needed. Averaging over $T$ costs no factor of $m$.
See [Exchange](../formal/SameVerdict/Rounds/Exchange.lean) and
[Shuffle](../formal/SameVerdict/Rounds/Shuffle.lean).

## One contraction for both directions

Let $P_i(z)$ denote failure of a bound at round $i$. If the initial
bound always holds and

$$
\Pr\bigl(P_{i+1}(z)\setminus P_i(z+1)\bigr)\le2\exp(-z),
$$

then $\Pr(P_r(z))\le\kappa\exp(-z)$ at any fixed $r$. Indeed
$\kappa\exp(-1)+2=\kappa$. Steps further from the target tolerate
larger errors and have smaller failure probabilities. No independence
is needed.

For a recurrence with multiplier $a$ and additive error $c+b(z)$,
take $J_c(z)=(c+D(z))/(1-a)$. The identity
$aD(z+1)^2+(1-a)b(z)^2=D(z)^2$ and concavity of the square root give

$$
aJ_c(z+1)+c+b(z)\le J_c(z).
$$

Both errors come from this [same recurrence](../formal/SameVerdict/Rounds/Contraction.lean),
with $\Delta_+=J_{2A}/(2a)$ and $\Delta_-=J_0/a$.
Write $G_i$ for the number of votes bought by round $i$, held fixed
after completion.

### Upper bound from the last open position

Give wins weight 1, losses 0 and ties $\theta$. After $t$ observations
with $v$ wins and $j$ ties, the exact running credit for approval is
$W(t)=v+c_m-c_{m-j}$. The two gaps are $c_m-W(t)$ and
$m+1-c_m-t+W(t)$. Set $n=T-1$, $u=n-t>0$ and $g=W-S$.
By regularity,

$$
\left|g(t)-\frac tn g(n)\right|
\le |g(t)-g(n)|+\frac un|g(n)|
\le A\sqrt u+\frac un A\sqrt n\le2A\sqrt u.
$$

The gaps are affine in $t,W(t)$. Both start at or above $d$ and
remain positive at $n$. Interpolating from $0$ to $n$ on the
sampling event gives

$$
\min(g_+(t),g_-(t))\ge\frac un d-(2A+b(z))\sqrt u
\ge\rho u-(2A+b(z))\sqrt u.
$$

While the review is open let $s_i=n-G_i$. We claim that
$\sqrt{s_i+w}\le U_i(z)=C_i(w)+\Delta_+(z)$ outside the stated tail,
for any $0\le w\le h$. This holds initially. Suppose the review is
still open after round $i+1$ and the previous bound holds at $z+1$.
Test the gap at the deterministic distance

$$
u=\min(n,\lfloor U_i(z+1)^2-w\rfloor)\ge s_i>0,\qquad t=n-u\le G_i.
$$

By [monotonicity](scheduling.md#the-last-safe-endpoint), the next
endpoint is at least the one allowed at $t$. The sampling bound
therefore gives

$$
s_{i+1}\le qu+(2A+b(z))\sqrt u-e.
$$

The shift absorbs the allowance since $qu-e+w\le q(u+w)$.
Completing the square gives

$$
\sqrt{s_{i+1}+w}\le a\sqrt{u+w}+\frac{2A+b(z)}{2a}\le U_{i+1}(z).
$$

Only the deviation at $u$ can break this induction. Each further batch
advances by at least $E$ or finishes, so $R>r+j$ requires $s_r\ge jE$.
This proves the upper test. See [Gaps](../formal/SameVerdict/Rounds/Gaps.lean)
and [Trajectory](../formal/SameVerdict/Rounds/Trajectory.lean).

### Lower bound from the last mark

At $H_\star$, all $d$ marks are required. The other sign falls one
short of its quota on the entire panel. With $X(u)$ marks in the last
$u$ positions the gap is at most $X(u)$, and the verdict is forced
exactly when $X(u)=0$. Apply the sampling bound at $n=m$ to the mark
indicator. Since $0\le ud/m-\rho u\le1$,

$$
\rho u-b(z)\sqrt u\le X(u)\le\rho u+1+b(z)\sqrt u.
$$

Write $v_i=m-G_i$. We now bound $\sqrt{v_i+\bar h}$ below by
$L_i(z)=Y_i(E)-\Delta_-(z)$. This holds initially. If
$L_i(z+1)\le\sqrt{\bar h}$, the recurrence makes the next bound
automatic. Otherwise suppose $\sqrt{v_i+\bar h}\ge L_i(z+1)$ and take

$$
u=\lceil L_i(z+1)^2-\bar h\rceil\le v_i.
$$

At $m-u$ at most $X(u)+e$ further positions are affordable.
Monotonicity bounds the actual endpoint by this one. Thus

$$
qu\le v_{i+1}+E+b(z)\sqrt u,\qquad
q(u+\bar h)\le v_{i+1}+\bar h+b(z)\sqrt u.
$$

Here $\rho\bar h=E$ absorbs both spending and the one-position
rounding error. Put $x=a\sqrt{u+\bar h}$ and $y=\sqrt{v_{i+1}+\bar h}$.
If $x>y$, divide $x(x-y)\le x^2-y^2\le b(z)\sqrt u$ by $x$.
In either case $y\ge x-b(z)/a\ge L_{i+1}(z)$.

Apply the same probability step once more. When $Y_r(E)>P$ we have
$L_r(z+1)>\sqrt{\bar h+Z}$. Unless the previous bound fails, the last
$u=\lceil L_r(z+1)^2-\bar h\rceil>Z$ votes are unread. The sampling
bound gives $X(u)\ge\rho u-b(z)\sqrt u>0$. A required mark remains,
proving the lower test.

## From a deadline to the growth rate

For uniform bounds use

$$
B_A(z)=\frac{3(8A^2+2/\delta+z-1)}{\delta^2},\qquad
K(z)=\frac2\delta+\frac{7z+12/\delta}{\delta^2 E}.
$$

For each $z\ge0$,

$$
\begin{aligned}
\Pr_H\{R>r_0+4+B_A(z)/E\}&\le\kappa\exp(-z),\\
\Pr_{H_\star}\{R<r_0-\log K(z)/\delta\}&\le\kappa\exp(-z).
\end{aligned}
$$

Both estimates use $a^2\ge1/2$ and $1-a=\rho/(1+a)$ to get

$$
2D(z)^2\le z+2/\delta-1,\qquad
\frac{\delta^2}{a^2(1-a)^2}\le\frac{(1+a)^2}{a^2}\le6.
$$

**Upper tail.** At $r=\lceil r_0\rceil$ we have $C_r(0)^2\le E$.
Twice using $(x+y)^2\le2(x^2+y^2)$ gives
$[C_r(0)+\Delta_+(z)]^2\le2E+B_A(z)$. Take $w=0$ and
$j=3+\lfloor B_A(z)/E\rfloor$.

**Lower tail.** The same square inequality gives

$$
P^2\le2(\bar h+Z)+2\Delta_-(z+1)^2
\le2E/\delta+[z+6(z+2/\delta)]/\delta^2=E K(z).
$$

Since $-\log q\ge\delta$ and $K(z)\ge1$, any integer
$r<r_0-\log K(z)/\delta$ has $Y_r(E)^2\ge q^r m>E K(z)$.
Apply the lower test once at the largest such nonnegative integer.
If there is none, the event is empty.

**Means.** The area under $\min(1,\kappa\exp(-z))$ for $z\ge0$ is
$\mu=1+\log\kappa$. For any positive affine slope, integrating this
tail therefore replaces $z$ in the threshold by $\mu$. The
[finite proof](../formal/SameVerdict/Rounds/Layers.lean) sums geometric
layers of width $u>0$ starting at $\log\kappa$. Since
$\exp(-u)\le1/(1+u)$, their area is at most $1+u$ for every $u>0$.
Apply this to $R$ and $-R$, bounding $\log K(z)$ above by its tangent
at $\mu$. The [mean bounds](../formal/SameVerdict/Rounds/Mean.lean) are

$$
r_0-\frac{\log K(\mu)}{\delta}
\le\mathbb E_{H_\star}R,\qquad
\mathbb E_H R\le r_0+4+\frac{B_A(\mu)}E.
$$

## The effect of a practical margin

For the conditional sign test let $M=m+1$, fix $0<\alpha<1$, and
let $k$ be the net improvement required to be **exceeded**. The
[width estimate](regularity.md#global-width-from-marked-pairs) gives

$$
k\le (1-2\rho)M=2c_m(k)-M\le k+C\sqrt{M-k}
\qquad (0\le k\le m).
$$

As soon as $M-k\ge4C^2$, the correction $C\sqrt{M-k}$ is at most
$(M-k)/2$. Rearranging gives $\rho\ge(M-k)/(4M)$ by [`Level.rate_floor`](../formal/SameVerdict/Rounds/Sign.lean).
Thus $p=k/M\le1-\varepsilon$ for fixed $\varepsilon>0$ ensures
$\rho\ge\varepsilon/4$ for all sufficiently large panels. Uniformly in
the number of disagreements left unsampled, the optimal worst mean is

$$
\boxed{\log_{2/(1+p)}(m/E)+O_{\alpha,\varepsilon}(1).}
$$

At zero margin the base is two. At $k\approx m/2$ the base is $4/3$.
The smaller quota now accounts for only about a quarter of the panel,
so feedback tends to leave three quarters of the distance still to go.
Here $p$ scales an error **count** by panel size. To specify a change in
error **rate**, use the [whole batch](power.md#one-sum-for-size-and-power)
as the denominator. A round bound alone says nothing about power.
When $k\ge m$ even a sweep fails the conditional test.

### How far can the center move?

Write $r(p)=\log(m/E)/[-\log((1+p)/2)]$. For any nominal fraction
$p\ge0$ with $2\delta+p\le1$, [`Level.center_gap`](../formal/SameVerdict/Rounds/Sign.lean)
gives

$$
|r_0-r(p)|\le
\frac{|k-pM|+C\sqrt{M-k}}{M\delta^2}\log(m/E).
$$

Indeed $q$ and $(1+p)/2$ lie in $[1/2,1-\delta]$. On this interval
the log changes by at most twice the distance and both negative logs
are at least $\delta$. Use the width estimate to bound $|2q-1-p|$
in the difference of the reciprocals.

For the actual fraction $p=k/M$, the lower width bound gives
$q\ge(1+p)/2$. Hence

$$
0\le r_0-r(p)\le\frac{C\log(m/E)}{\delta^2\sqrt M}\le\frac C{\delta^2}.
$$

For the last step use $\log M=2\log(\sqrt M/2)+2\log 2\le\sqrt M$.
At fixed $\delta$ the middle bound tends to zero. Rounding a fixed
proportion to an integer also costs $o(1)$ rounds in the center. Even
$k=O(\sqrt m)$ leaves the base-two center accurate to $o(1)$.

For the conditional sign test with $M-k\ge4C^2$ and $p+4\delta\le1$,
[`Level.sign_minimax`](../formal/SameVerdict/Rounds/Sign.lean) combines
these inequalities over **all** panel histograms. Substitute $r(p)$ for
$r_0$ in the lower bound and $r(p)+C/\delta^2$ in the upper bound.
No cutoff table is needed to evaluate these bounds.

## Fixed checkpoints and a counterexample

At $H_\star$, finishing by position $t$ means all $d$ marks lie in the
first $t$ positions. Therefore
$\Pr(T\le t)=\binom td/\binom md$. Sum $\Pr(T>t)$ from $t=0$
through $m-1$. The identity $\sum_{t=0}^{m-1}\binom td=\binom m{d+1}$
gives $\mathbb E T=m-\binom m{d+1}/\binom md$, hence

$$
\mathbb E T=\frac{d(m+1)}{d+1},\qquad
\mathbb E(T-d+1)=\frac{d(m+1-d)+1}{d+1}.
$$

The [fixed round count](../formal/SameVerdict/Counting/Static.lean) is
$\lceil(T-d+1)/E\rceil$. Its mean is linear in $m/E$ under the stated
quota assumption. At zero allowance the second displayed expression
is exact.

**Why the tie condition matters.** If we can choose the cutoff table,
[every admissible path](../formal/SameVerdict/Rounds/Paths.lean) of
earliest stops can occur on **ties alone**. Every shuffle then follows
that same path. To see this, take a [path](serial-logs.md#which-paths-can-a-vote-cutoff-follow)
$b_t$ ending at $s$. For $0\le t\le s$ set

$$
c_{m-t}=m+1-b_t.
$$

The path steps are zero or one, so the cutoffs obey the slope rule.
After $t$ ties the retention gap is $b_t-t$. It is the smaller gap
because $2b_t\le m+1+t$, and first reaches zero at $s$. Set $c_h=h+1$
on the remaining rows $h<m-s$.

In particular, for any $0<2d\le m+1$ take $s=m$ and
$b_t=\max(d,t+1)$ for $t<m$. This is a
[worst-case path for every schedule](../formal/SameVerdict/Frontier.lean).
Even with equal initial quotas ($m=2n+1$, $d=n+1$), every shuffle takes
the full $\lceil(n+1)/E\rceil$ rounds at unit prices with unlimited
capacity. The slope rule alone cannot give logarithmic round bounds.
