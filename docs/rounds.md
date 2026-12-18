# Why a shuffle can save hundreds of rounds

[Finite deadlines](finite-rounds.md) · [Scheduling](theory.md) · [Cutoff estimates](cutoffs.md) · [Lean](../formal/README.md)

At [512 wins against 511 losses](protocol.md#reading-the-results),
fixed checkpoints take 511 rounds on average. Adaptive batches take
11.60, buying exactly the same votes. After the first batch, a fixed
schedule with zero allowance can safely advance only one position at
a time. Adaptive requests typically cover about half the remaining
distance. How much of that speedup survives a different threshold?

## The result

Fix a table of [monotone cutoffs](sign-test.md#how-two-gaps-determine-the-next-order).
Use unit prices, unlimited capacity and an integer allowance $0\le e<m$.
An evaluator fixes a histogram $H$ of $m$ wins, ties and losses and
shuffles it uniformly. Buyers do not know $H$. They must be exact on
every input and respect the [serial spending cap](theory.md#the-last-safe-endpoint).

Let $T$ be the serial stopping position, $R_B$ the number of batches
requested by buyer $B$ and $R$ the greedy batch count. The smaller of
the two initial quotas, $d$, controls the rate. Write

$$
E=e+1,\quad d=\min(c_m,m+1-c_m),\quad
\rho=\frac{d}{m+1}\ge\delta>0,\quad q=1-\rho,\quad
r_0=\frac{\log(m/E)}{-\log q}.
$$

The center $r_0$ solves $q^{r_0}m=E$. At this scale even the guaranteed
progress of $E$ positions per round can finish quickly.

For some $0\le\theta\le1$ and $A\ge0$, require

$$
|c_{m-i}-c_{m-j}-\theta(j-i)|\le A\sqrt{j-i}
$$

whenever $0\le i\le j$ are possible tie counts in $H$ and
$c_{m-j}\le m-j$. Beyond that point even winning every remaining
vote cannot secure approval. Binary panels qualify with $A=0$.
The [conditional sign test](cutoffs.md) qualifies for **every margin**
with $\theta=1/2$ and $A=6C+1$, where
$C=\lfloor\sqrt{4+1/(2\alpha)}\rfloor+1$.

Mark the sign with initial quota $d$, choosing wins in a tie. The
**critical histogram** $H_\star$ has exactly $d$ marks, no ties and
$m-d$ copies of the other sign. Over any family of qualifying histograms
that contains $H_\star$,

$$
\boxed{\min_B\max_H\mathbb E_H R_B
=\max_H\mathbb E_H R=r_0+O_{\delta,A}(1).}
$$

Buyers may choose any fresh IDs. The [placement argument](query-order.md#comparing-buyers-on-the-same-population)
gives the equality. [`Cutoff.worstMean_bounds`](../formal/SameVerdict/Rounds/Mean.lean)
bounds the greedy mean above on every qualifying histogram and below
on $H_\star$ alone.

### The effect of a practical margin

For the conditional sign test let $M=m+1$, fix $0<\alpha<1$, and
let $k$ be the net improvement required to be **exceeded**. The
[width estimate](cutoffs.md#global-width-from-marked-pairs) gives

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
error **rate**, use the [whole batch](design.md#one-sum-for-size-and-power)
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

### Explicit tails

Put $K(B)=8(B/\delta)^4$. For $z\ge1$,

$$
\begin{aligned}
\Pr_H\{R>r_0+10+K(2+4A)z/E\}&\le2\exp(-z),\\
\Pr_{H_\star}\{R<r_0-\log(K(16)(1+z/E))/\delta\}&\le2\exp(-z).
\end{aligned}
$$

These bounds establish the leading term across rules. The fourth
powers can still make them loose. For planning, use the [finite
majority bound](finite-rounds.md#finite-bounds-for-every-odd-majority)
or [exact counts](protocol.md) when available.

## One deviation bound for all checkpoints

Center scores in $[0,1]$ by the mean of each word of length $n$.
The centered scores $X_i$ sum to zero, lie in an interval of width one
on each word, and are exchangeable under a uniform shuffle. For a
fixed set $I$ of $u>0$ positions we use [Hoeffding's bound](references.md#sampling-and-concentration)

$$
\Pr\left(\left|\sum_{i\in I} X_i\right|>d\right)
\le2\exp(-2d^2/u),\qquad d\ge0.
$$

Here is a finite-sum proof that also works for mixtures of rows.

1. **One row.** For the row moment $M(t)=\sum_i\exp(tX_i)$,
   $\log M(t)-\log M(0)\le t^2/8$. The second derivative of the log
   moment is the variance under exponential weighting, at most $1/4$
   because every score lies within $1/2$ of the interval midpoint.
   The first derivative at zero vanishes. The [Lean proof](../formal/SameVerdict/Rounds/Hoeffding.lean)
   uses the equivalent finite difference. For step $h>0$ each factor
   $\exp(hX_i)$ lies in $[a,a\exp h]$. Multiply the two distances to
   the endpoints and sum with weights $\exp(tX_i)$. With
   $U,V,W=M(t),M(t+h),M(t+2h)$, this gives
   $W+a^2\exp(h)U\le a(1+\exp h)V$. Completing the square yields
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
   Apply Markov's inequality with $t=4d/u$ to both signs.

Put $b=z^{1/4}$. When $u<z$, a suffix sum cannot exceed $bu^{3/4}$
in absolute value. Otherwise

$$
\exp(-2b^2\sqrt u)\le\exp(-z)\exp(1-2\sqrt u)
$$

because $2(b^2-1)\sqrt u\ge b^4-1$. The weights on the right sum to
at most one after removing $\exp(-z)$. To see this, put $w_0=1$ and
$w_u=(\sqrt u+1/2)\exp(1-2\sqrt u)$ for $u\ge1$. Then
$\exp(1-2\sqrt u)\le w_{u-1}-w_u$. For $u=1$ use $\exp(1)\ge5/2$.
For $u>1$ expand $\exp(2(\sqrt u-\sqrt{u-1}))$ through the quadratic
term. Summing over lengths and writing $S(t)$ for the original prefix
score gives, except on a set of probability at most $2\exp(-z)$,

$$
\left|S(t)-\frac tn S(n)\right|\le b(n-t)^{3/4}
\quad\text{simultaneously for every }0\le t<n.
$$

We can take $n=T-1$, the **last open prefix**. Conditional on $T$,
swaps within this prefix preserve both the open state at $n$ and the
decision at $n+1$. Any earlier decision would have persisted. Thus the
conditional law is still exchangeable. Averaging over $T$ introduces no
factor of $m$. This controls every adaptive checkpoint, including the
vacuous case $n=0$. See [Exchange](../formal/SameVerdict/Rounds/Exchange.lean)
and [Shuffle](../formal/SameVerdict/Rounds/Shuffle.lean).

## A fourth root turns errors into a geometric sum

Give wins weight 1, losses 0 and ties $\theta$. After $t$ observations
with $w$ wins and $j$ ties, the exact running score is
$U(t)=w+c_m-c_{m-j}$. The gaps are $c_m-U(t)$ and
$m+1-c_m-t+U(t)$. Put $\eta(t)=U(t)-S(t)$ and $u=n-t>0$. Then

$$
\eta(t)-\frac tn\eta(n)
=\eta(t)-\eta(n)+\frac un\eta(n).
$$

The last $u$ positions contain at most $u$ ties. Regularity bounds the
first difference by $A\sqrt u$ in absolute value and the last term by
$(u/n)A\sqrt n$. Adding the deviation of $S$ gives

$$
\left|U(t)-\frac tnU(n)\right|
\le bu^{3/4}+A\sqrt u+\frac un A\sqrt n\le (b+2A)u^{3/4}.
$$

Both gaps are affine in $t,U(t)$. Each starts at least at $d$ and
is positive at $n$. Writing $B=b+2A$, interpolation gives

$$
\min(g_+(t),g_-(t))\ge\frac un d-Bu^{3/4}\ge\rho u-Bu^{3/4}.
$$

Greedy advances at least this far. The remaining distance to $n$,
clipped at zero, satisfies $u'\le qu+Bu^{3/4}$. Put $a=q^{1/4}$.
Since $a^3\ge1/2$, the first two terms in
$(a u^{1/4}+B/2)^4$ already cover $qu+Bu^{3/4}$. Hence

$$
(u')^{1/4}\le a u^{1/4}+B/2,\qquad
u_r^{1/4}\le a^r m^{1/4}+\frac{B}{2(1-a)}.
$$

At $r=\lceil r_0\rceil$ the first term is at most $E^{1/4}$.
Only the second term incurs a geometric sum. Since
$1-a\ge\delta/4$ and $b\ge1$,

$$
u_r\le\left(E^{1/4}+\frac{2+4A}{\delta}b\right)^4
\le 8E+K(2+4A)z.
$$

Greedy needs at most $\lfloor u_r/E\rfloor+1$ further rounds to pass
$n$. This gives the upper tail. See [Gaps](../formal/SameVerdict/Rounds/Gaps.lean)
and [Contraction](../formal/SameVerdict/Rounds/Contraction.lean).

## The same argument in reverse

At $H_\star$ let $v$ be the unread length and $X$ the unread mark
count. All $d$ marks are required. The opposite sign falls one short
of its quota on the full panel. Thus the gap is at most $X$, and the
decision is forced exactly when $X=0$. Apply the deviation bound to
the full $m$ positions with the mark indicator. Since
$|vd/m-\rho v|\le1$,

$$
|X-\rho v|\le1+bv^{3/4}.
$$

The next order buys at most $X+e$ units. Hence $qv\le v'+E+bv^{3/4}$.
Put $x=a v^{1/4}$ and $y=(v'+E)^{1/4}$. If $x>y$, use
$(x-y)x^3\le x^4-y^4$ to get $x-y\le b/a^3\le2b$. Consequently

$$
a v^{1/4}\le(v')^{1/4}+E^{1/4}+2b.
$$

At a decision $X=0$. For $v\ge1$, divide $\rho v\le1+bv^{3/4}$
by $v^{3/4}$ to get $\rho v^{1/4}\le2b$. Thus
$v^{1/4}\le2b/(1-a)$ since $1-a\le\rho$. This holds at $v=0$ too.
Iterating backwards from round $R$ gives

$$
a^R m^{1/4}\le\frac{4b+E^{1/4}}{1-a},\qquad
q^R m\le K(16)(E+z).
$$

Take logarithms and use $-\log q\ge\delta$ for the lower tail.
See [Trajectory](../formal/SameVerdict/Rounds/Trajectory.lean) and
[Tails](../formal/SameVerdict/Rounds/Tails.lean).

If $\Pr(Y>L+cz)\le2\exp(-z)$ for $z\ge1$, $c>0$, the first layer
of excess above $L$ costs at most $c$ and all further layers cost
at most $c\sum_{i\ge1}2\exp(-i)\le2c$. Apply this to $R$ and $-R$,
using $\log(1+z/E)\le z/E$. The [mean bounds](../formal/SameVerdict/Rounds/Mean.lean) are

$$
r_0-\frac{\log K(16)+3/E}{\delta}
\le\mathbb E_{H_\star}R,\qquad
\mathbb E_H R\le r_0+10+\frac{3K(2+4A)}E.
$$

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

**Balanced quotas alone do not suffice with ties.** On $m=2n+1$ items,
approve if there is at least one win and at most $n$ losses. This has
$c_h=1+[h-n-1]_+$ and $d=n+1$. On all ties, the first $n$ ties reduce
the approval gap to one. It stays at one until the last tie settles
the verdict. Every shuffle of this histogram therefore takes exactly
$\lceil(n+1)/E\rceil$ adaptive rounds. The table obeys the slope rule
but has no uniform square-root modulus. See
[`Example.all_ties`](../formal/SameVerdict/Example.lean).
