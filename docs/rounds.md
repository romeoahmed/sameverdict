# Why a shuffle can save hundreds of rounds

[Scheduling](theory.md) · [Sign test](sign-test.md) · [Lean proofs](../formal/README.md)

In a close majority, stopping early saves very few votes. The gain comes
from ordering many necessary votes **before waiting for feedback**. Near
a balanced decision a typical adaptive order closes about half the
remaining distance. Fixed checkpoints can advance only one position at
a time after the first order when the allowance is zero.

## The result

Use unit prices, unlimited capacity and an integer allowance $0\le e<m$.
Let $R$ be the adaptive round count and $H$ a fixed histogram of wins,
ties and losses, presented in uniformly random order. Buyers must be
correct on all words and respect the [public price cap](theory.md#the-last-safe-endpoint).
Only the evaluator knows $H$. Write

$$
E=e+1,\quad d=\min(c_m,m+1-c_m),\quad
\rho=\frac{d}{m+1}\ge\delta>0,\quad q=1-\rho,\quad
r_0=\frac{\log(m/E)}{-\log q}.
$$

Assume some $0\le\theta\le1$ and $A\ge0$ satisfy

$$
|c_{m-i}-c_{m-j}-\theta(j-i)|\le A\sqrt{j-i}
$$

for $0\le i\le j$ up to the number of ties in $H$. Binary panels
automatically qualify with $A=0$. The [sign test](sign-test.md#how-much-can-ties-move-a-cutoff)
qualifies on every histogram with $\theta=1/2$.

Mark the sign whose initial quota is $d$, choosing wins in a tie.
The **critical histogram** $H_*$ has exactly $d$ marks, no ties and
$m-d$ copies of the opposite sign. Over any family of qualifying
histograms containing $H_*$, we obtain

$$
\boxed{\min_B\max_H\mathbb E_H R_B
=\max_H\mathbb E_H R=r_0+O_{\delta,A}(1).}
$$

Buyers $B$ may choose any fresh IDs. The [coupling](theory.md#what-if-buyers-can-choose-any-ids)
gives the equality. It suffices to bound the adaptive mean above on
every qualifying histogram and below on just $H_*$. We prove both
through tails, using $K_A=8(4(16+4A)/\delta)^4$. For $z\ge1$,

$$
\begin{aligned}
\Pr_H\{R>r_0+2+K_A(1+z/E)\}&\le 2\exp(-z),\\
\Pr_{H_*}\{R<r_0-\log(K_0(1+z/E))/\delta\}&\le 2\exp(-z).
\end{aligned}
$$

The constants establish the growth rate. Use [exact counts](protocol.md)
for scheduling. The following arguments are project derivations.

## One deviation bound for all checkpoints

Let $X_i$ be exchangeable scores on $n$ positions, with $|X_i|\le1$
and $\sum_i X_i=0$ on every word. For a set $I$ of positions put
$Z=\exp(s\sum_{i\in I}X_i)$, where $0\le s\le1$. If $j\notin I$,
then $\mathbb E[ZX_j]\le0$.

Indeed, swap positions $i,j$ and denote the new tilt by $Z'$. For every
$i$ we have $(X_i-X_j)(Z-Z')\ge0$. Swapping inside the expectation shows
that its mean equals $2\mathbb E[(X_i-X_j)Z]$. Sum over $i$ and use
centering. Now $\exp(sX_j)\le\exp(s^2)+sX_j$ by the exponential series.
Adding positions one by one gives

$$
\mathbb E\exp\left(s\sum_{i\in I}X_i\right)\le\exp(|I|s^2).
$$

Put $b=z^{1/4}$. For a suffix of length $u\ge z$, take $s=b/u^{1/4}$
and apply Markov's inequality. Its sum exceeds $5bu^{3/4}$ with
probability at most

$$
\exp(-4b^2\sqrt u)\le
\exp(-z-3\sqrt u)\le
\exp(-z)\left(\frac1u-\frac1{u+1}\right).
$$

The last step follows from the degree-four term $(3\sqrt u)^4/4!$ in the
exponential series. For $u<z$ the event is impossible. Sum over suffix
lengths and both signs. For scores in $[0,1]$, center by each word's
own mean. Writing $S(t)$ for the original prefix sum, we get, except
on a set of probability at most $2\exp(-z)$,

$$
\left|S(t)-\frac tn S(n)\right|\le5b(n-t)^{3/4}
\quad\text{simultaneously for every }0\le t<n.
$$

We can use this at **the last open prefix** $n=T-1$. Conditional on
$T$, swapping any two of its first $n$ positions preserves both the open
state at $n$ and the decision at $n+1$. An earlier decision would have
persisted to $n$. Thus the required exchangeability survives. The bound
is uniform in $T$, including the vacuous case $n=0$. The same event controls
every adaptive checkpoint. See [Exchange](../formal/SameVerdict/Rounds/Exchange.lean)
and [Shuffle](../formal/SameVerdict/Rounds/Shuffle.lean).

## A fourth root turns errors into a geometric sum

Give wins weight 1, losses 0 and ties $\theta$. After $t$ observations
with $w$ wins and $j$ ties, the exact running score is
$U(t)=w+c_m-c_{m-j}$. The two gaps are $c_m-U(t)$ and
$m+1-c_m-t+U(t)$. For $u=n-t>0$, the error in interpolating $U$ between
0 and $n$ is at most

$$
5bu^{3/4}+A\sqrt u+\frac un A\sqrt n\le (5b+2A)u^{3/4}.
$$

The two extra terms use regularity on the suffix and the whole prefix.
Both gaps start at least at $d$ and remain positive at $n$. Interpolate
each and take the smaller. Since $d/n\ge\rho$, the next order advances
at least $\rho u-Bu^{3/4}$, with $B=5b+2A$. Thus the new distance $u'$
to $n$, clipped at zero, satisfies $u'\le qu+Bu^{3/4}$.

Put $a=q^{1/4}$. For nonnegative $x,y$,

$$
|x^4-y^4|\ge |x-y|\max(x,y)^3.
$$

Since $a^3\ge1/2$, taking fourth roots costs only an additive $2B$.

$$
(u')^{1/4}\le a u^{1/4}+2B,\qquad
u_r^{1/4}\le a^r m^{1/4}+\frac{2B}{1-a}.
$$

At $r=\lceil r_0\rceil$ the first term is at most $E^{1/4}$. Use
$1-a\ge\delta/4$ and $(x+y)^4\le8(x^4+y^4)$ to get
$u_r\le K_A(E+z)$. Each subsequent order advances at least $E$
positions or finishes. It takes at most $\lfloor u_r/E\rfloor+1$
more rounds to pass $n$. This proves the upper tail.
See [Gaps](../formal/SameVerdict/Rounds/Gaps.lean) and
[Contraction](../formal/SameVerdict/Rounds/Contraction.lean).

## The same argument in reverse

At $H_*$ let $v$ be the number unread and $X$ the number of unread
marks. The smaller gap is at most $X$, and the verdict is forced
exactly when $X=0$. Apply the deviation bound to the full $m$ positions
with the mark indicator. Since $|vd/m-\rho v|\le1$,

$$
|X-\rho v|\le1+5bv^{3/4}.
$$

The next order buys at most $X+e$ units. Hence $qv\le v'+E+5bv^{3/4}$.
The same fourth-root inequality now gives

$$
a v^{1/4}\le(v')^{1/4}+E^{1/4}+10b.
$$

At a decision, $X=0$ implies $v^{1/4}\le6b/(1-a)$, using
$1-a\le\rho$. Iterating backwards from round $R$ yields

$$
a^R m^{1/4}\le\frac{16b+E^{1/4}}{1-a},\qquad
q^R m\le K_0(E+z).
$$

Taking logarithms and using $-\log q\ge\delta$ proves the lower tail.
See [Trajectory](../formal/SameVerdict/Rounds/Trajectory.lean) and
[Tails](../formal/SameVerdict/Rounds/Tails.lean).

Sum the tails in layers at positive integer $z$, using
$\log(1+z/E)\le z/E$ and $\sum_{i\ge1}2\exp(-i)\le2$.
The [mean bounds](../formal/SameVerdict/Rounds/Mean.lean) are

$$
r_0-\frac{\log K_0+3/E}{\delta}
\le\mathbb E_{H_*}R,\qquad
\mathbb E_H R\le r_0+2+K_A(1+3/E).
$$

For odd majority $\rho=1/2$. For the sign test,
$0\le 1-2\rho\le C/\sqrt{m+1}$ at fixed level. When $m+1\ge4C^2$,
$\rho\ge1/4$ and
$0\le r_0-\log_2(m/E)\le16C$ by
[`Level.base_two`](../formal/SameVerdict/Rounds/Sign.lean).
This holds uniformly over the unsampled population size.

## Fixed checkpoints and a counterexample

At $H_*$, finishing by position $t$ means all $d$ marks lie in the
first $t$ positions. Therefore
$\Pr(T\le t)=\binom td/\binom md$. Summing over $t$ using the
hockey-stick identity gives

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
