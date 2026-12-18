# Why a shuffle can save hundreds of rounds

[Scheduling](theory.md) · [Sign test](sign-test.md) · [Lean proofs](../formal/README.md)

In the [512–511 majority](protocol.md#reading-the-results), fixed
checkpoints take 511 rounds on average and adaptive batches take 11.60.
Both buy the same votes. The difference comes from how fast each
schedule can approach the first decisive vote.

With zero allowance, fixed checkpoints advance one place at a time
after the first batch. Near a balanced decision, an adaptive batch
typically covers about half the remaining distance. We make this
geometric decrease precise and show that it gives the best possible
leading term.

## The result

Consider a rule that approves with at least $c_h$ wins when the panel has
$h$ non-ties. Assume [successive cutoffs rise by zero or one](sign-test.md#how-two-gaps-determine-the-next-order).
Use unit prices, unlimited capacity and an integer allowance $0\le e<m$.

Let $H$ fix the counts of wins, ties and losses in a panel of size $m$.
Only the evaluator knows $H$. Place these votes uniformly at random.
Write $T$ for the serial stopping position, $R_B$ for the number of
batches requested by buyer $B$, and $R$ for the greedy batch count.
Buyers must be exact on every input and respect the [serial spending cap](theory.md#the-last-safe-endpoint).

Greedy advances at least $E=e+1$ places per round unless it reaches
the end. Let $d$ be the smaller initial gap and $\rho$ its share of the
total. Assume $\rho$ has a fixed positive lower bound $\delta$. Put

$$
E=e+1,\quad d=\min(c_m,m+1-c_m),\quad
\rho=\frac{d}{m+1}\ge\delta>0,\quad q=1-\rho,\quad
r_0=\frac{\log(m/E)}{-\log q}.
$$

The center $r_0$ solves $q^{r_0}m=E$. It is the time needed to shrink
a distance of $m$ to $E$ by a factor of $q$ per round.

For ties assume some $0\le\theta\le1$ and $A\ge0$ satisfy

$$
|c_{m-i}-c_{m-j}-\theta(j-i)|\le A\sqrt{j-i}
$$

for $0\le i\le j$ up to the number of ties in $H$. Binary panels
automatically qualify with $A=0$. The [sign test](sign-test.md#how-much-can-ties-move-a-cutoff)
qualifies on every histogram with $\theta=1/2$.

Mark the sign with initial gap $d$, choosing wins if the gaps are equal.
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

The constants are conservative. Use [exact counts](protocol.md) to set a
deadline. The upper bound tracks the distance to the last open prefix.
The lower bound limits how fast the number of unread votes can shrink
before the last required mark appears.

## One deviation bound for all checkpoints

Let $X_i$ be exchangeable scores on $n$ positions, with $|X_i|\le1$
and $\sum_i X_i=0$ on every word. For a set $I$ of positions put
$Z=\exp(s\sum_{i\in I}X_i)$, where $0\le s\le1$. If $j\notin I$,
then $\mathbb E[ZX_j]\le0$.

Swap positions $i,j$ and denote the new exponential by $Z'$. If
$i\in I$, then $(X_i-X_j)(Z-Z')\ge0$ by monotonicity. If $i\notin I$, the
swap leaves $Z$ unchanged. Exchangeability therefore gives

$$
0\le\mathbb E[(X_i-X_j)(Z-Z')]=2\mathbb E[(X_i-X_j)Z].
$$

Summing over $i$ gives $0\le-2n\mathbb E[ZX_j]$ by centering. For
$|v|\le1$, the exponential series gives
$\exp(v)\le1+v+v^2\le\exp(v^2)+v$. Apply this with $v=sX_j$.
Adding one position multiplies the expected exponential by at most
$\exp(s^2)$, because the linear term $s\mathbb E[ZX_j]$ is nonpositive.
Starting with the empty set gives

$$
\mathbb E\exp\left(s\sum_{i\in I}X_i\right)\le\exp(|I|s^2).
$$

Put $b=z^{1/4}$. For a suffix of length $u\ge z$, take $s=b/u^{1/4}$
and apply Markov's inequality. Its sum exceeds $5bu^{3/4}$ with
probability at most

$$
\exp(us^2-5sbu^{3/4})=\exp(-4b^2\sqrt u)\le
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

Indeed, let $S$ be the score with fixed tie weight and put
$\varepsilon(t)=U(t)-S(t)$. The additional interpolation error is

$$
\varepsilon(t)-\frac tn\varepsilon(n)
=\bigl(\varepsilon(t)-\varepsilon(n)\bigr)+\frac un\varepsilon(n).
$$

The last $u$ votes of this prefix contain at most $u$ ties. Regularity
bounds the first term by $A\sqrt u$ and the second by $(u/n)A\sqrt n$.

Each gap is affine in $t$ and $U(t)$. It starts at least at $d$ and
is positive at $n$. With $B=5b+2A$, linear interpolation therefore gives

$$
\min(g_+(t),g_-(t))\ge\frac un d-Bu^{3/4}\ge\rho u-Bu^{3/4}.
$$

Greedy advances at least this far. If $u'$ is the remaining distance
to $n$, clipped at zero, then $u'\le qu+Bu^{3/4}$.

Put $a=q^{1/4}$. For nonnegative $x,y$,

$$
|x^4-y^4|\ge |x-y|\max(x,y)^3.
$$

Set $x=(u')^{1/4}$ and $y=a u^{1/4}$. If $x>y$, divide
$x^4-y^4\le Bu^{3/4}$ by $y^3=a^3u^{3/4}$. Since $\rho\le1/2$,
$a^3\ge1/2$ and $x-y\le2B$. The same bound holds when $x\le y$.
Iterating from $u_0=n\le m$ gives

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
marks. The marked side needs all $d$ of its votes. The other side has
only $m-d$ votes for a quota of $m+1-d$. Thus the smaller gap is at
most $X$, and the verdict is forced exactly when $X=0$. Apply the
deviation bound to the full $m$ positions with the mark indicator.
Since $|vd/m-\rho v|\le1$,

$$
|X-\rho v|\le1+5bv^{3/4}.
$$

The next order buys at most $X+e$ units. Hence $qv\le v'+E+5bv^{3/4}$.
Apply the fourth-root inequality with $x=a v^{1/4}$ and
$y=(v'+E)^{1/4}$. If $x>y$, dividing by $x^3$ bounds $x-y$ by
$5b/a^3\le10b$. Splitting the fourth root of the sum gives

$$
a v^{1/4}\le(v')^{1/4}+E^{1/4}+10b.
$$

At a decision, $X=0$. For $v\ge1$, divide
$\rho v\le1+5bv^{3/4}$ by $v^{3/4}$ to get $\rho v^{1/4}\le6b$.
Thus $v^{1/4}\le6b/(1-a)$ since $1-a\le\rho$. This also holds at
$v=0$. Iterating backwards from round $R$ yields

$$
a^R m^{1/4}\le\frac{16b+E^{1/4}}{1-a},\qquad
q^R m\le K_0(E+z).
$$

Taking logarithms and using $-\log q\ge\delta$ proves the lower tail.
See [Trajectory](../formal/SameVerdict/Rounds/Trajectory.lean) and
[Tails](../formal/SameVerdict/Rounds/Tails.lean).

To pass from tails to means, suppose $\Pr(Y>L+cz)\le2\exp(-z)$ for
$z\ge1$ and $c>0$. Split the excess above $L$ into layers of width $c$.
The first costs at most $c$ in expectation. The remaining layers cost
at most $c\sum_{i\ge1}2\exp(-i)\le2c$. Apply $\mathbb E Y\le L+3c$
to $R$ and to $-R$, using $\log(1+z/E)\le z/E$ in the latter bound.
The [mean bounds](../formal/SameVerdict/Rounds/Mean.lean) are

$$
r_0-\frac{\log K_0+3/E}{\delta}
\le\mathbb E_{H_*}R,\qquad
\mathbb E_H R\le r_0+2+K_A(1+3/E).
$$

For odd majority $\rho=1/2$. For the sign test, the
[cutoff width bound](sign-test.md#global-width-from-marked-pairs) gives
$0\le 1-2\rho\le C/\sqrt{m+1}$ at fixed level. When $m+1\ge4C^2$,
$\rho\ge1/4$ and
$0\le r_0-\log_2(m/E)\le16C$ by
[`Level.base_two`](../formal/SameVerdict/Rounds/Sign.lean).
This holds uniformly over the unsampled population size.

## Fixed checkpoints and a counterexample

At $H_*$, finishing by position $t$ means all $d$ marks lie in the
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
