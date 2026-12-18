# Comparing two classifiers on a fixed batch

[Overview](../README.md) · [Scheduling](theory.md) · [Lean proofs](../formal/README.md) · [Python](../src/sameverdict/decision.py)

Fix an incumbent and a challenger on the same $B>0$ rows. On rows where
they agree, their 0–1 losses cancel. Among the $N$ disagreements, count
a win ($W$) when only the challenger is correct, a loss ($L$) when only
the incumbent is correct, and a tie when both are wrong. Then

$$
\operatorname{loss}_{\rm old}-\operatorname{loss}_{\rm new}=\frac{W-L}{B}.
$$

To test $W\le L$ against $W>L$, fix a panel size $m\le N$ and a rational
level $0<\alpha<1$. Sample $m$ disagreements uniformly without replacement.
Under the null, the probability of approving the challenger is at most
$\alpha$ over this draw. The result concerns these predictions, this
batch and this direction of comparison.

## The terminal test

Write $h$ and $a$ for the numbers of non-ties and wins in the **full
sampled panel**. Let $U=N-m$ count unsampled disagreements. Of the $M=W+L$
population non-ties, $M-h$ lie outside the panel, so $h\le M\le h+U$.

Conditional on $h$, each $h$-subset of the non-ties has the same
$\binom{N-M}{m-h}$ completions by ties. The subset is therefore uniform.
For a candidate population with $w$ wins and $l$ losses, the number of
ways to select exactly $i$ wins and the count with at least $a$ wins are

$$
M_{w,l}(h,i)=\binom wi\binom l{h-i},\qquad
T_{w,l}(h,a)=\sum_{i=a}^h M_{w,l}(h,i).
$$

Take out-of-range binomial coefficients to be zero. Dividing by
$\binom{w+l}h$ gives the conditional upper-tail probability. Maximize
it over compatible null populations and take the first passing count

$$
p_h(a)=\max_{\substack{w\le l\\ h\le w+l\le h+U}}
\frac{T_{w,l}(h,a)}{\binom{w+l}h},\qquad
c_h=\min\{a\in\{0,\dots,h+1\}:p_h(a)\le\alpha\}.
$$

Approve if $a\ge c_h$. The sentinel $h+1$ has zero tail, so a cutoff
always exists. For each possible $h$ under the null the true $(W,L)$
appears in the maximum. Writing $K$ for the random non-tie count,

$$
\Pr(\text{approve})
=\sum_h\Pr(K=h)\frac{T_{W,L}(h,c_h)}{\binom{W+L}h}
\le\sum_h\Pr(K=h)\alpha=\alpha.
$$

Sum only over $h$ of positive probability. A census gives $h=W+L$
and $a=W$, so approval is equivalent to $W>L$. An empty panel retains
the incumbent. See [Sampling](../formal/SameVerdict/Sign/Sampling.lean)
and [Classification](../formal/SameVerdict/Sign/Classification.lean).

Early stopping preserves the verdict for every ordering of the selected
set. The receipt need not reveal the final $h$, $a$ or p-value.

## How two gaps determine the next order

The null envelopes satisfy

$$
p_{h+1}(a+1)\le p_h(a)\le p_{h+1}(a).
$$

For the left inequality, delete one designated win from a uniform
ordering of an eligible null urn for $h+1$ draws. The remaining order
is uniform in an eligible null urn for $h$ draws. At least $a+1$ wins
among the original first $h+1$ imply at least $a$ in the new first $h$.
An urn with no wins contributes zero. For the right inequality, insert
a loss at a uniform position. The new first $h+1$ contain all original
first $h$ draws. Maximize in each direction.

Taking $a=c_h$ in the left inequality gives $c_{h+1}\le c_h+1$.
Taking $a=c_{h+1}$ in the right gives $c_h\le c_{h+1}$. Thus $c_0=1$
and each step rises by zero or one. For cutoffs in $[0,h+1]$, this
[slope condition](../formal/SameVerdict/Cutoff.lean) is equivalent to
preserving approval when a loss becomes a tie or a tie becomes a win.

After observing $w$ wins, $z$ ties and $l$ losses, write $u=m-w-z-l$
for the number unread. The largest possible final non-tie count is
$H=m-z=w+l+u$. By monotonicity, filling all unread positions with
losses gives the least favorable outcome, and filling them with wins
gives the most favorable. Both completions have $H$ non-ties.

| Decision forced | Extreme completion         | Equivalent gap test           |
| --------------- | -------------------------- | ----------------------------- |
| Approve         | Even $w$ wins suffice      | $g_+=c_H-w\le0$               |
| Retain          | Even $w+u$ wins fall short | $g_-=w+u+1-c_H=H+1-c_H-l\le0$ |

The gaps sum to $u+1$. A win reduces $g_+$ by one and a loss reduces
$g_-$ by one. A tie lowers $H$ by one, so the slope condition makes
exactly one gap shrink by one. While both gaps are positive, neither
can close in fewer than $\min(g_+,g_-)$ observations. Repeating wins
or losses toward the nearer boundary attains that minimum.

Equivalently, $w+c_m-c_H$ is a running binary score with fixed threshold
$c_m$. The [encoding](../formal/SameVerdict/Cutoff.lean) preserves both gaps.
It can destroy exchangeability. On a two-vote panel with strict
majority, two ties encode as 1 then 0 with certainty. Keep the original
ternary symbols for probability calculations.

For $N=512$, $m=64$ and $\alpha=1/20$, [`Example.cutoff`](../formal/SameVerdict/Example.lean)
gives $c_{64}=39$. After 10 wins and 16 losses, the gaps are $39-10=29$
and $65-39-16=10$. With zero allowance and unlimited capacity, the
next batch contains ten labels. The [remaining deadline](theory.md#check-the-remaining-deadline-during-a-run)
depends only on these counts, regardless of their order.

## Calibrating the whole table in one pass

### Which urn maximizes the tail?

If $2a\le h$, choosing $w=a,l=h-a$ gives tail probability one.
For $2a>h$ and $U>0$, the largest balanced urn suffices. To see this,
discard urns with $w<a$ since their tail is zero. Otherwise $2w\ge h$,
so we can delete surplus losses until the urn is balanced. Deleting a
loss can only increase the number of wins in the first $h$ draws.

It remains to compare balanced urns. Put $n=2r\ge h$,
$T_r=T_{r,r}(h,a)$ and $S=T_{r+1,r}(h,a)$. Add one win and then one
loss, keeping the draw size $h$ fixed. The [insertion counts](../formal/SameVerdict/Sign/Urn.lean)
give

$$
\begin{aligned}
(n+1-h)S &=(n+1)T_r+(h-a+1)M_{r,r}(h,a-1),\\
(n+2-h)T_{r+1} &=(n+2)S-aM_{r+1,r}(h,a).
\end{aligned}
$$

For the first line, start with any old $h$-subset. Choose one of the
$n+1$ items and swap its membership with the new win. Each resulting
subset has $n+1-h$ preimages. A previously failing subset passes only
when the swap removes one of its $h-a+1$ losses at exactly $a-1$ wins.
For the second line, a new loss can spoil a passing subset only by
replacing one of exactly $a$ wins.

Eliminate $S$ using the binomial identity
$(r+1)(h-a+1)M_{r,r}(h,a-1)=(r+a-h)aM_{r+1,r}(h,a)$. This yields

$$
\begin{aligned}
(n+2-h)(n+1-h)T_{r+1}
={}&(n+2)(n+1)T_r\\
 &+(2a-1-h)a\,M_{r+1,r}(h,a).
\end{aligned}
$$

The denominator satisfies
$(n+2-h)(n+1-h)\binom{n+2}h=(n+2)(n+1)\binom nh$.
Since $2a-1-h\ge0$, the correction term is nonnegative. The tail
probability is therefore largest at $r=\lfloor(h+U)/2\rfloor$.
For $U=0$ use
$c_h=\lfloor h/2\rfloor+1$ directly. The [envelope proof](../formal/SameVerdict/Sign/Test.lean)
uses integer comparisons throughout.

### Counting the next boundary

For $U>0$, let $r=\lfloor(h+U)/2\rfloor$ and use $a=c_h-1$ for the
last failing count. Set $b=h-a$. Store three counts of $h$-subsets of the
balanced urn. Let $A$ count subsets above $a$ wins, $B$ those with
exactly $a$ wins, and $C$ all subsets of size $h$. Start at $(0,1,1)$
for $h=0$.

The boundary mass $B$ is positive. Counts up to $\lfloor h/2\rfloor$
fail, and no compatible null urn has more than $r$ wins. Thus
$\lfloor h/2\rfloor\le a\le r$ and $b\le\lceil h/2\rceil\le r$.
Both counts fit in the balanced urn. By interlacing, the next cutoff
is either $a+1$ or $a+2$. We only need to test $a+1$.

Count $(h+1)$-subsets with at least $a+1$ wins in the current urn. Extend
each subset above the boundary by any unused item, or one on the boundary
by a win. Each new subset is counted $h+1$ times, giving

$$
D=\frac{(2r-h)A+(r-a)B}{h+1}.
$$

If $h+U$ is even, the urn stays fixed and the candidate tail count is
$A'=D$. If $h+U$ is odd, the next urn gains one win and one loss. Split
according to taking neither, exactly one, or both new items. Taking
only the new win leaves $A+B$ choices. Taking only the new loss leaves
$A$ choices. Hence

$$
A'=D+(2A+B)+\frac{hA+bB}{U}.
$$

For the last term we need old $(h-1)$-subsets with at least $a$ wins.
Deleting any item above the boundary, or a loss at the boundary, counts
each such subset $2r-h+1=U$ times. At $h=0$ this term is zero.

Let $r'$ be the new half-size and $C'=\binom{2r'}{h+1}$. Increase the
cutoff by $\Delta=1$ if $a<b$ (the candidate is at or below half) or
$A'>\alpha C'$. Otherwise $\Delta=0$. Equality at the level passes.
If the cutoff rises, remove the count at exactly $a+1$ wins from
$A'$. In either case the next triple is

$$
\left(A'-\Delta B',\,B',\,C'\right),\qquad
B'=\binom{r'}{a+\Delta}\binom{r'}{b+1-\Delta}.
$$

The [integer recurrence](../formal/SameVerdict/Sign/Calibration.lean) cancels
consecutive binomial factors. Let $(x,y)=(a,b)$ if the cutoff rises
and $(x,y)=(b,a)$ otherwise. In either case $x$ is the count that
increases, giving

$$
\frac{B'}{B}=
\begin{cases}
(r-x)/(x+1), & r'=r,\\
(r+1)^2/((x+1)(r+1-y)), & r'=r+1.
\end{cases}
$$

[`_sign_cutoffs`](../src/sameverdict/decision.py) takes $O(m)$ integer
updates and stores $m+1$ cutoffs. The integer sizes grow with the urn,
so the bit cost per update varies.

## How much can ties move a cutoff?

The [round bound](rounds.md) approximates a tie by half a win. A block
of $j$ ties takes the cutoff index from $h+j$ down to $h$, so its
actual contribution to the running score is $c_{h+j}-c_h$.
With $C=\lfloor\sqrt{4+1/(2\alpha)}\rfloor+1$,

$$
\boxed{\left|c_{h+j}-c_h-\frac j2\right|\le(8C+1)\sqrt j.}
$$

The bound is uniform in the number of unsampled items. For a census
it follows from strict majority. For $U>0$, two elementary counts suffice.

### Global width from marked pairs

In the balanced urn write $M_i=M_{r,r}(h,i)$ and $Z=\binom{2r}h$.
Mark one selected win and one selected loss. Counting first by the
draw and then by the marked pair gives, for $h\ge2$,

$$
\sum_i i(h-i)M_i=r^2\binom{2r-2}{h-2}.
$$

Since $(2i-h)^2=h^2-4i(h-i)$, symmetry gives the exact [second moment](../formal/SameVerdict/Sign/Spread.lean)

$$
2\sum_i [2i-h]_+^2 M_i
=hZ-2r\binom{2r-2}{h-2}\le hZ.
$$

Here $[x]_+=\max(x,0)$. The inequality holds directly for $h=0,1$.
At $a=c_h-1$ the test fails. If $2a>h$, the tail exceeds $\alpha Z$, so
$[2a-h]_+^2\le h/(2\alpha)$. Below or at half the left side is zero.
Adding two and applying Cauchy–Schwarz gives

$$
0<2c_h-h\le 2+\sqrt{h/(2\alpha)}\le C\sqrt{h+1}.
$$

### Local change from a single atom

Increase $(h,r,a)$ to $(h+2,r+1,a+1)$, keeping $D=2a-h>0$ fixed.
Write $T=T_{r,r}(h,a)$, $M=M_{r,r}(h,a)$ and use primes for the next
row. Put $X=(h+2)(h+1)$ and $Y=(2r+2)(2r+1)$. Adding the new loss
and win in turn [gives](../formal/SameVerdict/Sign/Drift.lean)

$$
XT'=YT+(D-1)(r+1)M_{r,r}(h+1,a),\qquad XZ'=YZ.
$$

Dividing by $XZ'=YZ$ shows that the tail probability cannot decrease.
If $a+1=c_{h+2}$, strict majority gives $2a>h$, so passing in the new
row implies passing at $a$ in the old one. Thus $c_{h+2}\ge c_h+1$.

To bound the increase from above, compare the correction term and
the old boundary count $M$ to the new count $M'$. Cancelling binomial
factors gives

$$
(r+1)M_{r,r}(h+1,a)\le(h+2)M',\qquad YM\le(h+2)^2M'.
$$

The second inequality uses $4(a+1)(h-a+1)\le(h+2)^2$ on the support.
Start at $a=c_h$. After $k$ shifts put $h_k=h+2k$, and index counts
by the shift. Then

$$
T_k-\alpha Z_k\le
\frac{k(D-1)(h_k+1)}{(h+1)^2}M_k.
$$

For induction, multiply the previous inequality by $Y$ and insert the
shift identity. After dividing by $X$, the old factor $h_i+1$ grows
to at most $h_i+2$. The added term costs at most
$(D-1)M_{i+1}/(h_i+1)$. Both fit the displayed bound at $i+1$.
If $2kD\le h+1$, then $k(D-1)\le(h+1)/2$ and $h_k+1\le2(h+1)$.
The coefficient is at most one. Raising the threshold by one removes
the entire boundary mass $M_k$, so the resulting tail passes. Consequently

$$
k\le c_{h+2k}-c_h\le k+1\qquad(2kD\le h+1).
$$

For $k\le h$, split the $k$ shifts into blocks of length
$B=\lfloor\sqrt k/(4C)\rfloor+1$ or shorter. If $B>1$, then
$2CB\le\sqrt k$, so the width bound ensures the short-block condition
at every starting row. If $B=1$, interlacing suffices. At most
$4C(\lfloor\sqrt k\rfloor+1)$ blocks cover the interval. For $k>h$
the global width alone gives the same estimate. One extra draw costs
at most one by interlacing, giving the stated
[uniform bound](../formal/SameVerdict/Sign/Regularity.lean) for either parity.
