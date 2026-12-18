# Comparing two classifiers on a fixed batch

[Overview](../README.md) · [Design and power](design.md) · [Tie credit](cutoffs.md) · [Lean proofs](../formal/README.md) · [Python](../src/sameverdict/decision.py)

Fix an incumbent and a challenger on the same $B>0$ rows. On rows where
they agree, their 0–1 losses cancel. Among the $N$ disagreements, count
a win ($W$) when only the challenger is correct, a loss ($L$) when only
the incumbent is correct, and a tie when both are wrong. Then

$$
\operatorname{loss}_{\rm old}-\operatorname{loss}_{\rm new}=\frac{W-L}{B}.
$$

A margin $k$ is a number of **net errors saved on the whole batch**.
Choose it before sampling. Test

$$
H_0: W-L\le k\qquad\text{against}\qquad H_1: W-L>k,\quad k\in\mathbb N_0.
$$

For a required improvement strictly above a fraction $\delta$ of all rows,
take $k=\lfloor B\delta\rfloor$. For at least $d$ fewer errors, $d\ge1$,
take $k=d-1$. For example, on 10,000 rows, `margin=50` asks for **more
than** half a percentage point. The denominator stays 10,000 even if
only 512 predictions differ. The default `margin=0` tests any reduction.

Freeze a panel size $m\le N$ and a rational level $0<\alpha<1$. Draw
$m$ disagreements uniformly without replacement. The false approval
probability is at most $\alpha$ over this draw for each fixed null
population. Retention may reflect insufficient evidence. To plan for a
specific alternative, [calculate power before buying labels](design.md).

## The terminal test

Write $h$ and $a$ for the numbers of non-ties and wins in the **full
sampled panel**. Let $U=N-m$ count unsampled disagreements. Of the $M=W+L$
population non-ties, $M-h$ lie outside the panel, so $h\le M\le h+U$.

Conditional on $h$, each $h$-subset of the non-ties has the same
$\binom{N-M}{m-h}$ completions by ties. The subset is therefore uniform.
For a candidate urn with $w$ wins and $\ell$ losses, count draws with
exactly $i$ wins and draws with at least $a$ wins

$$
M_{w,\ell}(h,i)=\binom wi\binom \ell{h-i},\qquad
T_{w,\ell}(h,a)=\sum_{i=a}^h M_{w,\ell}(h,i).
$$

Take out-of-range binomial coefficients to be zero. Dividing by
$\binom{w+\ell}h$ gives the conditional upper-tail probability. Maximize
it over compatible null populations and take the first passing count

$$
p_h(a)=\max_{\substack{w\le \ell+k\\ h\le w+\ell\le h+U}}
\frac{T_{w,\ell}(h,a)}{\binom{w+\ell}h},\qquad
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
and $a=W$. The only possible total is $h$, so the cutoff is
$c_h=1+\lfloor(h+\min(h,k))/2\rfloor$. Approval is equivalent to
$W-L>k$. An empty panel retains the incumbent. See [Sampling](../formal/SameVerdict/Sign/Sampling.lean)
and [Classification](../formal/SameVerdict/Sign/Classification.lean).

Early stopping preserves the verdict for every ordering of the selected
set. The receipt need not reveal the final $h$, $a$ or p-value.

## How two gaps determine the next order

For fixed $U$ and $k$, the null envelopes interlace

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

Consequently $c_0=1$ and $c_h\le c_{h+1}\le c_h+1$. For cutoffs in
$[0,h+1]$, this [slope condition](../formal/SameVerdict/Cutoff.lean) is equivalent to
preserving approval when a loss becomes a tie or a tie becomes a win.

**Two extra errors of margin cost at most one extra win.** Write $c_h(k)$
to display the margin. Deleting a win or inserting a loss also reduces
the population gain by one. The same two comparisons therefore give

$$
c_h(k+2)\le c_{h+1}(k+1)\le c_h(k)+1.
$$

Enlarging the null cannot lower the cutoff. Iteration gives the sharp
[sensitivity bound](../formal/SameVerdict/Sign/Test.lean)

$$
0\le c_h(k+b)-c_h(k)\le \lceil b/2\rceil.
$$

For example, a census with $h\ge k+b$ and $h+k$ odd attains the upper
bound. This also bounds the change in the [hard deadline](design.md#choosing-a-panel-also-prices-its-deadlines)
when both tests can approve.

### Dispatch from a partial panel

After observing $w$ wins, $z$ ties and $\ell$ losses, write $u=m-w-z-\ell$
for the number unread. The largest possible final non-tie count is
$H=m-z=w+\ell+u$. By monotonicity, filling all unread positions with
losses gives the least favorable outcome, and filling them with wins
gives the most favorable. Both completions have $H$ non-ties.

| Decision forced | Extreme completion         | Equivalent gap test              |
| --------------- | -------------------------- | -------------------------------- |
| Approve         | Even $w$ wins suffice      | $g_+=c_H-w\le0$                  |
| Retain          | Even $w+u$ wins fall short | $g_-=w+u+1-c_H=H+1-c_H-\ell\le0$ |

The gaps sum to $u+1$. A win reduces $g_+$ by one and a loss reduces
$g_-$ by one. A tie lowers $H$ by one, so the slope condition makes
exactly one gap shrink by one. While both gaps are positive, neither
can close in fewer than $\min(g_+,g_-)$ observations. Repeating wins
or losses toward the nearer boundary attains that minimum.

Equivalently, $w+c_m-c_H$ is a running binary score with fixed threshold
$c_m$. The [encoding](../formal/SameVerdict/Cutoff.lean) preserves both gaps.
It can destroy exchangeability. On a two-vote panel with strict
majority, two ties encode as 1 then 0 with certainty. Keep the original
ternary symbols for probability calculations. Over a block of $b$ ties
before the decision, their total credit differs from $b/2$ by at most
[a constant times $\sqrt b$](cutoffs.md), uniformly in the margin.

For $N=512$, $m=64$, $k=0$ and $\alpha=1/20$, [`Example.cutoff`](../formal/SameVerdict/Example.lean)
gives $c_{64}=39$. After 10 wins and 16 losses, the gaps are $39-10=29$
and $65-39-16=10$. With zero allowance and unlimited capacity, the
next batch contains ten labels. The [remaining deadline](theory.md#check-the-remaining-deadline-during-a-run)
depends only on these counts, regardless of their order.

## Which urn maximizes the tail?

Since cutoffs interlace, testing $c_h$ at $h+1$ draws determines the
next cutoff. One extremal urn suffices even at a positive margin.

The sentinel $a=h+1$ passes automatically. For $0\le a\le h$, a null
census $(a,h-a)$ makes the tail one whenever $2a\le h+k$. In the
remaining case $2a>h+k$, discard urns with $w<a$. From any other
null urn delete losses until $w=\ell+k$. This leaves at least
$2a-k>h$ items and can only increase the upper tail, by deleting the
designated losses from a uniform ordering.

On this boundary put $r=\ell$, $w=r+k$ and $n=2r+k$. The relevant range is
$a-k\le r\le R=\lfloor(h+U-k)/2\rfloor$. If empty, the tail is zero.
Otherwise put

$$
s=h+1+2k-2a,\qquad
r_\star=\begin{cases}
R,&s\le 0,\\
\min(R,\lfloor k(a-k)/s\rfloor),&s>0.
\end{cases}
$$

Then $p_h(a)=T_{r_\star+k,r_\star}(h,a)/\binom{2r_\star+k}{h}$. At zero
margin this is the largest balanced urn. A positive margin can move
the maximum **inside** the range. Take $h=8,U=18,k=4,a=7$.

| Urn $(w,\ell)$ |       Tail | Would this urn alone pass at 5%? |
| -------------- | ---------: | -------------------------------- |
| $(6,2)$        |        $0$ | Yes                              |
| $(8,4)$        |     $1/15$ | No                               |
| $(15,11)$      | $108/2185$ | Yes                              |

Here $s=3$ and $r_\star=4$. Testing only the largest urn would wrongly
approve seven wins. The [cutoff is eight](../formal/SameVerdict/Example.lean).
This example has two maximizers, $r=3$ and $r=4$.

### Proof by inserting a pair

Write $T_r=T_{w,r}(h,a)$ and $S=T_{w+1,r}(h,a)$. Add a win and then
a loss, keeping $h$ fixed. The [two insertion counts](../formal/SameVerdict/Sign/Urn.lean)
give

$$
\begin{aligned}
(n+1-h)S &=(n+1)T_r+(h-a+1)M_{w,r}(h,a-1),\\
(n+2-h)T_{r+1} &=(n+2)S-aM_{w+1,r}(h,a).
\end{aligned}
$$

For the first line, start with any old $h$-subset. Choose one of the
$n+1$ items and swap its membership with the new win. Each resulting
subset has $n+1-h$ preimages. A previously failing subset passes only
when the swap removes one of its $h-a+1$ losses at exactly $a-1$ wins.
For the second line, a new loss can spoil a passing subset only by
replacing one of exactly $a$ wins.

Put $D_r=\binom nh$, $A=(n+2-h)(n+1-h)$ and $B'=(n+2)(n+1)$.
Then $AD_{r+1}=B'D_r$. To compare normalized tails it suffices to
find the sign of $AT_{r+1}-B'T_r$. Eliminate $S$ using
$(w+1)(h-a+1)M_{w,r}(h,a-1)=(r+a-h)aM_{w+1,r}(h,a)$ to obtain

$$
\begin{aligned}
(w+1)(AT_{r+1}-B'T_r)
&=aM_{w+1,r}(h,a)\big[(n+2)(r+a-h)-(w+1)(n+1-h)\big]\\
&=aM_{w+1,r}(h,a)\big[k(a-k)-(r+1)s\big].
\end{aligned}
$$

The factor outside the brackets is nonnegative. If $s\le0$ the
tail never decreases. If $s>0$, then $s\le k$ by strictness and
integrality. Hence $\lfloor k(a-k)/s\rfloor\ge a-k$. The increments
are nonnegative for $r<r_\star$ and nonpositive from $r_\star$ to $R-1$.
Equality can give two maximizers. The [Lean proof](../formal/SameVerdict/Sign/Test.lean)
uses cross-products throughout, including when a boundary mass vanishes.

## Computing the whole table

For a census use the closed form. Otherwise $U>0$. Through $h=k$ even
a sweep fits the null, so $c_h=h+1$. If $m\le k$ this completes the
table. Otherwise, starting at $h=k$, keep the
**largest urn on the null boundary** at each step, even when a smaller
urn determines the cutoff. Write

$$
r=\lfloor(h+U-k)/2\rfloor,\quad w=r+k,\quad n=w+r,\qquad
a=c_h-1,\quad b=h-a.
$$

Maintain three counts of $h$-subsets of this urn. Let $A$ count subsets
above $a$ wins, $B$ those with exactly $a$ wins, and $C$ all subsets.
In [Python](../src/sameverdict/decision.py) these are `tail`, `atom` and `total`.
At $h=k$ they start at $(0,\binom wk,\binom nk)$. The boundary fits
the urn. A null has at most $r+k$ wins, so $a\le r+k$. A null census
can have $\lfloor(h+k)/2\rfloor$ wins, so $b\le\lceil(h-k)/2\rceil\le r$.

Count $(h+1)$-subsets with at least $a+1$ wins in the current urn. Extend
each subset above the boundary by any unused item, or one on the boundary
by a win. Each new subset is counted $h+1$ times, giving

$$
D=\frac{(n-h)A+(w-a)B}{h+1}.
$$

If $h+U-k$ is even, the urn stays fixed and the candidate count is
$A'=D$. Otherwise the next urn gains one win and one loss. Split by
taking neither, exactly one or both new items. Taking only the new win
leaves $A+B$ choices. Taking only the new loss leaves $A$ choices. Thus

$$
A'=D+(2A+B)+\frac{hA+bB}{U}.
$$

For the last term we need old $(h-1)$-subsets with at least $a$ wins.
Deleting any item above the boundary, or a loss at the boundary, counts
each such subset $n-h+1=U$ times. At $h=0$ this term is zero.

Let $w',r'$ be the new counts and $C'=\binom{w'+r'}{h+1}$. Try $a+1$
wins at $h+1$ draws. Raise the cutoff by $\Delta=1$ if the candidate
fails, otherwise set $\Delta=0$. Check in this order.

1. If $a<b+k$, a null census can reach $a+1$.
2. If $A'>\alpha C'$, the largest boundary urn witnesses failure.
3. Otherwise check the [peak](#which-urn-maximizes-the-tail) only if
   it is smaller. In that urn $(p+k,p)$ sum the masses from $i=a+1$
   to $\min(p+k,h+1)$. The ratio of successive masses is
   $(p+k-i)(h+1-i)/[(i+1)(p-h+i)]$. Equality at $\alpha$ passes.

Return to the largest urn. The new counts are

$$
(A'-\Delta B',B',C'),\qquad
B'=\binom{w'}{a+\Delta}\binom{r'}{b+1-\Delta}.
$$

The [integer recurrence](../formal/SameVerdict/Sign/Calibration.lean)
updates $B$ by cancelling consecutive binomial factors. When the cutoff
rises, put $(x,y,P,Q)=(a,b,w,r)$. Otherwise swap signs and use
$(b,a,r,w)$. In both cases $x$ is the count that increases. Thus

$$
\frac{B'}{B}=
\begin{cases}
(P-x)/(x+1), & \text{unchanged urn},\\
(P+1)(Q+1)/[(x+1)(Q+1-y)], & \text{growing urn}.
\end{cases}
$$

The implementation uses exact integer divisions and stores $m+1$
cutoffs. At zero margin the peak is always the largest urn whenever
step 3 is reached, so the table needs $O(m)$ updates.
Positive margins can require extra sums, at most $O(m^2)$ mass updates
in total. Bit costs depend on the sizes of the counts.
