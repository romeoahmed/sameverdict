# Comparing two classifiers on a fixed batch

[Overview](../README.md) · [Design and power](power.md) · [Tie credit](regularity.md) · [Lean proofs](../formal/README.md) · [Python](../src/sameverdict/decision.py)

Before sampling, choose the improvement that would justify a switch
and the number of labels available to test for it. During review,
ask how many more answers it would take to force the full panel verdict.

Fix the predictions and true labels on $B>0$ rows. The truth can be
unknown to the reviewer. Wherever the classifiers agree, their 0–1
losses cancel. Among the $N$ disagreements, count a win ($W$) when
only the challenger is correct, a loss ($L$) when only the incumbent
is correct, and a tie ($Z$) when both are wrong. Then

$$
\operatorname{loss}_{\rm old}-\operatorname{loss}_{\rm new}=\frac{W-L}{B}.
$$

Measure the margin $k$ in **net errors saved on the whole batch**.
The one-sided hypotheses are

$$
H_0: W-L\le k\qquad\text{against}\qquad H_1: W-L>k,\quad k\in\mathbb N_0.
$$

For a reduction strictly above a fraction $\delta$ of all rows,
use $k=\lfloor B\delta\rfloor$. For at least $d$ fewer errors,
use $k=d-1$ with $d\ge1$. On 10,000 rows, requiring **more than**
half a percentage point of improvement means $k=50$. Requiring
**at least** half a point means $k=49$. Agreement cancellation is specific to the
loss. A [selective metric](references.md#early-decisions-and-certificates)
may weight the same mistake differently for each system.

Before sampling, fix $k$, a [panel size](power.md) $m\le N$ and a
rational level $0<\alpha<1$. [`Plan.compare`](../src/sameverdict/audit.py)
draws $m=\min(N,\text{budget})$ disagreements uniformly without
replacement. For each fixed null population the probability of approval
over this draw is at most $\alpha$. Retention can mean insufficient
evidence. Use a separate [target gain](power.md#one-sum-for-size-and-power)
to specify where the test should have high power.

## The terminal test

Suppose the **full panel** contains $h$ non-ties and $a$ wins. The
reviewer need not know how many ties the unsampled rows contain.
With $U=N-m$ disagreements outside the panel, $h\le W+L\le h+U$. Given $h$,
every $h$-subset of the non-ties has the same $\binom Z{m-h}$
completions. Its win count is hypergeometric.

For a candidate population of $w$ wins and $\ell$ losses, write

$$
M_{w,\ell}(h,i)=\binom wi\binom\ell{h-i},\qquad
T_{w,\ell}(h,a)=\sum_{i=a}^h M_{w,\ell}(h,i).
$$

Take out-of-range binomial coefficients as zero. The conditional
p-value is the largest upper tail among null populations compatible
with $h$. The cutoff is the first count that passes at level $\alpha$.

$$
\begin{aligned}
p_h(a)&=\max_{\substack{w\le\ell+k\\h\le w+\ell\le h+U}}
\frac{T_{w,\ell}(h,a)}{\binom{w+\ell}h},\\
c_h&=\min\{a\in\{0,\ldots,h+1\}:p_h(a)\le\alpha\}.
\end{aligned}
$$

Approve exactly when $a\ge c_h$. A cutoff of $h+1$ rules out approval
on this row. Under the null, the true urn enters the maximum for
every possible value $h$ of the panel's non-tie count $K$. Thus

$$
\Pr(\text{approve}\mid K=h)
=\frac{T_{W,L}(h,c_h)}{\binom{W+L}h}\le\alpha.
$$

Averaging gives [overall size control](../formal/SameVerdict/Sign/Sampling.lean).
At a [census](../formal/SameVerdict/Sign/Classification.lean), $h=W+L$
and $c_h=1+\lfloor(h+\min(h,k))/2\rfloor$, so approval is equivalent
to $W-L>k$. An empty panel retains the incumbent.

A [valid cutoff stays valid](../formal/SameVerdict/Sign/Power.lean) if
neither the draw size $h$ nor the upper bound $h+U$ on the number of
non-ties increases. For an urn of size at least $h$, the shorter prefix
contains at most as many wins. A smaller null urn cannot contain enough
wins to pass, since adding losses up to size $h$ would give a null
census that passes with certainty.

Early stopping returns the same terminal decision for every ordering
of the sample. The receipt need not reveal the final $h$, $a$ or p-value.
In particular, the stopping rule never asks whether a test on the
current partial sample is significant.

## How two gaps determine the next request

An incomplete panel leaves the final number of non-ties unknown.
We can still plan the next request from two counts because substituting
a tie for a loss or a win for a tie can only help the challenger.

At fixed $U$ and $k$, adjacent rows satisfy the interlacing inequalities

$$
p_{h+1}(a+1)\le p_h(a)\le p_{h+1}(a).
$$

For the left inequality, delete a designated win from a uniform
ordering of a null urn eligible for $h+1$ draws. Its remaining order
is uniform in a null urn eligible for $h$ draws. At least $a+1$ wins
in the original first $h+1$ imply at least $a$ in the new first $h$.
An urn without wins contributes zero. For the right inequality, insert
a loss at a uniform position. The new first $h+1$ contain all the old
first $h$ draws. Take maxima in both comparisons.

Thus $c_0=1$ and $c_h\le c_{h+1}\le c_h+1$. For cutoffs in $[0,h+1]$,
this [slope condition](../formal/SameVerdict/Cutoff.lean) is equivalent
to preserving approval when a loss becomes a tie or a tie becomes a win.

**Two extra errors of margin cost at most one extra win.** Both
operations above reduce the urn's gain by one. Deleting a win compares
margin $k+1$ to $k$, and inserting a loss compares $k+2$ to $k+1$.
Thus $c_h(k+2)\le c_{h+1}(k+1)\le c_h(k)+1$. Enlarging the null
cannot lower the cutoff, so iteration gives the sharp
[sensitivity bound](../formal/SameVerdict/Sign/Test.lean)

$$
0\le c_h(k+b)-c_h(k)\le\lceil b/2\rceil.
$$

A census with $h\ge k+b$ and $h+k$ odd attains the upper bound.
At $h=m$ this controls how the margin changes the cutoff used to
[price hard deadlines](power.md#choosing-a-panel-also-prices-its-deadlines).

### Dispatch from a partial panel

After $w$ wins, $z$ ties and $\ell$ losses, let $u=m-w-z-\ell$
be the number unread. Filling these slots with losses or with wins
gives the least or most favorable completion. Both have $H=m-z$
non-ties.

| Decision forced | Extreme completion         | Equivalent gap test              |
| --------------- | -------------------------- | -------------------------------- |
| Approve         | Even $w$ wins suffice      | $g_+=c_H-w\le0$                  |
| Retain          | Even $w+u$ wins fall short | $g_-=w+u+1-c_H=H+1-c_H-\ell\le0$ |

The gaps sum to $u+1$. A win reduces $g_+$ by one and a loss reduces
$g_-$ by one. A tie lowers $H$ by one, so the slope condition makes
exactly one gap shrink by one. While both are positive, a verdict
takes at least $\min(g_+,g_-)$ more observations. Repeated wins or
losses toward the nearer boundary attain this minimum.

Equivalently, the [binary score](../formal/SameVerdict/Cutoff.lean)
$w+c_m-c_H$ has fixed threshold $c_m$ and the same gaps. The encoding
can destroy exchangeability. At a two-vote census with zero margin,
$(c_0,c_1,c_2)=(1,1,2)$, so two ties always encode as 1 then 0. Use
the original votes for probabilities. As long as $H\ge k$ after $b$ ties,
their total credit differs from $b/2$ by [at most a constant times
$\sqrt b$](regularity.md). The constant depends only on the level.

For $N=512$, $m=64$, $k=0$ and $\alpha=1/20$,
[`Example.cutoff`](../formal/SameVerdict/Example.lean) gives $c_{64}=39$.
After 10 wins and 16 losses the gaps are $39-10=29$ and $65-39-16=10$.
With zero allowance and unlimited capacity, request ten labels next.
The [remaining deadline](scheduling.md#check-the-remaining-deadline-during-a-run)
depends only on these counts.

## Which urn maximizes the tail?

The remaining sections derive the cutoff table used by
[`Rule.sign_test`](../src/sameverdict/decision.py). The main difficulty
is that some null populations have far more ties than others.

The sentinel $a=h+1$ passes automatically. For $0\le a\le h$,
a null census $(a,h-a)$ gives tail one if $2a\le h+k$.
Otherwise discard urns with $w<a$. In every remaining null urn,
delete losses until $w=\ell+k$. This can only increase the tail
and leaves at least $2a-k>h$ items.

Write $r=\ell$, $w=r+k$, $n=2r+k$. We need only consider
$a-k\le r\le R=\lfloor(h+U-k)/2\rfloor$. An empty range gives tail
zero. Otherwise the maximizing number of losses can be taken to be

$$
s=h+1+2k-2a,\qquad
r_\star=\begin{cases}
R,&s\le 0,\\
\min(R,\lfloor k(a-k)/s\rfloor),&s>0.
\end{cases}
$$

Evaluate the tail in $(r_\star+k,r_\star)$ to obtain $p_h(a)$.
At zero margin this picks the largest balanced urn. A positive
margin can move the maximum **inside** the range. For
$h=8,U=18,k=4,a=7$ the largest urn $(15,11)$ gives
$108/2185<5\%$, yet $(8,4)$ gives $1/15>5\%$. Testing only the largest
urn would wrongly approve seven wins. The
[cutoff is eight](../formal/SameVerdict/Example.lean).

### Proof by inserting a pair

Let $X$ count wins in a uniform $h$-subset of the urn $(w,r)$ and
$Y$ in the urn $(w+1,r)$. Write $p(r)=\Pr(X\ge a)$. Insert a win,
then a loss. At each insertion choose an item uniformly from the
enlarged urn and swap its membership in the subset with the new item.
Each resulting subset has as many preimages as there are items
outside it, so it is again uniform.

Only a subset with $a-1$ wins can gain approval on the first swap,
by giving up one of its $h-a+1$ losses. Only a subset with exactly
$a$ wins can lose approval on the second swap. Hence

$$
p(r+1)-p(r)=
\frac{h-a+1}{n+1}\Pr(X=a-1)-\frac{a}{n+2}\Pr(Y=a).
$$

Cancelling binomial factors gives

$$
\frac{h-a+1}{n+1}\Pr(X=a-1)
=\frac{a(r+a-h)}{(w+1)(n+1-h)}\Pr(Y=a).
$$

Substituting $w=r+k$ and $n=2r+k$ yields

$$
p(r+1)-p(r)=
\frac{a\Pr(Y=a)}{(w+1)(n+1-h)(n+2)}
\big[k(a-k)-(r+1)s\big].
$$

For $s\le0$ the tail never decreases. For $s>0$, $2a>h+k$ implies
$s\le k$, so $\lfloor k(a-k)/s\rfloor\ge a-k$. The increments are
nonnegative before $r_\star$ and nonpositive thereafter. Equality can
give two maximizers, as at $r=3,4$ above. Lean proves the
[insertion identity](../formal/SameVerdict/Sign/Urn.lean) and the
[maximum](../formal/SameVerdict/Sign/Test.lean) by cross-multiplication.

## Computing the whole table

For a census use the closed form. Otherwise $U>0$. For $h\le k$
even a sweep fits the null, so $c_h=h+1$. If $m>k$, start at $h=k$
and track the largest boundary urn even when a smaller urn sets the cutoff.
Write

$$
r=\lfloor(h+U-k)/2\rfloor,\qquad w=r+k,\qquad n=w+r.
$$

Let $a=c_h-1$ be the last failing win count and $b=h-a$ the
corresponding losses. Let $A,B,C$ count $h$-subsets
above $a$ wins, at $a$ wins and in total. In [Python](../src/sameverdict/decision.py)
these are `tail`, `atom` and `total`, starting at
$(0,\binom wk,\binom nk)$. The boundary mass $B$ is positive.
No eligible null has more than $w$ wins, so $a\le w$.
A null census can have $\lfloor(h+k)/2\rfloor$ wins, so
$b\le\lceil(h-k)/2\rceil\le r$.

By interlacing, the next cutoff is $a+1$ or $a+2$. Count
$(h+1)$-subsets with at least $a+1$ wins in the old urn. Extend a
subset above the boundary by any unused item or one on the boundary
by a win. Each new subset is counted $h+1$ times, giving

$$
D=\frac{(n-h)A+(w-a)B}{h+1}.
$$

If $h+U-k$ is even, the urn stays fixed and the candidate count is
$A'=D$. Otherwise the next urn gains one win and one loss. Taking
neither, just the win, just the loss or both gives

$$
A'=D+(A+B)+A+\frac{hA+bB}{U}.
$$

The last term counts old $(h-1)$-subsets with at least $a$ wins.
Deleting any item above the boundary or a loss on it counts each such
subset $n-h+1=U$ times. At $h=0$ this term is zero.

Write $w',r'$ for the new urn and $C'=\binom{w'+r'}{h+1}$.
Set $\Delta=1$ if the candidate $a+1$ fails any of these checks.
Otherwise set $\Delta=0$.

1. A null census reaches $a+1$ if $a<b+k$.
2. The largest boundary urn rules it out if $A'>\alpha C'$.
3. If the [peak](#which-urn-maximizes-the-tail) is smaller, check
   its tail against $\alpha$. In urn $(p+k,p)$ sum from $i=a+1$ to
   $\min(p+k,h+1)$ using the successive mass ratio
   $(p+k-i)(h+1-i)/[(i+1)(p-h+i)]$.

The next counts are $(A'-\Delta B',B',C')$ with
$B'=\binom{w'}{a+\Delta}\binom{r'}{b+1-\Delta}$.
To update $B$, let $(x,y,P,Q)$ be $(a,b,w,r)$ if the cutoff rises
and $(b,a,r,w)$ otherwise. In both cases $x$ increases by one. Thus

$$
\frac{B'}{B}=
\begin{cases}
(P-x)/(x+1), & \text{unchanged urn},\\
(P+1)(Q+1)/[(x+1)(Q+1-y)], & \text{growing urn}.
\end{cases}
$$

The [integer recurrence](../formal/SameVerdict/Sign/Calibration.lean)
stores $m+1$ cutoffs and uses exact divisions. Zero margin takes
$O(m)$ updates because the largest urn always suffices. At positive
margins the extra sums cost at most $O(m^2)$ mass updates in total.
Bit costs depend on the sizes of the counts.
