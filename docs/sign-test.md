# Comparing two classifiers on a fixed batch

[Overview](../README.md) · [Scheduling](theory.md) · [Lean proofs](../formal/README.md) · [Python](../src/sameverdict/decision.py)

Freeze two predictions on each of $B>0$ rows. Only their $N$ disagreements
can change the loss difference. Among those, let $W$ count correct
challenger predictions and $L$ correct incumbent predictions. The
remaining $N-W-L$ are ties, where both are wrong. Common errors cancel.

$$
\operatorname{loss}_{\rm old}-\operatorname{loss}_{\rm new}=\frac{W-L}{B}.
$$

We test $W\le L$ against $W>L$ for whole-batch 0–1 loss. Fix a sample
size $m\le N$ and a rational level $0<\alpha<1$. Draw $m$ disagreement
IDs uniformly without replacement. The only randomness in the guarantee
is this draw. The conclusion concerns the frozen batch and the chosen
direction. Changing the population, loss or models after seeing labels
requires a separate analysis.

## The terminal test

Let $h$ be the number of non-ties **in the full panel**, $a$ the number
of wins and $U=N-m$. Of the $M=W+L$ population non-ties, exactly $M-h$
lie outside the panel. Hence $h\le M\le h+U$.

Conditional on $h$, each $h$-subset of non-ties has exactly
$\binom{N-M}{m-h}$ completions by ties. Write

$$
M_{w,l}(h,i)=\binom wi\binom l{h-i},\qquad
T_{w,l}(h,a)=\sum_{i=a}^h M_{w,l}(h,i).
$$

The mass and tail here count subsets. Use a zero binomial coefficient
outside the support. Define the null envelope and the first passing count

$$
p_h(a)=\max_{\substack{w\le l\\ h\le w+l\le h+U}}
\frac{T_{w,l}(h,a)}{\binom{w+l}h},\qquad
c_h=\min\{a\in\{0,\dots,h+1\}:p_h(a)\le\alpha\}.
$$

The sentinel $h+1$ always passes. Approve if $a\ge c_h$. At the actual
null composition the conditional approval probability is at most
$p_h(c_h)\le\alpha$. Average over $h$. This bound holds for any ordering
of each selected set because batching preserves every terminal verdict.
A census approves exactly a strict improvement. An empty panel retains
the incumbent. See [the subset count](../formal/SameVerdict/Sign/Sampling.lean)
and [the classifier theorem](../formal/SameVerdict/Sign/Classification.lean).

Early stopping preserves the full panel's verdict and both kinds of
decision error. Its receipt need not determine the final p-value.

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

Thus $c_0=1$ and $c_{h+1}-c_h\in\{0,1\}$. For any normalized table
$0\le c_h\le h+1$, this slope rule is equivalent to requiring that
improving a loss to a tie or a tie to a win preserves approval.
It is the only shape constraint the scheduler uses.

After $w$ wins, $z$ ties and $l$ losses put $H=m-z$. The gaps are

$$
g_+=c_H-w,\qquad g_-=H+1-c_H-l.
$$

A win reduces $g_+$ by one, a loss reduces $g_-$ by one and a tie
reduces exactly one of them by one. Their sum is the unread count plus
one. A nonpositive gap fixes its verdict. Otherwise, repeating the nearer
extreme closes its gap in exactly $\min(g_+,g_-)$ purchases. No extension
can close either gap faster.

Equivalently, $w+c_m-c_H$ is a running binary score with fixed threshold
$c_m$. The [encoding](../formal/SameVerdict/Cutoff.lean) preserves both gaps.
It can destroy exchangeability. For instance, two ties under strict
majority encode as 1 then 0 with certainty. Keep the original ternary
symbols for probability calculations.

At $N=512$, $m=64$ and $\alpha=1/20$, [the cutoff is 39](../formal/SameVerdict/Example.lean).
The initial gaps are 39 and 26. After 10 wins and 16 losses they are
29 and 10. Ten more labels are safe at zero allowance. The horizon stays 64. The same gaps give the [remaining deadline](theory.md#check-the-remaining-deadline-during-a-run).

## Calibrating the whole table in one pass

### Which urn maximizes the tail?

If $2a\le h$, choosing $w=a,l=h-a$ gives tail probability one.
For $2a>h$ and $U>0$, the largest balanced urn suffices. To see this,
discard urns with $w<a$ since their tail is zero. Otherwise $2w\ge h$,
so we can delete surplus losses until the urn is balanced. Deleting a
loss can only increase the number of wins in the first $h$ draws.

Now let $n=2r\ge h$ and abbreviate $T_r=T_{r,r}(h,a)$. Counting the
insertion of one win and one loss gives the [identity](../formal/SameVerdict/Sign/Urn.lean)

$$
\begin{aligned}
(n+2-h)(n+1-h)T_{r+1}
={}&(n+2)(n+1)T_r\\
 &+(2a-1-h)a\,M_{r+1,r}(h,a).
\end{aligned}
$$

The denominator $\binom nh$ scales by the same factors without the last
term. That term is nonnegative. Hence the tail probability increases
weakly up to $r=\lfloor(h+U)/2\rfloor$. For $U=0$ use
$c_h=\lfloor h/2\rfloor+1$ directly. The [envelope proof](../formal/SameVerdict/Sign/Test.lean)
uses integer comparisons throughout.

### Counting the next boundary

During calibration only, let $a=c_h-1$, $b=h-a$. In the current balanced
urn, keep the numbers of $h$-subsets with more than $a$ wins, exactly $a$
wins and any number of wins. Denote them by $A,B,C$. Start at $(0,1,1)$
for $h=0$. Interlacing leaves just one question for the next row. Does
$a+1$ still pass?

Count $(h+1)$-subsets with at least $a+1$ wins in the current urn. Extend
each subset above the boundary by any unused item, or one on the boundary
by a win. Each new subset is counted $h+1$ times, giving

$$
D=\frac{(2r-h)A+(r-a)B}{h+1}.
$$

If $h+U$ is even, the urn stays fixed and the candidate tail count is
$A'=D$. If $h+U$ is odd, the next urn gains one win and one loss. Split
according to taking neither, exactly one, or both new items.

$$
A'=D+(2A+B)+\frac{hA+bB}{U}.
$$

For the last term we need old $(h-1)$-subsets with at least $a$ wins.
Deleting any item above the boundary, or a loss at the boundary, counts
each such subset $2r-h+1=U$ times. At $h=0$ this term is zero.

Let $r'$ be the new half-size and $C'=\binom{2r'}{h+1}$. Increase the
cutoff by $\Delta=1$ if $a<b$ (the candidate is at or below half) or
$A'>\alpha C'$. Otherwise $\Delta=0$. Equality at the level passes.
The next triple is

$$
\left(A'-\Delta B',\,B',\,C'\right),\qquad
B'=\binom{r'}{a+\Delta}\binom{r'}{b+1-\Delta}.
$$

The [integer recurrence](../formal/SameVerdict/Sign/Calibration.lean) cancels
consecutive binomial factors. Write $(x,y)$
for $(a,b)$ if the cutoff rises and $(b,a)$ otherwise. In both cases
$x$ is the count that increases. For example,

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

The [round bound](rounds.md) needs control over a block of $j$ ties
starting anywhere. With $C=\lfloor\sqrt{4+1/(2\alpha)}\rfloor+1$,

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

The inequality holds directly for $h=0,1$. At $a=c_h-1$ the test
fails. If $2a>h$ its tail exceeds $\alpha Z$, hence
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

Thus passing in the new row implies passing in the old row, so
$c_{h+2}\ge c_h+1$. To bound the increase from above, compare the
last term and the old atom to the new atom. Cancelling binomial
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
If $2kD\le h+1$, its coefficient is at most one. Raising the threshold
one more win removes that entire atom. Consequently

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
