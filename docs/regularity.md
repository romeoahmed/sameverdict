# How much credit does a tie earn?

[Sign test](sign-test.md) · [Round bounds](rates.md) · [Lean](../formal/SameVerdict/Sign/Regularity.lean)

A tie reduces exactly one of the [two remaining quotas](sign-test.md#dispatch-from-a-partial-panel).
For timing, a particular tie can therefore act like a win or a loss.
The [shuffle argument](rates.md#upper-bound-from-the-last-open-position)
treats each tie as half a win. How much error can that introduce over
a block of $b$ ties?

Write $c_h=c_h(k)$ for the [conditional cutoff](sign-test.md#the-terminal-test)
at $h$ non-ties, margin $k$ and fixed unsampled count $U$. With
$C=\lfloor\sqrt{4+1/(2\alpha)}\rfloor+1$, the answer is

$$
\boxed{\left|c_{h+b}-c_h-\frac b2\right|\le(6C+1)\sqrt b
\qquad(h\ge k,\ b\ge0).}
$$

The left side is the discrepancy in tie credit as the maximum number
of non-ties falls from $h+b$ to $h$. The constant depends only on the
level. The restriction $h\ge k$ matters. Below the margin, $c_h=h+1$ and every
step has slope one. Those rows already force retention. The [round proof](rates.md#the-result)
needs the estimate only while both decisions are possible.

The result is uniform in the number of unsampled units and the
margin. The constant is a proof bound. For a specific panel, use the
[cutoff recurrence](sign-test.md#computing-the-whole-table) to find
the actual credit.

The proof controls $D=2c_h-h-k$, the excess of the required gain
over the margin. First bound $D$ globally. Next show that shifting
two rows at a time never decreases it. On a sufficiently short
interval its total increase is at most two, even when the maximizing
urn changes. Finally cover a long interval by short ones.

## Global width from marked pairs

First set $k=0$. In a balanced urn of $r$ wins and $r$ losses put
$M_i=\binom ri\binom r{h-i}$ and $Z=\binom{2r}h$. Mark a selected win
and a selected loss. Counting by the draw and then by the marked pair
gives, for $h\ge2$,

$$
\sum_i i(h-i)M_i=r^2\binom{2r-2}{h-2}.
$$

Use $(2i-h)^2=h^2-4i(h-i)$, symmetry and
$h(h-1)Z=2r(2r-1)\binom{2r-2}{h-2}$ to obtain

$$
2\sum_i [2i-h]_+^2 M_i
=hZ-2r\binom{2r-2}{h-2}\le hZ,
\qquad [x]_+=\max(x,0).
$$

For $h=0,1$ the same bound follows by inspection. At $a=c_h(0)-1$ the
test fails. If $2a>h$, the [maximizing urn](sign-test.md#which-urn-maximizes-the-tail)
is balanced, so its tail above or at $a$ exceeds $\alpha Z$.
The corresponding terms in the sum imply $[2a-h]_+^2\le h/(2\alpha)$.
This also holds for $2a\le h$. Adding two and using Cauchy–Schwarz gives

$$
2c_h(0)-h\le2+\sqrt{h/(2\alpha)}\le C\sqrt{h+1}.
$$

Return to $k\le h$. Delete one designated win from the urn and reduce
the draw, threshold and margin by one. In a uniform order, reaching
the old threshold implies reaching the new one. Urns with too few wins
contribute zero. Repeating gives $c_h(k)\le c_{h-k}(0)+k$. A null
census supplies the lower bound. Thus, with $t=h-k+1$,

$$
\boxed{1\le D=2c_h(k)-h-k\le C\sqrt t.}
$$

See [Spread](../formal/SameVerdict/Sign/Spread.lean) and
[`critical_add_margin`](../formal/SameVerdict/Sign/Test.lean).

## What changes when we add a pair?

On the null boundary write $w=r+k$, $n=w+r$. For a threshold $a$ with
$D=2a-h-k>0$ use the [counts](sign-test.md#the-terminal-test)

$$
T=T_{w,r}(h,a),\quad Z=\binom nh,\quad
M=M_{w,r}(h,a),\quad P=M_{w,r}(h+1,a).
$$

A prime adds one win, one loss, two draws and one required win.
Both $D$ and $n-h$ stay fixed. For $X=(h+2)(h+1)$ and
$Y=(n+2)(n+1)$, the [shift identity](../formal/SameVerdict/Sign/Shift.lean) is

$$
\begin{gathered}
XT'=YT+\Gamma P,\qquad XZ'=YZ,\\
\Gamma=(n+2)a-(h+1)(r+1)=(r+1)(D-1)+k(r+1+a).
\end{gathered}
$$

To see the correction, insert the loss first. Call the intermediate
tail $V=T_{w,r+1}(h+1,a)$. The [draw identities](../formal/SameVerdict/Sign/Urn.lean)
give

$$
(h+1)V=(n+1)T+aP,\qquad
(h+2)T'=(n+2)V-(r+1)P.
$$

In the second equation, marking a loss gives
$(h+2-a)M_{w,r+1}(h+2,a)=(r+1)P$. Eliminate $V$.

Since $\Gamma\ge0$, the normalized tail cannot decrease. Set
$a=c_{h+2}-1$. If $a>h$, then $c_h\le a$ immediately. Otherwise the
null census forces $2a>h+k$. Shift the worst boundary urn for $a$
forward. Passing at $a+1$ in the new row implies passing at $a$ in
the old one. If no such urn contains $a$ wins the old tail is zero.
In either case $c_{h+2}\ge c_h+1$.

## One extra win pays for a short interval

Start at $a=c_h$, $D=2a-h-k$ and $t=h-k+1$. We claim

$$
\boxed{j\le c_{h+2j}-c_h\le j+1\qquad\text{if }10jD\le t.}
$$

Only the upper bound remains. We want the tail at $a+j+1$ to pass.
Choose the maximizing urn **at that final threshold**. Let it have
$R$ losses and $R+k$ wins. If it has too few wins the claim follows.
Otherwise remove $j$ pairs to get $r=R-j$ and $w=r+k$. This urn
fits the starting row since $w\ge a+1$ and
$h<2a-k\le 2r+k\le h+U$.

### The peak controls the unused wins

Along the path to the last row, each shift preserves $L=w-a\ge1$.
For any peak at threshold $a$ the formula for its location implies
$k(w-a)\le r(D-1)$. Indeed $r(k+1-D)\le k(a-k)$, including when
$k+1-D\le0$. The final threshold has excess $D+2$ and leaves $L-1$
unused wins. Thus

$$
k(L-1)\le R(D+1),\qquad kL\le 3(r+1)D+k.
$$

The second inequality uses $10j\le t\le2(r+1)$, hence
$R=r+j\le3(r+1)/2$, and $D+1\le2D$. It holds at every later step
as $r$ increases. This is where using the final peak matters.

### Measure each correction in units of the next atom

In this subsection $M$ and $M'$ are the masses at the current and
next thresholds, before normalization. Cancelling binomial factors gives

$$
YM\le(h+2)^2M',\qquad
(w+1)(r+1)P=(a+1)(L+D)M'.
$$

For the first inequality, $M=0$ at the sentinel. Otherwise
$(w+1)(r+1)M=(a+1)(h-a+1)M'$. The draw is at least as imbalanced
as the urn, $k/(n+2)\le(2a-h)/(h+2)$. Square and subtract from one
to compare the two products.

Now $L+D=r+a-h\le r+1$ and $\Gamma\le(w+1)(D+2k)$. Using the
unused-win bound on the middle term,

$$
\begin{aligned}
t(D+2k)(L+D)
&=tD(L+D)+2tkL+2tkD\\
&\le 7tD(r+1)+2tk+2tkD\\
&\le 8D(t+k)(r+1).
\end{aligned}
$$

The last step uses $D\ge1$ and $t\le2(r+1)$. Since $t+k=h+1$ and
$a+1\le h+2$, we have the two estimates needed for iteration

$$
t\Gamma P\le 8DXM',\qquad tYM\le X(t+2)M'.
$$

### Sum the excess over the level

Now index these masses and tails by the shift number $i$. Put
$t_i=t_0+2i$. Starting from
$T_0\le\alpha Z_0$, induction gives

$$
t_0^2(T_i-\alpha Z_i)\le 8iD\,t_i M_i.
$$

Indeed multiply the old bound by $Y$ and apply the shift identity.
The old contribution is at most $8iDXt_{i+1}M_{i+1}$. The new term
$t_0^2\Gamma P$ costs at most $8DXt_{i+1}M_{i+1}$ since
$t_0^2\le t_i^2$. Cancel $X$. At $i=j$, the condition $10jD\le t_0$
implies $8jD(t_0+2j)\le t_0^2$. Increasing the threshold by one removes
$M_j$, so the tail passes in the chosen worst urn. This proves the
[short-interval estimate](../formal/SameVerdict/Sign/Drift.lean).

## Covering an arbitrary interval

Let $S=\lfloor\sqrt j\rfloor+1$. We show
$0\le c_{h+2j}-c_h-j\le4CS$.

- If $t<25S^2$, global width at the endpoint gives
  $2c_{h+2j}-(h+2j)-k\le C\sqrt{t+2j}\le6CS$. Subtract the
  starting excess and divide by two.
- Otherwise split the $j$ shifts into blocks of at most
  $B=\lfloor\sqrt j/(4C)\rfloor+1$. Since $4CB\ge S$ and $j<S^2$,
  at most $4CS$ blocks suffice. If $B=1$, interlacing costs at
  most one extra win per block. If $B>1$, then $10CB\le5S\le\sqrt t$.
  The width bound ensures $10BD\le t$ at every block start.

Finally take $j=\lfloor b/2\rfloor$. An odd last step changes the
cutoff by at most one. For $b\ge1$, $2S\le3\sqrt b$ (square both sides,
or check $j=0$ separately and use $S\le2\sqrt j$ otherwise).
This proves the [claimed bound](../formal/SameVerdict/Sign/Regularity.lean).
