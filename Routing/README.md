# An almost-cover for additive routing in the Collatz inverse tree

> **Update.** [Version 2](Diagonal.md) proves the stronger exponent 360 using a signed digit expansion and diagonal placement. Its [Lean verification](https://github.com/placeparks/lean-proofs/actions/runs/48899139280) passed. This page preserves the earlier written argument for 870.

**Research preprint by [Hannan Shoukat](https://orcid.org/0009-0007-8885-691X), with OpenAI Codex assistance · 12 December 2026**

This is a proposed extension of Rahil Banthia's [*Additive routing in the Collatz inverse tree*](https://github.com/anotb/collatz-density/blob/3b571f66439592ad18f09e9ebcc9cbd110e895d0/additive-routing/collatz-routing.tex) and his [Lean package](https://github.com/anotb/collatz-density-local/tree/0f1a66dc3d2ceb5f80d608447a8b6fc637759502). The block construction, two directions of growth, carry correction and final counting theorem are his. The proposed change is to allow a small exceptional fraction in the **difference set** and use typical signed binary weights to shorten its sums. The final routing conclusion still has to hold for **every** class.

**Status.** Written argument, pending independent review. The companion Lean file checks numerical parameters only. No claim of priority, full formal verification or resolution of the Collatz conjecture is made. The final implication uses Banthia's fixed-time counting theorem as an input.

## Proposed bound

For every natural $N$, at least $\lfloor N/2^{2^{870}}\rfloor$ odd integers $N/5<s<N$ reach 1 within both $\lfloor 10.42818\log s\rfloor$ ordinary Collatz steps and $\lfloor3.47606\log s\rfloor$ Syracuse steps. Here $\log$ is natural. An ordinary odd step is $x\mapsto3x+1$ and each halving costs a step. A Syracuse step takes the odd part of $3x+1$ from odd $x$.

Banthia's exponent in the same notation is 2560. In the coarser notation $2^{-2^{2^K}}$, the proposed bound implies $K=10$ since $870<1024$. It is still numerically tiny. The floor is zero for $N<2^{2^{870}}$.

## 1. Allowing exceptional residues

Use Banthia's notation at an integer precision $2^{120}\le n\le 2^{436}$,

$$
P=3^{n-1},\quad Q=3^{63},\quad L=2\cdot3^{62},\qquad
\alpha=9/5,\quad \delta=1/100.
$$

Let $T$ be a set of translations in $\mathbb Z/P\mathbb Z$. Suppose the $k$-fold sumset satisfies

$$
|kT-kT|\ge e^{-\delta}P,\qquad 2k\cdot62\alpha\le n. \tag{1}
$$

For nonempty $A$ put $d(A)=\log(P/|A|)$ and $f(A)=\max(0,d(A)-\delta)$. The Plünnecke–Ruzsa inequality in [Banthia's growth lemma](https://github.com/anotb/collatz-density-local/blob/0f1a66dc3d2ceb5f80d608447a8b6fc637759502/Level/Route/Growth.lean) gives

$$
e^{-\delta}P\le |kT-kT|\le |A|(|A+T|/|A|)^{2k}.
$$

Taking logs and subtracting $\delta$ yields

$$
d(A+T)-\delta\le (1-1/(2k))(d(A)-\delta).
$$

Taking positive parts and using $1-\alpha x\le (1+x)^{-\alpha}$ for $x\ge0$ now gives

$$
f(A\pm T)\le \left(\frac{n}{n+62}\right)^\alpha f(A). \tag{2}
$$

The same proof applies to $-T$. The shift by $\delta$ is made once in the definition of $f$, so the error does not grow with the number of steps. This is why a nearly complete difference set can still suffice for routing to every target.

## 2. A typical binary window

Set

$$
a=8192,\quad t=\lceil n/310000\rceil,\quad B=at,\quad M=60B,\quad
w=1370t,\quad h=L+10^6,\quad k=w+1+h.
$$

We have $t\ge2^{101}$, $2k\cdot62\alpha\le n$, $M+h+L+70<4n$, and $2^M\ge P$. For the last comparison use $3^{200}<2^{317}$ and $1550\cdot317<491520$. Other numerical inequalities are recorded in [Params.lean](Params.lean).

**Lemma.** Except on a fraction at most $2\cdot2^{-75}$ of the $B$-bit strings, the represented integer modulo $2^B$ is a sum of precisely $w+1$ powers of two minus a sum of the same length, with exponents in $[0,B)$ and repetitions allowed.

**Proof.** Split the input into $t$ independent uniform chunks of $a$ bits. For a chunk $v$, repeatedly emit a digit $d$ equal to zero for even $v$, or $2-(v\bmod4)$ for odd $v$, and replace $v$ by $(v-d)/2$. This is the non-adjacent signed binary representation. Positions are numbered from zero. After $i$ steps the residual is at most $2^{a-i}$ for $0\le i\le a$, so only positions $0,\ldots,a$ can be used.

For completeness let $U_a,V_a$ be the **sums** of the counts of positive and negative digits, respectively, over the whole chunk alphabet. For $a=0$ both are zero and for $a=1$ they are 1 and 0. For either sequence $F$,

$$
F_a=F_{a-1}+2F_{a-2}+2^{a-2}+\epsilon,\qquad a\ge2,
$$

where $\epsilon=1$ for positive and 0 for negative digits. Even inputs contribute $F_{a-1}$. Inputs $4v+1$ and $4v+3$ emit opposite signs followed by a zero, then continue from $v$ and $v+1$. The shifted range replaces zero by $2^{a-2}$, accounting for the extra positive digit.

Writing $m_a=F_a/2^a$, induction gives $m_a\le a/6+2-2^{-a}$ for either sign. Substitution in the recurrence gives the same bound or better. In particular each mean is less than 1368 at $a=8192$. Each count is at most $a$ by non-adjacency. By independence the variance of the total for either sign is at most $ta^2$. Chebyshev bounds the probability of exceeding $1370t$ by $a^2/(4t)\le2^{-75}$ for each sign.

Concatenate by shifting chunk $i$ by $ai$ places, starting at $i=0$. A digit at the very top position $B$ may be discarded modulo $2^B$. Internal overlaps are allowed. Add $2^{B-1}$ to both lists, then split that term repeatedly on each side, replacing $2^j$ by two terms $2^{j-1}$ until the desired length is reached. At most $w\le B-1$ splits are needed on either side. This proves the lemma.

## 3. From windows to a large difference set

An inverse Syracuse step with valuation $e\ge1$ is $x\mapsto (2^ex-1)/3$ when integral. Group 62 steps with total valuation $4n$. For strictly decreasing integer exponents $4n>b_0>\ldots>b_{60}>0$, the endpoint is

$$
\frac{2^{4n}x-H(b)}{3^{62}},\qquad H(b)=2^{b_0}+\sum_{j=1}^{60}3^j2^{b_j}+3^{61}.
$$

Differences of the successive exponents, including the two endpoints $4n,0$, give the valuations. Integrality of the endpoint implies integrality at each step by successive reduction modulo 3, as in Banthia's block lemma.

Fix an input unit residue $z\bmod Q$ and an output digit $y=1$ or 2. Let $T$ consist of all integral translations

$$
\frac{2^{4n}z-3^{62}y-H(b)}{Q}\pmod P .
$$

For an input $z+Qu$, the possible outputs in this digit are $y+3(2^{4n}u+T)$ modulo $3^n$.

Take $x$ uniform on $0,\ldots,2^M-1$. We will encode $2x$ using $k$ translation differences. Use $w+1$ pairs of blocks and set $a_j=1+(60-j)B$. Put each $b_j$ in $[a_j,a_j+B)$ for $1\le j\le60$. Work in order $j=60,59,\ldots,1$. Starting with the target $2Qx$, subtract all lower contributions, divide by $2^{a_j}$, then multiply by the inverse of $3^j$ modulo $2^B$. Apply the lemma to this next window. Fix deterministic choices depending only on the window. This leaves the residual divisible by $2^{a_j+B}$.

**Why typical windows suffice.** At stage $i=60-j$, condition on the low $iB$ bits of $x$ after all previous successes. All previous contributions, including carries, are determined by these bits. The next required residue is an affine function of the next $B$ bits with odd multiplier $Q(3^j)^{-1}$. It is therefore exactly uniform. The union bound over 60 positions and both signs gives failure probability at most $120\cdot2^{-75}$.

Complete $b_0$ independently in $(M,M+L]$ for each block. The prescribed power of two modulo $Q$ is a unit and 2 generates the unit group, of order $L$ (equivalently use $\nu_3(4^{3^r}-1)=r+1$). These terms vanish modulo $2^{M+1}$. The constants $3^{61}$ cancel in differences. Taking the translation differences in reverse order to account for the minus sign, their sum as integers equals

$$
2x+2^{M+1}c .
$$

Indeed multiplication by $Q$ gives the required congruence and $Q$ is odd. Each $H$ is below $2^{M+L+128}$, so $2^{M+1}|c|\le(w+3)2^{M+L+128}$ and $|c|<2^h$ since $w+3\le n\le2^{436}$.

Use Banthia's carry correction. For $0\le j\le M+h$, take identical $b_i=j+70-i$ for $1\le i\le58$ and the last two exponents $(j+7,j+4)$ versus $(j+3,j+1)$. Their difference in $H$ is

$$
3^{59}2^j(2^7+3\cdot2^4-2^3-3\cdot2)=Q2^{j+1}.
$$

The same leading exponent in $(j+70,j+70+L]$ therefore completes both, giving either sign of $2^{j+1}$ in $T-T$. Use the bits of $|c|$ starting at $j=M$, padding with zeros to exactly $h$ differences. This puts $2x\bmod P$ in $kT-kT$.

Finally, every residue modulo $P$ occurs as $2x$ at least $\lfloor 2^M/P\rfloor\ge 2^M/(2P)$ times. If a residue is missing, **all** of its representatives failed. The missing fraction is at most $240\cdot2^{-75}<2^{-60}$, so (1) follows from $-\log(1-2^{-60})<1/100$.

## 4. Routing to every target

Fix $2^{120}\le q\le 2^{122}$ and a target unit modulo $3^q$. At precision $n=q+62i$, a unit is good if $i$ successive blocks with totals $4(n-62),4(n-124),\ldots,4q$ can take it to the target through unit endpoints. All other units are bad. Within the digit $y$, let $G_n(y),B_n(y)$ be the sets of remaining coordinates modulo $3^{n-1}$.

The following two inequalities hold when the set on the right is nonempty, and then the left set is nonempty too.

$$
\begin{aligned}
f(G_{n+62}(y')) &\le (n/(n+62))^\alpha f(G_n(y)),\\
f(B_n(y)) &\le (n/(n+62))^\alpha f(B_{n+62}(y')) .
\end{aligned}
$$

For the first inequality partition the higher precision digit $y'$ into parts indexed by $z\bmod Q$ with that digit. In every part the good coordinates include the inverse image of $G_n(y)-T$ under multiplication by $2^{4n}$, a bijection. Use (2) and average the resulting lower bounds on fractions. For the second inequality take a part with at least the average bad fraction. Its bad coordinates, multiplied by $2^{4n}$ and added to $T$, give a subset of $B_n(y)$. Apply (2) again. The function $f$ decreases with the fraction of occupied coordinates in either comparison.

Put $R=q+62\cdot2^{186}$ and $U=q+62\cdot2^{430}$. Thus $2^{191}\le R\le2^{192}$ and $2^{435}\le U\le2^{436}$. Starting with the one target at $q$, iterate the first inequality up to $R$. In each digit the ordinary deficit of the good set is at most

$$
\delta+q\log 3\,(q/R)^\alpha\le\delta+(\log 3)2^{(14\cdot122-9\cdot191)/5}<\log 2.
$$

If any bad class remained at $U$, iterate the second inequality down to $R$ from its digit. In each digit the ordinary deficit of the bad set would be at most

$$
\delta+U\log 3\,(R/U)^\alpha\le\delta+(\log 3)2^{(9\cdot192-4\cdot435)/5}<\log 2.
$$

In both cases the exponent is at most $-2$. Two disjoint sets cannot each occupy more than half the same digit fiber. Hence every unit at $U$ is good, including the residue of 1. All the blocks lift to actual inverse steps starting from 1 because the higher precision at each step retains the required input residue.

## 5. The seed and the counting input

Use Banthia's Row B value $q_B=3984360917365285336676777750216164893$ and set $q=q_B+1$. Put $I=2^{430}$. For an arbitrary class $d\bmod3^{q_B}$ route 1 to the unit $(3d+1)/2\bmod3^q$, where division uses the modular inverse. Let the actual odd endpoint be $v$. One more inverse step gives the odd integer $s=(2v-1)/3\equiv d\bmod3^{q_B}$.

Each integral inverse step with input $x$ and output $x'$ satisfies $2^{e-2}x\le x'<2^ex$. Every block has total valuation at least $4q$ and at most $4U$. Thus

$$
2^{100000I}\le v\le 2^{4I(q+62I)},\qquad
4I(q+62I)\le 2^{868}.
$$

As $v/2\le s<v$, we get $2^{66176}<s<2^{2^{868}}$. It reaches 1 in $62I+1\le2^{437}$ Syracuse steps.

This supplies the mathematical hypothesis `FormAq` with height parameter $H=2^{868}$ and step parameter $R_0=2^{437}$, by the conversion in [Finish.lean](https://github.com/anotb/collatz-density-local/blob/0f1a66dc3d2ceb5f80d608447a8b6fc637759502/Level/Route/Finish.lean). Use the general theorem `Sched.band_density_of_formAq` in [Window.lean](https://github.com/anotb/collatz-density-local/blob/0f1a66dc3d2ceb5f80d608447a8b6fc637759502/Level/Advance/Window.lean) with $c=2^{482}$ and $e=870$. Besides Row B goodness and its published $a_R(1)\le 2^{352}+1\le c+1$, the required inequalities are

$$
10^8(3R_0+2)\le c,\qquad 5+c+H\le 2^e,\qquad 212+3H\le 2^e.
$$

These give the proposed count with both original localized clocks. This argument invokes the general counting lemma on paper. It does not reuse the published specialized conclusion with a changed exponent.

## Verification boundary

Run the following from this directory with Lean 4.19 and Python 3.

```sh
lean Params.lean
python check.py
```

* [Params.lean](Params.lean) checks the parameter inequalities for the cover, growth, seed and final clock budgets. It has no Mathlib dependency.
* [check.py](check.py) verifies the signed-digit recurrence against exhaustive counts at small widths and evaluates the exact recurrence at 8192 bits. A reduced four-step, two-window example checks triangular encoding, completion, and carry correction for all 65,536 inputs. It does not test the full theorem by enumeration.
* The main review targets are the near-full difference-set estimate, the clipped deficit through both fiber comparisons, and the precise interface to Banthia's fixed-time count. A full Lean verification would require these arguments to be formalized and the upstream package compiled at its pinned version.

The presentation adapts the constructions and notation in [Banthia's paper](https://github.com/anotb/collatz-density/tree/3b571f66439592ad18f09e9ebcc9cbd110e895d0) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The signed-weight estimate, replacement of the full cover, and numerical choices above are proposed changes. No endorsement from the prior author is implied.
