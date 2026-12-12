# A square-root logarithmic lower bound for Collatz deadline losses

Research draft by [Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) with OpenAI Codex assistance · 12 December 2026

[Research supplement, v1](Supplement.md) · [Reproduction](Supplement.md#reproduction) · [AI disclosure and CC BY 4.0 for prose](Supplement.md#authorship-and-reuse)

**Status.** This is a proposed analytic argument using the four external estimates below. It is unrefereed and has not been fully formalized. Neither an upper bound resolving Collatz nor a claim of priority is made here.

**What would a single counterexample force?** Compare each number with its odd child, twice the number minus one. Record a loss when the parent reaches 1 on time and the child misses its own deadline. The proposed result says that if even one positive integer never reaches 1, those losses must accumulate at a minimum rate across binary levels. A child that misses the deadline can still reach 1 later.

## Statement

Use the shortcut Collatz map $T(2n)=n$, $T(2n-1)=3n-1$. Fix a target $t$ and let $\tau_t(x)$ be the first visit time, counting time zero and assigning $+\infty$ if there is no visit. Put
$$
 I_i=(2^i,2^{i+1}]\cap\mathbb N,\qquad
 U_i(t)=2^{-i}\#\{n\in I_i:\tau_t(n)\le5i,\ \tau_t(2n-1)>5(i+1)\}.
$$

For $t=1$ this is the late-deadline statistic in [Lean Assurance Lab, rStation paper 275, C148](https://rstation.ai/problems/collatz/papers/275). Indeed $T(2n-1)=3n-1$ and the odd child uses one step before reaching that value. Paper 275 shows that a counterexample implies $\sum_{1\le i<J}U_i(1)\gg\log^* J$. Here $\log^*$ counts iterations of the binary logarithm until the result is at most 1.

**Proposed theorem.** For all sufficiently large integers $J$,
$$
  \sum_{i=\lceil(\log_2 J)/100\rceil}^{J-1}
         \frac{U_i(t)}{\sqrt i}\ \ge c_t>0 . \tag{1}
$$

* For $t=1$ this holds if a positive Collatz counterexample exists. The constant may depend on that counterexample.
* For $t=5$ this holds without a hypothesis on the truth of Collatz.

In particular, a counterexample would imply
$$
 \sum_{1\le i<J} U_i(1) \gg \sqrt{\log J}.
$$
Thus a liminf of zero for this sum divided by $\sqrt{\log J}$ would prove Collatz. We do not know whether that liminf is zero. The weighted version also rules out $U_i(1)=O(1/(\sqrt i\,(\log i)^{1+\epsilon}))$ under a counterexample for any $\epsilon>0$.

The proof works as well for the ordinary map with deadlines $8i$ in place of $5i$. We treat both clocks together. Let $u=0$ for shortcut steps and $u=1$ for ordinary steps, so the deadline coefficient $D$ is 5 or 8 respectively. Put $\alpha=\log_2 3$ and $d=2-\alpha$. What matters for the following transport is
$$
 Dd>2+u.
$$

**Idea.** Comparing adjacent binary levels one at a time would charge every loss in between. We instead follow a prescribed number of odd steps that typically remove nearly half the binary digits. The number of halvings fluctuates by about $\sqrt i$. Only the variations around the destination level need to be paid. Each level then receives a total weight of order at most $1/\sqrt i$.

## 1. Inputs and notation

We use the following results as inputs. The first two suffice for the profile comparisons in §§2–4.

1. **Joint mixing.** For independent $a_h$ with $\Pr(a_h=r)=2^{-r}$ for integers $r\ge1$, let $S_k=\sum_{h\le k} a_h$ and $F_k=\sum_{h=1}^k 3^{h-1}2^{-S_h}$. In the law of $(S_k,F_k\bmod 3^k)$, replacing the residue by a uniform lift of its reduction modulo $3^m$ costs $O_A(m^{-A})$ in total variation, for $1\le m\le k$ and every fixed $A>0$. We use [Weaver, paper 5, Theorem 1](https://rstation.ai/problems/collatz/papers/5), which also describes the derivation from Allikvere. This is an average over sums, with no per-sum estimate required.
2. **Counted meetings.** For a fixed integer shift $h\ne0$, the proportion of residues modulo $2^R$ on which the two shortcut paths have failed to agree in both state and odd count by time $R$ is at most $C\sqrt{(1+\log(2+|h|))/R}$, uniformly in $h$. See [Petojević and Tamura, Theorem 13.19](https://arxiv.org/pdf/2611.39424#page=87) and the [attribution of the classical case to Leen](https://arxiv.org/pdf/2611.39424#page=4). The event depends only on the low $R$ bits. Shifting a start by $2^R a$ translates its endpoint by $3^b a$ when the odd count is $b$.
3. **Positive density for a fixed target.** For each positive target $v$ coprime to three, [Lau, Theorem 1.3](https://hexagonmath.org/pdf/2610.00249v2#page=1) gives at least $\lfloor c(v)N\rfloor$ odd starts below $N$ reaching $v$ within $10.46\ln(n/v)$ ordinary steps.
4. **A rotation estimate.** For large $q$ and $p$ nearest to $q\alpha$, $|q\alpha-p|\gg q^{-7.616}$. See Rhin's estimate as stated in [Siefken, Proposition 31](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf#page=27).

Fix $t\in\{1,5\}$ and suppress it from the notation. Define $g(n)=\mathbf1_{\{\tau(n)\le Di\}}$ for $n\in I_i$, $i\ge0$, and set $g(1)=\mathbf1_{\{t=1\}}$. For $x\in(1,2]$ put
$$
 f_s(x)=g(\lceil2^s x\rceil),\qquad
 A_{s,B}(x)=\mathbf1_{\{\tau(\lceil2^s x\rceil)\le B\}} .
$$
The scale $s$ may be real. The budget $B$ is constant across the entire interval and may be a negative integer (giving the zero function) or $+\infty$ (meaning a finite visit). Let $P_r$ be averaging on the right-closed dyadic cells of length $2^{-r}$ on $(1,2]$ for integer $r\ge0$. All integrals and norms below use Lebesgue measure on this interval unless stated otherwise.

Write $p_i=\int f_i$ and $v_i=\|f_{i+1}-f_i\|_1$. On each parent cell its two equal halves correspond to $2n-1$ and $2n$. A certified parent always certifies its even child. Thus $\int f_i(1-f_{i+1})=U_i/2$, and
$$
 v_i=U_i+p_{i+1}-p_i . \tag{2}
$$
There is no independence assumption in (2).

## 2. Estimates for constant budgets

We record the details needed for iteration. All estimates are uniform in the constant integer budget. When $z$ is a large real scale, taking $R=\lfloor z/2\rfloor$ in input 2 ensures that neither path from a fixed proportional range about $2^z$ has reached the fixed target in the prefix. Counted agreement gives identical elapsed ordinary times as well as identical shortcut times. In such a range the fraction of different answers at a fixed shift $h$, $1\le |h|\le 2^{z/2}$, is
$$
 O\left(\sqrt{\frac{1+\log(2+|h|)}{z}}+2^{-z/2}\right).
$$
The final error covers incomplete periods. In particular,
$$
 \|A_{z,B}-A_{z-1,B-1}\|_1\ll z^{-1/2},\qquad
 \|A_{z,B}-P_r A_{z,B}\|_1\ll\sqrt{(1+z-r)/z}
     \quad(0\le z-r\le z/3). \tag{3}
$$
For the first estimate compare $\lceil2^z x\rceil$ to the even integer $2\lceil2^{z-1}x\rceil$, which differs by at most one. For the second, bound the mean deviation by the mean pair discrepancy within each cell. For cells of physical length $H=2^{z-r}$, each pair of distinct integer sites has integration weight at most $2^{-z}/H$, up to an absolute factor for cut cells. Sum the full-range mismatch bounds for the at most $2(H+1)$ nonzero shifts.

### Transfer of cell averages

Put $b=z-r$, $0<b\le z$ and take integers $k$ with $b/22\le k\le b/4$. For large $b$ take the sum $S=S_k$ conditioned on $1.99k\le S\le2.01k$ and write $M=S-2k$. Then
$$
 \left\|P_r A_{z,B}-
    \mathbb E P_r A_{z-dk-M,\,B-(2+u)k-M}\right\|_1
 \ll z^{-1/2}+e^{-c b}. \tag{4}
$$

**Word counting.** For an odd input $n$ prescribe, in order, the exponents $a_k,\ldots,a_1$ of the powers of two removed in its next $k$ Syracuse steps. The output is $y=\lambda n+F_k$, $\lambda=3^k2^{-S}$, the elapsed clock is $S+uk$, and $0<F_k\le(3/2)^k$. Each word occupies one odd class modulo $2^{S+1}$ and maps bijectively to the odd class $y\equiv F_k\bmod3^k$ in its image interval. Reverse each step using $(2^{a_i}y-1)/3$ to check this assertion. Each division is integral by successive reduction modulo 3 and each inverse output is odd. The real size interval enforces positive inputs. For central words $n/2^S>t$ for large $z$, so there is exact agreement of the source test with the output test at budget $B-S-uk$.

On a physical cell $I$ of length $H=2^b$, replace the source mean by the odd-class mean normalized by $2/H$. The aggregate error over cells is $O(z^{-1/2}+H^{-1})$ by adjacent agreement and end rounding. For a central word the contribution to this normalized mean is exactly its probability $2^{-S}$ times
$$
 \frac{Q}{\lambda H}
 \sum_{\substack{y\in \lambda I+F_k\\y\equiv a\bmod Q}} \mathbf1_{\{\tau(y)\le B-S-uk\}},
 \qquad Q=2\cdot 3^k ,
$$
where $a$ is the prescribed odd class. Indeed $2^{-S}Q/\lambda=2$. Each such normalized row is bounded by $1+Q/(\lambda H)$ and $Q/(\lambda H)=2^{1+S-b}\ll e^{-cb}$. Removing the real shift $F_k$ costs $O((Q+F_k)/(\lambda H))\ll e^{-cb}$. The probability of discarded words is exponentially small by geometric concentration. Their actual proportion on each cell is also exponentially small, by the same counting with test identically one and subtraction from the total odd count. Conditioning costs $O(e^{-cb})$ in a bounded mean.

**Residue comparison.** Retain $S$ throughout. At level $m\le k$ put $q=2\cdot3^m$. The row modulo $q$ is the average over its $3^{k-m}$ odd lifts at level $k$. Let $z'=z-dk-M$. For any fixed $S$ and row, its difference from the unrestricted mean over $\lambda I$, averaged in absolute value over source cells, is
$$
 O\left(\sqrt{(1+m)/z}+3^m 2^{-z'/2}+q/(\lambda H)\right). \tag{5}
$$
To see this, divide each $\lambda I$ into full periods of $q$ consecutive integers and two fragments. The fragments and integral rounding cost $O(q/(\lambda H))$. Compare each row representative with each site in its period. For each fixed shift $|h|<q$ extend the count of mismatches to all representatives in the whole output octave, then drop the parity restriction, keeping the class modulo $3^m$. As $3^m$ is odd, successive members of the progression cycle through all classes modulo $2^{\lfloor z'/2\rfloor}$. Input 2 bounds their mismatch count by
$$
 O\left(\frac{2^{z'}}{3^m}\sqrt{\frac{1+m}{z'}}+2^{z'/2}\right).
$$
The enlarged range for the second member stays proportional to $2^{z'}$. Summing over shifts and dividing by $2^{z'}$ gives (5). Here $z'\ge0.89z$, $3^m\le 2^{0.397z}$, so the last two errors in (5) are exponentially small in $b$.

Let $\mu_m$ denote the conditioned joint law of $S$ and the residue at level $m$. For $m\ge2$ subtract the uniform lift of $\mu_{m-1}$ from $\mu_m$. The signed difference has zero sum at each $S$, and its total absolute mass is $O((m-1)^{-3})$ by input 1 and projection. Conditioning multiplies the bound by at most a fixed constant because it uses only $S$. Telescope these differences from level 1 to $k$. In each difference subtract the unrestricted mean at the same $S$, and apply (5). The sum of $\sqrt{1+m}(m-1)^{-3}$ converges. The level-1 term satisfies (5) directly. This proves (4).

## 3. Comparing profiles halfway down

Take any integer $K_0$ for which $s_0=s-dK_0\in[0.48s,0.52s]$, where $s$ is large. Given $s^{2/3}\le W\le s/1000$, let $r$ be any integer with $|r-s_0|\le W$. Use the **unconditioned** centered sum $M=S_{K_0}-2K_0$ and define
$$
 \Phi_B=\mathbb E A_{s_0-M,\,B-(2+u)K_0-M}.
$$
The same function works simultaneously for all these resolutions:
$$
 \|P_r A_{s,B}-\Phi_B\|_1\ll\sqrt{W/s}. \tag{6}
$$

**Deterministic batches.** Begin with a nominal scale $z=s$ and zero accumulated depth. While $z-s_0>5W$, take $k=\lfloor(z-s_0)/12\rfloor$, increase the depth by $k$ and replace $z$ by $z-dk$. There are $O(\log s)$ batches. When this loop ends, the nominal gap $z-s_0$ lies between $4.8W$ and $5W$. The remaining depth $h=(z-s_0)/d$ is an integer between $11W$ and $13W$. It is reserved for a final batch.

Use consecutive independent geometric exponents, one segment for each batch. At accumulated depth $l$ the actual scale and budget are
$$
 z'=s-dl-(S_l-2l),\qquad B'=B-(2+u)l-(S_l-2l).
$$
The probability that $|S_l-2l|>s^{3/5}$ at any batch boundary is $O(\log s\exp(-cs^{1/5}))$. This follows by the exponential moment bound for centered geometric variables at the deterministic depths $l\ll s$. For clarity, $\mathbb E e^{\theta(a_i-2)}\le e^{C\theta^2}$ for small $|\theta|$. Applying Markov's inequality with both signs and $|\theta|$ a small multiple of $s^{-2/5}$ gives the assertion.

Before each loop batch on a good prefix, $b=z'-r$ differs from $z-s_0$ by at most $W+s^{3/5}$. Thus $b/22\le k\le b/4$, and $b\gg W$. Use (4) keeping $P_r$ unchanged. Removing the central conditioning in (4) costs only $O(e^{-ck})$ because the output functions are bounded by one. On bad prefixes the comparison costs at most one, multiplied by their probability. Summing the $L^1$ comparisons over the batches costs $O((\log s)/\sqrt s)$.

**Final batch.** At the end of the loop the physical log cell length $z'-r$ is between $3W$ and $7W$ on good prefixes. Remove $P_r$ by (3) at cost $O(\sqrt{W/s})$. To apply (4) to the remaining $h$ steps insert instead $P_{\lfloor z'-5h\rfloor}$. This new log cell length is between $5h$ and $5h+1$, and after a central sum it is between $4h$ and $5h+1$. The cutoff $W\le s/1000$ ensures both are below one third of their respective scales. By (3) the insertion and removal cost $O(\sqrt{W/s})$. Apply (4) in between and discard the conditioning as before. The total depth is exactly $K_0$ and the resulting average is $\Phi_B$. This proves (6). In particular the fluctuation in (6) has a fixed-depth law, with no random stopping-time assumption.

### A one-sided comparison of the original tests

We will prove
$$
 \int (1-f_s)f_{s_0}\ll
 s^{-1/6}+
 \sum_{0.46s\le i\le0.54s}
   \exp\!\left(-c(i-s_0)^2/s\right)v_i . \tag{7}
$$
Choose $W=s^{2/3}$, $r=\lfloor s_0+W\rfloor$ and $B=D(\lfloor s\rfloor-1)$. Then $A_{s,B}\le f_s$. Since $f_{s_0}$ has $O(2^{s_0})$ jumps, $\|f_{s_0}-P_r f_{s_0}\|_1\ll 2^{s_0-r}$. Self-adjointness of cell averaging and (6) give
$$
 \int(1-f_s)f_{s_0}\le\int(1-\Phi_B) f_{s_0}+O(s^{-1/6}). \tag{8}
$$
For $|M|\le s^{3/5}$, the budget in $\Phi_B$ exceeds $D(s_0-M)$ by
$$
 (Dd-2-u)K_0+(D-1)M-O_D(1)>0 .
$$
This slack is at least a fixed positive multiple of $s$ for large $s$, so it covers rounding to the next octave. Thus the corresponding function dominates $f_{s_0-M}$. The discarded tail has probability $O(\exp(-cs^{1/5}))$. To bound (8) it now suffices to compare two profiles an **integer** number of levels apart.

For a real $a\ge0$ and $i=\lfloor a\rfloor$,
$$
 \|f_{a+1}-f_a\|_1\le 2(v_i+v_{i+1}).
$$
This follows by splitting the integral in physical coordinates at $2^{i+1}$ and extending both pieces to full octaves. Telescope the integer shifts from $s_0-M$ to $s_0$. Each $v_i$ occurs at most twice up to the displayed constant and only when $|M|\ge |i-s_0|-2$. The same geometric moment argument, now with $|\theta|$ proportional to $t/s$, gives
$$
 \Pr(|M|\ge t)\le 2\exp(-ct^2/s),\qquad 0\le t\le s^{3/5}. \tag{9}
$$
Inserting (9) and $|M|\le s^{3/5}$ proves (7).

## 4. Summing the comparisons

Choose the initial scale $s^{(0)}$ uniformly among the integers in $[\lceil J/2\rceil,J-1]$. At each scale $s$ choose $K_0$ uniformly among the integers allowed in §3, independently of earlier choices conditional on $s$, and move to $s_0$. Stop on first reaching a scale $s^{(R)}\le L=(\log_2 J)/20$. The final scale is at least $0.48L$.

Averaging the Gaussian in (7) over $K_0$ costs at most $C/\sqrt{s}$ per index $i$. Indeed the centers are spaced by $d$, there are $\asymp s$ choices and the Gaussian sum before division is $O(\sqrt{s})$. A fixed $i$ can lie in $[0.46s,0.54s]$ for at most a bounded number of nodes along any path because each scale is at most $0.52$ times its predecessor. Also $\sum_{\rm path}s^{-1/6}\ll L^{-1/6}$ by geometric decrease. A path that starts with label zero and ends with label one must have an adjacent zero-to-one transition. Therefore
$$
 \mathbb E\int(1-f_{s^{(0)}})f_{s^{(R)}}
 \ll L^{-1/6}+\sum_{i=\lceil(\log_2 J)/100\rceil}^{J-1} v_i/\sqrt i . \tag{10}
$$
This step only uses (7). The scale choices here are distinct from the word choices used to prove it.

## 5. Separating the two ends

Suppose there is an odd $v$ coprime to 3 such that $v$ and $t$ never visit each other. For $t=1$ a nonconverging orbit gives such a $v$ by taking one odd step and removing powers of two. The fixed cycle of 1 cannot contain this $v$. For $t=5$ use $v=85$, since $5\to16$ and $85\to256$ both lead through powers of two to the cycle of 1.

Let $p(n)$ indicate that $n$ never visits $t$. Both $p$ and $g$ have a positive fraction in every sufficiently large real octave $[X,2X]$. For $p$ use input 3 with target $v$ below $\lfloor X\rfloor$ and lift every odd start by doubling into $(X,2X]$. The lifts are distinct, and the added even states cannot be $t$. The same construction for $t$ gives positive mass for $g$. Here are the time details.

If a start $n$ first visits $t$ after $a$ shortcut steps with $m$ odd inputs, its ordinary time is $a+m$ and
$$
 a=\log_2(n/t)+\alpha m+\sum_{\text{odd inputs }z}\log_2(1+1/(3z)).
$$
All inputs before the first visit are distinct, so the sum is $O(\log(a+2))$ by the harmonic sum bound. Thus the ordinary deadline in input 3 gives
$$
 a\le\frac{1+\alpha\cdot10.46\ln2}{1+\alpha}\log_2 n+O_t(\log\log(n+3)).
$$
The coefficient is below $4.84$. The ordinary bound itself has coefficient $10.46\ln2<7.26$. Both leave linear slack for our deadlines, and each doubling costs just one step. In particular all sufficiently large lifts meet the specified deadline even with the right-closed convention.

For any permitted endpoints $s=s^{(0)},z=s^{(R)}$, put $P(u)=p(\lceil2^{s+u}\rceil)$ and $G(u)=f_z(2^u)$ for $0<u\le1$, viewed on the circle. Both integrals are bounded below by positive constants by the preceding paragraph, with negligible partial cells. Also $G$ has $O(2^z)=O(J^{1/20})$ jumps. For rotation $R_\alpha$ by $\alpha$,
$$
 \|P\circ R_\alpha-P\|_1\ll J^{-1/2}.
$$
Indeed with $y=2^{s+u}$ and $n=\lceil y\rceil$, compare $p(n)=p(2n)$ with $p(2n-1)=p(3n-1)$. The equality on the odd branch holds for large inputs. The rotated argument is $\lceil 3y/2^e\rceil$ for $e=1$ or $2$. Doubling $e$ times preserves its label and produces an integer within bounded distance of $3n-1$. Input 2 for bounded shifts bounds both comparison errors because each implicated adjacent pair occupies measure $O(2^{-s})$.

Let $q$ be the largest continued fraction denominator of $\alpha$ below or equal to $J^{0.45}$. By input 4 and the convergent error bound at the next denominator, $q\gg J^{0.45/7.616}$, so $J^{1/20}=o(q)$. Average $\int PG$ under the first $q$ simultaneous rotations. Replacing each rotated $P$ by $P$ costs $O(q/\sqrt J)$. For $G$ the orbit points are within $1/q$ of a permuted grid, so its average differs from $\int G$ by $O(J^{1/20}/q)$ uniformly. Consequently
$$
 \int PG=(\int P)(\int G)+o(1)\gg_{t,v}1.
$$
Since $p\le1-g$ and $dx\ge(\ln2)\,du$ under $x=2^u$, this gives the required lower bound on the left of (10).

Finally (2) and summation by parts show that replacing $v_i$ by $U_i$ in the weighted sum costs at most $O(1/\sqrt{\log J})$ because $0\le p_i\le1$. This proves (1).

## 6. A bound for pairs that remain separated

Now use ordinary steps and target 1. Let $n$ be uniform on $I_j$, and let the independent gap $h$ be uniform on $1,\ldots,H$. Require $n+h\in I_j$ as part of the event, retaining the denominator $2^j H$. Put $B=8(j+1)$ and $T\ge B$. Let $Q_j(H,T)$ be the probability that at least one path visits 1 by $B$ but the paths have no common value by time $T$ on each arm. The visit times need not agree. This uses the same deadlines as [LateHits](LateHits.md), with an endpoint convention changing probabilities by $O(2^{-j})$.

Write $p$ for the fraction of $I_j$ hitting by $B$ and $q$ for the fraction **missing** by $T$. Then for $H=2^{\lfloor j/2\rfloor}$,
$$
 \boxed{\quad Q_j(H,T)\le \frac{2pq}{p+q}+O(j^{-1/6})\le\frac12+O(j^{-1/6}).\quad} \tag{11}
$$
Use zero for the fraction if $p+q=0$. The error is uniform in $T$, including an unlimited meeting time. The result improves the marginal bound $2\min(p,q)$ when the two groups have comparable sizes. This does not force $Q_j$ to tend to zero.

There is a more precise formula involving much smaller starts. Choose $K_0$ nearest to $j/(2d)$, so $s_0=j-dK_0$ differs from $j/2$ by at most $d/2$. Use $\Phi$ from (6) at $s=j$. For $S\ge B$, write $C_j(H,S)$ for the probability of a same-octave pair with one hit by $B$ and the other missing by $S$. For $j^{2/3}\le W\le j/1000$ and $|\log_2 H-j/2|\le W/3$,
$$
 C_j(H,S)=2\int_1^2\Phi_B(x)(1-\Phi_S(x))\,dx + O(\sqrt{W/j}). \tag{12}
$$
In particular the leading term is independent of $H$ throughout this range. Further,
$$
 C_j(H,T+B)\le Q_j(H,T)\le C_j(H,T).
$$
For the upper bound two hits by $T$ would give a meeting at 1. For the lower bound a meeting on the certified path before its first hit allows the second path to reach 1 within $B$ more steps. A later meeting lies on the three-state cycle and costs at most two additional steps, already covered by $B\ge2$. See the cutoff rule in [Deadline.lean](Deadline.lean).

**Proof of (12).** Let $r_\pm$ be the integers obtained by rounding $s_0\pm W$ toward $s_0$. For large $j$ these are between 0 and $j$. On the source grid the associated fine and coarse cells have integer lengths $m=2^{j-r_+}$ and $N=2^{j-r_-}$. Both $m/H$ and $H/N$ are $O(2^{-W/2})$.

Count ordered pairs at distances between 1 and $H$ in either direction with the first site a hit by $B$ and the second a miss by $S$. Keep the normalization $2^jH$. This counts each desired unordered pair once. Replacing both indicators by their fine cell means costs $O(m/H)$, since complete fine-cell rectangles have exactly the same sum and only strips of width $O(m)$ around the diagonal and distance cutoffs can change. By (6), the fine and coarse averages of either indicator differ in $L^1$ by $O(\sqrt{W/j})$. Replacing the fine averages by the coarse averages thus costs $O(\sqrt{W/j})$ since each site participates in at most $2H$ choices for its partner. Away from intervals of total relative length $O(H/N)$ along coarse cell boundaries, each site has $2H$ partners in its own cell. The result is twice the integral of the two coarse averages multiplied together, up to $O(H/N)$. Use (6) once more to obtain (12).

For (11) take $W=j^{2/3}$ and $S=T$. The same $M$ works for both budgets, so the two functions $a=\Phi_B$, $b=1-\Phi_T$ satisfy $a+b\le1$. For nonnegative $a,b$ with this constraint,
$$
 (p+q)^2 ab\le(q^2a+p^2b)(a+b)\le q^2a+p^2b .
$$
The first gap is $(qa-pb)^2$. By (6) the integrals of $a,b$ differ from $p,q$ respectively by $O(j^{-1/6})$. The coefficients after division by $(p+q)^2$ are at most one. Integrate to obtain (11), using $p+q\le1$.

**A wider range of gaps.** For a fixed $L\ge8$ put $T=\lfloor L(j+1)\rfloor$. The difference between $C_j(H,B)$ and $Q_j(H,T)$ is bounded by twice the octave fraction with first time between $B$ and $T+B$, excluding $B$. By the broad interval estimate (2) of [LateHits](LateHits.md), this difference is summable with weights $1/j$, uniformly in the widths. Hence for any $\epsilon>0$ and any two sequences of integer widths satisfying
$$
 |\log_2 H_j-j/2|,\quad |\log_2 H'_j-j/2|\le j/(\log j)^{2+\epsilon}
$$
eventually, we obtain
$$
 \sum_{j\ge2}\frac{|Q_j(H_j,T)-Q_j(H'_j,T)|}{j}<\infty .
$$
Indeed take $W=3j/(\log j)^{2+\epsilon}$ in (12) for all sufficiently large $j$. Thus the two widths are interchangeable for a test using the tails of this weighted sum. This last assertion uses the earlier draft. The bound (11) and the lower bound (1) stand independently of it.

### A test on pairs of half the bit length

There is also a concrete way to remove the search for common values altogether. Use $H=2^{\lfloor j/2\rfloor}$ and the same fixed $L$. For $K_0,s_0$ as in (12), draw two independent copies $M_1,M_2$ of $S_{K_0}-2K_0$. Use one common uniform $x\in(1,2]$. For $l=1,2$ form
$$
 n_l=\lceil 2^{s_0-M_l}x\rceil,\qquad b_l=B-3K_0-M_l.
$$
Let $V_j$ be the probability that exactly one $n_l$ hits 1 by its own $b_l$, with negative budgets always failing. These starts are typically about half as long in binary as the original pair. If $M_1\ge M_2$ and $m=M_1-M_2$, the first integer is $\lceil n_2/2^m\rceil$ and $b_2=b_1+m$. Thus this compares a random descendant with its ancestor, granting one extra step per level.

Conditional on $x$, the two test results are independent with the same success probability $\Phi_B(x)$. Consequently $V_j=2\int\Phi_B(1-\Phi_B)$. Equation (12) at $S=B$, $W=j^{2/3}$, together with the preceding broad interval estimate, gives
$$
 \sum_{j\ge2}\frac{|Q_j(H,T)-V_j|}{j}<\infty .
$$
The same conclusion for $C_j(H,B)$ in place of $Q_j(H,T)$ follows directly from (12), without the broad interval estimate. Crossing pairs in the [window criterion](Windows.md#result) cost $O(H/2^j)$, and the change of endpoint convention costs $O(2^{-j})$. Both errors are summable. Taking $A=0$ there shows that a positive counterexample would force
$$
 \liminf_{J\to\infty}
 \sum_{\lceil(\log_2 J)/25\rceil\le j\le J}\frac{V_j}{j}>0 .
$$
Each $V_j$ is a finite, rational statistic. Indeed for a division sum $S$, the scale factor is exactly $3^{K_0}2^{j-S}$ and the budget is $B-K_0-S$. The entire tail $S>B-K_0$ gives the same failed test. The remaining sums have probabilities $\binom{S-1}{K_0-1}2^{-S}$ and all boundaries for $x$ are rational. This gives a sufficient upper-bound problem involving two finite first-hit tests. Proving $V_j\to0$ alone would leave the weighted sum uncontrolled.

## 7. Finite checks

[check_half.py](check_half.py) evaluates $V_j$ with integer weights and exact fractions for $2\le j\le10$. A second method through $j=6$ enumerates the full rational grid and pairs the two outcomes explicitly. Both give
$$
 V_6=\frac{20014936498241764026424857452773}{86635995709348053158540309692416}
 \approx 0.2310233331 .
$$
This checks the definition at small levels. The comparison with the original pair statistic has an asymptotic error term, so those statistics need not coincide at any given finite level.

[Siblings.lean](Siblings.lean) proves the integer form of (2) for every level and target on the shortcut clock. In `octave`, the number of changed labels plus twice the number of accepted parents equals twice the odd losses plus the number of accepted children. Dividing by the number of children gives (2). The separate lemma `odd_test` checks the adjustment of the child's deadline after the first step when the child starts above the target.

[check_siblings.py](check_siblings.py) compares the table calculation to direct iteration for levels 1 through 9 and replays the published finite counts in paper 275. It checks (2) after clearing the denominators. For example, the following rows use $2^{20}$ parents at level 20 and $2^{21}$ children at the next level.

| Target | Parent and child deadlines | Certified parents | Odd losses | Even gains | Odd gains |
|---|---|---:|---:|---:|---:|
| 1 | 100 and 105 | 587332 | 209121 | 31712 | 167712 |
| 1 | 96 and 101 | 543966 | 205542 | 43366 | 176308 |
| 5 | 100 and 105 | 560706 | 202321 | 45073 | 176921 |
| 5 | 96 and 101 | 529786 | 207066 | 30920 | 168249 |

Check the finite identities and reproduce the counts with Lean 4.19 and Python 3.13 from the repository root.

    lean -DwarningAsError=true Climb/Siblings.lean
    lean -DwarningAsError=true Climb/Deadline.lean
    python Climb/check_half.py
    python Climb/check_siblings.py

The separate [large integer experiment](Separation.md) examines the pair statistic in §6. The deterministic ordinary-step meeting rules in [Deadline.lean](Deadline.lean) have been checked with Lean 4.19. The analytic estimates, the iteration and the asymptotic conclusions above are written proofs. No finite experiment verifies those conclusions.
