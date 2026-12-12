# First hits near a late Collatz deadline

Research draft by [Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) with OpenAI Codex assistance · 12 December 2026

[Research supplement, v1](Supplement.md) · [Reproduction](Supplement.md#reproduction) · [AI disclosure and CC BY 4.0 for prose](Supplement.md#authorship-and-reuse)

## Main result

Let $\ell(n)=1+\lfloor\log_2 n\rfloor$ and fix a positive odd target $t$. Let $\tau(n)$ be the first time the trajectory of $n$ hits $t$, including time zero, with $\tau=\infty$ for no visit. We use either of two clocks.

| $u$ | Step on even $n$ | Step on odd $n$ | Critical slope $\kappa_u$ per bit |
|---|---|---|---|
| 1, ordinary | $n/2$ | $3n+1$ | $3/(2-\log_2 3)$ |
| 0, shortcut | $n/2$ | $(3n+1)/2$ | $2/(2-\log_2 3)$ |

The result below uses two cited estimates about Syracuse mixing and synchronization. The argument is a research draft. It has not undergone independent mathematical review or full formal verification.

**Theorem.** Fix $D>\kappa_u$ and $C\ge0$. For each dyadic integer $J=1,2,4,\ldots$, choose a real $1\le w_J\le J$. Then

$$
\sum_{J=1,2,4,\ldots}\frac1{w_J}
\sum_{\substack{J\le\ell(n)<2J\\
 D\ell(n)-C\le\tau(n)\le D\ell(n)+w_J+C}}\frac1n<\infty . \tag{1}
$$

The same holds if the upper width is $K w_J$ for any fixed $K>0$, by the same proof. All constants may depend on the fixed parameters and the target. The conclusion allows trajectories that never reach the target.

In particular, for $t=1$, on the ordinary clock, let $p_j$ be the fraction of $j$-bit starts reaching 1 for the **first time** at step $8j+1$. Then $\sum_j p_j<\infty$. The same is true for any bounded number of steps on either side of $8j$. Taking widths proportional to $j$ gives a different conclusion. For any $b>a>\kappa_u$,

$$
\sum_{a\ell(n)\le\tau(n)\le b\ell(n)}\frac1{n\ell(n)}<\infty . \tag{2}
$$

We first prove (2), then use it to prove (1). The key step is to delay the removal of a residue weight until **after** averaging the clock condition over many inverse depths. This keeps a factor $w_J/J$ even for one-step windows.

## Consequence for nearby starts

Use ordinary steps with target 1. In the notation of [Local disagreement](Windows.md), $n$ is uniform in $[2^j,2^{j+1})$ and $h$ is independently uniform in $[1,H_j]$. Here it suffices that $1\le H_j\le2^{j/2}$. A pair $(n,n+h)$ disagrees when exactly one member reaches 1 by its own deadline $8\ell$. Let $E_j$ be that probability.

Fix any constant $L\ge8$. Let $Q_j(L)$ be the probability that both members are in the same octave, at least one member meets its deadline **and** there is no common value visited by the two trajectories in their first $\lfloor L(j+1)\rfloor$ steps each. The two visit times may differ. The denominator remains $2^j H_j$. Then

$$
 0\le Q_j(L)\le E_j,\qquad
 \sum_{j\ge1}\frac{E_j-Q_j(L)}j<\infty . \tag{3}
$$

Indeed, two successes meet at 1. In a disagreement, write $x$ for the success, $y$ for the other member and $B=8(j+1)$. Suppose $x$ at time $i$ and $y$ at time $r$ agree. If $i\le\tau(x)$, then $\tau(y)\le r+\tau(x)-i$. Otherwise the meeting is on the cycle $1,4,2$, so $\tau(y)\le r+2$. Thus a meeting counted by the cutoff forces $B<\tau(y)\le B+L(j+1)+2$. Equation (2) bounds the resulting weighted sum. Each integer appears as the smaller member of at most $H_j$ pairs and as the larger member of at most $H_j$ more. Pairs crossing the octave boundary have total probability at most $H_j/2^j$.

**Bounded delay.** For a same-octave disagreement, suppose the time $r$ on the unsuccessful arm obeys both $r\le i+w_J$ and $r\le B+w_J$, with $J\le j+1<2J$. Then $B<\tau(y)\le B+w_J+2$. By (1), the probabilities of these disagreements, divided by $w_J$, are summable over $j$. In particular, if the allowed delay is fixed, the probabilities themselves are summable. Only the two inequalities on $r$ are needed. The meeting need not be the first one.

These deterministic implications are verified in [Deadline.lean](Deadline.lean). For target 5 the same argument fails. Starting from 5 and 85 the trajectories meet at 16 after one and five steps respectively, yet 85 never visits 5.

For the square-root windows ($A=0$) in [the earlier draft](Windows.md), (3) implies that replacing $E_j$ by $Q_j(L)$ in its weighted sum changes the sum by $o(1)$ as $J\to\infty$, for **every fixed** $L\ge8$. Thus under the estimates in that draft a counterexample to Collatz would force persistent weighted disagreement even after removing all the pairs that meet by this longer clock. Proving the remaining contribution small is open.

There is also a consequence for the finite test in [rStation paper 275](https://rstation.ai/problems/collatz/papers/275). Its even-child gain $G_j$ on the shortcut clock with deadline $5j$ counts $5j<\tau\le5j+4$. This is a bounded window about $5\ell$, and $5>\kappa_0$. The different endpoint convention changes counts by at most two per octave. Thus $\sum_j G_j<\infty$. The odd-child loss in that paper remains a separate problem.

### Why the critical slope is excluded

For this comparison alone, take as an additional input the three-consecutive-clock lower bound in [paper 275, section on central deadlines](https://rstation.ai/problems/collatz/papers/275), derived there from Leen's pointwise octave estimate. At target 1, for each large $j$ at least $c\,2^j/\sqrt j$ starts in the $j$th octave have their first shortcut hit in the three clocks beginning at $\lceil\kappa_0(j+1)\rceil$. The octave endpoint convention can change this count by at most two. Thus the bounded-window assertion fails at $D=\kappa_0$.

For ordinary steps the conclusion at the critical slope fails for logarithmic window widths. Indeed, if the shortcut time is $r$ and there are $m$ odd inputs on that first-hit path, then
$$
 r=\log_2 n+\alpha m+\sum_{v\ {\rm odd\ input}}\log_2(1+1/(3v)).
$$
The odd inputs are distinct, since a repeat before a first hit would prevent that hit. The sum is $O(\log(r+1))$ by the harmonic sum bound. Now choose the shortcut triple beginning at $\lceil\kappa_0(j+1)+B\log j\rceil$ for a sufficiently large fixed $B$. This is still within the square-root range of the cited lower bound. The identity gives
$$
 r+m-\kappa_1(j+1)
 =(1+1/\alpha)(r-\kappa_0(j+1))+O(\log j).
$$
The implicit constant can be taken independent of $B$ once $r\le2\kappa_0(j+1)$. Thus these ordinary first hits are between $\kappa_1(j+1)$ and $\kappa_1(j+1)+C'\log j$ for a fixed $C'$. Taking $w_J$ a sufficiently large multiple of $\log J$ for large $J$, the contribution dominates a constant times $\sum_j1/(\sqrt j\log j)$, which diverges. This comparison makes no assertion about a single ordinary clock at the critical slope.

## Proof of the estimates

### 1. External inputs and arithmetic

Put $\alpha=\log_2 3$ and $d=2-\alpha$. Let $a_i$ be independent positive integers with $\Pr(a_i=r)=2^{-r}$. Write

$$
 S_k=a_1+\cdots+a_k,\qquad
 F_k=\sum_{i=1}^k 3^{i-1}2^{-S_i}.
$$

We order the divisions backwards, starting nearest the endpoint. The residue $F_k\bmod 3^k$ uses modular inverses of powers of 2. Let $W_m(y)=2\cdot3^m\mathbf1_{\{y\ {\rm odd}\}}\Pr(F_m\equiv y\bmod 3^m)$. It has average 1 over a period $2\cdot3^m$.

* **Joint mixing.** We use [Weaver, paper 5, Theorem 1](https://rstation.ai/problems/collatz/papers/5), which also discusses [Allikvere's earlier work](https://doi.org/10.5281/zenodo.21499244). In the joint distribution of $(S_k,F_k\bmod 3^k)$, replacing the second coordinate by a uniform lift of its residue modulo $3^m$ costs $O_B(m^{-B})$ in total variation for $1\le m\le k$ and every fixed $B>0$. The marginal version follows by forgetting $S_k$. We never condition this estimate on an individual value of $S_k$.
* **Adjacent synchronization.** [Weaver, paper 124, Theorem 1](https://rstation.ai/problems/collatz/papers/124) with two starts bounds the probability of failure to agree in both value and odd count after $r$ shortcut steps by $O(r^{-1/2})$ on uniform residues modulo $2^r$. This is the fixed-pair result of the earlier work credited there.

The counted synchronization event is determined by the low $r$ binary digits. Adding $2^r h$ to a start preserves the shortcut parities through the first $r$ inputs and adds $3^a h$ to its endpoint if there were $a$ odd inputs. This is the same translation on both paths when their counts agree.

For an odd start $x$, a Syracuse step applies the odd rule and divides out all powers of two. A word of $k$ steps with exponents $a_k,\ldots,a_1$ has endpoint

$$
 y=\lambda x+F_k,\qquad \lambda=3^k2^{-S_k}.
$$

The cost in the chosen clock is $S_k+uk$. For a given word, the possible positive odd endpoints form the odd class $y\equiv F_k\bmod 3^k$ wherever the inverse is positive. Successive reversal with $z\mapsto(2^{a_i}z-1)/3$ verifies the congruence criterion. At each step the numerator is divisible by 3, the quotient is odd, and the remaining congruence follows after cancellation. For admissible inputs the exponent word is unique at a given depth. Also $0<F_k\le(3/2)^k$ and a word has probability $2^{-S_k}$, so its slope is $3^k$ times its probability.

Throughout the proof the first $S_k+uk$ steps from $x$ stay above the fixed target whenever $x/2^{S_k}>t$. Thus $\tau(x)=S_k+uk+\tau(y)$, including the infinite case. The shortcut clock skips only even states at odd inputs, so it does not skip the odd target.

### 2. Removing a residue weight from a broad event

Let $P(y)$ be a single deadline indicator $\mathbf1_{\{\tau(y)\le a\ell(y)\}}$ or a fixed interval test $\mathbf1_{\{a\ell(y)\le\tau(y)\le b\ell(y)\}}$. On the integers in $[2^i,2^{i+1})$ this indicator has $O(2^i/\sqrt i)$ adjacent changes. Use the second input with $r=\lfloor i/2\rfloor$. Neither path has visited $t$ in the prefix for large $i$, and counted agreement gives the same elapsed time in either clock. Only the octave boundary can change the bit length. This reasoning does not require convergence.

Suppose $I$ is an interval with $\log_2 y\in[cR,C'R]$ throughout, for fixed $0<c<C'$, and $m\le R$ with $2\cdot3^m\le 2^{cR/2}$ and $m\ge\lfloor(\log_3 R)/8\rfloor$. Then
$$
 \sum_{y\in I}\frac{W_m(y)P(y)}y
 =\sum_{y\in I}\frac{P(y)}y+O_B(R(\log R)^{-B}). \tag{4}
$$
The same conclusion holds with $W_m$ replaced by $2\mathbf1_{\{y\ {\rm odd}\}}$.

Here and below a class modulo $q$ in such a range satisfies $q\sum_{y\in I,\ y\equiv r\bmod q}1/y=O(R)$ for $q\ll 2^{cR}$. This follows by counting class members in each octave. First use marginal mixing to reduce $m$ to $m_0=\lfloor(\log_3 R)/8\rfloor$, paying $O_B(R(\log R)^{-B})$ by this class bound. Uniform lifting changes the averaged weight precisely to $W_{m_0}$ because each odd class has $3^{m-m_0}$ odd lifts. Then $q=2\cdot3^{m_0}\ll R^{1/8}$. On each octave, split into full periods and two fragments. Replacing a normalized class sum by the full sum costs at most $O(q/\sqrt i+q2^{-i})$ by adjacent variation and the variation of $1/y$. The same estimate holds for a convex combination of classes. Summing proves (4). The odd-only case just uses $q=2$.

### 3. A broad interval of late times

Fix $D>\kappa_u$ and write $P_D(n)=\mathbf1_{\{\tau(n)\le D\ell(n)\}}$. Choose $\epsilon>0$ so small that $\epsilon(20-d)<Dd-(2+u)$. For every sufficiently large $k$ let

$$
 I_k=\{n:10k\le\log_2 n<20k\},\quad
 L_k=\{y:(10-d)k+2k^{2/3}\le\log_2y<(20-d)k-2k^{2/3}\}.
$$

For $|S_k-2k|\le k^{2/3}$ every compatible $y\in L_k$ lifts to an odd $x\in I_k$. Indeed
$\log_2 x=\log_2 y+S_k-\alpha k+\log_2(1-F_k/y)$,
where the last term is exponentially small. The prefix stays above $t$. Since $\ell(x)-\ell(y)=dk+O(k^{2/3})$, the choice of $\epsilon$ gives
$$
 (D+\epsilon)\ell(y)+S_k+uk\le D\ell(x).
$$
Thus $P_D(x)\ge P_{D+\epsilon}(y)$. Summing over words counts each source at most once and $1/x=\lambda/(y-F_k)\ge\lambda/y$. The omitted words have probability $O(k^{-1/3})$ by Chebyshev's inequality and contribute $O(k^{2/3})$ to the normalized endpoint sum by the class bound. We get

$$
 2\sum_{\substack{x\in I_k\\x\ \mathrm{odd}}}\frac{P_D(x)}x
 \ge \sum_{y\in L_k}\frac{W_k(y)P_{D+\epsilon}(y)}y -O(k^{2/3}).
$$

Apply (4) to both sides with $R=k$. Restore the removed end strips at cost $O(k^{2/3})$. With $L_k^*$ denoting the full log interval $[(10-d)k,(20-d)k)$, this gives

$$
 \sum_{n\in I_k}\frac{P_D(n)}n\ge
 \sum_{n\in L_k^*}\frac{P_{D+\epsilon}(n)}n
 -O(k^{2/3}+k(\log k)^{-3}). \tag{5}
$$

Multiply (5) by $k^{-2}$ and sum up to $K$. The errors are summable. For either pair $(a,b)=(10,20)$ or $(10-d,20-d)$ and large $z$,
$$
 \sum_{ak\le z<bk}\frac1{k^2}
 =\frac{b-a}{z}+O(z^{-2})=\frac{10}{z}+O(z^{-2}).
$$
For $z\le(10-d)K$ truncation has no effect. Beyond this the total possible contribution up to $20K$ is $O(1)$ since $\sum_{(10-d)K<\log_2 n\le20K}1/(n\log n)=O(1)$. The $z^{-2}$ errors also have bounded total after multiplication by $1/n$. The positive difference $P_{D+\epsilon}-P_D$ therefore has finite sum with weight $1/(n\log n)$ for $n\ge2$. A finite chain of overlapping slope intervals, beginning strictly below $a$ but above $\kappa_u$, proves (2).

### 4. Keeping the clock information down to one step

Fix a large dyadic $J$, write $w=w_J$ and let $M_J$ be the inner sum in (1), allowing upper width $K w$ with fixed $K>0$. Write $n=2^a x$ with $x$ odd. The contribution from $a>5\log_2 J$ is $O(J^{-4})$ by counting multiples in each octave. For the remaining starts $x$ is exponentially large and the first $a$ halvings cost $a$ steps.

Average over the integers $J/20\le k\le J/10$. Choose a small fixed $\eta\in(0,0.01)$ with $(D-1)\eta<(Dd-2-u)/2$. For each $k$ we can discard starts with $|S_k-2k|>\eta k$ at a cost $O(Je^{-cJ})$ in the harmonic sum. To justify this for actual integers, the event $S_k\le r$ on odd inputs is a union of classes modulo $2^{r+1}$ with relative odd proportion $\Pr(S_k\le r)$. Each full word of total $S$ occupies one odd class modulo $2^{S+1}$. Both cutoffs $r$ needed here are below $0.21J$ for large $J$, so the dyadic octaves of $x$ consist of complete periods. The geometric-sum Chernoff bound and comparison of $1/x$ with its octave maximum prove the assertion.

For retained words the endpoint $y$ has
$$
 \log_2 y\in[J/2,3J],\qquad
 \ell(n)=\ell(y)+a+S_k-\alpha k+O(1).
$$
There is no earlier hit, so $\tau(n)=a+S_k+uk+\tau(y)$. Thus, with $r(y)=\tau(y)-D\ell(y)$ for finite hits and $r(y)=\infty$ otherwise,

$$
 \left|r(y)-(D-1)(a+S_k)+(D\alpha+u)k\right|\le C_0 w. \tag{6}
$$

The central term $(D-1)S_k-(D\alpha+u)k$ is at least $(Dd-2-u)k/2$. The error in the **lower** bound for $r(y)$ is only $O(1)$ because the lower endpoint of the original clock interval was $D\ell(n)-C$. Consequently all possible endpoints lie in the fixed broad set

$$
 \mathcal B_J=\{y:J/2\le\log_2 y\le3J,\quad
     (D+c_0)\ell(y)\le\tau(y)\le C_1\ell(y)\}
$$
with $c_0>0$ small and $C_1$ large, both independent of $J$. Denote (6) by $A(a,k,S_k,y)$.

For each word $1/n=2^{-a}\lambda/(y-F_k)\le 2^{1-a}\lambda/y$. We can now drop all other restrictions, including the central-sum restriction. The enlarged test involves only $S_k$, the endpoint residue, $a,k$ and $y$. Let $\mathbb E_k$ mean the uniform average over the indicated depths, and $\mathbb E$ the average over the geometric exponents. The word expansion gives

$$
 M_J\le O(J^{-4})+
 \sum_{0\le a\le5\log_2 J}2^{-a}\mathbb E_k\mathbb E
 \sum_{y\in\mathcal B_J}
 \frac{2\cdot3^k}y
 \mathbf1_{\{y\ {\rm odd},\ y\equiv F_k\bmod3^k\}}
 \mathbf1_{A(a,k,S_k,y)}. \tag{7}
$$

**First use of mixing.** Take $m=\lfloor J/100\rfloor$. For each $a,k$ the test inside the expectation is bounded by $O(J)$ by the class bound in §2, uniformly over sums and residues. Joint mixing with exponent 5 costs $O(J^{-4})$ in (7). Uniform lifting replaces $3^k$ by $3^m$ and the residue condition by $y\equiv F_m\bmod3^m$. Crucially, $S_k$ is still present.

**A positive-drift walk.** Realize all depths on a single iid sequence. Fix $a,y$ and the first $m$ reversed exponents. The coarse residue is now fixed. For $k>m$ the test (6) asks that the sum of the next $k-m$ independent increments
$$
 X_i=(D-1)a_i-(D\alpha+u)
$$
lie in one fixed interval of length $2C_0 w$. Its location may depend on the entire fixed prefix. Each increment has mean $Dd-2-u>0$.

For completeness, the expected number of visits of this walk to **any** interval of length 1 is uniformly bounded. Choose $\theta>0$ so that $\rho=\mathbb E\exp(-\theta X_i)<1$, possible by the positive mean and the finite negative exponential moment. After the first entrance, a return $h$ steps later requires the fresh displacement to be at most 1. Conditional on the entrance time and position, this probability is at most $e^\theta\rho^h$. This follows from independence by conditioning on each possible first entrance time. Summing over $h$ proves the bound. Cover the longer interval by $O(w)$ unit intervals. Averaging over the $\asymp J$ depths, the conditional probability of (6) is therefore $O(w/J)$, uniformly in the prefix and $y$.

Taking the prefix average and summing over $a$ now gives
$$
 M_J\ll J^{-4}+\frac{w}{J}\sum_{y\in\mathcal B_J}\frac{W_m(y)}y .
$$

**Second use of mixing.** Only the broad test is left, so (4) applies with $R=J$. Dividing by $w$ yields

$$
 \frac{M_J}{w}\ll J^{-4}+(\log J)^{-3}
       +\frac1J\sum_{y\in\mathcal B_J}\frac1y .
$$

The first two errors are summable over dyadic $J$. Each $y$ occurs in only a bounded number of those sets, and there $J\asymp\ell(y)$. The last terms sum to a finite value by (2). This proves (1).

## Checks and limitations

The analytic proof uses the two preprint estimates in §1. It requires neither the Collatz conjecture nor a bound on the eventual stopping times of all converging starts. The series estimates are qualitative. They supply no numerical threshold at which the remaining tail is small.

[Deadline.lean](Deadline.lean) verifies the meeting and clock implications, including the earlier-hit case, the 1-cycle case and the target-5 exception. Its clock strip theorem also checks an integer version of (6) for ordinary time, $D=8$, $C=0$ and $a=0$. With $k$ odd inputs in $S$ shortcut steps and $x\ge2^S$, if the first hit from $x$ is between $8\ell(x)$ and $8\ell(x)+w$, it verifies that the first hit time $z$ from the endpoint $y$ satisfies

$$
 -16\le z-8\ell(y)+k+8\lfloor\log_2(3^k)\rfloor-7S\le w .
$$

[check_transfer.py](check_transfer.py) checks the arithmetic of inverse residue classes on small words. [check_meetings.py](check_meetings.py) counts pairs in the finite experiment. None of these checks verifies the infinite series argument.

For $j=18$ and $H_j=512$ the common deadline within the octave is 152 ordinary steps. Among the 134,086,400 same-octave pairs, 59,154,772 disagreed. Of these, 14,988,315 met by the deadline and 44,166,457 did not. The 131,328 pairs crossing the octave boundary are counted separately. Those contribute 60,773 further disagreements, giving the independent total of 59,215,545 in [the earlier experiment](Windows.md). The counting program checks both categories against explicit path intersections for $1\le j\le9$.

From the repository root, run the following with Lean 4.19 and Python 3.13.

    lean -DwarningAsError=true Climb/Deadline.lean
    python Climb/check_transfer.py
    python Climb/check_meetings.py 18
    python Climb/test_windows.py --max-j 18

A start with infinite hitting time is absent from every band in (1). So is a finite hit that is later than the entire band. The theorem controls the cost of changing one late linear deadline to another. It leaves the frequency of long-separated trajectories open.
