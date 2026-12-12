# Local disagreement in finite Collatz tests

Research draft by [Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) with OpenAI Codex assistance · 12 December 2026

[Research supplement, v1](Supplement.md) · [Reproduction](Supplement.md#reproduction) · [AI disclosure and CC BY 4.0 for prose](Supplement.md#authorship-and-reuse)

**Follow-up.** [First hits near a late Collatz deadline](LateHits.md) isolates the contribution from pairs whose trajectories meet by a fixed multiple of the deadline. For the square-root windows, removing those pairs changes the block sum below by a quantity tending to zero. Controlling the remaining pairs is still open.

## Result

For each positive integer $n$ let $\ell(n)=1+\lfloor\log_2 n\rfloor$. Let $g_t(n)$ be 1 if $n$ visits $t$ within $8\ell(n)$ **ordinary** Collatz steps, and 0 otherwise. The starting value counts as a visit. The ordinary map halves an even number and sends an odd number to $3n+1$.

Compare the answers for a random pair of nearby integers. Fix an integer $A\ge0$. For $j\ge1$ put

$$
  b_j=\left\lfloor\frac{j}{2\ell(j)^A}\right\rfloor,\quad
  H_j=2^{b_j},\qquad
  E_j(t)=\frac1{2^j H_j}\sum_{2^j\le n<2^{j+1}}\sum_{h=1}^{H_j}
          |g_t(n+h)-g_t(n)|.
$$

The larger start may cross the upper boundary. For $A=0$ the comparison covers distances up to about the square root of the starting value. For $A=1$ the maximum distance grows faster than every power of the logarithm and slower than every fixed positive power of the start.

**Claim.** Assume the cited estimates below. For every fixed $A$ and all sufficiently large integers $J$,

$$
 \boxed{\quad
  \sum_{\lceil(\log_2 J)/25\rceil\le j\le J}
     \frac{\ell(j)^A}{j}\,E_j(t)\ \ge c_{A,t}>0 .
 \quad} \tag{1}
$$

* This holds for $t=5$ regardless of whether the Collatz conjecture is true.
* For $t=1$ it holds **if the Collatz conjecture is false**. The positive constant may depend on a counterexample.

Thus proving that the left side for $t=1$ has liminf zero for **one** fixed $A$ would prove Collatz. For example, $E_j(1)=O(\ell(j)^{-A-1-\varepsilon})$ for any fixed $\varepsilon>0$ would suffice. The theorem gives a necessary pattern of disagreement under a counterexample. It does not establish the small-disagreement estimate. A converse for this particular deadline is not claimed.

The $t=5$ example prevents a shortcut in the argument. There are many starts that visit 5 and many that visit 85, then run through 256 and its successive halves without ever visiting 5. An argument that used only positive density, adjacent synchronization and a long deadline to force the weighted sums to vanish for every target would fail on this example. The trajectories of 5 and 85 actually meet at 16. Sharing a future trajectory does not guarantee agreement about a past visit to 5.

### Where the estimate sits

The uniform balanced coalescence estimate for a gap $h$ gives $E_j(t)\ll \sqrt{(1+\log H_j)/j}+O(H_j/2^j)$, hence $E_j(t)\ll\ell(j)^{-A/2}$ for fixed $A$. Indeed, use $\lfloor j/2\rfloor$ shortcut steps. All visited states remain above the fixed target for large $j$, and counted coalescence makes the subsequent ordinary clocks identical. The cutoffs agree except across an octave boundary. See [Petojević and Tamura, §1 and Theorems 13.19 and 13.49](https://arxiv.org/pdf/2611.39424#page=4), including the attribution of the $(2,3)$ case to prior work. This upper estimate alone is insufficient in (1).

In particular, for $A=1$ the disagreement fraction already tends to zero at **both** targets. The issue is how fast. For $t=5$ the result implies $\limsup_j\ell(j)^{2+\varepsilon}E_j(5)=\infty$ for every $\varepsilon>0$. In contrast, a uniform bound on that quantity at $t=1$ would suffice for Collatz.

[Paper 275](https://rstation.ai/problems/collatz/papers/275) counts directed losses from a parent to its odd child with a shortcut deadline. [Paper 212](https://rstation.ai/problems/collatz/papers/212) studies summable disagreement of dyadic siblings. Here the observable compares different starts in one local window. The proof transports their **cell averages** over a random number of Syracuse steps. No priority claim is made.

## Inputs and conventions

We prove (1) for any fixed odd target $t$ coprime to three for which there is a positive odd $v$ coprime to three such that neither target visits the other. The choice $(t,v)=(5,85)$ works since the trajectory of 85 avoids 5. For $t=1$, a counterexample supplies $v$ by removing initial powers of two, then if necessary taking one odd step and removing all powers of two again. Those operations cannot repair a failure to reach 1.

We use the following external estimates as mathematical inputs. Some sources are research preprints. This draft does not independently verify their proofs.

1. [Kenny Lau, Theorem 1.3](https://hexagonmath.org/pdf/2610.00249v2#page=1) gives, for each fixed positive target $a$ coprime to three, at least $\lfloor c(a)N\rfloor$ odd positive $n<N$ visiting $a$ in at most $10.46\ln(n/a)$ ordinary steps, with $c(a)>0$. This fits within $8\ell(n)$.
2. [Weaver, paper 124, Theorem 1 with two inputs](https://rstation.ai/problems/collatz/papers/124) gives failure probability $O(r^{-1/2})$ for **counted** synchronization of adjacent inputs after $r$ shortcut steps on uniform residues modulo $2^r$. A shortcut step applies $(3x+1)/2$ at an odd input and halves an even input. Counted synchronization requires the same state and the same number of odd inputs. Only this adjacent case is used in proving (1).
3. [Weaver, paper 5, Theorem 1](https://rstation.ai/problems/collatz/papers/5), drawing on [Allikvere](https://doi.org/10.5281/zenodo.21499244), gives the joint mixing estimate used in §2, retaining the entire division sum. It is an averaged estimate across slices.
4. We use Rhin's bound on linear forms in $\ln 2,\ln 3$ as stated in [Siefken, Proposition 31](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf#page=27).

### 1. Two colors and their local changes

Write $g=g_t$ and $p(n)=\mathbf1_{\{n\text{ never visits }t\}}$. Thus $p\le 1-g$. Both $g$ and $p$ occupy a fixed positive fraction of each real octave $[X,2X)$ for all sufficiently large $X$. Apply input 1 below $\lfloor X\rfloor$ to $t$ and $v$, respectively. Lift each odd start to its first dyadic multiple at least $X$. The lifts are distinct within each set and each doubling adds one halving and eight available steps. For the second set, a visit to $t$ before reaching $v$ would force $t$ to visit $v$. A visit after reaching $v$ would force $v$ to visit $t$. Oddness of $t$ excludes the added even prefix.

For $f=g$ or $p$, uniformly on any fixed proportional range $[cX,CX]$ with $0<c<C$,

$$
 \sum_{cX\le n\le CX}|f(n+1)-f(n)|\ll_{c,C,t}X/\sqrt{\log X}. \tag{2}
$$

Take $r=\lfloor(\log_2 X)/2\rfloor$ in input 2. Passing from residues to the range costs $O(2^r)$ starts. The shortcut orbits stay above $t$ up to this time since each step retains at least half the input. The counted agreement gives equal ordinary times to the common state. For $g$ only $O_{c,C}(1)$ pairs cross a change of deadline.

### 2. Transfer over one long step

Put $\alpha=\log_2 3$. Use real scales $s$, $j=\lfloor s\rfloor$, and $b=\min(b_j,b_{j+1})$. Choose $k$ uniformly among integers in $[b/20,b/10]$. Independently for each of the $k$ positions choose $a_i\ge1$ with probability $2^{-a_i}$, and put $S=\sum_i a_i$. For each $k$ condition the word on

$$
 1.99k\le S\le2.01k .
$$

The discarded probability is $O(e^{-c k})$ by exponential tails. Set $\lambda=3^k2^{-S}$ and $s'=s+\log_2\lambda$. The drop $s-s'$ is between $0.4k$ and $0.43k$.

For $x\in[1,2)$ put $G_s(x)=g(\lfloor 2^s x\rfloor)$. The one-sided estimate is

$$
 \mathbb E\int_1^2(1-G_s(x))G_{s'}(x)\,dx
 \ll_{A,t,B} E_j(t)+E_{j+1}(t)+(\log s)^{-B} \tag{3}
$$

for every fixed $B>0$. We give details because an average over residues alone would not justify this transfer.

Partition $[2^s,2^{s+1})$ into complete aligned cells $I$ of integer length $H=2^b$ and at most two end fragments. The cells have endpoints in $H\mathbb Z$ and do not cross an integer octave boundary. The fragments have total relative size $O(H2^{-s})$. Write $d_I$ for the minority count in a full cell. If $I$ lies in octave $i$, it contains $d_I(H-d_I)$ disagreeing unordered pairs. To avoid any loss when $H_i$ exceeds $H$, first group cells by the aligned parent cells of length $H_i$ in that octave. The sum of minority counts over subcells is at most the minority count in the parent, even if some subcells are omitted. Each parent minority count is at most twice its disagreeing pair count divided by $H_i$. All those pairs occur in the definition of $E_i$. Hence

$$
 2^{-s}\sum_I d_I\le 4(E_j+E_{j+1}). \tag{4}
$$

Consider the union $U$ of full cells where zero is a majority (include ties). On other cells the cost in (3) is already bounded by the minority count. We show

$$
 \mathbb E\sum_{I\subset U}\int_I g(\lfloor\lambda z\rfloor)\,dz
 \le 2\sum_{I\subset U}d_I+O_{A,t,B}(2^s(\log s)^{-B}). \tag{5}
$$

**Exact words.** For an odd input $n$, one Syracuse step takes the odd part of $3n+1$. A word $\mathbf a$ specifies the exact successive powers of two removed. The endpoint after $k$ such steps is

$$
 y=\lambda n+F,\qquad F=\sum_{i=1}^k 3^{k-i}2^{-(a_i+\cdots+a_k)},\qquad 0<F\le (3/2)^k .
$$

For each word the admissible inputs are one odd class modulo $2^{S+1}$. Their outputs run through one odd class modulo $2\cdot3^k$ characterized by $y\equiv F\bmod 3^k$. This follows by reversing one step at a time with $(2^{a_i}y-1)/3$. The congruence enforces integrality at every intermediate stage by reducing successively modulo 3, and each recovered input is odd. For inputs in $I$, the endpoints in this class fill $\lambda I+F$ exactly.

The word uses $k+S$ ordinary steps. The following implication is checked in [Deadline.lean](Deadline.lean) as `central_transfer`. For $k\ge200$, $1.99k\le S\le2.01k$ and $n\ge2^{2k}$, set $d=\lfloor2k/5\rfloor$. The inequality $3^{200}\le2^{317}$ gives $3^k2^{d+1}\le2^S$ by raising both sides to the power 200. Also $F2^{d+1}\le 2^{k+d+1}\le n$. Hence $2^d y\le n$ and $8(\ell(n)-\ell(y))\ge8d\ge k+S$. In particular, $g(y)\le g(n)$. The size assumptions hold throughout the cells for all sufficiently large $s$.

**Normalization.** Write $Q=2\cdot3^k$, and set
$$
 R_q(L,r)=\frac{q}{|L|}\sum_{\substack{y\in L\cap\mathbb Z\\y\equiv r\bmod q}} g(y)
$$
for a real interval $L$. Weighting each word by $2^{-S}$ gives the identity $H2^{-S}Q/(\lambda H)=2$. Consequently for each fixed $k$,
$$
 \sum_{I\subset U} H\sum_{\mathbf a\ {\rm central}} 2^{-S} R_Q(\lambda I+F,r_{\mathbf a})
 \le 2\sum_{I\subset U} d_I ,
$$
where $r_{\mathbf a}$ is the indicated odd class. Each odd source contributes at most once. All the normalized averages are at most $1+Q/(\lambda H)$, with $Q/(\lambda H)=2^{S+1}/H\ll e^{-c b}$. Replacing $\lambda I+F$ by $\lambda I$ costs $O((Q+F)/(\lambda H))$ per normalized mean, also exponentially small. Conditioning on central sums costs $O(e^{-ck})$ in each bounded mean.

**Removing the residue weight.** For $m=\lfloor(\log_3 s)/8\rfloor$, input 3 says that replacing $F\bmod3^k$ by a uniform lift of $F\bmod3^m$, while retaining $S$, changes the joint law in total variation by $O_B(m^{-B})$. The formula for $F$ has the orientation obtained by reversing an iid word, which leaves $S$ unchanged. Restricting and renormalizing on the central event costs at most a bounded factor since the event depends only on $S$. The test after removing the real offset is bounded and depends only on the retained data and the full residue. The uniform lift changes $R_Q$ in expectation to $R_q$ with $q=2\cdot3^m$ and the odd class modulo $q$ fixed by the coarse residue.

For each fixed $S$ and class, partition $\lambda I$ into full periods of $q$ integers and two end pieces. Each period has one chosen representative. Multiplying that representative's value by $q$ differs from the sum on the period by at most $q$ times the number of adjacent changes there. The real integral of $g(\lfloor z\rfloor)$ has only bounded extra endpoint errors. For the selected cells the intervals $\lambda I$ are disjoint and lie in $[2^{s'},2^{s'+1})$. By (2),

$$
 2^{-s}\sum_{I\subset U} H
 \left|R_q(\lambda I,r)-\frac1{\lambda H}\int_{\lambda I}g(\lfloor z\rfloor)\,dz\right|
 \ll q/\sqrt{s'}+q/(\lambda H).
$$

The first error is $O(s^{-3/8})$ since $s'\asymp s$. The second is exponentially small in $b$. This proves (5), and then (4) proves (3). No independence of the endpoint color and the word was used.

### 3. The distribution of visited scales

Start at an integer $s_0$ chosen uniformly from $[\lceil J/2\rceil,J-1]$. Repeat the transition in §2 with fresh randomness, stopping at the first $s_R\le L=(\log_2 J)/20$. At all visited nonterminal scales the drop is bounded above and below by positive fixed multiples of

$$
 w(s)=s/(1+\log s)^A .
$$

Each transition drops by at most $0.043 b\le0.022s$ for large $s$. In particular $s_R>0.97L$.

We need an upper bound for the expected number of visits to a specified unit interval $[i,i+1)$ before stopping. **It is $O_A(\ell(i)^A/i)$.** To see this, fix a current scale $s$. For fixed $k$ the unconditioned law of the sum is

$$
  \Pr(S=r)=\binom{r-1}{k-1}2^{-r}\qquad(r\ge k).
$$

On the central range Stirling's bounds give at most $Ck^{-1/2}\exp(-c(r-2k)^2/k)$. Indeed $\binom{r-1}{k-1}=(k/r)\binom{r}{k}$ and the binary entropy has a strict quadratic maximum at $1/2$. Conditioning costs a bounded factor. To land in the specified unit interval, $r=s+\alpha k-i+O(1)$, with at most two choices. Since $2-\alpha>0$, summing this Gaussian over $k\asymp b$ costs $O(1)$ before division by the number of choices of $k$. Thus the conditional chance of landing there is $O(1/b)$.

Any possible previous scale lies in $[i,i+1+C_A w(i)]$, since each step retains at least $97\%$ of the current scale and $w(s)\asymp_A w(i)$ in this range. A decreasing path can visit this range only $O_A(1)$ times, as each drop there is at least $c_A w(i)$. Summing conditional probabilities proves the visit bound, including the initial probability $O(1/J)$.

For binary values, a zero at the first scale and a one at the last require a transition from zero to one. Apply (3), sum over the visits, and choose $B=A+3$. All source indices and their successors lie between $\lceil(\log_2 J)/25\rceil$ and $J$ for large $J$. This gives

$$
 \mathbb E\int_1^2(1-G_{s_0})G_{s_R}\,dx
 \ll_{A,t}\sum_{\lceil(\log_2 J)/25\rceil\le j\le J}
 \frac{\ell(j)^A}{j} E_j(t)+o(1). \tag{6}
$$

Indeed the error is bounded by a constant times the tail of $\sum_{j\ge 3}1/(j(\log j)^3)$.

### 4. The endpoint loss is bounded below

For $u\in[0,1)$ define $P(u)=p(\lfloor 2^{s_0+u}\rfloor)$ and $Q(u)=G_{s_R}(2^u)$. Here $Q$ denotes a function, unrelated to the modulus in §2. Both functions have integrals bounded below by positive constants by §1 and the bounded change of density from $dx$ to $du$ under $x=2^u$. Partial end cells cost $O(2^{-s_R})$. The function $Q$ has at most $O(2^{s_R})=O(J^{1/20})$ jumps on the circle.

Let $R_\alpha$ be circle rotation by $\alpha=\log_2 3$. Then

$$
 \|P\circ R_\alpha-P\|_1\ll J^{-1/2}. \tag{7}
$$

For $y=2^{s_0+u}$ and $n=\lfloor y\rfloor$, compare $p(n)=p(2n)$ with $p(2n+1)=p(3n+2)$. These equalities hold at large arguments because a single forward shortcut does not change eventual avoidance there. The first comparison has mean cost $O(J^{-1/2})$ by (2). The rotated value equals $p(\lfloor3y/2^d\rfloor)$ with $d=1$ or $2$. Doubling $d$ times gives the same label at an integer within a bounded distance of $3n+2$. Each adjacent change in this comparison is charged on a set of measure $O(2^{-s_0})$, giving (7) by (2).

Choose the largest continued fraction denominator $q\le J^{0.45}$ of $\alpha$, with corresponding numerator $a$. Its successor $q_+$ exceeds $J^{0.45}$. By input 4 and the convergent bound,

$$
 q^{-7.616}\ll |q\alpha-a|<1/q_+<J^{-0.45}.
$$

Consequently $q\gg J^{0.45/7.616}$ and $J^{1/20}=o(q)$. The $q$ points $u+r\alpha$ for $0\le r<q$ are within $1/q$ modulo 1 of the permuted uniform grid $u+ra/q$. The average of $Q$ over them differs from $\int Q$ by $O(J^{1/20}/q)$ uniformly in $u$, by counting grid points near its jumps. On the other hand, replacing $P$ by any of its first $q$ translates changes it in $L^1$ by $O(q/\sqrt J)$ by (7). Average the integral of $PQ$ under simultaneous rotations. We obtain, uniformly in the endpoints,

$$
 \int_0^1 P Q\,du
 =\left(\int_0^1 P\,du\right)\left(\int_0^1 Q\,du\right)
 +O(q/\sqrt J+J^{1/20}/q)\gg_{t,v}1 .
$$

Since $P(u)\le1-G_{s_0}(2^u)$ and $dx\ge(\ln2)\,du$, this is a lower bound for the integral in (6) on every path. This proves (1).

## Reproduction and limits

* [Deadline.lean](Deadline.lean) checks the size drop and the clock implication from step counts, doubling, counted meetings and the separation of 5 and 85. [Concentration.lean](Concentration.lean) checks the earlier reduction for orbit concentration with the density input as an explicit hypothesis. Both use Lean 4.19 and Std. **The analytic proof above has not been formalized.**
* [check_transfer.py](check_transfer.py) checks 26,364 combinations of a word and a source interval for $1\le k\le8$ and $S=2k$. It compares the full list of predicted endpoints in §2 with direct iteration, including intervals shorter than the residue period.
* [test_windows.py](test_windows.py) computes the fractions exactly with prefix sums and compares its results with direct pair enumeration for $1\le j\le7$. Run the following from the repository root.

    ```text
    lean -DwarningAsError=true Climb/Deadline.lean
    lean -DwarningAsError=true Climb/Concentration.lean
    python Climb/check_transfer.py
    python Climb/test_windows.py --max-j 18
    ```

For $j=18$ the starting integers range from 262144 to 524287. The two finite statistics are close.

| $A$ | $H_j$ | Fraction disagreeing on visiting 1 | Fraction disagreeing on visiting 5 |
|---:|---:|---:|---:|
| 0 | 512 | $59215545/134217728$ | $15174925/33554432$ |
| 1 | 2 | $76693/262144$ | $611/2048$ |

For $A=1$ the maximum gap stays at 2 from $j=6$ through 18. This finite range does not test the long-term growth of the windows. A missed deadline cannot certify that an orbit never visits its target.
