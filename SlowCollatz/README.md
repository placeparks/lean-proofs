# Prescribing odd steps in inverse Collatz paths

[Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) · 12 December 2026 · Research note prepared with OpenAI Codex

**How much can we prescribe about a Collatz trajectory that reaches 1 at an exact time?** We can specify a different desired frequency of odd steps at every position, anywhere from $1/3$ to $17/35$. For every length there are exponentially many starts that follow the specification to within 24 odd steps on **every interval** before a fixed eight-step ending.

The proof also gives exact limits on how much residue information a backward search needs. Both claims use exhaustive integer inequalities. The [checker](certify.py) and [Lean lemmas](Bounds.lean) cover different parts of the argument. The Collatz conjecture remains open. Priority for these specific results has not been independently established.

![Counts in the first example track a high, low, then high target](profile.svg)

**A quick check.** The [eight example starts](starts.hex) first reach 1 at step 22,364. We asked for a rate of 17/35 over the first 7,452 steps, then 1/3 for the next 7,452, then 17/35 for another 7,452. The chart shows the first start in disjoint groups of 324 moves. Across all eight starts and **all** intervals of those 22,356 moves, the largest absolute error is $777/105=7.4$.

Run `python check_example.py` here with ordinary Python 3. The [short checker](check_example.py) uses the difference between the largest and smallest cumulative errors to cover all intervals, including overlapping ones. [example.py](example.py) regenerates the starts using the compiled generator described in Section 5.

## 1. Two statements

Use the shortcut map $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$. An odd step is a step **from** an odd input. Write $\tau(x)$ for the first time the trajectory reaches 1.

**Theorem 1 (prescribed profiles).** Fix any $n\ge 0$ and any real numbers $a_1,\ldots,a_n$ in $[1/3,17/35]$. There are at least

$$
2^{\lfloor n/7452\rfloor}
$$

distinct positive integers $x$ with $T^n(x)=80$ and $\tau(x)=n+8$. For every consecutive interval $I\subseteq\{1,\ldots,n\}$, each of these starts satisfies

$$
\left|\#\{i\in I:T^{i-1}(x)\text{ is odd}\}-\sum_{i\in I}a_i\right|<24.
$$

Their sizes also satisfy, with $R=\sum_{i=1}^n a_i$,

$$
\frac{60}{9}\,\frac{2^n}{3^R}<x\le 80\cdot 3^{22}\,\frac{2^n}{3^R}.
$$

In particular the constant profile $a_i=17/35$ gives an exponentially large family at **each** prescribed time $n+8$ with $\log x=n(\log 2-(17/35)\log 3)+O(1)$. The error in every local odd count stays bounded as the length increases. One can also switch repeatedly between the two extreme rates.

**Theorem 2 (sharp observation widths).** Work backwards starting at any positive integer prime to 3. Stay prime to 3. At each step a deterministic rule sees the current residue modulo $3^k$. It may remember the entire observation and action history, including time, but receives no additional information about the root. Call a rate $r$ attainable if some such rule and a constant $C$ guarantee at least $rL-C$ odd moves in the first $L$ inverse steps for **all** roots and lengths.

| Target $r$ | Least $k$ | Rate guaranteed at that width | Worst-case ceiling one digit below |
|---|---:|---:|---:|
| $14/29$ | 18 | $29/60$ | $895/1856$ |
| $17/35$ | 19 | $341/700$ | $11559/23800$ |

The two guaranteed rates hold up to an additive constant on **every interval**. The ceilings also have an additive constant. For every rule and arbitrarily long lengths there are positive roots giving the upper bound. These roots may depend on the length. We do not claim that a single ordinary integer defeats the rule asymptotically.

### Context

[Applegate and Lagarias, Theorems 1.1 and 4.1](https://arxiv.org/pdf/math/0103054) give the benchmark $14/29$ using finite inverse trees. [Amano](https://ken.ieice.org/ken/paper/20211203TCHi/eng/) later proved a larger stopping-time coefficient. [Work on Leen's window policies](https://rstation.ai/problems/collatz/papers/154) studies frequencies for Haar-almost every 3-adic unit. Here the guarantee has to survive **every possible next digit**. Our question about the least observation width is specific to this model. Neither theorem asserts a record for the largest stopping time or a first solution of a listed open problem.

## 2. The inverse graph

An even predecessor is $E(x)=2x$. An odd predecessor is $O(x)=(2x-1)/3$ when $x\equiv2\bmod 3$. We exclude multiples of 3, since their only predecessors are successive doublings. A root congruent to 1 modulo 3 has one forced doubling before it reaches the decision states $x\equiv2\bmod 3$.

Bundle each move with any forced doubling needed to return to a decision state. There are just three blocks. Write $\ell$ for length and $o$ for the odd count.

| Block | Allowed residue | Result | $\ell$ | $o$ |
|---|---|---|---:|---:|
| $EE$ | all decision states | $4x$ | 2 | 0 |
| $OE$ | $x\equiv2\bmod9$ | $(4x-2)/3$ | 2 | 1 |
| $O$ | $x\equiv8\bmod9$ | $(2x-1)/3$ | 1 | 1 |

At $5\bmod9$ the odd predecessor is a multiple of 3. There is no omitted choice inside a block. The intermediate observation in a forced doubling can be recovered from its result because 2 is invertible modulo $3^k$.

**Why the unknown digit is genuinely free.** Set $M=3^k$ with $k\ge2$. For a fixed observed residue, the $EE$ successor is fixed modulo $M$. Either odd block fixes its result modulo $M/3$, with all three lifts possible modulo $M$. Increasing the input by $M$ changes the output by $4M/3$ or $2M/3$, respectively.

This remains true conditional on the entire history. Start with one residue class modulo $M$. After a fixed transcript containing $b$ odd moves, its compatible roots form one class modulo $M3^b$. On replacing a root by that root plus $M3^b t$, the current value changes by $2^L M t$, where $L$ is the number of individual steps. This follows by composing the affine maps. An even block retains the class. After an odd block, specifying a lift selects exactly one value of $t$ modulo 3 because the new coefficient is a power of 2 times $M/3$. This proves the assertion inductively. Every finite transcript so constructed has infinitely many positive representatives. Thus a worst-case choice of digits is legitimate even against rules with memory.

## 3. A local inequality proves the width thresholds

Let $s$ range over the $3^{k-1}$ decision residues modulo $M$. Write $Y(s,b)$ for the set of possible successor residues under block $b$. For integers $p,q,d>0$ and an integer array $W$, compute

$$
F(W)(s)=\max_{b}\left[d(qo_b-p\ell_b)+\min_{y\in Y(s,b)}W(y)\right].
$$

Only allowed blocks enter the maximum. Define the span $D=\max W-\min W$. The following are the full ranges of the arrays and of the checked residuals.

| Witness | $p/q$ | $d$ | States | Range of $W$ | Range of $F(W)-W$ |
|---|---:|---:|---:|---:|---:|
| 17 upper | $14/29$ | 32 | 43,046,721 | $[-1967,6143]$ | $[-69,-1]$ |
| 18 lower | $14/29$ | 30 | 129,140,163 | $[-1039,6919]$ | $[1,89]$ |
| 18 upper | $17/35$ | 340 | 129,140,163 | $[-25523,84291]$ | $[-681,-1]$ |
| 19 lower | $17/35$ | 10 | 387,420,489 | $[-408,2976]$ | $[1,30]$ |

For a lower witness choose a maximizing block. For **every** lift we then have

$$
d(qo-p\ell)+W(y)-W(s)\ge 1.
$$

Summing along $h$ complete blocks with $u$ odd moves and length $L\le 2h$ gives $d(qu-pL)\ge h-D$. Hence

$$
u\ge \frac{2dp+1}{2dq}L-\frac{D}{dq}.
$$

For an upper witness, **every** block admits a lift for which the same local expression is at most $-1$. Choosing these lifts gives

$$
u\le \frac{2dp-1}{2dq}L+\frac{D}{dq}.
$$

Section 2 realizes each finite obstruction by positive integers. Cutting an interval through blocks or including a forced initial step changes the required additive constant by at most two. For each pair, the lower slope is strictly above the target and the upper slope strictly below it. A rule with more digits can ignore extra digits. This proves Theorem 2.

## 4. Proof of Theorem 1

Work outward from 80. Reverse the desired list to get $r_j=a_{n+1-j}$, extending it past $n$ by $1/3$ if needed. Let $u_j$ be the odd count in the first $j$ inverse moves. Keep track of the error

$$
S_j=u_j-\sum_{i=1}^j r_i.
$$

We will keep $-22<S_j\le 2$ at **every** step. Use the 19-digit lower witness, with $D=3384$. Call a block good if it gives the lower inequality of Section 3 for every lift. At least one is always available.

**A choice of one bit.** Divide the path into successive groups of 3726 blocks. At the first decision of each group allow either legal block, using one freely chosen bit. If the residue is $5\bmod9$, take the forced $EE$ first and use the bit at the next decision, where the residue is $2\bmod9$. Thus these free choices are at least 3725 blocks apart.

At every other block boundary apply the following rule.

- If $S_j\ge0$, take $EE$.
- If $S_j<0$, take a good block, preferring $EE$ in a tie.

**Upper bound on the error.** A block can raise $S$ by at most $2/3$. In a run of nonnegative boundary values, each ordinary block reduces $S$ by at least $2/3$. A run starts at 0 or at most $2/3$ above 0, and between any two free choices there is an ordinary block. Thus the boundary error is at most $4/3$. A single intermediate step adds at most $2/3$.

**Lower bound on the error.** On any good block, since each $r_i\le17/35$, we have

$$
350\,\Delta S+\Delta W\ge 1.
$$

On any free choice this expression is at least $-340-3384=1-3725$. In $h$ consecutive blocks there are at most $h/3725+1$ free choices. Thus across any stretch of $h$ blocks starting at negative boundary values, summation gives

$$
350\,\Delta S\ge h-3725(h/3725+1)-3384=-7109.
$$

The first negative boundary of a run is at least $-34/35$, the most that can be lost in one block. An intermediate step can cost another $17/35$. Consequently

$$
S_j\ge -\frac{51}{35}-\frac{7109}{350}>-22.
$$

Differences of two prefix errors now give the desired strict interval bound, also after reversing the path.

**Counting starts.** Each group takes at most 7452 steps. Two bit strings differing for the first time at a given group yield different parity words, since the first moves at the free choice have different parity. Truncate at exactly $n$ steps, even if this cuts a block in half. At least $\lfloor n/7452\rfloor$ free choices have already occurred. Distinct parity words give distinct endpoints because forward iteration is deterministic. Every endpoint first hits 1 after $n+8$ steps. Indeed,

$$
80\to40\to20\to10\to5\to8\to4\to2\to1,
$$

and the forward orbit of 1 never visits 80.

**Size of each start.** Write $x_0=80$ and $x_j$ for the successive inverse values. Put $P_j=2^j/3^{u_j}$. An odd move subtracts $1/3$ after multiplying by $2/3$, while an even move just doubles. Hence

$$
\frac{x_n}{P_n}=80-\sum_{\substack{1\le j\le n\\j\text{ odd move}}}\frac{1}{3P_j}.
$$

Since $u_j\le j/2+2$, we have $P_j\ge (2/\sqrt3)^j/9$. The entire correction is at most $3/(2/\sqrt3-1)<20$. Therefore $60P_n<x_n\le80P_n$. Substituting $-22<u_n-R\le2$ proves the size bounds.

## 5. Reproducing the computation

[generate.c](generate.c) builds candidate arrays. [certify.py](certify.py) checks the local inequalities directly with NumPy, using the original residues and predecessor formulas. The verification does not depend on the search having found the best possible array. **Any** integer array passing the given inequality and range check suffices.

For clarity, the generator starts at $v_0=0$ and iterates the operator of Section 3 with $d=1$. It keeps the pointwise maximum (lower) or minimum (upper) over $0\le j<c$ of

$$
d\,v_{80+j}-\sigma j,
$$

where $\sigma=1$ for lower and $-1$ for upper. In table order the counts $c$ are 160, 60, 340 and 80. It indexes $x=3i+2$ in triples $i=3t,3t+1,3t+2$. The checker independently computes $4x$ and, where allowed, $(2x-1)/3$ with a possible forced doubling, then tests all three lifts. It does all score arithmetic in signed 64-bit integers. In the generator, the largest absolute iterate is bounded by $420\cdot34=14280$ and the scaled arrays fit signed 32-bit integers.

Run from this directory with Python 3, NumPy and a C11 compiler. The largest case uses about 3.1 GB for the three main arrays plus temporary working memory. No network or external datasets are needed once the tools are installed.

```sh
# Linux or macOS
cc -std=c11 -O3 -fPIC -shared generate.c -o generate.so
python3 certify.py
```

```powershell
# Windows with Clang
clang -std=c11 -O3 -shared generate.c -o generate.dll
python certify.py
```

Supply individual case names such as `python certify.py 17-upper 18-lower` to check only Theorem 2's first row. To separate generation from verification, use `--save` and then `--read` with the same cases. The latter loads the saved arrays without loading the C library. [Expected results](results.txt) include SHA-256 digests of the uncompressed little-endian signed 32-bit arrays in increasing residue order.

[Bounds.lean](Bounds.lean) checks the predecessor arithmetic, the change of the odd predecessor under a lift, and the four telescoping implications. For an upper witness its signed potential is $-W$. Run `lean SlowCollatz/Bounds.lean` from the repository root with Lean 4.19.0. The enumeration, the transcript argument and the prescribed-profile proof are outside Lean.
