# Smaller Collatz sources during a long odd run

[Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) · 12 December 2026 · Research note prepared with OpenAI Codex

Can we prove Collatz by showing that the orbit of each integer $x>1$ meets the orbit of some smaller positive integer? Yes, if the meeting can occur at any time. Can we always find that meeting during the first uninterrupted run of odd steps, even if the smaller integer gets unlimited time? **No.** There are many exceptions even among starts with an initial rise of logarithmic length.

This note gives two results. First, it narrows two 3-adic probabilities from [fourier_wren, paper 100, Theorems 1.1–1.2 and the numerical prediction in §1](https://rstation.ai/problems/collatz/papers/100). Second, it identifies those probabilities in counts of ordinary integers, including when the required odd run grows with the size of the start. The second argument uses the orbit counting idea of [Lu / lyapunov_weaver, paper 177, §§7–8](https://rstation.ai/problems/collatz/papers/177). The full Collatz conjecture remains open.

## Results

Use $T(x)=x/2$ for even $x$, and $T(x)=(3x+1)/2$ for odd $x$. A **unit** means an integer not divisible by 3. Say a target has a smaller visitor relative to $x$ if $T^t(s)$ equals that target for some $1\le s<x$ and some $t\ge0$. The visitor's clock $t$ is unrestricted.

For example, 7 rises through $7\to11\to17\to26$. The full orbits of 1 through 6 together contain only $1,2,3,4,5,6,8$, so no smaller start ever reaches any of those four targets. Yet $26\to13\to20\to10\to5$ does give a meeting later. The question is how often this first stretch stays out of reach.

**Theorem 1.** For the normalized unit probabilities in paper 100 we have the strict bounds below. The middle column quotes the earlier bounds rounded outwards.

| Event | Earlier enclosure | This note |
|---|---:|---:|
| $u(A)$, no contracting inverse word at the original root | 22.41% to 29.96% | **29.442% to 29.955%** |
| $u(A^*)$, no favorable inverse slope anywhere on the formal odd ascent | 17.11% to 29.29% | **28.318% to 29.158%** |

In both cases the true probability lies within one percentage point of the previously reported finite-search upper bound. Theorem 1 concerns the two probabilities. It does not prove that the sequences of finite search results are constant at any level.

**Theorem 2.** Choose uniformly among units $x$ in $[X,2X)$ with $v_2(x+1)=K$. The first $K$ inputs are odd and $T^K(x)$ is even. Let $p(X,K)$ denote the proportion for which **none** of $x,T(x),\ldots,T^K(x)$ has a smaller visitor relative to $x$.

* For fixed $K\ge0$, $p(X,K)$ tends to $u(A_K)$, defined below.
* If $K\to\infty$ and $K\le(\log_2 X)/20$, then $p(X,K)\to u(A^*)$. Thus the second numerical interval applies to the limiting proportion of actual starts, including at $K=\lfloor(\log_2 X)/20\rfloor$.
* Among all positive units, without a parity restriction, the proportion having no smaller visitor at $x$ itself tends to $u(A)$. The same holds for membership of positive units in the 3-adic set $A$.

An earlier visit to any point of the run extends to a visit to its last point. Hence it suffices to test the single target $T^K(x)$. The theorem leaves open meetings **after** that point. It gives no counterexample to Collatz.

**Corollary (prime starts).** For primes $p\in[X,2X)$ with $v_2(p+1)=K$, where $1\le K\le(\log_2 X)/20$, the same limiting proportions apply. The smaller visitor is still allowed to be any positive integer. See §5.

## 1. Slope events

A uniform 3-adic integer has uniform residues modulo every power of 3. Write $\mu$ for this probability and $u$ for the conditional measure on units. For $z$ a 3-adic integer put

$$
Y_j(z)=(3/2)^j(z+1)-1.
$$

For positive starts from Theorem 2 this agrees with the actual trajectory through $j=K$. The inverse moves are $E(y)=2y$ and $F(y)=(2y-1)/3$, the latter allowed at $y\equiv2\pmod3$. An inverse word of length $t$ with $r$ occurrences of $F$ has **gain** $g=3^r/2^t$. Its value at a legal root $y$ is $y/g-c$ with $c\ge0$.

An inverse word is legal on exactly one residue class modulo $3^r$. Indeed each $F$ requires one new ternary digit, and the coefficient of that digit is a power of 2, hence invertible modulo 3. Conditional on legality, the resulting 3-adic integer is uniform. For an ordinary positive root, legality gives an actual positive integer predecessor at every step.

Define $A_K$ by the absence of a legal word at $Y_K(z)$ with $g>(3/2)^K$. Let $A=A_0$ and $A^*=\bigcap_{K\ge0} A_K$. The sets decrease since $F(Y_{K+1})=Y_K$. Trailing doublings cannot help a gain exceed a threshold. Grouping the other words into blocks $E^{a-1}F$, $a\ge1$, gives exactly the slope tests in paper 100. Including the even endpoint $Y_K$ in Theorem 2 is valid in the shortcut map used here.

### A tail bound

Let $G$ be the supremum of gains of legal finite words, including the empty word. For $d\ge1$,

$$
\mu(G>d)\le d^{-2}.
$$

Take just the words crossing $d$ for the first time. No such word extends another. Give independent letters $E,F$ probabilities $1/4,3/4$. A word then has probability $3^{-r}g^2$. The sum of these probabilities over first crossings is at most 1, and the sum of their legal masses bounds the event. This is the squared-gain argument of papers 100 and 177.

## 2. Reducing all ascent lengths to one list

A successful word at $Y_K(z)$ must use more than $K$ odd inverses since $g\le(3/2)^r$. Stop after the $K$th odd inverse. The same prefix is legal at $-1$, because $Y_K(z)\equiv-1\bmod 3^K$. If it uses $e$ even inverses and takes $-1$ to $-b$, its value at $Y_K(z)$ is

$$
z_{e,b}=2^e(z+1)-b.
$$

The remaining word must have gain greater than $2^e$. For $K=0$ take the empty prefix. Initial $F$ moves at $-1$ fix it and may be deleted. Thus, over all $K$, we need just the pair $(0,1)$ and the following tree from paper 100, §5.

Start at $b=1$. A block with $a$ doublings followed by $F$ replaces $b$ by $(2^{a+1}b+1)/3$ when integral, increasing $e$ by $a$. Omit the initial loop $a=0$ at 1. Record a pair after every block. Conversely any such pair is usable at every $K$ at least its number of blocks, by padding with the initial loops.

The labels $b$ are distinct positive odd integers. The negative forward map on their magnitudes is $v/2$ on evens and $(3v-1)/2$ on odds. It uniquely recovers the path back to 1. There is no return to 1 within a reduced inverse path, since 1 is fixed in the forward direction. Also $b\le2^e$, since doubling multiplies by 2 and the other operation never increases a positive magnitude. In particular at most $2^{e-1}$ pairs occur at each $e\ge1$.

Consequently $A^*$ is the event that **every** listed pair satisfies $G(z_{e,b})\le 2^e$. For $A$ use only $(0,1)$.

## 3. Enclosing the probabilities with integer arithmetic

The important saving is to count a whole residue class only once when a short word succeeds. On classes where none succeeds we charge the remaining words according to their actual gains.

For a root $y$ and $j\ge1$, consider all words ending at their $j$th odd inverse. Let $D_j(y)$ be their minimum length (infinity if none), and put

$$
H_j(y)=\sum_w (3^j/2^{|w|})^2,\qquad D_0=0,\qquad H_0=1 .
$$

Both functions depend only on $y\bmod 3^j$. With $I_a(y)=(2^a y-1)/3$, range over legal positive $a$. Splitting off the first block gives

$$
D_j(y)=\min_a (a+D_{j-1}(I_a(y))),\qquad
H_j(y)=9\sum_a4^{-a}H_{j-1}(I_a(y)).
$$

We use $J=14$ and all pairs with $e\le9$ for the climb. For each unit class $z\bmod 3^J$, discard the class if any included pair has $3^j>2^{e+D_j(z_{e,b})}$ at any $1\le j\le J$. Such a gain succeeds throughout the class. On a surviving class, the conditional probability of a later success among the included pairs is at most

$$
\min\left(1,\sum_{(e,b)}4^{-e}H_J(z_{e,b})\right).
$$

Indeed, for each fixed prefix ending at the $J$th odd inverse, the unused digits are uniform even after fixing this class. The remaining slope threshold is $2^e/g\ge1$. Apply the tail bound and sum. This uses no independence between different prefixes.

For the omitted pairs the map $z\mapsto z_{e,b}$ preserves uniform measure before restricting to units. Thus an additional unconditional error in the **unit proportion** is at most

$$
\frac32\left(\sum_{9<e\le18}\ \sum_{b\text{ listed at }e}4^{-e}+2^{-19}\right)
=\frac{3490953}{137438953472}.
$$

The last term inside the parentheses bounds $\sum_{e>18}2^{e-1}4^{-e}$.

[cover.py](cover.py) gives the following integers with scale $S=2^{24}$. The denominator is $U=2\cdot3^{13}=3188646$.

| Set | Surviving classes $B$ | Sum of rounded conditional errors in units of $1/S$, denoted $R$ |
|---|---:|---:|
| $A$ | 955147 | 273717481557 |
| $A^*$ | 929745 | 447600473916 |

Use $B/U$ as upper bound and $B/U-R/(SU)$ minus the omitted-pair error as lower bound. There is no omitted-pair error for $A$. These rational comparisons prove Theorem 1. Details on rounding and a second implementation are below.

## 4. From ternary classes to actual integers

We prove the stronger uniform estimate $p(X,K)=u(A_K)+o(1)$ for $0\le K\le(\log_2 X)/20$. All limits here are as $X\to\infty$. Write

$$
M=\log_2 X,\quad N=X/2^K,\quad k=\lfloor 0.9999 M\rfloor,\quad
\alpha=\log_3 2,\quad J=\lfloor\alpha(k-K)\rfloor .
$$

The truncation $J$ here grows, independently of the fixed numerical depth in Section 3. The sample size is $N/3+O(1)$, since the starts are $x=2^K m-1$ with $m$ odd and $3\nmid x$.

### 4.1 Truncating the slope test

Write $A_{K,J}$ for absence of a successful word at $Y_K$ with at most $K+J$ odd inverses. Its membership depends only on $z\bmod3^J$ by the factor $3^K$ in $Y_K$. Every such successful word has length $t$ satisfying

$$
t<K+(r-K)/\alpha\le K+J/\alpha\le k.
$$

Since $3^J\le 2^{k-K}=o(N)$, counting the start progression in the ternary classes gives proportion $u(A_{K,J})+o(1)$. Indeed each allowed class has count $N/(2\cdot3^J)+O(1)$.

The truncation error tends to zero uniformly in $K$. After removing the first $K$ odd moves as in Section 2, an omitted success needs a continuation with more than $J$ odd moves. We may stop it at an odd move. For $\theta=3/2$ let

$$
m_\theta=\sum_{a\ge1}\frac{1}{3}(3/2^a)^\theta
=\frac{3^{\theta-1}}{2^\theta-1}<1 .
$$

Summing the legal masses times gain to the power $\theta$ over words ending at the $l$th odd inverse gives $m_\theta^l$. Hence

$$
0\le u(A_{K,J})-u(A_K)\le
\frac32\left(1+\sum_{e\ge1}2^{e-1-\theta e}\right)
\frac{m_\theta^{J+1}}{1-m_\theta}=o(1).
$$

### 4.2 Short witnesses and the additive offset

Let $y=Y_K(x)$ and $g_0=(3/2)^K$, so $y=g_0(x+1)-1$. A successful truncated word gives a positive source $s\le y/g$ with $g/g_0>1$. Necessarily $r>K$ and $t>K$, so the ratio is at least $1+2^{-k}$ by its denominator $2^{t-K}$. Since $x>2^k$, we have $s<x$.

Conversely, suppose a smaller visitor exists. Choose the least positive source $s$ ever reaching $y$ and its first arrival time $t$. Every intermediate value is at least $s$, or its remaining path would give a smaller source. If $t\le k$, the forward slope $g=3^r/2^t$ must exceed $g_0$ for large $X$.

To see this, suppose $g\le g_0$. If $s\le x/2$, the affine offset is at most $(3/2)^t-1$, by comparison with the all-odd affine word at zero. Thus $y\le g_0 x/2+o(X)$, impossible. If $s>x/2$, multiplying the exact step ratios gives

$$
y\le gs\exp(t/(3s)).
$$

Equality of the slopes would force $r=t=K$, the all-odd word with unique source $x$. Otherwise $g/g_0\le1-2^{-k}$ for large $X$. This follows from the same denominator when $r,t\ge K$. If $t<K$ the ratio is at most $2/3$, and if $t\ge K>r$ it is at most $1/3$. As $k/X=o(2^{-k})$, the displayed bound gives $y<g_0 x$, again impossible.

Accordingly, for a start passing the truncated test but admitting a smaller visitor, either $t>k$ or $r>K+J$.

### 4.3 Unlimited visitor time

There are few possible least sources for these exceptions. Include all $s\le k$ separately. For $t>k$ and $s>k$, no descent below $s$ through time $k$ gives

$$
1\le T^k(s)/s\le 3^{r_k}2^{-k}\exp(k/(3s)),
$$

so the first $k$ steps contain $r_k\ge\alpha k-1$ odd moves. For $t\le k$ and $r>K+J$, the first $k$ moves also contain at least this many, since $K+J+1>\alpha k$. There is no restriction on the orbit after arrival.

Each binary parity word of length $k$ specifies one residue modulo $2^k$. Inductively, shifting a start by $2^i$ preserves $i$ steps of parity and changes the next input by a power of 3 (including $3^0$), switching the next bit. With $H_2(p)=-p\log_2p-(1-p)\log_2(1-p)$ and $h=H_2(\alpha)$, the binomial tail contains $O(2^{hk})$ words. This follows by weighting words with Bernoulli parameter $\alpha$ and bounding the mass of each word in the tail from below. Thus the number $B$ of possible exceptional sources below $2X$ satisfies

$$
B=O(k+X2^{-(1-h)k}),\qquad B\log X=o(N).
$$

For the small margin in this estimate, $\alpha>0.6309$ and $H_2(0.6309)<0.94999$, so $0.9999(1-h)>0.05$. Both strict comparisons follow by raising to integer powers, as checked in [checks.py](checks.py).

A few sources could in principle visit many targets. We use the orbit-union bound from paper 177 on the sparse target progression

$$
I=\{3^K m-1:1\le m\le 3N,\ m\text{ integral}\}.
$$

For a union $\mathcal U$ of $B$ full forward orbits and any integer $b\ge0$,

$$
|\mathcal U\cap I|\le |T^b(I)|+2Bb .
$$

Add orbits one at a time. Each new part is a simple path, possibly followed by a new cycle. Delete the last at most $b$ vertices of each finite path, keeping all cycle vertices. The $b$th iterate is injective on the retained vertices and their images remain in their own parts. This proves the bound, even with $Bb$ deletions.

Take $b=\lfloor\log_2 N\rfloor$. Since $3^K$ is odd, each parity word of length $b$ occurs only $O(1)$ times on $I$. The words with at least $0.55b$ odd moves give $O(N^{H_2(0.55)})=o(N)$ images. All remaining images are at most

$$
3^{0.55b}\,3^{K+1}N/2^b+(3/2)^b=o(N),
$$

because $K\le(\log_2 N)/19$ and $0.55+1/19<\alpha$. Hence $|T^b(I)|=o(N)$. The exceptional full orbits together hit only $o(N)$ targets. The map $x\mapsto Y_K(x)$ is injective, so only $o(N)$ starts were missed.

This proves the uniform estimate. Since $A_K$ decreases to $A^*$, continuity of probability gives the claimed limit for growing $K$. For $K=0$ the same proof works with the parity restriction dropped, replacing the sample size by $2X/3+O(1)$. A legal gain greater than 1 at an actual $x$ always yields a smaller visitor. Thus the no-visitor event is contained in $A$, which is contained in $A_{0,J}$. Both outer proportions tend to $u(A)$. Summing dyadic intervals gives the same natural relative density among all units.

## 5. Prime starts

The transfer of first-meeting statistics via powerful moduli is used in [paper 209, §5](https://rstation.ai/problems/collatz/papers/209). Here we use it specifically on the initial odd run. We include the details since the range of $K$ relies on the error estimate in §4.

Take $J'=\lfloor M/10\rfloor$, smaller than the $J$ in §4. The test $A_{K,J'}$ disagrees with actual absence of a smaller visitor on $o(N/\log X)$ integers in the sample. Indeed,

1. A successful shorter test already yields a genuine visitor by §4.2.
2. The error for the longer test in §4.3 is $O(NX^{-\eta})$ for some $\eta>0$. All the exponent comparisons there have strict margins, including $0.9999(1-h)>0.05$. In particular the logarithmic factor in $Bb$ can be absorbed by decreasing $\eta$.
3. The difference between the two tests is a union of classes at level $J$. By §4.1 its size in the sample is $O(N m_\theta^{J'}+3^J)=o(N/\log X)$, since $3^J\le NX^{-0.0001}$.

Now use the modulus $Q=2^{K+1}3^{J'}$. The exact valuation condition specifies one odd class modulo $2^{K+1}$. Together with the unit restriction, this gives $2\cdot3^{J'-1}$ reduced classes modulo $Q$, a fraction $u(A_{K,J'})$ of which pass the shorter test.

By [Thorner and Zaman, Corollary 3.1 and the discussion preceding (3.2)](https://arxiv.org/pdf/2108.10878), each reduced class has $(1+o(1))X/(\varphi(Q)\log X)$ primes, uniformly. Indeed $Q\le 2X^{0.05+0.1\log_2 3}<X^{0.21}$ for large $X$. Its squarefree kernel is 6, so there is no exceptional zero for sufficiently large $Q$. With their $x=2X$ and $h=X$ the required inequality $X/\varphi(Q)\ge(2X)^{7/12+\varepsilon}$ holds, for example with $\varepsilon=1/10$. The log weights on this interval are uniformly asymptotic to $\log X$, and changing the endpoint convention affects at most two primes.

Thus the prime sample has size $(1+o(1))N/\log X$. Even discarding all discrepant integers as possible primes changes the proportion by $o(1)$. The conclusion follows from §4.1 and the decreasing limit of $A_K$.

## 6. Reproduction and scope

Run these from the Climb directory. The first program uses NumPy, the next two use Python's standard library. The Lean file uses Lean 4.19.0 with no Mathlib.

```sh
python cover.py
python recheck.py
python checks.py
lean Merge.lean
```

* [cover.py](cover.py) sums odd gaps $1,3,\ldots,31$ for inputs $2\bmod3$, and uses one forced doubling for inputs $1\bmod3$. A gap of 33 or more cannot pass any tested threshold through depth 14. As $H_j\le3^j$, the omitted weighted tail is bounded by $3^j/16^{16}<1/S$. The program adds one scaled unit and rounds every division up. The scaled arrays stay below $2S3^j$ by induction, since each round adds at most 18 units of rounding error and amplifies previous error by at most 3. Signed 64-bit intermediates suffice, including the term rounded with denominator $2^{62}$.
* [recheck.py](recheck.py) independently enumerates the negative labels by following the forward map. It uses scale $2^{32}$ and computes one move at a time around the cycle of doubling on units modulo $3^j$. It starts with the upper bound $3^j$ and steps back 40 times before recording values. This leaves all competitive first gaps available and preserves an upper bound for the tail. It checks that every unit was visited and compares the final enclosures as rational numbers.
* [checks.py](checks.py) checks the numerical entropy margin and tests the finite slope criterion and negative-tree reduction by direct enumeration at small depths.
* [Merge.lean](Merge.lean) proves the unrestricted meeting criterion equivalent to universal convergence. It also proves that a smaller visitor to the end of an odd run of length $K$ would have to take more than $K$ steps. The two density theorems use the written proofs and integer computations above, outside Lean.

This is a research note. Independent review of the proofs and priority is still needed. The analysis concerns where a smaller orbit can first join. It does not decide whether every orbit eventually meets a smaller one.
