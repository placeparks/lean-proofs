# An exponent of 360 for localized Collatz density

[DOI 10.6084/m9.figshare.35306224](https://doi.org/10.6084/m9.figshare.35306224) · [Diderot](https://projectdiderot.com/papers/893335af-8749-4790-93db-7da743098100) · [alphaXiv](https://www.alphaxiv.org/abs/2612.diagonal-routing-collatz-density) · [aiXiv](https://aixiv.science/abs/aixiv.261212.000005)

**Hannan Shoukat** · [ORCID 0009-0007-8885-691X](https://orcid.org/0009-0007-8885-691X) · [BibTeX](Diagonal.bib)

Research preprint, version 2 · 12 December 2026 · [PDF](../output/pdf/Collatz-Diagonal.pdf) · [Typst source](Diagonal.typ) · [CC BY 4.0 for the paper](https://creativecommons.org/licenses/by/4.0/)

Hannan Shoukat directed the project. OpenAI Codex developed the bound and its proof, wrote the manuscript and code, and ran the checks.

**Verified in Lean 4.35.0-rc2.** The [clean build](https://github.com/placeparks/lean-proofs/actions/runs/48899139280) passed for [Check360.statement](https://github.com/placeparks/lean-proofs/blob/309627d58a47ebb898aa228a8f8cc8146973b37f/Routing/Check360.lean). The last step uses the counting theorem from Rahil Banthia’s [pinned Lean development](https://github.com/anotb/collatz-density-local/tree/0f1a66dc3d2ceb5f80d608447a8b6fc637759502). See the [verification record](Verification.md) for the axiom reports and reproduction steps. Independent mathematical review and priority assessment remain outstanding.

## Theorem and scope

For every natural number $N$, at least

$$
\left\lfloor \frac{N}{2^{2^{360}}}\right\rfloor
$$

odd integers $s$ with $N/5<s<N$ reach 1 within **both** $\lfloor10.42818\ln s\rfloor$ ordinary Collatz steps and $\lfloor3.47606\ln s\rfloor$ Syracuse steps. An ordinary odd step maps $x$ to $3x+1$ and each halving costs one step. A Syracuse step takes the odd part of $3x+1$ from odd $x$.

| Source | Exponent $e$ in $\lfloor N/2^{2^e}\rfloor$ | Sufficient integer $K$ with $e\le 2^K$ |
|---|---:|---:|
| [Banthia, earlier additive routing](https://github.com/anotb/collatz-density/blob/3b571f66439592ad18f09e9ebcc9cbd110e895d0/additive-routing/collatz-routing.tex) | 2560 | 12 |
| [Our first version](https://github.com/placeparks/lean-proofs/tree/f2e0f06f64415e0030b8dc343d56d5fa4368db1f/Routing) | 870 | 10 |
| [This diagonal construction](https://github.com/placeparks/lean-proofs/blob/309627d58a47ebb898aa228a8f8cc8146973b37f/Routing/Check360.lean) | 360 | 9 |
| [Banthia, localized density on $(N/3,N)$](https://github.com/anotb/collatz-density-local/blob/0571e7e7dc36bbb10bb3e2e3b3dd17a5909dc60a/Level/Five/Audit.lean#L38-L45) | 32 | 5 |

**Comparison with the published manuscript.** Version 2 uses 2560 as its historical baseline. Banthia now reports exponent 32 under the same two time limits. Every start in $(N/3,N)$ lies in $(N/5,N)$, and $\lfloor N/2^{2^{32}}\rfloor\ge\lfloor N/2^{2^{360}}\rfloor$. His statement therefore implies our numerical bound. We compared the statements without replaying his exponent-32 proof. Our bound is zero below $2^{2^{360}}$. The Collatz conjecture remains open.

[Independent review requested](https://github.com/placeparks/lean-proofs/issues/3) for the diagonal construction and the bounded seed in every residue class in [Seed360.lean](Seed360.lean).

Banthia fixes the total valuation of an inverse block so all its maps have the same multiplier. He uses a difference cover, growth in two directions and carry repair. Our first version allows a small missing fraction in that cover. **The additional idea here is to let all 64 middle positions contribute to each binary window.** Their coefficients supply every odd residue modulo 256 up to sign. We assign windows along diagonals so that the order of exponents within each block remains strict.

## 1. A digit expansion with a capacity per coefficient

Use integer precisions $2^{121}\le n\le 2^{182}$ and put

$$
D=65536,\quad t=\left\lceil\frac{n}{724\cdot256D}\right\rceil,\quad
B=1148\cdot256t=293888t,\quad M=DB,\quad w=257t .
$$

**Window lemma.** Except for at most a fraction $32769/t$ of the residues $v\bmod 2^B$, there is a representation

$$
v\equiv\sum_{j=1}^{64}3^j\sum_{l=1}^{w+1}(2^{p_{j,l}}-2^{r_{j,l}})\pmod{2^B},
\qquad 0\le p_{j,l},r_{j,l}<B.
$$

**Proof.** The 128 signed coefficients $\pm3^j$ for $1\le j\le64$ give the 128 odd residues modulo 256 exactly once. This finite fact is checked by `alphabet` in [Diagonal.lean](Diagonal.lean). Equivalently 3 has order 64 and its powers modulo 8 exclude $-1$.

Generate independent symbols. With probability $1/2$ emit zero and advance one bit. Otherwise choose one of the 128 signed coefficients uniformly, emit it and advance eight bits. The represented integer is the sum of each emitted symbol times $2^p$, where $p$ is the total advance before that symbol. Stop when the advance reaches or passes $B$.

The result is uniform modulo $2^B$. For any remaining width $b>0$, the zero branch gives a uniform even residue by induction at width $b-1$. The other branch gives uniform odd low bits up to width $\min(8,b)$. If $b>8$, the independent higher part is uniform by induction at width $b-8$ and absorbs the carry of the signed coefficient. The width-zero case is trivial.

Consider the first $65536t$ symbols of the infinite stream, even if the expansion stops early. Their total advance has mean $294912t=B+1024t$ and variance $65536t\cdot49/4$. By Chebyshev the probability of advancing less than $B$ is at most $1/t$. Each particular signed coefficient has count of mean $256t$ and variance at most $256t$, hence probability at most $256/t$ of exceeding $w$. The union bound gives $(1+128\cdot256)/t$. Any residue having no suitable expansion must arise only from failures, so uniformity gives the claimed bound even if multiple symbol streams encode the same residue.

For each $j$, add the same term $2^{B-1}$ to the two lists. On each side split this added power as often as necessary, replacing $2^a$ by two copies of $2^{a-1}$. At most $w\le B-1$ splits are required. The lists now have exactly $w+1$ terms each.

### Formal proof of the window lemma

[Window.lean](Window.lean) proves a stronger version by counting residues directly. For every integer $t\ge64$ the missing fraction is at most $11211/t$. The smaller constant improves the estimate in this lemma. We retain the original exponent 360 in the density claim.

Here is the argument checked by Lean. Number the 128 signed coefficients by their odd residues $2i+1\bmod256$ for $0\le i<128$. If $b$ bits remain after using coefficient $i$ a total of $m_i$ times, keep the integer

$$
z_i=1152m_i-(B-b),\qquad E(z)=\sum_i z_i^2.
$$

Write $F(b,z)$ for the number of residues without a representation by lists of further powers of lengths $l_i$ satisfying $z_i+1152l_i\le b+2176t$. All exponents in these lists lie in $[0,b)$. At the root $b=B$ and $z=0$, so the constraint reads $l_i\le257t$.

For $b\ge8$, even residues use one bit and replace $z$ by $u=z-\mathbf{1}$. Odd residues with low byte $2j+1$ use eight bits and replace it by $v_j=z-8\mathbf{1}+1152e_j$, where $e_j$ is a coordinate vector. Subtracting the actual signed coefficient before division just translates the quotient residues. Therefore

$$
F(b,z)\le F(b-1,u)+\sum_j F(b-8,v_j).
$$

The linear terms in the following energy comparison cancel.

$$
128E(u)+\sum_j E(v_j)\le256E(z)+1152\cdot160000.
$$

Induction gives $(2048t)^2F(b,z)\le2^b(E(z)+160000b)$. For $b<8$, if the energy is below $(2048t)^2$, the slack permits using an odd coefficient up to seven times, one bit at a time. Otherwise the trivial bound $F\le2^b$ suffices. At the root, $160000\cdot293888/2048^2=11210.9375$. Reorder the lists by coefficient and pad both signs to length $257t+1$ as above. The final theorem is `Window.window` and includes the reordering and padding.

## 2. Building a large difference set

Put

$$
P=3^{n-1},\quad Q=3^{67},\quad L=2\cdot3^{66},\quad
h=L+1000,\quad k=(D+63)(w+1)+h .
$$

The following parameter inequalities are checked in [Diagonal.lean](Diagonal.lean).

$$
t\ge2^{87},\qquad 704k\le n,\qquad M+h+L+134<4n,\qquad k+2\le n .
$$

Also $2^M\ge P$ because $3^{724}<2^{1148}$. All occurrences of “unit” below mean prime to 3.

A block consists of 66 inverse Syracuse steps $x\mapsto(2^e x-1)/3$ of total valuation $4n$. For strictly decreasing integers $4n>b_0>\cdots>b_{64}>0$ take the 66 successive differences after adjoining $4n$ and 0. Its endpoint is

$$
(2^{4n}x-H(b))/3^{66},\qquad
H(b)=2^{b_0}+\sum_{j=1}^{64}3^j2^{b_j}+3^{65}.
$$

As in Banthia's proof, an integral endpoint forces every step to be integral. Reduce the numerator modulo 3 to obtain the first division, cancel the factor 3 and repeat. Each legal step from a positive odd integer gives a positive odd predecessor.

Fix an input unit $z\bmod Q$ and an output digit $y\in\{1,2\}$. Let $T\subseteq\mathbb Z/P\mathbb Z$ consist of the integral values modulo $P$ of

$$
\tau(b)=(2^{4n}z-3^{66}y-H(b))/Q.
$$

For an input $z+Qu$ the possible outputs in the digit $y$ are exactly $y+3(2^{4n}u+T)$ modulo $3^n$. We claim

$$
|kT-kT|\ge(1-2^{-53})P. \tag{1}
$$

Here $kT$ denotes sums of $k$ members of $T$, allowing repetitions.

### 2.1 Encoding and ordering

Let $x$ be uniform in $[0,2^M)\cap\mathbb Z$. First represent $Qx$ in $D$ successive windows of $B$ bits, working low to high. At window $i$ subtract the previously chosen contributions and divide the difference by $2^{iB}$. Apply the window lemma to the resulting residue modulo $2^B$, and include the contributions shifted by $iB$. Fix one representation for each admissible residue in advance.

Conditioning on the low $iB$ bits of $x$ fixes all earlier decisions and carries. Given success so far, the new residue is an affine function of the next $B$ bits with odd coefficient $Q$, hence uniform. The chance of any failure is at most $D\cdot32769/t$.

[Pack.lean](Pack.lean) proves the count directly with the improved single-window estimate. Splitting each input as $i+2^B j$ leaves $Qj+c$ for an integer carry $c$ fixed by the first window. Induction with arbitrary initial carry gives at most $11211D/t$ failures as a fraction of the binary inputs, hence at most $2^{-57}$ here.

We must use the same 64 positions in every physical block. Form bundles $a=1,\ldots,D+63$, each containing $w+1$ pairs of blocks. In row $l$ and column $j$ use window $i=a-j$. For the two blocks define the respective exponents $b_j$ by

$$
\begin{cases}
64+i & i<0,\\
64+iB+p_{j,l}^{(i)}\ \text{or}\ 64+iB+r_{j,l}^{(i)} & 0\le i<D,\\
64+M+(i-D) & i\ge D .
\end{cases}
$$

The outer cases are equal in both blocks and cancel. Every real window-column pair appears precisely once, at $a=i+j$. As $j$ increases, $i$ decreases by one, so all exponents strictly decrease, independently of the choices within the windows. The smallest possible exponent is 1 and the largest at most $M+126$. This is the ordering checked in `next_slot`. Thus the difference of the middle terms summed over the block pairs is $2^{64}Qx\bmod 2^{M+64}$.

[Weave.lean](Weave.lean) proves the ordering and the sum identity together. Its indices begin at zero. For all but at most a fraction $2^{-57}$ of binary inputs, it gives two arrays $u,v$ with the stated dimensions and an integer $c$ satisfying

$$
2^{64}Qx=\sum_{a,l}\sum_{j=1}^{64}3^j(2^{u_{a,l,j}}-2^{v_{a,l,j}})+2^{M+64}c.
$$

[Project.lean](Project.lean) then proves that at most a fraction $2^{-56}$ of classes modulo any odd $P\le2^M$ lack a representative $2^{64}x$ with such arrays and $0\le x<2^M$. This uses the complete periods of length $P$ inside the input range. It does not yet supply the leading exponents or repair the carry.

### 2.2 Completion and carry

Choose $b_0$ independently in each block in $(M+128,M+128+L]$ to make $\tau$ integral. Its required power of 2 is a unit modulo $Q$ and 2 generates the units with period $L$, by $\nu_3(4^{3^r}-1)=r+1$. These leading terms vanish modulo $2^{M+64}$. Since the constant terms cancel, taking the differences of integral translations in the reverse order and cancelling the odd $Q$ gives the integer

$$
2^{64}x+2^{M+64}c .
$$

Each $H$ is smaller than $2^{M+L+256}$ by bounding the 66 terms separately. Hence $2^{M+64}|c|\le(k+2)2^{M+L+256}$, so $|c|<2^h$.

To repair the carry, for $0\le j\le M+64+h$ take common exponents $b_i=j+70-i$ for $1\le i\le62$ and the last two exponents $(j+7,j+4)$ versus $(j+3,j+1)$. The difference of the two numerators up to sign is

$$
3^{63}2^j(2^7+3\cdot2^4-2^3-3\cdot2)=Q\,2^{j+1}.
$$

So the same leading exponent in $(j+70,j+70+L]$ completes both blocks. Both signs of $2^{j+1}$ belong to $T-T$. Use the bits of $|c|$ starting at $j=M+63$ and pad with zero differences to use exactly $h$ pairs.

We have encoded $2^{64}x\bmod P$. Every residue has at least $\lfloor2^M/P\rfloor\ge 2^M/(2P)$ such representatives, since $P$ is odd. All representatives of every missing residue must have failed. Thus the missing fraction is at most $2D\cdot32769/t<2^{-53}$, proving (1).

## 3. From near coverage to every unit

Write $\delta=1/100$, $\alpha=16/3$ and $d(A)=\log(P/|A|)$, $f(A)=\max(0,d(A)-\delta)$ for a nonempty subset of a fiber of size $P$. The Plünnecke–Ruzsa inequality used in [Banthia's growth lemma](https://github.com/anotb/collatz-density-local/blob/0f1a66dc3d2ceb5f80d608447a8b6fc637759502/Level/Route/Growth.lean) gives

$$
e^{-\delta}P\le |kT-kT|\le |A|\big(|A+T|/|A|\big)^{2k}.
$$

Taking logs, subtracting $\delta$ from both deficits and taking positive parts yields

$$
f(A\pm T)\le(1-1/(2k))f(A)
\le\left(\frac{n}{n+66}\right)^\alpha f(A).
$$

Here the same argument applies to $-T$. The last inequality uses $2k\cdot66\alpha=704k\le n$ and $(1+u)^{-\alpha}\ge1-\alpha u$. The shift by $\delta$ is made once, so it does not accumulate.

[Growth.lean](Growth.lean) proves this weighted inequality for both signs assuming (1). Its general form needs only $100P\le101|kT-kT|$, since $\log(101/100)\le\delta$.

Let $q_B=3984360917365285336676777750216164893$ be Banthia's Row B precision and $q=q_B+1$. Fix any target unit modulo $3^q$. For $n=q+66i$ call a unit good if it reaches that target by $i$ successive inverse blocks with totals $4(n-66),4(n-132),\ldots,4q$ and unit endpoints. All other units are bad. Write $G_n(y),B_n(y)$ for the coordinates of good and bad classes in digit $y$ at that precision.

For either pair of unit digits $y,y'$, we have

$$
\begin{aligned}
f(G_{n+66}(y')) &\le (n/(n+66))^\alpha f(G_n(y)),\\
f(B_n(y)) &\le (n/(n+66))^\alpha f(B_{n+66}(y')).
\end{aligned}
$$

Each inequality holds when the set on its right is nonempty and then the left set is nonempty. For the first, partition the higher precision digit by $z\bmod Q$. In each part the good inputs include the inverse image of $G_n(y)-T$ under multiplication by the unit $2^{4n}$. Apply the growth estimate and average the lower bounds on good fractions. For the second, take a part with at least the average bad fraction. Its bad inputs multiplied by $2^{4n}$ and added to $T$ give a subset of $B_n(y)$. Apply the same estimate. In these comparisons $f$ is always computed with the relevant ambient size.

Put $R=q+66\cdot3\cdot2^{138}$ and $U=q+66\cdot2^{175}$. We have

$$
2^{121}\le q\le2^{122},\quad (3/2)2^{145}\le R\le2^{146},
\quad 2^{181}\le U\le2^{182}.
$$

Starting with the one target class, iterate the first inequality up to $R$. In both digits the ordinary deficit of the good set is at most

$$
\delta+(\log3)\,q^{1+\alpha}/R^\alpha\le\delta+(\log3)/4<\log2.
$$

Indeed the cube of the ratio is at most $2^{19\cdot122-16\cdot145}(2/3)^{16}\le2^{-6}$. If any bad class existed at $U$, iterating the second inequality back to $R$ would give an ordinary bad deficit in each digit of at most

$$
\delta+(\log3)\,R^\alpha/U^{\alpha-1}\le\delta+(\log3)/4<\log2,
$$

since $16\cdot146-13\cdot181\le-6$. This would put more than half of a fiber in each of two disjoint sets. Consequently every unit class at $U$ is good. In particular we may start at 1. Each block consumes 66 ternary digits, so the route on residues lifts to a valid route on positive odd integers.

## 4. Application of the published counting theorem

For any class $d\bmod3^{q_B}$, route from 1 to the unit $(3d+1)/2\bmod3^q$ using $I=2^{175}$ blocks. If $v$ is the resulting integer, one further inverse step gives $s=(2v-1)/3\equiv d\bmod3^{q_B}$. The extra digit ensures this congruence.

For each inverse step $x\mapsto x'$ of valuation $e$, $2^{e-2}x\le x'<2^ex$. Thus each block grows by at least $2^{4q-132}>2^{100000}$ and by at most $2^{4U}$. Hence

$$
2^{100000 I}\le v\le 2^{4I(q+66I)},\qquad
4I(q+66I)\le H=268\cdot2^{350}.
$$

Since $v/2\le s<v$, this gives $2^{66176}<s<2^H$ and $s$ reaches 1 in $66I+1\le R_0=2^{182}$ Syracuse steps. This proves the mathematical input `FormAq` for these parameters, as in the seed conversion in [Finish.lean](https://github.com/anotb/collatz-density-local/blob/0f1a66dc3d2ceb5f80d608447a8b6fc637759502/Level/Route/Finish.lean).

Use `Sched.band_density_of_formAq` in [Window.lean](https://github.com/anotb/collatz-density-local/blob/0f1a66dc3d2ceb5f80d608447a8b6fc637759502/Level/Advance/Window.lean) with Row B, $c=2^{352}$ and $e=360$. The upstream development supplies Row B goodness and the estimate $a_R(1)\le2^{352}+1=c+1$. The remaining inequalities are

$$
10^8(3R_0+2)\le c,\qquad 5+c+H\le2^{360},\qquad 212+3H\le2^{360}.
$$

They give the stated count with the original interval and both time bounds. This step uses the general counting theorem as a mathematical input. Banthia's specialized 62-step theorem by itself does not imply the claim.

## Checks and open review

See [verification instructions](Verification.md) for the full Lean proof. The original supplementary checks below use only Std and Python 3.

```sh
lean +leanprover/lean4:v4.19.0 Diagonal.lean
python diagonal.py
```

* [Diagonal.lean](Diagonal.lean) checks the alphabet, slot ordering, carry identity, concentration arithmetic, growth margins and seed and counting budgets. It imports only Std.
* [diagonal.py](diagonal.py) checks every one of 65,536 targets in a four-step model with complete integer translations and carry repair. At 66 steps it tests eight reduced-width examples, checking the low-bit congruences and 6,094 distinct completions modulo $3^{67}$.
* [Window.lean](Window.lean) proves the single-window estimate with exact list lengths for all $t\ge64$. Its axiom check reports only `propext`, `Classical.choice` and `Quot.sound`.
* [Pack.lean](Pack.lean), [Weave.lean](Weave.lean) and [Project.lean](Project.lean) give the count for ordered arrays through reduction modulo $P$. [Growth.lean](Growth.lean) proves the one-step growth implication.
* [Repair360](Repair360.lean), [Rows360](Rows360.lean) and [Cover360](Cover360.lean) complete the arrays and correct the carry. [Iterate360](Iterate360.lean) and [Bridge360](Bridge360.lean) transfer growth to actual paths. [Density360](Density360.lean) applies the counting theorem to the resulting seed.

This note adapts notation and parts of the proof structure from Rahil Banthia's [*Additive routing in the Collatz inverse tree*](https://github.com/anotb/collatz-density/tree/3b571f66439592ad18f09e9ebcc9cbd110e895d0), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The changes are the near-cover argument, signed coefficient expansion, diagonal assignment and parameters. No endorsement is implied.
