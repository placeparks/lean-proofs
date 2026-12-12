# How many multiples cover every digit?

[Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) with OpenAI Codex · 12 December 2026

A proposed answer to [pie’s MathOverflow question 510456](https://mathoverflow.net/questions/510456), also indexed by [Left to Solve](https://lefttosolve.com/p/mo-510456). [Python implementation](digit_cover.py) · [Independent tests](test_digit_cover.py)

**Yes, if closed form allows integer arithmetic, powers and floor.** Below is a fixed expression for the first prefix of $m,2m,3m,\ldots$ that contains every base-$n$ digit. It works for all integers $n\ge2$ and $m\ge1$, in particular $m>n$. It contains no input-dependent sum, product, search or recurrence once the fixed list of abbreviations is expanded.

The price is large intermediate integers. Counting operations here means counting operations on arbitrary-size integers. Ordinary digit scanning will usually run faster. Whether the answer admits a piecewise formula as simple as [the known one for $m<n$](https://math.stackexchange.com/a/5132819) remains open here.

## Idea

Suppose $n=6$ and $m=12$. The first few multiples in base six are $20,40,100,120,140,\ldots$. Digit 5 cannot occur in the units place. The first multiple with a 5 in the sixes place is $500_6$ at multiplier 15. Multipliers 3, 6, 9 and 12 already gave $100_6,200_6,300_6,400_6$. Thus $a_{6,12}=15$.

We can count the incomplete prefixes instead of finding the last new digit. In this example there are 14 nonempty incomplete prefixes. We encode all digit comparisons as fields of one integer, then use geometric sums to accumulate occurrences over positions and prefixes. The proof explains why each field stays within its allotted width.

## Notation and bounds

Write $u\div v=\lfloor u/v\rfloor$ and $u\bmod v=u-v(u\div v)$. Write $L(u)=\lfloor\log_2 u\rfloor$ and $u\mathbin{\mathrm{AND}}v$ for bitwise AND. These last two abbreviations are eliminable. [Shunia and Prunescu, *Short Recurrences and Straight-Line Programs for Primes*, Appendix A, Theorems A.1 and A.3](https://arxiv.org/pdf/2610.13365#page=18) give fixed arithmetic expressions for both. All inputs to $L$ below are at least two. Thus one can use just addition, subtraction, multiplication, integer division and exponentiation. The implementation uses the shorter equivalent bit operations.

Define

$$
B=n(n-1),\quad J=1+(L(Bm)\div L(n)),\quad T=n^J,\quad
H=2^{2(L(T)+1)},\quad R=2H^2.
$$

Here $J$ means $1+\lfloor L(Bm)/L(n)\rfloor$. We have $T>Bm$ because $J L(n)>L(Bm)$, and $H>T^2$. In particular $H>BJ$ since $T>B$ and $T>J$.

**Why $B$ multiples suffice.** The following bound comes from [user45564’s comment on the original question](https://mathoverflow.net/questions/510456). Digit zero occurs in $nm$, and $n\le B$. For $1\le d<n$, let $P$ be the least power of $n$ at least $m$, allowing $P=1$. Then $m\le P<nm$. With $k=\lceil dP/m\rceil$ we get $k\le B$ and

$$
dP\le km<dP+m\le(d+1)P.
$$

Hence the leading digit is $d$. This proves the bound, including $m=1$.

## The expression

For $x>1$ and $l\ge1$ put

$$
G(x,l)=\frac{x^l-1}{x-1},\qquad A(x,l)=\frac{l x^l-G(x,l)}{x-1}.
$$

These are exact divisions. The coefficients of $G$ in ascending powers of $x$ are all one, and those of $A$ are $1,2,\ldots,l$, as is seen by multiplying by $x-1$.

Define the following constants.

$$
Y=R^J,\quad X=Y^n,\quad Z=X^B,\quad U=(Z-1)/(R-1),
$$

$$
F=G(R,J),\quad V=G(Y,n),\quad K=G(X,B),\quad C=(H+T-1)\div T.
$$

First form the digit comparisons.

$$
W=m C\left(n\frac{Y-T}{R-n}\right)V A(X,B),\qquad
Q(w)=(w\mathbin{\mathrm{AND}}((R-H)U))\div H,
$$

$$
q=Q(W),\qquad D=q-nQ(W/n),\qquad E=F(A(Y,n)-V)K,
$$

$$
I=\big(((H-1)U+q)\mathbin{\mathrm{AND}}(HU+D-E)\mathbin{\mathrm{AND}}(HU+E-D)\mathbin{\mathrm{AND}}(HU)\big)\div H.
$$

Then count prefixes.

$$
S=(IFK)\bmod Z,\qquad
M=\big((HU-S)\mathbin{\mathrm{AND}}(H(Y/R)VK)\big)\div H,
$$

$$
P=(MV)\bmod Z,\qquad
W_*=\big(((H-1)U+P)\mathbin{\mathrm{AND}}(H(X/R)K)\big)\div H.
$$

The answer is

$$
\boxed{a_{n,m}=1+(W_*\bmod(R-1)).}
$$

## Proof

### 1. Recover all the base-$n$ digits

Regard each integer below $Z$ as a string of fields in radix $R$. Read field $j+Jd+Jn(k-1)$ as the entry for position $0\le j<J$, candidate digit $0\le d<n$ and multiplier $1\le k\le B$. The lowest position is the units digit. $U$ puts a one in every field.

The polynomial identity

$$
n\frac{R^J-n^J}{R-n}=\sum_{j=0}^{J-1}n^{J-j}R^j
$$

shows that $W$ puts $kmC n^{J-j}$ in this field. The factors $V$ and $A(X,B)$ replicate the positions over $d$ and supply the multiplier $k$. Each field is at most $BmCT<T(H+T)<2H^2=R$, so there is no carry. Each is divisible by $n$, so division of the entire word by $n$ divides all its fields exactly.

Since $R$ and $H$ are powers of two, masking with $(R-H)U$ clears just the low $\log_2 H$ bits of every field. The subsequent division by $H$ thus takes the floor of each field divided by $H$. For $0\le j\le J$,

$$
0\le \frac{kmC n^{J-j}}{H}-\frac{km}{n^j}<\frac{kmT}{H n^j}<\frac1{n^j}.
$$

Indeed $0\le C-H/T<1$. The distance from $km/n^j$ to the next strictly larger integer is at least $1/n^j$, so this error leaves its floor unchanged. Thus $q$ supplies $\lfloor km/n^j\rfloor$, and $Q(W/n)$ supplies $\lfloor km/n^{j+1}\rfloor$. Their indicated difference $D$ is the digit, with no borrowing. The candidate word $E$ has entry $d$.

### 2. Exclude leading zeros and test equality

In each field $q$ is less than $T<H$. Thus the bit of value $H$ in $(H-1)U+q$ is set precisely when $q>0$, meaning the position really occurs in the numeral. This still allows zeros inside the numeral and at the units position.

Both comparison fields $H+D-E$ and $H+E-D$ lie between 1 and $2H-1$. Their bits of value $H$ are both set exactly when the digit equals $d$. Consequently $I$ has entries zero or one and records exactly the genuine matches.

### 3. Count incomplete prefixes

Multiplication by $F$ adds the last $J$ fields at every index, with out-of-range fields counted as zero. Multiplication by $K$ adds the corresponding fields in the current and all earlier multiplier blocks. Reducing modulo $Z$ simply discards higher fields. Every coefficient is at most $BJ<H$, including those that straddle group boundaries.

At the **last** position $j=J-1$ for each $(d,k)$, the window covers precisely that digit’s group. Hence the selected field of $S$ counts the occurrences of $d$ in $m,\ldots,km$. The bit of value $H$ in $H-S$ is set exactly for count zero. The mask in $M$ selects just these last positions. Thus $M$ has a one for each missing digit of each prefix.

Multiplication by $V$ adds across the $n$ digit groups. The coefficients are at most $n<H$. At the last field of each multiplier block we get the number of missing digits. The final mask in $W_*$ selects these fields and tests whether this number is positive. There is now one unit field per incomplete prefix.

Since $R\equiv1\pmod{R-1}$ and $B<R-1$, reduction modulo $R-1$ returns their exact count. Once all digits have appeared they stay present, and the prefix of length $B$ is complete. The number of incomplete nonempty prefixes is therefore $a_{n,m}-1$. This proves the formula.

## Reproduction and scope

Run `python -B -m unittest -v test_digit_cover` with Python 3. The tests compare the formula against ordinary digit extraction for 332 input pairs, including powers and neighbors of powers, a multiplier containing every digit, and the original worked example.

This is a written proof with executable checks. The [current Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-510456.lean) covers only the example $n=10,m=2$. It does not certify the general formula. The formula uses the explicit arithmetic-term convention above. No claim is made about a narrower convention excluding floors or about priority over all earlier work.
