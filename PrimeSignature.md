# Long progressions with a fixed prime signature

[Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) with OpenAI Codex · 12 December 2026

A partial result on [Wasserman’s conjecture, OEIS A113459](https://oeis.org/A113459). The proof is mathematical prose. The last section assumes Dickson’s conjecture. We make no claim of priority.

The **signature** of a positive integer is the multiset of exponents in its prime factorization. Write $P(n)$ for the least prime at least $n$. Wasserman asked whether the smallest start of an $n$-term arithmetic progression of positive integers with one signature equals $P(n)$ for every $n>1$.

## A restriction on every long progression

**Theorem.** Suppose $s$ is composite, $d>0$, and all $s+id$ for $0\le i<n$ have the same signature. If $2n>s$, then

$$s=pq,\qquad p<q\text{ prime},\qquad n\le p^2-p.$$

This is a statement about all such progressions, independent of any conjecture about prime gaps.

**Proof.** We build on the proper-multiple and valuation observations recorded by @thejaytang on 30 November 2026 in [the Left to Solve notes for A113459](https://lefttosolve.com/p/oeis-a113459/agent.txt). No later term can be a proper multiple of $s$, since that would increase the sum of the exponents. At index $s/\gcd(s,d)$ we would have such a multiple. Thus $n\le s/\gcd(s,d)$, so $\gcd(s,d)=1$.

Let $p$ be the smallest prime factor of $s$ and $E$ its largest exponent. If $s=p^E$ with $E\ge2$, then $n>s/2\ge p$. The term at index $p$ has exact $p$-adic valuation one, impossible for signature $\{E\}$. Hence $s$ has at least two distinct prime factors.

The congruence $s+id\equiv0\pmod{p^{E+1}}$ has a unique solution in $0\le i<p^{E+1}$. This index is divisible by $p$, so

$$n\le i\le p^{E+1}-p,\qquad s<2p^{E+1}.$$

Choose a prime $r$ occurring to exponent $E$. Then $1<s/r^E<2p$. Every prime factor of this quotient is at least $p$, and $p^2\ge2p$. Thus the quotient is a single prime different from $r$. The signature is exactly $\{1,E\}$.

If $E\ge3$, then $s\ge p^{E+1}$ and $n>s/2\ge p^3$. The first $p^3$ terms cover every residue modulo $p^3$, including $p^2$. That term has valuation two, impossible.

Suppose $E=2$. For $p=2$ we have $s\ge12$ and $n\le6$, a contradiction. For odd $p$, $n>s/2\ge p^3/2>p^2$. Consider the terms with indices $pt$ for $0\le t<p$. Dividing them by $p$ gives

$$s/p+td.$$

These cover every residue modulo $p$. Whenever the residue is nonzero, the original term has exactly one factor of $p$, so its quotient must be a prime square. Yet the nonzero squares occupy only $(p-1)/2$ residues, since $x$ and $-x$ have the same square. This contradiction leaves only $E=1$, giving the theorem. ∎

## Consequences for A113459

A progression starting below $P(n)$ has $s\ge n$ by the proper-multiple argument. Thus $s$ is composite and $s<P(n)<2n$ by Bertrand’s postulate. The theorem applies. If $p^+$ denotes the next prime strictly after $p$, the interval

$$[p^2-p,\ p p^+]$$

must contain no prime, since it lies inside $[n,s]$. In particular, a proof that every such interval contains a prime would settle the lower bound. The upper bound requires a progression of $p$ primes starting at $p$ for every prime $p$ (take prefixes for intermediate lengths).

## Conditional converse

Assume [Dickson’s conjecture on linear forms](https://mathworld.wolfram.com/DicksonsConjecture.html). **Then Wasserman’s conjecture is equivalent to every interval above containing a prime.**

First, for prime $p$, the forms $p+it$ for $1\le i<p$ are admissible. Modulo any prime other than $p$ take $t=0$, and modulo $p$ take $t=1$. Dickson supplies the upper bound.

Conversely, let $p<q$ be any two primes and set $N=p^2-p$. We construct, conditionally, a length-$N$ progression starting at $pq$ with signature $\{1,1\}$. This shows the length bound in the theorem is sharp under Dickson whenever $2N>pq$.

For each $1\le i<N$, designate a divisor $b_i$ of $pq+id$. Use $p$ if $p\mid i$, and $q$ if $q\mid i$. These cases are disjoint since $i<pq$. For each remaining index choose a distinct fresh prime $b_i>\max(N,q)$.

Use the Chinese remainder theorem to impose the following conditions on $d$.

* $d\equiv q\pmod p$ and $d\equiv p\pmod q$.
* $d\equiv0$ modulo all other primes at most $N$.
* $d\equiv-pq/i\pmod{b_i}$ for each fresh prime, with division taken in the residue field.

Let $M$ be the product of these distinct moduli and $d=d_0+Mt$ with $0\le d_0<M$. The forms $L_i(t)=(pq+id)/b_i$ have positive integer slopes and integer constants. Their constant-to-slope ratios $(pq/i+d_0)/M$ are distinct. We check admissibility.

* Modulo $p$, a numerator with $p\nmid i$ is nonzero, and its divisor is invertible. For $i=pj$ the quotient is $q+jd\equiv q(1+j)$, nonzero because $1\le j\le p-2$. The same reasoning works modulo $q$, since $N\le q(q-1)$.
* At any other prime at most $N$, all numerators reduce to $pq$ and all divisors are invertible.
* At a fresh prime $b_i$, every other numerator is nonzero since the indices are distinct modulo $b_i$. The slope $iM/b_i$ of the remaining form is invertible there, so avoid its one root.
* At every remaining prime $\ell>N$, the slopes are invertible and at most $N-1$ residues are forbidden.

Dickson gives arbitrarily large $t$ making all quotients prime. Choose one large enough that each quotient exceeds its designated divisor. Every term is then a product of two distinct primes. If the interval for $p$ is prime-free, taking $q=p^+$ gives $pq<P(N)$ and contradicts Wasserman’s conjecture. ∎

The prime-interval assertion and the unconditional upper bound remain unresolved here.



## Verification scope

[PrimeSignature.lean](PrimeSignature.lean) uses Lean 4.19 and Std. It proves the residue hit for coprime steps, the length bound in the squarefree case, and the obstruction given a nonsquare residue when the sampled quotients are squares modulo $p$. It does not formalize the entire classification or the conditional converse.

[prime_signature.py](prime_signature.py) checks the construction for all 52 prime pairs with $p<20$, $p<q<32$. It also tests composite starts through 200 and positive differences through 500. None of those finite trials produced a run longer than half its start. The proofs above do not depend on this search.
