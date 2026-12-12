// Compile from the repository root with Typst 0.15.
// typst compile ResearchNotes.typ output/pdf/ResearchNotes.pdf
#set document(title: "Odd runs, digit maps and prime signatures", author: "Hannan Shoukat", date: datetime(year: 2026, month: 12, day: 12, hour: 0, minute: 0, second: 0))
#let orcid = "https://orcid.org/0009-0007-8885-691X"
#let repo = "https://github.com/placeparks/lean-proofs/"
#let base = repo+"blob/f6435f0ab521842e12b080e14d0aa1ac801476cf/"
#let doc(path, body) = link(base+path,body)
#let rst(num) = link("https://rstation.ai/problems/collatz/papers/"+str(num))[paper #num]
#let license = "https://creativecommons.org/licenses/by/4.0/"
#let ink = rgb("#172A3C")
#let mark = rgb("#00675D")
#let fog = rgb("#EDF4F2")
#let muted = rgb("#496071")
#let hair = 0.5pt + rgb("#B7C9C8")
#let tag(body) = text(font: "Libertinus Serif", size: 9pt, weight: "bold", fill: mark, tracking: 0.6pt, body)
#set page(paper: "a4", margin: (left: 23mm, right: 23mm, top: 24mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #text(size: 9pt, fill: muted)[HANNAN SHOUKAT #h(1fr) ODD RUNS, DIGIT MAPS AND PRIME SIGNATURES]
    #v(-4pt)#line(length: 100%, stroke: hair)
  ],
  footer: context [
    #line(length: 100%, stroke: hair)
    #v(-3pt)#text(size: 9pt, fill: muted)[Unrefereed   /   12 December 2026   /   #link(license)[CC BY 4.0 for the prose] #h(1fr) #counter(page).display("1") #h(1mm) of #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 12pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.62em, spacing: 0.82em)
#show heading.where(level:1): set text(size: 18pt, fill: ink)
#show heading.where(level:2): set text(size: 13pt, fill: mark)
#show link: set text(fill: mark)
#show math.equation.where(block:true): set block(above: 0.64em, below: 0.64em)
#let result(body) = block(width: 100%, inset: (x: 11pt, y: 9pt), fill: fog, stroke: (left: 2pt+mark), body)
#let th(s) = text(fill: mark, weight: "bold", s)
#tag[NUMBER THEORY   /   SIX RESEARCH NOTES   #h(1fr) VERSION 1]
#v(8pt)
#align(left)[#text(size:26pt,weight:"bold")[Odd runs, digit maps \ and prime signatures]]
#v(1pt)
#text(size:13pt, weight:"bold")[Hannan Shoukat] #h(8pt) #link(orcid)[#text(size:10pt)[ORCID 0009-0007-8885-691X]]
#v(1pt)
#text(size:10pt, fill:muted)[12 December 2026   /   with OpenAI Codex assistance   /   unrefereed]

#v(5pt)
*Overview.* How much can a short arithmetic description tell us about a long sequence? A single valuation determines the first run of odd Collatz inputs. A bounded number of ternary digits can guide a path backwards. Elsewhere, a digit can certify that a list of multiples is complete, and a missing residue can rule out an arithmetic progression. These six notes bring together examples, proof outlines and links to the full arguments.

#table(columns:(24mm, 1fr, 15mm),align:(left,left,right),inset:5pt,stroke:none,fill:(_,row)=>if row==0 {fog},
[*Topics*],[*Question*],[*Page*],
[§§1-2], [#link(<rise>)[How far does a start rise before a smaller orbit joins it?]], [1-2],
[§3], [#link(<profile>)[Can the odd steps follow a prescribed schedule?]], [3],
[§§4-5], [#link(<digits>)[How do digit coverage and digit products behave?]], [4],
[§6], [#link(<signature>)[Which composite numbers can start long progressions?]], [5],
table.hline(stroke:hair))

= 1. Counting the first odd inputs <rise>
Use the shortcut Collatz map $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$. The initial run counts the starting value itself. At every odd input,
$ 2(T(x)+1)=3(x+1). $
Since 3 is odd, each step of the run removes exactly one factor of 2 from the current value plus one. The first $r$ inputs are odd precisely when $2^r$ divides $x+1$. In particular, an odd input has a larger odd successor exactly when it is 3 modulo 4.

#result[
#th[Example.] From 7 the path begins $7 -> 11 -> 17 -> 26$. There are exactly three odd inputs because $7+1=2^3$. None of the starts 1 through 6 ever visits any of these four values. Yet $26 -> 13 -> 20 -> 10 -> 5$ gives a meeting later.
]

The #doc("Collatz.lean")[Lean proof] formalizes the known criterion in #link("https://lefttosolve.com/p/oeis-a004767")[A004767] and its extension to every run length. Neither result decides the Collatz conjecture.

*About this digest.* Hannan Shoukat directed the project. OpenAI Codex developed the arguments and code for these notes, ran checks and drafted this synthesis. No priority claim is made. Links point to a #link(repo+"tree/f6435f0ab521842e12b080e14d0aa1ac801476cf")[fixed repository snapshot]. The prose is licensed under #link(license)[CC BY 4.0]. This license does not extend to linked code or third-party material.
#pagebreak()
= 2. Can a smaller orbit join the initial rise?
For a start $x$, let $K=nu_2 (x+1)$, the exponent of 2 dividing $x+1$. A *smaller visitor* at a target $y$ means a positive integer $s<x$ with $T^t (s)=y$ for some $t>=0$. Its time $t$ is unrestricted. A visit anywhere along the first $K$ steps extends to a visit at the endpoint
$ Y_K (x)=T^K (x)=(3/2)^K (x+1)-1. $
Universal convergence is equivalent to every $x>1$ eventually meeting a smaller orbit. One direction follows by meeting at 1. For the converse, use strong induction on $x$. If a smaller orbit reaches 1 before the meeting, it stays in the cycle through 1, so the common path still reaches 1. Requiring the meeting by the endpoint $Y_K (x)$ is a stronger condition.

== How often is there no visitor?
Call an integer a unit if 3 does not divide it. Choose a unit uniformly in $[X,2X)$. The #doc("Climb/README.md")[full note] gives the following strict enclosures for limiting proportions as $X$ grows.

#table(columns:(1fr, 34mm, 34mm), align:(left,center,center),inset:6pt,stroke:none,fill:(_,r)=>if r==0 {fog},
[*No smaller visitor*],[*Lower bound*],[*Upper bound*],
[At $x$ itself, without a parity restriction], [29.442%], [29.955%],
[Through $Y_K (x)$, given the exact run length $K$ below], [28.318%], [29.158%],table.hline(stroke:hair))

The second row requires $K -> infinity$ with $K <= (log_2 X)/20$. Under the same condition the note obtains the same limit for prime starts. The visitor can still be any smaller positive integer. The result leaves later meetings open.

== The finite search and its tail
Use the inverse moves $E(y)=2y$ and $F(y)=(2y-1)/3$, the latter legal when $y equiv 2$ modulo 3. A word of length $t$ containing $r$ odd inverses has gain $g=3^r/2^t$. On a uniformly random 3-adic root, legality has probability $3^(-r)$ because each odd inverse fixes one more ternary digit.

For $d>=1$, take the words crossing $g>d$ for the first time. No selected word extends another. Assign independent probabilities $1/4$ and $3/4$ to $E$ and $F$. The word probability is $3^(-r)g^2$, so the sum of legal masses of the selected words is at most $1/d^2$. This controls the part left after finite enumeration. The proof separately bounds the error in transferring slope tests to positive integers, including visitors arriving arbitrarily late.

*Checks and context.* The #doc("Climb/cover.py")[first calculation] and #doc("Climb/recheck.py")[second implementation] enclose the 3-adic probabilities using integer arithmetic. #doc("Climb/Merge.lean")[Lean] checks the unrestricted equivalence and that a smaller visitor at $Y_K (x)$ takes more than $K$ steps. The limiting results rely on the written proof. The note builds on #rst(100), #rst(177) and #rst(209) at rStation and cites #link("https://arxiv.org/abs/2108.10878")[Thorner and Zaman] for the prime estimate.
#pagebreak()
= 3. Prescribing the odd steps of a path <profile>
Count an odd step whenever its *input* is odd. Fix $n>=0$ and choose a target rate $a_i$ between $1/3$ and $17/35$ for each of the first $n$ steps. The rates may change at every position.

#result[
#th[Prescribed profiles.] There are at least $2^floor(n/7452)$ distinct positive starts $x$ with $T^n (x)=80$ and first arrival at 1 at time $n+8$. For every consecutive interval $I$ of positions from 1 to $n$, each start satisfies
$ abs("count"{ i in I : T^(i-1) (x) " is odd" } - sum_(i in I) a_i) < 24. $
]

The fixed ending is $80 -> 40 -> 20 -> 10 -> 5 -> 8 -> 4 -> 2 -> 1$. To construct the first part, work backwards from 80 with the desired rates reversed. If $u_j$ is the odd count in the first $j$ inverse moves, track the cumulative discrepancy
$ S_j=u_j - sum_(i=1)^j a_(n+1-i). $
Keeping $-22<S_j<=2$ makes any difference of two discrepancies smaller than 24 in absolute value. Reversing the order preserves consecutive intervals.

== How many ternary digits guide the construction?
Work backwards from any positive integer prime to 3, staying prime to 3. A deterministic rule sees the current residue modulo $3^k$ and may retain its entire history. A target rate $r$ requires at least $r L-C$ odd moves in the first $L$ steps for every root and length, with a uniform constant $C$. The #doc("SlowCollatz/README.md")[note] obtains the following sharp widths for this model.

#table(columns:(1fr, 24mm, 39mm, 45mm), align:center,inset:6pt,stroke:none,fill:(_,r)=>if r==0 {fog},
[*Target* $r$],[*Least* $k$],[*Guarantee at* $k$],[*Ceiling at* $k-1$],
[$14/29$],[18],[$29/60$],[$895/1856$],
[$17/35$],[19],[$341/700$],[$11559/23800$],table.hline(stroke:hair))

Both bounds allow an additive constant in the count. The adverse roots may depend on the length. An odd inverse exposes one new ternary digit. An integer potential on the observed residues bounds the count after each possible lift. Summing these inequalities cancels intermediate potentials. The construction uses a 19-digit rule when the discrepancy is negative, doublings to reduce a surplus and occasional free choices to produce distinct starts.

*Example.* #doc("SlowCollatz/check_example.py")[Eight checked paths] first reach 1 at step 22,364. On the three consecutive segments of 7,452 steps before the ending, the targets are $17/35$, $1/3$ and $17/35$. The maximum error over all intervals of all eight paths is $777/105=7.4$.

*Scope.* #link("https://arxiv.org/abs/math/0103054")[Applegate and Lagarias] provide the $14/29$ benchmark. The #doc("SlowCollatz/certify.py")[array checker] and #doc("SlowCollatz/results.txt")[results] support the finite inequalities. #doc("SlowCollatz/Bounds.lean")[Lean] checks inverse arithmetic and telescoping. The full profile and observation arguments are written proofs.
#pagebreak()
= 4. When have all digits appeared? <digits>
Write $m,2m,3m,dots$ in base $n>=2$ for a positive integer $m$. Let $a_(n,m)$ be the length of the shortest prefix containing every digit. Leading zeros do not count.

#result[
#th[Base six.] The multiples of 12 begin $20,40,100,120,140,dots$ in base six. The units digit is always zero. The sixes digit cycles through 2, 4 and 0. The first leading 5 occurs at $500_6$ for multiplier 15. The prefixes already contain the other five digits, so $a_(6,12)=15$.
]

*Why the search is finite.* The bound $B=n(n-1)$ follows from user45564’s observation on #link("https://mathoverflow.net/questions/510456")[pie’s MathOverflow question 510456]. Zero appears in $n m$. For $1<=d<n$, let $P$ be the least power of $n$ at least $m$, including 1. Since $m<=P<n m$, the multiplier $k=ceil(d P/m)$ is at most $B$ and
$ d P <= k m < d P+m <= (d+1)P. $
Thus the leading digit is $d$. Once a prefix is complete every longer one is complete, so the answer is one plus the number of incomplete nonempty prefixes up to $B$.

The #doc("DigitCover.md")[full expression] packs position, digit and multiplier comparisons into large integers. Wide fields prevent carries between entries. Geometric sums accumulate the missing digits across prefixes. The expression uses a fixed number of arithmetic operations when powers and floor division are allowed. Intermediate integers can be huge. The argument uses arithmetic encodings from #link("https://arxiv.org/abs/2610.13365")[Shunia and Prunescu, Appendix A]. #doc("test_digit_cover.py")[Tests] compare the #doc("digit_cover.py")[formula] to direct digit extraction on 332 pairs. The general proof is written.

= 5. A ten-step digit-cube example
For a positive integer $x$, let $F(x)$ be the cube of the product of its nonzero decimal digits. #link("https://oeis.org/A351876")[A351876] asks whether a first hit of 1 within 30 steps must occur by step 10. #doc("DigitCubes.lean")[Lean] checks that 55 first hits at exactly step 10.
$ 55 -> 15625 -> 27000000 -> 2744 -> 11239424 -> 5159780352 \
-> 54010152000000000 -> 8000000 -> 512 -> 1000 -> 1. $

Strip trailing zeros after each step to analyze the next transition. This preserves $F$. The normalized cube has a root with prime factors among 2, 3, 5 and 7, with 2 and 5 never both present. Following #link("https://lefttosolve.com/p/oeis-a351876")[baenregod’s reduction], a #doc("digit_cubes.py")[Python check] enumerates the 599,536 possible normalized cubes below $10^200$. A set of 14 values containing 1 is closed under predecessors in this range. Each of the 14 reaches literal 1 within nine steps.

Working backwards from a hit, a first hit after step 10 must therefore pass through an intermediate value with at least 201 digits after stripping zeros. This is a restriction on intermediate values. The original question remains open here.
#pagebreak()
= 6. Long progressions with one prime signature <signature>
The *prime signature* of an integer is the multiset of exponents in its prime factorization. For example, 12 and 18 have the same signature, the exponents 1 and 2. Write $P(n)$ for the least prime at least $n$. #link("https://oeis.org/A113459")[Wasserman’s conjecture, A113459] asks whether the smallest start of an $n$-term arithmetic progression of positive integers with one signature equals $P(n)$ for every $n>1$.

#result[
#th[Restriction.] Suppose $s$ is composite and $d>0$. If all $s+i d$ with $0<=i<n$ have the same prime signature and $2n>s$, then
$ s=p q quad "for primes" quad p<q, quad n<=p^2-p. $
]

*Proof outline.* A later term cannot be a proper multiple of $s$ because that would increase the total number of prime factors counted with multiplicity. At index $s/gcd(s,d)$ a multiple would occur. Hence $n<=s/gcd(s,d)$, forcing $gcd(s,d)=1$.

Let $p$ be the least prime dividing $s$ and $E$ the largest exponent in its signature. If $s=p^E$, then $n>p$ and the term at index $p$ has exact $p$-adic valuation one, a contradiction. In the remaining cases the index solving $s+i d equiv 0$ modulo $p^(E+1)$ in $[0,p^(E+1))$ is divisible by $p$ and cannot be part of the progression. Thus
$ n<=p^(E+1)-p, quad s<2p^(E+1). $
Remove a prime power $r^E$ from $s$. The quotient lies strictly between 1 and $2p$, and every prime dividing it is at least $p$. It must be a single prime distinct from $r$. The signature therefore consists of 1 and $E$.

If $E>=3$, then $n>p^3$. The first $p^3$ terms cover all residues modulo $p^3$, including a term with valuation two, which is impossible. If $E=2$ and $p=2$, we have $s>=12$ and $n<=6$, a contradiction. For odd $p$ and $E=2$, we have $n>p^2$. Divide the terms at indices $p t$, $0<=t<p$, by $p$. The quotients cover all residues modulo $p$. Each nonzero residue must come from a prime square, but only $(p-1)/2$ nonzero residues are squares. This leaves $E=1$ and proves the restriction.

== Conditional consequence
Let $p^+$ be the next prime after $p$. The #doc("PrimeSignature.md")[full note] shows that under Dickson’s conjecture on linear forms, Wasserman’s conjecture is equivalent to every interval $[p^2-p,p p^+]$ containing a prime. To see why these intervals matter, any start $s<P(n)$ would satisfy $n<=s<P(n)<2n$ by the proper-multiple argument and Bertrand’s postulate. Hence the restriction would apply, with $n<=p^2-p$ and $p p^+<=s$. The interval would lie inside $[n,s]$, which contains no prime. The full conjecture remains open here.

*Credit and checks.* The argument builds on #link("https://lefttosolve.com/p/oeis-a113459/agent.txt")[thejaytang’s observations] about multiples and valuations. #doc("PrimeSignature.lean")[Lean] checks selected arithmetic lemmas. #doc("prime_signature.py")[Python] checks local admissibility for 52 small prime pairs. The conditional converse uses Dickson’s conjecture.
