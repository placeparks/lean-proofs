// Compile from the repository root with Typst 0.15.
// typst compile Routing/Diagonal.typ output/pdf/Collatz-Diagonal.pdf
#set document(title: "An exponent of 360 for localized Collatz density", author: "Hannan Shoukat", date: datetime(year: 2026, month: 12, day: 12, hour: 0, minute: 0, second: 0))
#let orcid = "https://orcid.org/0009-0007-8885-691X"
#let repo = "https://github.com/placeparks/lean-proofs/"
#let base = repo + "blob/e4ac17f82f4a39cb4ee5618296c22fadfe971461/Routing/"
#let checked = repo + "blob/309627d58a47ebb898aa228a8f8cc8146973b37f/Routing/"
#let original = "https://github.com/anotb/collatz-density/blob/3b571f66439592ad18f09e9ebcc9cbd110e895d0/additive-routing/collatz-routing.tex"
#let upstream = "https://github.com/anotb/collatz-density-local/tree/0f1a66dc3d2ceb5f80d608447a8b6fc637759502"
#let source = "https://github.com/anotb/collatz-density-local/blob/0f1a66dc3d2ceb5f80d608447a8b6fc637759502/"
#let ink = rgb("#172A3C")
#let mark = rgb("#00675D")
#let fog = rgb("#EDF4F2")
#let muted = rgb("#496071")
#let hair = 0.5pt + rgb("#B7C9C8")
#let tag(body) = text(font: "Libertinus Serif", size: 9pt, weight: "bold", fill: mark, tracking: 0.6pt, body)
#set page(paper: "a4", margin: (left: 23mm, right: 23mm, top: 24mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #text(size: 9pt, fill: muted)[HANNAN SHOUKAT #h(1fr) LOCALIZED COLLATZ DENSITY   /   VERSION 2]
    #v(-4pt)#line(length: 100%, stroke: hair)
  ],
  footer: context [
    #line(length: 100%, stroke: hair)
    #v(-3pt)#text(size: 9pt, fill: muted)[Unrefereed preprint  /  12 December 2026  /  #link("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0] #h(1fr) #counter(page).display("1") #h(1mm) of #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 12pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.62em, spacing: 0.82em)
#show heading.where(level:1): set text(size: 18pt, fill: ink)
#show heading.where(level:2): set text(size: 13pt, fill: mark)
#show link: set text(fill: mark)
#show math.equation.where(block:true): set block(above: 0.64em, below: 0.64em)
#let result(body) = block(width: 100%, inset: (x: 11pt, y: 9pt), fill: fog, stroke: (left: 2pt+mark), body)
#let th(s) = text(fill: mark, weight: "bold", s)
#let module(s) = link(checked+s+".lean")[#s]
#tag[NUMBER THEORY   /   PREPRINT   #h(1fr) VERSION 2]
#v(8pt)
#align(left)[#text(size:26pt,weight:"bold")[An exponent of 360 for \ localized Collatz density]]
#v(1pt)
#text(size:13pt, weight:"bold")[Hannan Shoukat] #h(8pt) #link(orcid)[#text(size:10pt)[ORCID 0009-0007-8885-691X]]
#v(1pt)
#text(size:10pt, fill:muted)[12 December 2026   /   with OpenAI Codex assistance   /   unrefereed]

#v(5pt)
*Abstract.* We improve the explicit lower bound on the number of odd starts in $(N/5,N)$ that reach 1 within two simultaneous time limits. The argument adapts Rahil Banthia’s additive routing method. A signed expansion lets all 64 middle positions in an inverse block contribute to each binary window. A diagonal arrangement keeps the exponents in order. A growth estimate then converts a difference set that misses a small fraction of the residues into a route to every required target. The final count uses Banthia’s localized counting theorem.

#result[
#th[Theorem.] For every natural number $N$, at least
$ floor(N / 2^(2^360)) $
odd integers $s$ with $N/5 < s < N$ reach 1 within *both* $floor(10.42818 ln s)$ ordinary Collatz steps and $floor(3.47606 ln s)$ Syracuse steps.
]

An ordinary step halves even inputs and sends odd $x$ to $3x+1$. A Syracuse step sends odd $x$ to the odd part of $3x+1$. Both clocks start at the same integer $s$.

== What the exponent measures
Write the lower bound as $floor(N / 2^(2^e))$. Here $K$ is the least integer satisfying $e <= 2^K$. The interval and time limits stay fixed.

#table(columns:(1fr, 31mm, 46mm), align:(left,center,center), inset:6pt, stroke:none,
fill: (_,row) => if row==0 {fog},
[*Construction*], [*Exponent* $e$], [*Least integer* $K$],
[#link(original)[Banthia, additive routing]], [2560], [12],
[#link(repo+"tree/f2e0f06f64415e0030b8dc343d56d5fa4368db1f/Routing")[First version, almost-cover]], [870], [10],
[#th[Diagonal routing, this version]], [*360*], [*9*], table.hline(stroke:hair))
*Scope.* A smaller exponent gives a larger density guarantee. The floor is zero below $2^(2^360)$. The theorem gives no guarantee for an individual start outside the counted set. The Collatz conjecture remains open.

#link(checked+"Check360.lean")[Lean 4.35.0-rc2 statement] #h(1em) #link(base+"Verification.md")[Verification record] #h(1em) #link(<checks>)[Sources and disclosure, §6]
#pagebreak()
= 1. Signed expansions with limited capacity
For any integer precision $2^121 <= n <= 2^182$ choose
$ D = 65536, quad t = ceil(n/(724 dot 256 D)), quad B=1148 dot 256t=293888t, $
$ M=D B, quad w=257t. $
#th[Window lemma.] Except for at most a fraction $32769/t$ of the residues $v$ modulo $2^B$, there are exponents $0<=p_(j,l),r_(j,l)<B$ such that
$ v equiv sum_(j=1)^64 3^j sum_(l=1)^(w+1) (2^(p_(j,l))-2^(r_(j,l))) quad (mod 2^B). $

*Proof.* The 128 signed coefficients $plus.minus 3^j$ for $1 <= j <= 64$ give every odd residue modulo 256 exactly once. Indeed 3 has order 64 and its powers modulo 8 exclude $-1$.

Generate independent symbols. With probability $1/2$ emit zero and advance one bit. Otherwise choose a signed coefficient uniformly and advance eight bits. Multiply each emitted symbol by $2^p$, where $p$ is the total advance before that symbol. Stop once the advance reaches or passes $B$.

The sum is uniform modulo $2^B$. For any remaining width $b>0$, the zero branch gives a uniform even residue by induction at width $b-1$. The other branch gives uniform odd low bits up to width $min(8,b)$. For $b>8$, the independent higher part at width $b-8$ absorbs any carry. Width zero is immediate.

Consider the first $65536t$ symbols of the infinite stream. Their total advance has mean $294912t=B+1024t$ and variance $65536t dot 49/4$. By Chebyshev’s inequality the probability of falling short of $B$ is at most $1/t$. Each signed coefficient has count of mean $256t$ and variance at most $256t$, so its chance of exceeding $w$ is at most $256/t$. A union bound gives $(1+128 dot 256)/t$. A residue with no admissible expansion can arise only from a failure.

For each $j$, add $2^(B-1)$ to both lists. On each side split this added term as often as needed, replacing $2^a$ by two copies of $2^(a-1)$. At most $w <= B-1$ splits suffice to give both lists length $w+1$. #h(1fr) $square$

== A stronger estimate in Lean
#module("Window") proves a bound of $11211/t$ for $t>=64$ by direct counting. Write $m_i$ for the number of uses of signed coefficient $2i+1$ modulo 256. With $b$ bits left, set $z_i=1152m_i-(B-b)$ and $E(z)=sum_i z_i^2$. Let $F(b,z)$ count residues lacking an expansion with further list lengths $l_i$ satisfying $z_i+1152 l_i<=b+2176t$ and exponents in $[0,b)$. At $b=B$ and $z=0$ the condition is $l_i<=257t$.

For $b>=8$ set $u=z-bold(1)$ and $v_j=z-8 dot bold(1)+1152 e_j$, where $bold(1)$ is the all-ones vector and $e_j$ is the coordinate vector for $j$. The even branch uses one bit. Each odd branch uses eight, with subtraction of the signed coefficient translating the quotient residues. Hence
$ F(b,z)<= F(b-1,u)+sum_j F(b-8,v_j). $
#pagebreak()
= 2. From windows to ordered blocks
To finish the direct count, the linear terms in the energy comparison cancel, giving
$ 128 E(u)+sum_j E(v_j) <= 256 E(z)+1152 dot 160000. $
Induction in the preceding recurrence now gives
$ (2048t)^2 F(b,z) <= 2^b (E(z)+160000b). $
For $b<8$, if the energy is below $(2048t)^2$, the slack permits using an odd coefficient up to seven times, one bit at a time. Otherwise use $F<=2^b$. At the root, $160000 dot 293888 / 2048^2=11210.9375$. Reorder the lists and pad both signs as before.

== The block and its translations
Put $P=3^(n-1)$, $Q=3^67$, $L=2 dot 3^66$, $h=L+1000$ and $k=(D+63)(w+1)+h$. The #link(base+"Diagonal.lean")[parameter checks] give
$ t>=2^87, quad 704k<=n, quad M+h+L+134<4n, quad k+2<=n. $
Also $2^M>=P$ since $3^724 < 2^1148$. A unit here is a residue prime to 3.

Use 66 inverse Syracuse steps $x mapsto (2^e x-1)/3$. For integers $4n>b_0>dots.c>b_64>0$, take the successive differences after adjoining $4n$ and 0 as the exponents $e$. The endpoint is
$ (2^(4n)x-H(b))/3^66, quad H(b)=2^(b_0)+sum_(j=1)^64 3^j 2^(b_j)+3^65. $
An integral endpoint forces each step to be integral. Reduce modulo 3 to obtain the first division, cancel the factor 3 and repeat. Legal steps preserve positive odd integers.

Fix an input unit $z$ modulo $Q$ and output digit $y in {1,2}$. Let $T$ consist of the integral values of $tau(b)=(2^(4n)z-3^66 y-H(b))/Q$ reduced modulo $P$. For input $z+Q u$ the possible outputs with digit $y$ are $y+3(2^(4n)u+T)$ modulo $3^n$. Our goal is
$ abs(k T-k T)>=(1-2^(-53))P. quad "(1)" $
Here $k T$ denotes sums of $k$ members with repetitions allowed.

== Encoding low bits
Choose a uniform integer $0<=x<2^M$. Encode $Q x$ in $D$ successive windows of $B$ bits from low to high. Fix one representation for each admissible residue. Subtract the contributions already chosen at window $i$ and divide by $2^(i B)$ before applying the window lemma. Conditional on the lower $i B$ bits, the next residue is affine in the next $B$ bits with odd coefficient $Q$, hence uniform. The failure probability is at most $D dot 32769/t$.

#module("Pack") splits the input as $i+2^B j$, leaving $Q j+c$ for a carry $c$ fixed by the first window. Induction for arbitrary incoming carry gives the stronger bound $11211 D/t<=2^(-57)$.
#pagebreak()
= 3. Diagonal placement and carry repair
Use bundles $a=1,dots,D+63$, each containing $w+1$ pairs of blocks. In row $l$ and column $j$ put $i=a-j$. Choose the exponents $b_j$ in the two blocks according to
$ cases(
64+i & i<0,
64+i B + p_(j,l)^((i)) " or " 64+i B + r_(j,l)^((i)) & 0<=i<D,
64+M+(i-D) & i>=D.
) $
Outside the real windows the two terms cancel. Every window and column pair occurs exactly once, at $a=i+j$. Moving one column right lowers $i$ by one. Thus all exponents strictly decrease, regardless of the choice inside each window. They range from 1 to at most $M+126$.

#module("Weave") gives two arrays $u,v$ of these exponents and an integer $c_0$ with
$ 2^64 Q x = sum_(a,l) sum_(j=1)^64 3^j (2^(u_(a,l,j))-2^(v_(a,l,j))) + 2^(M+64)c_0. $
The factor $2^64$ leaves room below the first window for unused positions. Here is the beginning of the assignment. A dash denotes a cancelling pair. Each downward-right diagonal uses a single window $i$.

#table(columns:(1fr,1fr,1fr,1fr,1fr), align:center, inset:4.5pt, stroke:none, fill: (col,row) => if row==0 {fog} else if row==col {rgb("#E1F1ED")},
[*Bundle*], [$j=1$], [$j=2$], [$j=3$], [$j=4$],
[$a=1$], [$i=0$], [-], [-], [-],
[$a=2$], [$i=1$], [$i=0$], [-], [-],
[$a=3$], [$i=2$], [$i=1$], [$i=0$], [-],
[$a=4$], [$i=3$], [$i=2$], [$i=1$], [$i=0$], table.hline(stroke:hair))

== Completing the blocks
Choose $b_0$ independently in each block in $(M+128,M+128+L]$ to make $tau$ integral. The required power of 2 is a unit modulo $Q$ because $z$ is a unit and every middle term is divisible by 3. The powers of 2 generate the units with period $L$, by $nu_3 (4^(3^r)-1)=r+1$.

These new terms vanish modulo $2^(M+64)$. The constant terms cancel. Take differences of the integral translations in reverse order and cancel the odd $Q$ to get an integer of the form $2^64 x+2^(M+64)c$. Each $H(b)<2^(M+L+256)$ by bounding the 66 terms separately, so
$ 2^(M+64)abs(c) <= (k+2)2^(M+L+256), quad abs(c)<2^h. $

== Correcting the remaining multiple
For $0<=j<=M+64+h$ take common exponents $b_i=j+70-i$ for $1<=i<=62$ and the last two exponents $(j+7,j+4)$ versus $(j+3,j+1)$. Their numerator difference up to sign is
$ 3^63 2^j (2^7+3 dot 2^4-2^3-3 dot 2) = Q 2^(j+1). $
The same leading exponent in $(j+70,j+70+L]$ completes both blocks. Thus $T-T$ contains both signs of $2^(j+1)$. Use the bits of $abs(c)$ starting at $j=M+63$ and pad with zero differences to use exactly $h$ pairs. This leaves $2^64 x$ modulo $P$.

Each residue has at least $floor(2^M/P)>=2^M/(2P)$ such representatives since $P$ is odd. All representatives of a missing residue must have failed. The missing fraction is at most $2D dot 32769/t<2^(-53)$, proving (1). The direct count gives $2^(-56)$ at the projection step. See #module("Project"), #module("Repair360"), #module("Rows360") and #module("Cover360").
#pagebreak()
= 4. From near coverage to every unit
Set $delta=1/100$, $alpha=16/3$. Use natural logarithms. For a nonempty subset $A$ of a fiber of size $P$ define
$ d(A)=log(P/abs(A)), quad f(A)=max(0,d(A)-delta). $
The Plünnecke-Ruzsa inequality used in #link(source+"Level/Route/Growth.lean")[Banthia’s growth lemma] gives
$ e^(-delta)P <= abs(k T-k T) <= abs(A)(abs(A+T)/abs(A))^(2k). $
Take logarithms, subtract $delta$ from both deficits and take positive parts. Applying the same argument to $-T$ gives
$ f(A plus.minus T)<=(1-1/(2k))f(A)<=(n/(n+66))^alpha f(A). $
Indeed $2k dot 66 alpha=704k<=n$ and $(1+u)^(-alpha)>=1-alpha u$ for $u>=0$. The shift by $delta$ is made once and does not accumulate. #module("Growth") needs only $100P<=101 abs(k T-k T)$, since $log(101/100)<=delta$.

== Two directions of growth
Let $q_B=3984360917365285336676777750216164893$ be Banthia’s Row B precision and put $q=q_B+1$. Fix a target unit modulo $3^q$. At precision $n=q+66i$, call a unit good if it reaches the target by $i$ inverse blocks with totals $4(n-66),4(n-132),dots,4q$ and unit endpoints. All other units are bad. Let $G_n (y)$ and $B_n (y)$ be their respective coordinate sets in digit $y$.

For either pair of unit digits $y,y'$ we have
$ f(G_(n+66) (y')) &<= (n/(n+66))^alpha f(G_n (y)), \
  f(B_n (y)) &<= (n/(n+66))^alpha f(B_(n+66) (y')). $
Each inequality holds when the set on the right is nonempty and then the left set is also nonempty. For the first, partition the higher precision digit by $z$ modulo $Q$. In each part the good inputs include the inverse image of $G_n (y)-T$ under multiplication by the unit $2^(4n)$. Apply growth and average the lower bounds on good fractions. For the second, take a part with at least the average bad fraction. Multiply its bad inputs by $2^(4n)$ and add $T$ to obtain a subset of $B_n (y)$. Apply growth with the corresponding ambient size.

== Meeting at an intermediate precision
Put $R=q+66 dot 3 dot 2^138$ and $U=q+66 dot 2^175$. Then
$ 2^121<=q<=2^122, quad (3/2)2^145<=R<=2^146, quad 2^181<=U<=2^182. $
Starting with the target class, iterate the first inequality to $R$. In both digits the ordinary deficit of the good set is at most
$ delta+(log 3) q^(1+alpha)/R^alpha <= delta+(log 3)/4 < log 2. $
The cube of the ratio is at most $2^(19 dot 122-16 dot 145) (2/3)^16<=2^(-6)$. Thus the good set occupies more than half of each fiber.
#pagebreak()
= 5. Reaching the target and counting starts
If any bad class existed at $U$, iterating the second inequality back to $R$ would give an ordinary bad deficit in each digit of at most
$ delta+(log 3) R^alpha/U^(alpha-1) <= delta+(log 3)/4 < log 2, $
since $16 dot 146-13 dot 181<=-6$. This puts more than half of a fiber in each of two disjoint sets. Thus every unit at $U$ is good and we may start at 1. Each block consumes 66 ternary digits, so the route lifts to positive odd integers.

For any $d$ modulo $3^(q_B)$, route from 1 to $(3d+1)/2$ modulo $3^q$ using $I=2^175$ blocks. If $v$ is the resulting integer, one further inverse step gives $s=(2v-1)/3 equiv d$ modulo $3^(q_B)$. The extra digit ensures the congruence.

Each inverse step with exponent $e$ satisfies $2^(e-2)x<=x'<2^e x$. Each block grows by at least $2^(4q-132)>2^100000$ and at most $2^(4U)$. Hence
$ 2^(100000 I)<=v<=2^(4I(q+66I)), quad 4I(q+66I)<=H=268 dot 2^350. $
Since $v/2<=s<v$, we have $2^66176<s<2^H$ and $s$ reaches 1 in $66 I+1<=R_0=2^182$ Syracuse steps. This supplies #link(source+"Level/Route/Finish.lean")[Banthia’s seed condition] for every required class.

Apply #link(source+"Level/Advance/Window.lean")[Banthia’s localized counting theorem] with Row B, $c=2^352$ and $e=360$. The upstream development supplies Row B goodness and $a_R (1)<=c+1$. The bounds
$ 10^8 (3R_0+2)<=c, quad 5+c+H<=2^360, quad 212+3H<=2^360 $
give the stated count with the original interval and both clocks. #h(1fr) $square$

= 6. Verification and attribution <checks>
#link(repo+"actions/runs/48899139280")[GitHub Actions run 48899139280] built the proof at #link(checked+"Check360.lean")[commit 309627d] with Lean 4.35.0-rc2 and replayed the final three modules in the Lean kernel. The checked statement reports only propositional extensionality, classical choice and quotient soundness. See the #link(base+"Verification.md")[reproduction guide] and #link(base+"Diagonal.md")[version 2 research note]. Independent review and priority assessment remain open.

*Reproduction.* Use Git, Python 3.10 or newer and the pinned Lean release with Lake. From a checkout of the #link(repo+"tree/e4ac17f82f4a39cb4ee5618296c22fadfe971461")[repository], run #link(base+"verify360.py")[`python3 Routing/verify360.py /tmp/lean-density360`] with a fresh scratch path. The driver fetches the upstream sources and builds the full dependency chain.

*Sources.* The notation and proof structure adapt Rahil Banthia’s #link(original)[_Additive routing in the Collatz inverse tree_] (#link("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0]). The changes are the near-cover estimate, signed expansion, diagonal placement and parameters. The #link(upstream)[pinned Lean development] builds on work by Kenny Lau and Axiom Math. The #link(base+"NOTICE")[source notices] and #link(base+"LICENSE-APACHE-2.0")[Apache 2.0 license] cover adapted code. No endorsement is implied.

*AI disclosure.* Hannan Shoukat directed the project. OpenAI Codex developed the exponent-360 bound and its proof, wrote the manuscript and code, and ran automated checks. The verification concerns the formal statement. This preprint has not undergone independent peer review.
