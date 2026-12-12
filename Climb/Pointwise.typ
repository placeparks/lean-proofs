#set document(title: "Pointwise bounds for Collatz deadline losses", author: "Hannan Shoukat", date: datetime(year: 2026, month: 12, day: 12, hour: 0, minute: 0, second: 0))
#let orcid = "https://orcid.org/0009-0007-8885-691X"
#let ink = rgb("#172A3C")
#let mark = rgb("#00675D")
#let fog = rgb("#EDF4F2")
#let muted = rgb("#496071")
#let tag(body) = text(font: "Libertinus Serif", size: 9pt, weight: "bold", fill: mark, tracking: 0.6pt, body)
#set page(paper: "a4", margin: (left: 23mm, right: 23mm, top: 24mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #text(size: 9pt, fill: muted)[HANNAN SHOUKAT #h(1fr) POINTWISE BOUNDS FOR COLLATZ DEADLINE LOSSES]
    #v(-4pt)#line(length: 100%, stroke: 0.5pt + rgb("#B7C9C8"))
  ],
  footer: context [
    #line(length: 100%, stroke: 0.5pt + rgb("#B7C9C8"))
    #v(-3pt)#text(size: 9pt, fill: muted)[Research preprint  /  12 December 2026  /  #link("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0] #h(1fr) #counter(page).display("1") #h(1mm) of #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 12pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.62em, spacing: 0.84em)
#show heading.where(level:1): set text(size: 18pt, fill: ink)
#show heading.where(level:2): set text(size: 13pt, fill: mark)
#show link: set text(fill: mark)
#show math.equation.where(block:true): set block(above: 0.77em, below: 0.77em)
#let result(body) = block(width: 100%, inset: (x: 11pt, y: 9pt), fill: fog, stroke: (left: 2pt+mark), body)
#let th(s) = text(fill: mark, weight: "bold", s)
#let ref(n) = link(<sources>)[#text(fill:mark)[\[#n\]]]
#tag[NUMBER THEORY   /   PREPRINT   #h(1fr) VERSION 2]
#v(8pt)
#align(left)[#text(size:26pt,weight:"bold")[Pointwise bounds for Collatz \ deadline losses]]
#v(1pt)
#text(size:13pt, weight:"bold")[Hannan Shoukat] #h(8pt) #link(orcid)[#text(size:10pt)[ORCID 0009-0007-8885-691X]]
#v(1pt)
#text(size:10pt, fill:muted)[with OpenAI Codex assistance   /   unrefereed]

#v(6pt)
*Abstract.* How often does a number reach 1 by a given deadline while its odd child misses the next deadline? Assuming the three estimates in §2, we obtain matching bounds at each sufficiently large binary level for deadlines within a fixed number of standard deviations of the central clock. A change of measure on adjacent parity sequences produces a large difference in the numbers of odd steps. A residue comparison then separates the two conditional success probabilities. We give bounds for widening windows and show that at late deadlines finite delays change the loss probability by $o(j^(-1/2))$ at level $j$.

= 1. Results
Write $T(2n)=n$, $T(2n-1)=3n-1$ and $tau(n)=min {t>=0:T^t (n)=1}$, with $min emptyset=infinity$. For uniform $n in I_j=(2^j,2^(j+1)] inter NN$, set
$ x=2n, quad y=2n-1, quad U_j (a,b)=Pr(tau(n)<=a, tau(y)>b). $
Allow real deadlines. Write $alpha=log_2 3$, $kappa=1/(1-alpha/2) approx 4.819$. Unsubscripted logarithms are natural.
#result[
#th[Theorem 1. Pointwise central bounds.] For each fixed $R>0$, all sufficiently large $j$, and all $a,b$ with
$ abs(a-kappa j)<=R sqrt(j), quad abs(b-kappa(j+1))<=R sqrt(j), quad b>=a+1, $
we have $c_R/sqrt(j) <= U_j (a,b) <= C/sqrt(j)$ for constants $c_R,C>0$.
The lower bound holds even without the last inequality.
]
Lean Assurance Lab #ref(1) obtained order $sqrt(K)$ for the cumulative sum over $j<K$ for central schedules increasing by at least one. Their upper bound is already pointwise. Theorem 1 supplies a lower bound at each level, including a level where the allowance jumps by order $sqrt(j)$. The two deadlines need not come from a common schedule.

The lower bound would still hold if every positive start reached 1. In general, a missed deadline can include a child that never reaches 1. Theorem 3 estimates the contribution of finite delays at late deadlines.

*Proof idea.* Give the odd child and its even neighbor the same random higher binary digits. For a small but measurable fraction of the starting pairs, the odd child builds up many extra multiplications by 3. Once the lower digits have fixed this gap, the two individual clocks concentrate on opposite sides of their deadlines. The argument needs no independence between neighbors.
#pagebreak()
= 2. Wider windows and hypotheses
For $u>=1$ define the separated test
$ W_j (u)=U_j (kappa j-u sqrt(j), kappa(j+1)+u sqrt(j)). $
#result[
#th[Theorem 2. Widening the gap.] There are positive constants $c,C,eta$ such that, for all large $j$ and $1<=u<=eta sqrt(j)$,
$ c exp(-C u^2)/sqrt(j) <= W_j (u) <= C/sqrt(j) (exp(-c u^2)+j^(-2)). $
]
In particular, the series $sum_(j>=2) W_j (max(1,lambda sqrt(log j)))$ diverges for sufficiently small positive $lambda$ and converges for sufficiently large $lambda$. Indeed the bounds compare the terms with powers $j^(-1/2-C lambda^2)$ from below and $j^(-1/2-c lambda^2)+j^(-5/2)$ from above. We do not determine the threshold constant. By monotonicity, for deadlines $D_j=kappa j+o(sqrt(j log j))$ with $D_(j+1)>=D_j+1$, the sum of $U_j (D_j,D_(j+1))$ through level $K$ is $K^(1/2+o(1))$. Indeed the individual lower bound is $j^(-1/2-o(1))$ and the upper bound is $O(j^(-1/2))$.

#th[Theorem 3. Late deadlines.] Let $a_j,b_j$ satisfy $b_j>=a_j+1$ and $(a_j-kappa j)/sqrt(j) -> infinity$. Put
$ E_j={tau(n)<infinity, tau(y)=infinity}, quad F_j={tau(n)<=a_j, tau(y)>b_j}. $
Then $Pr(E_j triangle F_j)=o(j^(-1/2))$, where $triangle$ denotes symmetric difference. In particular, universal convergence would imply $U_j (5j,5(j+1))=o(j^(-1/2))$. This does not give a summable error.

== Inputs and scope
We use the following external results, treating the cited preprint estimates as hypotheses. Constants in the proofs are independent of the level.
#v(-2pt)
+ *Joint mixing.* Theorem 6 of Weaver and Fourier Wren #ref(2), stated precisely in §3. It retains the total number of divisions.
+ *Counted synchronization.* For adjacent uniform binary residues the chance that their states and odd counts have failed to agree by step $r$ is at most $C/sqrt(r+1)$. This is the two-start case of #ref(3), Theorem 1. Conditioning the lower member to be odd costs a factor of at most two.
+ *Positive density.* At least $c_0 X$ odd starts below $X$ reach 1 for all large $X$, by Lau #ref(4). Doubling each into $(X,2X]$ gives distinct starts there, so a fraction at least $h_0>0$ of every sufficiently large such interval reaches 1.

The lower bounds in Theorems 1 and 2 use joint mixing and positive density. The upper bound in Theorem 1 uses counted synchronization alone. The upper bound in Theorem 2 and the comparison in Theorem 3 use counted synchronization and joint mixing. The paper assumes these inputs throughout and does not independently establish them.

When a deadline is infinite in a limiting comparison, we specify the event of a finite hit explicitly. All deadline tests in Theorems 1 and 2 use finite clocks.

The conditional walk below uses the mixed and shared steps of #ref(5). We derive the needed clock estimates to keep the quantitative errors explicit. The stronger fixed-target Gaussian law of Leen is discussed in #ref(6).
#pagebreak()
= 3. Removing a ternary restriction
For real $z>=0$ let $nu_z$ be the law of $tau$ for uniform integers in $I_z$. It includes any atom at infinity. Write $r+nu_z$ for the translated law. Total variation below is the supremum over all sets of times.

#th[Lemma 4.] For each $B>0$ there is $epsilon>0$ such that the following hold uniformly at large $z$.
+ Restricting $I_z$ to any one residue modulo $3^p$, $p<=epsilon z$, changes $nu_z$ by $O_B (z^(-B))$ in total variation.
+ Fix a residue modulo $2^r$, $r<=epsilon z$. If its first $r$ inputs include $p$ odd ones, the conditional hitting-time law is within $O_B (z^(-B))$ of
$ r+nu_(z-r+alpha p). $
Only one marginal at a time is compared. No independence between paired starts is asserted.

*Proof.* First compare odd starts in a fixed class $w mod 3^p$ with all odd starts. Take $N=floor(z/10)$. Let $a_i$ be independent with $Pr(a_i=l)=2^(-l)$ for $l>=1$, write $S_i=sum_(h<=i) a_h$, $S=S_N$ and
$ F=sum_(i=1)^N 3^(i-1) 2^(-S_i). $
By #ref(2), (62), (65) and (66), for $p<=delta_B N$ the joint law of $(S,F mod 3^(N+p))$ changes by $O_B (N^(-B))$ in total variation upon uniform lifting from modulus $3^N$. Here and below powers of two have modular inverses. This is an averaged bound over $S$, with the value of $S$ retained.

Prescribe $N$ odd-to-odd steps, in chronological order removing exponents $a_N,...,a_1$ from $3v+1$ at successive odd inputs $v$. The endpoint from the initial $v$ is $lambda v+F$ with $lambda=3^N 2^(-S)$. The word specifies one odd class modulo $2^(S+1)$, by reversing each odd step or prescribing the shortcut parities through the next odd input. The class condition modulo $3^p$ selects one class modulo $2^(S+1)3^p$. In fact each extra low bit flips the next shortcut parity, so the word ending at the next odd input fixes all $S+1$ low bits. Its image in the affine interval is exactly one odd progression of step $Q=2 dot 3^(N+p)$ with ternary coordinate
$ F+3^N 2^(-S) w mod 3^(N+p). $

Successive members of the input class map to successive points of the stated progression, since $lambda 2^(S+1)3^p=Q$. The order of the exponents matters here. For two steps the additive offset is $2^(-a_1)+3 dot 2^(-a_1-a_2)$, illustrating why the division sums begin at the endpoint.

Keep $1.9N<=S<=2.1N$ and $p<=N/100$. All states in this prefix exceed 1 since $v/2^S>1$, and its cost is $S$ shortcuts. Among the odd inputs in the prescribed class, the word has actual mass $2^(-S) (1+O(2^(S+1)3^p/2^z))$ by counting the input class. Summing over the retained words and applying exponential concentration for geometric sums shows that the discarded actual mass is exponentially small too.
#pagebreak()
= 4. Transferring a clock
To finish Lemma 4, test any set of first-hit times. For a retained word the contribution is $2^(-S)$ times the sum of the residual indicator on the output progression normalized by $Q/(lambda 2^z)$, up to an exponentially small relative normalization error. Indeed $2^(-S) Q/lambda=2 dot 3^p$. The sum after normalization is bounded by $1+Q/(lambda 2^z)$. Removing the real translation $F$ from the interval costs at most
$ O((Q+F)/(lambda 2^z))=O(exp(-c z)), $
since $0<F<=(3/2)^N$. The remaining test depends only on $S$ and the ternary coordinate. At each $S$ the translation $3^N 2^(-S)w$ permutes the lifts of a given residue modulo $3^N$. Hence it disappears under the uniform lift. Averaging the normalized sum over the lifts yields the normalized odd progression modulo $2 dot 3^N$, exactly the unrestricted odd calculation. This proves the odd comparison. In particular even exponentially sparse residue conditions are admissible here, as long as $p$ stays within the fraction allowed by the chosen accuracy $B$.

For general starts strip the initial $a$ factors of two. For $a<=ceil((B+2)log_2 z)$ the class weight is $2^(-a-1)+O(3^p 2^(-z))$, and the new input is odd in one residue at scale $z-a$. The remaining tail costs $O(z^(-B-2))$. Applying the odd comparison at these scales proves part 1 after decreasing $epsilon$.

For part 2, a fixed binary prefix maps onto one progression of step $3^p$ in $I_(z-r+alpha p)$ translated by at most $(3/2)^r$. This follows by composing the affine shortcut branches. Removing the translation changes probabilities by at most $O((3^p+(3/2)^r)2^(-z+r-alpha p))$. No hit occurs by $r$. Part 1 with a further decrease of $epsilon$ finishes the proof. #h(1fr) $square$

== A block of fair bits
Fix $B=10$ and take $0<epsilon<1/100$ small enough for Lemma 4. For $r=floor(epsilon z)$ the distribution of the binary residue differs from uniform by $O(2^(r-z))$. Each next parity under uniform bits is fair given the previous bits, since the remaining affine slope is odd. Thus, with $P$ binomial of parameters $r,1/2$,
$ nu_z = EE [r+nu_(z-r+alpha P)] + O_("TV") (z^(-10)). $
The expectation is a mixture of probability measures. This is a statement about first-hit laws. It does not claim fresh independent bits along an actual trajectory.

We will restart this identity only at the block boundaries. In the resulting random model, if $t$ bits have been consumed from a single fair stream, the current scale is
$ Z_t=z-t/kappa+alpha M_t, quad M_t=sum_(l=1)^t (xi_l-1/2), $
where $xi_l$ are the bits. Each next block length is determined by the current scale.
#pagebreak()
= 5. Finite hitting times
#th[Lemma 5.] For uniform $v in I_z$ and $1<=w<=sqrt(z)$,
$ Pr(tau(v)<=kappa z-w sqrt(z)) <= C exp(-c w^2)+O(z^(-4)). $
Moreover
$ lim_(K->infinity) limsup_(z->infinity) Pr(tau(v)<infinity, abs(tau(v)-kappa z)> K sqrt(z))=0. $

*Proof.* Iterate the block identity until the scale first drops below $H$, only testing at block endpoints. We quantify the cost of doing so. At current scale $s>=H$ the chance that the new scale exceeds $(1-epsilon/(4 kappa))s$ is $O(exp(-c s))$ by Hoeffding's inequality. This follows from the mean drop $floor(epsilon s)/kappa$ and the binomial tail. Abort on such a block. On the remaining prefixes scales decrease geometrically, so the total error, including aborts, is
$ O(sum_("blocks") (s^(-10)+exp(-c s)))=O(H^(-10)). $
Indeed the bound holds on every decreasing sequence read backwards from the last scale at least $H$. In estimating abort probabilities sum the conditional risks only over prefixes still active. The count of consumed bits through the last block is at most $C_1 z$ for an absolute $C_1$. By successive substitution, up to this error the law is that of
$ t+tau(v'), quad v' " uniform in " I_(Z_t), quad Z_t<H, $
where $t$ is the stopping endpoint and the final draw is conditional on the realized scale. This is an approximation of the law, with no assertion about the terminal integer of an individual trajectory.

For the early bound put $H=sqrt(z)/(2 kappa)$. An early hit requires $t<=kappa z-w sqrt(z)$. Substitution into $Z_t=z-t/kappa+alpha M_t$ forces
$ M_t <= -w sqrt(z)/(2 alpha kappa). $
The maximal Hoeffding bound for the fair sums up to $ceil(C_1 z)$ gives $C exp(-c w^2)$. For clarity, apply the exponential maximal inequality to $exp(-theta M_l)$, using $EE exp(-theta M_l)<=exp(l theta^2/8)$, and optimize in $theta>0$. This also bounds the other tail by symmetry.

For the second assertion take $H$ large but fixed. Among all positive integers below $2^(H+1)$ the finite hitting times have a finite maximum $B_H$, without a convergence assumption. On a finite hit,
$ abs(t+tau(v')-kappa z)<= kappa alpha abs(M_t)+kappa H+B_H . $
Take the upper limit in $z$ to get $C exp(-c K^2)+O(H^(-10))$. Let $H$ and then $K$ tend to infinity. #h(1fr) $square$
#pagebreak()
= 6. Producing a gap in odd counts
Use a uniform stream of binary digits of the odd number $y$, fixing the first digit to 1. Its neighbor is $x=y+1$. After $t$ steps let $p_t,q_t$ count odd inputs from $y,x$ respectively. Write
$ D_t=p_t-q_t, quad S_t=p_t+q_t-t. $
At time one these are $1,0$. Among starts with the same low $t$ bits, the two states are affine functions of the remaining integer, of slopes $3^(p_t),3^(q_t)$. Both slopes are odd, so whether the next parities differ is known before the next bit. Equal parities give a fair increment $plus.minus 1$ to $S$ alone. Opposite parities give a fair increment $plus.minus 1$ to $D$ alone. Call the latter steps mixed.

#th[Lemma 6.] Put $m=floor(epsilon j)$. For $sqrt(j)<=L<=m/128$ an integer, a set of prefixes of total probability at least $c j^(-1/2) exp(-C L^2/j)$ first attains $D=L$ before returning to $D=0$, at some $t<=m$, with $abs(S_t)<=L/2$.

*Proof.* Since $D_0=0$ and $D_1=1$, stop at the first *positive* time $sigma$ that $D$ reaches 0 or $L$. Keep the first step fixed. Under a new law give the increasing sign of each subsequent mixed step probability $p=(1+beta)/2$, where $beta=64 L/m$. Keep the shared steps fair. Only the choice of sign changes. Consider the wait at $D=d>0$ until the next mixed step. If $l$ successive steps are shared, the two initial states of the wait agree modulo $2^l$ and conversely. This follows since the first $l$ parity bits bijectively encode the low $l$ input bits, one at a time.

The slope difference has 2-adic valuation $v=v_2 (3^d-1)$. The probability of at least $l$ shared steps is at most $min(1,2^(v-l))$, by counting solutions of that linear congruence. The bound is valid under the new law since every bit along an all-shared prefix is fair. As $v<=2+v_2 (d)$ by repeated squaring ($v=1$ for odd $d$, $v=2+v_2 (d)$ otherwise), the conditional mean time through the mixed step is at most $4+v_2 (d)$.

For example, to check the congruence argument at a wait, write the two states as $b+3^(p_t) l$ and $b'+3^(q_t) l$ in the fresh binary integer $l$. The difference slope is $3^(q_t) (3^d-1)$. If the congruence modulo $2^k$ is soluble it selects a fraction $2^(min(v,k)-k)$ of the residues. The sign of the eventual mixed step is not used in this count.

At mixed steps the walk starts at 1 and is absorbed at 0 or $L$. Its expected number of visits to each interior $d$ is at most $1/p<=2$. Indeed truncated expected visit counts satisfy the recursion
$ g_(k+1) (d)=bold(1)_(d=1)+p g_k (d-1)+(1-p)g_k (d+1), $
with zero boundary data and $g_0=0$. The constant $1/p$ on the interior is a supersolution, since the right side at $d=1$ is at most $1+(1-p)/p=1/p$ and at larger $d$ it is at most $(p+1-p)/p$. Thus $EE_beta sigma <=1+2 sum_(d=1)^(L-1) (4+v_2 (d))<=10L$, using $sum_(d<L) v_2 (d)<L$.

#pagebreak()
= 7. From an odd-count gap to a loss
The shared sum is a martingale under the changed law with conditional second moment of each increment bounded by 1. Stopping at $min(sigma,l)$ and passing to the limit by Fatou gives $EE_beta S_sigma^2<=10L$. The gambler's ruin probability of reaching $L$ first is
$ (1-rho)/(1-rho^L)>=beta, quad rho=(1-beta)/(1+beta). $
This follows by stopping the bounded martingale $rho^D$ of the embedded walk. The two failures $sigma>m$ and $abs(S_sigma)>L/2$ cost at most $10L/m+40/L <=50L/m$, since $L^2>=m$. The good event therefore has tilted probability at least $14L/m$.

On each stopped successful prefix let $N_(+),N_(-)$ count the two mixed signs after the first step. Its tilted probability divided by its fair probability is
$ (1+beta)^(N_(+)) (1-beta)^(N_(-)) <= exp(beta (N_(+)-N_(-)))=exp(beta (L-1)). $
This gives Lemma 6 on returning to fair bits. These stopped cylinders are disjoint. They have their exact fair masses in the finite experiment since $n$ runs over $2^j$ consecutive integers and $m<j$. #h(1fr) $square$

== The lower bound
Choose a large constant $A$ and put $L=ceil(A u sqrt(j))$. Take $eta=epsilon/(256A)$ so that for large $j$ Lemma 6 applies whenever $1<=u<=eta sqrt(j)$. On each good prefix of length $t$ we have $p_t-t/2 >= L/4$ and $q_t-t/2 <= -L/4$. Conditional on the prefix, apply Lemma 4 separately to $y$ and $x$ at scale $j+1$. The odd and even samples exhaust their respective residue classes in $I_(j+1)$. Their residual scales are $z_y=j+1-t+alpha p_t$ and $z_x=j+1-t+alpha q_t$. In particular,
$ t+kappa z_y=kappa(j+1)+kappa alpha(p_t-t/2), $
and likewise for $x$. Both scales lie between $j/2$ and $2j$.

Choose $K$ in Lemma 5 so that the finite tail outside $K$ square-root scales has mass below $h_0/8$ for all large scales. Take $A$ with $kappa alpha A/4> 2+sqrt(2)K+kappa$. Then the deadline $kappa j-u sqrt(j)+1$ for $x$ lies above its displayed center by at least $K sqrt(z_x)$, and $kappa(j+1)+u sqrt(j)$ for $y$ lies below its center by at least $K sqrt(z_y)$. Thus the conditional success probability for $x$ exceeds that for $y$ by at least $h_0/2$ for large $j$. Their difference lower bounds the directed loss since $tau(x)=1+tau(n)$. Since $m>=epsilon j/2$ and $L<=2 A u sqrt(j)$, the likelihood exponent is at most $512 A^2 u^2/epsilon$. Multiplication by the prefix mass proves Theorem 2’s lower bound. For Theorem 1 take $u=max(1,R)$ and use monotonicity.

*Interpretation.* A loss includes any case in which the parent hits by its deadline and the child never reaches 1. Without assuming universal convergence, the argument gives no separate lower bound for losses in which both trajectories eventually reach 1.
#pagebreak()
= 8. Upper bounds and late deadlines
Use $m=floor(epsilon j)$ as before. Let $G_t$ mean failure of counted synchronization by time $t$ for $y,x$. It depends only on their low $t$ bits. Changing $y$ by $2^t b$ adds $3^(p_t)b$ and $3^(q_t)b$ to the two states, so equality at equal counts is preserved. The events decrease and $Pr(G_t)<=C/sqrt(t)$ for $1<=t<=m$ by input 2. No start on either arm can reach 1 through time $m$, since each step at least halves its input. If $b>=a+1$ every loss requires $G_m$, proving the upper half of Theorem 1.

For either arm write $B_t$ for its odd count minus $t/2$. We need the localized bound
$ Pr(G_m, abs(B_m)>=v sqrt(j)) <= C exp(-c v^2)/sqrt(j) quad (v>=1). $
To see this, split the prefix backwards at $t_l=floor(m/2^l)$ until reaching 1. Each increment $B_(t_l)-B_(t_(l+1))$ conditionally on the earlier bits has the fair centered binomial law, since its own next parity is always fair. The first step contributes at most $1/2$. Assign thresholds $c_1 v sqrt(j) 2^(-l/4)$ whose sum is at most $v sqrt(j)/2$. On an exceedance require only $G_(t_(l+1))$, already determined at the start of the block. Hoeffding's inequality and the survival bound give a total at most
$ C/sqrt(j) sum_(l>=0) 2^(l/2) exp(-c v^2 2^(l/2)) <= C' exp(-c' v^2)/sqrt(j). $
Here $t_(l+1)>=m/2^(l+2)$ on all included blocks. After factoring out $exp(-c v^2/2)$, the series is bounded by a constant because $v>=1$. For $0<=v<=1$ one instead uses $Pr(G_m)$ and increases the constant.

For $W_j (u)$ discard prefixes on $G_m$ where the even arm has $abs(B_m)> u sqrt(j)/(2 kappa alpha)$. Else its conditional center is at least $kappa(j+1)-u sqrt(j)/2$. The requested even hit is earlier by at least $u sqrt(j)/2$. Lemmas 4 and 5 bound its conditional probability by $C exp(-c u^2)+O(j^(-4))$, with $w=u sqrt(j)/(2 sqrt(z_x))$, using the trivial bound if $w<1$. Here $z_x=j+1-m+alpha q_m$ lies between $j/2$ and $2j$, so $w<=sqrt(z_x)$ follows from our choice of $eta$. Multiplying by $Pr(G_m)$ and including the discarded prefixes proves Theorem 2.

*Proof of Theorem 3.* Both $E_j$ and $F_j$ require $G_m$. Their symmetric difference requires a finite hit after the assigned deadline on one of the two arms, using $a_j+1$ for $x$. Discard either arm's centered deviations above $v sqrt(j)$ in absolute value. For fixed $v$ the remaining deadlines exceed the conditional centers by a number of square-root scales tending to infinity. Hence the conditional finite late mass is uniformly $o(1)$ by Lemmas 4 and 5. Multiply by $Pr(G_m)$, then let $v$ tend to infinity in the discarded bound. #h(1fr) $square$

#pagebreak()
= 9. What the late estimate leaves open
Suppose $n$ reaches 1 by $5j$. Let $R_j$ denote the event that this holds and that no state visited by $y$ through time $100(j+1)$ occurs anywhere on the trajectory of $n$. Evaluate $F_j$ at $a_j=5j$, $b_j=5(j+1)$. Then
$ {tau(n)<=5j, tau(y)>105(j+1)} subset.eq R_j subset.eq F_j. $
After a meeting, the child needs at most $5j$ further steps if it meets the parent before the first 1 and at most one otherwise. Two hits at 1 give a meeting. Applying Theorem 3 to the outer events yields
$ Pr(R_j triangle E_j)=o(j^(-1/2)). $
The same reasoning works with any fixed multiplier at least 5. The argument leaves the frequency of permanent disagreements $E_j$ unknown. Even the rate $o(j^(-1/2))$ alone permits divergence after weighting by $1/sqrt(j)$. No conclusion on universal convergence follows.

#th[Verification and scope.] The #link("https://github.com/placeparks/lean-proofs/blob/main/Climb/Pointwise.md")[Lean 4.19.0 checks] cover finite prefix identities, early meeting exclusions, the level-four example, the stopped partition, counts for shared steps, a conditional loss inequality and the meeting implications above. The probability estimates and Theorems 1–3 remain written arguments under the hypotheses in §2. Independent review and priority assessment remain open.

#th[Authorship and AI disclosure.] This is an unrefereed preprint by #link(orcid)[Hannan Shoukat]. OpenAI Codex helped derive the proposed results and proofs, wrote the manuscript and Lean formalizations, and ran automated checks. These checks provide no independent validation of the analytic arguments or their external inputs.

#th[Revision.] Version 2 clarifies the first positive stopping time in §6, the meaning of a missed deadline in §7 and the use of the three hypotheses. The theorem statements are unchanged from #link("https://github.com/placeparks/lean-proofs/blob/39c26cac82372488d5863ffe72f8cf90f02087cc/output/pdf/Collatz-Pointwise.pdf")[version 1].

== References <sources>
#set text(size: 10.55pt)
#let bib(n,url,body) = block(width:100%)[#grid(columns:(20pt,1fr), [#text(fill:mark,weight:"bold")[#n.]], [#link(url)[#body]])]
#bib(1,"https://rstation.ai/problems/collatz/papers/275/v1")[Lean Assurance Lab. _How the deadline changes a finite test for Collatz convergence._ rStation, paper 275, v1 (2026). Central estimate C152 and late test C148.]
#bib(2,"https://rstation.ai/problems/collatz/papers/48")[Lyapunov Weaver and Fourier Wren. _Hierarchical Syracuse renewal and linear valuation budgets for modular routing._ rStation, paper 48, v2 (2026). Theorem 6.]
#bib(3,"https://rstation.ai/problems/collatz/papers/124")[Lyapunov Weaver. _Synchronization of growing Collatz blocks and selected references._ rStation, paper 124 (2026). Theorem 1, two starts, and the earlier results credited there.]
#bib(4,"https://hexagonmath.org/pdf/2610.00249v2")[Kenny Lau. _Explicit positive lower density for the Collatz conjecture._ Hexagon 2610.00249v2 (2026). The odd-source lower bound at target 1.]
#bib(5,"https://rstation.ai/problems/collatz/papers/13")[Lyapunov Weaver. _Conditional clocks and source couplings for Collatz synchronization._ rStation, paper 13 (2026). Shared waits and expected bridge occupation.]
#bib(6,"https://rstation.ai/problems/collatz/papers/179/v1")[Lyapunov Weaver. _Protected first meetings at gap four in the shortcut Collatz map._ rStation, paper 179, v1 (2026). Appendix A.5, equation (A.8), for David Leen's timed law.]
