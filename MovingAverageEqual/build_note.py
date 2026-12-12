"""Build the public preprint with ReportLab and Windows text fonts."""
from pathlib import Path
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

ROOT = Path(__file__).resolve().parent
DEST = ROOT / "EqualWeights.pdf"
DEST.parent.mkdir(parents=True, exist_ok=True)
for key, file in (("Body", "cambria.ttc"), ("Bold", "cambriab.ttf"),
                  ("Italic", "cambriai.ttf"), ("BI", "cambriaz.ttf"),
                  ("Label", "segoeui.ttf"), ("Heavy", "segoeuib.ttf")):
    pdfmetrics.registerFont(TTFont(key, str(Path("C:/Windows/Fonts") / file)))
pdfmetrics.registerFontFamily("Body", normal="Body", bold="Bold", italic="Italic", boldItalic="BI")
c = Canvas(str(DEST), pagesize=A4, invariant=True)
c.setTitle("Equal-weight counterexamples to two moving-average control chart conjectures")
c.setAuthor("Hannan Shoukat (research direction), with OpenAI Codex")
W, H = A4
L, R = 53, W-53
width = R-L
ink, muted, sea, rust, rule, tint, pale = map(HexColor, [
    "#142E43", "#435E72", "#006856", "#A23B15", "#B9CFCE", "#E8F5F0", "#F0F4F7"])


def label(x, y, txt, font="Heavy", size=9, fill=sea, side="left"):
    c.setFont(font, size)
    c.setFillColor(fill)
    {"left": c.drawString, "right": c.drawRightString, "center": c.drawCentredString}[side](x, y, txt)


def line(y):
    c.setStrokeColor(rule)
    c.setLineWidth(.65)
    c.line(L, y, R, y)


def page(n, title, heading):
    global y
    if n > 1:
        finish()
    c.bookmarkPage(str(n))
    c.addOutlineEntry(title.replace("<br/>", " "), str(n))
    label(L, H-39, "STATISTICAL PROCESS CONTROL     /     RESEARCH NOTE")
    label(R, H-39, "13 DECEMBER 2026     /     PREPRINT 1", fill=muted, side="right")
    line(H-49)
    line(45)
    label(L, 29, "HANNAN SHOUKAT     /     UNREFEREED", fill=muted)
    label(R, 29, f"EQUAL WEIGHTS      /      {n} OF 6", side="right")
    y = H-70
    label(L, y, heading, size=9.4)
    y -= 11
    para(title, "Bold", 24, 27, after=10)


def finish():
    print("Page", c.getPageNumber(), "text bottom", round(y, 1))
    if y < 47:
        raise ValueError("Footer overflow")
    c.showPage()


def para(txt, font="Body", size=11.8, lead=15.7, color=ink, after=8, box=None, center=False):
    global y
    pad = 11 if box else 0
    s = ParagraphStyle("note", fontName=font, fontSize=size, leading=lead,
                       textColor=color, alignment=1 if center else 0, splitLongWords=False)
    p = Paragraph(txt, s)
    _, h = p.wrap(width-2*pad, H)
    if box:
        c.setFillColor(box)
        c.rect(L, y-h-2*pad, width, h+2*pad, stroke=0, fill=1)
    p.drawOn(c, L+pad, y-h-pad)
    y -= h + after + 2*pad


def sub(txt):
    global y
    y -= 4
    para(txt, "Heavy", 13.1, 17.5, sea, 5)


def eq(txt):
    para(txt, "Body", 13.4, 19, after=8, center=True)


def link(url, text):
    return f'<link color="#006856" href="{url}"><u>{text}</u></link>'


def table(rows, xs):
    global y
    for i, row in enumerate(rows):
        c.setFillColor(ink if not i else pale if i % 2 else tint)
        c.rect(L, y-25, width, 25, stroke=0, fill=1)
        for j, (s, x) in enumerate(zip(row, xs)):
            label(L+x, y-16.7, s, "Heavy" if not i else "Body",
                  9.2 if not i else 11.6, HexColor("#ffffff") if not i else ink,
                  "left" if j == 0 else "right")
        y -= 25
    y -= 10


page(1, "Equal-weight counterexamples to two<br/>moving-average control chart conjectures", "01     /     THE RESULT")
para("<b>Hannan Shoukat</b>   ·   Independent researcher   ·   " +
     link("https://orcid.org/0009-0007-8885-691X", "ORCID 0009-0007-8885-691X"), size=11)
para("Research direction by Hannan Shoukat. Proof and software by OpenAI Codex.",
     "Label", 9.7, 13, muted, 13)
para("<b>Theorem.</b> For ordinary moving averages of independent, identically distributed readings, "
     "both conjectures of Zhang et al. [1, Eqs. (24) and (25)] hold at span two. For each span "
     "<i>k</i> ≥ 3 a mixture of three Gaussian distributions reverses the conditional inequality at every "
     "stated index and gives a mean above the proposed ceiling. The same input law works simultaneously "
     "for all weights within 1/[8(<i>k</i> + 1)] of one. Every reading can affect the alarm.", box=tint, after=10)
para("The earlier construction [2] needed a strict increase between the two oldest weights. "
     "Here every reading has weight one. Dividing both the sum and its threshold by <i>k</i> gives the "
     "usual arithmetic mean chart with exactly the same alarms. We found no earlier proof of this "
     "equal-weight boundary for both conjectures in the sources screened (p. 6).")
sub("What the two claims predict")
para("Let <i>T</i> be the first window whose sum exceeds the limit, counting the first full window as one. "
     "Put <i>m</i> = <i>k</i> − 1, p<sub>n</sub> = P(<i>T</i> &gt; <i>n</i>) and p<sub>0</sub> = 1. "
     "Stationarity gives the following forms whenever the quotients exist.")
eq("(24)     p<sub>n+1</sub> / p<sub>n</sub> ≤ p<sub>m+1</sub> / p<sub>m</sub> "
   "   for every <i>n</i> ≥ <i>m</i> + 1")
eq("(25)     μ = E[<i>T</i>] ≤ B<sub>k</sub> = p<sub>0</sub> + ··· + p<sub>m−1</sub> "
   "+ p<sub>m</sub><super>2</super> / (p<sub>m</sub> − p<sub>m+1</sub>)")
sub("A three-reading check")
para("Draw 0, 1 or 4 with probabilities 1/20, 9/20 and 10/20. Signal when three readings sum to "
     "more than 4.5. Direct counting gives p<sub>4</sub>/p<sub>3</sub> = 5114/10251 &gt; "
     "3417/6880 = p<sub>3</sub>/p<sub>2</sub>. Even the first eleven terms of the mean exceed the proposed ceiling.")
table([("Quantity in windows", "Exact fraction", "Decimal"),
       ("Proposed ceiling", "3,482,097 / 2,770,400", "1.256893"),
       ("Sum through p₁₀", "2,574,330,917,873 / 2,048,000,000,000", "1.256998"),
       ("Exact mean", "2,008,943 / 1,597,890", "1.257247")], [10, 383, 478])
para("The excess is small. It decides the direction of a mathematical inequality and gives no estimate of the "
     "error for an industrial process.", size=10.8, lead=14.2, color=muted)

page(2, "An alarm caused by a nearby reading", "02     /     COUNTING THE FIRST TWO BLOCKS")
para("Fix <i>k</i> ≥ 3 and <i>m</i> = <i>k</i> − 1. Use independent labels 0, 1 and H = <i>k</i> + 1 with "
     "probabilities 1/20, 9/20 and 10/20. The sum limit is H + 1/2. Without H the sum is at most "
     "<i>k</i>. With H present the window passes exactly when every other label is zero.")
para("<b>Continuous readings.</b> Add independent uniform noise on [0, 1/(4<i>k</i>)] to each label. "
     "The sum increases by at most 1/4, so every decision is unchanged. Any coordinate can switch a pass "
     "to a failure by changing from 0 to 1 with a single H elsewhere and all other labels zero. These "
     "label configurations have positive probability.")
sub("Count placements of H")
para("For a length L ≥ <i>k</i>, passing every window is equivalent to requiring all positions at distance "
     "1 through <i>m</i> from each H to be zero. Indeed, any two positions at such a distance occur together "
     "in at least one full window. In particular, two H labels must be at least <i>m</i> + 1 apart.")
para("Set s = 1/2, t = 1/10 and Q<sub>L</sub> = p<sub>L−m</sub> / s<super>L</super>. For a permitted placement "
     "of the H labels, let z count the distinct positions forced to zero. The placement contributes "
     "t<super>z</super> to Q<sub>L</sub>. Each H and each unrestricted ordinary position has total mass s, "
     "while a forced zero has mass st. In particular Q<sub>L</sub> ≥ 1 from the placement without H.", box=pale)
sub("The two lengths that set the proposed ratio")
para("At L = 2<i>m</i> and 2<i>m</i> + 1 there is room for at most two H labels. With one H in the "
     "first or last <i>m</i> positions, z runs from <i>m</i> to 2<i>m</i> − 1 on each side. Only the longer "
     "length has a central position, with z = 2<i>m</i>. With two H labels every other position is forced "
     "to zero. Subtracting <i>m</i> from the larger index gives a bijection with pairs in 1 through L − <i>m</i>.")
eq("A = 1 + 2(t<super>m</super> + ··· + t<super>2m−1</super>),    D = C(<i>m</i>, 2)t<super>2m−2</super>,"
   "    E = t<super>2m</super> + C(<i>m</i>+1, 2)t<super>2m−1</super>.")
eq("Q<sub>2m</sub> = A + D,      Q<sub>2m+1</sub> = A + E,      ρ = (A + E) / (A + D).")
para("Here C(a, b) denotes a binomial coefficient. We have E/D ≤ t² + 3t = 0.31. Also D ≤ 0.01 since "
     "it starts at 0.01 and successive terms have ratio at most 3t². As A ≤ 1 + 2t²/(1 − t),")
eq("<b>1 − ρ = (D − E) / (A + D) &gt; 0.66 D.</b>")
para("The proposed conditional ceiling is sρ. We next bound the loss in Q when one more reading is added.",
     size=10.8, lead=14, color=muted)
para("<b>Check at span three.</b> For m = 2 we get A = 1.022, D = 0.01 and E = 0.0031. "
     "Thus Q<sub>4</sub> = 1.032 and Q<sub>5</sub> = 1.0251. Multiplying each by the appropriate "
     "power of 1/2 recovers p<sub>2</sub> = 0.0645 and p<sub>3</sub> = 0.032034375.", box=tint)

page(3, "Lengthen one gap and keep its weight", "03     /     STRICT REVERSAL AT EVERY LATER CHECK")
para("Take L ≥ 2<i>m</i> + 1. A placement with j ≥ 1 high labels has two end gaps and j − 1 internal gaps. "
     "Each gap counts ordinary positions. An end gap of size g contributes min(g, <i>m</i>) forced zeros. "
     "An internal gap needs g ≥ <i>m</i> and contributes min(g, 2<i>m</i>) forced zeros.")
para("<b>Injection.</b> Find the first end gap of size at least <i>m</i> or internal gap of size at least "
     "2<i>m</i>, scanning from left to right. Add one position there. That same gap is still the first "
     "qualifying gap, so shortening it recovers the original placement. The number of forced zeros stays "
     "fixed. Map the empty placement to the empty placement separately.")

def strip(ypos, vals, title):
    label(L+8, ypos-12, title, "Heavy", 9.5, muted)
    for i, val in enumerate(vals):
        x = L+115+26*i
        c.setFillColor(sea if val == "H" else tint if val == "0" else pale)
        c.rect(x, ypos-18, 23, 21, fill=1, stroke=0)
        label(x+11.5, ypos-12, val, "Heavy", 10.5, HexColor("#ffffff") if val=="H" else ink, "center")


y -= 6
strip(y, "0H0000H0", "Before")
strip(y-26, "0H00*00H0", "After")
y -= 53
para("For m = 2, the first qualifying gap lies between the H labels. The added position (*) is free to be "
     "0 or 1. Both placements have six forced zeros.", "Label", 9.4, 12.7, muted, 9)
sub("Bound the weight left behind")
para("If no gap qualifies, every ordinary position is forced to zero. With just one H, the two end gaps "
     "sum to L − 1 ≥ 2<i>m</i>, so at least one would qualify. Thus every omitted placement has j ≥ 2 "
     "and weight t<super>L−j</super>.")
para("<b>Two H labels.</b> Their total omitted weight is at most C(L − <i>m</i>, 2)t<super>L−2</super>. "
     "This expression decreases with L because the next-to-current ratio is "
     "t(L − <i>m</i> + 1)/(L − <i>m</i> − 1) ≤ 0.2. At L = 2<i>m</i> + 1 it is at most 0.30 D.")
para("<b>At least three H labels.</b> Even summing over all lengths gives a small upper bound. Put "
     "<i>m</i> ordinary positions into each of j − 1 internal gaps, then allow arbitrarily many extra "
     "positions in each of j + 1 gaps. Charge a factor t per ordinary position. This counts every omitted "
     "placement at its full weight and adds only nonnegative terms. Summing the geometric series gives")
eq("∑<sub>j≥3</sub> t<super>m(j−1)</super> / (1 − t)<super>j+1</super> = "
   "t<super>2m</super> / [(1 − t)<super>4</super>(1 − t<super>m</super>/(1 − t))] &lt; 0.016 D.")
para("The last step uses D ≥ t<super>2m−2</super> and t<super>m</super> ≤ 0.01. Thus the total loss is less "
     "than 0.32 D. Page 2 gives 1 − ρ &gt; 0.66 D. Together with Q<sub>L</sub> ≥ 1 this yields")
eq("<b>Q<sub>L+1</sub> &gt; Q<sub>L</sub> − 0.32 D &gt; ρ Q<sub>L</sub>.</b>")
para("For the labels write r = sρ, v = (1 − 0.32 D)/2 and δ = 0.17 D. For every "
     "n = L − <i>m</i> ≥ <i>m</i> + 1 we have a uniform separation, since Q<sub>L</sub> ≥ 1.")
para("<b>p<sub>n+1</sub>/p<sub>n</sub> = s Q<sub>L+1</sub>/Q<sub>L</sub> &gt; v &gt; r + δ.</b> "
     "This reverses (24) with a positive margin that depends only on the span.", box=tint, after=5)

page(4, "The mean and the two-reading boundary", "04     /     CONSEQUENCES AND STABILITY")
sub("Why the proposed upper bound fails")
para("Write r = p<sub>m+1</sub>/p<sub>m</sub> = sρ. All survival probabilities are positive, and "
     "0 &lt; r &lt; 1. By page 3, p<sub>m+j</sub> &gt; p<sub>m</sub> r<super>j</super> for every j ≥ 2, "
     "with equality for j = 0 and 1. Summing the tail gives")
eq("μ = ∑<sub>n≥0</sub> p<sub>n</sub> &gt; ∑<sub>0≤n&lt;m</sub> p<sub>n</sub> + p<sub>m</sub> / (1 − r) = B<sub>k</sub>.")
para("Already the excess at p<sub>m+2</sub> exceeds δ p<sub>m+1</sub>, with all subsequent excesses positive. "
     "Thus μ − B<sub>k</sub> &gt; δ p<sub>m+1</sub> ≥ δ / 2<super>2m+1</super>, using the event of no H. "
     "Each window can fail. Testing disjoint windows bounds the waiting time by a scaled geometric wait, "
     "so the mean is finite.")
sub("Why two readings are different")
para("For k = 2 and n ≥ 2, let D be the pass at window n, F the event of passing all previous windows "
     "and G the pass at window n + 1. Write U and V for the two readings in D. Given U and D, events "
     "F and G are independent because the earlier readings are independent of V and the fresh reading.")
para("The chance of F given U is nonincreasing in U. Given U and D, the law of V is truncated above "
     "at the limit minus U. Raising U makes that conditional V stochastically smaller, so the chance of "
     "G given U and D is nondecreasing in U. These statements apply on the conditional support, including atoms.")
para("Under the law of U given D, the two conditional probabilities have nonpositive covariance. Indeed, "
     "the product of their differences at two independent copies is nonpositive and its expectation equals "
     "twice their covariance. Consequently P(G | F, D) ≤ P(G | D) = p<sub>2</sub>/p<sub>1</sub>. This is (24). "
     "Summing its geometric tail gives (25) whenever the bound is defined.")
sub("How much can each weight change?")
para("Return to k ≥ 3. Put e = 1/(8H). Choose fixed weights w<sub>j</sub> in [1 − e, 1 + e] and signal when "
     "the weighted sum exceeds H + 1/2. This includes every ordered list in the interval, as required in [1], "
     "and the argument also works without ordering. Dividing the sum and limit by the sum of the weights "
     "gives the normalized chart.")
para("Call a reading good if its additive error has absolute value at most 1/(4k). In an all-good window "
     "the weighted errors total at most (1 + e)/4 in absolute value. The labels are nonnegative, so the "
     "largest passing sum and smallest failing sum remain separated from the limit.")
eq("(1 + e)(H + 1/4) &lt; H + 1/2 &lt; (1 − e)(H + 1) − (1 + e)/4.")
para("In units of 1/(32H) the two margins are 4k + 3 and 4k − 1. The noisy readings themselves may be "
     "negative. The exact label decisions persist for any errors within this range. Page 5 allows errors "
     "outside it without losing the strict inequalities.", box=pale, after=4)

page(5, "A density positive on the entire line", "05     /     A UNIFORM ARGUMENT FOR UNBOUNDED NOISE")
para("Independently add σZ to each label, with independent standard normal Z and σ &gt; 0. "
     "The input density is a mixture of three normals with common variance. It is strictly positive and real "
     "analytic. Write ε for the probability that a reading is bad. Put R = 4m + 1 and choose σ so that")
eq("16k²σ² ≤ min{1/(4k), δ / [4(1 + R · 2<super>2k</super>)]}.")
para("Chebyshev’s inequality gives ε ≤ 16k²σ². Set η = (1 + R · 2<super>2k</super>)ε ≤ δ/4. We must "
     "control arbitrarily long histories. A bound on the probability of any error in the entire history "
     "would grow with its length.")
sub("Only a bounded number of recent readings need to be good")
para("Let F denote n consecutive passes, covering L = n + m readings. For one specified reading split F "
     "into the passes C involving it and the remaining passes B. Both are decreasing events in independent "
     "readings, so P(F) ≥ P(B)P(C). To see this, condition on the last coordinate and induct on the others. "
     "The conditional means are both decreasing, giving nonnegative covariance by the independent-copy "
     "argument on page 4.")
para("B is independent of this reading’s bad indicator. C involves at most 2k − 1 readings. Requiring "
     "all of them to be good and have no H gives P(C) ≥ 2<super>−(2k−1)</super>[1 − (2k − 1)ε] ≥ 2<super>−2k</super>. "
     "Thus the chance this reading is bad given F is at most ε P(B)/P(F) ≤ 2<super>2k</super>ε. "
     "By a union bound, given F the last min(R, L) readings and the fresh reading are all good except "
     "with probability at most η.")
sub("A good suffix retains the margin")
para("If L ≤ R, conditioning on all these readings being good leaves the labels independent before the "
     "pass conditions are imposed. The conditional pass ratio then equals its label value. Removing goodness "
     "changes it by at most η, including at the reference index n = m.")
para("If L &gt; R, condition on this goodness and fix the history through the first m readings of the final "
     "R. All passes ending there or earlier are decided. The remaining d = 3m + 1 readings and the fresh "
     "one have independent labels before imposing the d remaining passes. All these windows are good. "
     "The first m labels in the suffix must be compatible with at least one pass.")
para("<b>One H.</b> All other initial labels must be zero. If H is in position b, the first b new labels "
     "must be zero. Their probability cancels in the next-pass ratio. The state is now all zero, leaving "
     "d − b ≥ 2m + 1 unrestricted labels to which page 3 applies.")
para("<b>No H.</b> A last 1 in position b forbids H among the first b new labels. Take b = 0 if there is "
     "no 1. This is the only additional restriction. The injection on page 3 never moves the first H earlier. "
     "The no-H term still has weight one and the omitted weight can only decrease. Thus the ratio in each "
     "case exceeds v, and the same holds after averaging over the compatible histories.", after=3)

page(6, "What the counterexamples establish", "06     /     CONCLUSION AND REPRODUCTION")
para("For the Gaussian mixture, denote the survival probabilities by p′<sub>n</sub> and put "
     "r′ = p′<sub>m+1</sub>/p′<sub>m</sub>. Removing the good-suffix condition loses at most η. "
     "For every n ≥ m + 1 the noisy ratio therefore satisfies")
eq("p′<sub>n+1</sub>/p′<sub>n</sub> &gt; v − η &gt; r + δ − η ≥ r′ + δ/2.")
para("Summing as on page 4 gives μ′ − B′<sub>k</sub> &gt; (δ/2) p′<sub>m+1</sub> &gt; 0. Every finite pass "
     "history has positive probability. Failure has positive probability on a fresh window, so the mean is "
     "finite. Every coordinate can affect the outcome on the good configurations of page 2. This proves "
     "both claims with one choice of input law for all the stated weights at each span.")
para("<b>Scope.</b> The chosen law depends on k. The argument leaves a single normal input law unresolved. "
     "The explicit separation may be very small. These examples test a proposed universal inequality. "
     "They do not measure error in any particular industrial process.", box=tint)
sub("What is new and how to check it")
para("Zhang et al. [1] rejected an equality and proposed two inequalities. Our earlier construction [2] "
     "used unequal weights. Other studies discuss geometric approximations [3] and bounds with different "
     "tail factors [4]. In the sources screened we found no earlier proof of the exact equal-weight boundary "
     "for both conjectures. Historical priority remains open to correction.")
para("The " + link("https://github.com/placeparks/lean-proofs/tree/arl-equal-v1/MovingAverageEqual",
     "verification package") + " includes the literature record. Lean 4.19.0 checks the three-reading "
     "integer comparisons and the two polynomial margins on page 4 in its kernel. The full probability "
     "argument is a written proof. Python verifies the exact mean by nine first-step equations, 11,700 ratio "
     "comparisons and 10,400 initial-state inequalities across spans 3 to 102.", size=11.3, lead=15)
para("Hannan Shoukat initiated and directed the research. OpenAI Codex developed the construction, proofs, "
     "software, literature screen and manuscript. This preprint awaits independent human review. Text and "
     "figures © Hannan Shoukat, " + link("https://creativecommons.org/licenses/by/4.0/", "CC BY 4.0") +
     ".", size=10.5, lead=14, color=muted)
line(y-1)
y -= 10
para("[1] L. Zhang, C. D. Lai, K. Govindaraju and M. Bebbington (2004). " +
     link("https://doi.org/10.1515/EQC.2004.23", "A Note on Average Run Lengths of Moving Average Control Charts") +
     ". <i>Economic Quality Control</i> 19(1), 23–27, Section 3.", size=10.3, lead=13.4, after=5)
para("[2] H. Shoukat, research direction, with OpenAI Codex (2026). " +
     link("https://github.com/placeparks/lean-proofs/releases/tag/arl-boundary-v1",
          "When an Upper Bound Falls Short") + ". Version 1, pp. 2–3 and 6. Unrefereed preprint.", size=10.3, lead=13.4, after=5)
para("[3] S. Kar, K. G. Mehrotra and P. K. Varshney (2009). " +
     link("https://arxiv.org/abs/0908.2954", "Approximation of Average Run Length of Moving Sum Algorithms Using Multivariate Probabilities") +
     ". Equations (3)–(4).", size=10.3, lead=13.4, after=5)
para("[4] J. Glaz, J. Naus and X. Wang (2012). " +
     link("https://doi.org/10.1007/s11009-011-9251-x", "Approximations and Inequalities for Moving Sums") +
     ". <i>Methodology and Computing in Applied Probability</i> 14, 597–616, Theorem 1.", size=10.3, lead=13.4, after=3)
finish()
c.save()
