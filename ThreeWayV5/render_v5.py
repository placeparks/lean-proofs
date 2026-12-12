"""Render the version 5 manuscript with embedded text fonts."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from reportlab.lib.colors import HexColor as color
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont

for key, face in [('Text','times'),('Strong','timesbd'),('Em','timesi'),
                  ('BI','timesbi'),('Sans','calibri'),('Label','calibrib')]:
    fm.registerFont(TTFont(key, 'C:/Windows/Fonts/'+face+'.ttf'))
fm.registerFontFamily('Text',normal='Text',bold='Strong',italic='Em',boldItalic='BI')
out=Path('output/pdf/ThreeWay-v5.pdf')
out.parent.mkdir(parents=True,exist_ok=True)
c=Canvas(str(out),pagesize=(595,842),pageCompression=1)
title='The Smallest Dominated Non-ANN Three-Way Partition Has 11 Items'
c.setTitle(title)
c.setAuthor('Hannan Shoukat')
c.setSubject('Three-way partitioning, midpoint uniqueness and sharp bounds on group sizes for a fixed start')
c.setCreator('Hannan Shoukat with OpenAI Codex assistance')
c.setKeywords('combinatorics, number partitioning, Lean 4, ORCID 0009-0007-8885-691X, version 5')
doi='10.5281/zenodo.25130381'
orc='0009-0007-8885-691X'
repo='https://github.com/placeparks/lean-proofs/tree/three-way-v5/ThreeWayV5'
mse='https://math.stackexchange.com/questions/5137610'
license_url='https://creativecommons.org/licenses/by/4.0/'
navy='#142D44'
teal='#00665D'
muted='#425C70'
def label(x,y,t,size=10,font='Label',col=navy,align='left',url=None):
    c.setFillColor(color(col));c.setFont(font,size)
    w=fm.stringWidth(t,font,size)
    x=x-({'left':0,'right':1,'center':.5}[align]*w)
    assert x>38 and x+w<557, (t,x,w)
    c.drawString(x,y,t)
    if url: c.linkURL(url,(x,y-2,x+w,y+size),relative=0,thickness=0)
def rule(y):
    c.setStrokeColor(color('#ABC7CB'));c.setLineWidth(.6);c.line(49,y,546,y)
def page(n,t):
    global y
    label(49,801,'DISCRETE MATHEMATICS     /     '+t,9.8,'Label',teal)
    label(546,801,'PREPRINT     /     V5     /     12 DEC 2026',9.8,'Label',muted,'right')
    rule(789);rule(51)
    label(49,32,'Hannan Shoukat',9.8,'Label',navy,url='https://orcid.org/'+orc)
    label(202,32,'Archived v4  /  '+doi,9.8,'Sans',teal,url='https://doi.org/'+doi)
    label(546,32,f'UNREFEREED       /       {n}   OF   6',9.2,'Label',muted,'right')
    c.bookmarkPage('p'+str(n));c.addOutlineEntry(t.title(),'p'+str(n))
    y=771
def end():
    print('page',c.getPageNumber(),'bottom',round(y,1))
    assert y>53
    c.showPage()
def heading(t):
    global y
    y-=18;label(49,y,t,19.5,'Strong');y-=11
def sub(t):
    global y
    y-=17;label(49,y,t,13,'Label',teal);y-=7
def txt(t,size=11.6,leading=15,gap=7):
    global y
    p=Paragraph(t,ParagraphStyle('body',fontName='Text',fontSize=size,leading=leading,
                 textColor=color(navy),splitLongWords=0,spaceBefore=0,spaceAfter=0))
    y-=p.wrap(497,850)[1];p.drawOn(c,49,y);y-=gap
def formula(t):
    global y
    y-=17;label(297.5,y,t,12.25,'Strong',teal,'center');y-=11
def table(rows,widths,h=18,small=10.9):
    global y
    assert sum(widths)==497
    for i,row in enumerate(rows):
        c.setFillColor(color(navy if not i else '#E8F4F2' if i%2 else '#F3F6F9'))
        c.rect(49,y-h,497,h,fill=1,stroke=0)
        pos=49
        assert len(row)==len(widths)
        for t,w in zip(row,widths):
            t=str(t).replace('-','−') if isinstance(t,int) else t
            font='Label' if i==0 else 'Sans'
            assert fm.stringWidth(t,font,small)<w-4,(t,w)
            label(pos+w/2,y-h/2-small*.32,t,small,font,'#FFFFFF' if i==0 else navy,'center')
            pos+=w
        y-=h
    y-=9
def link(url,caption):
    return f'<link href="{url}" color="{teal}"><u>{caption}</u></link>'
P='AABCCCCCBCB'
Q='XYZXYZYXZYZ'
def counts(word,key):
    return tuple(word.count(s) for s in key)
def gap(t):return max(t)-min(t)

page(1,'THE THRESHOLD')
label(49,750,'The Smallest Dominated Non-ANN',25,'Strong')
label(49,722,'Three-Way Partition Has 11 Items',25,'Strong')
label(49,697,'Hannan Shoukat',12,'Label',teal)
label(150,697,'ORCID '+orc,10.5,'Sans',teal,url='https://orcid.org/'+orc)
label(546,697,'Version 5',10,'Label',teal,'right')
y=685

txt('<b>Abstract.</b> Fix two assignments of ordered positive weights to three blocks. Can the second always have at most the spread of the first even though each earlier block of the first can weigh less than each later one? We prove that this is possible exactly from eleven items onward. A linear bound with a uniquely determined midpoint weight certifies the construction. A finite list of integer witnesses excludes every smaller candidate. For the fixed eleven-item start, we also determine the best uniform bound on the difference in block sizes from item twelve onward.')
sub('1    Definitions and theorem')
txt('Take real weights x<sub>1</sub> ≥ … ≥ x<sub>n</sub> &gt; 0, allowing ties, with n ≥ 4. A partition P assigns each index to one of three nonempty blocks. Number the blocks by their first appearance. Write S<sub>i</sub>(P,x) for the sum of the weights assigned to block i. The spread is',leading=17)
formula('J(P,x) = maxᵢ Sᵢ(P,x) − minᵢ Sᵢ(P,x).')
txt('For i &lt; j, the difference S<sub>i</sub> − S<sub>j</sub> is assuredly nonnegative (ANN) if it is nonnegative for every allowed input. P is <b>non-ANN</b> if for each of the three pairs i &lt; j some input makes S<sub>i</sub> &lt; S<sub>j</sub>. The input may depend on the pair. A distinct Q <b>dominates</b> P if J(Q,x) ≤ J(P,x) for every allowed x. Q may itself have an ANN difference.',leading=17)
txt('<b>Theorem.</b> A dominated non-ANN partition exists if and only if n ≥ 11. The threshold is the same for positive integer and positive real weights.')
txt('The construction on page 2 gives n = 11. Section 2 explains the role of the midpoint. Section 3 extends the construction to every larger size. Section 4 rules out smaller sizes, and §5 describes the formal statements and their interpretation.')
sub('What the threshold adds')
txt('In '+link(mse,'F. Cameron’s original discussion')+', '+link(mse+'#comment11110453_5137610','vengy gave a 17-item counterexample')+'. This already refuted the conjecture. '+link(mse+'#comment11112913_5137610','Cameron then asked about sizes 13 to 16')+'. Our construction covers that interval and reaches 11. The exclusion below 11 establishes minimality. We make no claim of historical priority.')
txt('The discussion reports checks through 12. A sufficient test there requires a fixed original difference to bound each competing difference. Section 2 gives two positive inputs showing why that stronger test misses our example. We do not assume how the earlier checks were implemented.')
sub('Method and provenance')
txt('The existence proof uses linear inequalities on prefixes. The lower bound uses exhaustive enumeration with explicit witnesses, checked in Lean 4.19.0. The accompanying script replay_v5.py reads those witnesses directly. Section 5 details the computational assumptions and the respective contributions of Shoukat and OpenAI Codex.',11.2,14)
end()

page(2,'THE ELEVEN-ITEM EXAMPLE')
heading('1.1    A certificate for eleven items')
txt('Each letter below assigns the next weight. We suppress x in J(P,x) and J(Q,x) when the weights are understood. Use the letters also for the corresponding sums. With unit weights, P has sums (2, 3, 6), witnessing all three reversals. Q has sums (3, 4, 4).')
table([['Position']+list(range(1,12)),['P']+list(P),['Q']+list(Q)],[79]+[38]*11,16.5)
txt('Let <i>e</i><sub>k</sub> have ones in the first <i>k</i> positions and zeros thereafter. Every ordered input is the sum of (<i>x</i><sub>k</sub> − <i>x</i><sub>k+1</sub>)<i>e</i><sub>k</sub> over <i>k</i> = 1 to <i>n</i>, with <i>x</i><sub>n+1</sub> = 0. The coefficients are nonnegative. Set U = A − B and V = (A + C)/2 − B. Both are at most J(P), since V averages A − B and C − B.',leading=17)
sub('Reading the table')
txt('On a prefix indicator, each block sum is the number of occurrences of its letter in the prefix. For example, at k = 7 the words begin AABCCCC and XYZXYZY. The counts are (2, 1, 4) and (2, 3, 2), giving U = 1, 2V = 4 and the last three entries 0, 1, 1. We double V to display integers.')
rows=[['Prefix k','U','2V','X − Z','Y − X','Y − Z']]
for k in range(1,12):
    a,b,d=counts(P[:k],'ABC');x,y1,z=counts(Q[:k],'XYZ')
    rows.append([k,a-b,a+d-2*b,x-z,y1-x,y1-z])
table(rows,[87,70,70,90,90,90],18,10.8)
txt('The rows give <b>Y ≥ Z, X − Z ≤ U, Y − X ≤ V and Y − Z ≤ V</b>. These four linear inequalities extend to all inputs. As Y ≥ Z, the spread J(Q) equals max(X − Z, Y − X, Y − Z). Each term is at most J(P), proving domination. Q is itself ANN.')
sub('A positive input with unequal weights')
txt('Take seven weights equal to 3 followed by four equal to 1. This is twice the seventh prefix indicator plus the full indicator. Thus P has sums (6, 5, 14) and Q has (7, 10, 8). The spreads are 9 and 3. Here U = 1 and V = 5. The three differences for Q are −1, 3 and 2, bounded respectively by 1, 5 and 5.')
txt('A short prefix contains zeros. It serves as a building block for linear inequalities. The range itself is nonlinear, so comparing the ranges on individual prefixes alone would leave a gap in the argument.')
end()

page(3,'THE MIDPOINT')
heading('2    Why the midpoint is forced')
txt('The table uses the average of two signed differences. Could one fixed difference alone replace this average? Could a different weighting work? The eleven-item example answers both questions.')
sub('The single-difference test')
txt('On the all-ones input, Y − X = 1. Only B − A, C − A and C − B can reach 1 among the six signed differences of the original groups. On prefix 3 these three differences are −1, −2 and −1 while Y − X = 0. One can also use strictly positive inputs throughout.')
table([['Weights','P sums','Q sums','Y − X','B − A','C − A','C − B'],
       ['All ones','2, 3, 6','3, 4, 4',1,1,4,3],['First 3 fours, rest ones','8, 6, 6','6, 7, 7',1,-2,-2,0]],
       [132,65,65,58,59,59,59],22,10.6)
txt('Hence no single original signed difference bounds Y − X everywhere. This illustrates why a sufficient test in the original discussion can miss a pair that satisfies the definition of domination.')
sub('Proposition 1    A unique weight')
txt('Consider V(λ) = λA + (1 − λ)C − B, for 0 ≤ λ ≤ 1. If the same weight bounds both Y − X and Y − Z above on all eleven prefixes, then λ = 1/2. Conversely this weight works by §1.')
txt('<b>Proof.</b> Prefix 2 has counts (2, 0, 0) and Y − Z = 1. Prefix 11 has (2, 3, 6) and Y − X = 1. The two constraints give')
formula('1 ≤ 2λ                 and                 1 ≤ 3 − 4λ.')
txt('The first requires λ ≥ 1/2 and the second λ ≤ 1/2. At this weight Y − X attains its bound exactly on prefixes 3 and 11, and Y − Z on 2, 3 and 5. On prefix 5 the equality for Y − Z holds for every λ because A = C.')
sub('Proposition 2    Uniqueness among linear forms')
txt('Let F(A, B, C) = aA + bB + cC be bounded above by the range on <i>every</i> nonnegative triple. If Y − X ≤ F on the eleven prefixes, then F = V. Conversely, V works for both differences.')
txt('<b>Proof.</b> Prefixes 3 and 11 give F(2, 1, 0) ≥ 0 and F(2, 3, 6) ≥ 1. Linearity and the range bound imply')
formula('1 ≤ 2F(2, 1, 0) + F(2, 3, 6) = F(6, 5, 6) ≤ 1.')
txt('Thus F(2, 1, 0) = 0. Since (6, 5, 6) = 5(1, 1, 1) + (1, 0, 1), equality requires both upper bounds to hold tightly. Thus F(1, 1, 1) = 0 and F(1, 0, 1) = 1. Hence a + c = 1, b = −1 and 2a + b = 0. Solving these three equations gives a = c = 1/2 as claimed.')
sub('A continuous interpretation')
txt('Suppose A ≥ B ≥ C and transfer an amount t from A to C. Write s = |(A − C)/2 − t| and e = |B − (A + C)/2|. The moved sums lie at distance s on either side of their midpoint. The range is s + max(s, e), with minimum e at t = (A − C)/2. This motivates the average. The discrete argument imposes no order on the three sums.')
end()

page(4,'BALANCED CONTINUATIONS')
heading('3    A sharp bound on group sizes')
txt('Keep the first eleven assignments in §1. The earlier continuation added ACC repeatedly to P and XYZ to Q. It preserved domination, but B received no more items. How small can we keep the difference between the largest and smallest group sizes in P while retaining domination at every length?')
sub('Proposition 3    A gap of three from item 12 onward')
txt('Add AAB once to P and repeat ACB thereafter. Repeat XYZ in Q. For every length n ≥ 12, P remains non-ANN and Q dominates P. The group-size gaps are at most three in P and one in Q. Three is the least possible uniform bound for P with its first eleven assignments fixed.')
table([['Group assignment','First 11','12 to 14','15 to 17','18 to 20','Then repeat'],
       ['P',P,'AAB','ACB','ACB','ACB'],['Q',Q,'XYZ','XYZ','XYZ','XYZ']],
       [105,110,67,67,67,81],21)
sub('Preserving the inequalities')
txt('<b>Proof.</b> First repeat ACB in P from item 12. On a prefix indicator, every full triple adds one to each count in both assignments. All the differences in §1, including V, are therefore periodic. The two intermediate prefixes have (U, V) equal to (0, 3/2) and (0, 2). The corresponding triples (X − Z, Y − X, Y − Z) are (0, 0, 0) and (0, 1, 1). Both pass all four tests. The prefix decomposition gives domination at every length.')
txt('Now change the first ACB to AAB. <b>Only item 13 moves</b>, from C to A. At length 12 nothing changes. At each longer length write w = <i>x</i><sub>13</sub>. The old sums become (A + w, B, C − w), so')
formula('U′ = U + w,                 V′ = ((A + w) + (C − w))/2 − B = V.')
txt('The bound on X − Z increases by w, the bounds involving V stay fixed, and Q is unchanged. Thus the four inequalities still hold for every admissible list of weights.')
sub('Counting items and witnessing reversals')
rows=[['Items','P counts','Q counts','P gap','Q gap']]
for k in range(12,18):
    v=counts((P+'AABACB')[:k],'ABC');s=counts((Q+'XYZXYZ')[:k],'XYZ')
    rows.append([k,', '.join(map(str,v)),', '.join(map(str,s)),gap(v),gap(s)])
table(rows,[75,129,129,82,82],18.5)
txt('At length 17 every count has increased by one relative to length 14. From length 14 the gaps repeat as 2, 2, 3 for P and 1, 0, 1 for Q. The table concerns the <i>number</i> of items in each group.')
txt('For simultaneous reversals, give the first eleven items weight 3 and the rest weight 1. P has sums (7, 9, 18), (8, 9, 18) and (8, 10, 18) at lengths 12, 13 and 14. Every complete ACB adds one to each sum. Partial triples add (1, 0, 0) or (1, 0, 1). In all cases A &lt; B &lt; C.')
txt('<b>Optimality for this start.</b> C already contains six items. At lengths 12 and 13, A and B together contain at most seven, so one contains at most three. The gap must reach three even without requiring domination.')
end()


page(5,'FINITE EXCLUSION')
heading('4    Why fewer than eleven items cannot work')
sub('Enumerating every candidate')
txt('Give the blocks labels 0, 1, 2 in order of first occurrence. Every partition has exactly one word starting with 0, using all three labels, with 1 appearing before 2. Inclusion–exclusion gives (3ⁿ − 3 · 2ⁿ + 3)/6 words. The numerator counts all assignments using all labels, and each partition has six labelings.')
txt('Let c(i,k) count label i in the first k positions of P. The difference of sums for i &lt; j is a nonnegative combination of c(i,k) − c(j,k) by page 2. A reversal requires a negative count difference for at least one prefix. Conversely, when that difference is negative, multiplying the prefix by n + 1 and adding one everywhere gives a positive input with difference at most −(n + 1) + n = −1.')
sub('Search and stopping rule')
txt('For each n from 4 through 10, let W be the canonical words. In the pseudocode R(P,u) is the spread computed on u, allowing zeros. The order of the prefix lengths avoids duplicate sums, and repetitions are allowed.')
for indent,line in [(0,'E ← words P in W with a reversed prefix count for each earlier/later pair'),
 (0,'L ← all (P, Q) with P in E and Q in W different from P'),
 (0,'For r = 1, …, 9, while L is nonempty'),
 (1,'For each nondecreasing r-tuple of prefix lengths in {1, …, n}'),
 (2,'u ← sum of the indicated prefix vectors'),
 (2,'Retain in L only pairs with R(Q,u) ≤ R(P,u). Stop if L is empty.')]:
    y-=16
    label(58+indent*20,y,line,11.3,'Sans',teal)
y-=9
txt('Every deletion has an integer gap of at least one. Put x = 21u + 1, adding one to every entry. Each block sum increases from its scaled value by its block size, between 0 and n. The maximum and minimum each increase by at most n, so the spread changes from 21R by at most n. Thus')
formula('J(Q,x) − J(P,x) ≥ 21(R(Q,u) − R(P,u)) − 2n ≥ 1.')
txt('All distinct Q are tested, including ANN words. A dominating pair would survive every deletion. An empty list proves exclusion. A nonempty list at the search limit would be inconclusive. Seven rounds happened to suffice for n = 10.')
rows=[['n','Words','Eligible P','Initial pairs','Lean inputs','Survivors']]
for i,(m,e,t) in enumerate([(6,0,0),(25,1,6),(90,6,16),(301,25,31),(966,100,63),(3025,370,106),(9330,1289,181)],4):
    rows.append([i,f'{m:,}',f'{e:,}',f'{e*(m-1):,}',t,0])
table(rows,[43,78,87,110,99,80],17)
txt('At n = 10 the surviving counts by round were 874,935, 74,899, 8,251, 1,022, 109, 11 and 0. The Lean inputs are retained positive witnesses. A single input can exclude many pairs.',11.3,14)
txt('<b>Example.</b> For P = 01221 and Q = 01212, take u = (2, 2, 1, 1, 0). Their sums are (2, 2, 2) and (2, 3, 1). On x = (43, 43, 22, 22, 1) the spreads are 1 and 42. This deletes the pair.',11.3,14)
end()

page(6,'VERIFICATION AND SOURCES')
heading('5    What the formal checks establish')
sub('Integer inputs')
txt('The two threshold statements below are in namespace ThreeWay. The first uses positive integer inputs, with ties allowed. The second uses digit sequences. Both require distinct valid words, three reversals for P and domination by Q.')
for line in ['theorem threshold (n : Nat) : counterexample n ↔ 11 ≤ n','theorem realThreshold (n : Nat) : realCounterexample n ↔ 11 ≤ n']:
    y-=17
    label(59,y,line,11.7,'Text',teal)
y-=10
txt('ThreeWay.lean stores words in reverse order. For each size, inputs filters the rows in tests4 through tests10 for positivity and order. The function check tests coverage of all eligible pairs. In each row index zero is unused. A pair fails if Q has a larger spread on at least one row. The theorem exclude converts coverage into nonexistence. This needs no trust in the Python selection of rows. The finite checks use native_decide and therefore trust the Lean compiler via Lean.ofReduceBool.')
sub('From digit sequences to ordinary real numbers')
txt('ThreeWayReal.lean uses a numerator d at precision m for each weight. The next numerator is 2d or 2d + 1. The intervals [d/2ᵐ, (d + 1)/2ᵐ] are nested and shrink to one point. Ordered numerators give ordered limits. Eventual positivity gives a positive lower endpoint at some precision. Conversely, rounding each scaled real weight down gives such a sequence.')
txt('In units of 2⁻ᵐ a block total differs from its scaled limit by at most n, a spread by at most 2n and a difference of spreads by at most 4n. Thus a strictly positive limiting gap eventually exceeds any fixed error budget in these units. A zero or negative gap cannot do so. This explains the predicate strict, including ties. A sufficiently fine row witnesses each strict violation with positive integers. Conversely, scaling integer weights by 2ᵐ embeds them exactly.')
txt('Lean proves the equivalence for the encoded inputs. The nested-interval interpretation above is a mathematical argument outside Lean. The midpoint file checks Proposition 1 and necessity in Proposition 2 for rational coefficients. Section 2 proves the real statements. The midpoint and continuation files use no native evaluation.')
sub('Relation to other objectives')
txt('Zhang, Mouratidis and Pang ('+link('https://ijcai.org/proceedings/2011/122','IJCAI 2011')+') minimize spread for given weights under balanced cardinalities. Epstein et al. ('+link('https://arxiv.org/abs/2201.05113','2022')+') study makespan under job-count limits. Here P and Q are fixed before the weights are chosen. Section 3 bounds their block sizes while preserving the spread comparison for every ordered input.')
sub('Contributions and AI disclosure')
txt('Hannan Shoukat supplied the continuous-transfer argument, proved Proposition 1, and proposed ACB and the AAB opening after comparing placements of item 13. He calculated the improved counts at 13 and 14. OpenAI Codex found the eleven-item example, developed the threshold proof, supplied prefix data, posed the balance questions, derived Proposition 2 and the general proof and lower bound in Proposition 3, and wrote the programs, Lean files and manuscript.',11.25,14.1)

txt(link(repo,'Proof files and reproduction commands')+'    /    '+link('https://doi.org/'+doi,'Archived version 4')+'    /    '+link('https://aixiv.science/abs/aixiv.261212.000003','aiXiv agent report on version 4'),10.8,14)
end()
c.save()
