"""Render two vector pages from the archived tables. Requires ReportLab and PyMuPDF."""
from pathlib import Path
import csv
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import pymupdf as fitz

here=Path(__file__).resolve().parent
def table(name):
    with (here/name).open() as f:
        return list(csv.DictReader(f))
rows=table("sensitivity.csv")
front=table("frontier.csv")
pairs=table("power.csv")
assert len(front)==401 and len(pairs)==4 and len(rows)==5
folder=Path("C:/Windows/Fonts")
R,B,T="Helvetica","Helvetica-Bold","Times-Roman"
if (folder/"georgia.ttf").exists():
    for name,fn in zip(("Main","Bold","Title"),("arial","arialbd","georgia")):
        pdfmetrics.registerFont(TTFont(name,str(folder/(fn+".ttf"))))
    R,B,T="Main","Bold","Title"
file=here/"TQM-review.pdf"
W,H=654,763
c=Canvas(str(file),pagesize=(W,H),invariant=1)
c.setAuthor("Hannan Shoukat with OpenAI Codex")
c.setTitle("Randomized quality audits | Benchmark evidence and limits of the reporting guarantee")
ink,muted,grid,blue,red,light="#172D39","#425865","#CBD8DC","#006F84","#984720","#F0F5F6"
def text(x,y,s,sz=10,font=R,col=ink,anchor="left",width=None):
    w=pdfmetrics.stringWidth(s,font,sz)
    assert not width or w<=width,(s,w,width)
    c.setFillColor(HexColor(col))
    c.setFont(font,sz)
    {"left":c.drawString,"center":c.drawCentredString,"right":c.drawRightString}[anchor](x,y,s)

def line(x1,y1,x2,y2,color=grid,wt=.65):
    c.setLineWidth(wt)
    c.setStrokeColor(HexColor(color))
    c.line(x1,y1,x2,y2)

def mark(x,y,color,square=False,r=3.9):
    c.setLineWidth(1.5)
    c.setFillColor(HexColor(color if not square else "#FFFFFF"))
    c.setStrokeColor(HexColor(color))
    if square:
        c.rect(x-r,y-r,2*r,2*r,fill=1,stroke=1)
    else:
        c.circle(x,y,r,fill=1,stroke=0)

def header(n,section,title,sub):
    text(39,730,"TQM    /    "+section,9,B,blue)
    text(615,730,"RESEARCH ARCHIVE     13 DEC 2026",8.5,B,muted,"right")
    line(39,720,615,720)
    text(38,688,title,23,T,width=580)
    text(39,665,sub,10.6,R,muted,width=578)
    line(39,47,615,47)
    text(39,31,"Hannan Shoukat    /    Research direction",8.2,B)
    text(39,18,"OpenAI Codex    /    Methods, code, analysis, figures and drafting",8.2,R,muted)
    text(615,31,f"UNREFEREED      {n} / 2",8.2,B,muted,"right")
    c.linkURL("https://github.com/placeparks/lean-proofs/tree/tqm-archive-v0.2/TQM",(335,12,615,26))
    text(615,18,"github.com/placeparks/lean-proofs   /   tqm-archive-v0.2",8.2,R,blue,"right")

def para(y,lines,size=10.2,gap=15):
    for i,s in enumerate(lines):
        text(39,y-i*gap,s,size,R,ink,width=579)

def heading(y,s):
    text(39,y,s,12.5,B,ink)

def columns(y,items,xs,head=False):
    for i,(x,v) in enumerate(zip(xs,items)):
        text(x,y,v,9.4 if head else 10,B if head or i==0 else R,muted if head else ink,"left" if i==0 else "right")
def rate(row,k):
    return 100*int(row[k])/int(row["denominator"])

header(1,"BENCHMARK EVIDENCE","Can an audit recognize a real reduction in errors?",
       "Two frozen classifiers were run on the same 800 held-out records. The archived labels define the outcome.")
heading(631,"A    Paired classification errors")
xs=[39,235,318,408,497,613]
columns(609,["Task","Centroid","Five-neighbor","Corrected","Introduced","Net reduction"],xs,True)
line(39,601,615,601)
for idx,(label,n) in enumerate([("Steel fault type",0),("Digit transcription",2)]):
    p=pairs[n]
    columns(581-23*idx,[label,p["D0"],p["D1"],p["x"],p["y"],f"{float(p['reduction']):.2%}"],xs)
line(39,547,615,547)
para(528,["Each task has 400 cases. Steel records already contain a fault. The endpoint is a wrong fault category.",
          "A reduction in classification errors gives no estimate of the number of physical defects prevented."])
heading(479,"B    Chance of awarding credit across all fair assignments")
mark(49,456,red,True,3.1)
text(60,453,"127 checks",9.8,B,red)
mark(153,456,blue,False,3.8)
text(163,453,"Unlimited",9.8,B,blue)
text(615,453,"Exact probabilities with complete reporting",9.5,R,muted,"right")
left=177
def X(u):return left+3.1*u
for k in range(0,101,20):
    line(X(k),331,X(k),425)
    text(X(k),431,str(k)+"%",9,R,muted,"center")
text(552,431,"127",9,B,red,"right")
text(614,431,"All",9,B,blue,"right")
for i,(name,j,k) in enumerate([("Steel    /    v2",0,"v2"),("Steel    /    score",0,"guarded_score"),
                               ("Digits   /    v2",2,"v2"),("Digits   /    score",2,"guarded_score")]):
    y=411-i*23-(7 if i>=2 else 0)
    a,b=rate(rows[j],k+"_127"),rate(rows[j],k)
    text(39,y-3.2,name,10,B if k=="v2" else R,ink)
    line(X(a),y,X(b),y,"#8097A1",1.7)
    mark(X(a),y,red,True,3)
    mark(X(b),y,blue,False,4.2)
    text(552,y-3.2,f"{a:.2f}%",9.8,R,red,"right")
    text(614,y-3.2,f"{b:.2f}%",9.8,R,blue,"right")
line(39,318,615,318)
para(299,["The exploratory score comparator adds a minimum of five control defects and uses the same audit.",
          "At 127 checks, v2 leads on steel and trails on digits. The data give no consistent ranking."])
heading(251,"C    What happened in the stored assignment")
para(230,["Steel failed the full-data screen despite a 40.74% reduction across the paired records. With 23 treated",
          "errors hidden in a stress test, the audit withheld credit after 124 checks. The digit task passed at",
          "105 checks with complete reporting. Hiding three errors moved the pass to 157 checks, beyond the limit.",
          "Both unchanged-process controls were refused in every stored replay."])
line(39,166,615,166)
para(147,["Scope    The records and reference labels are archived observations. Assignments, omissions and the audit",
          "order were generated for the study. Two implementations matched 800 paired predictions and 16 audits.",
          "This is a computational evaluation. A live workplace trial and external human review remain outstanding."],9.8)
text(39,89,"Sources    UCI Machine Learning Repository, CC BY 4.0. Derived results use frozen classifiers and new assignments.",8.8,R,muted)
for y,s,u in [(75,"Buscema, Terzi and Tastle (2010). Steel Plates Faults. doi.org/10.24432/C5J88N","10.24432/C5J88N"),
              (61,"Alpaydin and Kaynak (1998). Optical Recognition of Handwritten Digits. doi.org/10.24432/C50P49","10.24432/C50P49")]:
    text(39,y,s,8.8,R,blue)
    c.linkURL("https://doi.org/"+u,(39,y-3,490,y+9))
c.showPage()
header(2,"AUDIT LIMITS","Which refusals does the 5% guarantee protect?",
       "A failed statistical screen and an unfinished audit have different implications for missing records.")
heading(629,"A    One missing defect can reverse a budget refusal")
para(607,["Suppose each arm has 200 units. There are 40 true control defects and 17 treated defects. The complete",
          "screen passes. The inspector can check up to 127 records in a uniformly shuffled list of treated passes."])
xs=[39,229,316,438,613]
columns(564,["Log","Charged","Pass list","First threshold","Chance of credit"],xs,True)
line(39,557,615,557)
columns(538,["Truthful","17","183","136","0%"],xs)
columns(517,["One omitted","16","184","125","59 / 184   =   32.07%"],xs)
line(39,506,615,506)
para(487,["The hidden defect goes unseen if it falls after the first 125 inspections. The next threshold is 161.",
          "The original reporting limit applies when the complete-data screen fails, so this case falls outside it."])
heading(437,"B    Protecting every truthful refusal reduces the power available")
for x,col,s in [(43,blue,"Screen failures only"),(222,red,"All capped refusals")]:
    line(x,413,x+22,413,col,1.9)
    mark(x+11,413,col,col==red,3)
    text(x+29,410,s,9.5,B,col)
text(615,410,"Constructed 80-to-40 example",9.5,R,muted,"right")
def capx(u):return 91+3.95*(u-80)
def prob(v):return 222+v*269
for k in range(0,61,10):
    line(capx(80),prob(k/100),capx(210),prob(k/100))
    text(82,prob(k/100)-3,str(k)+"%",9,R,muted,"right")
for k in (80,100,120,140,160,180,200):
    text(capx(k),206,str(k),9,R,muted,"center")
text(345,187,"Maximum inspections per rollout",10,B,ink,"center")
c.saveState()
c.translate(46,303)
c.rotate(90)
text(0,0,"Power",10,B,ink,"center")
c.restoreState()
c.setDash([2,2])
line(capx(127),222,capx(127),prob(.53),muted,.8)
c.setDash([])
for key,col in (("v2",blue),("strong",red)):
    pts=[(capx(k),prob(float(front[k][key]))) for k in range(80,211)]
    c.setLineJoin(1)
    c.setLineWidth(1.95)
    c.setStrokeColor(HexColor(col))
    c.setDash([5,2] if key=="strong" else [])
    path=c.beginPath()
    path.moveTo(*pts[0])
    for pt in pts[1:]:path.lineTo(*pt)
    c.drawPath(path)
    c.setDash([])
    mark(capx(127),prob(float(front[127][key])),col,key=="strong",3.4)
text(capx(127)-7,prob(.273)+8,"27.32%",10,B,blue,"right")
text(capx(127)+8,prob(.041),"0.0021%",10,B,red)
text(capx(127)-7,prob(.51),"Cap 127",9.4,B,muted,"right")
line(39,168,615,168)
para(149,["The chart averages complete reports over all assignments of 400 units with 40 prevented and 40 persistent",
          "defects. The new ceiling assumes a deterministic count-based rule, the same screen and local risk limits.",
          "Plotted limits run from 80 to 210. Both curves reach 53.71% with enough capacity."],9.8)
para(95,["Lean checks the necessary inspection bound in review/Refusal.lean. The construction attaining the ceiling",
         "and the exact counts in validation/frontier.csv are separate written and computational results. No priority",
         "claim is made. See review/model-referee.md for assumptions and proofs."],9.6)
c.showPage()
c.save()
with fitz.open(file) as doc:
    for ix,page in enumerate(doc):
        assert all(0<=x0<x1<=W and 0<=y0<y1<=H for x0,y0,x1,y1,*_ in page.get_text("blocks"))
        page.get_pixmap(dpi=220).save(str(here/f"review-{ix+1}.png"))
print(file)
