"""Draw journal figures from the four public tables using ReportLab and PyMuPDF.

Run from TQM after figure_data.py and figure_sim.py. Exports individual
vector figures, high-resolution PNGs and a combined three-page proof.
"""
from csv import DictReader
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics as metrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
import pymupdf as fitz

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "figures"
OUT = ROOT.parent / "output" / "pdf"
OUT.mkdir(parents=True,exist_ok=True)
PDF = OUT / "TQM-power-and-error.pdf"
W,H = 720,522
fontdir = Path("C:/Windows/Fonts")
if (fontdir/"georgia.ttf").is_file():
    for key,face in zip(["Body","Bold","Serif"],["arial","arialbd","georgia"]):
        metrics.registerFont(TTFont(key,str(fontdir/(face+".ttf"))))
    R,B,T = "Body","Bold","Serif"
else:
    R,B,T = "Helvetica","Helvetica-Bold","Times-Roman"
INK,DIM,LINE = "#152937","#435768","#D3DDE1"
V1,V2,REF = "#965023","#006C86","#823D66"
GREY,PALE,WHITE = "#748697","#F1F4F6","#FFFFFF"
canvas = Canvas(str(PDF),pagesize=(W,H),invariant=1)
canvas.setAuthor("Hannan Shoukat, research direction. Analysis and figures by OpenAI Codex.")
canvas.setTitle("Power, inspection cost and error control in a randomized quality audit")
canvas.setCreator("ReportLab")
canvas.setLineCap(1)
canvas.setLineJoin(1)


def table(key):
    with (DATA/(key+".csv")).open(encoding="utf8") as f:
        return list(DictReader(f))


def text(x,y,s,size=10,face=R,color=INK,align="left",limit=None):
    canvas.setFillColor(HexColor(color))
    canvas.setFont(face,size)
    if limit and metrics.stringWidth(s,face,size)>limit:
        raise ValueError(s)
    {"left":canvas.drawString,"right":canvas.drawRightString,
     "center":canvas.drawCentredString}[align](x,y,s)


def line(points,color=INK,width=1,dashes=()):
    canvas.saveState()
    canvas.setStrokeColor(HexColor(color))
    canvas.setLineWidth(width)
    canvas.setDash(list(dashes))
    path = canvas.beginPath()
    path.moveTo(*points[0])
    for pt in points[1:]:
        path.lineTo(*pt)
    canvas.drawPath(path)
    canvas.restoreState()


def dot(x,y,color,r=3,openmark=False,shape="circle"):
    canvas.saveState()
    canvas.setLineWidth(1.25 if openmark else .6)
    canvas.setFillColor(HexColor(WHITE if openmark else color))
    canvas.setStrokeColor(HexColor(color if openmark else WHITE))
    if shape=="square":
        canvas.rect(x-r,y-r,r*2,r*2,stroke=1,fill=1)
    else:
        canvas.circle(x,y,r,stroke=1,fill=1)
    canvas.restoreState()


def head(i,title,s):
    canvas.setLineCap(1)
    canvas.setLineJoin(1)
    text(38,493,f"FIGURE  {i}    /    STATISTICAL QUALITY CONTROL",9,B,V2)
    text(682,493,"RESEARCH NOTE     13 DEC 2026",8.5,B,DIM,"right")
    line([(38,484),(682,484)],LINE,.8)
    text(37,453,title,24,T,limit=648)
    text(38,432,s,11,R,DIM,limit=648)


def foot(i,notes,source):
    line([(38,107),(682,107)],LINE,.8)
    for j,s in enumerate(notes):
        text(38,89-j*14,s,10,R,INK,limit=647)
    line([(38,40),(682,40)],LINE,.7)
    text(38,23,"Hannan Shoukat   /   Analysis and figures by OpenAI Codex",8.4,R,DIM)
    text(682,23,source+"     /     "+str(i)+" of 3",8.4,R,DIM,"right")
    canvas.showPage()


def legend():
    for x,s,c,d in ((385,"Original product test",V1,(5,3)),(533,"Exact cohort test",V2,())):
        line([(x,403),(x+22,403)],c,1.9,d)
        dot(x+11,403,c,2.6,bool(d),"square" if d else "circle")
        text(x+29,400,s,9.5,B,c)


def panel(x,y,letter,s):
    text(x,y,letter,12,B,V2)
    text(x+19,y,s,12,B)


class Axes:
    def __init__(self,x,y,w,h,xmax,ymax):
        self.x,self.y,self.w,self.h = x,y,w,h
        self.xmax,self.ymax = xmax,ymax

    def X(self,v):
        return self.x+self.w*v/self.xmax

    def Y(self,v):
        return self.y+self.h*v/self.ymax

    def axes(self,xt,yt,xlab,ylab,pc=True):
        x,y,w,h = self.x,self.y,self.w,self.h
        for v in yt:
            z = self.Y(v)
            line([(x,z),(x+w,z)],LINE,.55)
            text(x-8,z-3.2,str(v)+("%" if pc else ""),9,R,DIM,"right")
        for v in xt:
            z = self.X(v)
            line([(z,y),(z,y-3.3)],GREY,.7)
            text(z,y-15,str(v),9,R,DIM,"center")
        line([(x,y+h),(x,y),(x+w,y)],GREY,.8)
        text(x+w/2,y-33,xlab,10,B,INK,"center")
        canvas.saveState()
        canvas.translate(x-39,y+h/2)
        canvas.rotate(90)
        text(0,0,ylab,10,B,INK,"center")
        canvas.restoreState()

    def series(self,vals,old):
        pts = [(self.X(x),self.Y(y)) for x,y in vals]
        line(pts,V1 if old else V2,1.95,(5,3) if old else ())

    def mark(self,a,b,old,r=3.4):
        dot(self.X(a),self.Y(b),V1 if old else V2,r,old,"square" if old else "circle")


p,c,e,s = [table(name) for name in ("power","capacity","envelope","simulations")]
assert [len(t) for t in (p,c,e,s)]==[81,401,401,17]
def pct(row,key):
    return 100*float(row[key])


head(1,"Power rises, and so does error near the null boundary",
     "Exact probabilities for 400 opportunities, 80 potential control defects, complete reporting and an unrestricted audit.")
legend()
panel(38,377,"A","Credit across true reductions")
panel(447,377,"B","Null region enlarged")
a = Axes(86,163,316,192,100,100)
b = Axes(487,163,180,192,20,5.25)
canvas.setFillColor(HexColor(PALE))
canvas.rect(a.x,a.y,a.X(20)-a.x,a.h,stroke=0,fill=1)
a.axes(range(0,101,20),range(0,101,20),"True reduction in defects (%)","Probability of credit")
b.axes(range(0,21,5),range(0,6),"True reduction in defects (%)","False credit")
line([(a.X(20),a.y),(a.X(20),a.Y(100))],GREY,.9,(2,3))
text(a.X(10),a.Y(88),"Null",9,B,DIM,"center")
line([(a.X(50),a.y),(a.X(50),a.Y(54))],GREY,.9,(2,3))
line([(b.x,b.Y(5)),(b.X(20),b.Y(5))],REF,1.1,(2,3))
text(b.x+6,b.Y(5)-14,"5% limit",9,B,REF)
for old,key,col in [(True,"v1",V1),(False,"v2",V2)]:
    vals = [(pct(r,"reduction"),pct(r,key)) for r in p]
    a.series(vals,old)
    b.series(vals[:17],old)
    for i,(x,y) in enumerate(vals[:17]):
        b.mark(x,y,old,1.8)
    a.mark(50,vals[40][1],old)
    text(a.X(50)+(10 if old else -10),a.Y(vals[40][1])+(0 if old else 7),
         f"{vals[40][1]:.2f}%",10,B,col,"left" if old else "right")
    b.mark(20,vals[16][1],old)
    text(b.X(20)-9,b.Y(vals[16][1])+(9 if old else -1),
         f"{vals[16][1]:.3f}%",9.5,B,col,"right")
foot(1,[
    "A    When 40 defects persist and 40 are prevented, the gain is 30.17 percentage points. No new defects are induced.",
    "B    At exactly 20% reduction a pass is a false positive. Both rules stay below 5%, with less margin for the new rule.",
    "Each point uses a fixed population and independent fair assignments. Lines connect adjacent feasible populations",
    "at 1.25-point intervals. Exact counts have no Monte Carlo uncertainty. Gray shading identifies the null region."
],"power.csv   /   81 populations")


head(2,"How much of the gain survives an inspection limit?",
     "Forty of 80 defects persist. Both methods skip audits that cannot reach any threshold within the chosen limit.")
legend()
panel(38,377,"A","Same inspection limit")
panel(382,377,"B","Workload near the original mean")
a = Axes(84,163,253,193,220,60)
b = Axes(429,163,240,193,36,36)
a.axes([0,40,80,120,160,200],range(0,61,10),"Maximum checks per rollout","Power")
b.axes(range(0,37,6),range(0,37,6),"Mean checks per rollout","Power")
for old,key,col,num in [(True,"v1",V1,1),(False,"v2",V2,2)]:
    a.series([(int(r["cap"]),pct(r,key)) for r in c[:221]],old)
    vals = [(float(r["mean"+str(num)]),pct(r,key)) for r in c]
    b.series([(x,y) for x,y in vals if x<=36],old)
    for k in (80,120,150):
        a.mark(k,pct(c[k],key),old,2.8)
    k = 400 if old else 127
    x,y = vals[k]
    b.mark(x,y,old)
    if old:
        text(b.X(x)+8,b.Y(y)-12,f"{y:.2f}%",9.5,B,col)
        text(b.X(x)+8,b.Y(y)-23,"unlimited",9,R,col)
    else:
        text(b.X(x)-9,b.Y(y)+8,f"{y:.2f}%  cap 127",9.5,B,col,"right")
line([(a.X(84),a.Y(7.1)+6),(a.X(84),a.Y(32)),(a.X(34),a.Y(32))],GREY,.8)
text(a.X(33),a.Y(32)+6,"84 checks",9.4,B,INK)
text(a.X(33),a.Y(32)+14.7,"Crossover",9,R,DIM)
line([(b.X(26.74),b.y),(b.X(26.74),b.Y(23.54)-6)],GREY,.9,(2,2))
text(b.X(26.74)+5,b.Y(4),"26.74",9,R,DIM)
foot(2,[
    "A    At a limit of 80 checks the original rule wins, 6.23% to 5.58%. The new rule wins at every integer limit from 84.",
    "B    A 127-check limit gives 27.32% power at 26.70 checks on average. Unrestricted original power is 23.54% at 26.74.",
    "Means include rollouts with no audit. Panel B shows the range up to 36 mean checks. Unrestricted new power is",
    "53.71% at 67.76 mean checks. The 127-check choice is specific to this clean-log planning scenario."
],"capacity.csv   /   401 limits")


head(3,"Exact error bounds and simulation uncertainty",
     "The new rule is calibrated over potential outcomes. Simulations check its behavior when some defects go unreported.")
panel(38,403,"A","Largest false-credit bound at each active population size")
a = Axes(85,277,575,107,400,5.65)
a.axes(range(0,401,50),[0,1,2,3,4,5],"Opportunities defective under at least one process","Bound")
line([(a.x,a.Y(5)),(a.X(400),a.Y(5))],REF,1.1,(3,3))
text(a.X(10),a.Y(5)+5,"5% limit",8.5,B,REF)
for row in e:
    x,y = int(row["active"]),pct(row,"max_bound")
    canvas.setFillColor(HexColor(V2))
    canvas.circle(a.X(x),a.Y(y),1.12,stroke=0,fill=1)
x,y = a.X(350),a.Y(pct(e[350],"max_bound"))
dot(x,y,INK,3.4)
line([(x,y-5),(x,a.Y(2.6)),(a.X(312),a.Y(2.6))],GREY,.8)
text(a.X(307),a.Y(2.6)-3.5,"Maximum 4.9519% at 350",10,B,INK,"right")
panel(38,219,"B","Simulated false credit with pointwise 95% Wilson intervals")
text(682,219,"Passes / trials",9,B,DIM,"right")
x0,x1 = 258,565
def xp(v):
    return x0+(x1-x0)*v/6
for n in range(7):
    x = xp(n)
    line([(x,133),(x,207)],REF if n==5 else LINE,1.1 if n==5 else .65,(2,2) if n==5 else ())
    text(x,119,f"{n}%",9,R,DIM,"center")
for i,(index,lab) in enumerate([(3,"No change"),(7,"20% reduction with new defects"),
                                  (5,"20% reduction, initial run"),(16,"20% reduction, repeat")]):
    row = s[index]
    assert row["rule"]=="v2"
    y = 198-19*i
    text(39,y-3.5,lab,10,R,INK)
    lo,mi,hi = [xp(pct(row,key)) for key in ("low","p","high")]
    line([(lo,y),(hi,y)],V2,1.5)
    for x in (lo,hi):
        line([(x,y-3),(x,y+3)],V2,1.15)
    dot(mi,y,V2,3.3)
    text(682,y-3.5,f"{int(row['passed']):,} / {int(row['trials']):,}",10,R,INK,"right")
foot(3,[
    "A    Each dot maximizes the assignment-averaged audit allowance over null populations of that size. It bounds the",
    "       probability of credit. The maximum need not be attained by the audit. The dashed line is the 5% limit.",
    "B    Each treated defect is logged with probability 1/2. The last two runs share a proven upper bound of 4.7193%.",
    "       The initial estimate of 5.23% and the repeat of 4.54% both include sampling error. The rule stayed fixed."
],"envelope.csv   /   simulations.csv")
canvas.save()

names = ["power","capacity","error"]
with fitz.open(PDF) as report:
    for i,page in enumerate(report):
        base = DATA / ("figure-"+str(i+1)+"-"+names[i])
        svg = page.get_svg_image(text_as_path=True)
        base.with_suffix(".svg").write_text(svg,encoding="utf8")
        page.get_pixmap(dpi=300,alpha=False).save(str(base.with_suffix(".png")))
        with fitz.open() as one:
            one.insert_pdf(report,from_page=i,to_page=i)
            one.save(str(base.with_suffix(".pdf")),garbage=4,deflate=True)
        # Journal plate without our page title, narrative caption or running footer.
        clip = fitz.Rect(28, H-417, W-28, H-111)
        with fitz.open() as plate:
            panel_page = plate.new_page(width=clip.width,height=clip.height)
            panel_page.show_pdf_page(panel_page.rect,report,i,clip=clip)
            plate.save(str(DATA/f"plate-{i+1}.pdf"),garbage=4,deflate=True)
        for block in page.get_text("blocks"):
            x0,y0,x1,y1 = block[:4]
            assert 0<=x0<=x1<=W and 0<=y0<=y1<=H, block
print(PDF)
