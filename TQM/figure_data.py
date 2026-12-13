"""Source tables for the exact panels. Run with Python 3.10+."""
from pathlib import Path
from csv import writer
from capacity import counts, screened, TOTAL
from exact import calibrate, direct, wins, DEN
from power import honest_power


def main():
    root = Path(__file__).resolve().parent / "figures"
    root.mkdir(exist_ok=True)
    with (root / "power.csv").open("w", newline="") as f:
        wr = writer(f)
        wr.writerow(["D0","D1","reduction","v1","v2","v1_count","v2_count","denominator"])
        for d in range(80,-1,-1):
            old = honest_power(80,d)
            new = direct(80-d,0,d,lambda c,t:int(wins(c,t)))
            den = 1 << 80
            assert int(old*den) <= new and old*den == int(old*den)
            wr.writerow((80,d,(80-d)/80,float(old),new/den,int(old*den),new,den))
    rows = screened(counts())
    with (root / "capacity.csv").open("w", newline="") as f:
        wr = writer(f)
        wr.writerow(["cap","v1","v2","mean1","mean2","accepted1","accepted2","checks1","checks2","denominator"])
        for cap, ((a,x),(b,y)) in enumerate(rows):
            wr.writerow((cap,a/TOTAL,b/TOTAL,x/TOTAL,y/TOTAL,a,b,x,y,TOTAL))
    print("First strict advantage by cap", next(i for i,((a,_),(b,_)) in enumerate(rows) if b>a))
    print("Last strict loss by cap",max(i for i,((a,_),(b,_)) in enumerate(rows) if b<a))
    result = calibrate()
    assert result.valid and result.tested == 6974088
    with (root / "envelope.csv").open("w", newline="") as f:
        wr = writer(f)
        wr.writerow(["active","x","y","z","max_bound","numerator","denominator"])
        for n,(v,(x,y,z)) in enumerate(result.by_size):
            assert x+y+z==n and 5*(y+z)>=4*(x+z) and 20*v <= DEN << n
            if n in (0,1,15,80,350,400):
                assert direct(x,y,z)==v
            wr.writerow((n,x,y,z,v/(DEN << n),v,DEN << n))
    print("All three exact tables populated.")


if __name__=="__main__":
    main()
