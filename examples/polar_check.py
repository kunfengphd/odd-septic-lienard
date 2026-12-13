from math import pi,sin,cos,exp
from pathlib import Path
import csv

# The polar substitution is x = r cos(theta), v = -r sin(theta).
# A fixed-step fourth-order Runge--Kutta method uses theta as time.
# The positive angular speed check applies only to these test trajectories.
def rtn(r,b,c,n=8192):
    h=2*pi/n
    def f(th,q):
        C,S=cos(th),sin(th)
        z=(q*C)**2
        g=.015*(c+z*(3*b+z*(5*(-6.890625)+7*z)))
        v=1-g*C*S
        assert v>.05
        return -g*q*S*S/v, 1/v, -g/v
    r0=r; T=0; m=0
    for k in range(n):
        p=h*k
        v1=f(p,r)
        v2=f(p+h/2,r+h*v1[0]/2)
        v3=f(p+h/2,r+h*v2[0]/2)
        v4=f(p+h,r+h*v3[0])
        dr,dt,dm=[h*(a+2*b+2*c+d)/6 for a,b,c,d in zip(v1,v2,v3,v4)]
        r+=dr;T+=dt;m+=dm
    return r-r0,T*10/pi,exp(m)
rows=[]
for row in csv.DictReader((Path(__file__).resolve().parent / 'summary.csv').open()):
    b,c,r,t,m=[float(row[k]) for k in ('b','c','peak_um','T_ms','multiplier')]
    dr,T,M=rtn(r/20,b,c)
    rows.append((abs(dr),abs(t-T),abs(m-M)))
print(len(rows),list(map(max,zip(*rows))))
print('fold',rtn(39.37304330/20,11.654931640625,-1.0272201686076923))
