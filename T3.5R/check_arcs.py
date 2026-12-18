"""Verify the published chain margins by exact rational arithmetic.
This checks the table of implications. Lean proves the interval enclosures.
Run next to the arc-check folder. Optional --figure emits the LaTeX picture.
"""
from fractions import Fraction as F
from pathlib import Path
from csv import DictReader
import sys,re
base=Path(__file__).resolve().parent
records=list(DictReader((base/'arc-check'/'arcs.csv').open(encoding='utf-8-sig')))
chains={}
tiny=F(6,10**7)
den=2**160
assert len(records)==76
assert sum(int(r['steps']) for r in records)==15337
if (base/'lean').is_dir():
    summaries={}
    for file in (base/'lean').glob('CertBlock*.lean'):
        for name,body in re.findall(r'def s_(\w+) : Summary := ⟨\.(.*?)⟩\s*\n',file.read_text(encoding='utf-8'),re.S):
            summaries[name.replace('_','-')]=[int(x) for x in re.findall(r'-?\d+',body)]
    assert len(summaries)==len(records)
    for row in records:
        vals=summaries[row['arc']]
        assert vals[0]==int(row['arc'].split('-')[1])
        assert vals[1:4]+vals[5:]==[int(row[k]) for k in list(row)[2:14]]
    print('All event summaries agree with the Lean source.')
for name,sign,first,last,lower,arcs,steps in (
        ('outerA',-1,22000,22000,'12.5',1,203),
        ('lowerA',1,18800,21000,'11.9',15,3022),
        ('smallA',-1,17580,5000,'11.05',35,7061),
        ('smallB',-1,22000,5000,'12.5',25,5051)):
    group=[r for r in records if r['arc'].startswith(name+'-')]
    assert len(group)==arcs and sum(int(r['steps']) for r in group)==steps
    V=lambda r,k:F(int(r[k]),den)
    if sign>0: assert 2*F(355,113)*V(group[0],'axis_v_hi')<F(lower)
    else: assert 2*F(333,106)*V(group[0],'axis_v_lo')>F(lower)
    radii=[F(first,10000)]
    margins=[]
    for i,r in enumerate(group,1):
        assert r['arc']==f'{name}-{i:02d}' and int(r['side'])==sign
        assert F(abs(int(r['signed_start_E8'])),10**8)==radii[-1]
        radii.append(F(abs(int(r['signed_target_E8'])),10**8))
        assert V(r,'peak_speed_bound')<3 and V(r,'turn_r_lo')>F(7,1000)
        margin=(V(r,'turn_r_lo')-radii[-1] if sign>0 else radii[-1]-V(r,'turn_r_hi'))
        assert margin>tiny
        margins.append(margin)
    assert radii[-1]==radii[-2]==F(last,10000)
    print(name,arcs,steps,'min. strict margin',float(min(margins)))
    chains[name]=radii
if '--figure' not in sys.argv:sys.exit(0)
out=[r"""\begin{figure}[htbp]
\centering
\setlength{\unitlength}{1pt}
\footnotesize
\begin{picture}(438,158)
\put(4,151){\makebox(0,0)[l]{Reference radius $20r_i$ ($\um$)}}
\put(32,19){\line(0,1){120}}
\put(32,19){\line(1,0){332}}
\put(196,0){\makebox(0,0){Comparison index $i$}}"""]
for i in range(0,36,5):
    x=32+9.4*i
    out.append(fr'\put({x:.1f},16)' + r'{\line(0,1){3}}'+fr'\put({x:.1f},10)'+r'{\makebox(0,0){'+str(i)+'}}')
for n in (10,20,30,40,44):
    y=27+(n-10)*3.15
    out.append(fr'\put(22,{y:.2f})'+r'{\makebox(0,0){'+str(n)+r'}}{\color{black!22}'+fr'\put(32,{y:.2f})'+r'{\line(1,0){332}}}')
for nm,color in [('outerA','black!70'),('lowerA','red!60!black'),('smallA','linkblue'),('smallB','teal!75!black')]:
    points=[(32+9.4*i,27+(20*float(y)-10)*3.15) for i,y in enumerate(chains[nm])]
    out.append(r'{\color{'+color+r'}\linethickness{0.8pt}')
    for (x,y),(u,v) in zip(points,points[1:]):
        out.append(fr'\qbezier({x:.2f},{y:.2f})({(x+u)/2:.2f},{(y+v)/2:.2f})({u:.2f},{v:.2f})')
    for x,y in points:
        out.append(fr'\put({x:.2f},{y:.2f})'+r'{\circle*{2.8}}')
    x,y=points[-1]
    if nm in ('outerA','lowerA','smallB'):
        for i in range(round(x+4),361,6):
            out.append(fr'\put({i},{y:.2f})'+r'{\line(1,0){2}}')
    ly={'outerA':135,'lowerA':124,'smallA':41,'smallB':49}[nm]
    lx={'outerA':371,'lowerA':371,'smallA':278,'smallB':86}[nm]
    out.append(fr'\put({lx},{ly})'+r'{\makebox(0,0)[l]{\texttt{'+nm+r'}}}}')
out.append(r"""\end{picture}
\caption{Radius bounds for successive comparisons. Each point is a
prescribed bound, in physical units, for one reference excursion.
Dotted continuations indicate bounds that can be reused. The two
decreasing sequences end at the same radius. The index counts
comparisons and carries no time scale.}
\label{fig:arcs}
\end{figure}""")
(base/'arcfig.tex').write_text('%\n'.join(out)+'\n',encoding='ascii')
