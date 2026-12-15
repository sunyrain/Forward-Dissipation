"""Rebuild the two comparisons. Run after certify.py or on its own."""
from pathlib import Path
import mpmath as mp
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.ticker import FixedLocator, NullLocator
from certify import bounds,exact_clock,coeffs,convolution
mp.mp.dps=80
root=Path(__file__).resolve().parent.parent
out=root/'figures' if (root/'paper.tex').is_file() else root/'anc'/'figures'
out.mkdir(exist_ok=True)
def real(x):
    return mp.mpf(x.numerator)/x.denominator

p=list(range(2,17))
A=6*mp.log(3)
a=coeffs(p[-1])
b=convolution(a)
box=[bounds(k) for k in p]
z=[(real(u)+real(v))/2 for u,v in box]
assert min(A-t for t in z)>mp.mpf('1e-16')
g=[float(1-t/A) for t in z]
raw=[float(1-real(b[k-1]/a[k-1])/A) for k in p]
assert all(i<=j for i,j in zip(g,raw))
ink='#162D3B'
teal='#00776B'
orange='#BB4623'
steel='#657687'
mpl.rcParams.update({'font.family':'DejaVu Sans','font.size':8.5,
    'axes.linewidth':.65,'mathtext.fontset':'dejavusans','pdf.fonttype':42,
    'axes.labelcolor':ink,'text.color':ink,'axes.edgecolor':'#8EA0A9',
    'xtick.color':ink,'ytick.color':ink})
fig,(L,R)=plt.subplots(1,2,figsize=(7.45,2.81))
fig.subplots_adjust(left=.085,right=.982,wspace=.24,bottom=.198,top=.832)
for ax in L,R:
    ax.spines[['top','right']].set_visible(False)
    ax.tick_params(length=3,pad=3)
    ax.set_axisbelow(True)
    ax.yaxis.grid(True,lw=.45,color='#D9E3E8')
    ax.yaxis.set_minor_locator(NullLocator())
L.set_title('a   How fast the lower bound closes',loc='left',weight='bold',fontsize=9.35,pad=12)
R.set_title('b   Same data, twice the dissipation',loc='left',weight='bold',fontsize=9.35,pad=12)
L.set_yscale('log')
L.set_xlim(1.65,16.37)
L.set_ylim(2e-16,1.2)
L.set_yticks([1,1e-3,1e-6,1e-9,1e-12,1e-15])
L.set_xticks(list(range(2,17,2)))
L.plot(p,raw,ls='--',lw=1.35,color=steel,marker='s',ms=3.0,mfc='white',mew=.87)
L.plot(p,g,lw=1.55,color=teal,marker='o',ms=3.4)
L.text(11.4,5.2e-5,'Single coefficient',ha='center',color=steel,fontsize=8.0)
L.text(7.26,2.7e-9,'Sharp bound',ha='center',color=teal,fontsize=8.0)
L.set_xlabel(r'Number of moments $p$')
L.set_ylabel(r'Relative gap $(A-B)/A$',labelpad=2)
def f(c,t):
    return mp.polyval(c[::-1],t)
ts=[4*(1-mp.power(10,-mp.mpf(i)/100)) for i in range(551)]
x=np.arange(len(ts))/100
for d,col,style in [(1,'#D78326',(0,(2,1.6))),(3,'#C94D24',(0,(5,1.9))),(8,'#882C1B','-')]:
    U,D=exact_clock(d)
    U,D=[real(v) for v in U],[real(v) for v in D]
    y=[float(2-mp.acosh(41*f(U,t)/(9*f(D,t)))/mp.log(3)) for t in ts]
    assert abs(y[0])<1e-45 and all(u<v for u,v in zip(y,y[1:]))
    R.plot(x,y,color=col,lw=1.6,linestyle=style,label=f'{2*d} moments')
base=[float(1-mp.acosh((10-t)/6)/mp.log(3)) for t in ts]
R.plot(x,base,color=teal,lw=1.7)
R.text(3.86,.797,'Original ring',ha='center',color=teal,fontsize=8.1)
R.set(xlim=(0,5.5),ylim=(0,2.08),xticks=[0,1,2,3,4,5],yticks=[0,.5,1,1.5,2])
R.text(1.43,1.45,'2',color='#B16209',fontsize=8.8,weight='bold')
R.text(2.98,1.67,'6',color='#C94D24',fontsize=8.8,weight='bold')
R.text(3.78,1.335,'16',color='#882C1B',fontsize=8.8,weight='bold')
R.text(1.12,1.965,'Matched moments',ha='center',color=steel,fontsize=7.4)
R.set_xlabel(r'Approach to the tail edge  $-\log_{10}(1-t/\lambda)$')
R.set_ylabel(r'$2\log M(t)/A$',labelpad=1)
fig.savefig(out/'cost.pdf',metadata={'Title':'Forward cycle times and dissipation','CreationDate':None,'ModDate':None})
print('Figure reproduced from 15 rational brackets and 3 rational trap clocks.')
