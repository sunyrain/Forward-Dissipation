"""Regenerate Figure 2 tables from the supplied simulation code.
Run from the repository root with python calculations/data/export_tables.py.
"""
import csv, sys
from pathlib import Path
import numpy as np
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import sampling as sim

def write(name,rows):
    with (HERE/(name+'.csv')).open("w",newline="",encoding="utf8") as out:
        csv.writer(out).writerows(rows)

def export(v,z):
    assert v.shape==(256,22,5) and z.shape==(256,10)
    assert np.all(np.isfinite(v)) and np.all(np.isfinite(z))
    rows=[["stream","turns",*sim.NAMES]]
    for i,run in enumerate(v,1):
        for size,y in zip(sim.GRID,run):
            rows.append([i,size,*y])
    write("figure2a_streams",rows)
    rows=[["turns",*["median_"+k for k in sim.NAMES],"time_joint_p10","time_joint_p90","time_joint_above_4_8"]]
    for j,n in enumerate(sim.GRID):
        x=v[:,j]
        rows.append([n,*np.median(x,axis=0),*np.quantile(x[:,-1],[.1,.9]),int((x[:,-1]>4.8).sum())])
    assert rows[sim.GRID.tolist().index(32768)+1][-1]==188
    write("figure2a_summary",rows)
    names=[*sim.TEST_RATES,'pilot']
    write("figure2b_streams",[["stream",*["rate_"+str(i) for i in names]]]+[[i,*row] for i,row in enumerate(z,1)])
    rows=[["rate","turns_for_inference","p10","median","p90","above_4_8"]]
    for r,x in zip(names,z.T):
        rows.append([r,99488 if r=="pilot" else 100000,*np.quantile(x,[.1,.5,.9]),int((x>4.8).sum())])
    assert rows[-1][-1]==251
    write("figure2b_summary",rows)

if __name__=="__main__":
    v,f,w=sim.analyze(sim.simulate())
    export(v,sim.sensitivity())
