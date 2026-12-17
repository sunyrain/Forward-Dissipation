"""Net forward passages in published F1 time courses and a passive control."""
from pathlib import Path
import argparse
import io
import zipfile
from hashlib import sha256
import csv
import numpy as np

HERE = Path(__file__).resolve().parent
PATH = HERE/"observations.npz"
SOURCE = "https://pmc-oa-opendata.s3.amazonaws.com/PMC10066207.1/41467_2023_37182_MOESM4_ESM.xlsx"
BOOK = "31156d10e85c6dcb42e485e8d750ef8d2749d8398ec7d2472cda26901b32d380"
CONTROL = {
    "DeltaMotAB_Motor1": "90df75bc93850d8863380d1c384f3c1020835f05ee22db083cada845fe7634be",
    "DeltaMotAB_Motor2": "5a2d4e1dfc344b680cb9786614b40c0d55b9fa62e8adbde3733f565f210e289a",
    "DeltaMotAB_Motor3": "366db60ed70bf54bba40cd11e7920725bad66bd754a795db07465efb196081a9",
    "DeltaMotAB_Motor4": "fcc13d6d53ec6eab19d420b6aa84e63bb6ca9f4b4f11cd50c55373d9a52f542c",
    "PotAB_Motor1": "3ca534315c6fb9f741e8daf16bcc662c3f5015a5179f0e5788180ab07e38640b",
    "PotAB_Motor2": "216d9916c2920000e7c18e3eea261bb198da0f7052a63938a167acfaccf990ce",
}


def fetch(folder):
    import openpyxl
    import requests
    from zenodo_archive import Archive
    if folder:
        raw = (folder/Path(SOURCE).name).read_bytes()
    else:
        reply = requests.get(SOURCE, timeout=120)
        reply.raise_for_status()
        raw = reply.content
    assert sha256(raw).hexdigest() == BOOK
    wb = openpyxl.load_workbook(io.BytesIO(raw), read_only=True, data_only=True)
    values = list(wb["Figure 2B"].iter_rows(max_col=4, values_only=True))
    assert values[0] == ("Time (s)", "WT_Trace1", "WT_Trace2", "WT_Trace3")
    data = dict(fig2b=np.array(values[1:], dtype=float))
    wb.close()
    if not folder:
        a = Archive()
        z = zipfile.ZipFile(a)
        a.seek(33944690544)
        a.read(560000)
    for name, digest in CONTROL.items():
        filename = name+".npz"
        b = (folder/filename).read_bytes() if folder else z.read("data/Data/main_motors/step_filtered/"+filename)
        assert sha256(b).hexdigest() == digest
        with np.load(io.BytesIO(b), allow_pickle=False) as src:
            for field in ["peaks", "m"]:
                data[name+"_"+field] = src[field]
    if not folder:
        z.close()
        a.session.close()
    np.savez_compressed(PATH, **data)


def hits(t, y, shift):
    """Successive net levels, with all intervening backward steps left in the clock."""
    levels = y[0]+shift+np.arange(1, int(np.floor(y.max()-y[0]-shift))+1)
    idx = np.searchsorted(np.maximum.accumulate(y), levels)
    assert (idx > 0).all() and (np.diff(idx) > 0).all()
    frac = (levels-y[idx-1])/(y[idx]-y[idx-1])
    assert np.all((frac >= 0) & (frac <= 1))
    return t[idx-1]+frac*(t[idx]-t[idx-1]), t[idx], levels


def save(name, rows):
    with (HERE/name).open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=rows[0])
        w.writeheader()
        w.writerows(rows)


def main():
    active, cycles, passive = [], [], []
    with np.load(PATH, allow_pickle=False) as data:
        t, *traces = data["fig2b"].T
        assert len(t) == 17701 and np.allclose(np.diff(t), 1/30)
        for i,y in enumerate(traces, 1):
            assert np.isfinite(y).all() and np.max(np.abs(np.diff(y))) < .5
            for shift in (0., .25, .5, .75):
                hit, frame, levels = hits(t, y, shift)
                dt = np.diff(hit)
                n = len(dt)
                cut = n//2
                lag = np.corrcoef(dt[:-1], dt[1:])[0,1]
                row = dict(trace=i, origin_offset=shift, turns=n, mean_s=dt.mean(),
                           median_s=np.median(dt), cv=dt.std(ddof=1)/dt.mean(), lag_one=lag,
                           first_half_s=dt[:cut].mean(), second_half_s=dt[cut:].mean(),
                           frame_mean_s=np.diff(frame).mean(), frame_cv=np.diff(frame).std(ddof=1)/np.diff(frame).mean(),
                           first_hit_s=hit[0], last_hit_s=hit[-1], censored_tail_s=t[-1]-hit[-1],
                           endpoint_change_rev=y[-1]-y[0])
                active.append(row)
                if shift == 0:
                    print("Trace",i,n, *(round(row[k],4) for k in ["mean_s","median_s","lag_one","censored_tail_s"]))
                cycles.extend(dict(trace=i, origin_offset=shift, number=j+1, level_rev=levels[j+1],
                              start_s=hit[j], end_s=hit[j+1], period_s=d,
                              period_frame_s=frame[j+1]-frame[j]) for j,d in enumerate(dt))
        for name in CONTROL:
            p, m = data[name+"_peaks"], data[name+"_m"]
            assert len(p) == len(m)+1 and np.all(np.diff(p) >= 0)
            valid = np.diff(p)>0
            assert np.isfinite(m[valid]).all()
            a = m[valid]/360
            passive.append(dict(trace=name, duration_s=(p[-1]-p[0])/250000,
                                intervals=len(a), net_revolutions=a[-1]-a[0],
                                total_absolute_revolutions=np.abs(np.diff(a)).sum(),
                                forward_levels=int(np.floor(a.max()-a[0])),
                                backward_levels=int(np.floor(a[0]-a.min()))))
    save("turns.csv", cycles)
    save("traces.csv", active)
    save("controls.csv", passive)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="Refresh the observation archive")
    parser.add_argument("--from-dir", type=Path, help="Local directory with the source workbook and six NPZ files")
    args = parser.parse_args()
    if args.fetch or args.from_dir or not PATH.exists():
        fetch(args.from_dir)
    main()
