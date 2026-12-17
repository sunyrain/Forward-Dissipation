"""Compare the first simulated stream with the outward-rounded implementation."""
import csv
from double_dot import HERE, draw, SEED, SIZES, R, write
from certify_clock import from_times

if __name__ == "__main__":
    t = draw(SIZES[-1], SEED).tolist()
    with (HERE/"streams.csv").open() as f:
        stream = {int(row["cycles"]):row for row in csv.DictReader(f) if row["stream"] == "0"}
    rows = []
    for size in SIZES:
        n = int(size)
        result = from_times(t[:n], R, m=1+int((n.bit_length()-1)**.5))
        score = float(stream[n]["time_joint"])
        row = dict(cycles=n, stream=0, seed=SEED, floating=score, rounded=str(result["lower"]),
                   value=float(result["lower"]), rejected=int(result["reject"]), method=result["reason"])
        print(row, flush=True)
        assert row["rejected"] == int(stream[n]["time_joint_reject"])
        assert abs(row["value"]-score) <= 1/n+1.e-12
        rows.append(row)
        write("rounding.csv", rows)
