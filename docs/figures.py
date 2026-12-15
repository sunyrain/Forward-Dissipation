"""Build the README trajectory and a web preview of manuscript Figure 1.

Run from the repository root with python docs/figures.py.
The trajectory is a schematic, not one of the simulated records.
"""
from math import hypot
from pathlib import Path
import runpy
import sys

import matplotlib
matplotlib.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch, Rectangle

HERE = Path(__file__).resolve().parent
INK, GREY, GUIDE = "#162D3B", "#536879", "#D6E2E7"
TEAL, RUST = "#00776B", "#B7441C"


def draw_turn():
    fig = plt.figure(figsize=(11.6, 4.25), facecolor="white")
    ax = fig.add_axes([0, 0, 1, 1], xlim=(0, 1160), ylim=(425, 0))
    ax.axis("off")

    def label(x, y, value, color=INK, size=13, align="center", bold=False):
        ax.text(x, y, value, color=color, family="DejaVu Sans", fontsize=size,
                ha=align, va="center", weight="bold" if bold else "normal")

    def line(a, b, color=GUIDE, width=1, style="-"):
        ax.plot(*zip(a, b), color=color, lw=width, ls=style, solid_capstyle="round")

    def arrow(a, b, color, width=2, shape="-|>"):
        ax.add_patch(FancyArrowPatch(a, b, arrowstyle=shape, shrinkA=0, shrinkB=0,
                                     mutation_scale=14, lw=width, color=color))

    def connection(a, b, forward, reverse):
        dx, dy = b[0]-a[0], b[1]-a[1]
        length = hypot(dx,dy)
        ux, uy = dx/length, dy/length
        for side, color in ((1, forward), (-1, reverse)):
            start, end = (a, b) if side == 1 else (b, a)
            arrow((start[0]+side*(33*ux-7*uy), start[1]+side*(33*uy+7*ux)),
                  (end[0]-side*(33*ux+7*uy), end[1]-side*(33*uy-7*ux)), color)

    label(32, 40, "A ring with one side state", size=16, align="left", bold=True)
    label(495, 40, "One path to a net forward turn", size=16, align="left", bold=True)
    line((460, 28), (460, 397))
    sites = [(75, 215), (230, 115), (230, 315), (390, 115)]
    for i in range(3):
        connection(sites[i], sites[(i+1) % 3], TEAL, GREY)
    connection(sites[1], sites[3], RUST, RUST)
    for i, site in enumerate(sites):
        col = RUST if i == 3 else TEAL
        ax.add_patch(Circle(site, 27, ec=col, lw=2.3,
                            fc="#FFF2EB" if i == 3 else "#E6F6F3"))
        label(*site, ["1", "2", "3", "H"][i], col, size=16, bold=True)
    label(390, 165, "side state", RUST, 12)
    arrow((36, 383), (73, 383), TEAL, 2.5)
    label(85, 383, "forward", TEAL, align="left")
    arrow((250, 383), (213, 383), GREY, 2.5)
    label(263, 383, "backward", GREY, align="left")

    x0, stop = 575, 1100
    levels = [315, 245, 175, 105]
    label(519, 81, "Steps", GREY, 11.5)
    for i, y in enumerate(levels):
        label(538, y, f"+{i}" if i else "0", GREY, 12.5)
        line((x0, y), (stop, y), style=(0, (3, 3)))
    # The excursion from site 2 to H and back has no winding displacement.
    ax.add_patch(Rectangle((676, 104), 76, 212, fc="#FFF1E8", zorder=-1))
    label(714, 147, "Visit to H", RUST, 12, bold=True)
    arrow((714, 166), (714, 227), RUST, 1.45)
    line((stop, 105), (stop, 323), color=TEAL, style=(0, (3, 3)))
    label(stop, 80, "First arrival", TEAL, 12, align="right", bold=True)
    xs = [x0, 634, 800, 876, 974, stop]
    ys = [levels[k] for k in [0, 1, 0, 1, 2, 3]]
    for i in range(1, len(xs)):
        line((xs[i-1], ys[i-1]), (xs[i], ys[i-1]), TEAL, 3.4)
        line((xs[i], ys[i-1]), (xs[i], ys[i]), GREY if i == 2 else TEAL, 3.4)
    line((676, 245), (752, 245), RUST, 4.2)
    for x, y in [(x0, 315), (stop, 105)]:
        ax.add_patch(Circle((x, y), 7.3, facecolor=TEAL, edgecolor="white", lw=1.2, zorder=3))
    label(788, 278, "Backstep", GREY, 11.8, align="right")
    arrow((x0, 356), (stop, 356), INK, 1.35, "<->")
    label((x0+stop)/2, 388, r"Measured time  $\tau$", INK, 14, bold=True)
    fig.savefig(HERE/"figures"/"turn.png", dpi=200, facecolor="white")
    plt.close(fig)


def draw_cost():
    # Reuse the exact same calculation and axes as in the manuscript.
    calculations = HERE.parent/"calculations"
    sys.path.insert(0, str(calculations))
    fig = runpy.run_path(str(calculations/"figure.py"))["fig"]
    fig.savefig(HERE/"figures"/"cost.png", dpi=300, facecolor="white", pad_inches=0.08,
                bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    draw_turn()
    draw_cost()
