"""Check the archived files and optionally run the calculations and Lean proofs."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def check_files():
    seen = set()
    for line in (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        if path in seen or not path.is_relative_to(ROOT) or not path.is_file():
            raise SystemExit(f"Invalid or missing path: {name}")
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"SHA-256 mismatch: {name}")
        seen.add(path)
    for name in ("Forward-Dissipation.pdf", "source/main.tex", "README.md", "CITATION.cff",
                 "lean/lean-toolchain", "lean/checks.txt", "verify.py",
                 "research/check_networks.py",
                 "research/Forward-Turns.pdf",
                 "research/Forward-Turns.tex",
                 "research/Fixed-Queries.pdf",
                 "research/Fixed-Queries.tex",
                 "research/check_fixed.py",
                 "research/FixedQueries.lean",
                 "research/Multiple-Collisions.pdf",
                 "research/Multiple-Collisions.tex",
                 "research/MultipleCollisions.lean",
                 "research/check_collisions.py",
                 "research/audit_lean.py",
                 "research/Landing-Phases.pdf",
                 "research/Landing-Phases.tex",
                 "research/check_phases.py",
                 "research/LandingPhases.lean",
                 "research/Stationary-Turns.pdf",
                 "research/Stationary-Turns.tex",
                 "research/StationaryTurns.lean",
                 "research/check_stationary.py",
                 "research/continue_stationary.py",
                 "research/Finite-Network-Queries.pdf",
                 "research/Finite-Network-Queries.tex",
                 "research/NetworkQueries.lean",
                 "research/check_network_queries.py",
                 "research/Two-Landings.pdf",
                 "research/Two-Landings.tex",
                 "research/TwoLandings.lean",
                 "research/check_two_landings.py",
                 "research/Independent-Half.pdf",
                 "research/Independent-Half.tex",
                 "research/IndependentHalf.lean",
                 "research/check_independent_half.py",
                 "research/Affine-Line.pdf",
                 "research/Affine-Line.tex",
                 "research/AffineLine.lean",
                 "research/check_affine_line.py",
                 "research/Four-Laws.pdf",
                 "research/Four-Laws.tex",
                 "research/FourLaws.lean",
                 "research/check_four_laws.py",
                 "research/Periodic-Markers.pdf",
                 "research/Periodic-Markers.tex",
                 "research/PeriodicMarkers.lean",
                 "research/check_periodic_markers.py",
                 "research/Two-Class-Reduction.pdf",
                 "research/Two-Class-Reduction.tex",
                 "research/TwoClassReduction.lean",
                 "research/check_two_class.py",
                 "research/Five-Active-Laws.pdf",
                 "research/Five-Active-Laws.tex",
                 "research/FiveActiveLaws.lean",
                 "research/check_five_active_laws.py",
                 "research/Paired-Axes.pdf",
                 "research/Paired-Axes.tex",
                 "research/PairedAxes.lean",
                 "research/check_paired_axes.py",
                 "research/Five-Conditional-Laws.pdf",
                 "research/Five-Conditional-Laws.tex",
                 "research/FiveConditionalLaws.lean",
                 "research/check_five_conditional.py",
                 "research/Unequal-Five-Laws.pdf",
                 "research/Unequal-Five-Laws.tex",
                 "research/Five-Law-Graphs.pdf",
                 "research/Five-Law-Graphs.tex",
                 "research/Beyond-Adjacency.pdf",
                 "research/Beyond-Adjacency.tex",
                 "research/five/phases.py",
                 "research/five/aligned.py",
                 "research/five/aligned.cpp",
                 "research/five/checks/aligned.txt",
                 "research/five/extension.py",
                 "research/five/partitions.cpp",
                 "research/five/checks/extension.tsv",
                 "research/five/graphs.py",
                 "research/five/isolated.py",
                 "research/five/screen.cpp",
                 "research/five/certify.py",
                 "research/five/check_arithmetic.py",
                 "research/five/checks/counts.tsv",
                 "research/five/README.md",
                 "research/Three-Landings.pdf",
                 "research/Three-Landings.tex",
                 "research/ThreeLandings.lean",
                 "research/check_three_landings.py",
                 "research/Shorter-Windows.pdf",
                 "research/Shorter-Windows.tex",
                 "research/ShorterWindows.lean",
                 "research/check_shorter_windows.py",
                 "research/Two-Omissions.pdf",
                 "research/Two-Omissions.tex",
                 "research/TwoOmissions.lean",
                 "research/check_two_omissions.py",
                 "research/Uniform-Omissions.pdf",
                 "research/Uniform-Omissions.tex",
                 "research/UniformOmissions.lean",
                 "research/check_uniform_omissions.py",
                 "research/Unequal-Periods.pdf",
                 "research/Unequal-Periods.tex",
                 "research/UnequalPeriods.lean",
                 "research/check_unequal_periods.py",
                 "research/Equal-Periods.pdf",
                 "research/Equal-Periods.tex",
                 "research/EqualPeriods.lean",
                 "research/check_equal_periods.py",
                 "research/Mixed-Frequencies.pdf",
                 "research/Mixed-Frequencies.tex",
                 "research/MixedFrequencies.lean",
                 "research/check_mixed_frequencies.py",
                 "research/Active-Class.pdf",
                 "research/Active-Class.tex",
                 "research/ActiveClass.lean",
                 "research/check_active.py",
                 "research/Third-Graphs.pdf",
                 "research/Third-Graphs.tex",
                 "research/ThirdGraphs.lean",
                 "research/check_third_graphs.py",
                 "research/Uniform-Fraction.pdf",
                 "research/Uniform-Fraction.tex",
                 "research/UniformFraction.lean",
                 "research/check_uniform_fraction.py",
                 "research/Two-Grids.pdf",
                 "research/Two-Grids.tex",
                 "research/TwoGrids.lean",
                 "research/check_two_grids.py",
                 "research/Localized-Periods.pdf",
                 "research/Localized-Periods.tex",
                 "research/LocalizedPeriods.lean",
                 "research/check_localized_periods.py",
                 "research/Four-Landings.pdf",
                 "research/Four-Landings.tex",
                 "research/FourLandings.lean",
                 "research/check_four_landings.py",
                 "research/Generic-Windows.pdf",
                 "research/Generic-Windows.tex",
                 "research/GenericWindows.lean",
                 "research/check_generic_windows.py",
                 "research/Residue-Blocks.pdf",
                 "research/Residue-Blocks.tex",
                 "research/ResidueBlocks.lean",
                 "research/check_residue_blocks.py",
                 "research/Five-Turns.pdf",
                 "research/Five-Turns.tex",
                 "research/FiveTurns.lean",
                 "research/check_five_turns.py",
                 "research/Sparse-Splits.pdf",
                 "research/Sparse-Splits.tex",
                 "research/SparseSplits.lean",
                 "research/check_sparse_splits.py",
                 "research/README.md",
                 "experiments/requirements.txt",
                 "experiments/README.md",
                 "experiments/replay.py",
                 "experiments/observations.npz",
                 "lean/ForwardDissipation/Networks.lean",
                 "supplement/Forward-Dissipation-Companion.tex",
                 "supplement/Forward-Dissipation-Companion.pdf",
                 ):
        if ROOT / name not in seen:
            raise SystemExit(f"Missing manifest entry: {name}")
    print(f"Verified {len(seen)} files.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="rerun the numerical or symbolic checks")
    parser.add_argument("--lean", action="store_true", help="check formal proofs using the pinned toolchain")
    parser.add_argument("--experiments", action="store_true", help="regenerate the exploratory tables in temporary storage")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Please enable Python assertions.")
    check_files()
    python = [sys.executable, "-B"]
    if args.full:
        subprocess.run([*python, "checks/reproduce.py", "--full"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_networks.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_phases.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_stationary.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/continue_stationary.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_network_queries.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_two_landings.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_independent_half.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_affine_line.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_four_laws.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_periodic_markers.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_two_class.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_five_active_laws.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_paired_axes.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_five_conditional.py"], cwd=ROOT, check=True)
        for script in ("check_arithmetic.py", "graphs.py", "isolated.py", "certify.py",
                       "phases.py", "extension.py", "aligned.py"):
            subprocess.run([*python, f"research/five/{script}"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_three_landings.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_shorter_windows.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_two_omissions.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_uniform_omissions.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_unequal_periods.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_equal_periods.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_mixed_frequencies.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_active.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_third_graphs.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_uniform_fraction.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_two_grids.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_localized_periods.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_four_landings.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_generic_windows.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_residue_blocks.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_five_turns.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_sparse_splits.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_fixed.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_collisions.py"], cwd=ROOT, check=True)
    if args.experiments:
        subprocess.run([*python, "experiments/replay.py"], cwd=ROOT, check=True)
    if args.lean:
        subprocess.run([*python, "check.py"], cwd=ROOT / "lean", check=True)
        subprocess.run([*python, "research/audit_lean.py"], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
