#!/usr/bin/env python3
import argparse
import csv
import os
import shutil
import subprocess
import time
from pathlib import Path


BENCHMARK_STEMS = [
    "multiplier_miter",
    "rsa_modexp_miter",
    "gcd_miter",
    "single_adder_ws_miter",
    "single_multiplier_ws_miter",
    "single_divider_ws_miter",
    "SE_leakymul_miter",
    "cache_miter",
    "sodor5_miter_clean",
    "rocket_clean",
]


def resolve_designs(requested, input_root):
    if requested:
        return requested

    # Prefer benchmark list order, filtered by existing flatten.sv.
    result = []
    for stem in BENCHMARK_STEMS:
        if (input_root / stem / "flatten.sv").exists():
            result.append(stem)
    if result:
        return result

    # Fallback: discover from directory names.
    return [p.name for p in sorted(input_root.iterdir()) if (p / "flatten.sv").exists()]


def write_ric3_sby(sby_file: Path, flatten_rel: str, timeout_s: int):
    sby_file.write_text(
        "\n".join(
            [
                "[options]",
                "mode prove",
                "wait on",
                f"timeout {timeout_s}",
                "",
                "[engines]",
                f"aiger rIC3 --engine ic3 --time-limit {timeout_s}",
                "",
                "[script]",
                "read -formal -sv flatten.sv",
                "chformal -lower",
                "prep -top top",
                "flatten",
                "memory -nordff",
                "setundef -undriven -init -zero",
                "",
                "[files]",
                flatten_rel,
                "",
            ]
        )
    )


def write_pono_sby(sby_file: Path, flatten_rel: str, timeout_s: int, depth: int):
    sby_file.write_text(
        "\n".join(
            [
                "[options]",
                "mode bmc",
                "wait on",
                f"depth {depth}",
                f"timeout {timeout_s}",
                "",
                "[engines]",
                "btor pono",
                "",
                "[script]",
                "read -formal -sv flatten.sv",
                "chformal -lower",
                "prep -top top",
                "flatten",
                "memory -nomap",
                "setundef -undriven -init -zero",
                "",
                "[files]",
                flatten_rel,
                "",
            ]
        )
    )


def run_sby(root: Path, sby_py: Path, sby_file: Path, workdir: Path, extra_paths: dict):
    cmd = ["python3", str(sby_py), "-f", "-d", str(workdir)]
    if "rIC3" in extra_paths:
        cmd += ["--rIC3", extra_paths["rIC3"]]
    if "pono" in extra_paths:
        cmd += ["--pono", extra_paths["pono"]]
    cmd += [str(sby_file)]

    start = time.time()
    completed = subprocess.run(cmd, cwd=root)
    elapsed = time.time() - start

    status_file = workdir / "status"
    status = "UNKNOWN"
    if status_file.exists():
        raw = status_file.read_text().strip()
        status = raw.split()[0] if raw else "UNKNOWN"

    return completed.returncode, elapsed, status


def main():
    parser = argparse.ArgumentParser(
        description="Run latest SBY with rIC3 (prove) and pono (bmc) backends on SecIC3 benchmarks."
    )
    parser.add_argument(
        "--design",
        action="append",
        default=[],
        help="Benchmark stem to run (repeatable). If omitted, run all available.",
    )
    parser.add_argument(
        "--input-root",
        default="output/benchmark",
        help="Directory that contains <design>/flatten.sv.",
    )
    parser.add_argument(
        "--output-root",
        default="output/sby_jobs",
        help="Directory to store generated .sby files and run outputs.",
    )
    parser.add_argument(
        "--sby",
        default="solvers/sby/sbysrc/sby.py",
        help="Path to sby.py from cloned latest SBY repository.",
    )
    parser.add_argument(
        "--ric3",
        default=shutil.which("rIC3") or "rIC3",
        help="Path to rIC3 executable.",
    )
    parser.add_argument(
        "--pono",
        default=shutil.which("pono") or "pono",
        help="Path to pono executable.",
    )
    parser.add_argument(
        "--prove-timeout",
        type=int,
        default=3600,
        help="Timeout (seconds) for the rIC3 prove task.",
    )
    parser.add_argument(
        "--bmc-timeout",
        type=int,
        default=3600,
        help="Timeout (seconds) for the pono bmc task.",
    )
    parser.add_argument(
        "--bmc-depth",
        type=int,
        default=80,
        help="BMC depth for pono backend.",
    )
    parser.add_argument(
        "--skip-ric3",
        action="store_true",
        help="Skip rIC3 prove jobs.",
    )
    parser.add_argument(
        "--skip-pono",
        action="store_true",
        help="Skip pono bmc jobs.",
    )
    parser.add_argument(
        "--keep-going",
        action="store_true",
        help="Continue running remaining jobs after an error.",
    )
    args = parser.parse_args()

    root = Path(__file__).resolve().parents[1]
    os.chdir(root)

    input_root = Path(args.input_root)
    output_root = Path(args.output_root)
    output_root.mkdir(parents=True, exist_ok=True)

    sby_py = Path(args.sby)
    if not sby_py.exists():
        raise SystemExit(f"sby.py not found: {sby_py}")

    designs = resolve_designs(args.design, input_root)
    if not designs:
        raise SystemExit(f"No designs found in {input_root}")

    rows = []
    had_error = False

    for idx, stem in enumerate(designs, start=1):
        flatten = input_root / stem / "flatten.sv"
        if not flatten.exists():
            msg = f"missing input: {flatten}"
            print(f"[{idx}/{len(designs)}] {stem}: {msg}")
            rows.append(
                {
                    "design": stem,
                    "backend": "none",
                    "status": "ERROR",
                    "returncode": "",
                    "elapsed_s": "0.0",
                    "workdir": "",
                    "error": msg,
                }
            )
            had_error = True
            if not args.keep_going:
                break
            continue

        print(f"[{idx}/{len(designs)}] {stem}")
        rel_flatten = str(flatten)

        stem_out = output_root / stem
        stem_out.mkdir(parents=True, exist_ok=True)

        if not args.skip_ric3:
            sby_file = stem_out / "ric3_prove.sby"
            workdir = stem_out / "ric3_prove"
            write_ric3_sby(sby_file, rel_flatten, args.prove_timeout)
            print(f"  - run rIC3 prove via SBY")
            rc, elapsed, status = run_sby(
                root,
                sby_py,
                sby_file,
                workdir,
                {"rIC3": args.ric3},
            )
            rows.append(
                {
                    "design": stem,
                    "backend": "rIC3_prove",
                    "status": status,
                    "returncode": str(rc),
                    "elapsed_s": f"{elapsed:.1f}",
                    "workdir": str(workdir),
                    "error": "" if rc == 0 else "sby returned non-zero",
                }
            )
            if rc != 0:
                had_error = True
                if not args.keep_going:
                    break

        if not args.skip_pono:
            sby_file = stem_out / "pono_bmc.sby"
            workdir = stem_out / "pono_bmc"
            write_pono_sby(sby_file, rel_flatten, args.bmc_timeout, args.bmc_depth)
            print(f"  - run pono bmc via SBY")
            rc, elapsed, status = run_sby(
                root,
                sby_py,
                sby_file,
                workdir,
                {"pono": args.pono},
            )
            rows.append(
                {
                    "design": stem,
                    "backend": "pono_bmc",
                    "status": status,
                    "returncode": str(rc),
                    "elapsed_s": f"{elapsed:.1f}",
                    "workdir": str(workdir),
                    "error": "" if rc == 0 else "sby returned non-zero",
                }
            )
            if rc != 0:
                had_error = True
                if not args.keep_going:
                    break

    summary = output_root / "summary.csv"
    with open(summary, "w", newline="") as f:
        writer = csv.DictWriter(
            f,
            fieldnames=["design", "backend", "status", "returncode", "elapsed_s", "workdir", "error"],
        )
        writer.writeheader()
        writer.writerows(rows)

    ok_count = sum(1 for r in rows if r["returncode"] == "0")
    print(f"\nSummary: {ok_count}/{len(rows)} jobs returned rc=0")
    print(f"CSV: {summary}")

    if had_error:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
