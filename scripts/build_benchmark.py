#!/usr/bin/env python3
import argparse
import csv
import os
import shlex
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class BenchmarkDesign:
    paper_name: str
    stem: str


BENCHMARKS = [
    BenchmarkDesign("Multiplier", "multiplier_miter"),
    BenchmarkDesign("Modexp", "rsa_modexp_miter"),
    BenchmarkDesign("GCD", "gcd_miter"),
    BenchmarkDesign("FP_ADD", "single_adder_ws_miter"),
    BenchmarkDesign("FP_MUL", "single_multiplier_ws_miter"),
    BenchmarkDesign("FP_DIV", "single_divider_ws_miter"),
    BenchmarkDesign("SecEnclave", "SE_leakymul_miter"),
    BenchmarkDesign("Cache", "cache_miter"),
    BenchmarkDesign("Sodor", "sodor5_miter_clean"),
    BenchmarkDesign("Rocket", "rocket_clean"),
]


def normalize(token: str) -> str:
    return "".join(ch for ch in token.lower() if ch.isalnum())


def run_step(cmd, log_path: Path, timeout_s: int, env):
    start = time.time()
    with open(log_path, "w") as log_file:
        log_file.write(f"$ {shlex.join(cmd)}\\n\\n")
        log_file.flush()
        try:
            subprocess.run(
                cmd,
                stdout=log_file,
                stderr=subprocess.STDOUT,
                timeout=timeout_s,
                check=True,
                env=env,
            )
            return True, time.time() - start, ""
        except subprocess.TimeoutExpired:
            return False, time.time() - start, f"timeout after {timeout_s}s"
        except subprocess.CalledProcessError as err:
            return False, time.time() - start, f"exit code {err.returncode}"


def parse_aig_header(aig_path: Path):
    if not aig_path.exists():
        return None
    with open(aig_path, "rb") as f:
        header = f.readline().decode("ascii", errors="replace").strip()
    parts = header.split()
    if len(parts) < 6 or parts[0] != "aig":
        return None
    try:
        m, i, l, o, a = map(int, parts[1:6])
    except ValueError:
        return None
    return {"M": m, "I": i, "L": l, "O": o, "A": a, "header": header}


def resolve_designs(requested_tokens):
    by_stem = {d.stem: d for d in BENCHMARKS}
    by_norm = {normalize(d.paper_name): d for d in BENCHMARKS}
    by_norm.update({normalize(d.stem): d for d in BENCHMARKS})

    resolved = []
    if not requested_tokens:
        return BENCHMARKS

    for token in requested_tokens:
        if token in by_stem:
            resolved.append(by_stem[token])
            continue
        key = normalize(token)
        if key in by_norm:
            resolved.append(by_norm[key])
            continue
        raise ValueError(f"Unknown design token: {token}")

    keep = {d.stem for d in resolved}
    return [d for d in BENCHMARKS if d.stem in keep]


def main():
    parser = argparse.ArgumentParser(
        description=(
            "Build SecIC3 benchmark assets (flatten.sv, flatten.aig, map, relation, "
            "and optional flatten.btor2)."
        )
    )
    parser.add_argument(
        "--design",
        action="append",
        default=[],
        help="Design name or stem (repeatable). If omitted, build all 10 benchmarks.",
    )
    parser.add_argument(
        "--list",
        action="store_true",
        help="List available designs and exit.",
    )
    parser.add_argument(
        "--output-dir",
        default="output/benchmark",
        help="Output directory root.",
    )
    parser.add_argument(
        "--flatten-timeout",
        type=int,
        default=1800,
        help="Timeout in seconds for flatten step per design.",
    )
    parser.add_argument(
        "--aig-timeout",
        type=int,
        default=1800,
        help="Timeout in seconds for AIG step per design.",
    )
    parser.add_argument(
        "--with-btor",
        action="store_true",
        help="Also generate flatten.btor2 for each design.",
    )
    parser.add_argument(
        "--btor-timeout",
        type=int,
        default=1800,
        help="Timeout in seconds for BTOR2 step per design.",
    )
    parser.add_argument(
        "--skip-existing",
        action="store_true",
        help="Skip designs with all required outputs already present.",
    )
    parser.add_argument(
        "--no-assumption",
        action="store_true",
        help="Disable ASSUME_ON while flattening.",
    )
    parser.add_argument(
        "--yosys-bin",
        default="",
        help="Override Yosys binary passed via SECIC3_YOSYS.",
    )
    parser.add_argument(
        "--keep-going",
        action="store_true",
        help="Continue even if one design fails.",
    )
    args = parser.parse_args()

    if args.list:
        print("Available benchmark designs:")
        for d in BENCHMARKS:
            print(f"  - {d.paper_name:10s} -> {d.stem}")
        return

    try:
        targets = resolve_designs(args.design)
    except ValueError as err:
        raise SystemExit(str(err))

    root = Path(__file__).resolve().parents[1]
    os.chdir(root)

    output_root = Path(args.output_dir)
    output_root.mkdir(parents=True, exist_ok=True)

    env = os.environ.copy()
    if args.yosys_bin:
        env["SECIC3_YOSYS"] = args.yosys_bin

    rows = []
    had_error = False

    print(f"Building {len(targets)} benchmark designs into {output_root}")
    if args.with_btor:
        print("BTOR2 output enabled")

    for idx, design in enumerate(targets, start=1):
        design_dir = output_root / design.stem
        design_dir.mkdir(parents=True, exist_ok=True)

        flatten_sv = design_dir / "flatten.sv"
        flatten_aig = design_dir / "flatten.aig"
        flatten_map = design_dir / "flatten.map"
        flatten_relation = design_dir / "flatten.relation"
        flatten_priority = design_dir / "flatten.priority"
        flatten_btor2 = design_dir / "flatten.btor2"

        required = [flatten_sv, flatten_aig, flatten_map, flatten_relation, flatten_priority]
        if args.with_btor:
            required.append(flatten_btor2)

        existing_ok = all(p.exists() for p in required)
        if args.skip_existing and existing_ok:
            stats = parse_aig_header(flatten_aig)
            print(f"[{idx}/{len(targets)}] {design.stem}: skipped (existing)")
            rows.append(
                {
                    "paper_name": design.paper_name,
                    "design_stem": design.stem,
                    "status": "skipped_existing",
                    "flatten_s": "0.0",
                    "aig_s": "0.0",
                    "btor_s": "0.0",
                    "total_s": "0.0",
                    "I": stats["I"] if stats else "",
                    "L": stats["L"] if stats else "",
                    "O": stats["O"] if stats else "",
                    "A": stats["A"] if stats else "",
                    "M": stats["M"] if stats else "",
                    "error": "",
                }
            )
            continue

        print(f"[{idx}/{len(targets)}] {design.stem}: flatten")
        flatten_cmd = [
            "python3",
            "scripts/transform_verilog.py",
            "--input",
            f"verilog/{design.stem}.sv",
            "--output",
            str(flatten_sv),
            "--top",
            "top",
            "--option",
            "flatten",
        ]
        if args.no_assumption:
            flatten_cmd.append("--no_assumption")

        ok_flat, flat_s, flat_err = run_step(
            flatten_cmd, design_dir / "flatten.log", args.flatten_timeout, env
        )
        if not ok_flat:
            had_error = True
            print(f"  flatten failed: {flat_err}")
            rows.append(
                {
                    "paper_name": design.paper_name,
                    "design_stem": design.stem,
                    "status": "flatten_failed",
                    "flatten_s": f"{flat_s:.1f}",
                    "aig_s": "0.0",
                    "btor_s": "0.0",
                    "total_s": f"{flat_s:.1f}",
                    "I": "",
                    "L": "",
                    "O": "",
                    "A": "",
                    "M": "",
                    "error": flat_err,
                }
            )
            if not args.keep_going:
                break
            continue

        print(f"[{idx}/{len(targets)}] {design.stem}: verilog_to_aig")
        aig_cmd = [
            "python3",
            "scripts/transform_verilog.py",
            "--input",
            str(flatten_sv),
            "--output",
            str(flatten_aig),
            "--top",
            "top",
            "--option",
            "verilog_to_aig",
        ]
        ok_aig, aig_s, aig_err = run_step(aig_cmd, design_dir / "aig.log", args.aig_timeout, env)

        btor_s = 0.0
        ok_btor = True
        btor_err = ""
        if args.with_btor:
            print(f"[{idx}/{len(targets)}] {design.stem}: verilog_to_btor")
            btor_cmd = [
                "python3",
                "scripts/transform_verilog.py",
                "--input",
                str(flatten_sv),
                "--output",
                str(flatten_btor2),
                "--top",
                "top",
                "--option",
                "verilog_to_btor",
            ]
            ok_btor, btor_s, btor_err = run_step(
                btor_cmd, design_dir / "btor.log", args.btor_timeout, env
            )

        stats = parse_aig_header(flatten_aig)

        if ok_aig and ok_btor:
            status = "ok"
        elif not ok_aig and not ok_btor:
            status = "aig_btor_failed"
        elif not ok_aig:
            status = "aig_failed"
        else:
            status = "btor_failed"

        if status != "ok":
            had_error = True

        error_parts = []
        if not ok_aig:
            error_parts.append(f"aig: {aig_err}")
        if not ok_btor:
            error_parts.append(f"btor: {btor_err}")
        error_msg = " | ".join(error_parts)

        if status == "ok" and stats:
            print(
                f"  done in {flat_s + aig_s + btor_s:.1f}s | "
                f"I={stats['I']} L={stats['L']} O={stats['O']} A={stats['A']}"
            )
        elif status == "ok":
            print(f"  done in {flat_s + aig_s + btor_s:.1f}s | AIG header parse failed")
        else:
            print(f"  partial/failed: {error_msg}")

        rows.append(
            {
                "paper_name": design.paper_name,
                "design_stem": design.stem,
                "status": status,
                "flatten_s": f"{flat_s:.1f}",
                "aig_s": f"{aig_s:.1f}",
                "btor_s": f"{btor_s:.1f}",
                "total_s": f"{flat_s + aig_s + btor_s:.1f}",
                "I": stats["I"] if stats else "",
                "L": stats["L"] if stats else "",
                "O": stats["O"] if stats else "",
                "A": stats["A"] if stats else "",
                "M": stats["M"] if stats else "",
                "error": error_msg,
            }
        )

        if status != "ok" and not args.keep_going:
            break

    csv_path = output_root / "summary.csv"
    with open(csv_path, "w", newline="") as f:
        writer = csv.DictWriter(
            f,
            fieldnames=[
                "paper_name",
                "design_stem",
                "status",
                "flatten_s",
                "aig_s",
                "btor_s",
                "total_s",
                "I",
                "L",
                "O",
                "A",
                "M",
                "error",
            ],
        )
        writer.writeheader()
        writer.writerows(rows)

    ok_count = sum(1 for r in rows if r["status"] in ("ok", "skipped_existing"))
    print(f"\nSummary: {ok_count}/{len(rows)} designs ready")
    print(f"CSV: {csv_path}")

    if had_error:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
