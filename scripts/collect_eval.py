#!/bin/python3
"""Batch evaluation runner for SecIC3 verification experiments.

Iterates over benchmark designs and verification techniques, runs the
fast_run_exp.sh pipeline for each combination, and collects solver
results into a timestamped log file.

Usage:
    python3 scripts/collect_eval.py [--timeout MINUTES]
"""

import argparse
import datetime
import os
import signal
import shutil
import subprocess
import sys
import time
from typing import Callable

# ---------------------------------------------------------------------------
# CLI arguments
# ---------------------------------------------------------------------------

parse = argparse.ArgumentParser()
parse.add_argument(
    "--timeout", dest="timeout", default="60", help="timeout in minutes"
)
parse.add_argument(
    "--designs",
    dest="designs",
    default="all",
    help="comma-separated design labels to run, or 'all'",
)
parse.add_argument(
    "--techniques",
    dest="techniques",
    default="all",
    help="comma-separated technique labels to run, or 'all'",
)
parse.add_argument(
    "--list",
    dest="list_only",
    action="store_true",
    help="list available design and technique labels, then exit",
)
args = parse.parse_args()

USER_TIMEOUT = round(float(args.timeout) * 60)
# Add a small grace period (5 %, capped at 60 s) so the subprocess has time
# to clean up before the outer timeout fires.
TIMEOUT = USER_TIMEOUT + min(60, round(USER_TIMEOUT * 0.05))

# ---------------------------------------------------------------------------
# Paths
# ---------------------------------------------------------------------------

scripts_folder = os.path.abspath(os.path.dirname(__file__))
eval_script = os.path.join(scripts_folder, "fast_run_exp.sh")

cwd = os.path.abspath(os.path.join(scripts_folder, ".."))
output_folder = os.path.join(cwd, "output")
os.makedirs(output_folder, exist_ok=True)
log_filename = os.path.join(
    output_folder, datetime.datetime.now().strftime("eval_%Y%m%d_%H%M.log")
)

# ---------------------------------------------------------------------------
# Benchmark designs  (short name -> verilog stem used by fast_run_exp.sh)
# ---------------------------------------------------------------------------

examples = {
    "multiplier": "multiplier_miter",
    "sodor": "sodor5_miter_clean",
    "rocket": "rocket_clean",
    "modexp": "rsa_modexp_miter",
    "secenclave": "SE_leakymul_miter",
    "cache": "cache_miter",
    "gcd": "gcd_miter",
    "fp_divider": "single_divider_ws_miter",
    "fp_multiplier": "single_multiplier_ws_miter",
    "fp_adder": "single_adder_ws_miter",
}

# ---------------------------------------------------------------------------
# Technique configurations
#
# base_flags are prepended to every run:
#   f = flatten, a = AIGER conversion
#
# Each technique entry maps a label to the additional flags passed to
# fast_run_exp.sh.  Prefixes:  abc_ = ABC/PDR back-end, ric3_ = rIC3 back-end
#   sc  = shortcut signals (m flag)
#   ept = predicate replacement with eq_init (spk flags)
#   epi = iterative predicate replacement (spdk flags)
#   epx = exhaustive predicate replacement (skpx flags)
# ---------------------------------------------------------------------------

base_flags = "fa"

technique_flags = {
    # ABC/PDR-based techniques
    "abc_orig": "ri",
    "sc": "rim",
    "ept": "rispk",
    "epi": "rispdk",
    "sc_ept": "rimspk",
    "sc_epi": "rimspdk",
    "epx": "riskpx",
    "sc_epx": "rimskpx",
    # rIC3-based techniques
    "ric3_orig": "g",
    "ric3_sc": "gm",
    "ric3_ept": "gskp",
    "ric3_sc_ept": "gmskp",
    "ric3_epi": "gskpd",
    "ric3_sc_epi": "gmskpd",
    "ric3_epx": "gskpx",
    "ric3_sc_epx": "gmskpx",
}

eval_order = technique_flags.keys()


def parse_selection(raw: str, choices, label: str) -> list[str]:
    """Parse a comma-separated selection and validate it against known labels."""
    if raw == "all":
        return list(choices)
    selected = [item.strip() for item in raw.split(",") if item.strip()]
    unknown = sorted(set(selected) - set(choices))
    if unknown:
        print(f"Unknown {label} label(s): {', '.join(unknown)}", file=sys.stderr)
        print(f"Known {label} labels: {', '.join(choices)}", file=sys.stderr)
        sys.exit(2)
    return selected


def local_executable(*parts: str) -> str | None:
    """Return a repo-local executable if it exists."""
    candidate = os.path.join(cwd, *parts)
    return candidate if os.path.isfile(candidate) and os.access(candidate, os.X_OK) else None


selected_examples = parse_selection(args.designs, examples.keys(), "design")
selected_techniques = parse_selection(args.techniques, technique_flags.keys(), "technique")

if args.list_only:
    print("Designs:")
    print("\n".join(f"  {name}: {stem}" for name, stem in examples.items()))
    print("\nTechniques:")
    print("\n".join(f"  {name}: {base_flags}{flags}" for name, flags in technique_flags.items()))
    sys.exit(0)

abc_path = (
    local_executable("solvers", "abc_exp", "abc")
    or shutil.which("abc_exp")
)
ric3_baseline_path = (
    local_executable("solvers", "rIC3", "target", "release", "rIC3")
    or shutil.which("rIC3_baseline")
)
ric3_exp_path = (
    local_executable("target", "release", "rIC3_exp_latest")
    or local_executable("solvers", "rIC3_exp", "target", "release", "rIC3_exp_latest")
    or local_executable("target", "release", "rIC3")
    or local_executable("solvers", "rIC3_exp", "target", "release", "rIC3")
    or shutil.which("rIC3_exp_latest")
)

runner_env = os.environ.copy()
if abc_path:
    runner_env["ABC_EXP"] = abc_path
if ric3_baseline_path:
    runner_env["RIC3_BASELINE"] = ric3_baseline_path
if ric3_exp_path:
    runner_env["RIC3_EXP"] = ric3_exp_path


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def log_eval(
    *,
    example: str,
    result_file: str,
    flags: str,
    output_label: str,
    timeout: int,
    env: dict[str, str],
    valid_retcodes: dict[int, str] = {0: "ok"},
    log: Callable[[str], None],
):
    """Run a single evaluation and log its results.

    Executes fast_run_exp.sh with the given flags, then greps the result file
    for summary lines and verification status.
    """
    eval_args = f"-{flags} -O {output_label} {example}"
    cmd = f"{eval_script} {eval_args}"
    log(f">> {cmd}   ===> ")
    proc = None
    try:
        proc = subprocess.Popen(
            cmd,
            shell=True,
            cwd=cwd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env=env,
            start_new_session=True,
        )
        stdout, stderr = proc.communicate(timeout=timeout)
        if proc.returncode != 0:
            raise subprocess.CalledProcessError(
                proc.returncode, cmd, output=stdout, stderr=stderr
            )
    except subprocess.TimeoutExpired:
        if proc is not None and sys.platform != "win32":
            try:
                os.killpg(os.getpgid(proc.pid), signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                proc.communicate(timeout=5)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
                except ProcessLookupError:
                    pass
                proc.communicate()
        log(f"TIMEOUT ({USER_TIMEOUT}s)\n")
        return
    except subprocess.CalledProcessError as err:
        if err.returncode in valid_retcodes:
            log(f"{valid_retcodes[err.returncode]}\n")
        else:
            log(f"ERROR!!! (code {err.returncode})\n")
            log(repr(valid_retcodes))
            log(err.stderr.decode("utf-8"))
            return

    # Extract key-value summary lines from the result file
    cmd = f"grep ' : ' {result_file}"
    log(f">> {cmd}   ===> ")
    try:
        results = subprocess.run(cmd, shell=True, cwd=cwd, capture_output=True)
        log("ok\n")
        log(results.stdout.decode("utf-8"))
    except subprocess.TimeoutExpired:
        log(f"TIMEOUT ({USER_TIMEOUT}s)\n")
    except subprocess.CalledProcessError as err:
        log(f"ERROR!!! (code {err.returncode})\n")
        log(err.stderr.decode("utf-8"))
    finally:
        log("\n\n")

    # Extract verification status or solver statistics
    cmd = (
        f"grep -E -A 200 -m 1 "
        f"'(Verification .* successful)|(Block =)|(SolverStatistic.*)' {result_file}"
    )
    log(f">> {cmd}   ===> ")
    try:
        results = subprocess.run(cmd, shell=True, cwd=cwd, capture_output=True)
        log("ok\n")
        log(results.stdout.decode("utf-8"))
    except subprocess.TimeoutExpired:
        log(f"TIMEOUT ({USER_TIMEOUT}s)\n")
    except subprocess.CalledProcessError as err:
        log(f"ERROR!!! (code {err.returncode})\n")
        log(err.stderr.decode("utf-8"))
    finally:
        log("\n\n")


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

with open(log_filename, "w") as log_file:

    def log(msg: str):
        """Write a message to both the log file and stdout."""
        log_file.write(msg)
        log_file.flush()
        print(msg, end="", flush=True)

    log(f"Performing evaluations with TIMEOUT {USER_TIMEOUT}s\n\n")

    # --- Check that abc_exp is available -----------------------------------
    log("#### Ensuring `abc_exp` is available ####\n")
    if abc_path:
        log(f"ok: {abc_path}\n")
    elif any("ric3" not in tech for tech in selected_techniques):
        log("ERROR: ABC/PDR techniques selected, but abc_exp is unavailable.\n")
        log("Build it with: make -C solvers/abc_exp\n")
        sys.exit(1)
    else:
        log("not needed for selected techniques\n")

    log("\n\n")

    # --- Check that rIC3 is available --------------------------------------
    needs_ric3_baseline = "ric3_orig" in selected_techniques
    needs_ric3_exp = any(
        tech.startswith("ric3_") and tech != "ric3_orig"
        for tech in selected_techniques
    )

    log("#### Ensuring baseline `rIC3` is available ####\n")
    if ric3_baseline_path:
        log(f"ok: {ric3_baseline_path}\n")
    elif needs_ric3_baseline:
        log("WARNING: ric3_orig selected, but baseline rIC3 is unavailable; that run will be skipped.\n")
        log("Build it with: cargo build --release --manifest-path solvers/rIC3/Cargo.toml\n")
    else:
        log("not needed for selected techniques\n")

    log("\n\n")

    log("#### Ensuring `rIC3_exp` is available ####\n")
    if ric3_exp_path:
        log(f"ok: {ric3_exp_path}\n")
    elif needs_ric3_exp:
        log("WARNING: rIC3_exp techniques selected, but rIC3_exp is unavailable; those runs will be skipped.\n")
        log("Build it with: cargo build --release\n")
    else:
        log("not needed for selected techniques\n")

    log("\n\n")

    # --- Run all technique × benchmark combinations -----------------------
    for tech in selected_techniques:
        if tech == "ric3_orig" and not ric3_baseline_path:
            log(f"#### Skipping technique {tech}: baseline rIC3 unavailable ####\n\n")
            continue
        if tech.startswith("ric3_") and tech != "ric3_orig" and not ric3_exp_path:
            log(f"#### Skipping technique {tech}: rIC3_exp unavailable ####\n\n")
            continue

        for name in selected_examples:
            ex = examples[name]
            log(f"#### Evaluating technique {tech} on example {name} #### \n")

            if "ric3" in tech:
                result_file = os.path.join(
                    output_folder, f"{ex}_{tech}_exp", "*.log"
                )
                valid_retcodes = {0: "unknown", 10: "unsafe", 20: "safe"}
            else:
                result_file = os.path.join(
                    output_folder, f"{ex}_{tech}_exp", "*_interpreted.log"
                )
                valid_retcodes = {0: "ok"}

            # SE_leakymul_miter needs reuse flag (-n) to keep pre-built artifacts
            flags = base_flags
            if name == "secenclave":
                flags += "n"
            flags += technique_flags[tech]

            log_eval(
                example=ex,
                result_file=result_file,
                flags=flags,
                output_label=tech,
                timeout=TIMEOUT,
                env=runner_env,
                valid_retcodes=valid_retcodes,
                log=log,
            )
            time.sleep(1)
