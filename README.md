
# Repo Hierarchy:
- /verilog/ : include all verilog and system verilog files
- /scripts/ : include all yosys and python scripts
- /yosys_output/ : include all yosys output files such as .aig and .map files
- /abc_output/ : include all abc output files such as .cex and .pla files


# Requirements:
- [yosys](https://github.com/YosysHQ/yosys)
- [abc](https://github.com/berkeley-abc/abc)


# Usage Example:

- Run an example
```
bash scripts/fast_run_exp.sh -fasrimpb smallboom_miter_clean
```

- If the example hasn't been cleaned yet
```
python3 scripts/transform_verilog.py --input verilog/smallboom_miter.sv --output verilog/smallboom_miter_clean.sv --top top --option remove_f_blocks
```

- Build the full 10-design benchmark assets (flattened Verilog + AIG + map + relation)
```
python3 scripts/build_benchmark.py --output-dir output/benchmark --keep-going
```

- Build full benchmark assets and BTOR2 together
```
python3 scripts/build_benchmark.py --output-dir output/benchmark --with-btor --keep-going
```

- Build only one benchmark design (example: Rocket)
```
python3 scripts/build_benchmark.py --design rocket_clean --output-dir output/benchmark
```

- Reuse existing generated artifacts and only fill missing designs
```
python3 scripts/build_benchmark.py --output-dir output/benchmark --skip-existing --keep-going
```

- Clone latest SymbiYosys (SBY)
```
git clone https://github.com/YosysHQ/sby solvers/sby
```

- Run SBY with `rIC3` (prove) and `pono` (bmc) on one design
```
python3 scripts/run_sby_backends.py --design gcd_miter --output-root output/sby_jobs
```

- Run SBY on all benchmark designs
```
python3 scripts/run_sby_backends.py --output-root output/sby_jobs --keep-going
```

- Note: In SBY, `rIC3` is used in `prove` mode and `pono` is used in `bmc` mode.

# Docker:

To build the docker image run
```bash
docker build -t "shortcutlogic" docker/
```

For VSCode devcontainer support, it's important that the docker image is called "shortcutlogic".
