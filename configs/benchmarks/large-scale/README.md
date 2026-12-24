# Large-scale runs on several GPUs

This directory runs one training step of a large AI model on a simulated cluster of 2,048, 4,096 and 7,168 GPUs. The simulator, Days, follows every packet of the network. The largest run needs four NVIDIA H100 cards together. You need no knowledge of the simulator to follow this guide: you run one script, step by step, and send back one small archive.

Three words appear often:

- A **card** is a real GPU in your machine. The **simulated GPUs** exist only in the simulation.
- An **engine** is a part of Days that carries out a simulation: one engine uses the cards, another one the processors. All engines must give exactly the same result.
- The **digest** is a short number that is computed from the complete result. Two runs with the same digest have the same result.

## What the machine needs

| | 2,048 GPUs | 4,096 GPUs | 7,168 GPUs |
|---|---|---|---|
| Free memory on each of four cards | 15 GB | 35 GB (estimate) | 75 GB |
| Free host memory | 100 GB | 250 GB (estimate) | 700 GB |

- Linux on x86-64 with `git`, `gcc` and `curl`.
- NVIDIA driver 580 or newer.
- 50 GB of free disk space in the directory of the clone.
- No other program on the cards, and no other large program on the processors. A second program does not make the result wrong, but its time cannot be used.
- No root access. The script writes only below the cloned directory, apart from the packages that Rust downloads to `$HOME/.cargo`, and it never stops or changes a program of another person.

## Install Rust and CUDA 13

Skip a part that the machine already has. Both go to your home directory and need no root access.

Rust:

```bash
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal
. "$HOME/.cargo/env"
```

If Rust is already there, run `rustup update stable` instead; the build needs Rust 1.100 or newer.

The CUDA toolkit, only if `nvcc --version` does not print release 13 or newer. This installs the toolkit and leaves the driver as it is:

```bash
curl -LO https://developer.download.nvidia.com/compute/cuda/13.2.1/local_installers/cuda_13.2.1_595.58.03_linux.run
sh cuda_13.2.1_595.58.03_linux.run --silent --toolkit --toolkitpath="$HOME/cuda-13.2" --no-man-page
export PATH="$HOME/cuda-13.2/bin:$PATH"
```

The script also finds a toolkit in `$HOME/cuda-*` or `/usr/local/cuda-13*` when `nvcc` is not on the `PATH`.

## Get the version

```bash
git clone https://github.com/iQua/days.git
cd days
git checkout large-scale-1
cd configs/benchmarks/large-scale
```

We tell you which version to use: `large-scale-1` first and `large-scale-2` later. In a clone that exists already, run `git fetch --tags` and then `git checkout` with the new version. The results of an earlier version stay where they are.

## The steps

Run the steps in this order. Each one ends with a line `STEP <name>: DONE`. The steps `build`, `test`, `calibrate`, `main` and `reference` go on when you close the terminal or press Ctrl-C; `./run.sh status` shows where they are.

| Command | Time | What it does |
|---|---|---|
| `./run.sh check` | seconds | compares the machine with the table above |
| `./run.sh build` | about 10 minutes | builds the simulator for the cards |
| `./run.sh test` | about 10 minutes | runs one small simulation on the processors, on each card and on all cards together |
| `./run.sh calibrate` | 3 to 6 hours (estimate) | simulates 2,048 GPUs, for which the correct result is known, and then 4,096 GPUs |
| `./run.sh main` | 5 to 10 hours (estimate) | simulates 7,168 GPUs on the cards |
| `./run.sh reference` | about one day (estimate) | simulates 7,168 GPUs on the processors and compares the result with `main` |

In the first session, run `check`, `build`, `test` and `calibrate`, then `pack`, and send us the archive. Start `main` when we have answered, and run `pack` again after it. `reference` comes later, with the version `large-scale-2`.

### If a step does not end with `DONE`

- **`NOT STARTED`**: something was missing, for example another program uses a card. The line says what. Nothing was run. When it is solved, give the same command again.
- **`check` says `FAILED`**: install or free what the lines with `MISSING` name, and run `./run.sh check` again.
- **`FAILED`** or **interrupted** in any other step: please do not repeat the step and do not change anything. Run `./run.sh pack` and send us the archive. The script refuses to repeat such a step by itself.

### Send the results

```bash
./run.sh pack
```

This works at any time, also after a failure. It prints the path and the size of one archive with the outputs of all steps, the memory and card measurements of every second, and the description of the machine. The archive has a few megabytes. It contains the names of the programs that used the most processor time during a run, without their owners or arguments, and the paths of the clone, which can contain your user name.

### Remove everything

Delete the cloned directory. Delete `$HOME/cuda-13.2` too if you installed the toolkit only for this.

## What a run does

Before a run on the cards, the script asks the simulator for its plan: the memory that it needs on each card. It stops there if a plan does not fit. If a memory area on a card turns out to be too small, the simulator starts the run again with a larger one; if that does not fit on the card, the step ends with `FAILED` and a line that says so, and everything written until then is kept. During a run it writes the state of the machine every second. If less than 20 GB of host memory are free, it stops the run, so that other programs on the machine are not in danger.

A run begins with a phase on the processors that prepares the network. It happens twice, because the script asks for the plan first. For 7,168 GPUs we expect 3 to 4 hours for both together. The cards are idle during this time and nothing new is printed. This is normal, so please do not interrupt the step. `./run.sh status` shows for how long it has been running. The cards then work until the end of the simulation, and at the end the processors collect the result and compute the digest.

The files of the steps are in `results/large-scale/` at the top of the clone, with one directory per version and per run. In the directory of a run, `log` is the output of the simulator, `gpu.csv` and `host.csv` are the measurements, and `what-ran.txt` holds the version, the command and the hashes of the program and its inputs.

## Settings

The first lines of `run.sh` list variables that change a step, for example another list of cards:

```bash
CARDS=0,1 ./run.sh test
```

Give the same settings to `check`, `test`, `calibrate` and `main`. Please use the defaults unless we ask for something else.

## The input files

| File | What |
|---|---|
| `w2048.toml`, `w4096.toml`, `w7168.toml` | the simulated clusters: servers with 8 GPUs, one network card of 400 Gb/s per GPU, and a two-tier network |
| `moe-w2048.txt`, `moe-w4096.txt`, `moe-w7168.txt` | the operations of the training step, a mixture-of-experts language model with 48 layers. The three files differ only in the number of GPUs in the first line. They were written by AICB, a workload generator of the SimAI project. |
| `SimAI.conf` | the settings file `astra-sim-alibabacloud/inputs/config/SimAI.conf` of SimAI at commit `f5efb5a`, unchanged. SimAI is Copyright (c) 2024 Alibaba Group, Apache License 2.0. |
| `inputs.sha256` | the hashes of these files; every step compares them first |
