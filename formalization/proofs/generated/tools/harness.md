# The harness `nct`: the program that runs Hoon for the tools

## 1. What it is

Three tools of the formalization need to run Nock: `linkgen/skadump.sh` (the compiler's analysis of its own
code), `pillarms/runpill.sh` (a Hoon expression on the pill, used to list the arms of the pill), and
`pillarms/steelgen.sh` (builds a steel pill from a desk). None of them boots a ship. Each of them starts
one program, gives it the source of a Hoon gate and a sample, and reads what the gate prints with `~&`.
That program is called the harness here, and its binary is called `nct`. It is NOT in the repository.
The three scripts take its path from the environment variable `SKA_NCT`:

    export SKA_NCT=/path/to/nct

When the variable is not set, or names no executable file, a script stops with one line that names this
document.

## 2. Where it comes from

The harness is the test program `nock-compile-test` of the runtime. Its source is
`pkg/vere/nock_compile_tests.c`, and `build.zig` has a target of the same name.

1. Repository: `git@github.com:dozreg-toplud/vere.git`.
2. Commit: `def5372aeb3b4fdc9c970e1f5ada9163e9084817` (2026-11-16). The branches
   `dozreg/ska-nock-compile`, `dozreg/ska-nock-compile-emit` and `dozreg/ska-nock-compile-jit` contain it.
3. Build command, from the root of that checkout, with zig 0.15.2:

       U3NC_BUILD_ONLY=1 zig build nock-compile-test -Doptimize=ReleaseFast -Dno-lto -p OUT

   The binary is then `OUT/bin/nock-compile-test`. The file `nct` is a copy of it: both have the SHA-256
   `10f289018891d9a1dea4714ff573d9004f5fe3d9da674dbf4f8493a84ae36181`.

The commit and the command are those of the build whose binary made the committed files. That build has
not been repeated since. A binary built this way uses the instructions of the processor it was built on
(AVX-512 on the author's machine), so a copy does not run on every processor, and another machine has to
build its own.

## 3. How the tools use it

The harness is driven by environment variables whose names start with `U3NC_`. The tools set these.

1. `U3NC_PROBE` is the source of a Hoon gate. The harness compiles it against the kernel and runs it on one
   sample. The tools pass `|=(a=* .*(-.a +.a))`, a gate that takes a pair of a subject and a formula and
   runs the formula.
2. `U3NC_PROBE_FILE` names a file whose bytes become the sample, as one atom. For `skadump.sh` that file is
   the pill followed by the text of `skadump.hoon`.
3. `U3NC_PROBE_SAMX` is a Hoon expression that turns that atom into the real sample. For `skadump.sh` it
   cues the pill, takes the library core and its type out of it, and compiles the text against that type.
   The result is the pair of a subject and a formula that the gate of item 1 runs.
4. `U3NC_ONLY=n` asks for the ordinary interpreter of the runtime (`u3n`) alone. Without it the harness
   runs every computation a second time with the runtime's other interpreter (`u3nc`, the one that runs
   code compiled by SKA) and compares the two results, which is what the program was written for.
5. `U3NC_PROBE_OFF=mink` turns the jets of the core `mink` off before the run.
6. `U3NC_LOOM=32` sets the size of the runtime's memory to 2^32 bytes.

For example, `skadump.sh` runs

    U3NC_LOOM=32 U3NC_ONLY=n U3NC_PROBE='|=(a=* .*(-.a +.a))' U3NC_PROBE_OFF=mink \
      U3NC_PROBE_FILE=sample.bin U3NC_PROBE_SAMX=@samx.hoon nct

and then reads the lines that `skadump.hoon` printed.

## 4. What the proof takes from it

Nothing in the proof rests on the harness being right. What it produces is checked afterwards.

1. The dump of `skadump.sh` is checked row by row by the Lean checker (see the document of skadump).
2. The list of arms that `runpill.sh` prints gives axes into the pill. Each Lean statement about an arm is
   an equation "the noun at this axis of the pill is this formula", and Lean's kernel proves it by
   evaluation.
3. The pill of `steelgen.sh` is the object the theorem is about. The theorem holds for the bytes of
   `pill/steel.pill` whatever produced them.

So the harness is needed to make the generated files again, and it is not needed to build or to check the
proof.

## 5. Who needs it

A reader who wants to check the proof does not need the harness: `lake build` reads only the committed
files. The harness is needed to make the generated files again, which happens when the compiler changes:
a new pill (`steelgen.sh`), its arm table (`runpill.sh`) and its dump (`skadump.sh`).
