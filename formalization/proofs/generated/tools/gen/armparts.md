# The arm parts: `loopcut.py`, `sprestcut.py`, `rfcut.py`

Files: the three scripts in `proofs/generated/tools/gen/`, the list `MANIFEST.tsv` and its runner
`manifest.py`. Outputs: the three Lean files in `proofs/generated/ArmParts/`.

## 1. What cutting an arm into parts buys

Most arms of the compiler are linked to their Lean model by the generated tables. Three pieces of Nock are
linked by hand instead, because their proofs follow the Hoon line by line: the second half of `+ska-poke`
(the half that bakes the result of the analysis), the loop over strongly connected classes inside that
half, and the gate `+register-fast`.

A proof by hand cannot work on the formula as one noun. The second half of `+ska-poke` is a formula of
1,120 cells, and a statement about "the fifth push of this formula" would have to spell that push out. So
each of the three scripts cuts its formula into named parts, one per line or group of lines of the Hoon,
and writes them as Lean definitions.

For example `sprestcut.py` sees that the formula is a chain of fourteen pushes,

    [op_0 P_0 [op_1 P_1 ... [op_13 P_13 END]]]

and gives every pushed part the name of its Hoon line: `srDat` for the gate `dat`, `srRoot` for
`root-bell`, `srBake` for the call of `+bake-graph`, `srLoop` for the loop over the classes, and so on. It
also names what is left after each push (`srK0` to `srK14`).

Two things follow, and they are what the cut buys.

1. Each step of the proof by hand is small. The fact that the rest after push `i` is "push part `i`, then
   the rest after push `i+1`" holds by `rfl`, so the proof walks the chain one push at a time and its
   statements name parts and never show Nock.
2. The cut is checked. One theorem, proved by Lean's kernel by evaluation, says that the top name is the
   formula that stands in the pill. So the names cannot drift from the pill: if the cut were wrong, that
   theorem would fail.

## 2. Why they are generated and not typed

The parts are found by their shape, not by axis. `rfcut.py` matches the formula of `+register-fast`
against the shape of its Hoon (the tests, the twelve debug prints, the two loops), and `loopcut.py` finds
the traps and the gates of the loop the same way. When the compiler changes and the pill is built again,
the scripts run again and write the new parts. If an arm has changed its shape, the script that cuts it
stops with an error, which is the signal that the proof by hand has to be looked at.

## 3. How they are run

`MANIFEST.tsv` has one line per script: its name, its command, and the Lean file it writes. `manifest.py`
runs each line. A script either writes its Lean file whole, or prints text that `manifest.py` puts between
the two marker lines `-- BEGIN gen NAME` and `-- END gen NAME` of the target file. `pillarms/regen.sh`
calls `manifest.py` as its last step, so a new pill refreshes the three files with everything else.

## 4. What is trusted

Nothing. The definitions are tied to the pill by the kernel-checked theorem of section 1, and everything
else about them is proved in the hand-written files of `proofs/Link/Analysis/`.
