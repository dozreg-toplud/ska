# pillarms: finding the arms of the compiler inside the pill

Files: the directory `proofs/generated/tools/pillarms/`. Main output: `proofs/generated/Pill/Arms.lean`.

## 1. What the problem is

The pill is one noun, and a noun has no names in it. The proofs, however, speak of arms: "the formula of
`+meet-sure`", "the battery of the core that `+run` builds". Something has to say where in the noun each
arm is, and it has to say so again after every change of the compiler, because any edit of the Hoon moves
the axes. These tools do that from the pill alone, so that no axis is ever typed by hand.

"The arms of the pill" means: every arm of every core that the compiler's library is made of, each with
the place of its formula in the pill.

## 2. The arm table (`armtab.hoon`, `armtab.py`, `armtab.json`)

The pill keeps the Hoon type of its library core next to the core, at axis 12 of its trap. `armtab.hoon`
walks that type. It follows the chain of cores that the library is built from, and for each core it lists
every arm of the battery with two axes: the axis of the arm in the battery, and the axis of the arm in the
core, which is the number a caller writes in `[9 axis ...]`. `runpill.sh` runs this Hoon with the Hoon
compiler that is in the pill, in about two seconds.

The result is `armtab.json`. On the committed pill it has 1,691 cores and 3,239 arms. Each has a path:

1. `s6` is the seventh core of that chain, counted from the outside (`s0` is the outer core with `+poke`).
2. `s6/meet-sure` is the arm `+meet-sure` of that core.
3. `s6/meet-sure/$` is the arm `$` of the gate that `+meet-sure` produces, that is, the body of the gate.
4. Deeper paths go into cores that an arm builds, for example `s6/comp/$/run/$` for the body of `+run`
   inside the door `+comp`.

For example the entry of `s6/meet-sure` is `{bax: 3548, cax: 5596, abs: 1045980, kind: gate}`: the arm is
at axis 3548 of the battery of `s6`, at axis 5596 of the core `s6`, and at axis 1,045,980 of the whole
core of the pill.

`armtab.py names` then finds each path in the actual noun of the pill and records which generated Lean
definition holds it (`names.json`). While doing so it checks that every battery has its arms exactly at
the axes of the table.

## 3. `Arms.lean` (`armlean.py`)

`armlean.py` writes, for each arm that a proof uses, four Lean declarations in the namespace
`Formalization.Pill.armtab`. For `+meet-sure` they are

    def «s6/meet-sure».arm : Noun := ...            -- the formula, as a part of a named noun of the pill
    abbrev «s6/meet-sure».bax : Nat := 3548         -- its axis in the battery
    abbrev «s6/meet-sure».cax : Nat := 5596         -- its axis in the core
    theorem «s6/meet-sure».arm_at :
      slot? «s6/meet-sure».bax «s6».bat = some «s6/meet-sure».arm := by kernel_rfl

The theorem is the point. It says that the formula really is at that axis of that battery, and Lean's
kernel proves it by looking. So a proof that needs "the arm at axis 5596 of the core is the formula of
`+meet-sure`" cites `armtab.«s6/meet-sure».arm_at` and never states a number.

Only the arms that some Lean file cites are written, which keeps the file small. The list
of cited arms is `cited.json`, and `axischeck.py` makes it.

## 4. The checks and the cuts

1. `axischeck.py` reads every axis that a Lean file or a comment gives for a named arm and compares it
   with the table. Its report is `axischeck.txt`. A line `MISS` there is a number in a comment or a proof
   that no longer fits the pill.
2. `cuts.py` writes `proofs/generated/Pill/Cuts.lean`. Some proofs need a name for a part inside an arm,
   for example the battery of the second core that the arm builds, or the chain of tests of a `?-`. The
   file `cuts.tsv` declares each such part by what it is ("the core number 1 of arm `s6/comp/$/run/$`"), and
   `cuts.py` finds it in the formula. Since the part is described and not addressed by axis, it survives
   a reorder of the Hoon.

The three scripts above share the library `pilltab.py`, which cues the pill and finds, for every path of
the table, the noun of its battery or formula. `switch.py OLD.pill NEW.pill` uses the same library to
report what a change of the compiler did: the arms whose Nock changed, by path, and the Lean files that
name them.

## 5. Running them

`regen.sh [PILL]` runs everything that depends on the pill, with the pill as the only input: the three
forms of the pill (see the document of the pill), the arm table, the names, the axis check, `Arms.lean`,
`Cuts.lean`, and the scripts of `tools/gen`. After a change of the compiler the procedure is: build the new
pill, run `regen.sh`, run `lake build`. Then only the theorems about arms whose Nock really changed can
fail.

`runpill.sh` and `steelgen.sh` need the harness (see the document of the harness).

## 6. What is trusted

Nothing here is trusted. The table could be wrong, and then some `arm_at` would not be accepted by the
kernel, or a later proof would be about a formula that does not do what the model does and would fail.
The Hoon type that the table is read from plays no part in the final statement.
