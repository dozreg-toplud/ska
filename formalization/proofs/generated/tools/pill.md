# The pill in Lean: `pill2core.py`, `pill2lean.py`, `pill2cue.py` and `nouns.py`

Files: the four scripts in `proofs/generated/tools/`. Input of all of them: `pill/steel.pill`, the file of
803,221 bytes that the theorem is about. Outputs: `core/Pill.lean` and the directory
`proofs/generated/Pill/`.

## 1. Why the pill exists in three forms

The final statement says "the Nock in this pill agrees with Nock". For that the pill has to be a Lean
object, and three different uses ask for three different forms.

1. The statement needs the pill exactly as the file is, so that a reader can check that the theorem speaks
   of the real file. That form is one number: the atom whose bytes are the bytes of the file. It is
   `Formalization.pill` in `core/Pill.lean`, written by `pill2core.py`.
2. The proofs need the pill as a tree of cells with names for its parts, because they speak of "the
   formula of `+ska-poke`" and not of bit 1,351,147 of a number. That form is the definitions in
   `proofs/generated/Pill/Nouns/`, written by `pill2lean.py`.
3. The two forms must be shown to be the same pill. The pill file is the jam of the noun, so the missing
   fact is `cue pill = some root`, where `root` is the tree of form 2. That fact is proved in
   `proofs/generated/Pill/Cue/`, written by `pill2cue.py`.

So only form 1 is read by eye. Forms 2 and 3 are generated, and Lean checks that they fit form 1.

## 2. `pill2core.py`: the pill as a number

`python3 pill2core.py pill/steel.pill core/Pill.lean` writes the definition `pill : Nat`. Lean cannot read
one literal of 800,000 bytes, so the number is given as a list of 785 chunks of 1024 bytes and a function
`glue` of three lines that puts them together.

`python3 pill2core.py --check pill/steel.pill core/Pill.lean` goes the other way: it reads the chunks back
out of the Lean file and compares them with the pill file byte for byte. This is the command of the README
with which a reader confirms that `core/Pill.lean` is the file. The header of `core/Pill.lean` also gives
the size and the SHA-256 of the pill.

## 3. `pill2lean.py`: the pill as a tree with names

The script cues the pill, runs the pill's own formula on its trap to get the core of the compiler, and
writes three things into `proofs/generated/Pill/`.

1. `Nouns/`: a chain of files `P000.lean`, `P001.lean` and following with the large nouns: `root` (the
   whole pill), `nok` and `trap` (its two events), `core` (what the pill builds), the layers of hoon.hoon,
   and inside `core` the cores `interp` (the interpreter), `cor` (the compiler) and `ana` (the analysis).
   Every cell that occurs more than once gets a definition of its own. Sharing matters here: the pill is
   a tree with very many repeated parts, and a definition per shared part keeps every Lean term small. A
   term is cut at 192 cells. A definition without a name of its own is named by a hash of its content,
   for example `Pill.nhc0c1273e0a1d`, so a part of the pill that did not change gets the same text again.
2. `Arm/`: one file per family of named arms. For example `Arm/Dec.lean` holds, for `+dec`, the axis of
   the arm in its core (`dec.axis`), the formula of the arm (`dec.arm`), the battery of the gate that
   the arm builds (`dec.battery`) and the formula of its loop (`dec.loop`).
3. `Facts.lean`: theorems, checked by Lean's kernel by evaluation, that the pill's formula run on the
   pill's trap gives the named core (`core_evalFuel`), and that the named arms stand at their axes.

## 4. `pill2cue.py`: the proof that the number is the tree

The script writes the files of `proofs/generated/Pill/Cue/`, which together prove `cue pill = some root`.
A direct evaluation of `cue` on a number of 6.4 million bits is beyond what the kernel can do in one
piece, so the proof is cut into pieces that the kernel can do.

1. `Win.lean` gives the bits of the pill in overlapping windows of 16,384 bits, each as its own literal
   with a proof that it is those bits of `pill`.
2. The files `J000.lean` and following define the nouns of the pill in the order in which their decoding
   ends, and the table of the nouns that a later back reference of the jam points to.
3. The files `D<bit>.lean` prove, for the noun that starts at each listed bit position, that decoding from
   that bit gives that noun. Each proof reads only its windows and the theorems of the nouns below it.
4. `Root.lean` puts the last of these together into `cue pill = some root`.

The same theorem is also what the first clause of the final statement, "the pill loads", is proved from.

## 5. `nouns.py`: nouns in Python

This is the library that the other tools import. It stores nouns as numbers into one table in which equal
nouns get the same number, so the pill takes little memory and equality of two nouns is equality of two
numbers. It has `cue`, `jam` and a plain Nock interpreter, with which `pill2lean.py` runs the pill's
formula.

There is a second file with the same name, `gen/nouns.py`, and it is a different library, not a copy. The
one here reads the pill itself, the bytes of `pill/steel.pill`. The one in `gen/` reads the Lean files that
`pill2lean.py` wrote, `proofs/generated/Pill/Nouns/*.lean` and `Arm/*.lean`, and gives a noun as a nested
Python tuple in which a named noun stays a name: the battery inside `dec.arm` is read as
`('R', 'dec.battery')`. The scripts of `gen/` need
that form because they write Lean text that refers to those names. So the scripts beside this file and in
`linkgen/` and `pillarms/` import the first, and the three scripts of `gen/` import the second.

## 6. When to run them

All three run again when `pill/steel.pill` changes, in this order, and `pillarms/regen.sh` does that. On an
unchanged pill they write the same text again, which is how the regeneration is tested.
