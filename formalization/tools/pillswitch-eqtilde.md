The switch to the pill of the short generator and the `=~` library (2026-12-05)
===============================================================================

Two edits of the author, no change of any arm:

1. `desk/gen/steel-pill.hoon` rewritten: the kernel slaps `desk/sys/hoon.hoon` once
   (`ride-our`), and the pill is made by one `+slap` of the generator's body against it
   (`+swat` of hoon.hoon from nothing, `+swat` of the library on it).  The old generator
   built hoon.hoon by itself first, so that the trap kept a self-compiled core.
2. `desk/lib/nock-compilation.hoon`: the cores are chained by one `=~  ..ride  ..  ==`
   in the place of `=>  ..ride` and the generator's own parser of a list of hoons
   (`+mist`); the generator parses the file with `tall`.

The pill changes from sha256 e27a301f..., 794,644 bytes, to sha256 cbc18347..., 794,640
bytes, built by `tools/pillarms/steelgen.sh` (the generator's body in the vere test
harness, no ship).

Executed in the harness on both pills (2026-12-05):

* the cores the two pills build are THE SAME NOUN (`=` and mug `0x3527.8531`);
* `nok`, the battery of the trap, the inner trap (hoon.hoon), the type of the library
  and the hoon.hoon core the trap keeps (axis 31 of the trap) are the same nouns;
* only the AST of the library (axis 61 of the trap) and its formula (axis 13) differ.

`tools/pillarms/switch.py` (3,199 arms and 1,678 batteries in both pills): 0 arms and 0
batteries changed, no hash name to rename, no noun literal outside `lemmas/Pill` lost.
`regen.sh` changes `core/Pill.lean`, `lemmas/Pill/Cue/{D0,J006,Root}.lean`,
`lemmas/Pill/Nouns/P014.lean` (the library's formula) and the sha256 lines of
`Arms.lean`, `Cuts.lean`, `Facts.lean`; the manifest (162 rows) reproduces every other
generated file.

THE KERNEL THAT RUNS THE GENERATOR IS NOT IN THE PILL (the author's question, executed).
The trap keeps the hoon.hoon core that ran `+swat`; that core comes from `ride-our`,
which is `desk/sys/hoon.hoon` compiled by the kernel's `+slap`.  Run under two kernels,
the harness's own (its `..swat` has mug `0x236d.1a7f`) and the ivory pill of urbit
develop 258dc7712f (`U3NC_IVORY`, mug `0x2c1d.a5bc`):

* in both, the core the trap keeps (mug `0x6a03.2c95`) is NOT the kernel's own, and IS the
  same noun as the one the old pill kept (hoon.hoon compiled by itself);
* the two pills are the same file byte for byte (sha256 cbc18347...).

So the bytes of the pill would change only with a kernel whose compiler makes other Nock of
the same hoon.hoon source; none of the two does.
