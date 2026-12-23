import lemmas.Link.StdLib
import lemmas.Link.Lib.Lists
import lemmas.Link.Lib.Arith
import lemmas.Link.Lib.Sock
import lemmas.Link.Lib.ModelFacts
import lemmas.Link.Lib.In
import lemmas.Link.Lib.By
import lemmas.Link.Lib.ModelOpt
import lemmas.Link.Lib.Higher
import lemmas.Link.Lib.Sets
import lemmas.Link.Lib.So
import lemmas.Link.Lib.Ca
import lemmas.Link.Lib.Pi
import lemmas.Link.Lib.Bits
import lemmas.Link.Lib.LSet
import lemmas.Link.Lib.Rep
import lemmas.Link.Lib.SetOps
import lemmas.Link.Lib.MapOps
import lemmas.Link.Lib.TSet
import lemmas.Link.Lib.JugOps
import lemmas.Link.Lib.RunBy
import lemmas.Link.Lib.AnyBy

/-!
# The library links of track LIB (the 222 library arms the compiler reaches)

One file per core of the library beside this one (`lemmas/Link/Lib/<Core>.lean`, each importing
`lemmas.Link.StdLib`), each imported here; the generated layer two (`lemmas/Link/Gen/*/L2.lean`) imports this
file.  A link becomes known to the generator (`tools/linkgen/l2gen.py`, track PIL) by one line of
`lemmas/Link/Lib/registry.txt`.  The form a link must have: `K/scratch-2026-12-10/track-rn1/pil/LIB-HANDOVER.md`.
-/
