import proofs.Link.Support.StdLib
import proofs.Link.Library.Lists
import proofs.Link.Library.Arith
import proofs.Link.Library.Sock
import proofs.Link.Library.ModelFacts
import proofs.Link.Library.In
import proofs.Link.Library.By
import proofs.Sound.Optimizer.OptSwitch
import proofs.Link.Library.Higher
import proofs.Link.Library.Sets
import proofs.Link.Library.So
import proofs.Link.Library.Ca
import proofs.Link.Library.Pi
import proofs.Link.Library.Bits
import proofs.Link.Library.LSet
import proofs.Link.Library.Rep
import proofs.Link.Library.SetOps
import proofs.Link.Library.MapOps
import proofs.Link.Library.TSet
import proofs.Link.Library.JugOps
import proofs.Link.Library.RunBy
import proofs.Link.Library.AnyBy

/-!
# The library links (the 222 library arms the compiler reaches)

One file per core of the library beside this one (`proofs/Link/Library/<Core>.lean`, each importing
`proofs.Link.Support.StdLib`), each imported here; the generated second facts (`proofs/generated/Link/*/SecondFact.lean`) import
this file.  A link becomes known to the link scripts (`proofs/generated/tools/linkgen/secondfact.py`) by one line of
`proofs/generated/tools/linkgen/registry-lib.txt`.
-/
