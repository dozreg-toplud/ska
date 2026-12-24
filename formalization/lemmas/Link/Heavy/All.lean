import lemmas.Link.All
import lemmas.Link.Gen.Sect.L2
import lemmas.Link.Heavy.RunTrap
import lemmas.Link.Heavy.RunDoor
import lemmas.Link.Heavy.MonoRun
import lemmas.Link.Heavy.RunParts
import lemmas.Link.Heavy.Full

/-! # The root of the heavy audit

The generated tables of `tools/linkgen/tables-heavy.txt` (their layer one has rows over the memory cap of the local
audit) and, in this folder, whatever is proved from them.  No file outside `lemmas/Link/Heavy` imports this folder or
one of those tables: `ma-heavy.sh` builds them on the second machine beside the whole local set. -/
