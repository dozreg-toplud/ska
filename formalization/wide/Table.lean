import lemmas.Link.Gen.Wide.Ok

/-!
# The whole-dump table of the pill link, as a separate audit target (track L2M)

`lemmas/Link/Gen/Wide` is the table of EVERY bell of the dump of the analysis that the compiler of the pill makes
of itself (`pill/skadump.jam`): about 62 MB of generated Lean, not committed.  `tools/linkgen/wide.sh all`
regenerates it from the tree alone, checks it against `tools/linkgen/wide.manifest` (the sha256 of the pill, of
the dump and of every generated file) and builds this library under a memory cap.

This module is where a proof READS the table: the three facts of the whole dump, under names that do not depend
on the generated files' layout.  It is in the library `wide` of the lake file, NOT in `lemmas`: nothing in
`lemmas.Link.All` imports it, and the default build of a clean tree does not need the table.
-/

namespace Formalization
namespace Link
namespace Wide

open Gen.Wide

/-- The rows of the whole dump are unique. -/
theorem tab_u : tab.all (rowU base) = true := Gen.Wide.tab_u

/-- **Every row of the whole dump passes the walk.** -/
theorem tab_ok : tabOK (st.vars base) tab fuel base = true := Gen.Wide.tab_ok

/-- The whole dump is closed under its calls. -/
theorem tab_cl : tab.all (rowCl (st.vars base) tab fuel base) = true := Gen.Wide.tab_cl

end Wide
end Link
end Formalization

#print axioms Formalization.Link.Wide.tab_u
#print axioms Formalization.Link.Wide.tab_ok
#print axioms Formalization.Link.Wide.tab_cl
