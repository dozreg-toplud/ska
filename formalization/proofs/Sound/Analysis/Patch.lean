import proofs.Sound.Analysis.Pi
import proofs.Sound.Analysis.NommSem

/-!
# `+patch-prod`, and the order of the socks

They are apart from `CallGraph.lean` because the model of `fol-loop` is below that file and needs the facts of
`Prov.lean` and `Stat.lean` about them.
-/

namespace Formalization
namespace SkaModel

open Nock

/-! ## Products -/

/-- The cons of two patched halves in `+patch-prod`: `+knit-fold:so` with `+cons:pi`. -/
def foldAnno (h t : Anno) : Anno := ⟨So.knitFold h.sock t.sock, Pi.cons h.src t.src⟩

/-- `+patch-prod`: the product of a function, with the provenance of its parts
in the function's subject, carried over to the subject sock `new`: a part
that comes from an axis of the subject is what `new` knows there; a part that
does not come from the subject stays.  `+pull:so` is called on an axis that is
not `0`, where it does not crash.

The halves are consed with `+knit-fold:so`: a part whose provenance is a cell need not be a cell on the new
subject (the function may return an atom of the subject there), so two halves of which nothing is known make
`|`, not `[| |]`. -/
def patchProd (s : Sock) (src : Noun) (new : Sock) : Anno :=
  if src = A 0 then ⟨s, src⟩ else
  if s = Sock.void then ⟨s, src⟩ else
  match src with
  | Noun.atom a => ⟨(So.pull new a).getD Sock.void, src⟩
  | Noun.cell h t => foldAnno (patchProd (So.hed s) h new) (patchProd (So.tel s) t new)

/-! ## Generalization by forgetting -/

/-- **`S` generalizes `T` by forgetting**: `S` is `T`, or a sock whose cape
is `|`, or the knit of generalizations of the head and the tail of `T`.
Its facts are in `Stat.lean`; it is defined here for `Answers.hitGen`. -/
inductive GenLe : Sock → Sock → Prop where
  | refl (T : Sock) : GenLe T T
  | no (T : Sock) (d : Noun) : GenLe T (Sock.mk Cape.no d)
  | knit {T S1 S2 : Sock} : GenLe (So.hed T) S1 → GenLe (So.tel T) S2 → GenLe T (So.knitFold S1 S2)

end SkaModel
end Formalization
