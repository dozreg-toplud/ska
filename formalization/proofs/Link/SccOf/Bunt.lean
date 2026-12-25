import proofs.Link.SccOf.MissRoll
import proofs.Nock.Run

/-!
# The mold bunts of the roll of `+scc-of`


`ScoBunts sccCore`: the bunts `smB1` (`*(set bell)`, the mold `set` of the
hoon core, arm `6098`, on the mold `bell`, arm `382` of axis `31` of the
core) and `smB2` (`*bell`) return on the core of `+scc-of`; both by the
kernel (`evalFuel`, as in `tailBunt_run`).  `sco_miss` (`MissRoll.lean`)
takes them as its hypothesis `ScoBunts`.
-/

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel Tarjan Compiler

/-- The value of `smB1` on the core of `+scc-of`. -/
noncomputable def smB1V : Noun :=
  (evalFuel 3000 (C (A 0) (C (A 0) (C (A 0) (C (A 0) sccCore)))) smB1).getD (A 0)

/-- The value of `smB2` on the core of `+scc-of`. -/
noncomputable def smB2V : Noun :=
  (evalFuel 3000 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) sccCore)))))) smB2).getD (A 0)

theorem smB1_run : nock (C (A 0) (C (A 0) (C (A 0) (C (A 0) sccCore)))) smB1 = some smB1V :=
  nock_of_evalFuel (fuel := 3000) (by kernel_rfl)

theorem smB2_run : nock (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) sccCore)))))) smB2 = some smB2V :=
  nock_of_evalFuel (fuel := 3000) (by kernel_rfl)

end Link
end Formalization
