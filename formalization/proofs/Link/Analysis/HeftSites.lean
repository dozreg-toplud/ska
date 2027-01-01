import proofs.Sound.Analysis.HeldGraph

/-!
# `+heft-sites` with its calls split

`heftSitesH` is `Held.heftSites` with the case `%2` split by what the run tests: no callee, a callee with no memo
key, one with a key that is a cell (the subject is handed on whole) and one with a key that is an atom.  The second
fact of the trap of `+heft-sites` is stated at it, `heftSites_eqH` is the equation.
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-- **`+heft-sites`**, the case of a call split by its callee and its key. -/
def heftSitesH : Nomm → Cape → Cape → List (Bell × Cape × Cape) → Option (List (Bell × Cape × Cape))
  | Nomm.cons p q, hub, fub, out => (heftSitesH p hub fub out).bind fun o => heftSitesH q hub fub o
  | Nomm.n0 _, _, _, out => some out
  | Nomm.n1 _, _, _, out => some out
  | Nomm.n3 p, hub, fub, out => heftSitesH p hub fub out
  | Nomm.n4 p, hub, fub, out => heftSitesH p hub fub out
  | Nomm.n5 p q, hub, fub, out => (heftSitesH p hub fub out).bind fun o => heftSitesH q hub fub o
  | Nomm.n6 p q r, hub, fub, out =>
    (heftSitesH p hub fub out).bind fun o => (heftSitesH q hub fub o).bind fun o' => heftSitesH r hub fub o'
  | Nomm.n7 p q, hub, fub, out =>
    (heftSitesH p hub fub out).bind fun o => (Held.heft p hub).bind fun h => (Held.heft p fub).bind fun f =>
      heftSitesH q h f o
  | Nomm.n10 _ v q, hub, fub, out => (heftSitesH v hub fub out).bind fun o => heftSitesH q hub fub o
  | Nomm.n12 p q, hub, fub, out => (heftSitesH p hub fub out).bind fun o => heftSitesH q hub fub o
  | Nomm.n2 p q Option.none, hub, fub, out => (heftSitesH p hub fub out).bind fun o => heftSitesH q hub fub o
  | Nomm.n2 p q (some (b, some (Noun.cell _ _), _)), hub, fub, out =>
    (heftSitesH p hub fub out).bind fun o => (heftSitesH q hub fub o).map fun o' => (b, Cape.no, Cape.no) :: o'
  | Nomm.n2 p q (some (b, Option.none, _)), hub, fub, out =>
    (heftSitesH p hub fub out).bind fun o => (heftSitesH q hub fub o).bind fun o' =>
      (Held.heft p hub).bind fun h => (Held.heft p fub).map fun f => (b, h, f) :: o'
  | Nomm.n2 p q (some (b, some (Noun.atom _), _)), hub, fub, out =>
    (heftSitesH p hub fub out).bind fun o => (heftSitesH q hub fub o).bind fun o' =>
      (Held.heft p hub).bind fun h => (Held.heft p fub).map fun f => (b, h, f) :: o'
  | Nomm.n11s _ q _, hub, fub, out => heftSitesH q hub fub out
  | Nomm.n11d _ h q _, hub, fub, out => (heftSitesH h hub fub out).bind fun o => heftSitesH q hub fub o
  | Nomm.mean p b q _ _, hub, fub, out =>
    (heftSitesH p hub fub out).bind fun o => (Held.heft p hub).bind fun h => (Held.heft p fub).bind fun f =>
      heftSitesH q hub fub ((b, h, f) :: o)

/-- The split function is the model. -/
theorem heftSites_eqH : ∀ (n : Nomm) (hub fub : Cape) (out : List (Bell × Cape × Cape)),
    Held.heftSites n hub fub out = heftSitesH n hub fub out := by
  intro n
  induction n with
  | n2 p q info ihp ihq =>
    intro hub fub out
    rcases info with _ | ⟨b, _ | _ | _, s⟩ <;>
      simp [Held.heftSites, heftSitesH, ihp, ihq, Option.map_eq_bind, Function.comp_def]
  | _ => intro hub fub out; simp_all [Held.heftSites, heftSitesH]

end Link
end Formalization
