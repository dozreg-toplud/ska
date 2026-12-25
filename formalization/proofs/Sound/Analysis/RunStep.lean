import proofs.Sound.Analysis.WellFormedFacts

/-!
# `+run` after `fol-loop`, and the graph of the analysis

* `runDatum`: a model of the datum construction at the end of `+run:ska-callgraph` (the `=;` after `fol-loop`), which
  keeps the product well formed (`runDatum_wf`).
* `GraphWF`: every identity's subject sock and every product of the graph is well formed.  A write to the graph keeps
  it (`graphWF_put`).  The identities that `+analyze` is called on are well formed, first of all the root
  `[&+sub fol]` (`wf_root`).
* `codeOf`: the code table as `+ska-poke` builds it, a `put` per entry in the order of `~(rep by pruned)`.
-/

namespace Formalization
namespace SkaModel

open Nock

/-! ## `+run` after `fol-loop` -/

/-- `+msg-ca`: where two capes disagree, `&`.  The cell is not normalized. -/
def msgCa : Cape → Cape → Cape
  | a, b =>
    if a = b then a else
    match a, b with
    | Cape.cell ah aT, Cape.cell bh bT => Cape.cell (msgCa ah bh) (msgCa aT bT)
    | _, _ => Cape.yes

/-- `dark` in `+run`: `?@(bus | cape.bus)`. -/
def darkOf : Sock → Cape
  | Sock.void => Cape.no
  | Sock.mk c _ => c

/-- What `+run` makes of the result of `fol-loop`, from the old datum `old`
of the identity `[bus fol]` and whether the identity is in `moved`: the new
datum, whether it joins `moved`, and `changed`.  `callees` and `area` are not
in `Datum`.  The code requirement is `want` united with the old entry's cape
before the mask (`(app:ca (uni:ca want old) bus)` with
`old=?@(less-code.data | cape.less-code.data)`, that is `darkOf old.less`),
so it only grows across the passes of a loop.

The test of `moved` and the two tricks of `indi` and `seek` compare the
products through `+fold-dark` (`pf` in the Hoon: a product that changed in its
`[| |]` alone has not moved); `changed` compares them as they are.  `none`
where `+fold-dark` crashes (a cell cape over atom data).  Both products are
folded whatever the tests say: the first conjunct of the trick of `indi` is
`=((pf data-new) (pf data))`. -/
def runDatum (moved : Bool) (bus : Sock) (out : FolOut) (gen' : Gen) (old : Datum) :
    Option (Datum × Bool × Bool) :=
  let less := Ca.app (Ca.uni gen'.want (darkOf old.less)) bus
  let dark := darkOf bus
  let indi := Ca.lack gen'.indi dark
  let pm := mergeProd moved out.prod ⟨old.prod, old.map⟩
  (foldDark pm.sock).bind fun pmF => (foldDark old.prod).map fun oldF =>
  let moved' := moved || (decide (old.prod ≠ Sock.void) && decide ((pmF, pm.src) ≠ (oldF, old.map)))
  let indi' :=
    if (less, pmF, pm.src) = (old.less, oldF, old.map) ∧ indi ≠ old.indi then
      Ca.lack (msgCa indi old.indi) dark
    else indi
  let seek' :=
    if (less, pmF, pm.src, indi') = (old.less, oldF, old.map, old.indi) ∧ gen'.seek ≠ old.seek then
      msgCa gen'.seek old.seek
    else gen'.seek
  let d : Datum := ⟨out.nomm, less, indi', seek', pm.sock, pm.src⟩
  (d, moved', decide ((d.less, d.prod, d.map, d.indi, d.seek) ≠ (old.less, old.prod, old.map, old.indi, old.seek)))

/-- **`+run` keeps the product well formed.** -/
theorem runDatum_wf {moved : Bool} {bus : Sock} {out : FolOut} {gen' : Gen} {old : Datum}
    (ho : WellFormed out.prod.sock) (hd : WellFormed old.prod) {r : Datum × Bool × Bool}
    (hr : runDatum moved bus out gen' old = some r) : WellFormed r.1.prod := by
  unfold runDatum at hr
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
  obtain ⟨pmF, -, oldF, -, rfl⟩ := hr
  exact wf_mergeProd moved (b := ⟨old.prod, old.map⟩) ho hd

/-! ## The graph and its writes -/

/-- The call graph `g`, as `+git-g` reads it. -/
abbrev Graph := Sock × Noun → Option Datum

/-- **The construction invariant**: every identity's subject sock and every
product in the graph is well formed. -/
def GraphWF (g : Graph) : Prop := ∀ i d, g i = some d → WellFormed i.1 ∧ WellFormed d.prod

/-- The graph with `i` set to `d`, as `~(put by g)`. -/
def Graph.put (g : Graph) (i : Sock × Noun) (d : Datum) : Graph :=
  fun j => if j = i then some d else g j

/-- The graph without `i`, as `~(del by g)`. -/
def Graph.del (g : Graph) (i : Sock × Noun) : Graph :=
  fun j => if j = i then none else g j

theorem graphWF_put {g : Graph} {i : Sock × Noun} {d : Datum} (hg : GraphWF g) (hi : WellFormed i.1)
    (hd : WellFormed d.prod) : GraphWF (g.put i d) := by
  intro j e hj
  unfold Graph.put at hj
  split at hj
  · rename_i h; subst h; cases hj; exact ⟨hi, hd⟩
  · exact hg j e hj

theorem graphWF_empty : GraphWF (fun _ => none) := fun _ _ h => by cases h

/-- The root of a `%dire` poke, `[&+sub fol]`, is well formed. -/
theorem wf_root (sub : Noun) : WellFormed (Sock.mk Cape.yes sub) := wf_yes sub

/-! ## The code table of a poke -/

/-- The code table as `+ska-poke` builds `dats` from the graph: a `put`
under the bell `[less-code fol]` per entry, in the order of the list (that
of `~(rep by pruned)`), a later one replacing an earlier one. -/
def codeOf : List Entry → Bell → Option Nomm
  | [] => fun _ => none
  | e :: es => fun bl => if bl = ⟨e.d.less, e.fol⟩ then some e.d.nomm else codeOf es bl

end SkaModel
end Formalization
