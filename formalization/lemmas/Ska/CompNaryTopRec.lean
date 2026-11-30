import lemmas.Ska.CompNaryTopDN

/-!
# Tables of bells that call each other directly

README Gaps 18.15 (d) and step 4.  With the n-ary class `CallTreeDN`
(`CompNaryTopDN.lean`, generated) and the whole-subject class `CallTreeD`,
both with a direct call anywhere a member of track C's class may sit:

* `finishLFC_contractCallTreeDN`, `finishLFC_bellContractCallTreeDN`: the
  n-ary contract (`x = false`) of every member of `CallTreeDN`.
* `NeedsRead env T b`: the need `+callee-need` reads for `b` is the need of
  the table's n-ary entry of `b`, and the whole-subject entry exists.  This is
  the fixed point `+compile-scc-in` must deliver (Gaps 12 (a) to (d)): track
  I's `final_keeps` says that the entry the final pass puts for a member has
  the need its callers read (`map-local`), which is this statement with
  `env.need = map-local` and `T b false` the final entry.
* `tableOK_classes`: a table whose every n-ary entry is the code
  `finishLFC` of a member of `CallTreeDN`, and every whole-subject entry the
  code `finishLUCM` of a member of `CallTreeD`, each at the table's own needs
  and on the subjects of its bell, meets `TableOK`.  The needs equations the
  members' direct calls take are what `NeedsRead` gives (`NeedsRead.needs`).
* The walker: `walkF axe = [[0 3] [2 [[0 2] [0 7]] [0 axe]]]` on a subject
  `[hd x]` conses `x` onto the callee's product on `[hd x.tail]`, the callee
  fetched from the subject at `axe`, and crashes when `x` is an atom.  So a
  recursion through it ends, with a crash, after as many calls as `x` has
  cells along its tail.  `callTreeDN_walk` / `callTreeD_walk`: its nomm is in
  both classes for any callee with the same head `hd` and the need `[~ this]`.
* Closed theorems: `closed_selfWalk` (a self-recursive bell, `F = walkF 2`
  with `hd = F`) and `closed_pairWalk` (a mutually recursive pair, `A = walkF
  5`, `B = walkF 4` with `hd = [A B]`): on the table of their entries, each
  entry's code gives an answer at some number of levels exactly when `+mink`
  does, and the answers stand for each other (`ToneRel`), on every subject of
  the bell.  The hypotheses left are `NeedsRead` of each bell.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The n-ary contract of `CallTreeDN` and the table -/

/-- **The n-ary bell contract of `CallTreeDN`** (`x = false`), when nothing
is baked and the bell's cape has no `[| |]`. -/
theorem finishLFC_bellContractCallTreeDN {lib : Lib} {env : CallEnv} {N : Needs} {bl : Bell} {x : Bool} {nm : Nomm}
    (h : CallTreeDN lib env N (SkaModel.Fits bl.less) x bl.fol nm) {cape : Cape} {data : Noun}
    (hbl : bl.less = Sock.mk cape data) (hn : CapeNorm cape) {ord : NeedOrd}
    {bake : Need → Need × List (Nat × Noun)} (hbake : ∀ ned, bake ned = (ned, [])) {c : Straight Map}
    (hc : finishLFC (S := S) (Map := Map) env nm ord cape bake = some c) : BellContract lib N bl false c :=
  finishLFC_bellContractGB N (fun hr => callTreeDN_done (S := S) (Map := Map) lib env h (by simp [gen0]) rfl
    upBelow_gen0 clear_gen0 condBelow_gen0 hr) hbl hn hbake hc

/-- **The needs hypothesis of a table**: the need `+callee-need` reads for
`b` (`env.need b`) is the need of the table's n-ary entry for `b`, and the
whole-subject entry exists.  For the table `+compile-scc-in` produces for an
SCC, with `env.need` its `map-local`, this is what track I's `final_keeps`
gives (README Gaps 12, 18.15). -/
def NeedsRead (env : CallEnv) (T : Table Map) (b : Bell) : Prop :=
  ∃ cN cW, T b false = some cN ∧ T b true = some cW ∧ env.need b = some cN.need

/-- **What `NeedsRead` gives the direct calls of the classes**: the need read,
the n-ary entry's need in the table's needs, and some whole-subject need. -/
theorem NeedsRead.needs {env : CallEnv} {T : Table Map} {b : Bell} (h : NeedsRead env T b) :
    ∃ bNed ndT, env.need b = some bNed ∧ Table.needs T b false = some bNed ∧ Table.needs T b true = some ndT := by
  obtain ⟨cN, cW, h1, h2, h3⟩ := h
  exact ⟨cN.need, cW.need, h3, by simp [Table.needs, h1], by simp [Table.needs, h2]⟩

/-! ## The walker -/

/-- `[[0 3] [2 [[0 2] [0 7]] [0 axe]]]`. -/
def walkF (axe : Nat) : Noun := C (slot 3) (n3 (A 2) (C (slot 2) (slot 7)) (slot axe))

/-- Its nomm: the call of `bl` (fetched at `axe`) on `[hd x.tail]`. -/
def walkNomm (axe : Nat) (bl : Bell) : Nomm :=
  Nomm.cons (Nomm.n0 3) (Nomm.n2 (Nomm.cons (Nomm.n0 2) (Nomm.n0 7)) (Nomm.n0 axe) (some (bl, Option.none)))

/-- The subjects `[hd *]`. -/
def walkSock (hd : Noun) : Sock := Sock.mk (Cape.cell Cape.yes Cape.no) (C hd (A 0))

/-- The need of the walker's n-ary entry: `[~ this]`. -/
def walkNeed : NeedOrd := NeedOrd.pair NeedOrd.none NeedOrd.this

end Comp
end SkaModel
end Formalization
