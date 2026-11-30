import lemmas.Compiler.PokeLinkHotJets
import lemmas.Compiler.PokeLinkColeUpd

/-!
# The models of the pokes other than `%full` (track P, README Gaps 23)

The route's choice for `Ar.jetsPoke` (`jetsPokeP`), read off the pill's
`%jets` branch of `+poke` and `+ska-cole-settle`, and checked against the
real compiler (`tools/hoon/hotempty.hoon`, `%jmod`):

* on `[%jets ~]` at `jets-hot = ~`: `hot = (malt ~) = ~`, so the test of the
  branch holds exactly when `pend` is `~` (`[%drop ~]`, the state kept,
  `pokeN_jets_idle`); else `+ska-cole-settle` with the key set `~`: a `+rep:by`
  over `code` (`settleStepO`: a bell with a ring is kept, else `gut:by seek`
  with `&`, `+cole-match` on `pend` and `arms`, `+cole-put` and `put:in rung`
  on a ring), then `pend := ~`; `+hot-stale` of `(hot-diff ~ ~) = ~` with
  `hot = ~` is `~` (no ring is driven, no ring differs), so the cache is not
  touched and `[%drop ~]` is the product;
* any other `p` (an atom other than `~`: the mold crashes; a cell: `Hot`), or
  `jets-hot` not `~` (no reached state, `reach_hotEmpty`): no answer.

The cache is NOT recompiled at the new `call.cole` (track K's finding: a
cached caller keeps `%jmp` where a fresh compile would emit `%jmf`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM FinMap

/-- `(~(gut by seek) b &)` on the answer of `get:by`. -/
def gutYes : Option Noun → Option Noun
  | some (Noun.atom 0) => some (A 0)
  | some (Noun.cell (Noun.atom 0) v) => some v
  | _ => none

/-- **The step gate of `+ska-cole-settle`** on a node `[b entry]` of `code`
and the pair `[rung [call back]]`: a bell with a ring in `call` is skipped;
else `+cole-match` of `b` with `(~(gut by seek) b &)` on `pend` and `arms`,
and on `[~ r]` the bell joins `rung` and `+cole-put` puts it. -/
noncomputable def settleStepO (seekN pend arms hot : Noun) : Noun → Noun → Option Noun
  | Noun.cell b _, Noun.cell rung (Noun.cell ca bk) =>
    match getF mugF b ca with
    | some (Noun.atom 0) =>
      (gutYes (getF mugF b seekN)).bind fun sek =>
        match coleMatchP b sek pend arms hot with
        | some (Noun.atom 0) => some (C rung (C ca bk))
        | some (Noun.cell (Noun.atom 0) r) =>
          (putInF mugF b rung).bind fun rung' => (colePutO b r (C ca bk)).map (C rung')
        | _ => none
    | some _ => some (C rung (C ca bk))
    | none => none
  | _, _ => none

/-- **`+ska-cole-settle`** of the jets noun `[root core batt arms pend cole]`
over the code noun `codeN` and the seek noun `seekN`, with the ring set `hot`:
`rung` and the new jets noun.  With `pend = ~` it is `[~ j]`. -/
noncomputable def settleO (codeN seekN hot : Noun) : Noun → Option (Noun × Noun)
  | Noun.cell r1 (Noun.cell r2 (Noun.cell r3 (Noun.cell ar (Noun.cell pd cole)))) =>
    if pd = A 0 then some (A 0, C r1 (C r2 (C r3 (C ar (C pd cole))))) else
    (repO (settleStepO seekN pd ar hot) codeN (C (A 0) cole)).bind fun
      | Noun.cell rung cole' => some (rung, C r1 (C r2 (C r3 (C ar (C (A 0) cole')))))
      | Noun.atom _ => none
  | _ => none

/-- The seek noun of `long-ska` (as `longNoun` lays it out). -/
noncomputable def seekNoun (L : LongB FinMap) : Noun := L.code.toNoun fun e => e.seek.toNoun

/-- **The model of the `%jets` branch** (the route's choice for
`Ar.jetsPoke`): on `p = ~` at `jets-hot = ~`, no stale bell, the settled jets
noun, `jets-hot = ~`, the cache unchanged. -/
noncomputable def jetsPokeP (fl : Flags) (st : PSt) (p : Noun) :
    Option (List Bell × Noun × Noun × Cache FinMap (TreapMap mugF) (Noun × Noun)) :=
  if p = A 0 ∧ st.hot = A 0 then
    (settleO (codeNoun fl st.long.code) (seekNoun st.long) (A 0) st.jets).map fun r => ([], r.2, A 0, st.cache)
  else none

/-- With `pend = ~` the model keeps the jets noun. -/
theorem settleO_idle (codeN seekN hot r1 r2 r3 ar cole : Noun) :
    settleO codeN seekN hot (C r1 (C r2 (C r3 (C ar (C (A 0) cole))))) =
      some (A 0, C r1 (C r2 (C r3 (C ar (C (A 0) cole))))) := by
  simp [settleO]

/-- The model on `[%jets ~]` at `jets-hot = ~`. -/
theorem jetsPokeP_nil (fl : Flags) (st : PSt) (hh : st.hot = A 0) :
    jetsPokeP fl st (A 0) =
      (settleO (codeNoun fl st.long.code) (seekNoun st.long) (A 0) st.jets).map fun r => ([], r.2, A 0, st.cache) := by
  simp [jetsPokeP, hh]

/-! ## `%fast`

The `%fast` branch of `+poke` (Hoon lines about 9637 to 9668), on the jets noun
`[root core batt arms pend [call back]]`:

* `validate-ovum` runs the mold `(list [pax=(lest knot) =sock])` on `p` (`;;` is the mold's
  `factory`, no fixpoint test); on this type the mold is the identity or crashes (`?`
  crashes off `&`/`|`, an atom mold on a cell, `~` on another atom): `FastListN` is where
  it is the identity;
* `reg` is `*regs` on `reset`, else `[root core batt arms ~]` of the jets; `+roll` of
  `p` with `+register-template pax tem ~` (`fastRollO`, the pill's gate read back:
  `registerTemplateP`, as `coleMatchP` reads `+cole-match`);
* the jets get `root core batt arms` of `reg`; on `reset`, `+ska-cole-restore`
  (`cole := [~ ~]`, `pend := ~`, then `+ska-cole-update` over all of `code`: the step
  `coleStepO` of `jetsOfO`), at `jets-hot = ~` only (every reached state, `reach_hotEmpty`);
  else `pend := ((uni-ju pend) ((dif-ju core.reg) old))` (`uniJuO`, and the pill's wet
  gate `+dif-ju` read back: `difJuP`);
* `nary mono inl sure` of the cache all become `~` when `call.cole` changed, else the
  cache is kept (`fastCacheP`); `sccs` is kept.

Checked on the real compiler before this model (`tools/hoon/hotempty.hoon`, `%fmod`, 6
pokes).  `fastPokeP_sub`: every form cached after the poke was cached before. -/

/-- The call of a dry gate of `ana` at core axis `cax` on `[sam ana]`: the gate with its
sample replaced, its arm `$` run. -/
def gateSlamCall (cax : Nat) : Noun :=
  C (A 8) (C (C (A 9) (C (A cax) (C (A 0) (A 3))))
    (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))

/-- `+register-template pax tem clue reg` read back: the pill's gate slammed. -/
noncomputable def registerTemplateP (pax tem clue reg : Noun) : Option Noun :=
  nock (C (C pax (C tem (C clue reg))) ana) (gateSlamCall armtab.«s8/register-template».cax)

/-- The call `((dif-ju a) b)` of the wet gate of `ana` on `[[a b] ana]`: the outer gate
slammed on `a`, the gate it makes slammed on `b`. -/
def difJuCall : Noun :=
  C (A 8) (C (C (A 9) (C (A armtab.«s8/dif-ju».cax) (C (A 0) (A 3))))
    (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2))))))
      (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))))

/-- `((dif-ju a) b)` read back: what of the jug `a` is not in `b`. -/
noncomputable def difJuP (a b : Noun) : Option Noun :=
  nock (C (C a b) ana) difJuCall

/-- A `cape` the mold keeps: `&`, `|`, or a cell of two. -/
def CapeN : Noun → Prop
  | Noun.atom a => a = 0 ∨ a = 1
  | Noun.cell h t => CapeN h ∧ CapeN t

/-- A list ending in `~` whose items have `Q`: what the mold `(list item)` keeps when the
mold `item` keeps `Q`. -/
def ListOf (Q : Noun → Prop) : Noun → Prop
  | Noun.atom a => a = 0
  | Noun.cell h t => Q h ∧ ListOf Q t

/-- An atom: what the mold `knot` (`@ta`) keeps. -/
def AtomN : Noun → Prop
  | Noun.atom _ => True
  | Noun.cell _ _ => False

/-- A list with at least one item, ending in `~`, whose items have `Q`: what the mold
`(lest item)` (`[i=item t=(list item)]`) keeps when the mold `item` keeps `Q`. -/
def LestOf (Q : Noun → Prop) : Noun → Prop
  | Noun.atom _ => False
  | Noun.cell h t => Q h ∧ ListOf Q t

theorem LestOf.listOf {Q : Noun → Prop} : ∀ {n : Noun}, LestOf Q n → ListOf Q n
  | Noun.cell _ _, h => h

theorem LestOf.cell {Q : Noun → Prop} : ∀ {n : Noun}, LestOf Q n → ∃ i t, n = C i t
  | Noun.cell i t, _ => ⟨i, t, rfl⟩

/-- A `path` the mold keeps: a list of atoms. -/
def PathN : Noun → Prop := ListOf AtomN

/-- A `sock` the mold keeps (`$@(%void [=cape data=*])`): `%void`, or a cape and any
data. -/
def SockN : Noun → Prop
  | Noun.atom a => a = Tag.void
  | Noun.cell cp _ => CapeN cp

/-- An item `[pax=(lest knot) =sock]` the mold keeps: a path that is not empty (the Hoon
since 8a6925ef; an empty path crashed the compiler later, `tools/hoon/fastempty.hoon`). -/
def FastItemN : Noun → Prop
  | Noun.cell pax sk => LestOf AtomN pax ∧ SockN sk
  | Noun.atom _ => False

/-- `p` of `%fast` the mold `(list [pax=(lest knot) =sock])` keeps (`tools/hoon/fastmold.hoon`;
the sock `%void` is kept, `tools/hoon/fastvoid.hoon`). -/
def FastListN : Noun → Prop := ListOf FastItemN

/-- `*regs`: `[~ ~ ~ ~ ~]`. -/
def regsBunt : Noun := C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))

/-- The `+roll` of `p` with `+register-template pax tem ~`, from `reg`. -/
noncomputable def fastRollO : Noun → List Noun → Option Noun
  | reg, [] => some reg
  | reg, it :: t =>
    match it with
    | Noun.cell pax tem => (registerTemplateP pax tem (A 0) reg).bind fun reg' => fastRollO reg' t
    | Noun.atom _ => none

/-- `call` of the jets noun `[root core batt arms pend [call back]]`. -/
def callOf : Noun → Noun
  | Noun.cell _ (Noun.cell _ (Noun.cell _ (Noun.cell _ (Noun.cell _ (Noun.cell ca _))))) => ca
  | _ => A 0

/-- The regs after the roll of `%fast` on the jets noun `j`: `*regs` on `reset`, else
`[root core batt arms ~]` of `j`, rolled over the items of `p`. -/
noncomputable def fastRegO (j : Noun) (rs : Bool) (p : Noun) : Option Noun :=
  match j with
  | Noun.cell r1 (Noun.cell r2 (Noun.cell r3 (Noun.cell ar (Noun.cell _ _)))) =>
    fastRollO (if rs then regsBunt else C r1 (C r2 (C r3 (C ar (A 0))))) ((nounList? p).getD [])
  | _ => none

open Classical in
/-- **The jets noun after `%fast`** (`reset` = `rs`, the list `p`). -/
noncomputable def fastJetsP (st : PSt) (rs : Bool) (p : Noun) : Option Noun :=
  if FastListN p then
    match st.jets with
    | Noun.cell _ (Noun.cell r2 (Noun.cell _ (Noun.cell _ (Noun.cell pd cole)))) =>
      (fastRegO st.jets rs p).bind fun
        | Noun.cell ro (Noun.cell co (Noun.cell ba (Noun.cell ar' _))) =>
          if rs then
            if st.hot = A 0 then
              (repO (coleStepO (seekNoun st.long) co ar' (A 0)) (FinMap.setNoun (keySet st.long.code))
                (C (A 0) (A 0))).map fun cole' => C ro (C co (C ba (C ar' (C (A 0) cole'))))
            else none
          else (difJuP co r2).bind fun d => (uniJuO pd d).map fun pd' => C ro (C co (C ba (C ar' (C pd' cole))))
        | _ => none
    | _ => none
  else none

open Classical in
/-- The cache after `%fast`: kept, or `nary mono inl sure` emptied when `call` changed. -/
noncomputable def fastCacheP (ca ca' : Noun) (c : Cache FinMap (TreapMap mugF) (Noun × Noun)) :
    Cache FinMap (TreapMap mugF) (Noun × Noun) :=
  if ca = ca' then c else { c with nary := Treap.empty, mono := Treap.empty, rest := (A 0, A 0) }

/-- **The model of the `%fast` branch** (the route's choice for `Ar.fastPoke`). -/
noncomputable def fastPokeP (st : PSt) (rs : Bool) (p : Noun) :
    Option (Noun × Cache FinMap (TreapMap mugF) (Noun × Noun)) :=
  (fastJetsP st rs p).map fun j => (j, fastCacheP (callOf st.jets) (callOf j) st.cache)

/-- **`%fast` caches nothing new**: every `mono` and `nary` form after it was cached before. -/
theorem fastPokeP_sub (st : PSt) (rs : Bool) (p : Noun) (r : Noun × Cache FinMap (TreapMap mugF) (Noun × Noun))
    (h : fastPokeP st rs p = some r) :
    (∀ b s, Treap.get r.2.mono b = some s → Treap.get st.cache.mono b = some s) ∧
      ∀ b s, Treap.get r.2.nary b = some s → Treap.get st.cache.nary b = some s := by
  obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [fastCacheP]
  split
  · exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  · simp [Treap.get_empty]

end Compiler
end Formalization
