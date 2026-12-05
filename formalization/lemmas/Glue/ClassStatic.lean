import lemmas.Glue.GateTableLeaves
import lemmas.Glue.OneStatMem
import lemmas.Glue.TabNeed

/-!
# The static classes at every pair of a table with the code table's invariants (track K53)

`OneCls cf L COLE h b` (the class `OneTabCls` at the table's own environment and the nomm of
`+inlined`; outside it the record of `+compile-unary` is the leaf `TableLeaves.oneOut`) is a THEOREM
at every key `b` of the code table, from
* the invariants of the code table that the reached states have: `CodeClosed`, `InfoCalls`,
  `TrapCalls` and `Bake.NoAx0` of every entry (`invB_noAx0`), and
* ONE fact of the table model, of kind M2 (the model's totality): the table has a state at every
  key that is not a one-bell bell, i.e. the model's loop on every swept SCC answers at some fuel
  (`tabOf_run_iff`).
The shape is `inlSt_noAx0` (K52's M0), the needs are `tabNeed_done` / `tabNeed_some` (K52's M1,
which turned out to be this M2 fact at the callee and nothing at a one-bell callee).  So under the
loop's totality the leaf `oneOut` (asked under `¬ OneCls`) is asked at no pair.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

open Classical in
/-- **`OneCls` at every key of the code table** (track K53): K52's 4.2 assembled.  `hst` is the
one hypothesis that is not an invariant of the reached states: the model's loop on a swept SCC
answers (asked at the keys that are not `doneT`; only the direct callees and traps of `inl b` are
read). -/
theorem oneCls_of_states (cf : Nat) {L : LongB FinMap} {COLE h : Noun} {b : Bell}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hax : ∀ c e, FinMap.get L.code c = some e → NoAx0 e.nomm)
    (hbk : ∃ e, FinMap.get L.code b = some e)
    (hst : ∀ c, (∃ e, FinMap.get L.code c = some e) → doneT L c = false → ∃ s, tabSt cf L c = some s) :
    OneCls cf L COLE h b := by
  intro e nm he hn
  have hneed : ∀ c, ((∃ key, (c, key) ∈ Comp.callInfos nm) ∨ c ∈ Comp.trapBells nm) →
      ∃ nb, (tabOf cf).need L h c = some nb := by
    intro c hc
    have hck := (calleeOf_inl cf hC hI hT (inlSt_inlOf hC hbk hn) hc).2
    cases hd : doneT L c with
    | true => exact tabNeed_done cf L h hd
    | false =>
      obtain ⟨s, hs⟩ := hst c hck hd
      exact tabNeed_some cf L h hs (mem_sccL.2 ⟨hck, Compiler.Reach.refl c, Compiler.Reach.refl c⟩)
  refine oneTabCls_of_noAx0 (Compiler.inlSt_noAx0 hax hn) ?_
  have h0 := hintAll_of_bells (R := fun c => ∃ nb, (tabOf cf).need L h c = some nb)
    (T := fun c => ∃ nb, (tabOf cf).need L h c = some nb) nm Option.none
    (fun c hc => hneed c (Or.inl (callBells_infos nm c hc))) (fun c hc => hneed c (Or.inr hc))
  exact hintAll_and
    (fun ms p q c k a _ => by
      obtain ⟨nb, hnb⟩ := a
      rw [hnb]
      rcases k with _ | (x | ⟨x, y⟩) <;> exact ⟨_, rfl⟩)
    (fun c k a _ => Or.inr a) nm Option.none h0 h0

/-! ## The sweep class `RsClsF` and `CallCode` from `CodeAna` (K52's M3, second half) -/

/-- Membership in the bells of a part (`callBells`, `trapBells`). -/
local macro "cb_sub " hr:ident : term =>
  `(fun c hc => $hr c (by simp [Comp.callBells, Comp.trapBells, hc]))

/-- **`SfClosed` of a nomm with no `%10` at axis `0` whose direct callees have code entries**, on
the nomms of the code noun (`sfClosed_of_table` with `sfTable_code`, as inside `softCallOk_one`). -/
theorem sfClosed_of_bells {CODE : Noun} (hana : CodeAna CODE) (q : Nomm) (hq : NoAx0 q)
    (hb : ∀ c ∈ Comp.callBells q, ∃ V, getF mugF c.toNoun CODE = some (C (A 0) V)) :
    Comp.SfClosed (nommOf CODE) 3 q :=
  sfClosed_of_table (sfTable_code hana) 3 q (sfNoAx0_of_noAx0 q hq) fun b mem => by
    obtain ⟨V, hg⟩ := hb b (hintBells_sub q b (sfBells_hint q b mem))
    obtain ⟨m, hv, -⟩ := hana b V hg
    exact ⟨m, nommOf_eq hg hv⟩

/-- **THE SWEEP CLASS FROM THE CODE TABLE** (track K53; K52's 4.4, "the largest unassembled item
of kind (b)"): `RsClsF` and `CallCode` of a nomm, the two static conjuncts of `SweepStat.run` that
are facts of the code table, from `Bake.NoAx0` of the nomm (at the nomm of `+inlined`:
`inlSt_noAx0`), `CodeAna`, the shape model's nomms being the code noun's (`codEq` of
`NestLoopLeaves`), and the code entries of the direct callees and of the traps with the flags the
sweep's environment reads (`hC`, `hT`: at the table `calleeOf_inl` with `FlagsLoob`).  The `%6`
lines are `NoAx0` of the parts, every `SfClosed` is `sfClosed_of_bells`. -/
theorem rsClsF_of_bells {env : Comp.ShapeEnv} {CODE : Noun} (hana : CodeAna CODE) (hcod : env.cod = nommOf CODE) :
    ∀ (n : Nomm), NoAx0 n →
      (∀ c ∈ Comp.callBells n, CodePure CODE (shapeCE env) c ∧ (shapeCE env).cod c = some ((shapeCE env).pure c)) →
      (∀ c ∈ Comp.trapBells n, MeanPure CODE env c (some (A 0))) →
      RsClsF env CODE n ∧ CallCode CODE (shapeCE env) n := by
  have hsf : ∀ q : Nomm, NoAx0 q →
      (∀ c ∈ Comp.callBells q, CodePure CODE (shapeCE env) c ∧ (shapeCE env).cod c = some ((shapeCE env).pure c)) →
      Comp.SfClosed env.cod 3 q := fun q hq hb => by
    rw [hcod]
    exact sfClosed_of_bells hana q hq fun c hc => (hb c hc).1.imp fun V hV => hV.1
  intro n
  induction n with
  | n0 _ => intro _ _ _; exact ⟨trivial, trivial⟩
  | n1 _ => intro _ _ _; exact ⟨trivial, trivial⟩
  | n3 p ihp => intro hn hC hT; exact ihp hn (cb_sub hC) (cb_sub hT)
  | n4 p ihp => intro hn hC hT; exact ihp hn (cb_sub hC) (cb_sub hT)
  | cons p q ihp ihq =>
    intro hn hC hT
    obtain ⟨a1, a2⟩ := ihp hn.1 (cb_sub hC) (cb_sub hT)
    obtain ⟨b1, b2⟩ := ihq hn.2 (cb_sub hC) (cb_sub hT)
    exact ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩
  | n5 p q ihp ihq =>
    intro hn hC hT
    obtain ⟨a1, a2⟩ := ihp hn.1 (cb_sub hC) (cb_sub hT)
    obtain ⟨b1, b2⟩ := ihq hn.2 (cb_sub hC) (cb_sub hT)
    exact ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩
  | n7 p q ihp ihq =>
    intro hn hC hT
    obtain ⟨a1, a2⟩ := ihp hn.1 (cb_sub hC) (cb_sub hT)
    obtain ⟨b1, b2⟩ := ihq hn.2 (cb_sub hC) (cb_sub hT)
    exact ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩
  | n10 _ p q ihp ihq =>
    intro hn hC hT
    obtain ⟨a1, a2⟩ := ihp hn.2.1 (cb_sub hC) (cb_sub hT)
    obtain ⟨b1, b2⟩ := ihq hn.2.2 (cb_sub hC) (cb_sub hT)
    exact ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩
  | n2 p q info ihp ihq =>
    intro hn hC hT
    obtain ⟨a1, a2⟩ := ihp hn.1 (cb_sub hC) (cb_sub hT)
    obtain ⟨b1, b2⟩ := ihq hn.2 (cb_sub hC) (cb_sub hT)
    refine ⟨⟨a1, b1⟩, ?_, a2, b2⟩
    rcases info with _ | ⟨c, k⟩
    · trivial
    · exact hC c (by simp [Comp.callBells])
  | n6 p q r ihp ihq ihr =>
    intro hn hC hT
    obtain ⟨a1, a2⟩ := ihp hn.1 (cb_sub hC) (cb_sub hT)
    obtain ⟨b1, b2⟩ := ihq hn.2.1 (cb_sub hC) (cb_sub hT)
    obtain ⟨c1, c2⟩ := ihr hn.2.2 (cb_sub hC) (cb_sub hT)
    exact ⟨⟨a1, b1, c1, hn.2.1, hn.2.2, hsf q hn.2.1 (cb_sub hC), hsf r hn.2.2 (cb_sub hC)⟩, ⟨a2, b2, c2⟩⟩
  | n11s _ q _ ihq =>
    intro hn hC hT
    obtain ⟨b1, b2⟩ := ihq hn (cb_sub hC) (cb_sub hT)
    exact ⟨⟨b1, hsf q hn (cb_sub hC)⟩, b2⟩
  | n11d _ p q _ ihp ihq =>
    intro hn hC hT
    obtain ⟨a1, a2⟩ := ihp hn.1 (cb_sub hC) (cb_sub hT)
    obtain ⟨b1, b2⟩ := ihq hn.2 (cb_sub hC) (cb_sub hT)
    exact ⟨⟨a1, b1, hsf q hn.2 (cb_sub hC)⟩, ⟨a2, b2⟩⟩
  | n12 p q ihp ihq =>
    intro hn hC hT
    obtain ⟨a1, a2⟩ := ihp hn.1 (cb_sub hC) (cb_sub hT)
    obtain ⟨b1, b2⟩ := ihq hn.2 (cb_sub hC) (cb_sub hT)
    exact ⟨⟨a1, b1, a2, b2⟩, trivial⟩
  | mean p t q _ k ihp ihq =>
    intro hn hC hT
    obtain ⟨a1, a2⟩ := ihp hn.1 (cb_sub hC) (cb_sub hT)
    obtain ⟨b1, b2⟩ := ihq hn.2 (cb_sub hC) (cb_sub hT)
    exact ⟨⟨a1, b1, hsf q hn.2 (cb_sub hC), a2, b2,
      fun _ => hT t (by simp [Comp.trapBells]) (fun e => by cases e), hsf p hn.1 (cb_sub hC)⟩, trivial⟩

#check @sfClosed_of_bells
#check @rsClsF_of_bells
#print axioms rsClsF_of_bells
#check @oneCls_of_states
#print axioms oneCls_of_states

end Glue
end SkaModel
end Formalization
