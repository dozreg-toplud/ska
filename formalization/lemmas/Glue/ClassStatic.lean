import lemmas.Glue.GateTableLeaves
import lemmas.Glue.OneStatMem
import lemmas.Glue.TabNeed

/-!
# The static classes at every pair of a table with the code table's invariants (track K53)

`OneCls L COLE h b` (the class `OneTabCls` at the table's own environment and the nomm of
`+inlined`; outside it the record of `+compile-unary` is the leaf `TableLeaves.oneOut`) is a THEOREM
at every key `b` of the code table, from
* the invariants of the code table that the reached states have: `CodeClosed`, `InfoCalls`,
  `TrapCalls` and `Bake.NoAx0` of every entry (`invB_noAx0`), and
* ONE fact of the table model, of kind M2 (the model's totality), a THEOREM since track W2
  (`tabSt_some`): the table has a state at every bell, i.e. the model's loop on every swept SCC
  answers at some fuel (`ranked_real`, `compileSccIn_total`, `tabOf_run`).
The shape is `inlSt_noAx0` (K52's M0), the needs are `tabNeed_done` / `tabNeed_some` (K52's M1,
which turned out to be this M2 fact at the callee and nothing at a one-bell callee).  So the leaf
`oneOut` (asked under `¬ OneCls`) is asked at no pair.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-- **THE TABLE HAS A STATE AT EVERY BELL** (track W2: M2.1, `LoopAnswers`, is a theorem): the
configuration of the table's loop is `cfgRealSS2` (`tabCfg` is `cfgSof` of `cfgT`), so it is
`Ranked` (`ranked_real`, track W1), and the loop answers at the fuel `r.fuel` from `St.empty`
(`compileSccIn_total`; at `doneT` it is the final pass alone, which always answers); `tabOf_run`
carries that to `loopFuel`.  Every table, every bell: no premise. -/
theorem tabSt_some (L : LongB FinMap) (b : Bell) : ∃ s, tabSt L b = some s := by
  have r : Ranked (tabCfg L b (tabEnv L b)) := ranked_real _ _ _ _ _
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1
    (compileSccIn_total r (doneT L b) St.empty (r.fuel St.empty) (Nat.le_refl _))
  exact ⟨s, tabOf_run L b hs⟩

/-- **The table has a need at every direct callee and trap of the nomm of `+inlined`** (K52's M1 at
the table; track K54: taken out of `oneCls_of_states`, the member classes read it too): a one-bell
callee has one by definition (`tabNeed_done`), a callee of a swept SCC has one where the model's
loop on its SCC answers (`tabSt_some`, track W2: always; until then the premise `hst` of kind M2;
`tabNeed_some`). -/
theorem tabNeed_inl {L : LongB FinMap} {h : Noun} {b : Bell} {nm : Nomm}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hbk : ∃ e, FinMap.get L.code b = some e) (hn : Compiler.inlSt L.code b.toNoun = some nm) :
    ∀ c, ((∃ key, (c, key) ∈ Comp.callInfos nm) ∨ c ∈ Comp.trapBells nm) →
      ∃ nb, tabOf.need L h c = some nb := by
  intro c hc
  have hck := (calleeOf_inl hC hI hT (inlSt_inlOf hC hbk hn) hc).2
  cases hd : doneT L c with
  | true => exact tabNeed_done L h hd
  | false =>
    obtain ⟨s, hs⟩ := tabSt_some L c
    exact tabNeed_some L h hs (mem_sccL.2 ⟨hck, Compiler.Reach.refl c, Compiler.Reach.refl c⟩)

open Classical in
/-- **`OneCls` at every key of the code table** (track K53): K52's 4.2 assembled.  From the
invariants of the reached states alone since track W2 (the model's loop on a swept SCC answers:
`tabSt_some`; until then the hypothesis `hst`). -/
theorem oneCls_of_states {L : LongB FinMap} {COLE h : Noun} {b : Bell}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hax : ∀ c e, FinMap.get L.code c = some e → NoAx0 e.nomm)
    (hbk : ∃ e, FinMap.get L.code b = some e) :
    OneCls L COLE h b := by
  intro e nm he hn
  have hneed := tabNeed_inl (h := h) hC hI hT hbk hn
  refine oneTabCls_of_noAx0 (Compiler.inlSt_noAx0 hax hn) ?_
  have h0 := hintAll_of_bells (R := fun c => ∃ nb, tabOf.need L h c = some nb)
    (T := fun c => ∃ nb, tabOf.need L h c = some nb) nm Option.none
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
/-! ## The field `low` at the table, and the instances at the leaves (track K54) -/

open Classical in
/-- **A direct callee or a trap of a member's nomm is a member, or a bell of `sccs.cache` below the
SCC** (track K54, K53's 6.1): for a member `b'` of the SCC of `b` and the nomm `+inlined` returns at
`b'`.  `calleeOf_inl`: the callee is in the SCC of `b'` (which is the SCC of `b`: `Reach.trans`) or
below `b'`; below, `ht_reach` gives its `sccs.cache` entry and a height under that of `b'`, which
is at most that of `b` (`ht_reach` again). -/
theorem calleeLow_tab {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)} {ht : Noun → Nat}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hsi : SccsIs L.code sc) (hcl : SccsClosedM L.code sc)
    (hR : HtRank (sccsNoun sc) (callsNoun L) ht) (hS : HtScc (sccsNoun sc) ht)
    {b b' : Bell} (hbs : ∃ S, FinMap.get sc b = some S) (hm : b'.toNoun ∈ sccL L b)
    {nm : Nomm} (hn : Compiler.inlSt L.code b'.toNoun = some nm) {c : Bell}
    (hc : (∃ key, (c, key) ∈ Comp.callInfos nm) ∨ c ∈ Comp.trapBells nm) :
    CalleeLow (sccL L b) ht (InSc sc) (ht b.toNoun) c := by
  obtain ⟨hbk', hbb', hb'b⟩ := mem_sccL.1 hm
  obtain ⟨hco, hck⟩ := calleeOf_inl hC hI hT (inlSt_inlOf hC hbk' hn) hc
  obtain ⟨hbs', hle1, -⟩ := ht_reach hsi hcl hR hS hbb' hbs
  rcases hco with ⟨hmem, -⟩ | hbel
  · obtain ⟨-, h1, h2⟩ := mem_sccL.1 hmem
    exact Or.inl (mem_sccL.2 ⟨hck, hbb'.trans h1, h2.trans hb'b⟩)
  · have hrr : Compiler.Reach L.code b' c ∧ ¬ Compiler.Reach L.code c b' := of_decide_eq_true hbel
    obtain ⟨hcS, -, hlt⟩ := ht_reach hsi hcl hR hS hrr.1 hbs'
    exact Or.inr ⟨hcS, Nat.lt_of_lt_of_le (hlt hrr.2) hle1⟩

/-- **THE FIELD `low` OF `NestLoopLeaves` AT THE TABLE** (track K54): at the members `r.scc` the
`+tap:in` of the SCC of `b`, the domain `InSc sc`, the height of `b`, and a configuration whose
nomms are those of `+inlined` (`hinfo`: the tie `MemDoneStat.run` and `SweepStat.run` ask anyway).
So the field is REDUNDANT at the table's witnesses; it stays in the record, which is stated at any
`inl`, `ht`, `D` and any configuration `r` (there the field is not a consequence of the others). -/
theorem nestLow_tab {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)} {ht : Noun → Nat}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hsi : SccsIs L.code sc) (hcl : SccsClosedM L.code sc)
    (hR : HtRank (sccsNoun sc) (callsNoun L) ht) (hS : HtScc (sccsNoun sc) ht)
    {b : Bell} (hbs : ∃ S, FinMap.get sc b = some S) {r : RealCfg} (hrs : r.scc = sccL L b)
    (hinfo : ∀ k ∈ r.scc, ∃ b' : Bell, b'.toNoun = k ∧ Compiler.inlSt L.code k = some (r.info k).nm) :
    ∀ k ∈ r.scc, ShapeOKQT (fun _ _ c _ _ => CalleeLow r.scc ht (InSc sc) (ht b.toNoun) c)
      (fun c _ => CalleeLow r.scc ht (InSc sc) (ht b.toNoun) c) Option.none (r.info k).nm := by
  intro k hk
  obtain ⟨b', rfl, hn⟩ := hinfo k hk
  rw [hrs] at hk ⊢
  exact (shapeOKQT_hintAll (fun _ _ c _ _ => CalleeLow (sccL L b) ht (InSc sc) (ht b.toNoun) c)
      (fun c _ => CalleeLow (sccL L b) ht (InSc sc) (ht b.toNoun) c) _ Option.none).2
    (hintAll_of_bells _ Option.none
      (fun c hc => calleeLow_tab hC hI hT hsi hcl hR hS hbs hk hn (Or.inl (callBells_infos _ c hc)))
      (fun c hc => calleeLow_tab hC hI hT hsi hcl hR hS hbs hk hn (Or.inr hc)))

/-- **The direct callees and the traps of a nomm of `+inlined` have code entries with a flag**
(`hcode` of `oneStat_mem` and of the sweep lemmas, at the table: `calleeOf_inl`, `codeOf_key`). -/
theorem codeOf_inl_tab {L : LongB FinMap} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code) {b' : Bell}
    (hbk' : ∃ e, FinMap.get L.code b' = some e) {nm : Nomm} (hn : Compiler.inlSt L.code b'.toNoun = some nm) :
    ∀ c, c ∈ Comp.callBells nm ∨ c ∈ Comp.trapBells nm →
      ∃ v, Compiler.codeOf (codeNoun flagsOf L.code) c = some v := fun c hc =>
  codeOf_key hFL (calleeOf_inl hC hI hT (inlSt_inlOf hC hbk' hn) (hc.imp (callBells_infos nm c) id)).2

/-- **`RsClsF` and `CallCode` at a shape environment that reads the flags of a `CallEnv` from the
code table** (`rsClsF_of_bells` instantiated: the sweep's `shapeEnvOfA xs.jet xs.cod (envSw ..)` has
`pure := r.env.cod` by definition and `cod := xs.cod`, the field `codEq`). -/
theorem rsClsF_of_from {env : Comp.CallEnv} {env' : Comp.ShapeEnv} {CODE COLE : Noun} (hana : CodeAna CODE)
    (hef : EnvFrom env CODE COLE) (hpure : env'.pure = env.cod) (hcod : env'.cod = nommOf CODE)
    {nm : Nomm} (hn : NoAx0 nm)
    (hcode : ∀ c, c ∈ Comp.callBells nm ∨ c ∈ Comp.trapBells nm → ∃ v, Compiler.codeOf CODE c = some v) :
    RsClsF env' CODE nm ∧ CallCode CODE (shapeCE env') nm := by
  have key : ∀ c : Bell, (∃ v, Compiler.codeOf CODE c = some v) →
      ∃ V pu, getF mugF c.toNoun CODE = some (C (A 0) V) ∧ slot? 6 V = some (loob pu) ∧ env'.pure c = some pu := by
    intro c ⟨v, hv⟩
    obtain ⟨⟨V, hg, hs⟩, h2⟩ := codePure_of hef hv
    exact ⟨V, env.pure c, hg, hs, by rw [hpure]; exact h2⟩
  refine rsClsF_of_bells hana hcod nm hn (fun c hc => ?_) (fun c hc _ => key c (hcode c (Or.inr hc)))
  obtain ⟨V, pu, hg, hs, hp⟩ := key c (hcode c (Or.inl hc))
  refine ⟨⟨V, hg, ?_⟩, ?_⟩
  · show slot? 6 V = some (loob ((env'.pure c).getD false))
    rw [hp]; exact hs
  · show env'.pure c = some ((env'.pure c).getD false)
    rw [hp]; rfl

/-- `made p sup` is `p`, or the `sup`. -/
theorem made_cases (p : Nomm) (ms : Option Nomm) : Comp.made p ms = p ∨ ∃ s, ms = some s ∧ Comp.made p ms = s := by
  unfold Comp.made
  split
  · exact Or.inr ⟨_, rfl, rfl⟩
  · exact Or.inl rfl

/-- **`(made p sup)` has no `%10` at axis `0` at every direct call** of a nomm that has none, under a
`sup` that has none (the `sup` of a call is a part of the nomm, the head of a `%7`). -/
theorem hintAll_noAx0 : ∀ (n : Nomm) (ms : Option Nomm), NoAx0 n → (∀ s, ms = some s → NoAx0 s) →
    HintAll (fun ms p _ _ _ => NoAx0 (Comp.made p ms)) (fun _ _ => True) ms n := by
  intro n
  induction n with
  | n0 _ => intro ms _ _; simp [HintAll]
  | n1 _ => intro ms _ _; simp [HintAll]
  | n3 p ihp => intro ms hn hs; simp only [HintAll]; exact ihp ms hn hs
  | n4 p ihp => intro ms hn hs; simp only [HintAll]; exact ihp ms hn hs
  | n11s _ q _ ihq => intro ms hn hs; simp only [HintAll]; exact ihq ms hn hs
  | cons p q ihp ihq => intro ms hn hs; simp only [HintAll]; exact ⟨ihp ms hn.1 hs, ihq ms hn.2 hs⟩
  | n5 p q ihp ihq => intro ms hn hs; simp only [HintAll]; exact ⟨ihp ms hn.1 hs, ihq ms hn.2 hs⟩
  | n12 p q ihp ihq => intro ms hn hs; simp only [HintAll]; exact ⟨ihp ms hn.1 hs, ihq ms hn.2 hs⟩
  | n11d _ p q _ ihp ihq => intro ms hn hs; simp only [HintAll]; exact ⟨ihp ms hn.1 hs, ihq ms hn.2 hs⟩
  | n10 _ p q ihp ihq => intro ms hn hs; simp only [HintAll]; exact ⟨ihp ms hn.2.1 hs, ihq ms hn.2.2 hs⟩
  | n7 p q ihp ihq =>
    intro ms hn hs; simp only [HintAll]
    exact ⟨ihp ms hn.1 hs, ihq (some p) hn.2 (fun s e => by cases e; exact hn.1)⟩
  | mean p t q _ k ihp ihq =>
    intro ms hn hs; simp only [HintAll]; exact ⟨trivial, ihp ms hn.1 hs, ihq ms hn.2 hs⟩
  | n6 p q r ihp ihq ihr =>
    intro ms hn hs; simp only [HintAll]; exact ⟨ihp ms hn.1 hs, ihq ms hn.2.1 hs, ihr ms hn.2.2 hs⟩
  | n2 p q info ihp ihq =>
    intro ms hn hs
    rcases info with _ | ⟨c, k⟩
    · simp only [HintAll]; exact ⟨ihp ms hn.1 hs, ihq ms hn.2 hs⟩
    · simp only [HintAll]
      refine ⟨?_, ihp ms hn.1 hs, ihq ms hn.2 hs⟩
      rcases made_cases p ms with e | ⟨s, e1, e2⟩
      · rw [e]; exact hn.1
      · rw [e2]; exact hs s e1

/-- **THE PER-CALL CONJUNCT OF `SweepStat.run`** (its `ShapeOKQT`; track K54, K53's 6.3) from the
field `low`, the bells in progress above the SCC, `CodeAna`, code entries of the callees, the
choice `xs.jet = false`, and a need of the callers' environment at the callees and traps that are
not members (`hneed`: K52's M1; at the table `tabNeed_done` / `tabNeed_some`).  A member is a
member; a callee below is not in progress (`Above`); `SfClosed xs.cod 3 (made p sup)` is
`sfClosed_of_bells` at `hintAll_noAx0`; `less ≠ %void` is `CodeAna`'s last conjunct. -/
theorem sweepOK_of_low {env : Comp.CallEnv} {env' : Comp.ShapeEnv} {CODE : Noun} {xs : ShapeX} {r : RealCfg}
    {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {P Pf : Noun → Prop}
    (hana : CodeAna CODE) (hxc : xs.cod = nommOf CODE) (hjet : ∀ c, xs.jet c = false) (hab : Above ht h P Pf)
    {nm : Nomm} (hn : NoAx0 nm)
    (hcode : ∀ c, c ∈ Comp.callBells nm ∨ c ∈ Comp.trapBells nm → ∃ V, getF mugF c.toNoun CODE = some (C (A 0) V))
    (hlow : ShapeOKQT (fun _ _ c _ _ => CalleeLow r.scc ht D h c) (fun c _ => CalleeLow r.scc ht D h c)
      Option.none nm)
    (hneed : ∀ c, (c ∈ Comp.callBells nm ∨ c ∈ Comp.trapBells nm) → c.toNoun ∉ r.scc →
      ∃ nb, env.need c = some nb) :
    ShapeOKQT
      (fun p q c k sup => (c.toNoun ∈ r.scc ∨ (¬ P c.toNoun ∧ ∃ nb, Comp.memoNeed k (env.need c) = some nb)) ∧
        xs.jet c = false ∧ (k = Option.none → Comp.SfClosed xs.cod 3 (Comp.made p sup) ∧ c.less ≠ Sock.void))
      (fun c k => Comp.meanKonstS env' c k = some false →
        (c.toNoun ∈ r.scc ∨ (¬ P c.toNoun ∧ ∃ nb, env.need c = some nb))) Option.none nm := by
  have hmem : ∀ c : Bell, (c ∈ Comp.callBells nm ∨ c ∈ Comp.trapBells nm) → CalleeLow r.scc ht D h c →
      (c.toNoun ∈ r.scc ∨ (¬ P c.toNoun ∧ ∃ nb, env.need c = some nb)) := by
    intro c hc hl
    by_cases hc' : c.toNoun ∈ r.scc
    · exact Or.inl hc'
    · rcases hl with hl | ⟨-, hlt⟩
      · exact absurd hl hc'
      · exact Or.inr ⟨fun hp => Nat.lt_irrefl _ (Nat.lt_trans hlt (hab.2 _ (hab.1 _ hp))), hneed c hc hc'⟩
  have hA := hintAll_noAx0 nm Option.none hn (fun s e => by cases e)
  have hB := (shapeOKQT_hintAll _ _ nm Option.none).1 hlow
  have hC := hintAll_and (Q3 := fun ms p _ c _ => NoAx0 (Comp.made p ms) ∧ CalleeLow r.scc ht D h c)
    (M3 := fun c _ => CalleeLow r.scc ht D h c)
    (fun ms p q c k a b => And.intro a b) (fun c k _ b => b) nm Option.none hA hB
  have hE := hintAll_bells (R := fun x => x ∈ Comp.callBells nm)
    (Q' := fun ms p _ c k => (c.toNoun ∈ r.scc ∨ (¬ P c.toNoun ∧ ∃ nb, Comp.memoNeed k (env.need c) = some nb)) ∧
      xs.jet c = false ∧ (k = Option.none → Comp.SfClosed xs.cod 3 (Comp.made p ms) ∧ c.less ≠ Sock.void))
    (fun ms p q c k hm _ _ hc hq => ⟨(hmem c (Or.inl hc) hq.2).imp id (fun hh => ⟨hh.1, by
        obtain ⟨nb, hnb⟩ := hh.2
        rw [hnb]
        rcases k with _ | (y | ⟨y, z⟩) <;> exact ⟨_, rfl⟩⟩), hjet c, fun _ => ⟨by
        rw [hxc]
        exact sfClosed_of_bells hana _ hq.1 (fun x hx => hcode x (Or.inl (hm x hx))), by
        obtain ⟨V, hg⟩ := hcode c (Or.inl hc)
        obtain ⟨m, -, -, -, hl⟩ := hana c V hg
        exact hl⟩⟩)
    nm Option.none (fun s e => by cases e) (fun x hx => hx) hC
  exact (shapeOKQT_hintAll _ _ nm Option.none).2
    (hintAll_meanBells (R := fun _ => True) (T := fun c => c ∈ Comp.trapBells nm)
      (M' := fun c k => Comp.meanKonstS env' c k = some false →
        (c.toNoun ∈ r.scc ∨ (¬ P c.toNoun ∧ ∃ nb, env.need c = some nb)))
      (fun c k hl _ ht _ => hmem c (Or.inr ht) hl) nm Option.none (fun _ _ => trivial) (fun c hc => hc) hE)

/-! ## The summary theorems of the member classes (track K54, aim 4)

One theorem per class, in the form of `oneCls_of_states`: the class at a pair from
* STATE FACTS AND CHOICES that are theorems at the table's witnesses: the gate `+inlined`
  (`inlGateSt_reached`), `CodeAna` (`codeAna_of_good`), the fields `sccEq`, `envEq`, `codEq`,
  `ring`, `hot` of `NestLoopLeaves`, `EnvFrom`, `Above` of the tower, `Bake.NoAx0` of the nomm
  (`inlSt_noAx0`), code entries of its callees and traps (`codeOf_inl_tab`), the field `low`
  (`nestLow_tab`), and the choices `snd`, `xs.jet`, `sof` (`hsof`: the gate's `sof` is `sofTest` at
  the callers' sure needs, `rfl` at that choice);
* for `MemDoneStat`, ONE STATE FACT OF THE FINAL PASS (F.2, `hsure`): the entry of `sure.cache` at a
  member is the callers' sure need.  It holds at every state of the model's final pass
  (`final_pass_sure`), not at every state `s`; since track K55 the leaf `LoopOwn.doneCall` is asked at
  the states of the final pass only (`FinalSt`), with this fact as its premise;
* THE MODEL'S TOTALITY (M2), named: `hneed` (a need of the callers' environment at the callees
  that are not members: at the table `tabNeed_inl`, i.e. the loop's totality at the callees),
  `hrun` (the member's run on the fixed soft model answers, and the finish `MemFinS2`), `hlaze`
  (the model's `+run-shape` answers; since track K56 the leaves `sweepMay` / `sweepMust` ask it at the
  states of the sweeps only, `Compiler.MaySt` / `MustSt`). -/

/-- **THE GATE'S CHOICE OF `sof`** (track K54, F.2 (d)): the test of an environment `envOf` (the
table's `envTab` is one, at any `sof`) whose `sof` is `sofTest` with `+sound` of the code table, the
flags of the code table and the environment's own sure needs IS the test, at every call.  This is
`hsof` of `memDoneStat_of_states`; no fact of the final pass is in it (`sofIsTest_tab`, for the
table's own masked test, needs L1 `FinalStillT`). -/
theorem sofIsTest_envOf (CODE COLE : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
    (ms : Option Nomm) (p q : Nomm) (c : Bell) (nb : NeedOrd) :
    SofIsTest (envOf CODE COLE need sure (sofTest (sfSnd CODE) (Compiler.codeOf CODE) sure)) CODE ms p q c nb := rfl

open Comp in
/-- **`MemDoneStat` AT A PAIR FROM STATE FACTS, F.2 AND THE MODEL'S TOTALITY** (track K54). -/
theorem memDoneStat_of_states {st : PSt} {env : Comp.CallEnv} {SC0 CODE JETS CALLS JH COLE : Noun}
    {inl : Noun → Option Nomm} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {S : Noun} {r : RealCfg} {xs : ShapeX}
    {order : List Noun} {kids : Noun → List Noun} {s : St Noun NeedOrd} {b : Noun}
    {nm : Nomm} {cape : Cape} {DATA FOL : Noun} {fuel : Nat}
    (hgate : ∃ (code : Bell → Option Nomm) (calls : Bell → Bell → Bool) (single : Bell → Bool) (CALL : Noun),
      InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl)
    (hana : CodeAna CODE) (hsnd : snP st.long = sfSnd CODE)
    (hrs : r.scc = tapList S) (hre : r.env = env) (hef : EnvFrom env CODE COLE)
    (hring : env.ring = ringOf COLE)
    (hhot : ∀ (b : Bell) (u : Noun), ringOf COLE b = some u → getF mugF u JH = some (A 0))
    (hsof : ∀ ms p q c nb, SofIsTest env CODE ms p q c nb)
    (hb : b = C (C cape.toNoun DATA) FOL) (hinl : inl b = some nm) (hinfo : r.info b = ⟨nm, cape, DATA, fuel⟩)
    (hn : NoAx0 nm)
    (hcode : ∀ c, c ∈ callBells nm ∨ c ∈ trapBells nm → ∃ v, Compiler.codeOf CODE c = some v)
    (hlow : ShapeOKQT (fun _ _ c _ _ => CalleeLow r.scc ht D h c) (fun c _ => CalleeLow r.scc ht D h c)
      Option.none nm)
    (hsure : ∀ c : Bell, c.toNoun ∈ r.scc → c ∈ callBells nm → s.sure c.toNoun = some (env.sure c))
    (hneed : ∀ c, (c ∈ callBells nm ∨ c ∈ trapBells nm) → c.toNoun ∉ r.scc → ∃ nb, env.need c = some nb)
    (hrun : ∃ (nex : NextL CSet) (g1 : GenSf (TreapMap mugF)),
      runLCS2 (envDoneS2 { r with laze := lazeReal xs } (sfSnd CODE) order kids s) (sfSnd CODE) Option.none nm
        (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1) ∧
      MemFinS2 { r with laze := lazeReal xs } (sfSnd CODE) order kids s b cape DATA FOL nm nex g1) :
    MemDoneStat st env SC0 CODE JETS CALLS JH inl ht D h S r xs order kids s b := by
  subst hre
  obtain ⟨nex, g1, hr, hf⟩ := hrun
  have hR : ∀ c : Bell, (c ∈ callBells nm ∨ c ∈ trapBells nm) →
      (c.toNoun ∈ r.scc ∨ ∃ nb, r.env.need c = some nb) := fun c hc => by
    by_cases hm : c.toNoun ∈ r.scc
    · exact Or.inl hm
    · exact Or.inr (hneed c hc hm)
  have h0 := hintAll_of_bells
    (R := fun c => c ∈ callBells nm ∧ (c.toNoun ∈ r.scc ∨ ∃ nb, r.env.need c = some nb))
    (T := fun c => c.toNoun ∈ r.scc ∨ ∃ nb, r.env.need c = some nb) nm Option.none
    (fun c hc => ⟨hc, hR c (Or.inl hc)⟩) (fun c hc => hR c (Or.inr hc))
  refine ⟨hgate, hana, hsnd, nm, cape, DATA, FOL, fuel, nex, g1, hb, hinl, hinfo, ?_, hr, hf⟩
  refine oneStat_mem (r := { r with laze := lazeReal xs }) (env := r.env) (COLE := COLE) hrs rfl hef hring hhot hn
    hcode hlow ?_
  exact hintAll_and
    (fun ms p q c k a _ => by
      obtain ⟨hcb, a⟩ := a
      refine ⟨?_, fun _ nb _ => ?_⟩
      · rcases a with a | ⟨nb, hnb⟩
        · exact Or.inl a
        · refine Or.inr ?_
          show ∃ nb, memoNeed k (r.env.need c) = some nb
          rw [hnb]
          rcases k with _ | (x | ⟨x, y⟩) <;> exact ⟨_, rfl⟩
      · refine sofIsTest_done ?_ (hsof ms p q c nb)
        by_cases hm : c.toNoun ∈ r.scc
        · exact envDoneS2_sure_mem (r := { r with laze := lazeReal xs }) hm (hsure c hm hcb)
        · exact envDoneS2_sure_below (r := { r with laze := lazeReal xs }) hm)
    (fun c k a _ => Or.inr a) nm Option.none h0 h0

open Comp in
/-- **The class facts of `SweepStat.run` at a pair from state facts** (track W7: split out of
`sweepStat_of_states`, without the model's totality): `RsClsF` and `CallCode` are `rsClsF_of_from` at
the sweep's shape environment, the per-call conjunct is `sweepOK_of_low`; at EVERY loop state `s` and
`top`. -/
theorem sweepCls_of_states {env : Comp.CallEnv} {CODE COLE : Noun} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat}
    {P Pf : Noun → Prop} {r : RealCfg} {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun}
    {top : Noun → NeedOrd} {s : St Noun NeedOrd} {nm : Nomm}
    (hana : CodeAna CODE) (hre : r.env = env) (hef : EnvFrom env CODE COLE)
    (hxc : xs.cod = nommOf CODE) (hjet : ∀ c, xs.jet c = false) (hab : Above ht h P Pf)
    (hn : NoAx0 nm)
    (hcode : ∀ c, c ∈ callBells nm ∨ c ∈ trapBells nm → ∃ v, Compiler.codeOf CODE c = some v)
    (hlow : ShapeOKQT (fun _ _ c _ _ => CalleeLow r.scc ht D h c) (fun c _ => CalleeLow r.scc ht D h c)
      Option.none nm)
    (hneed : ∀ c, (c ∈ callBells nm ∨ c ∈ trapBells nm) → c.toNoun ∉ r.scc → ∃ nb, env.need c = some nb) :
    RsClsF (shapeEnvOfA xs.jet xs.cod (envSw r xs order kids top s)) CODE nm ∧
    CallCode CODE (shapeCE (shapeEnvOfA xs.jet xs.cod (envSw r xs order kids top s))) nm ∧
    ShapeOKQT
      (fun p q c k sup => (c.toNoun ∈ r.scc ∨ (¬ P c.toNoun ∧ ∃ nb, memoNeed k (env.need c) = some nb)) ∧
        xs.jet c = false ∧ (k = Option.none → SfClosed xs.cod 3 (made p sup) ∧ c.less ≠ Sock.void))
      (fun c k => meanKonstS (shapeEnvOfA xs.jet xs.cod (envSw r xs order kids top s)) c k = some false →
        (c.toNoun ∈ r.scc ∨ (¬ P c.toNoun ∧ ∃ nb, env.need c = some nb))) Option.none nm := by
  subst hre
  obtain ⟨h1, h2⟩ := rsClsF_of_from (env' := shapeEnvOfA xs.jet xs.cod (envSw r xs order kids top s))
    hana hef rfl hxc hn hcode
  refine ⟨h1, h2, ?_⟩
  exact sweepOK_of_low hana hxc hjet hab hn (fun c hc => by
    obtain ⟨v, hv⟩ := hcode c hc
    obtain ⟨⟨V, hg, -⟩, -⟩ := codePure_of hef hv
    exact ⟨V, hg⟩) hlow hneed

open Comp in
/-- **`SweepStat` AT A PAIR FROM STATE FACTS AND THE MODEL'S TOTALITY** (track K54): `RsClsF` and
`CallCode` are `rsClsF_of_from` at the sweep's shape environment (its flags are the callers'
`env.cod`, its nomms `xs.cod`), the per-call conjunct is `sweepOK_of_low`. -/
theorem sweepStat_of_states {env : Comp.CallEnv} {SC0 CODE JETS CALLS JH COLE : Noun}
    {inl : Noun → Option Nomm} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {P Pf : Noun → Prop} {r : RealCfg}
    {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun} {mode : Mode} {top : Noun → NeedOrd}
    {s : St Noun NeedOrd} {b : Noun} {nm : Nomm} {cape : Cape} {DATA FOL : Noun} {fuel : Nat}
    (hgate : ∃ (code : Bell → Option Nomm) (calls : Bell → Bell → Bool) (single : Bell → Bool) (CALL : Noun),
      InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl)
    (hana : CodeAna CODE) (hre : r.env = env) (hef : EnvFrom env CODE COLE)
    (hxc : xs.cod = nommOf CODE) (hjet : ∀ c, xs.jet c = false) (hab : Above ht h P Pf)
    (hb : b = C (C cape.toNoun DATA) FOL) (hinl : inl b = some nm) (hinfo : r.info b = ⟨nm, cape, DATA, fuel⟩)
    (hn : NoAx0 nm)
    (hcode : ∀ c, c ∈ callBells nm ∨ c ∈ trapBells nm → ∃ v, Compiler.codeOf CODE c = some v)
    (hlow : ShapeOKQT (fun _ _ c _ _ => CalleeLow r.scc ht D h c) (fun c _ => CalleeLow r.scc ht D h c)
      Option.none nm)
    (hneed : ∀ c, (c ∈ callBells nm ∨ c ∈ trapBells nm) → c.toNoun ∉ r.scc → ∃ nb, env.need c = some nb)
    (hlaze : (lazeReal xs mode (envSw r xs order kids top s) ⟨nm, cape, DATA, fuel⟩).isSome = true) :
    SweepStat env SC0 CODE JETS CALLS JH inl P r xs order kids mode top s b := by
  obtain ⟨h1, h2, h3⟩ := sweepCls_of_states (top := top) (s := s) (order := order) (kids := kids)
    hana hre hef hxc hjet hab hn hcode hlow hneed
  exact ⟨hgate, nm, cape, DATA, FOL, fuel, hb, hinl, hinfo, h1, h2, h3, hlaze⟩

#check @calleeLow_tab
#check @nestLow_tab
#check @codeOf_inl_tab
#check @rsClsF_of_from
#check @hintAll_noAx0
#check @sweepOK_of_low
#print axioms nestLow_tab
#print axioms sweepOK_of_low
#check @tabSt_some
#print axioms tabSt_some
#check @tabNeed_inl
#print axioms tabNeed_inl
#check @sofIsTest_envOf
#print axioms sofIsTest_envOf
#check @memDoneStat_of_states
#print axioms memDoneStat_of_states
#check @sweepCls_of_states
#print axioms sweepCls_of_states
#check @sweepStat_of_states
#print axioms sweepStat_of_states
#check @oneCls_of_states
#print axioms oneCls_of_states

end Glue
end SkaModel
end Formalization
