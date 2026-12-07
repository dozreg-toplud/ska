import lemmas.Ska.CompNaryTopDone

/-!
# A run's result parked behind a hinted nomm, in the new tower (track B8, README Gaps 37)

`+past` over a hinted nomm (a direct call to a callee that is not pure) parks the need it is given
when that need asks something (`pastL_hinted`): a new block `o = [hop th]`, tagged with the region,
and the result `[bunt ~ [o need]]`, whose only entry is the parked need at `o`.  At the 12 off-tail
members of `DirFrag` it parks the tail's result of a cons with a hinted head (6 sites) and the new
part's result of a `%10` with a hinted recipient (1 site) (`BakeDirCheck`, section `Where the 12
park, by kind`).

* `runOKGen_park`: a run at an entry-free goal in the new tower (`RunOKGen`, `GrowR`, `ResG`,
  `TagCS`, the class `NextGC0`'s conclusion) stays one with its result parked: the semantics of the
  parked result is the entry's fill (`AgreeGA` at the fresh block `o`: a jump into `o` fills the
  result's sure need `u` from the subject, then hops to the run's jump), followed by the run's own
  `sem`; where the subject does not fit `u` the fill crashes, which is what `+mink` does by the run's
  `nec`.  B15: any result (was: a sure need only); its entries stay below `o` and go along
  (`entries_parkL`, up to order).
* `nextGC0_pastL`: the same through `+past` itself (parked or not).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The entries of a result parked by `+past`** (`pastL_hinted`; B15): the parked need's own entry
at the new label, then the result's entries, up to order. -/
theorem entries_parkL (laz : Lazy S) (o : Nat) :
    (entries (mk Sure.bunt [] ((o, mk laz.sure laz.fork []) :: laz.bond) : Lazy S)).Perm
      ((o, mk laz.sure laz.fork []) :: entries laz) := by
  rcases laz with ⟨s, fk, b⟩
  simp only [entries, bondEntries, forkEntries, sure_mk, fork_mk, bond_mk, List.append_nil, List.nil_append,
    List.cons_append]
  exact List.Perm.cons _ List.perm_append_comm

/-- **A run's result, parked behind a new block, at an entry-free goal** (the new tower; B15: any
result, with entries and forks, was a sure need only): the conclusion of `NextGC0` for the run gives
it for the parked result `[bunt ~ [[o [sure fork ~]] bond]]` from the state with the block
`o = [hop j]` emitted and tagged (`+past` over a hinted nomm, `pastL_hinted`).  The parked result's
entries are `o`'s and the run's (`entries_parkL`, up to order: the fills read their needs as sets,
`FillSemL.perm`); the run's labels lie below `o`. -/
theorem runOKGen_park (lib : Lib) (N : Needs) {P : Noun → Prop} {f : Noun} {L : Lazy S} {th : Jmp} {Q : Wit}
    {region : List Nat} {g0 g1 : Gen Map} {laz : Lazy S} {j : Jmp}
    (G : PremG (Map := Map) L th g0) (hL : entries L = [])
    (R : RunOKGen lib N P f L th Q false g0 g1 ⟨laz, j⟩) (gu : GrowR g0 g1)
    (Res : ResG (Map := Map) L g0 g1 laz) (T : TagCS region g0 g1) (Te : ∀ e ∈ entries laz, TagOK region g1 e.1) :
    RunOKGen lib N P f L th Q false g0 ((g1.emitted ⟨[], [], Termin.hop j⟩).tagged g1.bo region)
        ⟨mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond), jmp0 g1.bo⟩ ∧
      GrowR g0 ((g1.emitted ⟨[], [], Termin.hop j⟩).tagged g1.bo region) ∧
      ResG (Map := Map) L g0 ((g1.emitted ⟨[], [], Termin.hop j⟩).tagged g1.bo region)
        (mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond)) ∧
      TagCS region g0 ((g1.emitted ⟨[], [], Termin.hop j⟩).tagged g1.bo region) ∧
      ∀ e ∈ entries (mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond) : Lazy S),
        TagOK region ((g1.emitted ⟨[], [], Termin.hop j⟩).tagged g1.bo region) e.1 := by
  have eP := entries_parkL laz g1.bo
  have lu0 := Res.lu (0, laz) (List.mem_cons_self ..)
  generalize hg2 : (g1.emitted ⟨[], [], Termin.hop j⟩).tagged g1.bo region = g2
  have d1 : g1.drop = false := R.drop.trans G.drop
  have re2 : g2.re = g1.re := by rw [← hg2, tagged_re, emitted_re]
  have bo2 : g2.bo = g1.bo + 1 := by rw [← hg2, tagged_bo, emitted_bo]
  have dr2 : g2.drop = g1.drop := by rw [← hg2, tagged_drop, emitted_drop]
  have co2 : g2.cond = g1.cond := by rw [← hg2, tagged_cond, emitted_cond]
  have bl2 : ∀ k, k ≠ g1.bo → HoonMap.get g2.blocks k = HoonMap.get g1.blocks k := fun k hk => by
    rw [← hg2, tagged_blocks, emitted_get_ne g1 _ hk]
  have bl2o : HoonMap.get g2.blocks g1.bo = some ⟨[], [], Termin.hop j⟩ := by
    rw [← hg2, tagged_blocks, emitted_get g1 _ d1]
  have hlo : 1 ≤ j.there := R.lo
  have hhi : j.there < g1.bo := R.hi
  have hbo := R.bo
  have hre := R.re
  have hja : j.args = [] := by
    rcases R.ent with ⟨_, _, _, ha⟩ | e
    · exact ha
    · have e' : j = th := e
      rw [e']; exact G.ta
  -- the run's labels lie below the new block
  have hlab : ∀ e ∈ entries laz, (g0.bo ≤ e.1 ∧ e.1 < g1.bo) ∧
      ∃ B th', HoonMap.get g1.blocks e.1 = some ⟨[], B, Termin.hop th'⟩ := by
    intro e he
    obtain ⟨h, b⟩ := R.labs e he
    rcases h with h | h
    · rw [hL] at h; cases h
    · exact ⟨h, b⟩
  have hne : ∀ e ∈ entries laz, e.1 ≠ g1.bo := fun e he h => by have := (hlab e he).1.2; omega
  have mP : ∀ e, e ∈ entries (mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond) : Lazy S) ↔
      e = (g1.bo, mk laz.sure laz.fork []) ∨ e ∈ entries laz := fun e => by
    rw [eP.mem_iff, List.mem_cons]
  have sAo : (suresAt (mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond) : Lazy S) g1.bo).Perm
      [laz.sure] := by
    have h1 := atL_perm eP g1.bo
    rw [atL_cons_eq (g1.bo, mk laz.sure laz.fork []) (entries laz), atL_none hne] at h1
    exact h1
  have sAn : ∀ o, o ≠ g1.bo →
      (suresAt (mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond) : Lazy S) o).Perm (suresAt laz o) :=
    fun o ho => by
      have h1 := atL_perm eP o
      rw [atL_cons_ne (e := (g1.bo, mk laz.sure laz.fork [])) (Ne.symm ho)] at h1
      exact h1
  have GU2 : GrowU g1 g2 := by
    rw [← hg2]
    exact (growU_emit (b := ⟨[], [], Termin.hop j⟩) (jumpsBelow_hop hlo hhi) (gu.up G.up)).trans
      (growU_tagged _ _ _)
  have gu2 : GrowR g0 g2 := gu.trans GU2.toR
  obtain ⟨T2, T2o⟩ := lazyBound_tagCS j region d1
  rw [hg2] at T2 T2o
  have noB : ∀ r, ¬ NMem (Sure.bunt : Sure S).ned r := fun r h => h
  have F : FrameG (Map := Map) L th Q g0 g2
      ⟨mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond), jmp0 g1.bo⟩ :=
    { re := by rw [re2]; exact hre
      bo := by rw [bo2]; omega
      drop := by rw [dr2]; exact R.drop
      keep := fun o ho hn => by rw [bl2 o (by omega)]; exact R.keep o ho hn
      grow := gu2.toG
      cfr := R.cfr.trans (condFresh_of_eq (Nat.le_of_eq re2.symm) co2)
      lo := by show 1 ≤ g1.bo; omega
      hi := by show g1.bo < g2.bo; rw [bo2]; omega
      ent := Or.inl ⟨_, bl2o, rfl, rfl⟩
      regs := fun r hr => absurd hr (noB r)
      dist := trivial
      eregs := fun e he => by
        rcases (mP e).mp he with rfl | he'
        · refine ⟨R.dist, fun r hr => ?_⟩
          rcases R.regs r hr with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨h.1, by rw [re2]; exact h.2⟩)
        · obtain ⟨d, hr⟩ := R.eregs e he'
          exact ⟨d, fun r h => by rw [re2]; exact hr r h⟩
      labs := fun e he => by
        rcases (mP e).mp he with rfl | he'
        · exact ⟨Or.inr ⟨hbo, by rw [bo2]; omega⟩, [], j, bl2o⟩
        · obtain ⟨⟨h1, h2⟩, B, th', hb⟩ := hlab e he'
          exact ⟨Or.inr ⟨h1, by rw [bo2]; omega⟩, B, th', by rw [bl2 _ (hne e he')]; exact hb⟩
      labDisj := by
        show (entries _).Pairwise _
        exact (List.Perm.pairwise_iff (fun h heq r h1 h2 => h heq.symm r h2 h1) eP).mpr
          (List.pairwise_cons.mpr ⟨fun e' he' heq => absurd heq.symm (hne e' he'), R.labDisj⟩)
      dreg := fun s v d w r hq hd => by rw [re2]; exact R.dreg s v d w r hq hd
      ncond := fun r hr => absurd hr (noB r)
      econd := fun e he r hr => by
        rw [co2]
        rcases (mP e).mp he with rfl | he'
        · exact R.ncond r hr
        · exact R.econd e he' r hr
      fronts := fun e he => by rw [hL] at he; cases he }
  -- the run's agreement from the parked result's: the blocks below `o`
  have hagQ : ∀ {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun} {cf : Map (Nat × List Nat)}
      {ned : Need} {s0 s : Noun},
      (∀ (st' : σ) (t' : Trace), AgreeGA lib O c gul st' t' cf ned g0 g2
        (mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond)) s0 s) →
      ∀ (st' : σ) (t' : Trace), AgreeGA lib O c gul st' t' cf ned g0 g1 laz s0 s := by
    intro σ O c gul cf ned s0 s ag st' t'
    refine ⟨fun o h0 h1 hn => ?_, fun o ho h0 => ?_⟩
    · have hn' : o ∉ (entries (mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond) : Lazy S)).map
          Prod.fst := fun hm => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        rcases (mP e).mp he with rfl | he'
        · exact absurd h1 (Nat.lt_irrefl _)
        · exact hn (List.mem_map.mpr ⟨e, he', rfl⟩)
      rw [(ag st' t').1 o h0 (by rw [bo2]; omega) hn', bl2 o (by omega)]
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ho
      obtain ⟨B, th', hb, H⟩ := (ag st' t').2 e.1 (List.mem_map.mpr ⟨e, (mP e).mpr (Or.inr he), rfl⟩) h0
      rw [bl2 _ (hne e he)] at hb
      exact ⟨B, th', hb, EntA.imp H fun A hf => by rw [← re2]; exact hf.perm (sAn e.1 (hne e he))⟩
  -- the parked entry's fill
  have hent : ∀ {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun} {cf : Map (Nat × List Nat)}
      {ned : Need} {s0 s : Noun} (st : σ) (t : Trace),
      AgreeGA lib O c gul st t cf ned g0 g2 (mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond)) s0 s →
      EntA lib O c gul st t ned g2.re [laz.sure] g1.bo [] (Termin.hop j) s0 s := by
    intro σ O c gul cf ned s0 s st t ag
    obtain ⟨B, th', hb, H⟩ := ag.2 g1.bo (List.mem_map.mpr ⟨_, (mP _).mpr (Or.inl rfl), rfl⟩) hbo
    rw [bl2o] at hb
    simp only [Option.some.injEq] at hb
    cases hb
    rw [renJmp_nil _ hja] at H
    simpa using EntA.imp H fun A hf => hf.perm sAo
  -- a register of `ned` is none of the run's sure ones
  have notN : ∀ {ned : Need}, NedOK g0.re g2.re
      (SuOf (mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond) : Lazy S)) (GoalReg L) ned →
      ∀ z, NMem ned z → ¬ NMem laz.sure.ned z := fun hned z hz hu => by
    rcases hned z hz with h3 | h3 | h3
    · rcases R.regs z hu with h | h
      · have := G.goal.sregs z h; rw [re2] at h3; omega
      · rw [re2] at h3; omega
    · exact h3.elim
    · rcases R.regs z hu with h | h
      · exact h3.2 (Or.inl h)
      · omega
  have keepK : ∀ {ned : Need}, NedOK g0.re g2.re
      (SuOf (mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond) : Lazy S)) (GoalReg L) ned →
      ∀ x, KeepN g0.re (SuOf (mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond) : Lazy S))
        (fun x => NMem L.sure.ned x) ned x →
        (NMem ned x ∨ x < g2.re) ∧ ¬ NMem laz.sure.ned x := fun hned x hx => by
    rcases hx with ⟨h1, h2⟩ | ⟨_, h2⟩
    · rcases h1 with h1 | h1
      · refine ⟨Or.inr (by rw [re2]; omega), fun hu => ?_⟩
        rcases R.regs x hu with h | h
        · exact h2 h
        · omega
      · exact ⟨Or.inl h1, notN hned x h1⟩
    · exact h2.elim
  have hcf1 : ∀ {cf : Map (Nat × List Nat)}, (∀ k, k < g2.re → HoonMap.get cf k = HoonMap.get g2.cond k) →
      ∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k := fun hcf k hk => by
    rw [hcf k (by rw [re2]; exact hk), co2]
  have sem : SemG lib N P f L th Q g0 g2
      ⟨mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond), jmp0 g1.bo⟩ := by
    intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn
    have E := hent st t (ag st t)
    have hned1 : NedOK g0.re g1.re (SuOf laz) (GoalReg L) ned := by rw [← re2]; exact hned
    by_cases fu : FitsS laz.sure s
    · obtain ⟨R', e1, hu', hk'⟩ := (E.goes hn).1 (fun L hL => by rw [List.mem_singleton] at hL; subst hL; exact fu)
      rw [execBlob_hop] at e1
      have hn' : HoldsN ned R' s0 := HoldsN.agree _ (fun z hz => hk' z (Or.inl hz)
        (fun L hL => by rw [List.mem_singleton] at hL; subst hL; exact notN hned z hz)) hn
      have H := R.sem cf (hcf1 hcf) c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm (hagQ ag) hned1 R'
        (hu' _ (List.mem_singleton_self _)) hn'
      exact goalSemCMD_step (Needs.le_refl _) (fun x hx => hk' x (keepK hned x hx).1
        (fun L hL => by rw [List.mem_singleton] at hL; subst hL; exact (keepK hned x hx).2)) e1
        (GoalSemCMD.mono (fun x hx => hx) (fun _ _ _ h => h) H)
    · have e1 := (E.goes hn).2 ⟨_, List.mem_singleton_self _, fu⟩
      rcases (R.nec s hs fu).1 gul n tm r hm with rfl | ⟨p, rfl, hp⟩
      · exact ⟨Tone.two t, st, hI, Needs.le_refl _, e1, ToneRel.two htr⟩
      · exact ⟨fun hf => absurd hf hp, fun _ => ⟨Tone.two t, st, hI, Needs.le_refl _, e1, ToneRel.two htr⟩⟩
  have semB : SemGW lib N P f L th Q g0 g2
      ⟨mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond), jmp0 g1.bo⟩ := by
    intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    have E := hent st t (ag st t)
    have hned1 : NedOK g0.re g1.re (SuOf laz) (GoalReg L) ned := by rw [← re2]; exact hned
    by_cases fu : FitsS laz.sure s
    · obtain ⟨R', e1, hu', hk'⟩ := (E.goes hn).1 (fun L hL => by rw [List.mem_singleton] at hL; subst hL; exact fu)
      rw [execBlob_hop] at e1
      have hn' : HoldsN ned R' s0 := HoldsN.agree _ (fun z hz => hk' z (Or.inl hz)
        (fun L hL => by rw [List.mem_singleton] at hL; subst hL; exact notN hned z hz)) hn
      obtain ⟨r, hm, H⟩ := R.semB cf (hcf1 hcf) c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs (hagQ ag) hned1
        R' (hu' _ (List.mem_singleton_self _)) hn' res (by rw [← e1]; exact hres)
      exact ⟨r, hm, goalSemCMD_step (Needs.le_refl _) (fun x hx => hk' x (keepK hned x hx).1
        (fun L hL => by rw [List.mem_singleton] at hL; subst hL; exact (keepK hned x hx).2)) e1
        (GoalSemCMD.mono (fun x hx => hx) (fun _ _ _ h => h) H)⟩
    · have e1 := (E.goes hn).2 ⟨_, List.mem_singleton_self _, fu⟩
      obtain ⟨r, hm, hb⟩ := (R.nec s hs fu).2 gul tm
      refine ⟨r, hm, ?_⟩
      rcases hb with rfl | ⟨p, rfl, hp⟩
      · exact ⟨Tone.two t, st, hI, Needs.le_refl _, e1, ToneRel.two htr⟩
      · exact ⟨fun hf => absurd hf hp, fun _ => ⟨Tone.two t, st, hI, Needs.le_refl _, e1, ToneRel.two htr⟩⟩
  have front : FrontsG (Map := Map) Q false g0 g2 L
      ⟨mk Sure.bunt [] ((g1.bo, mk laz.sure laz.fork []) :: laz.bond), jmp0 g1.bo⟩ := by
    intro a ha; rw [hL] at ha; cases ha
  refine ⟨{ toFrameG := F, nec := fun s _ hnf => absurd (fitsS_bunt s) hnf, front := front, sem := sem,
            semB := semB },
    gu2, ⟨?_, trivial, ?_, fun e he r _ => noB r, fun e he r hr => ?_⟩, T.trans T2, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨?_, List.nodup_nil⟩
      show (((g1.bo, mk laz.sure laz.fork []) :: laz.bond).map (·.1)).Nodup
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, lu0.1⟩
      obtain ⟨b, hb, hb1⟩ := List.mem_map.mp hm
      exact hne b (bond_in_entries hb) hb1
    · rcases (mP e).mp he with rfl | he'
      · exact ⟨List.nodup_nil, lu0.2⟩
      · exact Res.lu e (List.mem_cons_of_mem _ he')
  · intro e he
    rcases (mP e).mp he with rfl | he'
    · exact Res.cl
    · exact Res.ecl e he'
  · rcases (mP e).mp he with rfl | he'
    · rcases R.regs r hr with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h.1, by rw [re2]; exact h.2⟩)
    · rcases Res.eat e he' r hr with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h.1, by rw [re2]; exact h.2⟩)
  · intro e he
    rcases (mP e).mp he with rfl | he'
    · exact T2o
    · exact TagOK.cs T2 (Te e he')

/-- **`NextGC0`'s conclusion passes through `+past`** over any nomm `+past` reads (`hinted` some `b`)
of any result (B15; was: without entries): unchanged where the nomm is not hinted or the result
asks nothing, else parked (`runOKGen_park`). -/
theorem nextGC0_pastL (lib : Lib) (N : Needs) {P : Noun → Prop} {f : Noun} {L : Lazy S} {th : Jmp} {Q : Wit}
    {cod : Bell → Option Bool} {nom : Nomm} {b : Bool} (hh : hinted cod nom = some b)
    {region : List Nat} {g0 g1 g2 : Gen Map} {nq nex : NextL S}
    (G : PremG (Map := Map) L th g0) (hL : entries L = [])
    (R : RunOKGen lib N P f L th Q false g0 g1 nq) (gu : GrowR g0 g1) (Res : ResG (Map := Map) L g0 g1 nq.laz)
    (T : TagCS region g0 g1) (Te : ∀ e ∈ entries nq.laz, TagOK region g1 e.1)
    (hp : pastL cod nq nom region g1 = some (nex, g2)) :
    RunOKGen lib N P f L th Q false g0 g2 nex ∧ GrowR g0 g2 ∧ ResG (Map := Map) L g0 g2 nex.laz ∧
      TagCS region g0 g2 ∧ ∀ e ∈ entries nex.laz, TagOK region g2 e.1 := by
  cases b with
  | false =>
    have e : (pastL cod nq nom region : CM Map (NextL S)) = pure nq := by
      funext g; unfold pastL; split <;> simp [hh]
    rw [e, pure_apply] at hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨R, gu, Res, T, Te⟩
  | true =>
    obtain ⟨laz, j⟩ := nq
    rcases pastL_hinted hh hp with ⟨rfl, rfl, -, -, -⟩ | ⟨rfl, rfl⟩
    · exact ⟨R, gu, Res, T, Te⟩
    · exact runOKGen_park lib N G hL R gu Res T Te

/-- **What `+past` behind a hinted nomm returns asks nothing sure** (B9): the need it was given
when that asks nothing (no register, looks at the subject whole only), else the parked
`[bunt ~ ..]`.  So the first part of a cons over a part parked this way never meets a subject that
the second part's result does not fit. -/
theorem fitsS_pastL {cod : Bell → Option Bool} {nom : Nomm} (hh : hinted cod nom = some true)
    {nex nex' : NextL S} {region : List Nat} {g g' : Gen Map} (h : pastL cod nex nom region g = some (nex', g'))
    (s : Noun) : FitsS nex'.laz.sure s := by
  rcases pastL_hinted hh h with ⟨rfl, -, hn, hs, -⟩ | ⟨rfl, -⟩
  · exact ⟨by rw [hn]; trivial, looks_small hs s⟩
  · exact fitsS_bunt s

/-- **The second part of a cons then `+past` behind a hinted first part, in the class** (B9; B15:
any results of `q`, were entry-free): `q`'s run in `NextGC0`, then `nextGC0_pastL`. -/
theorem runGC0_runPast (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {fq : Noun} {p q : Nomm}
    {b : Bool} (hh : hinted env.cod p = some b) (H : NextGC0 (S := S) (Map := Map) lib N env P fq q)
    (sup : Option Nomm) : RunGC0 (S := S) (Map := Map) lib N P fq (runPast env sup p q) := by
  intro region g0 g2 L th nex G hL hr
  unfold runPast at hr
  obtain ⟨nq, g1, h1, h2⟩ := bind_some hr
  obtain ⟨Q, R, gu, Res, T, Te⟩ := H G hL h1
  exact ⟨Q, nextGC0_pastL lib N hh G hL R gu Res T Te h2⟩

/-- **A cons whose head is hinted over a call-free tail, at an entry-free goal** (B9; kind 21 of
`BakeDirCheck`'s `parkSites`): `+past` parks the tail's result (`runPast`, `runGC0_runPast`), so the
head may call: its `+mink` is never asked to be pure, since the parked result fits every subject
(`fitsS_pastL`); the tail's is (`Mq`).  `runOKGen_consG0` at the split. -/
theorem nextGC0_consPark (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fp fq : Noun}
    {p q : Nomm} (M : MinkCC lib P consK f fp fq) (hh : hinted env.cod p = some true) (hqp : q.pure = true)
    (Mq : MinkEq lib P fq q)
    (Hp : NextGC0 (S := S) (Map := Map) lib N env P fp p) (Hq : NextGC0 (S := S) (Map := Map) lib N env P fq q) :
    NextGC0 (S := S) (Map := Map) lib N env P f (Nomm.cons p q) := by
  intro sup region g0 g1 L th nex G hL h
  obtain ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, hpk, -⟩ := consGAt_of_run env sup (Or.inl hqp) G h
  obtain rfl := hpk hqp
  have rq := CA.rq
  unfold runPast at rq
  obtain ⟨nq0, g2a, -, hpast⟩ := bind_some rq
  exact runOKGen_consG0 lib N (spl := ConsWay.split) (p := p) M (nextGC0_run Hp sup) (fun h => absurd h Bool.false_ne_true)
    (runGC0_runPast lib N env (b := true) hh Hq sup)
    CA G hL (fun s hs => absurd (fitsS_pastL hh hpast s) hs.2) (Mq.sub fun _ h => h.1)

/-- **`[10 [a v] q]` with a hinted recipient over a call-free new part, at an entry-free goal** (B9;
kind 41 of `BakeDirCheck`'s `parkSites`): `+past` parks `v`'s result (`runGC0_runPast`), so the
recipient `q` may call; `runOKGen_consG0` at `+into` (`consGAt_of_ten`). -/
theorem nextGC0_tenPark (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fv fq : Noun} {a : Nat}
    {v q : Nomm} (M : MinkCC lib P (editK a) f fq fv) (hh : hinted env.cod q = some true) (hvp : v.pure = true)
    (Mv : MinkEq lib P fv v)
    (Hq : NextGC0 (S := S) (Map := Map) lib N env P fq q) (Hv : NextGC0 (S := S) (Map := Map) lib N env P fv v) :
    NextGC0 (S := S) (Map := Map) lib N env P f (Nomm.n10 a v q) := by
  intro sup region g0 g1 L th nex G hL h
  obtain ⟨u, rfl⟩ : ∃ u, L = ofSure u := ⟨_, eq_ofSure_of_entries hL⟩
  obtain ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, hpk, -⟩ := consGAt_of_ten env sup (Or.inl hvp) G h
  obtain rfl := hpk hvp
  have rq := CA.rq
  unfold runPast at rq
  obtain ⟨nq0, g2a, -, hpast⟩ := bind_some rq
  exact runOKGen_consG0 lib N (spl := ConsWay.edit a) (p := q) M (nextGC0_run Hq sup) (fun h => absurd h Bool.false_ne_true)
    (runGC0_runPast lib N env (b := true) hh Hv sup) CA G hL
    (fun s hs => absurd (fitsS_pastL hh hpast s) hs.2) (Mv.sub fun _ h => h.1)

#check @entries_park
#check @entries_parkL
#check @runOKGen_park
#check @nextGC0_pastL
#check @fitsS_pastL
#check @runGC0_runPast
#check @nextGC0_consPark
#check @nextGC0_tenPark
#print axioms runOKGen_park
#print axioms nextGC0_pastL
#print axioms nextGC0_consPark
#print axioms nextGC0_tenPark

end Comp
end SkaModel
end Formalization
