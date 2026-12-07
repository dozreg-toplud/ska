import lemmas.Ska.SoftDonePreOf
import lemmas.Ska.TotInvFinish

/-!
# `MeanRubOk` from two facts of the state where `+soft-done` starts (tracks W28h, W28i)

W28g's `MeanRubOk` (`SoftDonePreOf.lean`, the `OkAt` half of C6's `MeanRub`) asks, where the
`+soft-emit` of a `%mean` call with tries starts, that the register `+soft-cons` answers (`rub`), when
old, is no parameter and no virtual parameter of a label `out` reaches.  `rub` is then a source of
`req` or the ROOT register of the entry's need (`softCutsM_reg`, `softConsM_reg`): so it is enough that
no such register is (`MeanSafe`, a fact of the entry and the blocks alone, which reads no `+soft-cut`).

Track W28i: `MeanBad` is the root, not every register of the need.  A `%6` whose branches are sound for
the need of a soft bond forks it (`+soft-fork` is false), and `+fork-need`'s join takes the bond's
need registers as parameters: when the bond was split first (a cons in the trap), the entry keeps a
`req` and a join has registers of its need below the root (`checks/Ska/MeanForkCheck.lean`).  The root
of the need and the sources of `req` are no parameter there.

* `MeanBad`, **`MeanSafe`**; **`meanRubOk_of`**: `MeanRubOk` from `MeanSafe` at the same state.
* `MeanParFree` (no block of the state has a register of `MeanBad` as a parameter: no reach read),
  `MeanReqFree` (no other entry, at another head, has a register of `MeanBad` in a need of its `req`);
  **`meanSafe_of`**: `MeanSafe` from the two and `out` not reaching the head (C6's `PlainR.nOh`): the
  virtual parameters at a label are the `req` registers of the entries headed there (`softV_mem`).
* (track W28i) **`meanParFree_softDoneL`**: `MeanParFree` through the earlier entries' `+soft-emit`s
  (O30's walk at the clause `¬ MeanBad s`); **`meanRubOk_softDone`**: `MeanRubOk` where an entry's
  `+soft-emit` starts from `MeanParFree` and `MeanReqFree` where `+soft-done` starts;
  **`SoftEmitAsk`** (now these two facts of one state) and **`softDonePre_of`** (moved here).

EXECUTED on hand witnesses by `checks/Ska/MeanRubCheck.lean` and `checks/Ska/MeanForkCheck.lean` (the
corpus has no `%mean` call with tries).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map]

/-- The registers `+soft-cons` can answer old at a `%mean` call with tries: the root register of the
need (track W28i: not every register of it, see the header), or a source of `req`. -/
def MeanBad (s : SoftCall) (r : Nat) : Prop := NRoot s.ned r ∨ ∃ p ∈ s.req, p.1 = r

/-- **`MeanSafe`**: at a `%mean` entry, no register of `MeanBad` is a parameter or a virtual parameter
(`V`) of a label `out` reaches. -/
def MeanSafe (bl : Map Blob) (V : Nat → List Nat) (s : SoftCall) : Prop :=
  s.kin = 2 → ∀ r, MeanBad s r → ∀ z, RFrom bl s.out z → OkAt bl V r z

/-- **`MeanRubOk` from `MeanSafe`** (track W28h): an old `rub` is a source of `req` (the top at the
axis `1`) or a register of the need; a register `+soft-cut` or `+soft-cons` took is not old. -/
theorem meanRubOk_of [HoonMapKeys Map] {V : Nat → List Nat} {g : Comp.Gen Map} {s : SoftCall} (h : MeanSafe g.blocks V s) :
    MeanRubOk V g s := by
  intro hk x g1 e1 _ kon rub g5 e5 hlt z hz
  refine h hk rub ?_ z hz
  obtain ⟨m1, t1⟩ := softCutsM_reg _ _ _ _ _ _ _ _ e1
  obtain ⟨m5, t5⟩ := softConsM_reg _ _ _ _ _ _ _ e5
  simp only at t5
  rcases t5 with hl | hr | hr
  · obtain ⟨⟨q, r, n⟩, ht', et⟩ := List.mem_map.mp (List.mem_reverse.mp (mem_of_lookup hl))
    simp only [Prod.mk.injEq] at et
    obtain ⟨-, rfl⟩ := et
    rcases t1 _ ht' with h0 | ⟨p, hp, hp'⟩ | h0
    · exact absurd h0 List.not_mem_nil
    · exact Or.inr ⟨p, hp, hp'.symm⟩
    · simp only at h0; omega
  · exact Or.inl hr
  · omega

/-- No block has a register of `MeanBad` as a parameter (a fact of the blocks alone). -/
def MeanParFree (bl : Map Blob) (s : SoftCall) : Prop :=
  ∀ k b, HoonMap.get bl k = some b → ∀ r ∈ b.par, ¬ MeanBad s r

/-- No entry headed elsewhere has a register of `MeanBad` in a need of its `req`. -/
def MeanReqFree (sf : Map SoftCall) (s : SoftCall) : Prop :=
  ∀ k c, HoonMap.get sf k = some c → c.head ≠ s.head → ∀ q ∈ c.req, ∀ y ∈ flattenNeed q.2, ¬ MeanBad s y

/-- **`MeanSafe` from the two global facts** (track W28h): a label `out` reaches is not the head
(`PlainR.nOh`), so an entry headed there is another entry. -/
theorem meanSafe_of [HoonMapKeys Map] {bl : Map Blob} {sf : Map SoftCall} {s : SoftCall} (hP : MeanParFree bl s)
    (hR : MeanReqFree sf s) (hO : ¬ RFrom bl s.out s.head) : MeanSafe bl (softV sf) s := by
  intro _ r hr z hz
  refine ⟨fun hv => ?_, fun bz hbz hm => hP z bz hbz r hm hr⟩
  obtain ⟨k, c, hc, rfl, q, hq, hy⟩ := softV_mem.mp hv
  exact hR k c hc (fun e => hO (e ▸ hz)) q hq r hy hr

/-- **`MeanParFree` through the `+soft-emit`s of the entries before `s`** (track W28i): O30's walk at
the clause `¬ MeanBad s` (`abT_softDoneL`).  The parameters a `+soft-emit` makes are fresh (above
every register of `MeanBad s`, all below `re` where `+soft-done` starts: `hlt`) or registers of needs
of that entry's `req` (`hpre`, which `MeanReqFree` gives at another head). -/
theorem meanParFree_softDoneL [HoonMapKeys Map] {g0 g : Comp.Gen Map} {s : SoftCall} {pre : List (Nat × SoftCall)}
    {u : Unit} (A : AB g0) (hP : MeanParFree g0.blocks s) (hlt : ∀ r, MeanBad s r → r < g0.re)
    (hpre : ∀ p ∈ pre, ReqLt g0.re p.2 ∧ ∀ q ∈ p.2.req, ∀ y ∈ flattenNeed q.2, ¬ MeanBad s y)
    (e : (softDoneL softEmit pre : CM Map Unit) g0 = some (u, g)) : MeanParFree g.blocks s :=
  (abq_iff.mp ((abT_softDoneL (C := fun r => ¬ MeanBad s r)
    (fun r hr hb => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hlt r hb) hr)) pre hpre).run g0 u g
      (abq_iff.mpr ⟨A, hP⟩) (Nat.le_refl _) e).1).2

/-! ## Where `+soft-done` starts (track W28i)

`MeanRubOk` where an entry's `+soft-emit` starts follows from two facts of the state where `+soft-done`
starts (`meanRubOk_softDone`): `MeanParFree` there is kept by the earlier entries' `+soft-emit`s
(`meanParFree_softDoneL`; their `req` needs are off `MeanBad s` by `MeanReqFree`, their heads differ by
`SoftDisj`), and `out` does not reach the head (`plainR_of`: `NoCyc` from the rank of `RG`, kept by
`rg_softDoneL`; `plain` and `last` kept by `softDoneL_keep` and `SoftApart`). -/

variable [HoonMapKeys Map] {S : Type} [HoonSet S]

/-- **`MeanRubOk` where an entry's `+soft-emit` starts** (track W28i), from `MeanParFree` and
`MeanReqFree` where `+soft-done` starts and C4's `hl` (the head reaches `last`, `hl_softDoneL`). -/
theorem meanRubOk_softDone [MapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hpre : Comp.RunPre env snd true Option.none nm) (hC : Comp.SoftCases env nm)
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    {nex : NextL S} {g1 : GenSf Map} {nedFinal : Need} {g2 : Comp.Gen Map} {u : Unit} {g3 : GenSf Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2))
    (hcov : Nodes (fun _ s => CovNode Map nedFinal less s) 0 nex.laz)
    (h3 : coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3))
    {pre : List (Nat × SoftCall)} {o : Nat} {s : SoftCall} {rest : List (Nat × SoftCall)} {g : Comp.Gen Map}
    (ht : tapS g3.soft = pre ++ (o, s) :: rest) (hd : (softDoneL softEmit pre : CM Map Unit) g3.g = some ((), g))
    (hl : s.req ≠ [] → RFrom g.blocks s.head s.last)
    (hPR : s.kin = 2 → s.req ≠ [] → MeanParFree g3.g.blocks s ∧ MeanReqFree g3.soft s) :
    MeanRubOk (softV g3.soft) g s := by
  intro hk
  by_cases hq : s.req = []
  · intro x g1' e1 htr
    rw [hq] at e1
    unfold softCutsM at e1
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e1
    obtain ⟨rfl, -⟩ := e1
    exact (htr rfl).elim
  obtain ⟨hP, hR⟩ := hPR hk hq
  have hmem : ∀ p ∈ pre ++ (o, s) :: rest, HoonMap.get g3.soft p.1 = some p.2 := fun p hp => hT _ p (by rw [ht]; exact hp)
  have hs : HoonMap.get g3.soft o = some s := hmem (o, s) (List.mem_append_right _ List.mem_cons_self)
  have hpm : ∀ p ∈ pre, HoonMap.get g3.soft p.1 = some p.2 := fun p hp => hmem p (List.mem_append_left _ hp)
  have F := Comp.softEnt_fin hpre hC h1 h2 hcov h3
  have G := F.2.1 o s hs
  have hne : ∀ p ∈ pre, p.1 ≠ o := fun p hp e => by
    have n := hN g3.soft
    rw [ht, List.map_append, List.map_cons] at n
    exact (List.nodup_append.mp n).2.2 _ (List.mem_map_of_mem hp) _ List.mem_cons_self e
  obtain ⟨A3, R3⟩ := abReq_softStart h1 h2 h3
  have hlt : ∀ r, MeanBad s r → r < g3.g.re := fun r hr => by
    rcases hr with hr | ⟨p, hp, rfl⟩
    · exact G.nb r (nmem_of_nroot hr)
    · exact Comp.softSrc_fin hpre hC h1 h2 h3 o s hs p hp
  have hP' : MeanParFree g.blocks s := meanParFree_softDoneL A3 hP hlt (fun p hp => ⟨R3 p.1 p.2 (hpm p hp),
    fun q hq y hy => hR p.1 p.2 (hpm p hp)
      (fun e => F.2.2.1 p.1 p.2 o s (hpm p hp) hs (hne p hp) p.2.head (Or.inl rfl) (Or.inl e)) q hq y hy⟩) hd
  -- `out` does not reach the head where the entry's `+soft-emit` starts
  have Pr := runOK_runLCS2 env snd nm Option.none _ _ _ _ _ h1 rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx), softI_empty _, fun x hp => absurd hp (pl_empty x)⟩
  obtain ⟨R2, -, -, -⟩ := rg_qm (T := fun _ => True) (kdl_qm_needOrd ord) Pr.rg h2
  obtain ⟨Rg3, -⟩ := rg_quiet (T := fun _ => True) R2 ((qs_coerceLazyLS nedFinal less _ _).q _ _ _ h3)
  have H2 : SoftMapOK (⟨g2, g1.soft⟩ : GenSf Map).g (⟨g2, g1.soft⟩ : GenSf Map).soft :=
    Pr.soft.ok.quiet Pr.rg ((kdl_qm_needOrd ord).q _ _ _ h2)
  obtain ⟨hEl, hPl⟩ := softList_of_map hT (hN _) (SoftMapOK.coerce h3 R2 H2)
  rw [ht] at hEl hPl
  obtain ⟨hPre, -, hap⟩ := List.pairwise_append.mp hPl
  obtain ⟨Rg, -⟩ := rg_softDoneL pre Rg3 (fun p hp => hEl p (List.mem_append_left _ hp)) hPre hd
  obtain ⟨-, ⟨ρ, hρ⟩, -⟩ := Rg.rk
  have E := hEl (o, s) (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨lb, lt, hlb, hlf, hlt'⟩ := E.last (Or.inr hk)
  obtain ⟨pb, pt, hpb, hpf, hpt⟩ := E.plain2 hk
  obtain ⟨-, hkeep⟩ := softDoneL_keep (fun y => y = s.plain ∨ y = s.last) pre
    (fun p hp y hy hy' => by
      have a := hap p hp (o, s) List.mem_cons_self y hy'
      rcases hy with rfl | rfl
      · exact a.1 rfl
      · exact a.2 rfl) hd
  have kp := hkeep s.plain (Or.inl rfl) (G.lt _ (Or.inr (Or.inr (Or.inl rfl))))
  have kl := hkeep s.last (Or.inr rfl) (G.lt _ (Or.inr (Or.inl rfl)))
  have hO := (plainR_of (noCyc_of_rank hρ) (hl hq) (kl.trans hlb) hlf hlt' (kp.trans hpb) hpf hpt).nOh
  exact meanRubOk_of (meanSafe_of hP' hR hO) hk

#check @meanRubOk_softDone

/-- **What `SoftDonePre` still asks** (track W28c; track W28i: NARROWED from `MeanRubOk` where each
entry's `+soft-emit` starts to two facts of the one state where `+soft-done` starts, no `+soft-emit`
inside): per `%mean` entry with a `req`, `MeanParFree` and `MeanReqFree`.  EXECUTED on hand witnesses
(`checks/Ska/MeanRubCheck.lean`). -/
def SoftEmitAsk (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape) : Prop :=
  ∀ nex g1 nedFinal g2 u g3,
    runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
    coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    ∀ o s, HoonMap.get g3.soft o = some s → s.kin = 2 → s.req ≠ [] →
      MeanParFree g3.g.blocks s ∧ MeanReqFree g3.soft s

/-- **`SoftDonePre` from the run and `SoftEmitAsk`** (track W28b; track W28c: `hl` is a theorem; track
W28i: `MeanRubOk` where each `+soft-emit` starts is `meanRubOk_softDone`): `ArgLt` where `+soft-done`
starts is `argLt_softDone`; `head ≠ last` at each entry is `SoftEntG.ne` (`softEnt_fin`); `hl` where
each `+soft-emit` starts is `hl_softDoneL` from `softHl_fin`; `MeanRub` is `meanRub_of`. -/
theorem softDonePre_of [MapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hpre : Comp.RunPre env snd true Option.none nm) (hC : Comp.SoftCases env nm)
    (hcov : ∀ nex g1 nedFinal g2,
      runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
      (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
      Nodes (fun _ s => CovNode Map nedFinal less s) 0 nex.laz)
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    (hE : SoftEmitAsk (S := S) (Map := Map) env snd nm ord less) :
    SoftDonePre (S := S) (Map := Map) env snd tapS nm ord less := by
  intro nex g1 nedFinal g2 u g3 h1 h2 h3
  refine ⟨argLt_softDone hpre hC h1 h2 h3, fun pre o s rest g ht hd => ?_⟩
  have hcv := hcov nex g1 nedFinal g2 h1 h2
  have F := Comp.softEnt_fin hpre hC h1 h2 hcv h3
  have hs : HoonMap.get g3.soft o = some s := hT _ (o, s) (by rw [ht]; exact List.mem_append_right _ List.mem_cons_self)
  have G := F.2.1 o s hs
  -- (track W28f) an earlier entry is at another key (`hN`); its labels are off the region
  -- (`SoftRegApart`; track W28g: the epilogue too)
  have hne : ∀ p ∈ pre, p.1 ≠ o := fun p hp e => by
    have n := hN g3.soft
    rw [ht, List.map_append, List.map_cons] at n
    exact (List.nodup_append.mp n).2.2 _ (List.mem_map_of_mem hp) _ List.mem_cons_self e
  have hA' : s.req ≠ [] → ∀ y, RSince g3.g (s.last + 1) s.head y → y ≠ s.last → ∀ p ∈ pre, ¬ SoftLab p.2 y :=
    fun _ y p _ q hq' hl => F.2.2.2 o s q.1 q.2 hs (hT _ q (by rw [ht]; exact List.mem_append_left _ hq'))
      (Ne.symm (hne q hq')) id y p hl
  have hl : s.req ≠ [] → RFrom g.blocks s.head s.last := fun hq => hl_softDoneL G.hl (hA' hq) hd
  -- (track W28g) `rub < re`: the sources of `req` (`softSrc_fin`) and the need's registers
  -- (`SoftEntP.nb`) are below `re` where `+soft-done` starts, and `+soft-emit` raises it
  have r3 := softDoneL_re pre hd
  exact ⟨fun _ => G.ne, hl,
    meanRub_of (fun p hp => Nat.lt_of_lt_of_le (Comp.softSrc_fin hpre hC h1 h2 h3 o s hs p hp) r3)
      (G.nb.mono r3) (meanRubOk_softDone hpre hC hT hN h1 h2 hcv h3 ht hd hl (hE nex g1 nedFinal g2 u g3 h1 h2 h3 o s hs))⟩

#check @SoftEmitAsk
#check @softDonePre_of

/-! ## `SoftEmitAsk` from the tie facts (track W28j)

`checks/Ska/MeanRunCheck.lean` executes, before and after every sub-run of the run and where
`+soft-done` starts, a STATE invariant that reads no lazy in flight: per `%mean` entry with a `req`,
its need's root is a register of a need of its own `req` (not as the source) or an op defines it
(`+split`'s `con` at the bond, `+coerce-lazy`'s `mov`), and every source of its `req` is defined by
an op, a key of `cond` (a proxy) or a register of the final need (`MeanTie`); and no source of a
`req` is a register of its own need (`SrcOut`).  Where `+soft-done` starts, the potential of
`du_coerced` (`DefUniq`; the registers of `reqPot`, of the final need and the keys of `cond`
undefined, each counted once) turns them into `MeanParFree` and `MeanReqFree` (**`meanFree_of_tie`**).
Both facts only grow along the run (`req` and the definitions only grow), so the run invariant has
no transient case at `+collapse-lazy-atom` (whose asked tree stays on the stack). -/

/-- A register an op of some block defines. -/
def OpDefd (bl : Map Blob) (r : Nat) : Prop := ∃ o i, DefSite bl r (o, some i)

/-- **The tie facts of a `%mean` entry** (track W28j): the root of its need is a register of a need of
its own `req` (not as the source, `reqRegsC`) or an op defines it; every source of its `req` is
defined by an op, a key of `cond`, or a register of `fin` (the final need). -/
def MeanTie (fin : List Nat) (g : Comp.Gen Map) (s : SoftCall) : Prop :=
  (∀ r, NRoot s.ned r → r ∈ reqRegsC s ∨ OpDefd g.blocks r) ∧
  ∀ p ∈ s.req, OpDefd g.blocks p.1 ∨ (HoonMap.get g.cond p.1).isSome = true ∨ p.1 ∈ fin

/-- No source of a `req` is a register of its own need. -/
def SrcOut (sf : Map SoftCall) : Prop :=
  ∀ k c, HoonMap.get sf k = some c → ∀ q ∈ c.req, q.1 ∉ flattenNeed q.2

/-- A register of an entry's lists is in the map's lists. -/
theorem mem_mapPot {ν : Type} [MapKeys Map] {F : ν → List Nat} {m : Map ν} {o : Nat} {v : ν}
    (h : HoonMap.get m o = some v) {y : Nat} (hy : y ∈ F v) : 1 ≤ (mapPot F m).count y := by
  rw [mapPot_split F m o y, potAt_some h]
  have := List.count_pos_iff.mpr hy
  omega

/-- Two entries at two keys with one register count twice. -/
theorem mapPot_two {ν : Type} [MapKeys Map] {F : ν → List Nat} {m : Map ν} {o k : Nat} {v w : ν}
    (ho : HoonMap.get m o = some v) (hk : HoonMap.get m k = some w) (ne : k ≠ o) {y : Nat}
    (hv : y ∈ F v) (hw : y ∈ F w) : 2 ≤ (mapPot F m).count y := by
  rw [mapPot_split F m o y, potAt_some ho]
  have h1 := List.count_pos_iff.mpr hv
  have h2 : 1 ≤ (potRest F m o).count y := by
    refine List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨k, ?_, ?_⟩)
    · refine List.mem_filter.mpr ⟨(MapKeys.mem_keys m k).mpr (by rw [hk]; rfl), ?_⟩
      simpa using ne
    · rw [potAt_some hk]; exact hw
  omega

/-- **`MeanParFree` and `MeanReqFree` from the tie facts** (track W28j), at a state whose potential over
`keyDK` is at most one with the registers of `reqPot` and `fin` (`du_coerced` where `+soft-done`
starts): a parameter is a definition, so it is no register of `reqPot`, of `fin` or a key of `cond`,
and no op defines it (`DefUniq`); a register of another entry's `req` need is in `reqPot` (`SrcOut`),
so it is none of these either, and not the root of a need of this entry's own `req` (two keys). -/
theorem meanFree_of_tie [MapKeys Map] {g : Comp.Gen Map} {sf : Map SoftCall} {fin : List Nat}
    (G : GXD (keyDK fun _ => false) g (reqPot sf ++ fin)) {o : Nat} {s : SoftCall}
    (hs : HoonMap.get sf o = some s) (hT : MeanTie fin g s) (hO : SrcOut sf) :
    MeanParFree g.blocks s ∧ MeanReqFree sf s := by
  have G' := gxd_defD_keyList G
  obtain ⟨hU, -, hN⟩ := du_of_gxd G'
  have hkey : ∀ y, (HoonMap.get g.cond y).isSome = true → y ∈ keyList g := fun y hy => by
    have h := G y
    have : keyI (fun _ => false) g y = 1 := by unfold keyI; simp [hy]
    simp only [keyDK] at h
    refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, hy⟩
    split at h <;> omega
  have hpot : ∀ y, y ∈ reqPot sf → ¬ Defd g.blocks y := fun y hy => hN y (by simp [hy])
  have hop : ∀ y, OpDefd g.blocks y → ∀ s', DefSite g.blocks y (s', Option.none) → False :=
    fun y ⟨o', i, h⟩ s' h' => by cases hU y _ _ h h'
  refine ⟨fun k b hb r hr hbad => ?_, fun k c hc hne q hq y hy hbad => ?_⟩
  · have hd : DefSite g.blocks r (k, Option.none) := ⟨b, hb, hr⟩
    rcases hbad with hR | ⟨p, hp, rfl⟩
    · rcases hT.1 r hR with h | h
      · exact hpot r (List.count_pos_iff.mp (mem_mapPot hs h)) ⟨_, hd⟩
      · exact hop _ h k hd
    · rcases hT.2 p hp with h | h | h
      · exact hop _ h k hd
      · exact hN _ (by simp [hkey _ h]) ⟨_, hd⟩
      · exact hN _ (by simp [h]) ⟨_, hd⟩
  · have hyq : y ∈ reqRegsC c :=
      List.mem_flatMap.mpr ⟨q, hq, List.mem_filter.mpr ⟨hy, by
        simp only [bne_iff_ne, ne_eq]
        exact fun e => hO k c hc q hq (e ▸ hy)⟩⟩
    have c1 : 1 ≤ (reqPot sf).count y := mem_mapPot hc hyq
    have hko : k ≠ o := fun e => hne (by rw [e, hs] at hc; cases hc; rfl)
    have hb : (reqPot sf).count y + fin.count y + (keyList g).count y ≤ 1 := by
      have := G' y
      simp only [defD, List.count_append] at this
      split at this <;> omega
    rcases hbad with hR | ⟨p, hp, rfl⟩
    · rcases hT.1 y hR with h | h
      · have : 2 ≤ (reqPot sf).count y := mapPot_two hs hc hko h hyq
        omega
      · obtain ⟨o', i, h⟩ := h
        exact hpot y (List.count_pos_iff.mp c1) ⟨_, h⟩
    · rcases hT.2 p hp with h | h | h
      · obtain ⟨o', i, h⟩ := h
        exact hpot _ (List.count_pos_iff.mp c1) ⟨_, h⟩
      · have := List.count_pos_iff.mpr (hkey _ h)
        omega
      · have := List.count_pos_iff.mpr h
        omega

/-- **The tie facts where `+soft-done` starts** (track W28j), per `%mean` entry with a `req`, and
`SrcOut`: the run invariant `checks/Ska/MeanRunCheck.lean` executes at every sub-run. -/
def MeanTieAsk (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape) : Prop :=
  ∀ nex g1 nedFinal g2 u g3,
    runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
    coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    SrcOut g3.soft ∧ ∀ o s, HoonMap.get g3.soft o = some s → s.kin = 2 → s.req ≠ [] →
      MeanTie (flattenNeed nedFinal) g3.g s

/-- **`SoftEmitAsk` from the tie facts** (track W28j): `meanFree_of_tie` at the potential of
`du_coerced`. -/
theorem softEmitAsk_of_tie [MapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {ord : NeedOrd} {less : Cape} (hT : MeanTieAsk (S := S) (Map := Map) env snd nm ord less) :
    SoftEmitAsk (S := S) (Map := Map) env snd nm ord less := by
  intro nex g1 nedFinal g2 u g3 h1 h2 h3 o s hs hk hq
  cases u
  have G := du_coerced dFam_keyDK dAx_keyDK kuSteps_keyDK gxd_keyDK_gen0 env snd nm ord less h1 h2 h3
  obtain ⟨hO, hT'⟩ := hT nex g1 nedFinal g2 () g3 h1 h2 h3
  exact meanFree_of_tie G hs (hT' o s hs hk hq) hO

#check @OpDefd
#check @MeanTie
#check @SrcOut
#check @mem_mapPot
#check @mapPot_two
#check @meanFree_of_tie
#check @MeanTieAsk
#check @softEmitAsk_of_tie
#print axioms meanFree_of_tie
#print axioms softEmitAsk_of_tie

#check @MeanBad
#check @MeanSafe
#check @meanRubOk_of
#check @MeanParFree
#check @MeanReqFree
#check @meanSafe_of
#check @meanParFree_softDoneL

#print axioms meanRubOk_softDone
#print axioms softDonePre_of

end Raw
end SkaModel
end Formalization
