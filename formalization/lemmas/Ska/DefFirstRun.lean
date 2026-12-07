import lemmas.Ska.RawInvLiveK
import lemmas.Ska.RawInvCLSpec
import lemmas.Ska.TotInvSoftDone
import lemmas.Ska.CompMede

/-!
# `DefFirst` at `finishLFCS2` as a run invariant (track O49)

`Compiler.optTotal_finishLFCS2_treap` asks `Opt.DefFirst c.blocks` of the n-ary soft straight;
`defFirst_of_live` gives it from "no register with a definition is live at `0`" (`NoDefLive`).
What the run must hand to the finish was found by EXECUTION (`checks/Ska/DefFirstRunCheck.lean`, at
every sub-run of `runLCS2` and every stage of the finish, 501 registered compiles):

* the state form `NoDefLive` at the goal's target holds at every goal and answer, but does not
  compose: a register of a lazy entry's need is undefined during the run and live at the target on
  a path that avoids the entry, and `+coerce-lazy` defines it there;
* track D's relational `LiveC` (the kills of the trees' entries, blocks read modulo `unproxy`)
  FAILS in the soft run (14 / 70 / 20 / 8 records): the soft calls' callee registers are read by the
  call's plain block and defined by `+soft-emit` at the head, after the run;
* with the soft kills (`SoftK`: each soft head first defines its req needs, the virtual parameters
  of `DPV`) it fails at 2 `%mean` compiles only: there a join's branch passes a register that
  nothing defines, statically reached through a second test of a register whose first test chose
  the other branch;
* with that register counted (`Orphan`: below `re`, undefined, no register of a kill) the relational
  form holds at every sub-run, and at the end of the top run every live register is an orphan
  (`DFRunEnd`, the run's own induction, open).

Proved here: **`noDefLive_prep`** (ops in front of one block that read nothing first keep
`NoDefLive` there), `noDefLive_prep_at`, **`noDefLive_addOps`** and **`noDefLive_unpM_addOps`**
(`+add-ops` of ops that read nothing, raw and modulo `unproxy`: the baked immediates, `imms_reads`),
`needOrdAllocRegs_blocks`, `defFirst_of_noDefLive`, and **`defFirst_finishLFCS2_of`**: `DefFirst`
of the straight from `DFRunEnd` and the stage facts `DFStages` (`+coerce-lazy`, `+soft-done`,
`+to-straight`: open, each executed).

The frame of a soft step for (LCO) (the `FB` pattern of W27b): **`LFrame s s'`** (with any outer
kills and each state's soft kills, modulo `unproxy`, liveness at every label only shrinks), `LF m`
(every run of `m` has it), `LF.pure'`, `LF.bind'`, `LFrame.of_grow`, **`lf_softAsk`** (`+soft-ask`
grows a head's kills), **`lf_liftS`** (a `Gen` step that keeps the blocks and `cond`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map]

/-! ## The form -/

/-- **No register with a definition in `bl` is live at `t`.** -/
def NoDefLive (bl : Map Blob) (t : Nat) : Prop := ∀ r, Live bl t r → ¬ Defd bl r

/-- **`DefFirst` from `NoDefLive` at `0`.** -/
theorem defFirst_of_noDefLive [MapKeys Map] {bl : Map Blob} (h : NoDefLive bl 0) : DefFirst bl :=
  defFirst_of_live h

/-- A register live with kills is not killed where the path starts. -/
theorem LiveK.not_kill {bl : Map Blob} {K : Nat → Nat → Prop} {k r : Nat} (h : LiveK bl K k r) : ¬ K k r := by
  cases h with
  | here _ _ hk => exact hk
  | next _ _ _ _ hk => exact hk

/-! ## Ops in front of the entry -/

/-- **Ops in front of the block at `o` only, that read nothing before they define it, keep
`NoDefLive` at `o`**: a register live after them is live before them and not one of theirs. -/
theorem noDefLive_prep {P : Nat → List Pole} {bl bl' : Map Blob} {o : Nat} (hP : Prep P bl bl')
    (hP0 : ∀ k, k ≠ o → P k = []) (hA : ∀ r, ¬ OpsRF (P o) r) (h : NoDefLive bl o) : NoDefLive bl' o := by
  intro r hl hd
  rcases live_prep hP (K := fun k y => k = o ∧ y ∈ defsOf (P o))
      (fun k y hk => by obtain ⟨rfl, m⟩ := hk; exact m) hl with h' | ⟨k, h'⟩
  · have hk := h'.not_kill
    obtain ⟨k, b', hb', m⟩ := (defd_prep hP).mp hd
    rcases m with m | m
    · exact h r h'.live (defd_iff.mpr ⟨k, b', hb', m⟩)
    · by_cases e : k = o
      · subst e; exact hk ⟨rfl, m⟩
      · rw [hP0 k e] at m; simp [defsOf] at m
  · by_cases e : k = o
    · subst e; exact hA r h'
    · rw [hP0 k e] at h'; exact h'

theorem noDefLive_prep_at {bl : Map Blob} {o : Nat} {b : Blob} {A : List Pole}
    (hb : HoonMap.get bl o = some b) (hA : ∀ r, ¬ OpsRF A r) (h : NoDefLive bl o) :
    NoDefLive (HoonMap.put bl o (pre A b)) o :=
  noDefLive_prep (prep_put hb) (fun k e => if_neg e) (by simpa using hA) h

/-- **`+add-ops` at `o` keeps `NoDefLive` at `o`** when its ops read nothing before they define it. -/
theorem noDefLive_addOps {g g' : Comp.Gen Map} {o : Nat} {A : List Pole} {u : Unit}
    (h : addOps o A g = some (u, g')) (hA : ∀ r, ¬ OpsRF A r) (hN : NoDefLive g.blocks o) :
    NoDefLive g'.blocks o := by
  cases hd : g.drop
  · obtain ⟨b, hb, rfl⟩ := addOps_spec h hd
    exact noDefLive_prep_at hb hA hN
  · unfold addOps at h
    rw [if_pos hd] at h
    cases h
    exact hN

/-- Ops that read nothing read nothing first. -/
theorem not_opsRF_of_reads : ∀ (A : List Pole), (∀ op ∈ A, aliasReads op = []) → ∀ r, ¬ OpsRF A r
  | [], _, _ => id
  | op :: A, h, r => by
    simp only [OpsRF, h op List.mem_cons_self, List.not_mem_nil, false_or, not_and]
    exact fun _ => not_opsRF_of_reads A (fun q hq => h q (List.mem_cons_of_mem _ hq)) r

/-- The baked immediates of the finish read nothing. -/
theorem imms_reads (l : List (Nat × Noun)) : ∀ op ∈ (l.map fun (r, v) => Pole.imm v r), aliasReads op = [] :=
  fun op hop => by
    obtain ⟨⟨r, v⟩, -, rfl⟩ := List.mem_map.mp hop
    simp [aliasReads, aliasDst, Opt.poleRegs]

/-- **`+need-ord-alloc-regs` keeps the blocks.** -/
theorem needOrdAllocRegs_blocks {ord : NeedOrd} {g g' : Comp.Gen Map} {ned : Need}
    (h : (needOrdAllocRegs ord : CM Map Need) g = some (ned, g')) : g'.blocks = g.blocks := by
  obtain ⟨⟨k, rfl⟩, -⟩ := needOrdAllocRegs_spec ord g g' ned h
  rfl

/-! ## The kills of the finish -/

section Fin

variable {S : Type} [HoonSet S] [HoonMapKeys Map] [MapKeys Map]

/-- **`+add-ops` at `o` of ops that read nothing keeps `NoDefLive` at `o` in the blocks read modulo
`unproxy`** (`+add-ops` keeps `cond`). -/
theorem noDefLive_unpM_addOps {g g' : Comp.Gen Map} {o : Nat} {A : List Pole} {u : Unit}
    (h : addOps o A g = some (u, g')) (hA : ∀ op ∈ A, aliasReads op = [])
    (hN : NoDefLive (unpM g) o) : NoDefLive (unpM g') o := by
  cases hd : g.drop
  · obtain ⟨b, hb, rfl⟩ := addOps_spec h hd
    have hP := prep_mapVals (prep_put (A := A) hb) (unproxy g.cond)
    refine noDefLive_prep hP (fun k e => by simp [e]) (fun y hy => ?_) hN
    simp only [if_true] at hy
    obtain ⟨x, -, hx⟩ := opsRF_ren_back _ hy
    exact not_opsRF_of_reads A hA x hx
  · unfold addOps at h
    rw [if_pos hd] at h
    cases h
    exact hN

/-- **The soft kills**: the head of each soft call first defines the registers of its req needs
(`+soft-emit` puts its moves there; the relation form of `softV`, `DownParVFin.lean`, the virtual
parameters of `DPV`). -/
def SoftK (sf : Map SoftCall) (x r : Nat) : Prop :=
  ∃ k c, HoonMap.get sf k = some c ∧ c.head = x ∧ ∃ p ∈ c.req, r ∈ flattenNeed p.2

/-! ## The liveness frame of a soft step (the `FB` pattern) -/

/-- **The liveness frame**: with any outer kills `K` and each state's soft kills, in the blocks read
modulo `unproxy`, a register live at a label after the step was live there before. -/
def LFrame (s s' : GenSf Map) : Prop :=
  ∀ (K : Nat → Nat → Prop) k r, LiveK (unpM s'.g) (fun x y => K x y ∨ SoftK s'.soft x y) k r →
    LiveK (unpM s.g) (fun x y => K x y ∨ SoftK s.soft x y) k r

theorem LFrame.refl (s : GenSf Map) : LFrame s s := fun _ _ _ h => h

theorem LFrame.trans {s0 s1 s2 : GenSf Map} (a : LFrame s0 s1) (b : LFrame s1 s2) : LFrame s0 s2 :=
  fun K k r h => a K k r (b K k r h)

/-- Same blocks and `cond`, soft kills that only grow: the frame. -/
theorem LFrame.of_grow {s s' : GenSf Map} (hb : s'.g.blocks = s.g.blocks) (hc : s'.g.cond = s.g.cond)
    (hk : ∀ x y, SoftK s.soft x y → SoftK s'.soft x y) : LFrame s s' := fun K k r h => by
  have e : unpM s'.g = unpM s.g := by simp only [unpM, hb, hc]
  rw [e] at h
  exact LiveK.mono (fun x y hxy => hxy.elim Or.inl fun h' => Or.inr (hk x y h')) h

/-- **Every run of `m` has the liveness frame.** -/
def LF {α : Type} (m : CMS Map α) : Prop := ∀ s x s', m s = some (x, s') → LFrame s s'

theorem LF.pure' {α : Type} (a : α) : LF (pure a : CMS Map α) := fun s x s' e => by
  cases e; exact LFrame.refl s

theorem LF.bind' {α β : Type} {m : CMS Map α} {f : α → CMS Map β} (hm : LF m) (hf : ∀ a, LF (f a)) :
    LF (m >>= f) := fun s x s' h => by
  simp only [bind, StateT.bind] at h
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact (hm s a s1 h1).trans (hf a s1 x s' h2)

/-- **`+soft-ask` has the frame**: it adds a req need at an entry, so its head's kills grow. -/
theorem lf_softAsk (o src : Nat) (ned : Need) : LF (softAsk o src ned : CMS Map Unit) := fun s x s' h => by
  unfold softAsk at h
  by_cases hd : s.g.drop = true
  · rw [if_pos hd] at h; cases h; exact LFrame.refl s
  rw [if_neg hd] at h
  obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  refine LFrame.of_grow rfl rfl fun x y hy => ?_
  obtain ⟨k, c0, hk, hh, p, hp, hm⟩ := hy
  show SoftK (HoonMap.put s.soft o { c with req := (src, ned) :: c.req }) x y
  by_cases e : k = o
  · subst e
    rw [hc] at hk; cases hk
    exact ⟨k, { c with req := (src, ned) :: c.req }, by simp [HoonMap.get_put], hh, p, List.mem_cons_of_mem _ hp, hm⟩
  · exact ⟨k, c0, by simp [HoonMap.get_put, e]; exact hk, hh, p, hp, hm⟩

/-- **A step of `Gen` that keeps the blocks and `cond` has the frame** (`liftS`: the soft map kept). -/
theorem lf_liftS {α : Type} {m : CM Map α}
    (h : ∀ g x g', m g = some (x, g') → g'.blocks = g.blocks ∧ g'.cond = g.cond) : LF (liftS m) :=
  fun s x s' e => by
    obtain ⟨⟨y, g'⟩, h1, e'⟩ := Option.map_eq_some_iff.mp e
    cases e'
    obtain ⟨hb, hc⟩ := h s.g y g' h1
    exact LFrame.of_grow hb hc fun _ _ h => h

/-- **The kills at a run's answer**: each entry of its tree (the root at its target) first defines
its sure need (`lazK`), each soft call's head its req needs (`SoftK`). -/
def RunK (nex : NextL S) (sf : Map SoftCall) (x r : Nat) : Prop :=
  lazK nex.th.there nex.laz x r ∨ SoftK sf x r

/-- **An orphan** of the state `s` at the answer `nex`: a register below `re` with no definition
(in the blocks read modulo `unproxy`) and no kill (of no node of the answer's tree, of no req need).
Code made later defines fresh registers and registers of needs only, so an orphan stays undefined.
Orphans exist: in two `%mean` compiles of the corpus a join's branch passes a register that nothing
defines, reached statically only through a second test of a register whose first test already
chose the other branch (`checks/Ska/DefFirstRunCheck.lean`). -/
def Orphan (s : GenSf Map) (nex : NextL S) (r : Nat) : Prop :=
  r < s.g.re ∧ ¬ Defd (unpM s.g) r ∧ ∀ x, ¬ RunK nex s.soft x r

/-- **The run's end (the run's own induction, OPEN; EXECUTED)**: after the top run, every register
live at its entry, each entry of its tree defining its sure need first and each soft head its req
needs (`RunK`), in the blocks read modulo `unproxy`, is an orphan.  At every sub-run its relational
form holds (`checks/Ska/DefFirstRunCheck.lean`, (LCO)). -/
def DFRunEnd (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ (nex : NextL S) (g1 : GenSf Map),
    runLCS2 env snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen gen0) = some (nex, g1) →
    ∀ r, LiveK (unpM g1.g) (RunK nex g1.soft) nex.th.there r → Orphan g1 nex r

/-- **The stage facts of the finish** (OPEN; each EXECUTED at the 501 registered compiles,
`checks/Ska/DefFirstRunCheck.lean`), along the states of `finishLFCS2` (`e` the run's entry, `nedF`
the input need), on the blocks read modulo `unproxy`:
* `coerce`: from the run's end, after `+coerce-lazy` every register live at `e` with the soft kills
  is undefined and no req register (the tree's needs became ops in front of their entries, or req
  needs of a soft call at its head);
* `softDone`: from that, after `+soft-done` no defined register is live at `e`;
* `straight`: `+to-straight` (`finPes`) carries `NoDefLive` at `e` to `DefFirst`. -/
structure DFStages (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tapS : Map SoftCall → List (Nat × SoftCall))
    (nm : Nomm) (ord : NeedOrd) (less : Cape) (bake : Need → Need × List (Nat × Noun))
    (pes : Option (Bell × NeedOrd)) : Prop where
  coerce : ∀ (nex : NextL S) (g1 : GenSf Map) nedF g2 u g3,
    runLCS2 env snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2) →
    coerceLazyLS nedF less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    (∀ r, LiveK (unpM g1.g) (RunK nex g1.soft) nex.th.there r → Orphan g1 nex r) →
    ∀ r, LiveK (unpM g3.g) (SoftK g3.soft) nex.th.there r → ¬ Defd (unpM g3.g) r ∧ ∀ x, ¬ SoftK g3.soft x r
  softDone : ∀ (nex : NextL S) (g1 : GenSf Map) nedF g2 u g3 g3',
    runLCS2 env snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2) →
    coerceLazyLS nedF less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    softDone softEmit tapS g3 = some g3' →
    (∀ r, LiveK (unpM g3.g) (SoftK g3.soft) nex.th.there r → ¬ Defd (unpM g3.g) r ∧ ∀ x, ¬ SoftK g3.soft x r) →
    NoDefLive (unpM g3') nex.th.there
  straight : ∀ (nex : NextL S) (g4 : Comp.Gen Map) nedF (c : Straight Map),
    NoDefLive (unpM g4) nex.th.there →
    finPes env.ring pes (bake nedF).1 nex.th.there g4 = some c → DefFirst c.blocks

/-- **`DefFirst` of the n-ary soft straight from the run's end and the stage facts**: the run,
`+coerce-lazy`, `+soft-done`, the baked immediates (`noDefLive_unpM_addOps`), `+to-straight`. -/
theorem defFirst_finishLFCS2_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)} {c : Straight Map}
    (hR : DFRunEnd (S := S) (Map := Map) env snd nm) (H : DFStages (S := S) env snd tapS nm ord less bake pes)
    (h : finishLFCS2 (S := S) env snd tapS nm ord less bake pes = some c) : DefFirst c.blocks := by
  unfold finishLFCS2 at h
  obtain ⟨⟨nex, g1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at h; cases h
  rw [if_neg ha] at h
  obtain ⟨⟨nedF, g2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u, g3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g3', h4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u', g4⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
  have C := H.coerce nex g1 nedF g2 u g3 h1 h2 h3 (hR nex g1 h1)
  have D := H.softDone nex g1 nedF g2 u g3 g3' h1 h2 h3 h4 C
  exact H.straight nex g4 nedF c (noDefLive_unpM_addOps h5 (imms_reads _) D) h

end Fin

#check @noDefLive_prep_at
#check @noDefLive_addOps
#check @imms_reads
#check @noDefLive_prep
#check @noDefLive_unpM_addOps
#check @DFRunEnd
#check @LFrame.of_grow
#check @LF.bind'
#check @lf_softAsk
#check @lf_liftS
#check @DFStages
#check @needOrdAllocRegs_blocks
#check @defFirst_of_noDefLive
#check @defFirst_finishLFCS2_of

end Raw
end SkaModel
end Formalization
