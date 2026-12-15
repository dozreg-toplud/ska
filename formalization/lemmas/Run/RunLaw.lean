import lemmas.Run.RunReq

/-! # (RUN) in the form the induction over `+run` needs, for goals without a need (track RN1, 2026-12-10)

`lawRUN` of `lemmas/Run/LawRun.lean` is false as stated (report of track RN1, section 4: a state that drops its
blocks, a state with a jump to a label not yet made, a goal whose target is no block, two riders that name one
register, a rider under `%done` whose noun lacks a part).  Here is the statement with the premises that those
five witnesses lack, and with what a call of `$` must hand back for the next call to be used: `RunLaw`.  The
equation is `eqRUN` of `lemmas/Run/LawRun.lean`, unchanged.

* `NeedsOK`, `WOld`: the third clause of `stateOK` and `World.old` of `lemmas/Run/Run.lean`, as Props.
  (`StOK` of `RunHop.lean` holds the first two clauses of `stateOK`.)
* `Flat`: the goal is `%done` or `%pick`.  `GoalOK`: the targets of a `%pick` are blocks without parameters,
  jumped to without arguments (every `%pick` of the Hoon is made so: lines 4108, 4114, 4279).
* `Post`: what a call of `$` toward a goal without a need hands back.  `then.nex` is a new block or, for `[%1 0]`
  and `[%1 1]` under `%pick` (line 3933), a target of the goal (`PickT`).  The need handed back names no register
  twice and no proxy; a new proxy is a new register with a tag that ends in the region of the call (`+proxy`,
  line 5124, takes the tag of a lazy block, and every lazy block that a call makes is in its region).
* `RunEq`: (RUN) at one call, for a final state with no soft call open, riders apart in registers
  (`RidersApart` of `RunReq.lean`) and, under `%done`, riders whose nouns have their parts (`DoneRiders`).
* `Prox`, `StatOK`, `Undef`, `StatPre`: the static part of a well formed state.  No register that a block
  defines or passes is a proxy and no `def` of a proxy is a proxy; every id in a tag is below `id-gen` and every
  tagged label below `bo-gen`; the ids of the region of the call are below `id-gen`; no block defines a register
  of the goal's need.  Executed on the corpus at every call of `$` (report, section 4.15).  The path of `+fork` of
  `[%6 p q r]` needs them (`RunSixFork.lean`), so the law assumes them at every call.
* `RunLawG`: `Post` and `RunEq` at every call of a run on a nomm toward a goal without a need.  `RunLaw`: at
  `mono` `|` (`runLCS2`).  `RunLawH`: at `mono` `&` (`runLCHR`).
* `Run_hop`, `Run_frame`: `runFrom_hop` and `runFrom_frame` of `RunBase.lean` for `Run`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- The needs `ls` are in the state: their registers are below `re-gen`, their lazy blocks exist. -/
def NeedsOK (s : GenSf TM) (ls : List (Lazy LS)) : Prop :=
  ∀ l ∈ ls, (∀ r ∈ lazyRegs l, r < s.g.re) ∧ ∀ q ∈ entries (A 0) l whole, (HoonMap.get (unpM s.g) q.o).isSome = true

/-- `World.old`: the store gives values only below `re-gen`, and every request of another frame is at a block
below `bo-gen`, on registers below `re-gen` that no need of `ls` names. -/
structure WOld (w : World σ) (s : GenSf TM) (ls : List (Lazy LS)) : Prop where
  store : ∀ k x, HoonMap.get w.store k = some x → k < s.g.re
  frames : ∀ q ∈ w.frames, q.o < s.g.bo ∧ ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re ∧ ∀ l ∈ ls, r ∉ lazyRegs l

/-- A goal without a need: `%done` or `%pick`. -/
def Flat : CGoalL LS → Prop
  | CGoalL.next _ _ => False
  | _ => True

/-- The targets of a `%pick` are blocks without parameters, jumped to without arguments. -/
def GoalOK (s : GenSf TM) : CGoalL LS → Prop
  | CGoalL.pick z o => z.args = [] ∧ o.args = [] ∧
      (∃ b, HoonMap.get (unpM s.g) z.there = some b ∧ b.par = []) ∧
      (∃ b, HoonMap.get (unpM s.g) o.there = some b ∧ b.par = [])
  | _ => True

/-- `t` is a target of the goal `%pick`. -/
def PickT : CGoalL LS → Nat → Prop
  | CGoalL.pick z o, t => t = z.there ∨ t = o.there
  | _, _ => False

/-- What a call of `$` toward a goal without a need hands back, from the state `sa` to `sb` with `nex`. -/
structure Post (sa sb : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS) : Prop where
  /-- the state is well formed -/
  ok : StOK sb
  bo_le : sa.g.bo ≤ sb.g.bo
  re_le : sa.g.re ≤ sb.g.re
  /-- frame: the open code below the old `bo-gen` is the same -/
  frame : ∀ o, o < sa.g.bo → HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o
  /-- `then.nex` is a block without parameters, jumped to without arguments: a new block, or a target of the
  goal `%pick` (`[%1 0]` and `[%1 1]` hand back `z.goal` and `o.goal`, line 3933) -/
  th_args : nex.th.args = []
  th_new : sa.g.bo ≤ nex.th.there ∨ PickT goal nex.th.there
  th_blk : ∃ b, HoonMap.get (unpM sb.g) nex.th.there = some b ∧ b.par = []
  /-- the entries of the need handed back are at new blocks, which exist -/
  ent : ∀ q ∈ entries (A 0) nex.laz whole, sa.g.bo ≤ q.o ∧ (HoonMap.get (unpM sb.g) q.o).isSome = true
  /-- the registers of the need handed back are new -/
  regs : ∀ r ∈ lazyRegs nex.laz, sa.g.re ≤ r ∧ r < sb.g.re
  /-- none of them is named twice, none is a proxy -/
  nodup : (lazyRegs nex.laz).Nodup
  ncond : ∀ r ∈ lazyRegs nex.laz, HoonMap.get sb.g.cond r = none
  /-- a proxy of the state after is one of the state before, or a new register whose tag ends in the region of
  the call -/
  cond : ∀ k e, HoonMap.get sb.g.cond k = some e →
    HoonMap.get sa.g.cond k = some e ∨ (sa.g.re ≤ k ∧ region <:+ e.2)
  /-- the tag of an old block stays; the block of every entry of the need handed back has a tag that ends in the
  region of the call -/
  tags : ∀ o t, o < sa.g.bo → HoonMap.get sa.g.tags o = some t → HoonMap.get sb.g.tags o = some t
  ent_tag : ∀ q ∈ entries (A 0) nex.laz whole, ∃ t, HoonMap.get sb.g.tags q.o = some t ∧ region <:+ t
  /-- the `%lax` parts of the need handed back hold no pair -/
  lax : laxOK nex.laz = true

/-- Under the goal `%done` nothing is left to ride: the noun of every rider has the parts that its sure part
names.  (`K` of a `%done` goal does not fetch the riders, so a rider that lacks a part would crash on the left
of (RUN) only.) -/
def DoneRiders (goal : CGoalL LS) (rs : List Rider) : Prop :=
  goal = CGoalL.done → ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true

/-- **(RUN) at one call of `$`**, from `sa` to `sb` with `nex`: `eqRUN` up to the content of mean frames (as
`lawRUN` has it), for a world old for `sa`, riders that are in `sa`, a goal whose targets are blocks, and the
premises of `lawRUN`. -/
def RunEq (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (goal : CGoalL LS) (sa sb : GenSf TM)
    (nex : NextL LS) : Prop :=
  ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
    WOld w sa (rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart rs → DoneRiders goal rs →
    OracleOK w.O code env.need → Fits code nm subj → (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
    (nommF libT (A 0) code fuel w.trace subj nm).isSome = true →
    ∃ f', (eqRUN w code fuel sa sb nm goal nex subj f f' rs).blur.holds

/-! ## The static part of a well formed state

(RUN) on the path of `+fork` of `[%6 p q r]` reads the shape of the code that the calls of `q` and `r` leave
(`Struct` of `RunStruct.lean`), so the law of `$` assumes the static clauses too: `StatPre`. -/

/-- No parameter, no destination of an op and no argument of a jump of a block is a key of `cond`. -/
def Prox (g : Gen TM) : Prop :=
  ∀ x b, HoonMap.get g.blocks x = some b →
    ∀ r ∈ Opt.blockDefs b ++ (Opt.getJmps b.fin).flatMap Opt.jmpRegs, HoonMap.get g.cond r = none

/-- **What the static clauses assume of a state and keep.**  `Prox`; no `def` of a proxy is a proxy (a read
through the proxies is one step); every label with a tag is below `bo-gen`; every id in the tag of a block or of
a proxy is below `id-gen`. -/
structure StatOK (g : Gen TM) : Prop where
  prox : Prox g
  prox2 : ∀ k e, HoonMap.get g.cond k = some e → HoonMap.get g.cond e.1 = none
  taglab : ∀ o t, HoonMap.get g.tags o = some t → o < g.bo
  tagb : ∀ o t, HoonMap.get g.tags o = some t → ∀ i ∈ t, i < g.id
  tagc : ∀ k e, HoonMap.get g.cond k = some e → ∀ i ∈ e.2, i < g.id

/-- No block defines the register `d`. -/
def Undef (g : Gen TM) (d : Nat) : Prop := ∀ x b, HoonMap.get g.blocks x = some b → d ∉ Opt.blockDefs b

/-- A register of a need of `ls`. -/
def RegOf (ls : List (Lazy LS)) (r : Nat) : Prop := ∃ l ∈ ls, r ∈ lazyRegs l

/-- No place of the need holds a `%pair` of two `%none`s (`+cons-need` never makes one). -/
def NoPNN : Need → Prop
  | Need.pair p q => ¬(p = Need.none ∧ q = Need.none) ∧ NoPNN p ∧ NoPNN q
  | Need.both _ h t => NoPNN h ∧ NoPNN t
  | _ => True

/-- No entry of the need holds a `%pair` of two `%none`s. -/
def NormE (l : Lazy LS) : Prop := ∀ q ∈ entries (A 0) l whole, NoPNN q.sur.ned

/-- No request of the need holds a `%pair` of two `%none`s: the sure part and every entry. -/
def NormA (l : Lazy LS) : Prop := NoPNN l.sure.ned ∧ NormE l

/-- (TAG): no two entries of the need are at the same block. -/
def KeysOK (l : Lazy LS) : Prop := ((entries (A 0) l whole).map (·.o)).Nodup

/-- What a call of `$` in the region `region` may assume of the static part of the state and of the goal's need:
`StatOK`, the ids of the region are below `id-gen`, and no block defines a register of the goal's need; no request
of the need holds a `%pair` of two `%none`s, no two entries of the need are at one block ((TAG) of design Q), the
block of every entry has a tag, and no `%lax` part of the need holds a pair (`laxOK` of `Run.lean`). -/
structure StatPre (s : GenSf TM) (goal : CGoalL LS) (region : List Nat) : Prop where
  st : StatOK s.g
  rid : ∀ i ∈ region, i < s.g.id
  undef : ∀ d, RegOf (goalNeeds goal) d → Undef s.g d
  norm : ∀ l ∈ goalNeeds goal, NormA l
  keys : ∀ l ∈ goalNeeds goal, KeysOK l
  etag : ∀ l ∈ goalNeeds goal, ∀ q ∈ entries (A 0) l whole, (HoonMap.get s.g.tags q.o).isSome = true
  lax : ∀ l ∈ goalNeeds goal, laxOK l = true

theorem keysOK_ofSure (s : Sure LS) : KeysOK (ofSure s) := List.nodup_nil

/-- `StatPre` toward a goal without a need. -/
theorem StatPre.of_flat {s : GenSf TM} {goal : CGoalL LS} {region : List Nat} (hN : goalNeeds goal = [])
    (st : StatOK s.g) (rid : ∀ i ∈ region, i < s.g.id) : StatPre s goal region :=
  ⟨st, rid, fun d ⟨l, hl, _⟩ => (by rw [hN] at hl; cases hl), fun l hl => (by rw [hN] at hl; cases hl),
    fun l hl => (by rw [hN] at hl; cases hl), fun l hl => (by rw [hN] at hl; cases hl),
    fun l hl => (by rw [hN] at hl; cases hl)⟩

/-- `StatPre` toward a goal whose need has a sure part only. -/
theorem StatPre.of_sure {s : GenSf TM} {sur : Sure LS} {th : Jmp} {region : List Nat} (st : StatOK s.g)
    (rid : ∀ i ∈ region, i < s.g.id) (undef : ∀ d, RegOf [ofSure sur] d → Undef s.g d) (hn : NoPNN sur.ned)
    (hx : laxIn false sur.ned = true) :
    StatPre s (CGoalL.next (ofSure sur) th) region :=
  ⟨st, rid, undef, fun l hl => (by rw [List.mem_singleton.1 hl]; exact ⟨hn, fun q hq => by cases hq⟩),
    fun l hl => (by rw [List.mem_singleton.1 hl]; exact keysOK_ofSure _),
    fun l hl q hq => (by rw [List.mem_singleton.1 hl] at hq; cases hq),
    fun l hl => (by rw [List.mem_singleton.1 hl]; simpa [laxOK, ofSure] using hx)⟩

/-- (RUN) for the nomm `nm` compiled by `run`, toward every goal without a need.  A call closes no soft call.
When none is open in the final state, from every well-formed state (`StOK`, `GoalOK`, `StatPre`): `Post` and
`RunEq`. -/
def RunLawG (run : CGoalL LS → List Nat → CMS TM (NextL LS)) (env : CallEnv) (code : Bell → Option Nomm)
    (nm : Nomm) : Prop :=
  ∀ (goal : CGoalL LS) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    run goal region sa = some (nex, sb) → Flat goal →
    (softFree sb = true → softFree sa = true) ∧
    (softFree sb = true → StOK sa → GoalOK sa goal → StatPre sa goal region →
      Post sa sb goal region nex ∧ RunEq env code nm goal sa sb nex)

/-- **(RUN) for a nomm, toward every goal without a need, from every well-formed state**, `mono` `|`
(`runLCS2`). -/
def RunLaw (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (nm : Nomm) : Prop :=
  RunLawG (runLCS2 env snd sup nm) env code nm

/-- The model of `$` at `mono` `&`, as `runModel` of `LawRun.lean` has it: `runLCHR` on the code, `soft.gen`
kept. -/
def runH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm) :
    CGoalL LS → List Nat → CMS TM (NextL LS) :=
  fun goal region => liftS (runLCHR env snd true sup nm goal region)

/-- The same at `mono` `&` (`runLCHR`). -/
def RunLawH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (nm : Nomm) : Prop :=
  RunLawG (runH env snd sup nm) env code nm

/-! ## `Run` across a hop and across a frame -/

/-- A block of the open code: its label and its targets are below `bo-gen`, and its targets are below it in the
rank. -/
theorem unpM_targets {s : GenSf TM} (h : StOK s) (rank : Nat → Nat)
    (hrank : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o)
    {o : Nat} {b : Blob} (hb : HoonMap.get (unpM s.g) o = some b) :
    o < s.g.bo ∧ ∀ t ∈ finTargets b.fin, t < s.g.bo ∧ rank t < rank o := by
  rw [get_unpM] at hb
  cases hg : HoonMap.get s.g.blocks o with
  | none => rw [hg] at hb; cases hb
  | some b0 =>
    rw [hg] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    rw [← hb]
    simp only [renBlob, finTargets_renFin]
    exact ⟨(h.lab o b0 hg).1, fun t ht => ⟨(h.lab o b0 hg).2 t ht, hrank o b0 hg t ht⟩⟩

theorem isSome_unpM (g : Comp.Gen TM) (o : Nat) :
    (HoonMap.get (unpM g) o).isSome = (HoonMap.get g.blocks o).isSome := by
  rw [get_unpM]; cases HoonMap.get g.blocks o <;> rfl

/-- **`Run` across a block that only jumps.**  The state `s'` has at `o` a block without parameters and ops whose
terminator, on the store that the requests at `o` leave, jumps to the block `t` of `s` (a block without
parameters) and changes nothing, and the open code of `s` below `bo-gen` of `s`.  The run of `s'` from `o` is the
run of `s` from `t` when the requests at `o` and then at `t` on the one side do to the store what the requests at
`t` do on the other, and the requests at every other block of `s` do the same on both sides. -/
theorem Run_via {s s' : GenSf TM} (hsf : softFree s = true) (hsf' : softFree s' = true) (hl' : NoLabel s')
    (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (o t : Nat) (fin : Termin) (b : Blob) (ho : HoonMap.get (unpM s'.g) o = some ⟨[], [], fin⟩)
    (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = [])
    (w w' : World σ) (hO : w'.O = w.O) (hst : w'.st = w.st) (htr : w'.trace = w.trace) (rq rq' : List Req)
    (hfin : ∀ m2, fills w'.store ((rq' ++ w'.frames).filter (·.o == o)) = some m2 →
      finStep w.O (A 0) fin w.st m2 w.trace = some (.inr (w.st, m2, w.trace, ⟨[], t⟩)))
    (hT : fills w'.store ((rq' ++ w'.frames).filter (·.o == o) ++ (rq' ++ w'.frames).filter (·.o == t)) =
      fills w.store ((rq ++ w.frames).filter (·.o == t)))
    (hrq : ∀ x, x < s.g.bo → x ≠ t → ∀ m, fills m ((rq' ++ w'.frames).filter (·.o == x)) =
      fills m ((rq ++ w.frames).filter (·.o == x))) :
    Run w' s' ⟨[], o⟩ rq' = Run w s ⟨[], t⟩ rq := by
  obtain ⟨rank, hrank⟩ := hok.acyc
  have ht := unpM_targets hok rank hrank hb
  rw [Run_softFree _ _ _ _ hsf' hl', Run_softFree _ _ _ _ hsf (hok.noLabel hsf), hO, hst, htr]
  congr 1
  exact runFrom_via (fun x => x < s.g.bo ∧ rank x < rank t)
    (fun x hx => hfr x hx.1)
    (fun x hx m => hrq x hx.1 (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2) m)
    (fun x b' hx hb' y hy => by
      have := (unpM_targets hok rank hrank hb').2 y hy
      exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩)
    o t fin b ho hb (by rw [hfr t ht.1]; exact hb) hpar (fun y hy => ht.2 y hy) w.st w.store w'.store w.trace hfin hT

/-- **`Run` across a hop.**  The state `s'` has at `o` an empty hop to the block `t` of `s` (a block without
parameters) and the open code of `s` below `bo-gen` of `s`.  The run of `s'` from `o` is the run of `s` from `t`
when the requests at `o` and then at `t` on the one side do to the store what the requests at `t` do on the
other, and the requests at every other block of `s` do the same on both sides. -/
theorem Run_hop {s s' : GenSf TM} (hsf : softFree s = true) (hsf' : softFree s' = true) (hl' : NoLabel s')
    (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (o t : Nat) (b : Blob) (ho : HoonMap.get (unpM s'.g) o = some ⟨[], [], Termin.hop ⟨[], t⟩⟩)
    (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = [])
    (w w' : World σ) (hO : w'.O = w.O) (hst : w'.st = w.st) (htr : w'.trace = w.trace) (rq rq' : List Req)
    (hT : fills w'.store ((rq' ++ w'.frames).filter (·.o == o) ++ (rq' ++ w'.frames).filter (·.o == t)) =
      fills w.store ((rq ++ w.frames).filter (·.o == t)))
    (hrq : ∀ x, x < s.g.bo → x ≠ t → ∀ m, fills m ((rq' ++ w'.frames).filter (·.o == x)) =
      fills m ((rq ++ w.frames).filter (·.o == x))) :
    Run w' s' ⟨[], o⟩ rq' = Run w s ⟨[], t⟩ rq :=
  Run_via hsf hsf' hl' hok hfr o t _ b ho hb hpar w w' hO hst htr rq rq' (fun _ _ => rfl) hT hrq

/-- **`Run` across a frame.**  The state `s'` has the open code of `s` below `bo-gen` of `s`; the run from a
block of `s` is the same in both, when the requests at every block of `s` do the same on both sides. -/
theorem Run_frame {s s' : GenSf TM} (hsf : softFree s = true) (hsf' : softFree s' = true) (hl' : NoLabel s')
    (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (w w' : World σ) (hO : w'.O = w.O) (hst : w'.st = w.st) (htr : w'.trace = w.trace)
    (hsto : w'.store = w.store) (rq rq' : List Req)
    (hrq : ∀ x, x < s.g.bo → ∀ m, fills m ((rq' ++ w'.frames).filter (·.o == x)) =
      fills m ((rq ++ w.frames).filter (·.o == x)))
    (t : Jmp) (ht : t.there < s.g.bo) : Run w' s' t rq' = Run w s t rq := by
  rw [Run_softFree _ _ _ _ hsf' hl', Run_softFree _ _ _ _ hsf (hok.noLabel hsf), hO, hst, htr, hsto]
  congr 1
  exact runFrom_frame (fun x => x < s.g.bo) hfr hrq (fun x b hx hb => unpM_closed hok x b hx hb) _ _ _ _ ht

end Formalization.SkaModel.RunSpec
