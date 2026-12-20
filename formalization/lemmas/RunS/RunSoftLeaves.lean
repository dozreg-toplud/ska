import lemmas.RunS.RunSoftPre
import lemmas.RunS.RunSoftRecord

/-! # What `+run` toward `%done` leaves for the soft calls: the statics that need no new clause

(Track RN1, thirtieth run, Fable 5.2, 2026-12-20.)

`+run` toward `%done` from `s0` hands back `nex` and the state `s1`.  The closure `closesP` (the law in the class
of the round, `Ents (PieceE env.need)`) gives `Post s0 s1 %done region nex` and the class of `nex.laz`.  Read
off here, with no clause added to `StOK`, `Post` or `PostN0`:

* `run_entNoLax` (THE `%lax` ROW): the need of an entry of `nex.laz` at a soft label holds no `%lax`.  It is
  (PIECE) (a) of the class: the entry of a soft call is born in `+soft-bond` with the callee's need, which holds
  no `%lax` (`EnvOK.nolax`: `+lax-out` at the end of `+shape-collapse`); `+soft-from`, `+soft-split` and
  `+soft-into` hand on parts of it (`EntClass.relab`); `+lerf`, the one maker of `%lax`, puts it in the SURE
  need at a new block and retires the soft labels it meets; `+copy-lazy` crashes on a soft label that both
  needs hold.  Executed: harness H53, row `sEntNoLax`.
* `run_thNoLab`: `then.nex` is no soft label (it is a block).  Row `sThNoLab`.
* `run_noJmp0` (R1 of the finish track's `RunLeaves`): the label 0 is no jump target of `s1` when it is none
  of `s0` and is below `bo-gen` there ((JUMPS) of `Post` toward `%done` excuses no target).  Row `sNoJmp0`.
* `run_noJmpTh` (R2): `then.nex` is no jump target of `s1`.  This one is a NEW clause of the law, (TH-NOJMP)
  (`Post.th_nojmp`, `PostN.th_nojmp`, added in this run through the whole tower): a call makes no jump to the
  block that it hands back as `then.nex`.  Rows `sThNoJmpNew`, `sThNoJmpOld`.  `run_jumpLeaves`: R1 and R2 as
  one theorem from the run.
* `PendP`, `PreSt`: the invariant `PreOK` of the brief (that name is taken by `RunLaw.lean`), STATED. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- **What the law of `+run` toward `%done` gives** at every nomm of `Cls`, `mono` `|`: `Post` and the class of
the round of the need handed back. -/
theorem run_done_post (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) :
    Post s0 s1 CGoalL.done region nex ∧ Ents (PieceE env.need) s1 nex.laz := by
  have h' : runLCS2 env snd none nm CGoalL.done region s0 = some (nex, s1) := by
    simpa [runModel] using h
  have H := (closesP env snd code hc hen hsr hcl).flat CGoalL.done region s0 s1 nex h' trivial trivial hok
    trivial hpre
  exact ⟨H.2.1, H.2.2.2⟩

/-- **THE `%lax` ROW**: in the state that `+run` toward `%done` hands back, the need of an entry of `nex.laz`
at a soft label holds no `%lax`. -/
theorem run_entNoLax (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) :
    ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s1.sofp e.o = some p → noLax e.sure.ned = true := by
  obtain ⟨hP, hE⟩ := run_done_post env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre
  intro e he p hp
  have hq : (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) nex.laz whole := List.mem_map.2 ⟨e, he, rfl⟩
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 (hP.ok.sofp e.o p hp)
  exact ((hE _ hq).1 p hp c hc').1

/-- In the state that `+run` toward `%done` hands back, `then.nex` is no soft label. -/
theorem run_thNoLab {s0 s1 : GenSf TM} {region : List Nat} {nex : NextL LS}
    (hP : Post s0 s1 CGoalL.done region nex) : HoonMap.get s1.sofp nex.th.there = none := by
  cases hl : HoonMap.get s1.sofp nex.th.there with
  | none => rfl
  | some p =>
    obtain ⟨b, hb, _⟩ := hP.th_blk
    rw [get_unpM, (hP.ok.soft.lab _ p hl).2] at hb
    cases hb

/-- **R1**: the label 0 is no jump target of the state that `+run` toward `%done` hands back, when it is none
of the state before and is below `bo-gen` there (at the entry of a function body: `gen0` has `bo-gen` 1 and no
block). -/
theorem run_noJmp0 {s0 s1 : GenSf TM} {region : List Nat} {nex : NextL LS}
    (hP : Post s0 s1 CGoalL.done region nex) (hb : 0 < s0.g.bo) (h0 : NoJmp s0 0) : NoJmp s1 0 :=
  hP.jumps 0 hb (fun h => h) h0

/-- `Before` does not read the soft labels. -/
theorem Before.noLab {s : GenSf TM} {sp : TM SoftPart} {o t x : Nat} (h : Before s o t x) :
    Before ⟨s.g, s.soft, sp⟩ o t x := by
  induction h with
  | refl => exact Before.refl
  | jmp hx hb hj _ ih => exact Before.jmp hx hb hj ih
  | soft hx hc hk _ ih => exact Before.soft hx hc hk ih

theorem Before.ofNoLab {s : GenSf TM} {sp : TM SoftPart} {o t x : Nat} (h : Before ⟨s.g, s.soft, sp⟩ o t x) :
    Before s o t x := h.noLab (s := ⟨s.g, s.soft, sp⟩) (sp := s.sofp)

/-- `StartOK` at the jump without arguments to the same label, with any soft labels (the form the finish
track's `fin_of_pre` takes: `sp` empty). -/
theorem StartOK.jmp0 {s : GenSf TM} {o : Nat} {e : SoftCall} {j : Jmp} (h : StartOK s o e j)
    (sp : TM SoftPart) : StartOK ⟨s.g, s.soft, sp⟩ o e (jmp0 j.there) :=
  ⟨h.bond, h.last, fun r hr => by simp [Comp.jmp0] at hr, fun hk epil body ha =>
    ⟨fun hB => (h.dom hk epil body ha).1 hB.ofNoLab, (h.dom hk epil body ha).2⟩⟩

/-- **R2**: `then.nex` is no jump target of the state that `+run` toward `%done` hands back ((TH-NOJMP) of
`Post`, a clause of the law since this run: `then.nex` toward `%done` is a new block).  Row `sThNoJmpNew`. -/
theorem run_noJmpTh {s0 s1 : GenSf TM} {region : List Nat} {nex : NextL LS}
    (hP : Post s0 s1 CGoalL.done region nex) (hok : StOK s0) : NoJmp s1 nex.th.there :=
  hP.th_nojmp (NoJmp.of_ge hok (hP.th_new.resolve_right (fun h => h)))

/-- **The two jump leaves of the finish track's `RunLeaves` as one theorem** (R1 and R2), from `StOK s0` and
the run toward `%done` of a nomm of `Cls`: the label 0 (when below `bo-gen` and no jump target before) and
`then.nex` are no jump targets of the state handed back. -/
theorem run_jumpLeaves (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (hb : 0 < s0.g.bo) (h0 : NoJmp s0 0) :
    NoJmp s1 0 ∧ NoJmp s1 nex.th.there := by
  obtain ⟨hP, _⟩ := run_done_post env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre
  exact ⟨run_noJmp0 hP hb h0, run_noJmpTh hP hok⟩

/-- (PLAIN0) of a well formed state: the raw block at `plain` of an open call of kind 0 is the block of the call
op alone: no params, the one op `softCallP`, a hop to `out`.  A clause of `CallShape` since the thirtieth Fable
run: `+soft-new` is handed that block (`StOK_bornS`), and no op goes in front of it afterwards, at every `Prep`
by (OWN) (the block belongs to no call) or by (PLAIN-NB) (the block is the block of a bond). -/
theorem StOK.plain0 {s : GenSf TM} (h : StOK s) {l : Nat} {e : SoftCall} (he : HoonMap.get s.soft l = some e)
    (hk : e.kin = 0) :
    HoonMap.get s.g.blocks e.plain =
      some ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩ :=
  (h.dom.shape l e he).plain0 hk

/-- **The three leaves of the finish track's `RunLeaves` as one theorem** (R1, R2 and R3), from `StOK s0` and
the run toward `%done` of a nomm of `Cls`: the label 0 (when below `bo-gen` and no jump target before) and
`then.nex` are no jump targets of the state handed back, and the raw block at `plain` of every open call of
kind 0 is the block of its call op alone.  Rows `sThNoJmpNew`, `sPlain0`. -/
theorem run_leaves (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (hb : 0 < s0.g.bo) (h0 : NoJmp s0 0) :
    NoJmp s1 0 ∧ NoJmp s1 nex.th.there ∧
    ∀ l e, HoonMap.get s1.soft l = some e → e.kin = 0 →
      HoonMap.get s1.g.blocks e.plain =
        some ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩ := by
  obtain ⟨hP, _⟩ := run_done_post env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre
  exact ⟨run_noJmp0 hP hb h0, run_noJmpTh hP hok, fun l e he hk => hP.ok.plain0 he hk⟩

/-! ### (LAXFLAT)

The finish track's `flatN` and `laxFlat` (`lemmas/Fin/FinSure.lean`, the same namespace, so other names here)
are `laxIn true` and `laxIn false` of `Run.lean`, and `laxOK` of the need handed back is a clause of `Post`
since the law of `+lax-ord` (Hoon line 7757). -/

/-- No cell: `%none`, `%this`, or a `%lax` of such (the finish track's `flatN`). -/
def flatR : Need → Bool
  | Need.none => true
  | Need.this _ => true
  | Need.lax _ _ h t => flatR h && flatR t
  | _ => false

/-- Below a `%lax` there is no cell (the finish track's `laxFlat`). -/
def laxFlatR : Need → Bool
  | Need.lax _ _ h t => flatR h && flatR t
  | Need.pair p q => laxFlatR p && laxFlatR q
  | Need.both _ h t => laxFlatR h && laxFlatR t
  | _ => true

theorem laxIn_true_flat : ∀ n : Need, laxIn true n = flatR n
  | Need.none => rfl
  | Need.this _ => rfl
  | Need.pair _ _ => by simp [laxIn, flatR]
  | Need.both _ _ _ => by simp [laxIn, flatR]
  | Need.lax _ _ h t => by
    have h1 := laxIn_true_flat h
    have h2 := laxIn_true_flat t
    simp [laxIn, flatR, h1, h2]

theorem laxIn_false_flat : ∀ n : Need, laxIn false n = laxFlatR n
  | Need.none => rfl
  | Need.this _ => rfl
  | Need.pair p q => by
    have h1 := laxIn_false_flat p
    have h2 := laxIn_false_flat q
    simp [laxIn, laxFlatR, h1, h2]
  | Need.both _ h t => by
    have h1 := laxIn_false_flat h
    have h2 := laxIn_false_flat t
    simp [laxIn, laxFlatR, h1, h2]
  | Need.lax _ _ h t => by
    have h1 := laxIn_true_flat h
    have h2 := laxIn_true_flat t
    simp [laxIn, laxFlatR, h1, h2]

/-- **(LAXFLAT) of the need that `+run` toward `%done` hands back**: below a `%lax` of the sure need and of the
need of every entry there is no cell.  From `Post.lax`; no new clause. -/
theorem run_laxFlat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) :
    laxFlatR nex.laz.sure.ned = true ∧ ∀ e ∈ nex.laz.ents, laxFlatR e.sure.ned = true := by
  obtain ⟨hP, _⟩ := run_done_post env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre
  obtain ⟨h1, h2⟩ := laxOK_iff.1 hP.lax
  exact ⟨by rw [← laxIn_false_flat]; exact h1, fun e he => by rw [← laxIn_false_flat]; exact h2 e he⟩

/-- **The pending need registers of a need handed back**: `r` is a register of the need of an entry of `laz`
at a soft label that names the call at `o`. -/
def PendP (s : GenSf TM) (laz : Lazy LS) : Nat → Nat → Prop :=
  fun o r => ∃ e ∈ laz.ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = o ∧ r ∈ flattenNeed e.sure.ned

/-- The pending set of the finish track's rows (`P0` of its harness HF11: the pairs of the sure need of
`then.nex` and of the needs of the entries, each at a soft label) is `PendP`: `then.nex` is no soft label
(`run_thNoLab`). -/
theorem pendP_th {s : GenSf TM} {nex : NextL LS} (hth : HoonMap.get s.sofp nex.th.there = none) (o r : Nat) :
    (PendP s nex.laz o r ∨ ∃ p, HoonMap.get s.sofp nex.th.there = some p ∧ p.o = o ∧
      r ∈ flattenNeed nex.laz.sure.ned) ↔ PendP s nex.laz o r := by
  constructor
  · rintro (h | ⟨p, hp, _⟩)
    · exact h
    · rw [hth] at hp; cases hp
  · exact Or.inl

/-- **The invariant of the state that `+run` hands back with the need `nex`** (`PreOK` of the brief of the
thirtieth run; that name is taken by `RunLaw.lean`).  `pre`: `PreR` with the registers of the needs of the
entries of `nex.laz` at soft labels pending at the call of the label; `tries`: (TRIES-ANY-RE) of every open
call; the rows of the requests (`R*` of harness H52: `entLt`, `regs`, `labApart`, `pendDisj`, `entFree`), the
`%lax` clause (`entNoLax`), and the rows of the start jump (`T*`: `thLt`, `thPlain`, `start`). -/
structure PreSt (need : Bell → Option NeedOrd) (s : GenSf TM) (nex : NextL LS) : Prop where
  pre : PreR need s (PendP s nex.laz)
  tries : TriesAll s
  /-- an entry at a block is below `bo-gen` -/
  entLt : ∀ e ∈ nex.laz.ents, HoonMap.get s.sofp e.o = none → e.o < s.g.bo
  /-- the registers of the need are below `re-gen` -/
  regs : ∀ r ∈ lazyRegs nex.laz, r < s.g.re
  /-- no two entries are at one soft label -/
  labApart : ((nex.laz.ents.filter fun e => (HoonMap.get s.sofp e.o).isSome).map fun e => e.o).Nodup
  /-- the needs of the entries at soft labels name no register twice -/
  pendDisj : ((nex.laz.ents.filter fun e => (HoonMap.get s.sofp e.o).isSome).flatMap
    fun e => flattenNeed e.sure.ned).Nodup
  /-- an entry at a block is not at the block of a bond, at `last` or at `plain` of an open call -/
  entFree : ∀ e ∈ nex.laz.ents, HoonMap.get s.sofp e.o = none → ∀ o c, HoonMap.get s.soft o = some c →
    e.o ≠ o ∧ e.o ≠ c.last ∧ e.o ≠ c.plain
  /-- the need of an entry at a soft label holds no `%lax` -/
  entNoLax : ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p → noLax e.sure.ned = true
  thLt : nex.th.there < s.g.bo
  thPlain : ∀ o c, HoonMap.get s.soft o = some c → nex.th.there ≠ c.plain
  start : ∀ o c, HoonMap.get s.soft o = some c → StartOK s o c nex.th

end Formalization.SkaModel.RunSpec

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **What the fold of the finish track over `+coerce-lazy` starts from** (its items 1, 2, 3): `PreR` with the
pending registers of the needs of the entries at soft labels, (TRIES-ANY-RE), and `StartOK` of every open call
at the jump without arguments to `then.nex`, with no soft label. -/
theorem PreSt.fin {need : Bell → Option NeedOrd} {s : GenSf TM} {nex : NextL LS} (h : PreSt need s nex) :
    PreR need s (PendP s nex.laz) ∧ TriesAll s ∧ nex.th.there < s.g.bo ∧
    ∀ x e, HoonMap.get s.soft x = some e → StartOK ⟨s.g, s.soft, HoonMap.empty⟩ x e (jmp0 nex.th.there) :=
  ⟨h.pre, h.tries, h.thLt, fun x e hx => (h.start x e hx).jmp0 _⟩

end Formalization.SkaModel.RunSpec
