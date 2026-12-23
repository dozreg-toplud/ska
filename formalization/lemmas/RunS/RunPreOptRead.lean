import lemmas.RunS.RunEmptyTable
import lemmas.Total.PreOptN

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Three conjuncts of `PreOptN` read off the walk's invariant

Track RN1, run forty-one, 2026-12-23.  `PreOptN nex s` (track TOT, `lemmas/Total/PreOptN.lean`) is what the fold
over `+coerce-lazy` takes of the state behind `+run`; its statement for the walk is `WalkPreN` (and `WalkPreB`).
Three of the conjuncts added on 12-23 are fields of the walk's invariant as they stand:

* `nodef` (NEED-ONCE): (ONCE) of the need handed back (`Post.once`: no block of the code with the proxies read
  through defines a register of the need) with `Post.ncond` (no register of the need is a proxy, so a definition of
  it in a block as written is a definition of it in the block read through);
* `bond` (BOND-HOP): (SHAPE) of the state (`StOK.dom.shape`, `CallShape.head`), of EVERY open call, not only of
  the call of an entry at a soft label;
* `qreg` (REQ-REGS): `SoftInv.req`, word for word.

`preOptRead_post`: the three from `Post`; `run_preOptRead`: at the state that `+run` toward `%done` hands back,
`mono` `|`, under the closure's four premises; `run_preOptRead_static`: under the statics and `hsound`
(`lemmas/RunS/RunEmptyTable.lean`).  NOT read off here: `some` (POIS-W) and `qsrc` (REQ-SRC; no invariant of the
walk has it).

This leaf imports `lemmas/Total` and is NOT imported by `lemmas/RunS/All.lean`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Total (needRegs)
open Lazy

set_option linter.unusedSectionVars false

/-- A definition of a block is, read through `u`, a definition of the block read through `u`. -/
theorem blockDefs_unp (u : Nat → Nat) (b : Blob) {r : Nat} (h : r ∈ Opt.blockDefs b) :
    u r ∈ Opt.blockDefs (renBlob u b) := by
  unfold Opt.blockDefs at h ⊢
  rcases List.mem_append.1 h with h | h
  · exact List.mem_append_left _ (List.mem_map_of_mem h)
  · refine List.mem_append_right _ ?_
    obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 h
    exact List.mem_filterMap.2 ⟨renPole u p, List.mem_map_of_mem hp, by rw [aliasDst_renPole, e]; rfl⟩

/-- The registers of the need handed back, as track TOT lists them, are the registers of the lazy need. -/
theorem needRegs_lazy (nex : NextL LS) {r : Nat} (h : r ∈ needRegs nex) : r ∈ lazyRegs nex.laz := by
  unfold needRegs at h
  unfold lazyRegs about entries
  simp only [List.flatMap_cons, List.mem_append, List.mem_flatMap, List.mem_map] at h ⊢
  rcases h with h | ⟨e, he, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨_, ⟨e, he, rfl⟩, h⟩

/-- **(NEED-ONCE) of the blocks as written** from (ONCE) and "no register of the need is a proxy". -/
theorem nodef_of_once {s : GenSf TM} {laz : Lazy LS} (ho : Once s laz)
    (hn : ∀ r ∈ lazyRegs laz, HoonMap.get s.g.cond r = none) :
    ∀ r ∈ lazyRegs laz, ∀ o b, HoonMap.get s.g.blocks o = some b → r ∉ Opt.blockDefs b := by
  intro r hr o b hb hd
  refine (ho r hr).blk o (renBlob (unproxy s.g.cond) b) (by rw [get_unpM, hb]; rfl) ?_
  refine List.mem_append_right _ ?_
  have h := blockDefs_unp (unproxy s.g.cond) b hd
  rwa [unproxy_fix (hn r hr)] at h

/-- **(BOND-HOP)** from (SHAPE): the head block of an open call hops, without arguments, to the key of the call. -/
theorem bond_of_shape {s : GenSf TM} (h : SoftShape s) {o : Nat} {c : SoftCall} (hc : HoonMap.get s.soft o = some c) :
    ∃ b, HoonMap.get s.g.blocks c.head = some b ∧ b.fin = Termin.hop ⟨[], o⟩ := by
  obtain ⟨b, hb, -, hf⟩ := (h o c hc).head
  exact ⟨b, hb, hf⟩

/-- **The three conjuncts from the post of a call of `$`.** -/
theorem preOptRead_post {sa sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (P : Post sa sb goal region nex) :
    (∀ r ∈ needRegs nex, ∀ o b, HoonMap.get sb.g.blocks o = some b → r ∉ Opt.blockDefs b) ∧
    (∀ e ∈ nex.laz.ents, ∀ p c, HoonMap.get sb.sofp e.o = some p → HoonMap.get sb.soft p.o = some c →
      ∃ b, HoonMap.get sb.g.blocks c.head = some b ∧ b.fin = Termin.hop ⟨[], p.o⟩) ∧
    (∀ o c, HoonMap.get sb.soft o = some c → ∀ q ∈ c.req, q.1 < sb.g.re ∧ ∀ r ∈ flattenNeed q.2.1, r < sb.g.re) :=
  ⟨fun r hr => nodef_of_once P.once P.ncond r (needRegs_lazy nex hr),
    fun _ _ _ _ _ hc => bond_of_shape P.ok.dom.shape hc,
    P.ok.soft.req⟩

/-- **`nodef`, `bond`, `qreg` of `PreOptN` ARE THEOREMS OF `+run`**: in the state that `+run` toward `%done` hands
back, at every nomm of `Cls`, `mono` `|`. -/
theorem run_preOptRead (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) :
    (∀ r ∈ needRegs nex, ∀ o b, HoonMap.get s1.g.blocks o = some b → r ∉ Opt.blockDefs b) ∧
    (∀ e ∈ nex.laz.ents, ∀ p c, HoonMap.get s1.sofp e.o = some p → HoonMap.get s1.soft p.o = some c →
      ∃ b, HoonMap.get s1.g.blocks c.head = some b ∧ b.fin = Termin.hop ⟨[], p.o⟩) ∧
    (∀ o c, HoonMap.get s1.soft o = some c → ∀ q ∈ c.req, q.1 < s1.g.re ∧ ∀ r ∈ flattenNeed q.2.1, r < s1.g.re) := by
  have h' : runLCS2 env snd none nm CGoalL.done region s0 = some (nex, s1) := by
    simpa [runModel] using h
  have H := (closesPA (gul := gul) (ans := default) (Ev := False) env snd code hc hen hsr hcl).flat CGoalL.done region s0 s1 nex h' trivial (EnvIf.any _) hok
    trivial hpre
  exact preOptRead_post H.2.1

/-- **The same under the statics** (the closure at the empty table): from the first state of the walk, with
`EnvStat`, the class at any table and (SOUND) at the empty table. -/
theorem run_preOptRead_static {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    (∀ r ∈ needRegs nex, ∀ o b, HoonMap.get s1.g.blocks o = some b → r ∉ Opt.blockDefs b) ∧
    (∀ e ∈ nex.laz.ents, ∀ p c, HoonMap.get s1.sofp e.o = some p → HoonMap.get s1.soft p.o = some c →
      ∃ b, HoonMap.get s1.g.blocks c.head = some b ∧ b.fin = Termin.hop ⟨[], p.o⟩) ∧
    (∀ o c, HoonMap.get s1.soft o = some c → ∀ q ∈ c.req, q.1 < s1.g.re ∧ ∀ r ∈ flattenNeed q.2.1, r < s1.g.re) :=
  run_preOptRead (gul := gul) env snd (fun _ => none) nm codeOK_empty (hst.empty hsound) (sureRead_empty env)
    (ClsG.code_irrel hcl) (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩

/-! ## The twins at `mono` `&` (run forty-three, 2026-12-23)

At `mono` `&` the model is `runH` (`runLCHR` on the code, `soft.gen` kept) and EVERY nomm is in the class
(`Cls.all_H`), so the twins have no hypothesis of the class: the statics give `EnvOK` at the empty table, and the
first state has no soft call open (`SoftNone`, the precondition of the law at `mono` `&`). -/

/-- **`Post` of the walk at `mono` `&`, and no soft call open behind it, under the statics**: what every twin
below reads.  No hypothesis of the class. -/
theorem run_post_static_H {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned)
    {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    SoftNone s1 ∧ Post (GenSf.ofGen gen0) s1 CGoalL.done [] nex := by
  have h' : runH env snd none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := by
    simpa [runModel, runH] using hrun
  have H := (closes_HA (gul := gul) (ans := default) env snd (fun _ => none) codeOK_empty (hst.empty hsound)
    EntClass.noSoft (Cls.all_H nm false none) rfl).flat CGoalL.done [] (GenSf.ofGen gen0) s1 nex h' trivial
    (fun x => HoonMap.get_empty x) stOK_gen0 trivial
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
  exact ⟨H.1, H.2.1⟩

/-- **The twin of `run_preOptRead_static` at `mono` `&`**: `nodef`, `bond`, `qreg`.  No hypothesis of the
class. -/
theorem run_preOptRead_static_H {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned)
    {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    (∀ r ∈ needRegs nex, ∀ o b, HoonMap.get s1.g.blocks o = some b → r ∉ Opt.blockDefs b) ∧
    (∀ e ∈ nex.laz.ents, ∀ p c, HoonMap.get s1.sofp e.o = some p → HoonMap.get s1.soft p.o = some c →
      ∃ b, HoonMap.get s1.g.blocks c.head = some b ∧ b.fin = Termin.hop ⟨[], p.o⟩) ∧
    (∀ o c, HoonMap.get s1.soft o = some c → ∀ q ∈ c.req, q.1 < s1.g.re ∧ ∀ r ∈ flattenNeed q.2.1, r < s1.g.re) :=
  preOptRead_post (run_post_static_H (gul := gul) hst hsound hrun).2

#print axioms Formalization.SkaModel.RunSpec.run_post_static_H
#print axioms Formalization.SkaModel.RunSpec.run_preOptRead_static_H
#print axioms Formalization.SkaModel.RunSpec.preOptRead_post
#print axioms Formalization.SkaModel.RunSpec.run_preOptRead
#print axioms Formalization.SkaModel.RunSpec.run_preOptRead_static

end Formalization.SkaModel.RunSpec
