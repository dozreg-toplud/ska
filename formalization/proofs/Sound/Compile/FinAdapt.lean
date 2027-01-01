import proofs.Sound.Compile.FinCoBlock
import proofs.Sound.Compile.FinTries
import proofs.Sound.Compile.FinCoWalk
import proofs.Sound.Run.RunSoftLeaves
import proofs.Sound.Run.RunSoftShape
import proofs.Sound.Run.RunBondPos
import proofs.Sound.Run.RunSoftRest

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The adapters of the theorems

One adapter lemma per law of `proofs/Sound/Run` that `proofs/Sound/Compile` reads, at the states of a compile
(`MemberSteps`), and the tops restated without the hypothesis that the adapter discharges.

* `MemberSteps.runLeaves_of`: THE ADAPTER of `run_leaves` (`proofs/Sound/Run/RunSoftLeaves.lean`): the three leaves
  `RunLeaves` at the state behind `+run`, from the state that a compile starts from.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- The label 0 is no jump target of the state that a compile starts from: it has no block and no soft call. -/
theorem noJmp_gen0 (t : Nat) : NoJmp (GenSf.ofGen (gen0 : Gen TM)) t :=
  ⟨fun o b hb => (by
      rw [show HoonMap.get (GenSf.ofGen (gen0 : Gen TM)).g.blocks o = none from HoonMap.get_empty o] at hb
      cases hb),
    fun o e he => (by
      rw [show HoonMap.get (GenSf.ofGen (gen0 : Gen TM)).soft o = none from HoonMap.get_empty o] at he
      cases he)⟩

/-- **THE ADAPTER of `run_leaves`** (`proofs/Sound/Run/RunSoftLeaves.lean`): the three leaves of `RunLeaves` at the
state behind `+run` of a compile.  The compile starts from `gen0`, where `bo-gen` is 1 and nothing jumps. -/
theorem MemberSteps.runLeaves_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) : RunLeaves S.s1 S.nex.th.there := by
  obtain ⟨h0, hth, hpl⟩ := run_leaves env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) S.s1 [] S.nex S.run
    stOK_gen0 ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (Nat.succ_pos 0) (noJmp_gen0 0)
  exact ⟨h0, hth, hpl⟩

/-! ## 2.  (LAXFLAT) and the static part of `S1Pre` -/

theorem flatR_eq : ∀ n : Need, flatR n = flatN n
  | Need.none => rfl
  | Need.this _ => rfl
  | Need.pair _ _ => rfl
  | Need.both _ _ _ => rfl
  | Need.lax _ _ h t => by simp only [flatR, flatN, flatR_eq h, flatR_eq t]

/-- `laxFlatR` is `laxFlat` of `proofs/Sound/Compile/FinSure.lean`. -/
theorem laxFlatR_eq : ∀ n : Need, laxFlatR n = laxFlat n
  | Need.none => rfl
  | Need.this _ => rfl
  | Need.pair p q => by simp only [laxFlatR, laxFlat, laxFlatR_eq p, laxFlatR_eq q]
  | Need.both _ h t => by simp only [laxFlatR, laxFlat, laxFlatR_eq h, laxFlatR_eq t]
  | Need.lax _ _ h t => by simp only [laxFlatR, laxFlat, flatR_eq h, flatR_eq t]

/-- **THE ADAPTER of `run_preStS`** (`proofs/Sound/Run/RunSoftLeaves.lean`): the static part of what the fold takes at
the state behind `+run` of a compile. -/
theorem MemberSteps.preStS_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) : PreStS S.s1 S.nex :=
  run_preStS env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) S.s1 [] S.nex S.run stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩

/-- **THE ADAPTER of the strict cover** (`run_reqCov`): every recorded request of every call open behind `+run`
has (COVER) strict of its parts alone. -/
theorem MemberSteps.reqCov_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) :
    ∀ o e, HoonMap.get S.s1.soft o = some e → ∀ q ∈ e.req, ReqCov e q :=
  fun o e he q hq => (run_reqCov env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) S.s1 [] S.nex S.run stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (ReqShAll.none fun x => HoonMap.get_empty x) o e he q hq).1

/-- **THE ADAPTER of (REQ-NODES)** (`run_reqN`): the nodes of the recorded requests of every call open behind
`+run` are apart, and the node of a soft label is apart from the node of every recorded request of its call. -/
theorem MemberSteps.reqN_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) : ReqN S.s1 :=
  run_reqN env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) S.s1 [] S.nex S.run stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (ReqN.ofNone fun x => HoonMap.get_empty x)

/-- **THE ADAPTER of fact (F)** (`run_reqFree`, from (BOND-POS), a theorem of `+run`): no op of the body of the block
of the bond of a call open behind `+run` names a register of the need of a try of a recorded request of the call. -/
theorem MemberSteps.reqFree_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) :
    ∀ o e, HoonMap.get S.s1.soft o = some e → ∀ q ∈ e.req, ReqFree S.s1 o e q :=
  run_reqFree env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) S.s1 [] S.nex S.run stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (fun x => HoonMap.get_empty x)

/-- **THE ADAPTER of the register half of `EntOK.free`** (`run_free`, a theorem of `+run`): a register of the sure need at `then.nex`, or of the need of an entry at a block, is free of EVERY
open call. -/
theorem MemberSteps.free_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) :
    ∀ x sur, (x, sur) ∈ ((S.nex.th.there, S.nex.laz.sure) :: S.nex.laz.ents.map fun e => (e.o, e.sure)) →
      HoonMap.get S.s1.sofp x = none → ∀ d ∈ flattenNeed sur.ned, ∀ o2 e2, HoonMap.get S.s1.soft o2 = some e2 →
        FreeOf S.s1 (PendP S.s1 S.nex.laz) o2 e2 d :=
  run_free env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) S.s1 [] S.nex S.run stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩

/-- **THE ADAPTER of the kind 2 half of `NoPE`** (`run_epi` of `RunSoftRest.lean`, from the third clause of (OWN)):
`then.nex` and the label of an entry of the need handed back are the epilogue of no open deferred `%mean`. -/
theorem MemberSteps.epi_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) :
    ∀ x sur, (x, sur) ∈ ((S.nex.th.there, S.nex.laz.sure) :: S.nex.laz.ents.map fun e => (e.o, e.sure)) →
      ∀ o2 e2, HoonMap.get S.s1.soft o2 = some e2 → ∀ ep body, e2.kin = 2 → e2.epil = some (ep, body) → ep ≠ x :=
  run_epi env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) S.s1 [] S.nex S.run stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩

/-- **THE ADAPTER of (EPI-DOM)** (`run_before`, at the state `gen0`, where no call is open): `then.nex` is
behind no epilogue of an open deferred `%mean`. -/
theorem MemberSteps.before_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) :
    ∀ x e, HoonMap.get S.s1.soft x = some e → e.kin = 2 → ∀ epil body, e.epil = some (epil, body) →
      ¬ Before S.s1 x epil S.nex.th.there :=
  run_before env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) S.s1 [] S.nex S.run stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩ (fun _ => rfl)

/-- **THE ADAPTER of (LAXFLAT)** (through `PreStS.laxFlat`): below a `%lax` of the need that
`+run` hands back there is no cell, at the sure part and at every entry. -/
theorem MemberSteps.laxFlat_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) :
    laxFlat S.nex.laz.sure.ned = true ∧ ∀ e ∈ S.nex.laz.ents, laxFlat e.sure.ned = true := by
  obtain ⟨h1, h2⟩ := (S.preStS_of hc hen hsr hcl).laxFlat
  exact ⟨by rw [← laxFlatR_eq]; exact h1, fun e he => by rw [← laxFlatR_eq]; exact h2 e he⟩

/-- **The invariant of the open calls behind `+run`** (`run_preR_of_none`, a theorem about `+run`): `PreR` at the
pending registers `PendP` of the state behind `+run` of a compile.  The facts that
the start state needs hold of a state with no soft call open. -/
theorem MemberSteps.preR_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) : PreR env.mine env.need S.s1 (PendP S.s1 S.nex.laz) :=
  run_preR_of_none env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) S.s1 [] S.nex S.run stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (fun x => HoonMap.get_empty x)

/-- **THE ADAPTER of `PreStS`**: `S1Pre` at the pending registers `PendP` from the static part `PreStS`, the
pre-record invariant (`hpreR`, `MemberSteps.preR_of`) and the `Before` half of `StartOK.dom` (`hbef`).  Field by field: `lab` is `thLt`; `apart` from
`apart`; `EntOK.nodup` from `nodup`;
`EntOK.nolax` is `entNoLax` (vacuous at `then.nex`, `thNoLab`); `EntOK.soft` by the definition of `PendP`;
`AtBlock.soft` and the kind 0 half of `NoPE` from `entFree`, `thFree`; `StartOK.bond`, `.last` and the second half
of `.dom` from `thFree`, `.args` since the jump is `jmp0`; `WI.plt` from `regs`. -/
theorem s1Pre_of {mine : Rets} {need : Bell → Option NeedOrd} {s : GenSf TM} {nex : NextL LS} (R : PreStS s nex)
    (hcov : ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, ReqCov e q) (hnod : ReqN s)
    (hfree : ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, ReqFree s o e q)
    (hfreeE : ∀ x sur, (x, sur) ∈ ((nex.th.there, nex.laz.sure) :: nex.laz.ents.map fun e => (e.o, e.sure)) →
      HoonMap.get s.sofp x = none → ∀ d ∈ flattenNeed sur.ned, ∀ o2 e2, HoonMap.get s.soft o2 = some e2 →
        FreeOf s (PendP s nex.laz) o2 e2 d)
    (hepi : ∀ x sur, (x, sur) ∈ ((nex.th.there, nex.laz.sure) :: nex.laz.ents.map fun e => (e.o, e.sure)) →
      ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → ∀ ep body, e2.kin = 2 → e2.epil = some (ep, body) → ep ≠ x)
    (hbef : ∀ x e, HoonMap.get s.soft x = some e → e.kin = 2 → ∀ epil body, e.epil = some (epil, body) →
      ¬ Before s x epil nex.th.there)
    (hpreR : PreR mine need s (PendP s nex.laz)) : S1Pre mine need s (PendP s nex.laz) nex.th.there nex.laz := by
  have hq : ∀ e ∈ nex.laz.ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) nex.laz whole :=
    fun e he => List.mem_map.2 ⟨e, he, rfl⟩
  have hnd : ∀ q ∈ about (A 0) 0 nex.laz whole, (flattenNeed q.sur.ned).Nodup :=
    nodup_of_flatMap (fun q : Req => flattenNeed q.sur.ned) _ R.nodup
  have hsoftN : ∀ x, (∀ o c, HoonMap.get s.soft o = some c → x ≠ o ∧ x ≠ c.last ∧ x ≠ c.plain) →
      HoonMap.get s.soft x = none := by
    intro x h
    cases hc : HoonMap.get s.soft x with
    | none => rfl
    | some c => exact absurd rfl (h x c hc).1
  have hent : ∀ x sur, (x, sur) ∈ ((nex.th.there, nex.laz.sure) :: nex.laz.ents.map fun e => (e.o, e.sure)) →
      (flattenNeed sur.ned).Nodup → (∀ r ∈ flattenNeed sur.ned, r < s.g.re) →
      (∀ p, HoonMap.get s.sofp x = some p → noLax sur.ned = true) →
      (∀ p, HoonMap.get s.sofp x = some p → ∀ r ∈ flattenNeed sur.ned, PendP s nex.laz p.o r) →
      (HoonMap.get s.sofp x = none → ∀ o c, HoonMap.get s.soft o = some c → x ≠ o ∧ x ≠ c.last ∧ x ≠ c.plain) →
      EntOK s (PendP s nex.laz) x sur := by
    intro x sur hm hn hlt hnl hsf hfr
    refine ⟨hn, hnl, hsf, fun h0 => ⟨⟨hsoftN x (hfr h0), fun o2 e2 he2 =>
      ⟨fun e => ((hfr h0) o2 e2 he2).2.2 e.symm, fun e => ((hfr h0) o2 e2 he2).2.1 e.symm,
        fun ep body hk ha => hepi x sur hm o2 e2 he2 ep body hk ha⟩⟩,
      fun d hd => ⟨hlt d hd, fun o2 e2 he2 _ _ _ => hfreeE x sur hm h0 d hd o2 e2 he2⟩⟩⟩
  refine ⟨⟨hpreR, fun o e he => (ReqsOK.mk (hnod.1 o e he) (hcov o e he) (hfree o e he)).tries, ?_⟩,
    ?_, ?_, ?_, ?_, R.thLt⟩
  · rintro o r ⟨e, he, p, _, _, hr⟩
    exact R.regs r (mem_lazyRegs.2 (Or.inr ⟨_, hq e he, hr⟩))
  · refine hent _ _ (List.mem_cons_self ..) (hnd _ (List.mem_cons_self ..))
      (fun r hr => R.regs r (mem_lazyRegs.2 (Or.inl hr)))
      (fun p hp => by rw [R.thNoLab] at hp; cases hp) (fun p hp => by rw [R.thNoLab] at hp; cases hp)
      (fun _ => R.thFree)
  · intro e he
    refine hent _ _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩))
      (hnd _ (List.mem_cons_of_mem _ (hq e he)))
      (fun r hr => R.regs r (mem_lazyRegs.2 (Or.inr ⟨_, hq e he, hr⟩)))
      (fun p hp => R.entNoLax e he p hp) (fun p hp r hr => ⟨e, he, p, hp, rfl, hr⟩)
      (fun h0 => R.entFree e he h0)
  · exact R.apart.imp (fun h _ _ _ _ _ => h)
  · intro x e he
    exact ⟨(R.thFree x e he).1, (R.thFree x e he).2.1, fun r hr => by simp [Comp.jmp0] at hr,
      fun _ => (R.thFree x e he).2.2⟩

/-! ## 3. The checked walk returns

The lemmas of the checked walk at blocks (`coerceLazyT_block` and the like) are in `FinTries.lean`, in front
of the theorem that the checked walk returns wherever the walk of the model does (`walk_T`).  Here: its hypotheses at
the states of a compile. -/

/-- **THE ADAPTER of (REQ-SHAPE)** (`run_reqSh`): every recorded request of every call open behind `+run` is of
(ENT-SHAPE) against the need of its call and holds no `%lax`. -/
theorem MemberSteps.reqSh_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) : ReqShAll S.s1 :=
  run_reqSh env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) S.s1 [] S.nex S.run stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (ReqShAll.none fun x => HoonMap.get_empty x)

/-- **THE ADAPTER of (BOND-POS)** (`run_bondPos`). -/
theorem MemberSteps.bondPos_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) : BondPos S.s1 :=
  (run_bondPos env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) S.s1 [] S.nex S.run stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (ReqN.ofNone fun x => HoonMap.get_empty x) (BondPos.none fun x => HoonMap.get_empty x)
    (RecW.ofNone fun x => HoonMap.get_empty x)).1

/-- **THE ADAPTER of the three clauses of an entry at a soft label** (`run_entR`). -/
theorem MemberSteps.entR_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) :
    ∀ e ∈ S.nex.laz.ents, ∀ p, HoonMap.get S.s1.sofp e.o = some p → ∀ c, HoonMap.get S.s1.soft p.o = some c →
      EntR c.ned p.node e.sure.ned p.pre :=
  run_entR env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) S.s1 [] S.nex S.run stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩

/-- **THE CHECKED WALK OF `+coerce-lazy` RETURNS, AT EVERY COMPILE**: the checked walk gives the state s3 of the
compile, and at s3 the invariant of the walk and the invariant of the requests hold (so the three facts of the
recorded requests and (REQ-SHAPE)), and every call open at s3 was open behind `+run` with the same need.  STATIC: no
run of code is read. -/
theorem MemberSteps.walkT_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) :
    coerceLazyLT S.nedF S.cape S.nex.th.there S.nex.laz ({ S.s1 with g := S.g2 } : GenSf TM) = some ((), S.s3) ∧
      ∃ P', WI env.mine env.need S.s3 P' ∧ RI S.s3 P' ∧
        CExt ({ S.s1 with g := S.g2 } : GenSf TM) S.s3 (fun _ _ => True) := by
  have R := S.preStS_of hc hen hsr hcl
  have hnod := S.reqN_of hc hen hsr hcl
  have h1 := s1Pre_of R (S.reqCov_of hc hen hsr hcl) hnod (S.reqFree_of hc hen hsr hcl)
    (S.free_of hc hen hsr hcl) (S.epi_of hc hen hsr hcl) (S.before_of hc hen hsr hcl) (S.preR_of hc hen hsr hcl)
  have hf := collapseShapeS_fresh S.col
  have hw := walkIn_of_s1 (nedF := S.nedF) h1 hf.1 hf.2.1 hf.2.2
  have hR1 : RI S.s1 (PendP S.s1 S.nex.laz) :=
    ⟨fun o e he => ReqsOK.mk (hnod.1 o e he) (S.reqCov_of hc hen hsr hcl o e he)
        (S.reqFree_of hc hen hsr hcl o e he),
      S.reqSh_of hc hen hsr hcl,
      fun o c hc' bO hbO op hop y hy =>
        Or.inl ((BondPos.raw (S.bondPos_of hc hen hsr hcl) R.ok o c hc' bO hbO op hop y hy).2)⟩
  have hR2 : RI ⟨S.g2, S.s1.soft, S.s1.sofp⟩ (PendP S.s1 S.nex.laz) :=
    (grow_R R.ok hR1 hf.1 0 [] (fun r hr => nomatch hr)).shrink (fun _ _ hh => Or.inl hh)
  have hK : (S.nex.laz.ents.map (·.o)).Nodup := by
    have := R.keys
    unfold KeysOK entries at this
    rw [List.map_map] at this
    exact this
  obtain ⟨T, P', hW, _, hRI, hC⟩ := walk_T S.coerce hw.1 hR2 R.ok.dom.nodes R.thNoLab hK
    (fun e he => ⟨fun p hp c hc' => (S.entR_of hc hen hsr hcl e he p hp c hc').shape,
      fun p hp c hc' q hq => hnod.2 e.o p hp c hc' q hq,
      fun p hp c hc' => S.entR_of hc hen hsr hcl e he p hp c hc'⟩)
  exact ⟨T, P', hW, hRI, hC⟩

/-! ## 4. The tops from `Cls` -/

/-- **THE ADAPTER of (PIECE)** (the class of the round, `PieceE` of `proofs/Sound/Run/RunNext.lean`, which the closure
of (RUN) hands back for the need of `nex`): no register of the need of an entry at a soft label is in a recorded
need of the call of the label. -/
theorem MemberSteps.piece_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) :
    ∀ e ∈ S.nex.laz.ents, ∀ p, HoonMap.get S.s1.sofp e.o = some p → ∀ c, HoonMap.get S.s1.soft p.o = some c →
      ∀ x ∈ c.req, ∀ r ∈ flattenNeed e.sure.ned, r ∉ flattenNeed x.2.1 := by
  have h' : runLCS2 env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (S.nex, S.s1) := by
    simpa [runModel] using S.run
  have H := (closesP (gul := gul) (Ev := False) env snd code hc hen hsr hcl).flat CGoalL.done [] _ S.s1 S.nex h' trivial
    (EnvIf.any _) stOK_gen0 trivial
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
  intro e he p hp c hc'
  have hq : (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) S.nex.laz whole := List.mem_map.2 ⟨e, he, rfl⟩
  exact ((H.2.2.2 _ hq).1.1 p hp c hc').2

section blurGen
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-- **The simulation across `+coerce-lazy` and the checked walk, AT EVERY COMPILE**:
`coerceSim_all` (`FinCoWalk.lean`) from `PreStS`, (PIECE), (LAXFLAT) and (CAPE-NORM), and
`MemberSteps.walkT_of`. -/
theorem MemberSteps.sim_T_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) (hcn : capeNorm S.cape = true) :
    CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3 ∧
    (coerceLazyLT S.nedF S.cape S.nex.th.there S.nex.laz ({ S.s1 with g := S.g2 } : GenSf TM)).isSome = true :=
  ⟨coerceSim_all hc hen hsr hcl S (S.preStS_of hc hen hsr hcl) (S.piece_of hc hen hsr hcl)
      (S.laxFlat_of hc hen hsr hcl).1 (S.laxFlat_of hc hen hsr hcl).2 hcn,
    by rw [(S.walkT_of hc hen hsr hcl).1]; rfl⟩


end blurGen

/-- **(FIN) from `Cls`**: the leaves, (LAXFLAT), the static part of `S1Pre`, (COERCE) and the checked walk, all
discharged.  What it still takes: (CAPE-NORM) for the cape of the bell, and `hrm`: a product of the member's own
nomm has the pairs of the member's shape. -/
theorem fin_of_cls (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str)
    (hcn : capeNorm S.cape = true)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true) :
    FinAt (gul := gul) env.need env.rets code b nm str :=
  have h := S.sim_T_of hc hen hsr hcl hcn
  fin_of_s1 env snd code b nm hc hen hsr hcl S (S.runLeaves_of hc hen hsr hcl) h.1
    (s1Pre_of (S.preStS_of hc hen hsr hcl) (S.reqCov_of hc hen hsr hcl) (S.reqN_of hc hen hsr hcl)
      (S.reqFree_of hc hen hsr hcl) (S.free_of hc hen hsr hcl) (S.epi_of hc hen hsr hcl)
      (S.before_of hc hen hsr hcl) (S.preR_of hc hen hsr hcl)) h.2 hrm

end Formalization.SkaModel.RunSpec
