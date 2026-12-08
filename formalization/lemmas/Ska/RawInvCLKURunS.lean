import lemmas.Ska.RawInvCLKURunM
import lemmas.Ska.RawStCases
import lemmas.Ska.RawInvCLKUCopy
import lemmas.Ska.RawInvCLKUSplit
import lemmas.Ska.TotInvGen
import lemmas.Ska.RawInvCLSACountK
import lemmas.Ska.SoftRunArgs
import lemmas.Ska.FreshNJ
import lemmas.Ska.TieGrow

/-!
# The count through the soft run `runLCS2` (track O21)

README Gaps 14, `GX` through `runLCS2` (O19 section 7.1).  `kurT` over the projection
`GenSf.g` (`RawInvCLKURun.lean`): every run of `runLCS2` from an `LG` goal returns an `LG`
result, grows `re` and `bo`, and has the count from the goal's tree to the result's
(`kurs_run`); so the registers of the result's whole lazy tree are distinct and below `re`
when the goal's are (`gx_runLCS2`, the executed mode 64 of `RawStRunCheck`).

* `RBS I m`: a step of `CMS` grows `re` and `bo` of the `Gen` part (the count at `[]`);
  `rbs_bind`, `rbs_pure`, `rbs_ite`, `rbs_withSoft`, `rbs_get`, `rbs_liftS`, `rbs_same`,
  `rbs_walkLazyS`; `kurs_rb`, `kuLift_liftS`.
* `KUStepsS`: the facts the induction rests on beyond `KUSteps`: `+crash-need` of the soft run
  (`crashNeedS`: its model is being changed, track L1, so it is a field and is not unfolded here),
  `+fork`, `+fork-sure`, `+sect`, `+past` of a fork (`pastFork`), `+leap`.
* The soft steps: `rbs_medeLS`, `rbs_collapseLazyAtomLS`, `kurs_kernS`, `kurs_kerfS`,
  `kurs_lazyShutS`, `kurs_softBond`, `kus_needOrdAllocRegs`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {I : GenSf Map → Prop}
  {Rq : Map SoftCall → List Nat} {Hr : Prop}

/-! ## The potential of the soft map (track O46)

`kurT`'s potential `X` (`RawInvCLKURun.lean`) over the soft run is read off the soft map alone:
`softX Rq`.  `SoftPot Rq`: its laws at the three writes (`+soft-ask` moves the asked need's registers
from the count into it, `+soft-new` and `+soft-bond` add nothing); the lifted steps of `CM` keep it
(`kuLift_liftS`).  `softPot_nil`: the default, no potential. -/

/-- **The potential of a soft state**, read off its soft map. -/
abbrev softX (Rq : Map SoftCall → List Nat) : GenSf Map → List Nat := fun s => Rq s.soft

/-- **The laws of a potential of the soft map** at the writes of the soft run. -/
structure SoftPot (Rq : Map SoftCall → List Nat) : Prop where
  ask : ∀ (m : Map SoftCall) (o src : Nat) (ned : Need) (c : SoftCall), HoonMap.get m o = some c → ∀ y,
    (Rq (HoonMap.put m o { c with req := (src, ned) :: c.req })).count y ≤
      (Rq m).count y + ((flattenNeed ned).filter (· != src)).count y
  new : ∀ (m : Map SoftCall) (o : Nat) (c : SoftCall), c.req = [] → ∀ y, (Rq (HoonMap.put m o c)).count y ≤ (Rq m).count y
  move : ∀ (m : Map SoftCall) (call o h l : Nat) (c : SoftCall), HoonMap.get m call = some c → ∀ y,
    (Rq (HoonMap.put (HoonMap.del m call) o { c with head := h, last := l })).count y ≤ (Rq m).count y

theorem softPot_nil : SoftPot (Map := Map) (fun _ => []) :=
  ⟨fun _ _ _ _ _ _ _ => by simp, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ => by simp⟩

/-! ## The calculus over `CMS` -/

/-- **A step of the soft run that grows `re` and `bo`** of its `Gen` part and keeps `I`. -/
abbrev RBS (I : GenSf Map → Prop) {α : Type} (m : CMS Map α) (D : Comp.Gen Map → Nat → Nat := noD)
    (Rq : Map SoftCall → List Nat := fun _ => []) : Prop :=
  kurT (Map := Map) GenSf.g I (fun _ => True) [] m (fun _ _ => True) (fun _ => []) D (softX Rq)

theorem kuLift_liftS {D : Comp.Gen Map → Nat → Nat} : KULift (Map := Map) GenSf.g (fun m => liftS m) D (softX Rq) := by
  intro α P ri m Q ro h s x s' p e
  obtain ⟨e1, e2⟩ := liftS_run e
  obtain ⟨l, b, c, q, -⟩ := h s.g x s'.g p e1
  refine ⟨l, b, fun y => ?_, q, fun _ _ => trivial⟩
  have := c y
  simp only [List.count_nil, Nat.add_zero, id] at this
  simp only [softX, e2]
  omega

/-- **`I` of the `Gen` part through a lifted step.** -/
theorem keepI_liftS {α : Type} {J : Comp.Gen Map → Prop} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α}
    (h : KeepI id J P ri m) : KeepI GenSf.g (fun s => J s.g) (fun s => P s.g) ri (liftS m) :=
  fun s x s' p e i gx => h s.g x s'.g p (liftS_run e).1 i gx

theorem rbs_bind {α β : Type} {D : Comp.Gen Map → Nat → Nat} {m : CMS Map α} {f : α → CMS Map β} (hm : RBS I m D Rq)
    (hf : ∀ a, RBS I (f a) D Rq) : RBS I (m >>= f) D Rq :=
  kur_bind hm hf

theorem rbs_pure {α : Type} {D : Comp.Gen Map → Nat → Nat} (a : α) : RBS I (pure a : CMS Map α) D Rq :=
  kur_pure (fun _ _ => trivial) fun _ => Nat.le_refl _

theorem rbs_fail {α : Type} {D : Comp.Gen Map → Nat → Nat} : RBS I (fun _ => Option.none : CMS Map α) D Rq := kur_fail

theorem rbs_ite {α : Type} {D : Comp.Gen Map → Nat → Nat} (c : Prop) [Decidable c] {a b : CMS Map α} (ha : RBS I a D Rq)
    (hb : RBS I b D Rq) : RBS I (if c then a else b) D Rq :=
  kur_ite c ha hb

/-- `withSoft` reads the state: a triple of every `k f` is one of `withSoft k`. -/
theorem kurs_withSoft {α : Type} {P : GenSf Map → Prop} {ri : List Nat} {Q : α → GenSf Map → Prop}
    {ro : α → List Nat} {D : Comp.Gen Map → Nat → Nat} {k : (Nat → Bool) → CMS Map α} {J : α → GenSf Map → Prop}
    (h : ∀ f, kurT GenSf.g I P ri (k f) Q ro D (softX Rq) J) :
    kurT GenSf.g I P ri (withSoft k) Q ro D (softX Rq) J :=
  fun s x s' p e => h s.isSoft s x s' p e

theorem rbs_withSoft {α : Type} {D : Comp.Gen Map → Nat → Nat} {k : (Nat → Bool) → CMS Map α} (h : ∀ f, RBS I (k f) D Rq) :
    RBS I (withSoft k) D Rq :=
  kurs_withSoft h

/-- **A step that leaves the `Gen` part as it is** and keeps `I` (`hi`; track O32: `I` reads the soft
map too). -/
theorem kurs_same {α : Type} {P : GenSf Map → Prop} {ri : List Nat} {Q : α → GenSf Map → Prop}
    {ro : α → List Nat} {m : CMS Map α} (h : ∀ s x s', m s = some (x, s') → s'.g = s.g)
    (hq : ∀ s x s', P s → m s = some (x, s') → Q x s')
    (hc : ∀ s x s', m s = some (x, s') → ∀ y, (Rq s'.soft).count y + (ro x).count y ≤ (Rq s.soft).count y + ri.count y)
    {D : Comp.Gen Map → Nat → Nat} (hi : KeepI GenSf.g I P ri m D (softX Rq)) :
    kurT GenSf.g I P ri m Q ro D (softX Rq) := by
  intro s x s' p e
  have hg := h s x s' e
  refine ⟨by rw [hg]; exact Nat.le_refl _, by rw [hg]; exact Nat.le_refl _, fun y => ?_, hq s x s' p e,
    hi s x s' p e⟩
  have := hc s x s' e y
  show D s'.g y + (Rq s'.soft).count y + _ ≤ D s.g y + (Rq s.soft).count y + _ + fr s.g.re s'.g.re y
  rw [hg]; omega

/-- A step that leaves the state as it is. -/
theorem rbs_same {α : Type} {D : Comp.Gen Map → Nat → Nat} {m : CMS Map α} (h : ∀ s x s', m s = some (x, s') → s' = s) : RBS I m D Rq :=
  kurs_same (fun s x s' e => by rw [h s x s' e]) (fun _ _ _ _ _ => trivial)
    (fun s x s' e y => by rw [h s x s' e]; simp)
    fun s x s' _ e i _ => by rw [h s x s' e]; exact i

theorem rbs_get {D : Comp.Gen Map → Nat → Nat} : RBS I (get : CMS Map (GenSf Map)) D Rq :=
  rbs_same fun s x s' e => by cases e; rfl

/-- **A step of `CM` that makes no parameter**: it keeps every per-block clause that a block with no
parameter meets (`BTrip`, `TotInvGen.lean`; `QM` steps, `+emit` of such a block, the emitters there). -/
abbrev NP {α : Type} (m : CM Map α) : Prop := ∀ PB : List Nat → Termin → Prop, (∀ f, PB [] f) → BTrip id PB m

theorem np_qm {α : Type} {m : CM Map α} (h : QM m) : NP m := fun _ _ => BTrip.quiet (QuietOn.ofQM h)

theorem np_emit {b : Blob} (hb : b.par = []) : NP (emit (Map := Map) b) :=
  fun _ h0 => BTrip.emit' (by rw [hb]; exact h0 _)

/-- The jumps of an emitted block pass nothing: `jmp0`s, or jumps `NoA` in the context. -/
macro "nc_jmps" : tactic => `(tactic| (intro j hj; simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj <;>
  first | (subst hj; first | rfl | assumption) | (rcases hj with hj | hj <;> subst hj <;> first | rfl | assumption)))

/-- **A jump that passes nothing** (track O42): the jump class of the soft run (`GoalJ NoA` is
`GoalNoArgs`, `RunJ NoA` is `RunNoArgs`, `RunAsserts.lean`). -/
abbrev NoA (j : Jmp) : Prop := j.args = []

/-- **A step of `CM` whose new blocks have no parameter and whose jumps pass nothing** (track C2's
`NPJ`): it keeps every per-block clause that such a block meets. -/
abbrev NPJ {α : Type} (m : CM Map α) : Prop :=
  ∀ PB : List Nat → Termin → Prop, (∀ f, (∀ j ∈ getJmps f, NoA j) → PB [] f) → BTrip id PB m

theorem rb_idM : RB (Map := Map) (idM : CM Map Nat) := fun g x g' e => by
  cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem rb_getCond : RB (Map := Map) (getCond : CM Map (Map (Nat × List Nat))) := fun g x g' e => by
  cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem rb_liftO {α : Type} (x : Option α) : RB (Map := Map) (liftO x : CM Map α) := fun g a g' e => by
  unfold liftO at e
  obtain ⟨b, -, e⟩ := Option.map_eq_some_iff.mp e
  cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- `+id` and the read of `cond` keep `cond` (track K1). -/
theorem kc_idM : KC (idM : CM Map Nat) := ⟨fun _ _ _ e => by cases e; rfl⟩

theorem kc_getCond : KC (getCond : CM Map (Map (Nat × List Nat))) := ⟨fun _ _ _ e => by cases e; rfl⟩

/-- **`cond` changes only at the registers a step allocates** (track C9z, U12's ask (i)): every run of `m` grows `re`
and keeps the entry of `cond` at every register below the old `re` (`CondFresh`, `CompUnproxy.lean`).  So a key of the
start's `cond` below its `re` (`CondBelow`) keeps its VALUE (`CondFresh.get_lt`), not only its being a key
(`TieKeep.cond`).  The one neutral writer of `cond` is `+proxy`, at the fresh register `re` (`proxy_condFresh`); every
other neutral step keeps `cond` (`KC`) and grows `re` (`RB`): `CFM.ofKC`.  A field of `NC` (`NC.cf`). -/
def CFM {α : Type} (m : CM Map α) : Prop := ∀ (g : Comp.Gen Map) x g', m g = some (x, g') → CondFresh g g'

namespace CFM

theorem ofKC {α : Type} {m : CM Map α} (hk : KC m) (hr : RB (Map := Map) m) : CFM m :=
  fun g x g' e => condFresh_of_eq (hr g x g' e).1 (hk.keep g x g' e)

theorem bindE {α β : Type} {m : CM Map α} {f : α → CM Map β} {E : α → Prop} (hm : CFM m)
    (he : ∀ g x g', m g = some (x, g') → E x) (hf : ∀ a, E a → CFM (f a)) : CFM (m >>= f) := by
  intro g x g' e
  obtain ⟨a, g1, e1, e2⟩ := bind_some e
  exact (hm g a g1 e1).trans (hf a (he g a g1 e1) g1 x g' e2)

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : CFM m) (hf : ∀ a, CFM (f a)) : CFM (m >>= f) :=
  bindE (E := fun _ => True) hm (fun _ _ _ _ => trivial) fun a _ => hf a

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : CM Map α} (ha : CFM a) (hb : CFM b) :
    CFM (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem fail {α : Type} : CFM (fun _ => Option.none : CM Map α) := fun _ _ _ e => by cases e

theorem proxy' (r o : Nat) : CFM (proxy r o : CM Map Nat) := fun _ _ _ e => (proxy_condFresh e).2.2.2.2.1

end CFM

/-- **The neutral class** (track O42): the steps of `CM` that `KUStepsI.neutral` admits, i.e. the
neutral steps the run makes, each proved in the class ONCE below (`NC.re'` .. `nc_runLC_n1`).  Its
one field so far is track C2's `NPJ` (new blocks have no parameter and their jumps pass nothing); a
clause that every neutral step meets (`cond` kept below `re`, for the req fact) is added here as a
field and proved at those lemmas, not at their use sites. -/
structure NC {α : Type} (m : CM Map α) : Prop where
  npj : NPJ m
  /-- (track C9b) the old blocks keep their parameters and ends, the new ones pass nothing
  (`Raw.FreshNJ`): what `DPV` needs of a neutral step (`downParV_freshNJ`). -/
  fnj : Raw.FreshNJ m
  /-- (track C9f) every op definition stays one and every key of `cond` stays a key (`TieGrow`): what the
  `%mean` invariant `MI` (`MeanRun.lean`) reads of a neutral step. -/
  tg : TieGrow m
  /-- (track C9r, U7's ask) the step reads no block's body (`SimM`, `CompSimBody.lean`): what a whole-run
  `BodyKeep` reads of a neutral step (`bodyKeep_ofSim` with `fnj`). -/
  sim : SimM m
  /-- (track C9z, U12's ask (i)) `cond` changes only at the registers the step allocates (`CFM`): every entry below the
  old `re` keeps its value. -/
  cf : CFM m

/-- A neutral step makes no parameter. -/
theorem NC.np {α : Type} {m : CM Map α} (h : NC m) : NP m := fun PB h0 => h.npj PB fun f _ => h0 f

/-- The old hypothesis of the emitters: every block with no parameter (`J := fun _ => True`). -/
theorem np_h0 {PB : List Nat → Termin → Prop} (h0 : ∀ f, PB [] f) :
    ∀ f, (∀ j ∈ getJmps f, (fun _ => True) j) → PB [] f := fun f _ => h0 f

theorem NC.ofQM {α : Type} {m : CM Map α} (h : QM m) (t : TieGrow m) (s : SimM m) (c : CFM m) : NC m :=
  ⟨fun _ _ => BTrip.quiet (QuietOn.ofQM h), Raw.FreshNJ.ofQM h, t, s, c⟩

theorem NC.emit' {b : Blob} (hb : b.par = []) (hj : ∀ j ∈ getJmps b.fin, NoA j) : NC (emit (Map := Map) b) :=
  ⟨fun _ h0 => BTrip.emit' (by rw [hb]; exact h0 _ hj), Raw.FreshNJ.emit' hj, tieGrow_emit b, SimM.emit' b,
    CFM.ofKC (KC.emit' b) (rb_emit b)⟩

/-- `+emit` of a block with no parameter and no jump, or a hop to a `jmp0`. -/
theorem NC.emit0 {b : Blob} (hb : b.par = []) (hj : getJmps b.fin = [] ∨ ∃ o, getJmps b.fin = [jmp0 o]) :
    NC (emit (Map := Map) b) :=
  NC.emit' hb fun j h => by
    rcases hj with e | ⟨o, e⟩ <;> rw [e] at h
    · cases h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; rfl

theorem NC.bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : NC m) (hf : ∀ a, NC (f a)) : NC (m >>= f) :=
  ⟨fun PB h0 => BTrip.bind' (hm.npj PB h0) fun a => (hf a).npj PB h0, Raw.FreshNJ.bind' hm.fnj fun a => (hf a).fnj,
    TieGrow.bind' hm.tg hm.fnj fun a => (hf a).tg, SimM.bind' hm.sim fun a => (hf a).sim,
    CFM.bind' hm.cf fun a => (hf a).cf⟩

/-- A bind whose continuation is neutral at the products the first step returns. -/
theorem NC.bindE {α β : Type} {m : CM Map α} {f : α → CM Map β} {E : α → Prop} (hm : NC m)
    (he : ∀ g x g', m g = some (x, g') → E x) (hf : ∀ a, E a → NC (f a)) : NC (m >>= f) :=
  ⟨fun PB h0 => ⟨fun g x g' A _ e => by
    simp only [bind, StateT.bind] at e
    obtain ⟨⟨a, g1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
    exact ((hf a (he g a g1 e1)).npj PB h0).run g1 x g' ((hm.npj PB h0).run g a g1 A trivial e1).1 trivial e2⟩,
    Raw.FreshNJ.bindE hm.fnj he fun a h => (hf a h).fnj, TieGrow.bindE hm.tg hm.fnj he fun a h => (hf a h).tg,
    ⟨fun bd g g' x g2 hs e => by
      rw [bind_apply] at e
      obtain ⟨⟨a, g1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨g1', f1, s1⟩ := hm.sim.sim bd g g' a g1 hs e1
      obtain ⟨g2', f2, s2⟩ := (hf a (he g a g1 e1)).sim.sim bd g1 g1' x g2 s1 e2
      exact ⟨g2', by rw [bind_apply, f1]; exact f2, s2⟩⟩,
    CFM.bindE hm.cf he fun a h => (hf a h).cf⟩

theorem NC.ite' {α : Type} (c : Prop) [Decidable c] {a b : CM Map α} (ha : NC a) (hb : NC b) : NC (if c then a else b) :=
  ⟨fun PB h0 => BTrip.ite' c (ha.npj PB h0) (hb.npj PB h0), Raw.FreshNJ.ite' c ha.fnj hb.fnj, TieGrow.ite' c ha.tg hb.tg,
    SimM.ite' c ha.sim hb.sim, CFM.ite' c ha.cf hb.cf⟩

theorem NC.fail {α : Type} : NC (fun _ => Option.none : CM Map α) :=
  ⟨fun _ _ => BTrip.fail, fun _ _ _ _ h => (by cases h), TieGrow.fail, SimM.fail, CFM.fail⟩

theorem NC.re' : NC (re : CM Map Nat) := NC.ofQM QM.re' TieGrow.re' SimM.re' (CFM.ofKC KC.re' rb_re)
theorem NC.pure' {α : Type} (a : α) : NC (pure a : CM Map α) := NC.ofQM (QM.pure' a) (TieGrow.pure' a) (SimM.pure' a)
  (CFM.ofKC (KC.pure' a) (rb_pure a))
theorem NC.setTag' (o : Nat) (region : List Nat) : NC (setTag o region : CM Map Unit) :=
  NC.ofQM (QM.setTag' o region) (TieGrow.setTag' o region) (SimM.setTag' o region)
    (CFM.ofKC (KC.setTag' o region) (rb_setTag o region))
theorem NC.liftO' {α : Type} (x : Option α) : NC (liftO x : CM Map α) :=
  NC.ofQM (QM.liftO' x) (TieGrow.liftO' x) (SimM.liftO' x) (CFM.ofKC (KC.liftO' x) (rb_liftO x))
theorem NC.addOps' (o : Nat) (A : List Pole) : NC (addOps o A : CM Map Unit) :=
  NC.ofQM (QM.addOps' o A) (tieGrow_addOps o A) (SimM.addOps' o A) (CFM.ofKC (KC.addOps' o A) (rb_addOps o A))
theorem NC.idM' : NC (idM : CM Map Nat) := NC.ofQM QM.idM' TieGrow.idM' SimM.idM' (CFM.ofKC kc_idM rb_idM)
theorem NC.getCond' : NC (getCond : CM Map (Map (Nat × List Nat))) := NC.ofQM QM.getCond' TieGrow.getCond' SimM.getCond'
  (CFM.ofKC kc_getCond rb_getCond)
theorem NC.proxy' (r o : Nat) : NC (proxy r o : CM Map Nat) := NC.ofQM (QM.proxy' r o) (tieGrow_proxy r o) (SimM.proxy' r o) (CFM.proxy' r o)

/-- **A step that keeps `RG`** from every state (track C9c).  The goal-stack run's steps that keep the
stack meet it (`NCR`): a `DI` that holds `RG` cannot follow every `NC` step (a new block may hop to a
label with parameters, or two new blocks may jump to each other). -/
def RGK {α : Type} (m : CM Map α) : Prop := ∀ g x g', RG g → m g = some (x, g') → RG g'

theorem RGK.ofQM {α : Type} {m : CM Map α} (h : QM m) : RGK m :=
  fun _ _ _ R e => (rg_quiet (T := fun _ => True) R (h.q _ _ _ e)).1

theorem RGK.ofTrip {α : Type} {T A : Nat → Prop} {Q : α → Comp.Gen Map → Prop} {m : CM Map α}
    (h : GTrip id T A (fun _ => True) m Q) : RGK m := fun g x g' R e => (h.run g x g' R trivial e).1

/-- **The neutral class of the goal-stack run** (track C9c): the `NC` steps that keep `RG`, the class of
`KUStepsG.same`. -/
abbrev NCR {α : Type} (m : CM Map α) : Prop := NC m ∧ RGK m

theorem NCR.ofQM {α : Type} {m : CM Map α} (h : QM m) (t : TieGrow m) (s : SimM m) (c : CFM m) : NCR m :=
  ⟨NC.ofQM h t s c, RGK.ofQM h⟩

theorem rgk_oo : RGK (oo : CM Map Nat) :=
  RGK.ofTrip (hr_oo (T := fun _ => True) (A := fun _ => False) (P := fun _ => True) fun _ _ _ _ => trivial)

theorem rgk_doneBlocks : RGK (doneBlocks : CM Map (Nat × Nat)) :=
  RGK.ofTrip (hr_doneBlocks (T := fun _ => True) (A := fun _ => False) (P := fun _ => True) fun _ _ _ _ => trivial)

/-- **Where `+forl` joins after `+collapse-lazy-atom`** (track C9c): at the goal's target, or at a block
with no parameter (the bomb block `+collapse-head` makes), or the state drops. -/
def ForlAt (o : Nat) (th : Jmp) (g : Comp.Gen Map) : Prop :=
  o = th.there ∨ g.drop = true ∨ ∃ b, HoonMap.get g.blocks o = some b ∧ b.par = []

theorem forlAt_quiet {o : Nat} {th : Jmp} {g g' : Comp.Gen Map} (h : ForlAt o th g) (ho : o < g.bo) (q : Quiet g g') :
    ForlAt o th g' := by
  rcases h with h | h | ⟨b, hb, hp⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (by rw [q.1.drop]; exact h))
  · obtain ⟨b', h1, h2, -⟩ := q.1.keep o b ho hb
    exact Or.inr (Or.inr ⟨b', h1, by rw [h2, hp]⟩)

/-- `+collapse-head` returns the goal's target, or a label below `bo` that holds a block with no parameter
(unless the state drops). -/
theorem collapseHead_forlAt {ned : Need} {there : Nat} {th : Jmp} (ht : there = th.there) {g g' : Comp.Gen Map}
    {x : Nat × Nat} (e : collapseHead (Map := Map) ned there g = some (x, g')) : x.2 = th.there ∨ (ForlAt x.2 th g' ∧ x.2 < g'.bo) := by
  have em : ∀ {g1 g2 : Comp.Gen Map} {o : Nat}, (emit ⟨[], [], Termin.bom Option.none⟩ : CM Map Nat) g1 = some (o, g2) →
      ForlAt o th g2 ∧ o < g2.bo := fun {g1 g2 o} e1 => by
    rw [emit_apply] at e1
    cases e1
    refine ⟨?_, by simp [Gen.emitted]⟩
    cases hd : g1.drop
    · exact Or.inr (Or.inr ⟨_, emitted_get g1 _ hd, rfl⟩)
    · exact Or.inr (Or.inl (by simp [Gen.emitted, hd]))
  unfold collapseHead at e
  split at e
  · cases e; exact Or.inl ht
  · obtain ⟨r, g1, -, e⟩ := bind_some e
    cases e; exact Or.inl ht
  · obtain ⟨r, g1, -, e⟩ := bind_some e
    obtain ⟨o, g2, e2, e⟩ := bind_some e
    cases e; exact Or.inr (em e2)
  · obtain ⟨o, g2, e2, e⟩ := bind_some e
    cases e; exact Or.inr (em e2)

/-- **`+collapse-lazy-atom` returns a label where `+forl` may join** (track C9c, `ForlAt`). -/
theorem collapseLazyAtomLS_forlAt {nex : NextL S} {s s' : GenSf Map} {x : Option (Nat × Nat)}
    (e : collapseLazyAtomLS (Map := Map) nex s = some (x, s')) : ∀ p, x = some p → ForlAt p.2 nex.th s'.g := by
  intro p hp
  unfold collapseLazyAtomLS at e
  split at e
  · simp at e
  split at e
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1] at hp; cases hp
  obtain ⟨ned, s1, e1, e⟩ := stateT_bind_some e
  obtain ⟨⟨r, o⟩, s2, e2, e⟩ := stateT_bind_some e
  unfold Comp.liftS at e2
  obtain ⟨⟨a2, g2⟩, e2', h2⟩ := Option.map_eq_some_iff.mp e2
  clear e2
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  have hh := collapseHead_forlAt rfl e2'
  obtain ⟨s3, s4, e3, e⟩ := stateT_bind_some e
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Option.some.injEq, Prod.mk.injEq] at e3
  obtain ⟨rfl, rfl⟩ := e3
  have fin : ∀ g' : Comp.Gen Map, Quiet g2 g' → ForlAt o nex.th g' := fun g' q => by
    rcases hh with h | ⟨h, ho⟩
    · exact Or.inl h
    · exact forlAt_quiet h ho q
  split at e
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    cases hp; exact fin _ (Quiet.refl _)
  · obtain ⟨u, s5, e5, e⟩ := stateT_bind_some e
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    cases hp
    exact fin _ ((qs_walkLazyS (fun o s => qs_collapseGateS _ _ _ _) _ _).q _ _ _ e5)
/-- A tree with no need holds no register (track CU5). -/
theorem sarR_noneEq {l : Lazy S} (h : noneEquivalentL l = true) : sarR l = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun y hy => ?_
  unfold sarR at hy
  rcases List.mem_append.mp hy with hy | hy
  · rw [(noneEq_sure h).1] at hy; exact absurd hy (by simp [flattenNeed])
  · unfold regsL at hy
    obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hy
    rw [(noneEq_sure (noneEq_entries l h e he)).1] at hm; exact absurd hm (by simp [flattenNeed])

/-- **`+collapse-lazy-atom` answering nothing keeps the state** (track CU5, CALC-COL): it answers `~` only at a tree
with no need (so with no register: the second half, for the narrowed `tail`), before any write. -/
theorem collapseLazyAtomLS_none {nex : NextL S} {s s' : GenSf Map}
    (e : collapseLazyAtomLS (Map := Map) nex s = some (Option.none, s')) : s' = s ∧ sarR nex.laz = [] := by
  unfold collapseLazyAtomLS at e
  split at e
  · simp at e
  split at e
  · rename_i hn
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨e.2.symm, sarR_noneEq hn⟩
  obtain ⟨ned, s1, e1, e⟩ := stateT_bind_some e
  obtain ⟨⟨r, o⟩, s2, e2, e⟩ := stateT_bind_some e
  obtain ⟨s3, s4, e3, e⟩ := stateT_bind_some e
  split at e
  · simp [pure, StateT.pure] at e
  · obtain ⟨u, s5, e5, e⟩ := stateT_bind_some e
    simp [pure, StateT.pure] at e

theorem nc_sureRequireLook (s : Sure S) : NC (sureRequireLook s : CM Map Need) :=
  NC.ofQM (qm_sureRequireLook s) (tieGrow_sureRequireLook s) (simM_sureRequireLook s)
    (CFM.ofKC (kc_sureRequireLook s) (kus_sureRequireLook s))
theorem nc_kernLoop (r : Nat) (ned : Need) (ops : List Pole) : NC (kernLoop r ned ops : CM Map (List Pole)) :=
  NC.ofQM (qm_kernLoop r ned ops) (tieGrow_kernLoop r ned ops) (simM_kernLoop r ned ops)
    (CFM.ofKC (kc_kernLoop r ned ops) (kuc_kernLoop r ned ops))

/-! The emitters of `TotInvGen.lean` in the class: a hop to the goal's jump is neutral when that jump
passes nothing. -/

theorem nc_splitL (nex : NextL S) (hj : NoA nex.th) : NC (splitL nex : CM Map (Lazy S × Lazy S × Nat)) := by
  unfold splitL; exact NC.bind' (NC.emit' rfl (by nc_jmps)) fun o =>
    NC.bind' (NC.ofQM (qm_splitLoop _ _) (tieGrow_splitLoop _ _) (simM_splitLoop _ _)
      (CFM.ofKC (kc_splitLoop _ _) (rb_of (kusLoop _ _)))) fun x => by rcases x with ⟨_, _⟩; exact NC.pure' _
theorem nc_intoL (nex : NextL S) (axe : Nat) (hj : NoA nex.th) : NC (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) := by
  unfold intoL; exact NC.bind' (NC.emit' rfl (by nc_jmps)) fun o =>
    NC.bind' (NC.ofQM (qm_intoLoopL _ _ _) (tieGrow_intoLoopL _ _ _) (simM_intoLoopL _ _ _)
      (CFM.ofKC (kc_intoLoopL _ _ _) (rb_of (kus_loopL _ _ _)))) fun x => by rcases x with ⟨_, _⟩; exact NC.pure' _
/-- `+copy`'s loop grows `re` (`frame_copyLazyL`) and keeps `bo` (`qm_copyLazyL`) (track C9z, for `CFM`). -/
theorem rb_copyLazyL (o : Nat) (a b : Lazy S) : RB (Map := Map) (copyLazyL o a b : CM Map (Lazy S)) := fun g c g' e =>
  ⟨(frame_copyLazyL o a b (fun _ => True) g g' c e (fun _ _ => trivial) (fun _ _ => trivial)).1.1,
    Nat.le_of_eq ((qm_copyLazyL o a b).q g c g' e).2.symm⟩

theorem nc_copyL (first : NextL S) (second : Lazy S) (hj : NoA first.th) : NC (copyL first second : CM Map (NextL S)) := by
  unfold copyL; exact NC.bind' (NC.emit' rfl (by nc_jmps)) fun o =>
    NC.bind' (NC.ofQM (qm_copyLazyL _ _ _) (tieGrow_copyLazyL _ _ _) (simM_copyLazyL _ _ _)
      (CFM.ofKC (kc_copyLazyL _ _ _) (rb_copyLazyL _ _ _))) fun _ => NC.pure' _
theorem nc_pastL (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (hj : NoA nex.th) :
    NC (pastL cod nex nom region : CM Map (NextL S)) := by
  unfold pastL
  split
  · exact NC.pure' _
  · split
    · exact NC.fail
    · exact NC.pure' _
    · exact NC.bind' (NC.emit' rfl (by nc_jmps)) fun o => NC.bind' (NC.setTag' _ _) fun _ => NC.pure' _
theorem nc_lazyBound (nex : NextL S) (region : List Nat) (hj : NoA nex.th) : NC (lazyBound nex region : CM Map (NextL S)) := by
  unfold lazyBound; exact NC.bind' (NC.emit' rfl (by nc_jmps)) fun o =>
    NC.bind' (NC.setTag' _ _) fun _ => NC.ite' _ (NC.pure' _) NC.fail
theorem nc_simpleNextL (goal : CGoalL S) (hg : GoalJ NoA goal) : NC (simpleNextL goal : CM Map (NextL S)) := by
  cases goal with
  | next laz th => exact NC.pure' _
  | done => exact NC.bind' NC.re' fun _ => NC.bind' (NC.emit' rfl (by nc_jmps)) fun _ => NC.pure' _
  | pick z o =>
    have hz : NoA z := hg z (by simp [goalJmps])
    have ho : NoA o := hg o (by simp [goalJmps])
    exact NC.bind' NC.re' fun _ => NC.bind' (NC.emit' rfl (by nc_jmps)) fun _ => NC.pure' _
theorem nc_bombL (miss : Option Nat) : NC (bombL miss : CM Map (NextL S)) := by
  unfold bombL; exact NC.bind' (NC.emit' rfl (by nc_jmps)) fun _ => NC.pure' _

/-! ### Jump facts of products (track O45) -/

/-- `GoalJ NoA` is `GoalNoArgs` (`RunAsserts.lean`). -/
theorem goalJ_noA_iff {goal : CGoalL S} : GoalJ NoA goal ↔ GoalNoArgs goal := by
  cases goal <;> simp [GoalJ, goalJmps, GoalNoArgs, NoA]

/-- `RunNoArgs` (`runLCS2_args`) gives `RunJ NoA`. -/
theorem runJ_noA {σ : Type} {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} (h : RunNoArgs rp) : RunJ NoA rp :=
  fun goal region s x s' hg e => h goal region (goalJ_noA_iff.mp hg) s x s' e

/-- `RunJ` at one goal, as `Ends`. -/
theorem RunJ.ends {σ : Type} {Jx : Jmp → Prop} {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} (h : RunJ Jx rp)
    {goal : CGoalL S} (region : List Nat) (hg : GoalJ Jx goal) : Ends (fun x : NextL S => Jx x.th) (rp goal region) :=
  fun s x s' e => h goal region s x s' hg e

theorem GoalJ.th {Jx : Jmp → Prop} {laz : Lazy S} {th : Jmp} (h : GoalJ Jx (CGoalL.next laz th)) : Jx th :=
  h th (List.mem_singleton_self _)

theorem goalJ_pick_iff {Jx : Jmp → Prop} {z o : Jmp} : GoalJ (S := S) Jx (CGoalL.pick z o) ↔ Jx z ∧ Jx o := by
  simp [GoalJ, goalJmps]

theorem noA_jmp0 (o : Nat) : NoA (jmp0 o) := rfl

theorem goalJ_done {Jx : Jmp → Prop} : GoalJ (S := S) Jx CGoalL.done := fun _ h => by simp [goalJmps] at h

theorem goalJ_jmp0 {laz : Lazy S} {o : Nat} : GoalJ NoA (CGoalL.next laz (jmp0 o)) := goalJ_next rfl

theorem goalJ_pick0 {y n : Nat} : GoalJ NoA (CGoalL.pick (S := S) (jmp0 y) (jmp0 n)) := goalJ_pick_iff.mpr ⟨rfl, rfl⟩

theorem nc_doneBlocks : NC (doneBlocks : CM Map (Nat × Nat)) := by
  unfold doneBlocks
  exact NC.bind' NC.re' fun _ => NC.bind' NC.re' fun _ =>
    NC.bind' (NC.emit' rfl (by nc_jmps)) fun _ => NC.bind' (NC.emit' rfl (by nc_jmps)) fun _ => NC.pure' _

/-- **The ops a step adds, in a per-block class** (track C15, C10 4 (a)): every block after `m` is the block before, or
the block before with ops `A` put in front (`+add-ops`) where `K g o A`, or a new block whose body meets `K g o`; `K`
read at the state `g` before the step and the block's label `o`. -/
def AddOk (K : Comp.Gen Map → Nat → List Pole → Prop) {α : Type} (m : CM Map α) : Prop :=
  ∀ g x g', m g = some (x, g') → ∀ o b', HoonMap.get g'.blocks o = some b' →
    HoonMap.get g.blocks o = some b' ∨
    (∃ b A, HoonMap.get g.blocks o = some b ∧ b' = { b with body := A ++ b.body } ∧ K g o A) ∨
    (HoonMap.get g.blocks o = Option.none ∧ K g o b'.body)

/-- **The neutral class at a per-block class** (track C15): `X` at the default `none`, `X ∧ AddOk K m` at `some K`. -/
@[reducible] def OkAdd {α : Type} : Option (Comp.Gen Map → Nat → List Pole → Prop) → CM Map α → Prop → Prop
  | none, _, X => X
  | some K, m, X => X ∧ AddOk K m

/-- **The steps the run puts through `same` / `sameS`** (track C16, O51w 3): `+re`, `+id`, `getCond`, `+set-tag`,
`+need-ord-alloc-regs` and `doneBlocks`.  Every call of `KUStepsG.same` / `KUStepsGS.sameS` in the run lemmas (`kurs_runCn`,
`kur_runHAdd`, their cases) is at one of them (`ncrh_re`, ...), so the class of `same` may be narrowed to them (`NCRh`'s
switch `Ns`): a family that follows only some steps (`DFG`: O51w's `NeuDF`, which `NCR` does not give) then has an
instance. -/
inductive SameStep : {α : Type} → CM Map α → Prop where
  | ofRe : SameStep (re : CM Map Nat)
  | ofIdM : SameStep (idM : CM Map Nat)
  | ofGetCond : SameStep (getCond : CM Map (Map (Nat × List Nat)))
  | ofSetTag (o : Nat) (region : List Nat) : SameStep (setTag o region : CM Map Unit)
  | ofNeedOrd (ord : NeedOrd) : SameStep (needOrdAllocRegs ord : CM Map Need)
  | ofDoneBlocks : SameStep (doneBlocks : CM Map (Nat × Nat))

/-- **The narrowing to the run's own steps** (track C16): `X` at the default `false`, `X ∧ SameStep m` at `true`. -/
@[reducible] def NsAnd {α : Type} : Bool → CM Map α → Prop → Prop
  | false, _, X => X
  | true, m, X => X ∧ SameStep m

/-- `NsAnd` from the class and the step's membership (track C16). -/
theorem nsAnd_of {Ns : Bool} {α : Type} {m : CM Map α} {X : Prop} (h : X) (hs : SameStep m) : NsAnd Ns m X := by
  cases Ns
  · exact h
  · exact ⟨h, hs⟩

/-- **The neutral class at the hint switch `Hh`** (track C9u): at `true` (the default) `NCR`, as before; at
`false` also no trace-hint op made (`KeepSt` of `NoTr`), so that a family that says "no block has a trace-hint
op" can follow every step `KUStepsG.same` admits (`NCR` has `+add-ops` of any ops).  `NCRh true m` unfolds to
`NCR m`, so an instance at the default needs no edit.  Track C10 (HT2 7.1 (i)): at an op class `Op = some P`
(default `none`, the old forms) every op of every block stays in `P` (`KeepSt` of `OpsIn P`), so that a family
about block contents (`NoFrame` ops for the trace bracket) can follow the class.  Track C11 (U13 7.2, U14 7.2): at
the switch `Kc = true` (default `false`, the old forms) also `cond` kept (`KC`), so that `same` admits no
`cond` writer (a standalone `+proxy`); `NCRh Hh m Op true` unfolds to `NCRh Hh m Op ∧ KC m`.  Track C15 (H15 7.1 (i)):
at a per-block class `Ok = some K` (default `none`, the old forms) also the ops the step adds meet `K` at the state
before it (`AddOk`, `OkAdd`); the per-op class `Op = some P` is the instance `K = opsK P` (`ncrh_opsK`).  Track C16 (O51w 3): at the
switch `Ns = true` (default `false`, the old forms) also one of the run's own steps (`SameStep`, `NsAnd`). -/
def NCRh (Hh : Bool) {α : Type} (m : CM Map α) (Op : Option (Pole → Prop) := Option.none) (Kc : Bool := false)
    (Ok : Option (Comp.Gen Map → Nat → List Pole → Prop) := Option.none) (Ns : Bool := false) : Prop :=
  NsAnd Ns m (OkAdd Ok m (match Kc with
  | false => match Op with
    | Option.none => match Hh with
      | true => NCR m
      | false => NCR m ∧ KeepSt (fun g => NoTr g.blocks) m
    | some P => NCR m ∧ KeepSt (fun g => OpsIn P g.blocks) m
  | true => (match Op with
    | Option.none => match Hh with
      | true => NCR m
      | false => NCR m ∧ KeepSt (fun g => NoTr g.blocks) m
    | some P => NCR m ∧ KeepSt (fun g => OpsIn P g.blocks) m) ∧ KC m))

/-- `NCRh` at the switch `Kc = true` is the old class and `KC` (track C11). -/
theorem ncrh_kc_iff {Hh : Bool} {Op : Option (Pole → Prop)} {α : Type} {m : CM Map α} :
    NCRh Hh m Op true ↔ NCRh Hh m Op ∧ KC m := Iff.rfl

/-- `NCRh` at any switch gives the old class (track C11; track C15: at any per-block class too). -/
theorem NCRh.base {Hh : Bool} {Op : Option (Pole → Prop)} {Kc : Bool} {Ok : Option (Comp.Gen Map → Nat → List Pole → Prop)}
    {Ns : Bool} {α : Type} {m : CM Map α} (h : NCRh Hh m Op Kc Ok Ns) : NCRh Hh m Op := by
  have h0 : NCRh Hh m Op Kc Ok := by
    cases Ns
    · exact h
    · exact h.1
  have h' : NCRh Hh m Op Kc := by
    cases Ok
    · exact h0
    · exact h0.1
  cases Kc
  · exact h'
  · exact h'.1

theorem NCRh.ncr {Hh : Bool} {Op : Option (Pole → Prop)} {Kc : Bool} {Ok : Option (Comp.Gen Map → Nat → List Pole → Prop)}
    {Ns : Bool} {α : Type} {m : CM Map α} (h : NCRh Hh m Op Kc Ok Ns) : NCR m := by
  have h := h.base
  cases Op
  · cases Hh
    · exact h.1
    · exact h
  · exact h.1

/-- **The per-op class from the per-block one** (track C15): the ops a step adds at `opsK P` keep every op in `P`. -/
theorem addOk_opsIn {P : Pole → Prop} {α : Type} {m : CM Map α} (h : AddOk (opsK P) m) :
    KeepSt (fun g => OpsIn P g.blocks) m := by
  intro g x g' hg e o b' hb' op hop
  rcases h g x g' e o b' hb' with h1 | ⟨b, A, hb, rfl, hA⟩ | ⟨_, hK⟩
  · exact hg o b' h1 op hop
  · rcases List.mem_append.mp hop with h2 | h2
    · exact hA op h2
    · exact hg o b hb op h2
  · exact hK op hop

/-- **The per-op class is an instance of the per-block one** (track C15): the neutral class at `Ok = some (opsK P)`
gives it at `Op = some P`. -/
theorem ncrh_opsK {Hh : Bool} {Op : Option (Pole → Prop)} {Kc : Bool} {P : Pole → Prop} {α : Type} {m : CM Map α}
    (h : NCRh Hh m Op Kc (some (opsK P))) : NCRh Hh m (some P) Kc := by
  have k := addOk_opsIn h.2
  have n := h.ncr
  cases Kc
  · exact ⟨n, k⟩
  · exact ⟨⟨n, k⟩, h.1.2⟩

/-- **`NCRh` from `NCR`, the ops kept in the class** (track C10: `OpsIn (OpR Hh Op)`; `NoTr` is its instance at
`false`) **and `cond` kept** (track C11: read at `Kc = true` only). -/
theorem NCR.hh {Hh : Bool} {Op : Option (Pole → Prop)} {Kc : Bool} {α : Type} {m : CM Map α} (h : NCR m)
    (k : KeepSt (fun g => OpsIn (OpR Hh Op) g.blocks) m) (c : KC m) : NCRh Hh m Op Kc := by
  have b : NCRh Hh m Op := by
    cases Op
    · cases Hh
      · exact ⟨h, k⟩
      · exact h
    · exact ⟨h, k⟩
  cases Kc
  · exact b
  · exact ⟨b, c⟩

/-- A step that keeps the blocks keeps every op class. -/
theorem keepOps_blocks {P : Pole → Prop} {α : Type} {m : CM Map α} (h : ∀ g x g', m g = some (x, g') → g'.blocks = g.blocks) :
    KeepSt (fun g => OpsIn P g.blocks) m :=
  fun g x g' n e => by show OpsIn P g'.blocks; rw [h g x g' e]; exact n

theorem keepOps_bind {P : Pole → Prop} {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : KeepSt (fun g => OpsIn P g.blocks) m)
    (hf : ∀ a, KeepSt (fun g => OpsIn P g.blocks) (f a)) : KeepSt (fun g => OpsIn P g.blocks) (m >>= f) := by
  intro g x g' n e
  rw [bind_apply] at e
  obtain ⟨⟨a, g1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp e
  exact hf a g1 x g' (hm g a g1 n h1) h2

theorem keepOps_emit {P : Pole → Prop} {b : Blob} (h : ∀ op ∈ b.body, P op) :
    KeepSt (fun g => OpsIn P g.blocks) (emit b : CM Map Nat) := by
  intro g x g' n e
  rw [emit_apply] at e
  cases e
  show OpsIn P (if g.drop then g.blocks else HoonMap.put g.blocks g.bo b)
  split
  · exact n
  · exact opsIn_put n h

/-- An emit of a block with no trace-hint op keeps the class, at `OpBase`. -/
theorem keepOps_emitB {Hh : Bool} {Op : Option (Pole → Prop)} [hO : OpBase Hh Op] {b : Blob} (h : ∀ op ∈ b.body, trOp op = false) :
    KeepSt (fun g => OpsIn (OpR Hh Op) g.blocks) (emit b : CM Map Nat) :=
  keepOps_emit fun op ho => hO.base op (h op ho)

theorem ncrh_re {Hh : Bool} {Op : Option (Pole → Prop)} {Kc : Bool} {Ns : Bool} : NCRh Hh (re : CM Map Nat) Op Kc Option.none Ns :=
  nsAnd_of (m := (re : CM Map Nat)) (X := NCRh Hh (re : CM Map Nat) Op Kc) ((NCR.ofQM QM.re' TieGrow.re' SimM.re' (CFM.ofKC KC.re' rb_re)).hh (keepOps_blocks fun _ _ _ e => by cases e; rfl) KC.re') .ofRe

/-- `+re` in the class `NCR` (the class of a family's neutral steps; track CU1). -/
theorem ncr_re : NCR (re : CM Map Nat) :=
  NCRh.ncr (ncrh_re (Hh := true) (Op := Option.none) (Kc := false) (Ns := false))

theorem ncrh_idM {Hh : Bool} {Op : Option (Pole → Prop)} {Kc : Bool} {Ns : Bool} : NCRh Hh (idM : CM Map Nat) Op Kc Option.none Ns :=
  nsAnd_of (m := (idM : CM Map Nat)) (X := NCRh Hh (idM : CM Map Nat) Op Kc) ((NCR.ofQM QM.idM' TieGrow.idM' SimM.idM' (CFM.ofKC kc_idM rb_idM)).hh (keepOps_blocks fun _ _ _ e => by cases e; rfl) kc_idM) .ofIdM

theorem ncrh_getCond {Hh : Bool} {Op : Option (Pole → Prop)} {Kc : Bool} {Ns : Bool} :
    NCRh Hh (getCond : CM Map (Map (Nat × List Nat))) Op Kc Option.none Ns :=
  nsAnd_of (m := (getCond : CM Map (Map (Nat × List Nat)))) (X := NCRh Hh (getCond : CM Map (Map (Nat × List Nat))) Op Kc) ((NCR.ofQM QM.getCond' TieGrow.getCond' SimM.getCond' (CFM.ofKC kc_getCond rb_getCond)).hh (keepOps_blocks fun _ _ _ e => by cases e; rfl) kc_getCond) .ofGetCond

theorem ncrh_setTag {Hh : Bool} {Op : Option (Pole → Prop)} {Kc : Bool} {Ns : Bool} (o : Nat) (region : List Nat) :
    NCRh Hh (setTag o region : CM Map Unit) Op Kc Option.none Ns :=
  nsAnd_of (m := (setTag o region : CM Map Unit)) (X := NCRh Hh (setTag o region : CM Map Unit) Op Kc) ((NCR.ofQM (QM.setTag' _ _) (TieGrow.setTag' _ _) (SimM.setTag' _ _) (CFM.ofKC (KC.setTag' _ _) (rb_setTag _ _))).hh (keepOps_blocks (setTag_blocks o region)) (KC.setTag' _ _)) (.ofSetTag o region)

theorem ncrh_doneBlocks {Hh : Bool} {Op : Option (Pole → Prop)} {Kc : Bool} {Ns : Bool} [OpBase Hh Op] :
    NCRh Hh (doneBlocks : CM Map (Nat × Nat)) Op Kc Option.none Ns :=
  nsAnd_of (m := (doneBlocks : CM Map (Nat × Nat))) (X := NCRh Hh (doneBlocks : CM Map (Nat × Nat)) Op Kc) (NCR.hh ⟨nc_doneBlocks, rgk_doneBlocks⟩ (by
    unfold doneBlocks
    exact keepOps_bind (keepOps_blocks fun _ _ _ e => by cases e; rfl) fun _ =>
      keepOps_bind (keepOps_blocks fun _ _ _ e => by cases e; rfl) fun _ =>
      keepOps_bind (keepOps_emitB (by simp [trOp])) fun _ => keepOps_bind (keepOps_emitB (by simp [trOp])) fun _ =>
      keepOps_blocks fun _ _ _ e => by cases e; rfl) kc_doneBlocks) .ofDoneBlocks

theorem nc_pastIfL (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (hj : NoA nex.th) :
    NC (pastIfL snd nex nom region : CM Map (NextL S)) := by
  unfold pastIfL
  exact NC.ite' _ (NC.pure' _) (NC.bind' (NC.emit' rfl (by nc_jmps)) fun o => NC.bind' (NC.setTag' _ _) fun _ => NC.pure' _)

/-- `+soft-bond` returns a fresh hop. -/
theorem softBond_noA (nex : NextL S) (region : List Nat) :
    Ends (fun x : NextL S => NoA x.th) (softBond (Map := Map) nex region) := by
  unfold softBond
  refine Ends.bind' fun _ => Ends.bind' fun _ => Ends.bind' fun _ => Ends.bind' fun _ => ?_
  intro s x s' e
  obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
  cases e; rfl

/-- `+fork`'s halves end in fresh hops. -/
theorem forkL_noA (nex : NextL S) (rc : Nat) :
    Ends (fun gg : NextL S × NextL S => NoA gg.1.th ∧ NoA gg.2.th) (forkL nex rc : CM Map (NextL S × NextL S)) := by
  intro g x g' e
  unfold forkL at e
  obtain ⟨o0, g1, -, e⟩ := bind_some e
  obtain ⟨o1, g2, -, e⟩ := bind_some e
  split at e
  · cases e
  · obtain ⟨⟨l0, l1⟩, g3, -, e⟩ := bind_some e
    cases e; exact ⟨rfl, rfl⟩

/-- **A bind with a fact of the first step's product** (`Ends`), given to the continuation. -/
theorem kur_bindE {σ α β : Type} {π : σ → Comp.Gen Map} {Xq : σ → List Nat} {J : σ → Prop} {D : Comp.Gen Map → Nat → Nat} {P : σ → Prop}
    {ri : List Nat} {m : StateT σ Option α} {R : α → σ → Prop} {r1 : α → List Nat} {f : α → StateT σ Option β}
    {Q : β → σ → Prop} {ro : β → List Nat} {E : α → Prop} {J₁ : α → σ → Prop} {J₂ : β → σ → Prop}
    (hm : kurT π J P ri m R r1 D Xq J₁) (he : Ends E m)
    (hf : ∀ a, E a → kurT π (J₁ a) (R a) (r1 a) (f a) Q ro D Xq J₂) : kurT π J P ri (m >>= f) Q ro D Xq J₂ :=
  kur_bind (kur_postE hm fun s x s' _ e => he s x s' e) fun a => kur_preA fun h => hf a h

/-- **`re` and `bo` grow** from the pre-condition, in a step with a count at any measure. -/
theorem kur_rbP {α : Type} {J : Comp.Gen Map → Prop} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α}
    {Q : α → Comp.Gen Map → Prop} {ro : α → List Nat} {D : Comp.Gen Map → Nat → Nat} (h : kurT id J P ri m Q ro D) :
    ∀ g x g', P g → m g = some (x, g') → g.re ≤ g'.re ∧ g.bo ≤ g'.bo :=
  fun g x g' p e => let ⟨l, b, _⟩ := h g x g' p e; ⟨l, b⟩

/-- **The steps of `CM` that keep a state invariant `I`**, lifted by `lf` (track O26; track O32: over
the state `σ` of the lift): every step of the neutral class `NC` (`neutral`, read on the count's
triple; track O42: `NC`, not `NP`, so that `I` may say "new blocks pass nothing"), `+forl` (its join's
parameter is the collapsed register: given distinct and below `re`).  Track G1c: the steps that keep
the goal stack (`KUStepsG.same`); `+fork`, `+fork-sure` and `+sect` change it and are `KUForkI`'s.
`kuStepsI_true` (the count alone); the soft run's bundle is `KUStepsIS`.  Track C9c: two parameters,
the class `C` of the steps `neutral` admits (default `NC`) and a flag `Sk` under which `+forl` is asked
(default `True`); the goal-stack run (`KUStepsG.same`) admits the class `NCR` (its neutral steps keep `RG`)
with `Sk := False`, and asks `+forl` at the top goal (`KUStepsG.forl`), where its target is known. -/
structure KUStepsI (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] {σ : Type}
    (π : σ → Comp.Gen Map) (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) (I : σ → Prop)
    (C : ∀ α : Type, CM Map α → Prop := fun _ m => NC m) (Sk : Prop := True) : Prop where
  neutral : ∀ {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α}, C α m →
    (∀ g x g', P g → m g = some (x, g') → g.re ≤ g'.re ∧ g.bo ≤ g'.bo) → KeepI π I (fun s => P (π s)) ri (lf m)
  forl : Sk → ∀ r o : Nat, KeepI π I (fun _ => True) [r] (lf (forl r o : CM Map (Nat × Nat)))

theorem kuStepsI_true {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    (C : ∀ α : Type, CM Map α → Prop := fun _ m => NC m) (Sk : Prop := True) : KUStepsI S Map π lf (fun _ => True) C Sk :=
  ⟨fun _ _ => keepI_true, fun _ _ _ => keepI_true⟩

/-- **A smaller class, a weaker flag** (track C9c). -/
theorem KUStepsI.weak {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} {J : σ → Prop}
    {C C' : ∀ α : Type, CM Map α → Prop} {Sk Sk' : Prop} (Ki : KUStepsI S Map π lf J C Sk) (hc : ∀ α m, C' α m → C α m)
    (hs : Sk' → Sk) : KUStepsI S Map π lf J C' Sk' :=
  ⟨fun h r => Ki.neutral (hc _ _ h) r, fun h => Ki.forl (hs h)⟩

/-- **`+fork`, `+fork-sure` and `+sect` at a state invariant `I`** (split off `KUStepsI` by track G1c:
they change the goal stack, so a goal-indexed invariant states them as `KUStepsG`'s fields; at a
constant family they are these, read by `KUStepsIS.toG`): the joins' parameters are the tree's sure
registers.  `kuForkI_true`; `kuForkI_ab` (`TotInvGenRun.lean`), `kuForkI_req` (`TotInvSoftReq.lean`). -/
structure KUForkI (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] {σ : Type}
    (π : σ → Comp.Gen Map) (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) (I : σ → Prop) : Prop where
  fork : ∀ (nex : NextL S) (rc : Nat), KeepI π I (fun s => LL nex.laz (π s)) (sarR nex.laz) (lf (forkL nex rc))
  forkSure : ∀ (sur : Sure S) (o o0 o1 : Nat),
    KeepI π I (fun _ => True) (flattenNeed sur.ned) (lf (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)))
  sect : ∀ (nex0 nex1 : NextL S) (o0 o1 : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat)),
    KeepI π I (fun _ => True) [] (lf (sect nex0 nex1 o0 o1 rb cb cw))

theorem kuForkI_true {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} :
    KUForkI S Map π lf (fun _ => True) :=
  ⟨fun _ _ => keepI_true, fun _ _ _ _ => keepI_true, fun _ _ _ _ _ _ _ => keepI_true⟩

/-- **The `+soft-new` switch** (track C9o): at `false` (the default) `KUStepsIS.new` is asked of every entry
with no `req`; at `true` of none (`False`), and `+soft-new` is asked only inside the combined step `tailBondS`
(`KUStepsGS.tailBond`), where the entry's block and its bond are known.  Defeq to `c.req = []` at `false`. -/
def NewReq : Bool → SoftCall → Prop
  | false, c => c.req = []
  | true, _ => False

/-- **A fact asked only at `Nw = true`** (track C9o): `True` at the default `false`. -/
def NewOn : Bool → Prop → Prop
  | false, _ => True
  | true, X => X

/-- The pre of the separate `+soft-bond` steps (track C9o): `True` at the default, `False` at `Nw = true`
(where they run inside `tailBondS`). -/
abbrev NewOk (Nw : Bool) : Prop := NewOn Nw False

theorem NewOn.map {Nw : Bool} {X Y : Prop} (f : X → Y) (h : NewOn Nw X) : NewOn Nw Y := by
  cases Nw
  · exact trivial
  · exact f h

/-- A fact asked at `Nw = false` is there when the separate steps run (`NewOk Nw`). -/
theorem NewOk.use {Nw : Bool} {X : Prop} (h : NewOk Nw) (hx : NewOn (!Nw) X) : X := by
  cases Nw
  · exact hx
  · exact h.elim

/-- **The soft run's bundle** (track O32): the steps of `CM` lifted by `liftS`, and the three writes of
the soft map: `+soft-ask` puts a need in front of an entry's `req` (its registers distinct and below
`re`: the asked need is a part of a sure need of the tree), `+soft-new` puts an entry with no `req`,
`+soft-bond` moves an entry.  `kuStepsIS_true`; `kuStepsIS_ab` (`TotInvGenRun.lean`, `AB` of the
`Gen` part); `kuStepsIS_req` (`TotInvSoftReq.lean`, the req fact).  Track C9o: the switch `Nw` (default
`false`): at `true`, `new` is asked of no entry (`NewReq`). -/
structure KUStepsIS (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map]
    (I : GenSf Map → Prop) (Rq : Map SoftCall → List Nat := fun _ => [])
    (C : ∀ α : Type, CM Map α → Prop := fun _ m => NC m) (Sk : Prop := True) (Nw : Bool := false) : Prop
    extends KUStepsI S Map GenSf.g (fun m => liftS m) I C Sk where
  ask : Sk → ∀ (s : GenSf Map) (o src : Nat) (ned : Need) (c : SoftCall), HoonMap.get s.soft o = some c → I s →
    GXl s.g.re (flattenNeed ned) → I ⟨s.g, HoonMap.put s.soft o { c with req := (src, ned) :: c.req }⟩
  /-- Track C9c: the new entry's head is its key (`+soft-new`).  Track C9o: no entry at `Nw = true`. -/
  new : ∀ (s : GenSf Map) (o : Nat) (c : SoftCall), NewReq Nw c → c.head = o → I s → I ⟨s.g, HoonMap.put s.soft o c⟩
  move : Sk → ∀ (s : GenSf Map) (call o h l : Nat) (c : SoftCall), HoonMap.get s.soft call = some c → I s →
    I ⟨s.g, HoonMap.put (HoonMap.del s.soft call) o { c with head := h, last := l }⟩
  /-- The potential of the soft map (track O46; none by default). -/
  pot : SoftPot Rq

/-- **The count alone**, at every potential of the soft map (none by default). -/
theorem kuStepsIS_true (hR : SoftPot Rq := by exact softPot_nil) : KUStepsIS S Map (fun _ => True) Rq :=
  { toKUStepsI := kuStepsI_true, ask := fun _ _ _ _ _ _ _ _ _ => trivial, new := fun _ _ _ _ _ _ => trivial,
    move := fun _ _ _ _ _ _ _ _ _ => trivial, pot := hR }

/-- **A smaller class, a weaker flag** (track C9c). -/
theorem KUStepsIS.weak {C C' : ∀ α : Type, CM Map α → Prop} {Sk Sk' : Prop} {Nw : Bool} (Ki : KUStepsIS S Map I Rq C Sk Nw)
    (hc : ∀ α m, C' α m → C α m) (hs : Sk' → Sk) : KUStepsIS S Map I Rq C' Sk' Nw :=
  { toKUStepsI := Ki.toKUStepsI.weak hc hs, ask := fun h => Ki.ask (hs h), new := Ki.new,
    move := fun h => Ki.move (hs h), pot := Ki.pot }

/-- **`+fork-sure` with its two fresh labels, one step of the stack** (track C9f): the two `oo` and
`+fork-sure` of `%6`'s simple branch (`sixNextSimpleCS`), over a lift `lf`, so that the invariant before
the two `oo` gives `+fork-sure`'s precondition (`FPre`: the labels fresh, nothing jumps into them). -/
def forkSureO {σ : Type} (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) (sur : Sure S) (o : Nat) :
    StateT σ Option ((Nat × Nat) × (Sure S × Sure S)) := do
  let o0 ← lf (oo : CM Map Nat)
  let o1 ← lf (oo : CM Map Nat)
  let p ← lf (forkSure sur o o0 o1 : CM Map (Sure S × Sure S))
  pure ((o0, o1), p)

/-- A run whose first three binds are the two `oo` and `+fork-sure` is `forkSureO` then the rest. -/
theorem forkSureO_bind {σ β : Type} (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) (sur : Sure S) (o : Nat)
    (f : Nat → Nat → Sure S × Sure S → StateT σ Option β) :
    (lf (oo : CM Map Nat) >>= fun o0 => lf (oo : CM Map Nat) >>= fun o1 =>
      lf (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) >>= fun p => f o0 o1 p) =
      (forkSureO lf sur o >>= fun t => f t.1.1 t.1.2 t.2) := by
  simp only [forkSureO, bind_assoc, pure_bind]

/-- **`+forl`, the test's register and the test's block, one step of the stack** (track CU1, O51x 7.2): `+forl r o`
(the join `barg` with the parameter `r` and its two constant blocks), the register the test reads (`%3`: a fresh one,
`reg = none`; `%5`: its second operand's, taken before the collapse, `reg = some rq`), then the test's block
`tst r' z o'` on the two constant blocks (`%clq`, `%eqq`), over a lift `lf`.  `+forl` alone is not a step of a family
about definitions (O51w: its blocks are reached by no block until the test's is emitted). -/
def forlTestO {σ : Type} (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) (r o : Nat) (reg : Option Nat)
    (tst : Nat → Jmp → Jmp → Termin) : StateT σ Option (Nat × Nat) := do
  let x ← lf (Comp.forl r o : CM Map (Nat × Nat))
  let r' ← (match reg with
    | Option.none => lf (re : CM Map Nat)
    | some q => pure q)
  let oc ← lf (emit ⟨[], [], tst r' (jmp0 x.1) (jmp0 x.2)⟩ : CM Map Nat)
  pure (r', oc)

/-- `%3`'s `+forl`, fresh register and `%clq` block are `forlTestO` at `none`, then the rest. -/
theorem forlTestO_bind3 {σ β : Type} (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) (r o : Nat)
    (f : Nat → Nat → StateT σ Option β) :
    (lf (Comp.forl r o : CM Map (Nat × Nat)) >>= fun x => match x with
      | (z, o') => lf (re : CM Map Nat) >>= fun r' =>
        lf (emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩ : CM Map Nat) >>= fun oc => f r' oc) =
      (forlTestO lf r o Option.none Termin.clq >>= fun x => f x.1 x.2) := by
  simp only [forlTestO, bind_assoc, pure_bind]

/-- `%5`'s `+forl` and `%eqq` block are `forlTestO` at its second operand's register, then the block's label. -/
theorem forlTestO_bind5 {σ : Type} (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) (r o rp rq : Nat) :
    (lf (Comp.forl r o : CM Map (Nat × Nat)) >>= fun x => match x with
      | (z, o') => lf (emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩ : CM Map Nat)) =
      (forlTestO lf r o (some rq) (Termin.eqq rp) >>= fun x => pure x.2) := by
  simp only [forlTestO, bind_assoc, pure_bind, bind_pure]

/-- **`+fork-sure` changes the blocks only at `o0`, `o1` and the label it takes** (track C9k), keeps `cond`
and takes one label. -/
theorem forkSure_frame {sur : Sure S} {o o0 o1 : Nat} {g g' : Comp.Gen Map} {p : Sure S × Sure S}
    (e : (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) g = some (p, g')) :
    g'.bo = g.bo + 1 ∧ g'.cond = g.cond ∧
      ∀ x, x ≠ o0 → x ≠ o1 → x ≠ g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x := by
  unfold forkSure at e
  obtain ⟨⟨n0, n1⟩, gK, hK, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  unfold forkNeed at hK
  obtain ⟨⟨m0, m1⟩, gN, hN, h⟩ := bind_some hK
  obtain ⟨⟨kk, rfl⟩, -⟩ := forkNeedGo_spec _ _ _ _ _ hN
  simp only [bind_apply, emit_apply, Option.bind_some, pure_apply] at h
  cases hd : g.drop <;>
    simp only [emir, Gen.emitted, hd, Bool.false_eq_true, if_false, if_true, Option.bind_some,
      Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨-, rfl⟩ := h
  · exact ⟨rfl, rfl, fun x h0 h1 h2 => by simp [HoonMap.get_put, h0, h1, h2]⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => rfl⟩

/-- **`forkSureO` keeps what `MeanTie` reads** (track C9k; W28p's `hforkSureK`): from a state whose blocks are
below `bo` (`LabLt`), the two `oo` take fresh labels and `+fork-sure` puts blocks only there and at the label
it takes, keeping `cond`: `TieKeep`, `LabLt` after, `bo` up. -/
theorem forkSureO_tie {sur : Sure S} {o : Nat} {s s' : GenSf Map} {x : (Nat × Nat) × (Sure S × Sure S)}
    (L : LabLt s.g) (e : forkSureO (fun m => liftS m) sur o s = some (x, s')) :
    TieKeep s.g s'.g ∧ LabLt s'.g ∧ s.g.bo ≤ s'.g.bo := by
  unfold forkSureO at e
  obtain ⟨o0, s1, e1, e⟩ := stateT_bind_some e
  obtain ⟨o1, s2, e2, e⟩ := stateT_bind_some e
  obtain ⟨p, s3, e3, e⟩ := stateT_bind_some e
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have e1' := (liftS_run e1).1
  have e2' := (liftS_run e2).1
  have e3' := (liftS_run e3).1
  simp only [oo, Option.some.injEq, Prod.mk.injEq] at e1' e2'
  obtain ⟨rfl, h1⟩ := e1'
  obtain ⟨rfl, h2⟩ := e2'
  rw [← h2, ← h1] at e3'
  obtain ⟨hbo, hc, hk⟩ := forkSure_frame e3'
  dsimp only at hbo hc hk ⊢
  have keep : ∀ y, y < s.g.bo → HoonMap.get s3.g.blocks y = HoonMap.get s.g.blocks y :=
    fun y hy => hk y (by omega) (by omega) (by omega)
  refine ⟨⟨fun r ⟨o', i, b, op, hb, hi, hd⟩ => ⟨o', i, b, op, ?_, hi, hd⟩, fun r h => by rw [hc]; exact h⟩,
    fun k b hb => ?_, by omega⟩
  · rw [keep o' (L o' b hb)]; exact hb
  · refine Nat.lt_of_not_le fun hk' => ?_
    have h3 : HoonMap.get s3.g.blocks k = HoonMap.get s.g.blocks k := hk k (by omega) (by omega) (by omega)
    cases h : HoonMap.get s.g.blocks k with
    | none => rw [h3, h] at hb; cases hb
    | some b' => have := L k b' h; omega

/-- **The fork step of a `%6` arm** (track C9j), from the arm's start `s0` (goal `%next laz th`) to `s2`, whose
branch goals are `%next l0 th0` and `%next l1 th1`: `+re` then `+fork` (`sixNextForkCS`), or the two `oo` then
`+fork-sure` (`forkSureO`, `sixNextSimpleCS`). -/
def SixFork (laz : Lazy S) (th : Jmp) (s0 : GenSf Map) (l0 l1 : Lazy S) (th0 th1 : Jmp) (s2 : GenSf Map) : Prop :=
  (∃ rc s1, liftS (re : CM Map Nat) s0 = some (rc, s1) ∧
    liftS (forkL ⟨laz, th⟩ rc : CM Map (NextL S × NextL S)) s1 = some ((⟨l0, th0⟩, ⟨l1, th1⟩), s2)) ∨
  ∃ (o0 o1 : Nat) (sp : Sure S × Sure S),
    forkSureO (fun m => liftS m) laz.sure th.there s0 = some (((o0, o1), sp), s2) ∧
    l0 = ofSure sp.1 ∧ l1 = ofSure sp.2 ∧ th0 = jmp0 o0 ∧ th1 = jmp0 o1

/-- **A fact of the two branch starts of a `%6` arm, or none** (track CU1): the selector of `SixHist`'s last
parameter (at `none` the statement is the old one). -/
@[reducible] def BrSel {σ : Type} : Option (σ → σ → Prop) → σ → σ → Prop → Prop
  | Option.none, _, _, X => X
  | some b, s3, s4, X => X ∧ b s3 s4

/-- **The run of a `%6` arm's branches** (track U4): `runLCS2` on the soft (n-ary) side, the whole-subject run
lifted into the soft run on the unary side (`Ska/UnaryRunSteps.lean`, `runKH`). -/
abbrev SixRunK (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] : Type :=
  CallEnv → (Nomm → NeedOrd → Bool) → Option Nomm → Nomm → CGoalL S → List Nat → CMS Map (NextL S)

/-- **The `%6` arm's run up to `+sect`** (track C9j), from the arm's start `s0` to `s`: `th` passes nothing and
the tree's labels are below `bo` (`LL`); the fork step (`SixFork`); `+id` (the head of `rb`); the cond read `cb`;
branch 1's run (`runLCS2` at a term `r`) from its goal; the cond read `cw`; branch 0's run (at `q`).  Track U4:
the branch runs are runs of `Rk` (default `runLCS2`).  Track C9t (U8's ask): at branch 0's start `s4` its tree's labels are
unique and below `bo` (`LL l0 s4.g`) and its registers distinct and below `re` (`GXl`), read off the count where
branch 0's run starts (`kur_ride` records the pre and the potential).  Track C9v (U9's ask): the same at branch 1's
start `s3` (`LL l1 s3.g`, `GXl`), for `RunCondAt`.  Track CU1 (O51x 7.3, U15 7.3 (v)): with a fact `B` of the two
branch starts `s3`, `s4` (`BrSel`; none at the default, where the statement is the old one); the field
`KUStepsGS.sect` hands the family there (`SectB`), as `EpilHist` hands it at the epilogue. -/
def SixHist (laz : Lazy S) (th : Jmp) (s0 : GenSf Map) (l0 l1 : Lazy S) (th0 th1 : Jmp) (nex0 nex1 : NextL S)
    (rb : List Nat) (cb cw : Map (Nat × List Nat)) (s : GenSf Map) (Rk : SixRunK S Map := runLCS2)
    (B : Option (GenSf Map → GenSf Map → Prop) := Option.none) : Prop :=
  NoA th ∧ LL laz s0.g ∧ ∃ (s2 s3 s4 : GenSf Map) (rid : Nat) (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (sup : Option Nomm) (q r : Nomm), BrSel B s3 s4 (
    SixFork laz th s0 l0 l1 th0 th1 s2 ∧ liftS (idM : CM Map Nat) s2 = some (rid, s3) ∧ rb.head? = some rid ∧
    s3.g.cond = cb ∧ Rk env snd sup r (CGoalL.next l1 th1) rb s3 = some (nex1, s4) ∧ s4.g.cond = cw ∧
    Rk env snd sup q (CGoalL.next l0 th0) rb s4 = some (nex0, s) ∧ LL l0 s4.g ∧ GXl s4.g.re (sarR l0) ∧
    LL l1 s3.g ∧ GXl s3.g.re (sarR l1))

/-- **The fact of the branch starts, read off and replaced** (track CU1): the two branch starts of a history with a fact
`b`, where `b` holds, and the history with any other fact of them. -/
theorem SixHist.split {laz : Lazy S} {th : Jmp} {s0 : GenSf Map} {l0 l1 : Lazy S} {th0 th1 : Jmp} {nex0 nex1 : NextL S}
    {rb : List Nat} {cb cw : Map (Nat × List Nat)} {s : GenSf Map} {Rk : SixRunK S Map}
    {b : GenSf Map → GenSf Map → Prop} (h : SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk (some b)) :
    ∃ s3 s4, b s3 s4 ∧ ∀ b' : GenSf Map → GenSf Map → Prop, b' s3 s4 →
      SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk (some b') := by
  obtain ⟨a, c, s2, s3, s4, rid, env, snd, sup, q, r, h, hb⟩ := h
  exact ⟨s3, s4, hb, fun b' h' => ⟨a, c, s2, s3, s4, rid, env, snd, sup, q, r, h, h'⟩⟩

/-- **The history without the fact of the branch starts** (the old statement). -/
theorem SixHist.drop {laz : Lazy S} {th : Jmp} {s0 : GenSf Map} {l0 l1 : Lazy S} {th0 th1 : Jmp} {nex0 nex1 : NextL S}
    {rb : List Nat} {cb cw : Map (Nat × List Nat)} {s : GenSf Map} {Rk : SixRunK S Map}
    {b : GenSf Map → GenSf Map → Prop} (h : SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk (some b)) :
    SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk := by
  obtain ⟨a, c, s2, s3, s4, rid, env, snd, sup, q, r, h, -⟩ := h
  exact ⟨a, c, s2, s3, s4, rid, env, snd, sup, q, r, h⟩

/-- **The history at a weaker fact of the branch starts.** -/
theorem SixHist.mapB {laz : Lazy S} {th : Jmp} {s0 : GenSf Map} {l0 l1 : Lazy S} {th0 th1 : Jmp} {nex0 nex1 : NextL S}
    {rb : List Nat} {cb cw : Map (Nat × List Nat)} {s : GenSf Map} {Rk : SixRunK S Map}
    {b b' : GenSf Map → GenSf Map → Prop} (h : SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk (some b))
    (hb : ∀ s3 s4, b s3 s4 → b' s3 s4) : SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk (some b') := by
  obtain ⟨s3, s4, h3, k⟩ := h.split
  exact k b' (hb s3 s4 h3)

/-- **The family at the two branch starts of a `%6` arm** (track CU1; what `+sect`'s field reads beside the history):
at branch 1's start `s3` on the stack of its run (its goal with the ghost `γ1`, branch 0's goal with some ghost, the
pending element), at branch 0's start `s4` on the stack of its run (its goal with `γ0`, branch 1's result). -/
abbrev SectB {Γ : Type} (I : List (GEl S Γ) → GenSf Map → Prop) (l0 l1 : Lazy S) (th0 th1 : Jmp) (nex1 : NextL S)
    (γ0 γ1 : Γ) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) : GenSf Map → GenSf Map → Prop :=
  fun s3 s4 =>
    (∃ γa, I ((CGoalL.next l1 th1, [], γ1) :: (CGoalL.next l0 th0, [], γa) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s3) ∧
    I ((CGoalL.next l0 th0, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s4

/-- **The fact of the branch starts with the potential at the floor of `+sect`'s measure** (track CU6, CALC-START).
At the default `Dl = none` it is `SectB` (the old statement).  At a floor `Dl = some f` also the potential at most one
over `f` at both branch starts, of the soft map's potential and of the branch's own tree: what the count has there
(`kur_ride`), and what a run fact of the branch runs needs of its start beside `GXl` (at `f = keyDK K0`: no key of
`cond` at or above `re`, the tree's registers and the req registers defined nowhere and no keys). -/
@[reducible] def SectBD {Γ : Type} (Dl : Option (Comp.Gen Map → Nat → Nat)) (Rq : Map SoftCall → List Nat)
    (I : List (GEl S Γ) → GenSf Map → Prop) (l0 l1 : Lazy S) (th0 th1 : Jmp) (nex1 : NextL S)
    (γ0 γ1 : Γ) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) : GenSf Map → GenSf Map → Prop :=
  match Dl with
  | Option.none => SectB I l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs
  | some f => fun s3 s4 => SectB I l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs s3 s4 ∧
      GXD f s3.g (softX Rq s3 ++ sarR l1) ∧ GXD f s4.g (softX Rq s4 ++ sarR l0)

theorem sectBD_of {Γ : Type} {Dl : Option (Comp.Gen Map → Nat → Nat)} {Rq : Map SoftCall → List Nat}
    {I : List (GEl S Γ) → GenSf Map → Prop} {l0 l1 : Lazy S} {th0 th1 : Jmp} {nex1 : NextL S} {γ0 γ1 : Γ} {th : Jmp}
    {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s3 s4 : GenSf Map}
    (h : SectB I l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs s3 s4)
    (h3 : ∀ f, Dl = some f → GXD f s3.g (softX Rq s3 ++ sarR l1))
    (h4 : ∀ f, Dl = some f → GXD f s4.g (softX Rq s4 ++ sarR l0)) :
    SectBD Dl Rq I l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs s3 s4 := by
  cases Dl with
  | none => exact h
  | some f => exact ⟨h, h3 f rfl, h4 f rfl⟩

theorem SectBD.sectB {Γ : Type} {Dl : Option (Comp.Gen Map → Nat → Nat)} {Rq : Map SoftCall → List Nat}
    {I : List (GEl S Γ) → GenSf Map → Prop} {l0 l1 : Lazy S} {th0 th1 : Jmp} {nex1 : NextL S} {γ0 γ1 : Γ} {th : Jmp}
    {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s3 s4 : GenSf Map}
    (h : SectBD Dl Rq I l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs s3 s4) :
    SectB I l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs s3 s4 := by
  cases Dl with
  | none => exact h
  | some f => exact h.1

/-- The potential part of `SectBD` stays when the family part is replaced. -/
theorem SectBD.map {Γ : Type} {Dl : Option (Comp.Gen Map → Nat → Nat)} {Rq : Map SoftCall → List Nat}
    {I I' : List (GEl S Γ) → GenSf Map → Prop} {l0 l1 : Lazy S} {th0 th1 : Jmp} {nex1 : NextL S} {γ0 γ1 : Γ} {th : Jmp}
    {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s3 s4 : GenSf Map}
    (h : SectBD Dl Rq I l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs s3 s4)
    (h' : SectB I' l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs s3 s4) :
    SectBD Dl Rq I' l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs s3 s4 := by
  cases Dl with
  | none => exact h'
  | some f => exact ⟨h', h.2⟩

/-- **The branch runs of `%6` are `runLCS2` runs** (track C9j), of one environment.  Track U4: runs of `Rk`
(default `runLCS2`). -/
def SixRuns (rq rr : CGoalL S → List Nat → CMS Map (NextL S)) (Rk : SixRunK S Map := runLCS2) : Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (q r : Nomm),
    rq = Rk env snd sup q ∧ rr = Rk env snd sup r

/-! ### The ghost of `+fork`'s pending element (track C9w)

`+fork` leaves the goal's riders on a tree-less goal at its target below the kids (the pending element), and its
test register `rCond` is defined in no block and is a register of no tree of the stack until the fork path's tail
(`brn`: the block, then the test's goal `this rCond` at it).  A family that must see `rCond` in between (U10 7.1:
the proxies `+fork` puts read it) picks a ghost law `f` (`Pd = some f`): the pending element carries `f γ rCond`
from `+fork` to `brn`, which gives the caller's ghost `γ` back (a run keeps its ghost, `kurRG`).  At the default
`none` the pending element keeps `γ` and `brn` is `tail`'s instance. -/

/-- **The pending element's ghost after `+fork`** (track C9w): `γ` at the default, `f γ rc` at a ghost law. -/
@[reducible] def pdG {Γ : Type} : Option (Γ → Nat → Γ) → Γ → Nat → Γ
  | none, γ, _ => γ
  | some f, γ, rc => f γ rc

/-- **The mark of a pending element** (track CU1, CALC-ENT; the ask of DF1): the third element `+fork` and
`+fork-sure` leave (the riders on a tree-less goal at the join's target) gets the ghost `pmG Pm γ`, and `+sect` takes
the mark off (its `%pick` element has `γ`); `γ` at the default `none`, where the three fields are the old ones.  With
the top predicate `Tp` of `GFam` a family tells the pending element from the element the run is at. -/
@[reducible] def pmG {Γ : Type} : Option (Γ → Γ) → Γ → Γ
  | none, γ => γ
  | some f, γ => f γ

/-- **The ghost of the parked goal** of a `%6` at a goal with no register (track DF2, CALC-DF): `γ` with no top
predicate (the default; the goal is pushed twice by `GFam.dup0`), the mark `pmG Pm γ` under one (the goal is parked by
`KUStepsG.park`). -/
@[reducible] def pkG {Γ : Type} : Option (Γ → Prop) → Option (Γ → Γ) → Γ → Γ
  | none, _, γ => γ
  | some _, Pm, γ => pmG Pm γ

/-- **A field asked only at a ghost law** (track C9w): `True` at the default `none`. -/
@[reducible] def PdOn {Γ : Type} : Option (Γ → Nat → Γ) → Prop → Prop
  | none, _ => True
  | some _, X => X

/-! ### The hint pair as ghost-moving steps (track C10, HT2 7.1 (ii))

A dynamic hint (`kur_n11dG`) and `%mean` (`kurs_meanS`, both forms of the prologue) emit an epilogue block `[%hde]`
(`%hce`, `%hme`) before the formula's run and a prologue block `[%hdp]` (`%hcp`, `%hmp`) after it.  A family about
block contents sees the formula run under the frame the pair brackets: at a ghost law `Hg = some h` the epilogue
moves the top's ghost to `h γ op` (`epil`), the formula runs there, and the prologue gives `γ` back (`prol`, and
`prolBond` for `%mean`'s combined step).  At the default `none` the pair is `hop` and `tail` (or `tailBond`) as
before, and the ghost is kept (`hgG`). -/

/-- The epilogue ops of the hint pair: `%hde`, `%hce`, `%hme`. -/
def HintEpil : Pole → Prop
  | Pole.hde .. | Pole.hce .. | Pole.hme .. => True
  | _ => False

/-- The prologue op of an epilogue op (`%hde` to `%hdp`, `%hce` to `%hcp`, `%hme` to `%hmp`). -/
def hintPush : Pole → Pole
  | Pole.hde n p f => Pole.hdp n p f
  | Pole.hce n f => Pole.hcp n f
  | Pole.hme a v f => Pole.hmp a v f
  | op => op

/-- **The top's ghost after the epilogue** (track C10): `γ` at the default, `h γ op` at a ghost law. -/
@[reducible] def hgG {Γ : Type} : Option (Γ → Pole → Γ) → Γ → Pole → Γ
  | none, γ, _ => γ
  | some h, γ, op => h γ op

/-- **A field asked only at a hint ghost law** (track C10): `True` at the default `none`. -/
@[reducible] def HgOn {Γ : Type} : Option (Γ → Pole → Γ) → Prop → Prop
  | none, _ => True
  | some _, X => X

/-- **The top's ghost with the registers a hint's epilogue reads** (track CU5, CALC-HOP, DF2's ask): `γ` at the
default, `f γ l` at a law `Oh = some f`.  The steps that make the registers (`re` of the dynamic hint, the sub-need of
`%mean`) put them on the ghost (`KUStepsG.ohRe`, `ohNeed`), the epilogue takes them off (`epilO`). -/
@[reducible] def ohG {Γ : Type} : Option (Γ → List Nat → Γ) → Γ → List Nat → Γ
  | none, γ, _ => γ
  | some f, γ, l => f γ l

/-- **The top's ghost with the registers of several making steps** (track CU6, CALC-TAIL): `ohG` folded over the
lists, one per `re` (`ohGs Oh γ [[a], [b]] = ohG Oh (ohG Oh γ [a]) [b]` by `rfl`; `γ` at the default). -/
@[reducible] def ohGs {Γ : Type} (Oh : Option (Γ → List Nat → Γ)) (γ : Γ) (ls : List (List Nat)) : Γ :=
  ls.foldl (ohG Oh) γ

theorem ohGs_none {Γ : Type} {γ : Γ} (ls : List (List Nat)) : ohGs (Option.none : Option (Γ → List Nat → Γ)) γ ls = γ := by
  induction ls with
  | nil => rfl
  | cons a ls ih => exact ih

/-- **A field asked only at a law of made registers** (track CU5, CALC-HOP): `True` at the default `none`. -/
@[reducible] def OhOn {Γ : Type} : Option (Γ → List Nat → Γ) → Prop → Prop
  | none, _ => True
  | some _, X => X

/-- **A field asked only at NO law of made registers** (track CU6, CALC-TAIL: `kuStepsGS_of`'s `htail`): `True` at a
law, where `tailO` takes the block (track DF4, CALC-DF: and `kuStepsGS_of`'s `hhop`, where `hhopO` takes the hop). -/
@[reducible] def OhOff {Γ : Type} : Option (Γ → List Nat → Γ) → Prop → Prop
  | none, X => X
  | some _, _ => True

theorem OhOn.imp {Γ : Type} {Oh : Option (Γ → List Nat → Γ)} {X Y : Prop} (f : X → Y) (h : OhOn Oh X) : OhOn Oh Y := by
  cases Oh with
  | none => trivial
  | some _ => exact f h

/-- `OhOn` of a fact that holds (track DF4, CALC-DF). -/
theorem OhOn.intro {Γ : Type} {Oh : Option (Γ → List Nat → Γ)} {X : Prop} (h : X) : OhOn Oh X := by
  cases Oh with
  | none => trivial
  | some _ => exact h

/-- **A body with no register** (track DF4, CALC-DF): no op defines one and no op reads one.  The bodies of the hops
the run emits outside the hint epilogues (`KUStepsG.hop`'s call sites: none, `%hse`, `%hsp`). -/
def RegFree (ops : List Pole) : Prop := ∀ op ∈ ops, aliasDst op = none ∧ aliasReads op = []

theorem regFree_nil : RegFree [] := fun _ h => by cases h

/-- The pre of `KUStepsG.hop` from the per-block class of the body and the body's `RegFree` (track DF4, CALC-DF). -/
theorem okSel_hopFree {Γ : Type} {Oh : Option (Γ → List Nat → Γ)} {Ok : Option (Comp.Gen Map → Nat → List Pole → Prop)}
    {g : Comp.Gen Map} {ops : List Pole} (hr : RegFree ops) (h : OkSel Ok g ops True) :
    OkSel Ok g ops (OhOn Oh (RegFree ops)) := by
  cases Ok with
  | none => exact OhOn.intro hr
  | some K => exact ⟨OhOn.intro hr, h.2⟩

/-! ### `+collapse-lazy-atom`'s atom register as a ghost mark (track C11, U13 7.1 option (b), U14 7.1)

`+collapse-head` returns the atom register `r`, and `+collapse-lazy-atom` puts proxies of `r` into the lazy blocks of
the goal's tree; `r` is defined only by the next step: `+forl`'s block parameter (`%3`, `%5`) or `%4`'s increment
block `[inc arg r]`.  In between `r` is in no tree and defined in no block.  A family that must see it pending picks a
ghost law `f` (`Ac = some f`): `collapse` marks the top's ghost `f γ r` (`acG`), and `forl` or `inc` gives `γ` back.
At the default `none` the ghost is kept and `inc` is `tail`'s instance. -/

/-- **The top's ghost after `+collapse-lazy-atom`** (track C11): `γ` at the default and when the collapse returns
nothing; at a ghost law `f`, `f γ r` when it returns the atom register `r`. -/
@[reducible] def acG {Γ : Type} : Option (Γ → Nat → Γ) → Γ → Option (Nat × Nat) → Γ
  | none, γ, _ => γ
  | some f, γ, x => x.elim γ fun p => f γ p.1

@[simp] theorem acG_none {Γ : Type} {Ac : Option (Γ → Nat → Γ)} {γ : Γ} : acG Ac γ Option.none = γ := by
  cases Ac <;> rfl

/-- `acG` at a returned register is `pdG` of it. -/
theorem acG_some {Γ : Type} {Ac : Option (Γ → Nat → Γ)} {γ : Γ} {p : Nat × Nat} : acG Ac γ (some p) = pdG Ac γ p.1 := by
  cases Ac <;> rfl

/-- **The hint pair at the class** (track C10): at no ghost law the pair's blocks go through `hop` and `tail`, so
their ops must be in the class (`OpR true Op`); at a ghost law nothing (`epil` / `prol` take them).  An instance at
the default (`Op = none`, `Hg = none`) and at every ghost law. -/
class HintOk {Γ : Type} (Op : Option (Pole → Prop)) (Hg : Option (Γ → Pole → Γ)) : Prop where
  ok : Hg = none → ∀ op, HintEpil op → OpR true Op op ∧ OpR true Op (hintPush op)

instance hintOk_none {Γ : Type} : HintOk (Γ := Γ) Option.none Option.none := ⟨fun _ _ _ => ⟨trivial, trivial⟩⟩

instance hintOk_some {Γ : Type} {Op : Option (Pole → Prop)} {h : Γ → Pole → Γ} : HintOk Op (some h) :=
  ⟨fun e => by cases e⟩

/-- **The arm's start invariant that `+sect` reads** (track C9w): the pending element's ghost `γ` is the arm's own
(`+fork-sure`) or its mark by `+fork` (`pdG`), so at a ghost law the invariant at the arm's start holds at a ghost
`γs` that is `γ` or whose mark is `γ`.  At the default: the invariant at `γ`, as before. -/
@[reducible] def PdStart {Γ σ : Type} : Option (Γ → Nat → Γ) → (List (GEl S Γ) → σ → Prop) → CGoalL S →
    List (Lazy S) → Γ → List (GEl S Γ) → σ → Prop
  | none, I, G, R, γ, Gs, s => I ((G, R, γ) :: Gs) s
  | some f, I, G, R, γ, Gs, s => ∃ γs, (γ = γs ∨ ∃ rc, γ = f γs rc) ∧ I ((G, R, γs) :: Gs) s

theorem pdOn_of {Γ : Type} {Pd : Option (Γ → Nat → Γ)} {X : Prop} (h : X) : PdOn Pd X := by
  cases Pd
  · trivial
  · exact h

theorem pdStart_self {Γ σ : Type} {Pd : Option (Γ → Nat → Γ)} {I : List (GEl S Γ) → σ → Prop} {G : CGoalL S}
    {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s : σ} (h : I ((G, R, γ) :: Gs) s) : PdStart Pd I G R γ Gs s := by
  cases Pd
  · exact h
  · exact ⟨γ, Or.inl rfl, h⟩

theorem pdStart_mark {Γ σ : Type} {Pd : Option (Γ → Nat → Γ)} {I : List (GEl S Γ) → σ → Prop} {G : CGoalL S}
    {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s : σ} (rc : Nat) (h : I ((G, R, γ) :: Gs) s) :
    PdStart Pd I G R (pdG Pd γ rc) Gs s := by
  cases Pd
  · exact h
  · exact ⟨γ, Or.inr ⟨rc, rfl⟩, h⟩

/-- `PdStart` at a family that implies another at every ghost of the top. -/
theorem PdStart.imp {Γ σ : Type} {Pd : Option (Γ → Nat → Γ)} {I I' : List (GEl S Γ) → σ → Prop} {G : CGoalL S}
    {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s : σ} (h : PdStart Pd I G R γ Gs s)
    (hi : ∀ γ', I ((G, R, γ') :: Gs) s → I' ((G, R, γ') :: Gs) s) : PdStart Pd I' G R γ Gs s := by
  cases Pd
  · exact hi γ h
  · obtain ⟨γs, e, i⟩ := h; exact ⟨γs, e, hi γs i⟩

/-- `PdStart` at a constant family is the state invariant. -/
theorem pdStart_const {Γ σ : Type} {Pd : Option (Γ → Nat → Γ)} {A : σ → Prop} {G : CGoalL S} {R : List (Lazy S)}
    {γ : Γ} {Gs : List (GEl S Γ)} {s : σ} : PdStart Pd (fun _ => A) G R γ Gs s ↔ A s := by
  cases Pd
  · exact Iff.rfl
  · exact ⟨fun ⟨_, _, a⟩ => a, fun a => ⟨γ, Or.inl rfl, a⟩⟩

/-- `PdStart` at `A ∨ IG`. -/
theorem pdStart_or {Γ σ : Type} {Pd : Option (Γ → Nat → Γ)} {A : σ → Prop} {I : List (GEl S Γ) → σ → Prop}
    {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s : σ}
    (h : PdStart Pd (fun Gs s => A s ∨ I Gs s) G R γ Gs s) : A s ∨ PdStart Pd I G R γ Gs s := by
  cases Pd
  · exact h
  · obtain ⟨γs, e, a | i⟩ := h
    · exact Or.inl a
    · exact Or.inr ⟨γs, e, i⟩

/-- **A state fact `+sect`'s field may read at its pre-state** (track CU7): at the default `none` the pre `X` itself
(the old field); at `some q` also `q s`.  The run reads bundles at `none` only; a bundle at `some q` is the first
factor of a product whose other factors give `q` at every state (`kuStepsGS_DMO`: `MI`'s clause `SrcOut`, no req's
source among its own need's registers, which `+sect`'s `DI` half reads at the soft map's virtual parameters). -/
@[reducible] def SqSel {σ : Type} : Option (σ → Prop) → σ → Prop → Prop
  | none, _, X => X
  | some q, s, X => q s ∧ X

theorem SqSel.imp {σ : Type} {Sq : Option (σ → Prop)} {s : σ} {X Y : Prop} (h : SqSel Sq s X) (f : X → Y) :
    SqSel Sq s Y := by
  cases Sq
  · exact f h
  · exact ⟨h.1, f h.2⟩

/-- The pre at any `Sq` from the fact itself and `q` where one is asked. -/
theorem SqSel.mk {Sq : Option (GenSf Map → Prop)} {s : GenSf Map} {X : Prop} (hq : ∀ q, Sq = some q → q s) (h : X) :
    SqSel Sq s X := by
  cases Sq with
  | none => exact h
  | some q => exact ⟨hq q rfl, h⟩

/-- **A floor of `+sect`'s measure** (track C15, C13 7.2 for the definitions at `+sect`): at `Sm = true` the field of `KUStepsGS`
is asked at every measure `D` the stack tie gives; at a floor `Dl = some f` only at those above `f` (`f ≤ D`), so that
a family sees the floor's count there (at `some defD`: the definitions, `GXD defD` from the field's `GXD D`).  `X`
itself at the default `none`, so instances written for the old field build unchanged. -/
@[reducible] def DlSel : Option (Comp.Gen Map → Nat → Nat) → (Comp.Gen Map → Nat → Nat) → Prop → Prop
  | none, _, X => X
  | some f, D, X => (∀ g y, f g y ≤ D g y) → X

/-- `DlSel` from the field at every measure (track C15). -/
theorem dlSel_of {Dl : Option (Comp.Gen Map → Nat → Nat)} {D : Comp.Gen Map → Nat → Nat} {X : Prop} (h : X) :
    DlSel Dl D X := by
  cases Dl
  · exact h
  · exact fun _ => h

/-- `DlSel` is monotone in its field. -/
theorem DlSel.imp {Dl : Option (Comp.Gen Map → Nat → Nat)} {D : Comp.Gen Map → Nat → Nat} {X Y : Prop}
    (h : DlSel Dl D X) (f : X → Y) : DlSel Dl D Y := by
  cases Dl
  · exact f h
  · exact fun k => f (h k)

/-- `DlSel`'s field at a measure above the floor (track C15). -/
theorem DlSel.app {Dl : Option (Comp.Gen Map → Nat → Nat)} {D : Comp.Gen Map → Nat → Nat} {X : Prop} (h : DlSel Dl D X)
    (hD : ∀ f, Dl = some f → ∀ g y, f g y ≤ D g y) : X := by
  cases Dl
  · exact h
  · exact h (hD _ rfl)

/-- **The run's measures are above the floor** (track C15): every member `Df K` of the run's measure family is above
`f` when `Dl = some f`; nothing at the default `none` (an instance, `dLo_none`).  A class, so that the run lemmas that
take it (`[DLo Dl Df]`: `kurs_sixNext`, `kurs_runCn`) keep their positional callers.  At `some defD` and `keyDK` an
instance (`dLo_keyDK`: `keyDK` is `defD` plus the key count). -/
class DLo (Dl : Option (Comp.Gen Map → Nat → Nat)) (Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat) : Prop where
  le : ∀ f, Dl = some f → ∀ K g y, f g y ≤ Df K g y

instance dLo_none {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} : DLo (Map := Map) Option.none Df :=
  ⟨fun _ e => by cases e⟩

/-- The floor stays below the members raised by `addD` (the run's sub-runs at `Fm.addD F`). -/
instance dLo_addD {Dl : Option (Comp.Gen Map → Nat → Nat)} {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} {F : List Nat}
    [h : DLo Dl Df] : DLo Dl (fun K => addD (Df K) F) :=
  ⟨fun f e K g y => Nat.le_trans (h.le f e K g y) (Nat.le_add_right _ _)⟩

/-- A member of the family raised by `addD` is above the floor (the measure at `+sect`). -/
theorem DLo.at {Dl : Option (Comp.Gen Map → Nat → Nat)} {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} [h : DLo Dl Df]
    (K : Nat → Bool) (F : List Nat) : ∀ f, Dl = some f → ∀ g y, f g y ≤ addD (Df K) F g y :=
  fun f e g y => Nat.le_trans (h.le f e K g y) (Nat.le_add_right _ _)

/-- **A field asked the way a run at a measure reads it** (track CU8, CALC-MS): at the default `Ms = none` the old
field, `K noD` (the step's own registers distinct and below `re`); at `Ms = some q` the field at EVERY measure `D` under
the stack tie (`TieD Dl Sm R Gs D`: at `Sm = true` the measure is above the floor `Dl` and counts every register of the
stack below the goal's tree), so that a family sees the run's potential at the step: at the floor `keyDK`, no key of
`cond` and no definition at or above `re`, and a register of the step's tree is in no other tree of the stack.  The
field's pre then also has the state fact `q` (`SqSel Ms`): the bundle of a run whose family gives `q` at every state
it reads (the unary run reads its soft steps at the empty soft map, `KUStepsGS.or`). -/
@[reducible] def MsAt {Γ σ : Type} (Ms : Option (σ → Prop)) (Dl : Option (Comp.Gen Map → Nat → Nat)) (Sm : Bool)
    (R : List (Lazy S)) (Gs : List (GEl S Γ)) (K : (Comp.Gen Map → Nat → Nat) → Prop) : Prop :=
  match Ms with
  | none => K noD
  | some _ => ∀ D : Comp.Gen Map → Nat → Nat, TieD Dl Sm R Gs D → K D

/-- **The state fact of `Ms` holds at every state** (track CU8): what a run lemma needs to read a field in `MsAt`'s
form at its own states (`MsAt.keep`).  A class, so that the run lemmas keep their positional callers; instances at
the default `none` and at the trivial fact (`msT`, the bundle `KUStepsGS.or` builds). -/
class MsOk (Ms : Option (GenSf Map → Prop)) : Prop where
  all : ∀ q, Ms = some q → ∀ s, q s

instance msOk_none : MsOk (Map := Map) Option.none := ⟨fun _ e => by cases e⟩

/-- `Ms` with its state fact made trivial (the measure form kept). -/
@[reducible] def msT : Option (GenSf Map → Prop) → Option (GenSf Map → Prop)
  | none => none
  | some _ => some fun _ => True

instance msOk_msT {Ms : Option (GenSf Map → Prop)} : MsOk (msT Ms) :=
  ⟨fun q e s => by cases Ms with
    | none => cases e
    | some _ => cases e; trivial⟩

instance msOk_true : MsOk (Map := Map) (some fun _ => True) := ⟨fun q e s => by cases e; trivial⟩

/-- **A `KeepI` field in `MsAt`'s form, read at the run's measure** (track CU8): at the default by `keepI_ofNoD`, at
`some q` the field itself at the measure under the tie, `q` from the caller (`hq`). -/
theorem MsAt.keepP {Γ α : Type} {Ms : Option (GenSf Map → Prop)} {Dl : Option (Comp.Gen Map → Nat → Nat)} {Sm : Bool}
    {R : List (Lazy S)} {Gs : List (GEl S Γ)} {I : GenSf Map → Prop} {P : GenSf Map → Prop} {ri : List Nat}
    {m : StateT (GenSf Map) Option α} {D : Comp.Gen Map → Nat → Nat} {X : GenSf Map → List Nat}
    {J : α → GenSf Map → Prop}
    {P' : GenSf Map → Prop}
    (h : MsAt Ms Dl Sm R Gs fun D => KeepI GenSf.g I (fun s => SqSel Ms s (P s)) ri m D X J)
    (hT : TieD Dl Sm R Gs D) (hP : ∀ s, P' s → P s) (hq : ∀ q, Ms = some q → ∀ s, P' s → q s) :
    KeepI GenSf.g I P' ri m D X J := by
  cases Ms with
  | none => exact keepI_pre (keepI_ofNoD h) hP
  | some q => exact keepI_pre (h D hT) fun s p => ⟨hq q rfl s p, hP s p⟩

/-- `MsAt.keepP` where the state fact holds at every state (`MsOk`: a run lemma at its own states). -/
theorem MsAt.keep {Γ α : Type} {Ms : Option (GenSf Map → Prop)} [MsOk Ms] {Dl : Option (Comp.Gen Map → Nat → Nat)}
    {Sm : Bool} {R : List (Lazy S)} {Gs : List (GEl S Γ)} {I : GenSf Map → Prop} {P : GenSf Map → Prop} {ri : List Nat}
    {m : StateT (GenSf Map) Option α} {D : Comp.Gen Map → Nat → Nat} {X : GenSf Map → List Nat}
    {J : α → GenSf Map → Prop}
    (h : MsAt Ms Dl Sm R Gs fun D => KeepI GenSf.g I (fun s => SqSel Ms s (P s)) ri m D X J)
    (hT : TieD Dl Sm R Gs D) : KeepI GenSf.g I P ri m D X J :=
  h.keepP hT (fun _ p => p) fun q e s _ => MsOk.all q e s

/-- **`MsAt`'s form from the old field** (track CU8): a `KeepI` at `noD` holds at every measure and under any more
pre. -/
theorem MsAt.of {Γ α : Type} {Ms : Option (GenSf Map → Prop)} {Dl : Option (Comp.Gen Map → Nat → Nat)} {Sm : Bool}
    {R : List (Lazy S)} {Gs : List (GEl S Γ)} {I : GenSf Map → Prop} {P : GenSf Map → Prop} {ri : List Nat}
    {m : StateT (GenSf Map) Option α} {X : GenSf Map → List Nat} {J : α → GenSf Map → Prop}
    (h : KeepI GenSf.g I P ri m noD X J) :
    MsAt Ms Dl Sm R Gs fun D => KeepI GenSf.g I (fun s => SqSel Ms s (P s)) ri m D X J := by
  cases Ms with
  | none => exact h
  | some q => exact fun D _ => keepI_pre (keepI_ofNoD h) fun _ p => p.2

/-- **A σ-generic `KeepI` field in `MsAt`'s form with no registers held outside, read at the run's measure and
registers** (track CU8; `MsAt.keepP` for the fields of `KUStepsG`, `leaf`). -/
theorem MsAt.keepG {Γ α σ : Type} {π : σ → Comp.Gen Map} {Ms : Option (σ → Prop)}
    {Dl : Option (Comp.Gen Map → Nat → Nat)} {Sm : Bool} {R : List (Lazy S)} {Gs : List (GEl S Γ)} {I : σ → Prop}
    {P P' : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {D : Comp.Gen Map → Nat → Nat} {X : σ → List Nat}
    {J : α → σ → Prop}
    (h : MsAt Ms Dl Sm R Gs fun D => KeepI π I (fun s => SqSel Ms s (P s)) ri m D (fun _ => []) J)
    (hT : TieD Dl Sm R Gs D) (hP : ∀ s, P' s → P s) (hq : ∀ q, Ms = some q → ∀ s, P' s → q s) :
    KeepI π I P' ri m D X J := by
  cases Ms with
  | none => exact keepI_pre (keepI_ofNoD h) hP
  | some q => exact fun s x s' p e i gx => h D hT s x s' ⟨hq q rfl s p, hP s p⟩ e i (gxd_right gx)

/-- **A history fact a field in `MsAt`'s form also asks** (track CU8): `X` alone at the default `Ms = none` (the old
pre), `X` and the history `Y` at `Ms = some _` (the step's run since an earlier state where the family held: what a
family needs when the step's own state does not say where its labels come from). -/
@[reducible] def MsHist {σ : Type} : Option (σ → Prop) → Prop → Prop → Prop
  | none, X, _ => X
  | some _, X, Y => X ∧ Y

theorem MsHist.mk {σ : Type} {Ms : Option (σ → Prop)} {X Y : Prop} (hx : X) (hy : Y) : MsHist Ms X Y := by
  cases Ms with
  | none => exact hx
  | some _ => exact ⟨hx, hy⟩

theorem MsHist.fst {σ : Type} {Ms : Option (σ → Prop)} {X Y : Prop} (h : MsHist Ms X Y) : X := by
  cases Ms with
  | none => exact h
  | some _ => exact h.1

/-- The history at `Ms` from the one at `msT Ms` (the bundle `KUStepsGS.or` builds), mapped. -/
theorem MsHist.ofT {Ms : Option (GenSf Map → Prop)} {X Y Y' : Prop} (h : MsHist (msT Ms) X Y)
    (f : ∀ q, Ms = some q → Y → Y') : MsHist Ms X Y' := by
  cases Ms with
  | none => exact h
  | some q => exact ⟨h.1, f q rfl h.2⟩

variable {Rk : SixRunK S Map} {Nw : Bool}

/-- **The invariant between `+collapse-lazy-atom` and the step that takes its atom** (track CU5, CALC-COL).  At the
default `Cs = false` the family at the collapse's ghost (`acG`), as before.  At `Cs = true` the family is NOT asked
there when the collapse answered a register: the start `s0` of the collapse rides (the family, the pre, the potential
of the goal's registers and the registers `E` held outside, the collapse's equation), for the composite fields
`ColForlAt` / `ColIncAt`; when it answered nothing the state is the start's, so the family itself. -/
@[reducible] def ColJ {Γ σ : Type} (Cs : Bool) (π : σ → Comp.Gen Map) (X : σ → List Nat) (D : Comp.Gen Map → Nat → Nat)
    (I : List (GEl S Γ) → σ → Prop) (col : NextL S → StateT σ Option (Option (Nat × Nat))) (Ac : Option (Γ → Nat → Γ))
    (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (E : List Nat) (x : Option (Nat × Nat)) (s1 : σ) :
    Prop :=
  SmSel Cs (I ((nex.goal, R, acG Ac γ x) :: Gs) s1)
    (match x with
      | Option.none => I ((nex.goal, R, γ) :: Gs) s1
      | some p => ∃ s0, I ((nex.goal, R, γ) :: Gs) s0 ∧ LL nex.laz (π s0) ∧ GXD D (π s0) (X s0 ++ (sarR nex.laz ++ E)) ∧
          col nex s0 = some (some p, s1))

/-- `ColJ` at an answer `none` is the family at the caller's ghost. -/
theorem colJ_none {Γ σ : Type} {Cs : Bool} {π : σ → Comp.Gen Map} {X : σ → List Nat} {D : Comp.Gen Map → Nat → Nat}
    {I : List (GEl S Γ) → σ → Prop} {col : NextL S → StateT σ Option (Option (Nat × Nat))} {Ac : Option (Γ → Nat → Γ)}
    {nex : NextL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {E : List Nat} {s : σ}
    (h : ColJ Cs π X D I col Ac nex R γ Gs E Option.none s) : I ((nex.goal, R, γ) :: Gs) s := by
  cases Cs
  · rw [← acG_none (Ac := Ac) (γ := γ)]; exact h
  · exact h

/-- `ColJ` is the family at the collapse's ghost but at `Cs = true` and a register answered. -/
theorem colJ_old {Γ σ : Type} {Cs : Bool} {π : σ → Comp.Gen Map} {X : σ → List Nat} {D : Comp.Gen Map → Nat → Nat}
    {I : List (GEl S Γ) → σ → Prop} {col : NextL S → StateT σ Option (Option (Nat × Nat))} {Ac : Option (Γ → Nat → Γ)}
    {nex : NextL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {E : List Nat} {x : Option (Nat × Nat)} {s : σ}
    (hx : ¬ (Cs = true ∧ x.isSome = true)) (h : ColJ Cs π X D I col Ac nex R γ Gs E x s) :
    I ((nex.goal, R, acG Ac γ x) :: Gs) s := by
  cases Cs
  · exact h
  · cases x with
    | none => rw [acG_none]; exact h
    | some p => exact absurd ⟨rfl, rfl⟩ hx

/-- **`+collapse-lazy-atom` answering a register, then `+forl` with the test's block, ONE step** (track CU5, CALC-COL):
from the family at the collapse's start `s0` (with its pre `LL` and the potential of the goal's registers and the
registers `ri` the test reads, taken before the collapse), the collapse's equation to `s1`, the label it answered
(`ForlAt`), the potential at `s1` and `forlTestO`'s equation, the family at the test's goal (as `KUStepsG.forl`).
Track CU9: the guard `Gd` at the goal's riders, the stack below and the collapse's start (the stack tie and the state
fact of `Ms`, `MsCol`; the default asks nothing). -/
def ColForlAt {Γ σ : Type} (π : σ → Comp.Gen Map) (lf : ∀ {α : Type}, CM Map α → StateT σ Option α)
    (I : List (GEl S Γ) → σ → Prop) (col : NextL S → StateT σ Option (Option (Nat × Nat))) (Hh : Bool)
    (Op : Option (Pole → Prop)) (D : Comp.Gen Map → Nat → Nat) (X : σ → List Nat)
    (Gd : List (Lazy S) → List (GEl S Γ) → σ → Prop := fun _ _ _ => True) : Prop :=
  ∀ (r o : Nat) (reg : Option Nat) (tst : Nat → Jmp → Jmp → Termin) (rs : List (Sure S)) (laz : Lazy S) (th : Jmp)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (ri : List Nat), NoA th →
    (∀ q y n, BlobOk Hh ⟨[], [], tst q y n⟩ Option.none Op ∧ getJmps (tst q y n) = [y, n]) →
    (∀ q ∈ reg.toList ++ rs.flatMap (fun t => flattenNeed t.ned), q ∈ ri) →
    ∀ (s0 s1 : σ) (x : Nat × Nat) (s' : σ), I ((CGoalL.next laz th, R, γ) :: Gs) s0 → Gd R Gs s0 → LL laz (π s0) →
      GXD D (π s0) (X s0 ++ (sarR laz ++ ri)) → col ⟨laz, th⟩ s0 = some (some (r, o), s1) → ForlAt o th (π s1) →
      GXD D (π s1) (X s1 ++ r :: ri) → forlTestO lf r o reg tst s1 = some (x, s') →
      I ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), rs.map ofSure ++ R, γ) :: Gs) s'

/-- **`%4`'s fresh argument register and its increment block, one step over a lift** (track CU5, CALC-COL; as
`forlTestO`): what follows `+collapse-lazy-atom` when it answered the register `pro` and the label `o`. -/
def incO {σ : Type} (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) (pro o : Nat) : StateT σ Option (Nat × Nat) := do
  let arg ← lf (re : CM Map Nat)
  let o' ← lf (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ : CM Map Nat)
  pure (arg, o')

/-- **`+collapse-lazy-atom` answering a register, then `%4`'s register and increment block, ONE step** (track CU5,
CALC-COL): as `ColForlAt`, to the family at the argument's goal (as `KUStepsG.inc`). -/
def ColIncAt {Γ σ : Type} (π : σ → Comp.Gen Map) (lf : ∀ {α : Type}, CM Map α → StateT σ Option α)
    (I : List (GEl S Γ) → σ → Prop) (col : NextL S → StateT σ Option (Option (Nat × Nat))) (Hh : Bool)
    (Op : Option (Pole → Prop)) (D : Comp.Gen Map → Nat → Nat) (X : σ → List Nat)
    (Gd : List (Lazy S) → List (GEl S Γ) → σ → Prop := fun _ _ _ => True) : Prop :=
  ∀ (pro o : Nat) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th →
    (∀ arg, BlobOk Hh ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ Option.none Op) →
    ∀ (s0 s1 : σ) (x : Nat × Nat) (s' : σ), I ((CGoalL.next laz th, R, γ) :: Gs) s0 → Gd R Gs s0 → LL laz (π s0) →
      GXD D (π s0) (X s0 ++ sarR laz) → col ⟨laz, th⟩ s0 = some (some (pro, o), s1) → ForlAt o th (π s1) →
      GXD D (π s1) (X s1 ++ [pro]) → incO lf pro o s1 = some (x, s') →
      I ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), R, γ) :: Gs) s'

/-- **A composite field asked the way a run at a measure reads it** (track CU9; `MsAt` for the fields `colForl` and
`colInc`, whose stack is bound inside): at the default `Ms = none` the old field, at `noD` with no guard; at
`Ms = some q` the field at EVERY measure `D`, guarded at the collapse's start by the stack tie (`TieD Dl Sm R Gs D`) and
the state fact `q`. -/
@[reducible] def MsCol {Γ σ : Type} (Ms : Option (σ → Prop)) (Dl : Option (Comp.Gen Map → Nat → Nat)) (Sm : Bool)
    (K : (Comp.Gen Map → Nat → Nat) → (List (Lazy S) → List (GEl S Γ) → σ → Prop) → Prop) : Prop :=
  match Ms with
  | none => K noD fun _ _ _ => True
  | some q => ∀ D : Comp.Gen Map → Nat → Nat, K D fun R Gs s => TieD Dl Sm R Gs D ∧ q s

/-- **The steps of the run over a goal stack** (track G1; G1b: stack elements with riders, `GEl`;
G1c: every step of the whole run).  `I` is indexed by the stack (`kurRG`), the running goal on top with
its riders.  Each field is a step of the run with the stack before and after it, read at `noD` as in
`KUStepsI`.  The steps that keep the stack are `KUStepsI` at every stack (`same`).  The steps that change
the top: `+past`, `+copy` of the first rider, a block then a goal at it (`tail`) are `KUBinI`'s;
`+split` and `+into` put the head (the recursion's tree) on top and the other tree rides on it; the
top's goal replaced by `+simple-next`, `+past-if`, `+lazy-bound`, the run of a leaf (`%0`, `%1` at a
goal with no tree: `leaf`); a hop block to the top's target retargets its tree (`hop`); `+fork` and
`+fork-sure` put the two kids on top with no rider and leave the goal's riders on a tree-less goal at
its target below them; `+sect` puts the `%pick` goal of its two hops on top, their fork tree riding on
it with those riders, and `join` does the same at the second hop of `%6` on a goal with no tree;
`+past` of a fork replaces the first rider (`pastFork`).  Track G1d: every element carries a ghost
(`GEl`), kept by each step on the top element like its riders; the kids of `+fork`, `+fork-sure` and
`dup0` get the goal's ghost, and `+sect` and `join` read the kids' ghosts `γ0`, `γ1` (the branch runs
start from a fresh ghost, `kur_reset`).  Track C9: `+sect` reads the `cond`s its two reads took (`cb`,
`cw`) only through the ghosts: a relation `Ck` (default `True`) that `rst` lets the ghost of a `%6`
branch record where the branch starts (`kur_reset` at `rst`), so that `+sect` gets `Ck γ1 cb` and `Ck γ0 cw`.
`KUStepsIS.toG` gives the instance at a constant family.  Track C9u: the hint switch `Hh` (default `true`):
at `false` the blocks of `tail`, `hop`, `hopJoin` are `BlobOk false` and the class of `same` is `NCRh false`
(no trace-hint op made), so that a family "no trace-hint op" has an instance; the run at `false` is
`kurs_runCn` over hint-free nomms.  Track C9w: the ghost law `Pd` of `+fork`'s pending element (default `none`:
the ghost kept), `pdG`.  Track C9y: the stack-tie switch `Sm` (default `false`), passed to `KUBinI` (no field reads
it; `KUStepsGS.sect` does).  Track C11 (U13 7.1, U14 7): the collapse ghost law `Ac`
(default `none`: the ghost kept): `+collapse-lazy-atom` marks the top's ghost with its atom register (`acG`), `forl`
and `%4`'s increment block (`inc`) give the caller's ghost back; the narrowing switch `Nr` (default `false`): at
`true` the class of `same` admits no `cond` writer (`NCRh .. true`, `KC`) and `brn` is asked at the `%pick` goal only.  Track C15 (H15 7.1, C10 4):
the per-block class `Ok` (default `none`, the old forms): at `some K` the ops `same` adds meet `K` (`NCRh .. Ok`,
`AddOk`) and the bodies `hop`, `hopJoin` and `KUBinI.tail` emit meet `K` at the emitting state (`OkSel`).  Track C16:
the hint pair's and `%4`'s blocks (`epil`, `prol`, `inc`) too.  Track C16 (O51w 3): the switch `Ns` (default `false`, the old
forms): at `true` `same` is asked only at the run's own steps (`NCRh .. Ns`, `SameStep`). -/
structure KUStepsG {Γ : Type} (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] {σ : Type}
    (π : σ → Comp.Gen Map) (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) (I : List (GEl S Γ) → σ → Prop)
    (Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop := fun _ _ _ => True) (Hh : Bool := true)
    (Pd : Option (Γ → Nat → Γ) := none) (Sm : Bool := false) (Op : Option (Pole → Prop) := Option.none)
    (Hg : Option (Γ → Pole → Γ) := none)
    (Ac : Option (Γ → Nat → Γ) := none) (Nr : Bool := false)
    (Ok : Option (Comp.Gen Map → Nat → List Pole → Prop) := none) (Ns : Bool := false)
    (Pm : Option (Γ → Γ) := none) (Tp : Option (Γ → Prop) := none) (Fk : Bool := false) (Cs : Bool := false)
    (Oh : Option (Γ → List Nat → Γ) := none)
    (Rj : CGoalL S → σ → NextL S → σ → NextL S → σ → Prop := fun _ _ _ _ _ _ => True) (Te : Prop := True)
    (Dl : Option (Comp.Gen Map → Nat → Nat) := none) (Ms : Option (σ → Prop) := none) : Prop
    extends KUBinI S Map π lf I NoA Hh Sm Op Ok Cs Oh.isSome Dl where
  same : ∀ Gs : List (GEl S Γ), KUStepsI S Map π lf (I Gs) (fun _ m => NCRh Hh m Op Nr Ok Ns) False
  /-- Track C9c: `+forl` on the top goal, at the label `+collapse-lazy-atom` returned (`ForlAt`: the goal's
  target or a block with no parameter).  Track CU1 (O51x 7.2): ONE step with the test's register and the test's block
  (`forlTestO`; `%3`: `reg = none`, `tst = %clq`, no new rider; `%5`: `reg` its second operand's register, `tst` the
  `%eqq` on its first, whose tree rides, `rs`): the test's goal on top at the test's block, the caller's ghost back.
  The registers the test reads that are not fresh are counted (`ri`).  Track CU5 (CALC-COL): nothing at the switch
  `Cs = true`, where `+collapse-lazy-atom` and this step are ONE step (`KUStepsGS.colForl`). -/
  forl : ∀ (r o : Nat) (reg : Option Nat) (tst : Nat → Jmp → Jmp → Termin) (rs : List (Sure S)) (laz : Lazy S) (th : Jmp)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (ri : List Nat), NoA th →
    (∀ q y n, BlobOk Hh ⟨[], [], tst q y n⟩ Option.none Op ∧ getJmps (tst q y n) = [y, n]) →
    SmSel Cs (KeepI π (I ((CGoalL.next laz th, R, acG Ac γ (some (r, o))) :: Gs))
      (fun s => ForlAt o th (π s) ∧ ∀ q ∈ reg.toList ++ rs.flatMap (fun t => flattenNeed t.ned), q ∈ ri) (r :: ri)
      (forlTestO lf r o reg tst) noD (fun _ => [])
      (fun x => I ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), rs.map ofSure ++ R, γ) :: Gs))) True
  split : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
    KeepI π (I ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz (π s)) (sarR nex.laz) (lf (splitL nex)) noD (fun _ => [])
      (fun x => I ((CGoalL.next x.1 (jmp0 x.2.2), x.2.1 :: R, γ) :: Gs))
  into : ∀ (nex : NextL S) (axe : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
    KeepI π (I ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz (π s)) (sarR nex.laz) (lf (intoL nex axe)) noD (fun _ => [])
      (fun x => I ((CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R, γ) :: Gs))
  simpleNext : ∀ (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), GoalJ NoA goal →
    KeepI π (I ((goal, R, γ) :: Gs)) (fun s => LG goal (π s)) (sarG goal) (lf (simpleNextL goal)) noD (fun _ => [])
      (fun x => I ((x.goal, R, γ) :: Gs))
  pastIf : ∀ (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)), NoA nex.th →
    KeepI π (I ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz (π s)) (sarR nex.laz) (lf (pastIfL snd nex nom region)) noD
      (fun _ => []) (fun x => I ((x.goal, R, γ) :: Gs))
  lazyBound : ∀ (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
    KeepI π (I ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz (π s)) (sarR nex.laz) (lf (lazyBound nex region)) noD
      (fun _ => []) (fun x => I ((x.goal, R, γ) :: Gs))
  copyAll : ∀ (nex : NextL S) (bys : List (Lazy S)) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
    KeepI π (I ((nex.goal, bys ++ R, γ) :: Gs)) (fun s => LG nex.goal (π s) ∧ ∀ b ∈ bys, LL b (π s))
      (sarR nex.laz ++ bys.flatMap sarR) (lf (copyAll nex bys)) noD (fun _ => []) (fun x => I ((x.goal, R, γ) :: Gs))
  leaf : ∀ (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)), ((∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th) →
    GoalJ NoA goal →
    MsAt Ms Dl Sm R Gs fun D => KeepI π (I ((goal, R, γ) :: Gs)) (fun s => SqSel Ms s (LG goal (π s))) (sarG goal)
      (lf (runLC env sup nm goal region)) D (fun _ => []) (fun x => I ((x.goal, R, γ) :: Gs))
  hop : ∀ (b : Blob) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), BlobOk Hh b Option.none Op →
    (∀ j ∈ getJmps b.fin, NoA j) → b.fin = Termin.hop th →
    KeepI π (I ((CGoalL.next laz th, R, γ) :: Gs)) (fun s => OkSel Ok (π s) b.body (OhOn Oh (RegFree b.body))) [] (lf (emit b : CM Map Nat)) noD (fun _ => [])
      (fun o => I ((CGoalL.next laz (jmp0 o), R, γ) :: Gs))
  /-- Track C9w: the pending element (the riders on a tree-less goal at the target) gets the ghost `pdG Pd γ rc`.
  Track CU1 (CALC-ENT): and the mark `pmG Pm`; at the switch `Fk = true` the field is over the two steps `re` and
  `+fork` (the family at the state before `re`, where the test register `rc` is `re`'s).  Track CU8 (CALC-MS, the
  parameter `Ms` of this structure; `none` is the old field): at `Ms = some q` the form over the two steps is asked
  at every measure under the stack tie, with `q` and the potential of the goal's tree at the state BEFORE `re` (there
  `rc` is at `re`, so at the floor `keyDK` it is defined in no block and a register of no tree of the stack). -/
  fork : ∀ (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), SmSel Fk
    (KeepI π (I ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz (π s)) (sarR nex.laz) (lf (forkL nex rc)) noD (fun _ => [])
      (fun x => I ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) nex.th, R, pmG Pm (pdG Pd γ rc)) :: Gs)))
    (MsAt Ms Dl Sm R Gs fun D => ∀ (s0 s : σ) x s', I ((nex.goal, R, γ) :: Gs) s0 →
      SqSel Ms s0 (MsHist Ms (lf (re : CM Map Nat) s0 = some (rc, s)) (GXD D (π s0) (sarR nex.laz))) → LL nex.laz (π s) →
      lf (forkL nex rc) s = some (x, s') → GXl (π s).re (sarR nex.laz) →
      I ((x.1.goal, [], γ) :: (x.2.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R, pmG Pm (pdG Pd γ rc)) :: Gs) s')
  /-- Track C9f: over the two `oo` and `+fork-sure` as one step (`forkSureO`), at a goal whose jump passes
  nothing. -/
  forkSure : ∀ (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th →
    noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true →
    KeepI π (I ((CGoalL.next laz th, R, γ) :: Gs)) (fun _ => True) (flattenNeed laz.sure.ned)
      (forkSureO lf laz.sure th.there) noD (fun _ => [])
      (fun x => I ((CGoalL.next (ofSure x.2.1) (jmp0 x.1.1), [], γ) :: (CGoalL.next (ofSure x.2.2) (jmp0 x.1.2), [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) th, R, pmG Pm γ) :: Gs))
  /-- Track C9g (C10b 7.1, option (b)): branch 0's hop and the join of `%6` on a goal with no register as ONE
  step (the join alone is false at `DI`: its hop may make a label reached that branch 0's tree reads).  Track CU4
  (D4): at `Nr = true` the goal `G` holds no register (`sarG G = []`, what the one call site `kur_n6G` has): the
  step drops `G`'s tree, and a family that reads every tree of the stack does not hold past it otherwise.  Track CU5
  (CALC-JOIN, DF3's ask): the step is also given what the one call site has in hand: `G` is no `%next` goal, the two
  blocks have no body, and, under a top predicate (`TpOn Tp`), the state `sp` the `%6` parked its goal at: the family
  there before the park (the unparked ghost `γ`) and at branch 1's start (parked, branch 1's ghost `γ1` on top), with
  the one relation the calculus carries over the two branch runs: `bo` and `re` of `sp` are at most those of `s` (the
  state before branch 0's hop).  The calculus holds NO frame of the blocks over the two runs.  Track CU6 (CALC-JOIN2,
  DF4's ask): there too, the two branch runs themselves, in the run relation `Rj` of the bundle (default `True`;
  `KUStepsGS` puts `rjK Rk`: two runs of `Rk` at one `env`, `snd`, `sup`, `region`): branch 1's from `sp` to a state
  `s4` with the result `nex1`, branch 0's from `s4` to `s` with the result `nex0`, the two results' goals, and the
  family at branch 0's start `s4` (branch 0's ghost on top).  So a family reads the frame of the blocks over the two
  runs off its own run lemma (`RunPost.keep`). -/
  hopJoin : ∀ (b0 b : Blob) (l0 l1 : Lazy S) (th0 th1 : Jmp) (G : CGoalL S) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)), BlobOk Hh b0 Option.none Op → (∀ j ∈ getJmps b0.fin, NoA j) → b0.fin = Termin.hop th0 → BlobOk Hh b Option.none Op →
    (∀ j ∈ getJmps b.fin, NoA j) → b.fin = Termin.hop th1 → (Nr = true → sarG G = []) →
    (∀ laz th, G ≠ CGoalL.next laz th) → b0.body = [] → b.body = [] → ∀ (s : σ) y s1 n s',
    lf (emit b0 : CM Map Nat) s = some (y, s1) → lf (emit b : CM Map Nat) s1 = some (n, s') →
    TpOn Tp (∃ sp, I ((G, R, γ) :: Gs) sp ∧ I ((G, [], γ1) :: (G, [], γ) :: (G, R, pkG Tp Pm γ) :: Gs) sp ∧
      (π sp).bo ≤ (π s).bo ∧ (π sp).re ≤ (π s).re ∧
      ∃ (s4 : σ) (nex1 nex0 : NextL S), Rj G sp nex1 s4 nex0 s ∧ nex1.goal = CGoalL.next l1 th1 ∧
        nex0.goal = CGoalL.next l0 th0 ∧ I ((G, [], γ0) :: (nex1.goal, [], γ1) :: (G, R, pkG Tp Pm γ) :: Gs) s4) →
    OkSel Ok (π s) b0.body (OkSel Ok (π s1) b.body (I ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, pkG Tp Pm γ) :: Gs) s)) →
    TpImp Tp γ1 (TpImp Tp γ (I ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s'))
  /-- Track DF2 (CALC-DF): under a top predicate the goal of a `%6` at a goal with no register is parked with the mark
  `pmG Pm` (two copies with no rider on top of it), in place of `GFam.dup0` twice; `hopJoin` takes the mark off.
  `True` at the default `Tp = none`. -/
  park : ∀ {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} (s : σ), (∀ laz th, G ≠ CGoalL.next laz th) →
    I ((G, R, γ) :: Gs) s → TpOn Tp (I ((G, [], γ) :: (G, [], γ) :: (G, R, pmG Pm γ) :: Gs) s) := by
      exact fun _ _ _ => trivial
  pastFork : ∀ (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)),
    KeepI π (I ((G, laz :: R, γ) :: Gs)) (fun _ => True) [] (lf (liftO (pastFork cod laz nom) : CM Map (Lazy S))) noD
      (fun _ => []) (fun l => I ((G, l :: R, γ) :: Gs))
  /-- Track C9: a `%6` branch starts from a ghost that may record the `cond` read where it starts
  (`kur_reset` at `rst`); `+sect` reads both (`Ck γ1 cb`, `Ck γ0 cw`).  At the default `Ck` (`True`) the ghost is
  kept.  Track C9i: `Ck` also sees the element's goal. -/
  rst : ∀ {g : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} (s : σ), I ((g, R, γ) :: Gs) s →
    ∃ γ', I ((g, R, γ') :: Gs) s ∧ Ck γ' g (π s).cond
  ckAny : ∀ (g : CGoalL S) (c : Map (Nat × List Nat)) (γ : Γ), ∃ γ', Ck γ' g c
  /-- Track C10: at a hint ghost law, the hint pair's epilogue (a hop block of one epilogue op) moves the top's ghost
  to `hgG Hg γ op`.  Nothing at the default (`hop` takes it). -/
  epil : HgOn Hg (∀ (op : Pole) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), HintEpil op →
    NoA th → KeepI π (I ((CGoalL.next laz th, R, γ) :: Gs)) (fun s => OkSel Ok (π s) [op] True) [] (lf (emit ⟨[], [op], Termin.hop th⟩ : CM Map Nat))
      noD (fun _ => []) (fun o => I ((CGoalL.next laz (jmp0 o), R, hgG Hg γ op) :: Gs))) := by exact trivial
  /-- Track CU5 (CALC-HOP, DF2's ask), MAKE: at a law `Oh` of made registers, the step `re` of the dynamic hint (its
  register `toke` is the one the epilogue's op `%hde` reads) hands the family the ghost `ohG Oh γ [toke]`, from the
  family at the state before the step and the step's equation.  Nothing at the default. -/
  ohRe : OhOn Oh (∀ (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : σ) (toke : Nat) (s' : σ),
    lf (re : CM Map Nat) s = some (toke, s') → I ((G, R, γ) :: Gs) s → I ((G, R, ohG Oh γ [toke]) :: Gs) s') := by
      exact trivial
  /-- Track CU5 (CALC-HOP), MAKE: the same for `%mean`'s sub-need (`needOrdAllocRegs`; the epilogue's op `%hme`
  reads its registers, `%hce` reads none). -/
  ohNeed : OhOn Oh (∀ (bNed : NeedOrd) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : σ)
    (subNed : Need) (s' : σ), lf (needOrdAllocRegs bNed : CM Map Need) s = some (subNed, s') → I ((G, R, γ) :: Gs) s →
    I ((G, R, ohG Oh γ (flattenNeed subNed)) :: Gs) s') := by exact trivial
  /-- Track CU5 (CALC-HOP), USE: at a law `Oh` the epilogue of a hint pair (a hop block with the ONE op `op`), in
  place of `hop` / `epil`: from the ghost that holds the made registers `l`, with the two syntactic facts the two call
  sites have in hand: the op defines no register and reads only registers of `l`.  The registers are taken off the
  ghost (`hgG Hg γ op` as `epil` leaves it, `γ` with no hint law). -/
  epilO : OhOn Oh (∀ (op : Pole) (l : List Nat) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
    HintEpil op → NoA th → aliasDst op = none → (∀ z, OpsRF [op] z → z ∈ l) →
    KeepI π (I ((CGoalL.next laz th, R, ohG Oh γ l) :: Gs)) (fun s => OkSel Ok (π s) [op] True) []
      (lf (emit ⟨[], [op], Termin.hop th⟩ : CM Map Nat))
      noD (fun _ => []) (fun o => I ((CGoalL.next laz (jmp0 o), R, hgG Hg γ op) :: Gs))) := by exact trivial
  /-- Track CU6 (CALC-TAIL, DF4's ask), USE: at a law `Oh` of made registers, `tail` from the ghost that holds the
  registers `ls` the site's `re`s made (`ohRe` put them there, one list per `re`; every step between is taken at that
  ghost), in place of `KUBinI.tail`: with the site form of the block (`TailSite` over the made registers: what it
  reads first, what it defines, the new trees; `TailJE`: its jumps go to the old goal's targets or to end blocks), or
  the escape `Te` of the bundle (default `True`; `KUStepsGS` puts `Pd = none ∨ Hg = none ∨ Nw = false`: the blocks
  that read a register made EARLIER come here only with no ghost law for them: the fork's test `brn`, the hint's
  prologue `prol`, and the call blocks of `tailBondS` with no entry; `%4`'s increment after a collapse that returned a
  register is `incO`).  The made registers are taken off the ghost.  Nothing at the default, where `KUBinI.tail` is
  asked (it is NOT asked at a law: the switch `To` of `KUBinI` is `Oh.isSome`). -/
  tailO : OhOn Oh (∀ (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (ri : List Nat) (ls : List (List Nat)), BlobOk Hh b Option.none Op → (∀ j ∈ getJmps b.fin, NoA j) →
    (Cs = true → ∀ q ∈ sarG G, q ∈ blockDefs b) → TailSite G b sur rs ls.flatten ∨ Te →
    KeepI π (I ((G, R, ohGs Oh γ ls) :: Gs))
      (fun s => OkSel Ok (π s) b.body (TailJ G b (π s) ∧ TailR sur rs ri (π s) ∧ (TailJE G b (π s) ∨ Te))) ri
      (lf (emit b : CM Map Nat)) noD (fun _ => [])
      (fun o => I ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs))) := by exact trivial
  /-- Track CU6 (CALC-TAIL), USE: at a law `Oh` and no collapse ghost law, `%4`'s increment block `[inc arg pro]` after
  a collapse that returned the register `pro` and the label `o` (the block hops there): `arg` is made (on the ghost),
  `pro` is the collapse's.  In place of `tail`; with a collapse ghost law the block is `inc`'s. -/
  incO : OhOn Oh (∀ (arg pro o : Nat) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (ri : List Nat),
    BlobOk Hh ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ Option.none Op → Ac = none →
    (Cs = true → sarG G = []) →
    KeepI π (I ((G, R, ohG Oh γ [arg]) :: Gs))
      (fun s => OkSel Ok (π s) [Pole.inc arg pro] (TailJ G ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ (π s) ∧ TailR (fun _ => (lazyReg arg : Sure S)) (fun _ => []) ri (π s))) ri
      (lf (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ : CM Map Nat)) noD (fun _ => [])
      (fun o' => I ((CGoalL.next (ofSure (lazyReg arg)) (jmp0 o'), R, γ) :: Gs))) := by exact trivial
  /-- Track CU6 (CALC-TAIL): made registers no `tail` takes are dropped from the ghost (`%5` at a `%next` goal whose
  collapse returned a register: the test's block is `forl`'s). -/
  ohOff : OhOn Oh (∀ (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (l : List Nat) (s : σ),
    I ((G, R, ohG Oh γ l) :: Gs) s → I ((G, R, γ) :: Gs) s) := by exact trivial
  /-- Track C10: at a hint ghost law, the prologue (a hop block of the matching push) from the moved ghost gives the
  caller's ghost `γ` back, the tree `sur o` on top (as `tail` with no new rider).  Nothing at the default. -/
  prol : HgOn Hg (∀ (op : Pole) (t : Jmp) (sur : Nat → Sure S) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (ri : List Nat), HintEpil op → NoA t →
    KeepI π (I ((G, R, hgG Hg γ op) :: Gs))
      (fun s => OkSel Ok (π s) [hintPush op] (TailJ G ⟨[], [hintPush op], Termin.hop t⟩ (π s) ∧ TailR sur (fun _ => []) ri (π s))) ri
      (lf (emit ⟨[], [hintPush op], Termin.hop t⟩ : CM Map Nat)) noD (fun _ => [])
      (fun o => I ((CGoalL.next (ofSure (sur o)) (jmp0 o), R, γ) :: Gs))) := by exact trivial
  /-- Track C11: at a collapse ghost law, `%4`'s increment block `[inc arg pro]` (a hop to the label `+collapse-lazy-atom`
  returned with `pro`) from the marked ghost (`acG`): the argument's goal on top (as `tail`), the caller's ghost `γ`
  back.  Nothing at the default (`tail` takes it, `KUStepsG.incK`). -/
  inc : PdOn Ac (∀ (arg pro o : Nat) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (ri : List Nat),
    BlobOk Hh ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ Option.none Op →
    KeepI π (I ((G, R, acG Ac γ (some (pro, o))) :: Gs))
      (fun s => OkSel Ok (π s) [Pole.inc arg pro] (TailJ G ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ (π s) ∧ TailR (fun _ => (lazyReg arg : Sure S)) (fun _ => []) ri (π s))) ri
      (lf (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ : CM Map Nat)) noD (fun _ => [])
      (fun o' => I ((CGoalL.next (ofSure (lazyReg arg)) (jmp0 o'), R, γ) :: Gs))) := by exact trivial

/-- **`%mean`'s prologue bond, one step of the stack** (track C9f): `+soft-new` of the `%mean` entry at the
prologue's hop `prol` (its need `subNed`), then `+soft-bond` of the argument `⟨ofSure ⟨subNed, ∅⟩, jmp0 prol⟩`
there (`meanS`), so that a consumer sees the moved entry's need is the bond's (`c.ned = subNed`). -/
def meanBondS (prol : Nat) (b : Bell) (subNed : Need) (t : Nat) (aux : Option (Nat × Noun)) (region : List Nat) :
    CMS Map (NextL S) := do
  softNew prol 2 b Option.none subNed NeedOrd.none 0 t aux
  softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩ : NextL S) region

/-- **A block, `+soft-new` at it when `c` is an entry, then `+soft-bond` of the sure goal there when the block
is soft** (track C9o): one step of the stack for the call's block and its bond on the direct call path
(`callLS`: kinds 0 and 1, or no entry without `sof`), the memo-keyed call (no entry), and `%mean`'s prologue
(kind 2, `meanS`).  The entry put is `c` with the block as its labels (`+soft-new`); its own labels and `req`
are not read. -/
def tailBondS (b : Blob) (c : Option SoftCall) (sur : Sure S) (region : List Nat) : CMS Map (NextL S) :=
  liftS (emit b : CM Map Nat) >>= fun o =>
    (match c with
      | some e => softNew o e.kin e.b e.rin e.ned e.sur e.pro e.out e.aux
      | Option.none => (pure () : CMS Map Unit)) >>= fun _ =>
    withSoft fun sf => if sf o then softBond (⟨ofSure sur, jmp0 o⟩ : NextL S) region else pure ⟨ofSure sur, jmp0 o⟩

/-- **The block of `tailBondS` fits its entry** (track C9o): kind 0 a hop to `out` (the call block after
`+kerf`), kind 1 any (the tail call), kind 2 a hop whose target is `out` (the prologue); no other kind (W28s:
the call paths make kinds 0 and 1 only). -/
def NewFit (b : Blob) : Option SoftCall → Prop
  | Option.none => True
  | some e => (e.kin = 0 ∧ b.fin = Termin.hop (jmp0 e.out)) ∨ e.kin = 1 ∨
      (e.kin = 2 ∧ ∃ t, b.fin = Termin.hop t ∧ t.there = e.out)

/-- **The bond of a `%mean` entry is its own need** (track C9s, W28v 7.1): an entry of kind 2 (`%mean`'s prologue,
`kurs_meanS`) is bonded at the sure need `⟨e.ned, ∅⟩`, so the moved entry's root is at a pure path of the bond's
need (what `MI` reads at the combined step). -/
def NewSur (c : Option SoftCall) (sur : Sure S) : Prop := ∀ e ∈ c, e.kin = 2 → sur = ⟨e.ned, HoonSet.empty⟩

/-- **The epilogue of `tailBondS`'s entry is an old label** (track C9o; `%mean` emits it before the formula's
run). -/
def NewLab (c : Option SoftCall) (g : Comp.Gen Map) : Prop := ∀ e ∈ c, ∀ a body, e.aux = some (a, body) → a < g.bo

/-- **The run from `%mean`'s epilogue to its prologue** (track C9p): for an entry with an epilogue `a`, a state
`s0` where the family holds at some stack, the epilogue's emit from `s0` (so `a` is `s0`'s `bo`), a run of the
formula (`Rk`, the run kind of the family's sub-runs) and `+lazy-bound` reaching `s`.  What `tailBond` reads
(under `Hr`) to see that no `plain` / `last` is the epilogue (`NewFree`).  Track C9q: the stack at `s0` has the
top `%next l t` (`t` passing nothing), the epilogue is a hop to `t` with no parameter, and the formula runs at
`%next l` to the epilogue: the formula's run starts where its post (`runOK_runLCS2`) applies. -/
def EpilHist {Γ : Type} (I : List (GEl S Γ) → GenSf Map → Prop) (Rk : SixRunK S Map) (c : Option SoftCall)
    (s : GenSf Map) : Prop :=
  ∀ e ∈ c, ∀ a body, e.aux = some (a, body) → ∃ (l : Lazy S) (t : Jmp) (R0 : List (Lazy S)) (γ0 : Γ)
    (Gs0 : List (GEl S Γ)) (s0 s1 s2 : GenSf Map) (ops : List Pole)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (q : Nomm) (region : List Nat)
    (x1 x2 : NextL S), I ((CGoalL.next l t, R0, γ0) :: Gs0) s0 ∧ NoA t ∧
    liftS (emit ⟨[], ops, Termin.hop t⟩ : CM Map Nat) s0 = some (a, s1) ∧
    Rk env snd sup q (CGoalL.next l (jmp0 a)) region s1 = some (x1, s2) ∧
    liftS (lazyBound x1 region : CM Map (NextL S)) s2 = some (x2, s)

/-- `EpilHist` of no entry, or of an entry with no epilogue. -/
theorem epilHist_none {Γ : Type} {I : List (GEl S Γ) → GenSf Map → Prop} {Rk : SixRunK S Map} {c : Option SoftCall}
    (h : ∀ e ∈ c, e.aux = Option.none) (s : GenSf Map) : EpilHist I Rk c s :=
  fun e he a body ha => by rw [h e he] at ha; cases ha

/-- **`EpilHist` at a weaker family** (track C9s): the history reads the family at its start state only. -/
theorem EpilHist.mono {Γ : Type} {I I' : List (GEl S Γ) → GenSf Map → Prop} {Rk : SixRunK S Map} {c : Option SoftCall}
    {s : GenSf Map} (h : EpilHist I Rk c s) (hI : ∀ Gs s, I Gs s → I' Gs s) : EpilHist I' Rk c s := by
  intro e he a body ha
  obtain ⟨l, t, R0, γ0, Gs0, s0, s1, s2, ops, env, snd, sup, q, region, x1, x2, h0, rest⟩ := h e he a body ha
  exact ⟨l, t, R0, γ0, Gs0, s0, s1, s2, ops, env, snd, sup, q, region, x1, x2, hI _ _ h0, rest⟩

/-- **The two branch runs of a `%6` at a goal with no register, as runs of `Rk`** (track CU6, CALC-JOIN2): the run
relation `KUStepsGS` gives `KUStepsG.hopJoin`: branch 1's run (a term `r`) from `sp` to `s4`, branch 0's (a term `q`)
from `s4` to `s`, at one `env`, `snd`, `sup`, `region`. -/
def rjK {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] (Rk : SixRunK S Map) (G : CGoalL S) (sp : GenSf Map)
    (nex1 : NextL S) (s4 : GenSf Map) (nex0 : NextL S) (s : GenSf Map) : Prop :=
  ∃ env snd sup q r region, Rk env snd sup r G region sp = some (nex1, s4) ∧ Rk env snd sup q G region s4 = some (nex0, s)

/-- **The soft run's steps over a goal stack** (track G1; G1c: the whole soft run): `KUStepsG` lifted by
`liftS`; the soft writes and the potential at every stack (`sameS`); the soft steps that change the top:
`+kerf` (the kerned register's tree at the kerf's hop), `+soft-bond`, `+mede` (a bunt tree at its
block), `+lazy-shut` of the first rider (G1b); and two laws: `+leap`'s split of the top's tree (its
rest stays, the `bys` ride on it) and a tree with no need dropped (`drop`, the call's drop path).  Track C9w:
the ghost law `Pd` of `+fork`'s pending element (default `none`), its own fork path's tail `brn`, and `+sect`'s start
invariant through `PdStart`.  Track C9y: the switch `Sm` (default `false`): at `true` `+sect`'s field is at every
measure that counts the stack below (`TieD`), with the run's potential `softX Rq` and the two trees' registers.  Track C11: the collapse ghost law `Ac` (`collapse`'s post at
`acG Ac γ x`) and the narrowing switch `Nr` (`sameS` at `NCRh .. Nr`, `brn` at `%pick` at `true`), both passed to
`KUStepsG`.  Track C15 (C13 7.2): the floor `Dl` of `+sect`'s measure at `Sm = true` (default `none`; `DlSel`): at `some f`
the field is asked at the measures above `f` only (`some defD`: a family sees the definitions there).  Track C15 (H15 7.1): the per-block class `Ok`
(default `none`), passed to `KUStepsG`, also asked of `sameS`'s added ops and of `brn`'s body.  Track C16: and of the bodies `tailBond` and
`prolBond` emit.  Track C16: the switch `Ns`
(default `false`), passed to `KUStepsG`; at `true` `sameS` too is asked only at the run's own steps (`SameStep`). -/
structure KUStepsGS {Γ : Type} (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map]
    (I : List (GEl S Γ) → GenSf Map → Prop) (Rq : Map SoftCall → List Nat := fun _ => [])
    (Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop := fun _ _ _ => True) (Hr : Prop := False)
    (Rk : SixRunK S Map := runLCS2) (Nw : Bool := false) (Hh : Bool := true) (Pd : Option (Γ → Nat → Γ) := none)
    (Sm : Bool := false) (Op : Option (Pole → Prop) := Option.none) (Hg : Option (Γ → Pole → Γ) := none)
    (Ac : Option (Γ → Nat → Γ) := none) (Nr : Bool := false) (Dl : Option (Comp.Gen Map → Nat → Nat) := none)
    (Ok : Option (Comp.Gen Map → Nat → List Pole → Prop) := none) (Ns : Bool := false)
    (Pm : Option (Γ → Γ) := none) (Tp : Option (Γ → Prop) := none) (Fk : Bool := false) (Cs : Bool := false)
    (Oh : Option (Γ → List Nat → Γ) := none) (Sq : Option (GenSf Map → Prop) := none)
    (Ms : Option (GenSf Map → Prop) := none) : Prop
    extends KUStepsG S Map GenSf.g (fun m => liftS m) I Ck Hh Pd Sm Op Hg Ac Nr Ok Ns Pm Tp Fk Cs Oh (rjK Rk)
      (Pd = none ∨ Hg = none ∨ Nw = false) Dl Ms where
  sameS : ∀ Gs : List (GEl S Γ), KUStepsIS S Map (I Gs) Rq (fun _ m => NCRh Hh m Op Nr Ok Ns) False Nw
  /-- Track C9c: `+collapse-lazy-atom` on the top goal's tree (its gates ask parts of the tree's sure needs
  of the soft calls at the tree's labels, which only the stack knows).  Track C9h: pre `LL` (the tree's labels
  below `bo`, as `kerf`). -/
  collapse : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
    SmSel Cs (KeepI GenSf.g (I ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz) (collapseLazyAtomLS (Map := Map) nex) noD
      (softX Rq) (fun x => I ((nex.goal, R, acG Ac γ x) :: Gs))) True
  /-- Track CU5 (CALC-COL): at the switch `Cs = true`, `+collapse-lazy-atom` answering a register and `+forl` with the
  test's block (`forlTestO`) as ONE step (`ColForlAt`): the family is not asked between the two (the atom may be an old
  root of the goal's need at an old block, read by the proxies of the crash fills, until `+forl`'s join takes it as its
  parameter).  Nothing at the default `false` (`collapse` then `forl`). -/
  colForl : SmSel Cs True (MsCol Ms Dl Sm fun D Gd =>
      ColForlAt GenSf.g (fun m => liftS m) I (collapseLazyAtomLS (Map := Map)) Hh Op D (softX Rq) Gd) := by
    exact trivial
  /-- Track CU5 (CALC-COL): likewise `+collapse-lazy-atom` answering a register, `%4`'s fresh argument register and its
  increment block as ONE step (`ColIncAt`).  Nothing at the default `false` (`collapse` then `inc` / `tail`). -/
  colInc : SmSel Cs True (MsCol Ms Dl Sm fun D Gd =>
      ColIncAt GenSf.g (fun m => liftS m) I (collapseLazyAtomLS (Map := Map)) Hh Op D (softX Rq) Gd) := by
    exact trivial
  /-- Track C9g: the rider rides on a goal whose target is `+kern`'s label `o` (its root is read at `o`).  Track C9s
  (W28u 7.1): `o` is the label emitted last (`o + 1 = bo`: at both call sites the hop or the branch just emitted). -/
  lazyShut : ∀ (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
    MsAt Ms Dl Sm R Gs fun D =>
    KeepI GenSf.g (I ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs))
      (fun s => SqSel Ms s (MsHist Ms (LL laz s.g ∧ o + 1 = s.g.bo)
        (∃ (s1 : GenSf Map) (G1 : CGoalL S) (γ1 : Γ) (b : Blob), I ((G1, laz :: R, γ1) :: Gs) s1 ∧
          liftS (emit b : CM Map Nat) s1 = some (o, s)))) (sarR laz)
      (lazyShutS (Map := Map) o laz) D (softX Rq) (fun l => I ((CGoalL.next l0 (jmp0 o), l :: R, γ) :: Gs))
  /-- Track CU8 (CALC-MS): `lazyShut` and `kerf` in `MsAt`'s form: at `Ms = some q` at the run's measure under the
  stack tie, the pre with `q`.  `lazyShut` then also has the history of its label (`MsHist`): the family held, at
  the same riders under some goal and ghost, at the state whose `+emit` made `o` (both call sites emit the hop or the branch
  just before; without it the field is FALSE at a family that asks `o` to be a label of the run, CU3's finding). -/
  kerf : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
    MsAt Ms Dl Sm R Gs fun D =>
    KeepI GenSf.g (I ((nex.goal, R, γ) :: Gs)) (fun s => SqSel Ms s (LL nex.laz s.g)) (sarR nex.laz) (kerfS (Map := Map) nex) D (softX Rq)
      (fun x => I ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs))
  /-- Track C9o: asked only at `Nw = false` (pre `NewOk Nw`; at `true` the bond is in `tailBond`).  Track CU3: at
  the switch `Nr = true` asked only at a SURE goal (`+soft-bond` bonds `sure.laz.nex` alone: a goal's forks and
  bonds would be dropped, and a family that reads the old top's whole tree does not hold there; its only call
  site, `tailBondS`, passes `ofSure sur`).  Nothing more at the default `false`. -/
  softBond : ∀ (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
    KeepI GenSf.g (I ((nex.goal, R, γ) :: Gs)) (fun _ => NewOk Nw ∧ (Nr = true → nex.laz = ofSure nex.laz.sure))
      (sarR nex.laz) (softBond (Map := Map) nex region) noD
      (softX Rq) (fun x => I ((x.goal, R, γ) :: Gs))
  /-- Track C9f: `%mean`'s prologue, `+soft-new` then `+soft-bond` at the prologue's hop (`meanBondS`).  Track C9o:
  asked only at `Nw = false`. -/
  meanBond : ∀ (prol : Nat) (b : Bell) (subNed : Need) (t : Nat) (aux : Option (Nat × Noun)) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
    KeepI GenSf.g (I ((CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol), R, γ) :: Gs)) (fun _ => NewOk Nw)
      (sarR (ofSure (⟨subNed, HoonSet.empty⟩ : Sure S))) (meanBondS (S := S) (Map := Map) prol b subNed t aux region) noD (softX Rq)
      (fun x => I ((x.goal, R, γ) :: Gs))
  /-- Track CU8 (CALC-MS): in `MsAt`'s form, as `kerf`. -/
  mede : ∀ (th : Jmp) (som : Noun) (laz : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th →
    MsAt Ms Dl Sm R Gs fun D =>
    KeepI GenSf.g (I ((CGoalL.next laz th, R, γ) :: Gs)) (fun s => SqSel Ms s True) (sarR laz) (medeLS (Map := Map) th som laz) D
      (softX Rq) (fun o => I ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs))
  /-- Track C9i: the ghosts record the branches' goals too (`Ck γ g c`), and the ends `+sect` joins are those
  goals' targets.  Track C9j (moved here from `KUStepsG`): `+sect` reads the arm's run since its start `s0`
  (`SixHist`) and the invariant at `s0`.  Track C9k: the history only where `Hr` holds (`True` at a family that
  reads it, as `kuStepsGS_of`; the default `False` at one that ignores it), so that only such a family's run
  asks its `%6` branch runs to be `runLCS2` runs (`SixRuns`).  Track C9y: at `Sm = true` at every measure `D` that
  counts the stack below the arm's goal (`TieD Dl true R Gs D`), with the potential `softX Rq` and the two trees'
  registers (`KUStepsGS.sectK` reads both switches alike).  Track CU7: at `Sq = some q` the pre also has `q s`
  (`SqSel`; the default `none` is the old field, the only one a run reads). -/
  sect : ∀ (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
    (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
    Ck γ1 (CGoalL.next l1 th1) cb → Ck γ0 (CGoalL.next l0 th0) cw → PdStart Pd I (CGoalL.next laz th) R γ Gs s0 →
    SmSel Sm
    (KeepI GenSf.g (I ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, pmG Pm γ) :: Gs))
      (fun s => SqSel Sq s (Hr → SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk (some (SectBD Dl Rq I l0 l1 th0 th1 nex1 γ0 γ1 th R (pmG Pm γ) Gs)))) []
      (liftS (sect nex0 nex1 th0.there th1.there rb cb cw)) noD (fun _ => [])
      (fun t => I ((CGoalL.pick (jmp0 t.2.1) (jmp0 t.2.2), t.1 :: R, γ) :: Gs)))
    (∀ D : Comp.Gen Map → Nat → Nat, TieD Dl true R Gs D → DlSel Dl D (
    KeepI GenSf.g (I ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, pmG Pm γ) :: Gs))
      (fun s => SqSel Sq s (Hr → SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk (some (SectBD Dl Rq I l0 l1 th0 th1 nex1 γ0 γ1 th R (pmG Pm γ) Gs)))) (sarR nex0.laz ++ sarR nex1.laz)
      (liftS (sect nex0 nex1 th0.there th1.there rb cb cw)) D (softX Rq)
      (fun t => I ((CGoalL.pick (jmp0 t.2.1) (jmp0 t.2.2), t.1 :: R, γ) :: Gs))))
  leap : ∀ (laz rest : Lazy S) (q r : Nomm) (bys : List (Lazy S)) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map), leap laz q r = some (some (rest, bys)) → I ((CGoalL.next laz th, R, γ) :: Gs) s →
    I ((CGoalL.next rest th, bys ++ R, γ) :: Gs) s
  drop : ∀ (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map),
    noneEquivalentL laz = true → I ((CGoalL.next laz th, R, γ) :: Gs) s →
    I ((CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s
  /-- Track C9o: at `Nw = true`, a block, `+soft-new` of its entry and `+soft-bond` of the sure goal there as ONE
  step (`tailBondS`; between `+soft-new` and `+soft-bond` the new entry's `last` is the block itself, which does
  not hop to itself: a soft clause holds only after the bond).  The block as in `tail` (no parameter, jumps
  passing nothing, `TailJ`; the goal's registers are counted in, `sarR (ofSure sur)`), the entry fitting the
  block (`NewFit`), its epilogue old (`NewLab`).  Nothing at the default `false`.  Track C9p: where `Hr` holds,
  the run since the epilogue's emit (`EpilHist`).  Track C9s: a `%mean` entry bonded at its own need (`NewSur`). -/
  tailBond : NewOn Nw (∀ (b : Blob) (c : Option SoftCall) (sur : Sure S) (region ri : List Nat) (G : CGoalL S)
      (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), BlobOk Hh b c Op → (∀ j ∈ getJmps b.fin, NoA j) → NewFit b c →
    NewSur c sur →
    KeepI GenSf.g (I ((G, R, γ) :: Gs)) (fun s => OkSel Ok s.g b.body (TailJ G b s.g ∧ NewLab c s.g ∧ (Hr → EpilHist I Rk c s)))
      (ri ++ sarR (ofSure sur)) (tailBondS (Map := Map) b c sur region) noD (softX Rq)
      (fun x => I ((x.goal, R, γ) :: Gs))) := by exact trivial
  /-- Track C9w: **the fork path's tail** at a ghost law (`Pd = some f`; nothing at the default, where it is `tail`'s
  instance, `KUStepsGS.brnK`): `+fork`'s test register `rc` becomes the register of the test's goal `this rc` at the
  block, the pending element's mark `pdG Pd γ rc` (riding on the `%pick` goal since `+sect`) goes, and the caller's
  ghost `γ` is back.  Track C11 (U14 7.3): at the switch `Nr = true` asked only at
  the `%pick` goal `+sect` made (its only call site; at a `%next` goal the old top's tree would be dropped). -/
  brn : PdOn Pd (SmSel Nr (∀ (b : Blob) (rc : Nat) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
    BlobOk Hh b Option.none Op → (∀ j ∈ getJmps b.fin, NoA j) →
    KeepI GenSf.g (I ((G, R, pdG Pd γ rc) :: Gs))
      (fun s => OkSel Ok s.g b.body (TailJ G b s.g ∧ TailR (fun _ => (⟨Need.this rc, HoonSet.empty⟩ : Sure S)) (fun _ => []) [rc] s.g)) [rc]
      (liftS (emit b : CM Map Nat)) noD (fun _ => [])
      (fun o => I ((CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o), R, γ) :: Gs)))
    (∀ (b : Blob) (rc : Nat) (y n : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
    BlobOk Hh b Option.none Op → (∀ j ∈ getJmps b.fin, NoA j) →
    KeepI GenSf.g (I ((CGoalL.pick y n, R, pdG Pd γ rc) :: Gs))
      (fun s => OkSel Ok s.g b.body (TailJ (CGoalL.pick (S := S) y n) b s.g ∧ TailR (fun _ => (⟨Need.this rc, HoonSet.empty⟩ : Sure S)) (fun _ => []) [rc] s.g)) [rc]
      (liftS (emit b : CM Map Nat)) noD (fun _ => [])
      (fun o => I ((CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o), R, γ) :: Gs)))) := by exact trivial
  /-- Track C10: at a hint ghost law, `%mean`'s prologue as `tailBond`'s combined step (the block of the matching push,
  `+soft-new` of its entry, `+soft-bond`), from the moved ghost to the caller's, at every `Nw`.  Nothing at the
  default. -/
  prolBond : HgOn Hg (∀ (op : Pole) (t : Jmp) (c : Option SoftCall) (sur : Sure S) (region ri : List Nat) (G : CGoalL S)
      (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), HintEpil op → NoA t → NewFit ⟨[], [hintPush op], Termin.hop t⟩ c →
    NewSur c sur →
    KeepI GenSf.g (I ((G, R, hgG Hg γ op) :: Gs))
      (fun s => OkSel Ok s.g [hintPush op] (TailJ G ⟨[], [hintPush op], Termin.hop t⟩ s.g ∧ NewLab c s.g ∧ (Hr → EpilHist I Rk c s)))
      (ri ++ sarR (ofSure sur)) (tailBondS (Map := Map) ⟨[], [hintPush op], Termin.hop t⟩ c sur region) noD (softX Rq)
      (fun x => I ((x.goal, R, γ) :: Gs))) := by exact trivial

/-- **The hint pair's blocks at no ghost law** (track C10): their ops are in the class (`HintOk`), so they are
`BlobOk` at the switch `true`. -/
theorem HintOk.blob {Γ : Type} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} [h : HintOk Op Hg] (e : Hg = none)
    {op : Pole} (he : HintEpil op) (fin : Termin) (c : Option SoftCall := Option.none) :
    BlobOk true ⟨[], [op], fin⟩ c Op ∧ BlobOk true ⟨[], [hintPush op], fin⟩ c Op := by
  have k := h.ok e op he
  cases Op with
  | none => exact ⟨rfl, rfl⟩
  | some P => exact ⟨⟨rfl, by simpa [OpR] using k.1, fun h => by cases h⟩, ⟨rfl, by simpa [OpR] using k.2, fun h => by cases h⟩⟩

/-- **A step that makes registers the epilogue reads** (track CU5, CALC-HOP): at a law `Oh` the step's post-invariant
is the family at the ghost with the registers `l x` (`hk`: `KUStepsG.ohRe` / `ohNeed`); the step as it is at the
default. -/
theorem kur_ohMake {Γ σ α : Type} {π : σ → Comp.Gen Map} {I : List (GEl S Γ) → σ → Prop} {Oh : Option (Γ → List Nat → Γ)}
    {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α}
    {Q : α → σ → Prop} {ro : α → List Nat} {D : Comp.Gen Map → Nat → Nat} {X : σ → List Nat} (l : α → List Nat)
    (h : kurT π (I ((G, R, γ) :: Gs)) P ri m Q ro D X)
    (hk : OhOn Oh (∀ s x s', m s = some (x, s') → I ((G, R, γ) :: Gs) s → I ((G, R, ohG Oh γ (l x)) :: Gs) s')) :
    kurT π (I ((G, R, γ) :: Gs)) P ri m Q ro D X (fun x => I ((G, R, ohG Oh γ (l x)) :: Gs)) := by
  cases Oh with
  | none => exact h
  | some f => exact fun s x s' p e => let ⟨a, b, c, q, _⟩ := h s x s' p e; ⟨a, b, c, q, fun i _ => hk s x s' e i⟩

/-- **The hint pair's epilogue** (track C10): `epil` at a ghost law, `hop` at the default (the block `BlobOk`).  Track
CU5 (CALC-HOP): at a law `Oh` of made registers, `epilO` from the ghost that holds the registers `l` the op reads. -/
theorem KUStepsG.epilI {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {I : List (GEl S Γ) → σ → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Hh : Bool} {Pd : Option (Γ → Nat → Γ)}
    {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Rj : CGoalL S → σ → NextL S → σ → NextL S → σ → Prop} {Te : Prop} {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf I Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg))
    (op : Pole) (l : List Nat) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (he : HintEpil op) (hn : NoA th)
    (ha : aliasDst op = none) (hrd : ∀ z, OpsRF [op] z → z ∈ l)
    (hb : Hg = none → BlobOk Hh ⟨[], [op], Termin.hop th⟩ Option.none Op) :
    KeepI π (I ((CGoalL.next laz th, R, ohG Oh γ l) :: Gs)) (fun _ => True) [] (lf (emit ⟨[], [op], Termin.hop th⟩ : CM Map Nat)) noD
      (fun _ => []) (fun o => I ((CGoalL.next laz (jmp0 o), R, hgG Hg γ op) :: Gs)) := by
  cases Oh with
  | some f => exact Kg.epilO op l laz th R γ Gs he hn ha hrd
  | none =>
    cases Hg with
    | none => exact Kg.hop _ laz th R γ Gs (hb rfl) (fun j hj => by simp only [getJmps, List.mem_singleton] at hj; subst hj; exact hn) rfl
    | some h => exact Kg.epil op laz th R γ Gs he hn

/-- **`tail` at a ghost with made registers** (track CU6, CALC-TAIL): `tailO` at a law `Oh` (the site form of the
block over the made registers `ls`, or the bundle's escape), `KUBinI.tail` at the default (where the ghost is `γ`). -/
theorem KUStepsG.tailI {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {I : List (GEl S Γ) → σ → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Hh : Bool} {Pd : Option (Γ → Nat → Γ)}
    {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Rj : CGoalL S → σ → NextL S → σ → NextL S → σ → Prop} {Te : Prop}
    {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf I Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg))
    (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (ri : List Nat) (ls : List (List Nat)) (hb : BlobOk Hh b Option.none Op)
    (hj : ∀ j ∈ getJmps b.fin, NoA j) (hd : Cs = true → ∀ q ∈ sarG G, q ∈ blockDefs b)
    (hs : TailSite G b sur rs ls.flatten ∨ Te) :
    KeepI π (I ((G, R, ohGs Oh γ ls) :: Gs))
      (fun s => TailJ G b (π s) ∧ TailR sur rs ri (π s) ∧ (TailJE G b (π s) ∨ Te)) ri
      (lf (emit b : CM Map Nat)) noD (fun _ => [])
      (fun o => I ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs)) := by
  cases Oh with
  | some f => exact Kg.tailO b sur rs G R γ Gs ri ls hb hj hd hs
  | none => rw [ohGs_none]; exact keepI_pre (Kg.tail b sur rs G R γ Gs ri hb hj hd) fun _ h => ⟨h.1, h.2.1⟩

/-- A block then a goal at it on top (`tail`), with the count of the block (track G1c; C9e: the new trees'
registers counted in `ri`, the block's jumps `TailJ` from `P`).  Track CU6 (CALC-TAIL): over `KUStepsG`, from the ghost
with the made registers `ls` (`tailI`). -/
theorem KUStepsG.tailK {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {I : List (GEl S Γ) → σ → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Hh : Bool} {Pd : Option (Γ → Nat → Γ)}
    {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Rj : CGoalL S → σ → NextL S → σ → NextL S → σ → Prop} {Te : Prop}
    {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf I Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg))
    {D : Comp.Gen Map → Nat → Nat} {X : σ → List Nat}
    (hl : KULift π lf D X) {P : σ → Prop} {ri ro : List Nat} {b : Blob}
    (hE : kurT id (fun _ => True) (fun _ => True) ri (emit b : CM Map Nat) (fun _ _ => True) (fun _ => ro) D)
    (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (ls : List (List Nat))
    (hb : BlobOk Hh b Option.none Op) (hj : ∀ j ∈ getJmps b.fin, NoA j)
    (hP : ∀ s, P s → TailJ G b (π s) ∧ TailR sur rs ri (π s) ∧ (TailJE G b (π s) ∨ Te))
    (hs : TailSite G b sur rs ls.flatten ∨ Te)
    (hd : Cs = true → ∀ q ∈ sarG G, q ∈ blockDefs b := by exact fun _ _ hq => nomatch hq) :
    kurT π (I ((G, R, ohGs Oh γ ls) :: Gs)) P ri (lf (emit b : CM Map Nat)) (fun _ _ => True) (fun _ => ro) D X
      (fun o => I ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs)) :=
  kur_conseq (kur_addI (kur_conseq (hl hE) (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _)
    (fun _ _ => Nat.le_refl _)) (keepI_ofNoD (Kg.tailI b sur rs G R γ Gs ri ls hb hj hd hs))) hP
    (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)

/-- **Made registers dropped from the ghost** (track CU6, CALC-TAIL): `ohOff` at a law, nothing at the default. -/
theorem KUStepsG.ohOffI {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {I : List (GEl S Γ) → σ → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Hh : Bool} {Pd : Option (Γ → Nat → Γ)}
    {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Rj : CGoalL S → σ → NextL S → σ → NextL S → σ → Prop} {Te : Prop}
    {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf I Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg))
    {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {l : List Nat} {s : σ}
    (i : I ((G, R, ohG Oh γ l) :: Gs) s) : I ((G, R, γ) :: Gs) s := by
  cases Oh with
  | none => exact i
  | some f => exact Kg.ohOff G R γ Gs l s i

/-- **The hint pair's prologue** (track C10): `prol` at a ghost law, `tail` with no new rider at the default
(track CU6: by the bundle's escape `Te` at a law of made registers: the block reads registers made earlier). -/
theorem KUStepsG.prolI {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {I : List (GEl S Γ) → σ → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Hh : Bool} {Pd : Option (Γ → Nat → Γ)}
    {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Rj : CGoalL S → σ → NextL S → σ → NextL S → σ → Prop} {Te : Prop} {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf I Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg))
    (op : Pole) (t : Jmp) (sur : Nat → Sure S) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (ri : List Nat)
    (he : HintEpil op) (hn : NoA t) (hb : Hg = none → BlobOk Hh ⟨[], [hintPush op], Termin.hop t⟩ Option.none Op)
    (hg : Cs = true → sarG G = []) (hte : Hg = none → Te) :
    KeepI π (I ((G, R, hgG Hg γ op) :: Gs))
      (fun s => TailJ G ⟨[], [hintPush op], Termin.hop t⟩ (π s) ∧ TailR sur (fun _ => []) ri (π s)) ri
      (lf (emit ⟨[], [hintPush op], Termin.hop t⟩ : CM Map Nat)) noD (fun _ => [])
      (fun o => I ((CGoalL.next (ofSure (sur o)) (jmp0 o), R, γ) :: Gs)) := by
  cases Hg with
  | none =>
    have hj : ∀ j ∈ getJmps (Termin.hop t), NoA j := fun j hj => by
      simp only [getJmps, List.mem_singleton] at hj; subst hj; exact hn
    exact keepI_pre (Kg.tailI _ sur (fun _ => []) G R γ Gs ri [] (hb rfl) hj (tailDefs_nil hg) (Or.inr (hte rfl)))
      fun _ h => ⟨h.1, h.2, Or.inr (hte rfl)⟩
  | some h => exact Kg.prol op t sur G R γ Gs ri he hn

/-- **`%4`'s increment block after `+collapse-lazy-atom`** (track C11): from the ghost `acG Ac γ a` the collapse left
(`a` its result, `(pro, o)` when it returned a register), `inc` at a collapse ghost law and a returned register,
`tail` otherwise.  Track CU6 (CALC-TAIL): the argument's register `arg` is made (on the ghost, over the made registers
`ls`, none when the collapse returned a register); with no register returned the block is `tailI`'s (its site form
`hs`), with one and no collapse ghost law `incO`'s (`tail`'s at no law of made registers). -/
theorem KUStepsG.incK {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {I : List (GEl S Γ) → σ → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Hh : Bool} {Pd : Option (Γ → Nat → Γ)}
    {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Rj : CGoalL S → σ → NextL S → σ → NextL S → σ → Prop} {Te : Prop}
    {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf I Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg)) (a : Option (Nat × Nat)) (arg pro o : Nat) (G : CGoalL S)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (ri : List Nat) (ls : List (List Nat)) (ha : ∀ p, a = some p → p = (pro, o))
    (hb : BlobOk Hh ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ Option.none Op) (hg : Cs = true → sarG G = [])
    (hs : a = Option.none → TailSite G ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ (fun _ => (lazyReg arg : Sure S))
      (fun _ => []) (ls ++ [[arg]]).flatten)
    (hls : a.isSome = true → ls = []) :
    KeepI π (I ((G, R, ohG Oh (ohGs Oh (acG Ac γ a) ls) [arg]) :: Gs))
      (fun s => TailJ G ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ (π s) ∧ TailR (fun _ => (lazyReg arg : Sure S)) (fun _ => []) ri (π s) ∧
        (a = Option.none → TailJE G ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ (π s))) ri
      (lf (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ : CM Map Nat)) noD (fun _ => [])
      (fun o' => I ((CGoalL.next (ofSure (lazyReg arg)) (jmp0 o'), R, γ) :: Gs)) := by
  have hj : ∀ j ∈ getJmps (Termin.hop (jmp0 o)), NoA j := fun j hj => by
    simp only [getJmps, List.mem_singleton] at hj; subst hj; rfl
  cases a with
  | none =>
    rw [acG_none]
    have e : ohG Oh (ohGs Oh γ ls) [arg] = ohGs Oh γ (ls ++ [[arg]]) := by simp [ohGs, List.foldl_append]
    rw [e]
    exact keepI_pre (Kg.tailI _ (fun _ => lazyReg arg) (fun _ => []) G R γ Gs ri _ hb hj (tailDefs_nil hg) (Or.inl (hs rfl)))
      fun _ h => ⟨h.1, h.2.1, Or.inl (h.2.2 rfl)⟩
  | some p =>
    obtain rfl := ha p rfl
    obtain rfl := hls rfl
    cases Ac with
    | none =>
      cases Oh with
      | none => exact keepI_pre (Kg.tail _ (fun _ => lazyReg arg) (fun _ => []) G R γ Gs ri hb hj (tailDefs_nil hg)) fun _ h => ⟨h.1, h.2.1⟩
      | some f => exact keepI_pre (Kg.incO arg pro o G R γ Gs ri hb rfl hg) fun _ h => ⟨h.1, h.2.1⟩
    | some f =>
      exact fun s x s' p e i gx => Kg.inc arg pro o G R γ Gs ri hb s x s' ⟨p.1, p.2.1⟩ e (Kg.ohOffI i) gx

/-- **The fork path's tail** (track C9w): `brn` at a ghost law, `tail` at the default.  Track C11: at the `%pick`
goal `+sect` made at `Nr = true` (`hG`: `brn` asks no other there). -/
theorem KUStepsGS.brnK {Γ : Type} {IG : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    {Hh : Bool} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Dl : Option (Comp.Gen Map → Nat → Nat)} [MsOk Ms] (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) (b : Blob) (rc : Nat)
    (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hb : BlobOk Hh b Option.none Op) (hj : ∀ j ∈ getJmps b.fin, NoA j)
    (hG : Nr = true → ∃ y n, G = CGoalL.pick y n := by intro h; cases h)
    (hg : Cs = true → sarG G = [] := by exact fun _ => rfl) :
    KeepI GenSf.g (IG ((G, R, pdG Pd γ rc) :: Gs))
      (fun s => TailJ G b s.g ∧ TailR (fun _ => (⟨Need.this rc, HoonSet.empty⟩ : Sure S)) (fun _ => []) [rc] s.g) [rc]
      (liftS (emit b : CM Map Nat)) noD (fun _ => [])
      (fun o => IG ((CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o), R, γ) :: Gs)) := by
  cases Pd with
  | none =>
    exact keepI_pre (Kg.tailI b _ (fun _ => []) G R γ Gs [rc] [] hb hj (tailDefs_nil hg) (Or.inr (Or.inl rfl)))
      fun _ h => ⟨h.1, h.2, Or.inr (Or.inl rfl)⟩
  | some f =>
    cases Nr with
    | false => exact Kg.brn b rc G R γ Gs hb hj
    | true => obtain ⟨y, n, rfl⟩ := hG rfl; exact Kg.brn b rc y n R γ Gs hb hj

/-- **`+lazy-shut` at the run's measure, under a rider `H` that names the state before the emit of its label**
(track CU8, CALC-MS; `KUStepsG.forkK`'s shape): the field in `MsAt`'s form with its history (`MsHist`) from the
run's `kur_past` rider. -/
theorem KUStepsGS.lazyShutK {Γ : Type} {IG : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    {Hh : Bool} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Dl : Option (Comp.Gen Map → Nat → Nat)} [MsOk Ms] (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms))
    (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) {D : Comp.Gen Map → Nat → Nat}
    {H : GenSf Map → Prop} (hT : TieD Dl Sm R Gs D)
    (hH : ∀ s, H s → ∃ (s1 : GenSf Map) (G1 : CGoalL S) (γ1 : Γ) (b : Blob), IG ((G1, laz :: R, γ1) :: Gs) s1 ∧
      liftS (emit b : CM Map Nat) s1 = some (o, s)) :
    KeepI GenSf.g (fun s => IG ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s ∧ H s)
      (fun s => LL laz s.g ∧ o + 1 = s.g.bo) (sarR laz) (lazyShutS (Map := Map) o laz) D (softX Rq)
      (fun l => IG ((CGoalL.next l0 (jmp0 o), l :: R, γ) :: Gs)) :=
  fun s x s' p e i gx =>
    (Kg.lazyShut o laz l0 R γ Gs).keepP (P' := fun s => (LL laz s.g ∧ o + 1 = s.g.bo) ∧ H s) hT
      (fun s h => MsHist.mk h.1 (hH s h.2)) (fun q e s _ => MsOk.all q e s) s x s' ⟨p, i.2⟩ e i.1 gx

/-- **`+sect` at the run's measure and potential** (track C9y): at a measure `D` that the stack tie gives
(`TieD Dl Sm R Gs D`), with the potential `softX Rq` and the two trees' registers.  At `Sm = true` it is the field; at
the default `false` the field at `noD` (no register read) gives it at every measure (`keepI_ofNoD`).  Track C15: at a floor `Dl` the measure is above it (`hD`; nothing at the default `none`). -/
theorem KUStepsGS.sectK {Γ : Type} {IG : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    {Hh : Bool} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Dl : Option (Comp.Gen Map → Nat → Nat)} [MsOk Ms] (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) (laz : Lazy S)
    (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat) (cb cw : Map (Nat × List Nat))
    (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (h1 : Ck γ1 (CGoalL.next l1 th1) cb) (h0 : Ck γ0 (CGoalL.next l0 th0) cw)
    (i0 : PdStart Pd IG (CGoalL.next laz th) R γ Gs s0) {D : Comp.Gen Map → Nat → Nat} (hT : TieD Dl Sm R Gs D)
    (hD : ∀ f, Dl = some f → ∀ g y, f g y ≤ D g y) :
    KeepI GenSf.g (IG ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, pmG Pm γ) :: Gs))
      (fun s => Hr → SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk (some (SectBD Dl Rq IG l0 l1 th0 th1 nex1 γ0 γ1 th R (pmG Pm γ) Gs))) (sarR nex0.laz ++ sarR nex1.laz)
      (liftS (Comp.sect nex0 nex1 th0.there th1.there rb cb cw)) D (softX Rq)
      (fun t => IG ((CGoalL.pick (jmp0 t.2.1) (jmp0 t.2.2), t.1 :: R, γ) :: Gs)) := by
  cases Sm with
  | false =>
    intro s x s' p e i _
    exact Kg.sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs h1 h0 i0 s x s' p e i
      fun y => by simp only [noD_apply, List.append_nil, List.count_nil]; split <;> omega
  | true => exact (Kg.sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs h1 h0 i0 D hT).app hD

/-- **`+fork` at both forms of the switch `Fk`** (track CU1, CALC-ENT), under a rider `H` that names the state before
`re` (the run's `kur_ride` history): the old field at `false`, the field over the two steps at `true`.  Track CU8:
the rider also names the potential before `re`; at `Ms = some q` the field is read under the tie, `q` from `hq`. -/
theorem KUStepsG.forkK {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {I : List (GEl S Γ) → σ → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Hh : Bool} {Pd : Option (Γ → Nat → Γ)}
    {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool}
    {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Rj : CGoalL S → σ → NextL S → σ → NextL S → σ → Prop} {Te : Prop}
    {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf I Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg))
    (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) {D : Comp.Gen Map → Nat → Nat}
    {X : σ → List Nat} {H : σ → Prop}
    (hH : ∀ s, H s → ∃ s0, I ((nex.goal, R, γ) :: Gs) s0 ∧ lf (re : CM Map Nat) s0 = some (rc, s) ∧
      GXD D (π s0) (X s0 ++ sarR nex.laz))
    (hq : ∀ q, Mg = some q → ∀ s, q s := by exact fun _ e => nomatch e)
    (hT : TieD Dl Sm R Gs D := by exact trivial) :
    KeepI π (fun s => I ((nex.goal, R, γ) :: Gs) s ∧ H s) (fun s => LL nex.laz (π s)) (sarR nex.laz) (lf (forkL nex rc)) D X
      (fun x => I ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) nex.th, R, pmG Pm (pdG Pd γ rc)) :: Gs)) := by
  have h := Kg.fork nex rc R γ Gs
  cases Fk with
  | false => exact fun s x s' p e i gx => (keepI_ofNoD (D := D) (X := X) h) s x s' p e i.1 gx
  | true =>
    intro s x s' p e i gx
    obtain ⟨s0, i0, e0, gx0⟩ := hH s i.2
    cases Mg with
    | none => exact h s0 s x s' i0 e0 p e (gxl_sub (gxl_of_gxd gx) fun y => by simp only [List.count_append]; omega)
    | some q =>
      exact h D hT s0 s x s' i0 ⟨hq q rfl s0, e0, gxd_right gx0⟩ p e
        (gxl_sub (gxl_of_gxd gx) fun y => by simp only [List.count_append]; omega)

/-- **A neutral step keeps the stack**, from any pre and registers, at any measure (track G1). -/
theorem KUStepsG.keep {Γ : Type} {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {I : List (GEl S Γ) → σ → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Hh : Bool} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Rj : CGoalL S → σ → NextL S → σ → NextL S → σ → Prop} {Te : Prop} {Mg : Option (σ → Prop)} (Kg : KUStepsG S Map π lf I Ck Hh Pd Sm Op Hg Ac Nr (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg)) (Gs : List (GEl S Γ)) {α : Type} {m : CM Map α}
    (hb : NCRh Hh m Op Nr Option.none Ns) (hr : RB (Map := Map) m) {P : σ → Prop} {ri : List Nat} {D : Comp.Gen Map → Nat → Nat} {X : σ → List Nat} :
    KeepI π (I Gs) P ri (lf m) D X :=
  keepI_nil (keepI_ofNoD ((Kg.same Gs).neutral (P := fun _ => True) (ri := []) hb fun g x g' _ e => hr g x g' e))

section Lift
variable {σ : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} {J : σ → Prop}
  {Xq : σ → List Nat} {C : ∀ α : Type, CM Map α → Prop} {Sk : Prop}

/-- **A lifted step that makes no parameter**, with its count and `I` (at any class `C` of the bundle). -/
theorem KUStepsI.lift (Ki : KUStepsI S Map π lf J C Sk) {D : Comp.Gen Map → Nat → Nat} (hl : KULift π lf D Xq) {α : Type}
    {P : Comp.Gen Map → Prop} {ri : List Nat} {Q : α → Comp.Gen Map → Prop} {ro : α → List Nat} {m : CM Map α} (hb : C α m)
    (h : kurT id (fun _ => True) P ri m Q ro D) : kurT π J (fun s => P (π s)) ri (lf m) (fun x s => Q x (π s)) ro D Xq :=
  kur_addI (hl h) (keepI_ofNoD (Ki.neutral hb (kur_rbP h)))

/-- The fields `KUBinI` of the shared tails, from `neutral`, at jumps that pass nothing (track G1b: at
the constant family). -/
theorem KUStepsI.bin {Γ : Type} (Ki : KUStepsI S Map π lf J) {D : Comp.Gen Map → Nat → Nat} (St : KUSteps S Map D) :
    KUBinI (Γ := Γ) S Map π lf (fun _ => J) NoA :=
  ⟨fun cod nex nom region _ _ _ hj => Ki.neutral (nc_pastL cod nex nom region hj) (kur_rbP (kur_pastL St cod nex nom region)),
    fun first second _ _ _ hj => Ki.neutral (nc_copyL first second hj) (kur_rbP (kur_copyL St first second)),
    fun b sur rs G _ _ _ ri hb hj _ => Ki.neutral (P := fun g => TailJ G b g ∧ TailR sur rs ri g) (NC.emit' hb hj)
      fun g x g' _ e => rb_emit b g x g' e⟩

/-- **A lifted step that grows `re` and `bo` and makes no parameter** (over any lift; `RBS` at `liftS`). -/
theorem rbs_liftS {α : Type} {D : Comp.Gen Map → Nat → Nat} (hl : KULift π lf D Xq) (Ki : KUStepsI S Map π lf J C Sk) {m : CM Map α} (hb : C α m)
    (h : kurT id (fun _ => True) (fun _ => True) [] m (fun _ _ => True) (fun _ => []) D) :
    kurT π J (fun _ => True) [] (lf m) (fun _ _ => True) (fun _ => []) D Xq :=
  Ki.lift hl hb h

/-- **A step that grows `re` and `bo`** (over any projection) has every triple whose output is
counted in its input. -/
theorem kurs_rb {α : Type} {P : σ → Prop} {ri : List Nat} {ro : α → List Nat} {D : Comp.Gen Map → Nat → Nat}
    {m : StateT σ Option α} {Q : α → σ → Prop} {J' : α → σ → Prop} (h : kurT π J (fun _ => True) [] m Q (fun _ => []) D Xq J')
    (hc : ∀ x y, (ro x).count y ≤ ri.count y) :
    kurT π J P ri m Q ro D Xq J' := by
  intro s x s' p e
  obtain ⟨l, b, c, q, i⟩ := h s x s' trivial e
  exact ⟨l, b, fun y => by have c1 := c y; have := hc x y; simp only [List.count_nil] at c1; omega, q,
    fun a gx => i a (gxd_appSub gx fun y => by simp)⟩

/-- A lifted step with a state-free count (over any lift). -/
theorem kurs_ku {α : Type} {D : Comp.Gen Map → Nat → Nat} (hl : KULift π lf D Xq) (Ki : KUStepsI S Map π lf J C Sk) {P : σ → Prop} {ri : List Nat}
    {ro : α → List Nat} {m : CM Map α} (hb : C α m)
    (h : kurT id (fun _ => True) (fun _ => True) ri m (fun _ _ => True) ro D) :
    kurT π J P ri (lf m) (fun _ _ => True) ro D Xq :=
  kur_conseq (Ki.lift hl hb h)
    (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)

end Lift

/-! ## The writes of the soft map -/

theorem softAsk_g {o src : Nat} {ned : Need} {s s' : GenSf Map} {x : Unit}
    (e : (softAsk o src ned : CMS Map Unit) s = some (x, s')) : s'.g = s.g := by
  simp only [softAsk] at e
  split at e
  · cases e; rfl
  · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e; rfl

/-- **`+soft-ask`**: the asked need's registers are counted in (track O32). -/
theorem kurs_softAsk (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (o src : Nat) (ned : Need) :
    kurT GenSf.g I (fun _ => True) (flattenNeed ned) (softAsk o src ned : CMS Map Unit) (fun _ _ => True)
      (fun _ => []) D (softX Rq) := by
  refine kurs_same (fun s x s' e => softAsk_g e) (fun _ _ _ _ _ => trivial) (fun s x s' e y => ?_)
    fun s x s' _ e i gx => ?_
  · simp only [softAsk] at e
    split at e
    · cases e; simp
    · obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
      cases e; have := Ki.pot.ask s.soft o src ned c hc y; have := (List.filter_sublist (p := (· != src))
        (l := flattenNeed ned)).count_le y
      simp only [List.count_nil]; omega
  · simp only [softAsk] at e
    split at e
    · cases e; exact i
    · obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
      cases e; exact Ki.ask trivial s o src ned c hc i (gxl_of_gxd (gxd_right gx))

theorem rbs_softNew {C : ∀ α : Type, CM Map α → Prop} {Sk : Prop} (Ki : KUStepsIS S Map I Rq C Sk) {D : Comp.Gen Map → Nat → Nat} (o kin : Nat) (b : Bell) (rin : Option Noun)
    (ned : Need) (sur : NeedOrd) (pro out : Nat) (aux : Option (Nat × Noun)) :
    RBS I (softNew o kin b rin ned sur pro out aux : CMS Map Unit) D Rq :=
  kurs_same (fun s x s' e => by cases e; rfl) (fun _ _ _ _ _ => trivial)
    (fun s x s' e y => by
      cases e; have := Ki.pot.new s.soft o ⟨kin, b, rin, ned, sur, o, o, o, pro, out, aux, []⟩ rfl y
      simp only [List.count_nil]; omega)
    fun s x s' _ e i _ => by cases e; exact Ki.new s o _ rfl rfl i

/-! ## `+sure-require-look` counted -/

/-- **`+look-path`**: the registers of the result are those of the need and fresh ones (the count of
`sc_lookPath` without the state). -/
theorem ku_lookPath : ∀ (axe : Nat) (ned : Need),
    KUC (Map := Map) (flattenNeed ned) (lookPath ned axe) (fun n => flattenNeed n) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro ned
    rw [lookPath.eq_def]
    split
    · cases ned with
      | none => exact ku_bind (ku_re _) fun r => ku_pure fun y => by simp [flattenNeed]
      | this r => exact ku_pure fun y => Nat.le_refl _
      | pair p q => exact ku_pure fun y => Nat.le_refl _
      | both r h t => exact ku_pure fun y => Nat.le_refl _
    · split
      · refine ku_bind (ku_mono (kus_frame ((split3 ned).1.toList ++ flattenNeed (split3 ned).2.2)
          (ih _ (mas_lt axe (by omega)) (split3 ned).2.1)) (ri' := flattenNeed ned)
          (ro' := fun x => flattenNeed x ++ ((split3 ned).1.toList ++ flattenNeed (split3 ned).2.2))
          (fun y => by rw [sar_split3 ned]; simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _))
          fun x => ku_pure fun y => ?_
        have := sar_wrapN (split3 ned).1 (consNeed x (split3 ned).2.2) y
        rw [sar_consNeed] at this
        simp only [List.count_append] at this ⊢
        omega
      · refine ku_bind (ku_mono (kus_frame ((split3 ned).1.toList ++ flattenNeed (split3 ned).2.1)
          (ih _ (mas_lt axe (by omega)) (split3 ned).2.2)) (ri' := flattenNeed ned)
          (ro' := fun x => flattenNeed x ++ ((split3 ned).1.toList ++ flattenNeed (split3 ned).2.1))
          (fun y => by rw [sar_split3 ned]; simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _))
          fun x => ku_pure fun y => ?_
        have := sar_wrapN (split3 ned).1 (consNeed (split3 ned).2.1 x) y
        rw [sar_consNeed] at this
        simp only [List.count_append] at this ⊢
        omega

theorem ku_sureRequireLook (s : Sure S) :
    KUC (Map := Map) (flattenNeed s.ned) (sureRequireLook s) (fun n => flattenNeed n) := by
  unfold sureRequireLook
  have : ∀ (L : List Nat) (acc : CM Map Need) (ri : List Nat), KUC (Map := Map) ri acc (fun n => flattenNeed n) →
      KUC (Map := Map) ri (L.foldl (fun acc axe => do
        let ned ← acc
        if axe = 1 then pure ned else
        if axe = 0 then fun _ => Option.none else
        lookPath ned axe) acc) (fun n => flattenNeed n) := by
    intro L
    induction L with
    | nil => intro _ _ h; exact h
    | cons a L ih => intro acc ri h; exact ih _ ri (ku_bind h fun ned =>
        ku_ite _ (ku_pure fun _ => Nat.le_refl _) (ku_ite _ ku_fail (ku_lookPath a ned)))
  exact this _ _ _ (ku_pure fun _ => Nat.le_refl _)

/-! ## The definitions of the soft steps at a measure (track O37) -/

theorem defsOf_imm (v : Noun) : ∀ l : List Nat, defsOf (l.map fun x => Pole.imm v x) = l
  | [] => rfl
  | a :: l => by simp only [List.map_cons, defsOf, List.filterMap_cons, aliasDst]; exact congrArg _ (defsOf_imm v l)

theorem defsOf_cel_imm (p : Nat) (l : List Nat) : defsOf (Pole.cel p :: l.map fun x => Pole.imm (A 0) x) = l := by
  have := defsOf_imm (A 0) l
  simp only [defsOf, List.filterMap_cons, aliasDst] at this ⊢; exact this

theorem defsOf_imm_cel (v : Noun) (r : Nat) (l : List Nat) :
    defsOf (Pole.imm v r :: Pole.cel r :: l.map fun x => Pole.imm (A 0) x) = r :: l := by
  have := defsOf_cel_imm r l
  simp only [defsOf, List.filterMap_cons, aliasDst] at this ⊢; exact congrArg _ this

/-- **`+add-ops` of the soft run** at a measure: the ops' definitions are counted out of `ri`. -/
theorem kurs_addOps (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    {P : GenSf Map → Prop} (o : Nat) (A : List Pole) {ri ro : List Nat}
    (hc : ∀ y, (defsOf A).count y + ro.count y ≤ ri.count y) :
    kurT GenSf.g I P ri (liftS (addOps o A : CM Map Unit)) (fun _ _ => True) (fun _ => ro) D (softX Rq) :=
  kurs_ku kuLift_liftS Ki.toKUStepsI ((NC.addOps' _ _)) (Dx.addOps o A ri ro hc)

theorem srl_blocks (s : Sure S) : ∀ (g : Comp.Gen Map) x g', sureRequireLook s g = some (x, g') → g'.blocks = g.blocks :=
  fun g x g' e => by obtain ⟨k, hk⟩ := (sureRequireLook_spec e).gen; rw [hk]

/-- **`+sure-require-look`** at every measure (it keeps the blocks). -/
theorem DAx.srl {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (s : Sure S) :
    kurT id (fun _ => True) (fun _ => True) (flattenNeed s.ned) (sureRequireLook s) (fun _ _ => True)
      (fun n => flattenNeed n) D :=
  Dx.same (kur_kuN (ku_sureRequireLook s)) (srl_blocks s) (kc_sureRequireLook s)

/-- **A source register**: `r`, or a proxy of it (fresh, and it keeps the blocks), at every measure. -/
theorem DAx.src {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (c : Prop) [Decidable c] (r o : Nat)
    (L : List Nat) :
    kurT id (fun _ => True) (fun _ => True) L (if c then pure r else Comp.proxy r o : CM Map Nat) (fun _ _ => True)
      (fun _ => L) D :=
  kur_ite _ (kur_pure (fun _ _ => trivial) fun _ => Nat.le_refl _)
    (Dx.proxy r o L)

/-! ## The walks -/

/-- **A walk of the tree, each sure need's registers handed to its step** (track O32: the steps that
ask a soft call need the asked need's registers distinct and below `re`). -/
theorem kurs_frameC {α : Type} {D : Comp.Gen Map → Nat → Nat} {P : GenSf Map → Prop} {ri X ri' : List Nat} {m : CMS Map α}
    (h : kurT GenSf.g I P ri m (fun _ _ => True) (fun _ => []) D (softX Rq)) (hi : ∀ y, ri.count y + X.count y ≤ ri'.count y) :
    kurT GenSf.g I P ri' m (fun _ _ => True) (fun _ => X) D (softX Rq) :=
  kur_conseq (kur_frame h X (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ h => ⟨h, trivial⟩) (fun _ _ _ => trivial)
    (fun y => by have := hi y; simp only [List.count_append]; omega) (fun _ y => by simp)

mutual
theorem kurs_walkLazyS {f : Nat → Sure S → CMS Map Unit}
    {D : Comp.Gen Map → Nat → Nat}
    (hf : ∀ o s, kurT GenSf.g I (fun _ => True) (flattenNeed s.ned) (f o s) (fun _ _ => True) (fun _ => []) D (softX Rq)) :
    ∀ (o : Nat) (l : Lazy S), kurT GenSf.g I (fun _ => True) (sarR l) (walkLazyS f o l) (fun _ _ => True)
      (fun _ => []) D (softX Rq)
  | o, mk s fk bd => by
    unfold walkLazyS
    rw [sarR_mk]
    refine kur_bind (kurs_frameC (hf o s) (X := regsL (bondEntries bd) ++ regsL (forkEntries fk))
      fun y => Nat.le_of_eq (by simp only [List.count_append])) fun _ => ?_
    refine kur_ite _ (kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y) ?_
    refine kur_bind (kurs_frameC (kurs_walkForksS hf fk) (X := regsL (bondEntries bd))
      fun y => by simp only [List.count_append]; omega) fun _ => kurs_walkBondsS hf bd

theorem kurs_walkForksS {f : Nat → Sure S → CMS Map Unit}
    {D : Comp.Gen Map → Nat → Nat}
    (hf : ∀ o s, kurT GenSf.g I (fun _ => True) (flattenNeed s.ned) (f o s) (fun _ _ => True) (fun _ => []) D (softX Rq)) :
    ∀ (fk : List ((Nat × Lazy S) × (Nat × Lazy S))), kurT GenSf.g I (fun _ => True) (regsL (forkEntries fk))
      (walkForksS f fk) (fun _ _ => True) (fun _ => []) D (softX Rq)
  | [] => by unfold walkForksS; exact kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y
  | ((oy, y), (on, n)) :: rest => by
    unfold walkForksS
    rw [regsL_fork_cons]
    refine kur_bind (kurs_frameC (kurs_walkLazyS hf oy y) (X := sarR n ++ regsL (forkEntries rest))
      fun z => by simp only [List.count_append]; omega) fun _ => ?_
    exact kur_bind (kurs_frameC (kurs_walkLazyS hf on n) (X := regsL (forkEntries rest))
      fun z => Nat.le_of_eq (by simp only [List.count_append])) fun _ => kurs_walkForksS hf rest

theorem kurs_walkBondsS {f : Nat → Sure S → CMS Map Unit}
    {D : Comp.Gen Map → Nat → Nat}
    (hf : ∀ o s, kurT GenSf.g I (fun _ => True) (flattenNeed s.ned) (f o s) (fun _ _ => True) (fun _ => []) D (softX Rq)) :
    ∀ (bd : List (Nat × Lazy S)), kurT GenSf.g I (fun _ => True) (regsL (bondEntries bd))
      (walkBondsS f bd) (fun _ _ => True) (fun _ => []) D (softX Rq)
  | [] => by unfold walkBondsS; exact kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y
  | (o, l) :: rest => by
    unfold walkBondsS
    rw [regsL_bond_cons]
    exact kur_bind (kurs_frameC (kurs_walkLazyS hf o l) (X := regsL (bondEntries rest))
      fun z => Nat.le_of_eq (by simp only [List.count_append])) fun _ => kurs_walkBondsS hf rest
end

/-! ## `+crash-need` and the soft steps -/

/-- **`+crash-need` of the soft run** (`crashNeedS`, track L1's model; tracks O28, O32): it takes a
register from `re` (an immediate), adds ops to a block (the soft call's head, or the block itself)
and asks the soft call for the need, whose registers are counted in.  Its count alone is the instance
at `kuStepsIS_true`. -/
theorem kurs_crashNeedS (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    (o : Nat) (a : Sum Nat Nat) (n : Need) :
    kurT GenSf.g I (fun _ => True) (flattenNeed n) (crashNeedS (Map := Map) o a n) (fun _ _ => True) (fun _ => []) D (softX Rq) := by
  have H : ∀ L : List Nat, kurT GenSf.g I (fun _ => True) L (softHead (Map := Map) o) (fun _ _ => True) (fun _ => L) D (softX Rq) :=
    fun L => kurs_rb (rbs_same fun s x s' e => by
      unfold softHead at e
      obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
      cases e; rfl) fun _ _ => Nat.le_refl _
  unfold crashNeedS
  rcases a with k | p
  · refine kur_bind (kurs_ku kuLift_liftS Ki.toKUStepsI (NC.re') (Dx.re' _)) fun r => kurs_withSoft fun sf =>
      kur_ite _ (kur_bind (H _) fun h => kur_bind (kurs_addOps Ki Dx h _ (ro := flattenNeed n) fun y => by
        simp only [defsOf, List.filterMap_cons, List.filterMap_nil, aliasDst, List.count_append, List.count_cons,
          List.count_nil]; omega) fun _ => kurs_softAsk Ki _ _ _) (kurs_addOps Ki Dx _ _ fun y => ?_)
    rw [defsOf_imm_cel]; simp only [List.count_cons, List.count_append, List.count_nil]; omega
  · refine kurs_withSoft fun sf => kur_ite _ (kurs_softAsk Ki _ _ _) ?_
    exact kurs_addOps Ki Dx _ _ fun y => by
      rw [defsOf_cel_imm]; simp only [List.count_nil, Nat.add_zero]; exact List.filter_sublist.count_le y

/-! ## The facts the induction rests on beyond `KUSteps` -/

/-- **The steps of the soft run's induction** that `KUSteps` does not hold: `+crash-need` of the
soft run is `kurs_crashNeedS` (track O32; it was the field `crash`), `+fork` and `+fork-sure` (fresh registers), `+sect`
(the fork of the two branches' trees), `+past` of a fork and `+leap` (pure: they drop or move
entries). -/
structure KUStepsS (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map]
    (D : Comp.Gen Map → Nat → Nat := noD) : Prop where
  fork : ∀ (nex : NextL S) (rc : Nat), kurT (Map := Map) id (fun _ => True) (fun g => LL nex.laz g) (sarR nex.laz) (forkL nex rc)
    (fun x g => LL x.1.laz g ∧ LL x.2.laz g) (fun x => sarR x.1.laz ++ sarR x.2.laz) D
  forkSure : ∀ (sur : Sure S) (o o0 o1 : Nat), kurT (Map := Map) id (fun _ => True) (fun _ => True)
    (flattenNeed sur.ned) (forkSure sur o o0 o1) (fun _ _ => True) (fun x => flattenNeed x.1.ned ++ flattenNeed x.2.ned) D
  sect : ∀ (nex0 nex1 : NextL S) (o0 o1 : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat)), KeysIn D cw →
    kurT (Map := Map) id (fun _ => True) (fun g => LL nex0.laz g ∧ LL nex1.laz g) (sarR nex0.laz ++ sarR nex1.laz)
      (sect nex0 nex1 o0 o1 rb cb cw) (fun x g => LL x.1 g) (fun x => sarR x.1) D
  pastFork : ∀ (cod : Bell → Option Bool) (laz l : Lazy S) (nom : Nomm), pastFork cod laz nom = some l →
    (∀ y, (sarR l).count y ≤ (sarR laz).count y) ∧ ∀ g : Comp.Gen Map, LL laz g → LL l g
  leap : ∀ (laz rest : Lazy S) (q r : Nomm) (bys : List (Lazy S)), leap laz q r = some (some (rest, bys)) →
    (∀ y, (sarR rest ++ bys.flatMap sarR).count y ≤ (sarR laz).count y) ∧
      ∀ g : Comp.Gen Map, LL laz g → LL rest g ∧ ∀ b ∈ bys, LL b g

/-- **The soft local steps at a measure with registers added** (track C9x; every field `kur_addD`). -/
theorem KUStepsS.addD {D : Comp.Gen Map → Nat → Nat} (Ss : KUStepsS S Map D) (e : List Nat) : KUStepsS S Map (addD D e) where
  fork nex rc := kur_addD (Ss.fork nex rc) e
  forkSure sur o o0 o1 := kur_addD (Ss.forkSure sur o o0 o1) e
  sect nex0 nex1 o0 o1 rb cb cw hk := kur_addD (Ss.sect nex0 nex1 o0 o1 rb cb cw (keysIn_addD.mp hk)) e
  pastFork := Ss.pastFork
  leap := Ss.leap

theorem rb_collapseHead (ned : Need) (there : Nat) : RB (Map := Map) (collapseHead ned there) := by
  unfold collapseHead
  split
  · exact rb_pure _
  · exact rb_bind rb_re fun _ => rb_pure _
  · exact rb_bind rb_re fun _ => rb_bind (rb_emit _) fun _ => rb_pure _
  · exact rb_bind (rb_emit _) fun _ => rb_pure _

theorem nc_collapseHead (ned : Need) (there : Nat) : NC (Map := Map) (collapseHead ned there) := by
  unfold collapseHead
  split
  · exact NC.pure' _
  · exact NC.bind' NC.re' fun _ => NC.pure' _
  · exact NC.bind' NC.re' fun _ => NC.bind' (NC.emit' rfl (by nc_jmps)) fun _ => NC.pure' _
  · exact NC.bind' (NC.emit' rfl (by nc_jmps)) fun _ => NC.pure' _

/-! ## The soft steps -/

/-- **`+collapse-lazy-atom`'s register**: one of the need's, or fresh. -/
theorem ku_collapseHead (there : Nat) : ∀ ned : Need,
    KUC (Map := Map) (flattenNeed ned) (collapseHead ned there) (fun p => [p.1])
  | Need.this r => by unfold collapseHead; exact ku_pure fun y => Nat.le_refl _
  | Need.none => by
    unfold collapseHead; exact ku_bind (ku_re _) fun r => ku_pure fun y => Nat.le_refl _
  | Need.pair p q => by
    unfold collapseHead
    exact ku_bind (ku_re _) fun r => ku_bind (ku_emit _ _) fun o => ku_pure fun y =>
      (List.sublist_append_right _ _).count_le y
  | Need.both r h t => by
    unfold collapseHead
    exact ku_bind (ku_emit _ _) fun o => ku_pure fun y => (List.cons_sublist_cons.mpr (List.nil_sublist _)).count_le y

/-! ## The soft steps -/

section steps
variable (Ki : KUStepsIS S Map I Rq)
include Ki

/-- The loop of `+mede`: the need's registers are counted in (track O32: `+crash-need` asks for a part
of it). -/
theorem kurs_medeLoopS {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (o : Nat) : ∀ (som : Noun) (ned : Need),
    kurT GenSf.g I (fun _ => True) (flattenNeed ned) (medeLoopS (Map := Map) o som ned) (fun _ _ => True) (fun _ => []) D (softX Rq)
  | _, Need.none => by simp only [medeLoopS]; exact kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y
  | som, Need.this r => by
    simp only [medeLoopS]
    exact kurs_addOps Ki Dx _ _ fun y => by simp [defsOf, aliasDst, flattenNeed]
  | Noun.atom n, Need.pair p q => by simp only [medeLoopS]; exact kurs_crashNeedS Ki Dx _ _ _
  | Noun.cell a b, Need.pair p q => by
    simp only [medeLoopS]
    exact kur_bind (kurs_frameC (kurs_medeLoopS Dx o a p) (X := flattenNeed q) fun y => by simp [flattenNeed])
      fun _ => kurs_medeLoopS Dx o b q
  | Noun.atom n, Need.both r h t => by simp only [medeLoopS]; exact kurs_crashNeedS Ki Dx _ _ _
  | Noun.cell a b, Need.both r h t => by
    simp only [medeLoopS]
    refine kur_bind (kurs_addOps Ki Dx _ _ (ro := flattenNeed h ++ flattenNeed t) fun y => by
      simp only [defsOf, List.filterMap_cons, List.filterMap_nil, aliasDst, flattenNeed, List.count_cons,
        List.count_append, List.count_nil]; omega) fun _ => ?_
    exact kur_bind (kurs_frameC (kurs_medeLoopS Dx o a h) (X := flattenNeed t) fun y => by simp)
      fun _ => kurs_medeLoopS Dx o b t

/-- **`+mede` of the soft run**: the goal's tree is counted in and consumed. -/
theorem kurs_medeLS {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (th : Jmp) (som : Noun) (laz : Lazy S) (hth : NoA th) :
    kurT GenSf.g I (fun _ => True) (sarR laz) (medeLS (Map := Map) th som laz) (fun _ _ => True) (fun _ => []) D (softX Rq) := by
  unfold medeLS
  refine kur_bind (kurs_rb (ro := fun _ => sarR laz) (rbs_liftS kuLift_liftS Ki.toKUStepsI ((NC.emit' rfl (by nc_jmps))) (Dx.emit0 _ rfl []))
    fun _ _ => Nat.le_refl _) fun o => ?_
  refine kur_bind (kurs_rb (ro := fun _ => sarR laz) rbs_get fun _ _ => Nat.le_refl _) fun s =>
    kur_ite _ (kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y) ?_
  refine kur_bind (kurs_walkLazyS (fun o sur => ?_) _ _) fun _ => kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y
  exact kur_bind (kurs_ku kuLift_liftS Ki.toKUStepsI ((nc_sureRequireLook _)) (Dx.srl sur))
    fun ned => kurs_medeLoopS Ki Dx o som ned

theorem kurs_collapseGateS {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (r o oLaz : Nat) (sur : Sure S) :
    kurT GenSf.g I (fun _ => True) (flattenNeed sur.ned) (collapseGateS (Map := Map) r o oLaz sur) (fun _ _ => True)
      (fun _ => []) D (softX Rq) := by
  unfold collapseGateS
  refine kur_bind (kurs_ku kuLift_liftS Ki.toKUStepsI ((nc_sureRequireLook _)) (Dx.srl sur)) fun ned => ?_
  split
  · exact kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y
  · exact kur_ite _ (kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y)
      (kurs_ku kuLift_liftS Ki.toKUStepsI ((NC.bind' (NC.ite' _ (NC.pure' _) (NC.proxy' _ _)) fun _ =>
        NC.addOps' _ _)) (kur_bind (Dx.src _ _ _ _) fun _ => Dx.addOps _ _ _ [] fun y => by
          simp [defsOf, aliasDst, flattenNeed]))
  · exact kur_bind (kurs_ku kuLift_liftS Ki.toKUStepsI ((NC.ite' _ (NC.pure' _) (NC.proxy' _ _))) (Dx.src _ _ _ _))
      fun _ => kurs_crashNeedS Ki Dx _ _ _

/-- **`+collapse-lazy-atom` of the soft run**: the tree is counted in (its gates ask for parts of
its sure needs; the root's register is one of the root's sure need or fresh). -/
theorem kurs_collapseLazyAtomLS0 (nex : NextL S) :
    kurT GenSf.g I (fun _ => True) (sarR nex.laz) (collapseLazyAtomLS (Map := Map) nex) (fun _ _ => True)
      (fun _ => []) noD (softX Rq) := by
  obtain ⟨⟨s, fk, bd⟩, th⟩ := nex
  unfold collapseLazyAtomLS
  dsimp only
  rw [sarR_mk]
  refine kur_ite _ kur_fail (kur_ite _ (kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y) ?_)
  refine kur_bind (kur_conseq (kur_frame (kurs_ku kuLift_liftS Ki.toKUStepsI (P := fun _ => True)
    ((nc_sureRequireLook _)) (kur_kuN (ku_sureRequireLook s))) (regsL (bondEntries bd) ++ regsL (forkEntries fk))
    (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
    (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun nedSure => ?_
  refine kur_bind (kur_conseq (kur_frame (kurs_ku kuLift_liftS Ki.toKUStepsI (P := fun _ => True)
    (nc_collapseHead _ _) (kur_kuN (ku_collapseHead th.there nedSure))) (regsL (bondEntries bd) ++ regsL (forkEntries fk))
    (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
    (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun p => ?_
  obtain ⟨r, there⟩ := p
  refine kur_bind (kurs_rb (ro := fun _ => [r] ++ (regsL (bondEntries bd) ++ regsL (forkEntries fk))) rbs_get
    fun _ _ => Nat.le_refl _) fun _ => kur_ite _ (kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y) ?_
  have W := kurs_walkLazyS (I := I) (fun oLaz sur => kurs_collapseGateS Ki dAx_noD r there oLaz sur) there
    (mk ⟨Need.this r, s.lok⟩ fk bd)
  rw [sarR_mk] at W
  exact kur_bind W fun _ => kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y

end steps

/-- **The register of the soft `+collapse-lazy-atom`'s head** at a measure (track O37): one of the
need's, or fresh. -/
theorem kur_collapseHead {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (there : Nat) : ∀ ned : Need,
    kurT id (fun _ => True) (fun _ => True) (flattenNeed ned) (collapseHead ned there : CM Map (Nat × Nat))
      (fun _ _ => True) (fun p => [p.1]) D
  | Need.this r => by unfold collapseHead; exact kur_pure (fun _ _ => trivial) fun y => Nat.le_refl _
  | Need.none => by
    unfold collapseHead; exact kur_bind (Dx.re' _) fun r => kur_pure (fun _ _ => trivial) fun y => by simp
  | Need.pair p q => by
    unfold collapseHead
    exact kur_bind (Dx.re' _) fun r => kur_bind (Dx.emit0 _ rfl _) fun o => kur_pure (fun _ _ => trivial) fun y =>
      (List.sublist_append_right _ _).count_le y
  | Need.both r h t => by
    unfold collapseHead
    exact kur_bind (Dx.emit0 _ rfl _) fun o => kur_pure (fun _ _ => trivial) fun y =>
      (List.cons_sublist_cons.mpr (List.nil_sublist _)).count_le y

/-- **The root gate of the soft `+collapse-lazy-atom`** at a measure (track O37; the count alone):
`r` passes through, and the rest of the need the gate looks at is fresh (`sccl_root`, track D). -/
theorem kurs_collapseRootS (hR : SoftPot Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (r o : Nat) (lok : S) :
    kurT GenSf.g (fun _ => True) (fun _ => True) [r] (collapseGateS (Map := Map) r o o ⟨Need.this r, lok⟩)
      (fun _ _ => True) (fun _ => [r]) D (softX Rq) := by
  have Ki : KUStepsIS S Map (fun _ => True) Rq := kuStepsIS_true hR
  have L : kurT id (fun _ => True) (fun _ => True) [r] (sureRequireLook (⟨Need.this r, lok⟩ : Sure S) : CM Map Need)
      (fun _ _ => True) (fun n => (flattenNeed n).filter (· != r) ++ [r]) D := by
    refine Dx.same (fun g x g' _ e => ?_) (srl_blocks _) (kc_sureRequireLook _)
    obtain ⟨l, b, c⟩ := ku_sureRequireLook (Map := Map) (⟨Need.this r, lok⟩ : Sure S) g x g' e
    refine ⟨l, b, cnt_noD fun y => ?_, trivial, fun _ _ => trivial⟩
    have := c y
    show _ ≤ _ + fr g.re g'.re y
    rw [List.count_append]
    by_cases hy : y = r
    · subst hy
      have : ((flattenNeed x).filter (· != y)).count y = 0 := List.count_eq_zero.mpr fun hm => by simp at hm
      rw [this]; simp
    · have h1 : ((flattenNeed x).filter (· != r)).count y = (flattenNeed x).count y := by
        rw [List.count_filter]; simp [hy]
      have h2 : ([r] : List Nat).count y = 0 := List.count_eq_zero.mpr (by simp [hy])
      simp only [flattenNeed] at this
      rw [h1, h2]; rw [h2] at this; omega
  unfold collapseGateS
  refine kur_bind (kurs_ku kuLift_liftS Ki.toKUStepsI ((nc_sureRequireLook _)) L) fun ned => ?_
  split
  · exact kur_pure (fun _ _ => trivial) fun y => by simp
  · rename_i r'
    by_cases hr : r = r'
    · rw [if_pos hr]; exact kur_pure (fun _ _ => trivial) fun y => by simp
    · rw [if_neg hr]
      exact kurs_ku kuLift_liftS Ki.toKUStepsI ((NC.bind' (NC.ite' _ (NC.pure' _) (NC.proxy' _ _)) fun _ =>
        NC.addOps' _ _)) (kur_bind (Dx.src _ _ _ _) fun _ => Dx.addOps _ _ _ [r] fun y => by
          have : (r' != r) = true := by simp [Ne.symm hr]
          simp [defsOf, aliasDst, flattenNeed, List.filter, this]
          simp only [List.count_cons, List.count_nil]; omega)
  · rw [if_pos rfl]
    refine kur_bind (Ki.lift kuLift_liftS ((NC.pure' _)) (kur_pure (P := fun _ => True)
      (ri := (flattenNeed ned).filter (· != r) ++ [r]) (ro := fun _ => (flattenNeed ned).filter (· != r) ++ [r])
      (Q := fun src _ => src = r) (fun _ _ => rfl) fun _ => Nat.le_refl _)) fun src => ?_
    have C : ∀ p : Nat, kurT GenSf.g (fun _ => True) (fun _ => True) ((flattenNeed ned).filter (· != p) ++ [p])
        (crashNeedS (Map := Map) o (Sum.inr p) ned) (fun _ _ => True) (fun _ => [p]) D (softX Rq) := fun p => by
      unfold crashNeedS
      refine kurs_withSoft fun sf => kur_ite _ ?_ ?_
      · refine kurs_same (fun s x s' e => softAsk_g e) (fun _ _ _ _ _ => trivial) (fun s x s' e y => ?_)
          (fun _ _ _ _ _ _ _ => trivial)
        simp only [softAsk] at e
        split at e
        · cases e; simp only [List.count_append]; omega
        · obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
          cases e; have := Ki.pot.ask s.soft o p ned c hc y; simp only [List.count_append]; omega
      · exact kurs_addOps Ki Dx _ _ fun y => by rw [defsOf_cel_imm]; simp only [List.count_append]; omega
    exact fun s0 x s1 hs e => by rw [hs] at e; exact C r s0 x s1 trivial e

/-- **The count of the soft `+collapse-lazy-atom`** at a measure (track O37; the count alone): the
tree is counted in, the root's register is one of the root's sure need or fresh, and it passes the
root gate (`kurs_collapseRootS`). -/
theorem kurs_collapseLazyAtomLSD (hR : SoftPot Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (nex : NextL S) :
    kurT GenSf.g (fun _ => True) (fun _ => True) (sarR nex.laz) (collapseLazyAtomLS (Map := Map) nex) (fun _ _ => True)
      (fun x => x.elim [] fun p => [p.1]) D (softX Rq) := by
  have Ki : KUStepsIS S Map (fun _ => True) Rq := kuStepsIS_true hR
  obtain ⟨⟨s, fk, bd⟩, th⟩ := nex
  unfold collapseLazyAtomLS
  dsimp only
  rw [sarR_mk]
  refine kur_ite _ kur_fail (kur_ite _ (kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y) ?_)
  refine kur_bind (kur_conseq (kur_frame (kurs_ku kuLift_liftS Ki.toKUStepsI (P := fun _ => True)
    ((nc_sureRequireLook _)) (Dx.srl s)) (regsL (bondEntries bd) ++ regsL (forkEntries fk))
    (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
    (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun nedSure => ?_
  refine kur_bind (kur_conseq (kur_frame (kurs_ku kuLift_liftS Ki.toKUStepsI (P := fun _ => True)
    (nc_collapseHead _ _) (kur_collapseHead Dx th.there nedSure)) (regsL (bondEntries bd) ++ regsL (forkEntries fk))
    (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
    (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun p => ?_
  obtain ⟨r, there⟩ := p
  refine kur_bind (kurs_rb (ro := fun _ => [r] ++ (regsL (bondEntries bd) ++ regsL (forkEntries fk))) rbs_get
    fun _ _ => Nat.le_refl _) fun _ => kur_ite _ (kur_pure (fun _ _ => trivial) fun y => by
      show List.count y [r] ≤ _; simp only [List.count_append]; omega) ?_
  refine kur_bind (J₁ := fun _ _ => True) (R := fun _ _ => True) (r1 := fun _ => [r]) ?_ fun _ =>
    kur_pure (fun _ _ => trivial) fun y => Nat.le_refl _
  dsimp only
  unfold walkLazyS
  refine kur_bind (kur_conseq (kur_frame (kurs_collapseRootS hR Dx r there s.lok)
    (regsL (bondEntries bd) ++ regsL (forkEntries fk)) (F := fun _ => True) fun _ _ _ _ => trivial)
    (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun _ => ?_
  refine kur_ite _ (kur_pure (fun _ _ => trivial) fun y => by
    simp only [List.count_cons, List.count_nil, List.count_append]; omega) ?_
  have hf : ∀ oLaz sur, kurT GenSf.g (fun _ => True) (fun _ => True) (flattenNeed sur.ned)
      (collapseGateS (Map := Map) r there oLaz sur) (fun _ _ => True) (fun _ => []) D (softX Rq) :=
    fun oLaz sur => kurs_collapseGateS Ki Dx r there oLaz sur
  refine kur_bind (kurs_frameC (kurs_walkForksS hf fk) (X := [r] ++ regsL (bondEntries bd)) fun y => by
    simp only [List.count_append]; omega) fun _ => ?_
  exact kurs_frameC (kurs_walkBondsS hf bd) (X := [r]) fun y => by simp only [List.count_append]; omega

/-- **`+kern-need`** at every measure: its ops define the need's registers and fresh ones (`sckf_loop`,
track D); it keeps the blocks (track O37). -/
theorem kur_kernNeed {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (src : Nat) (ned : Need) :
    kurT id (fun _ => True) (fun _ => True) (flattenNeed ned) (kernNeed src ned : CM Map (List Pole)) (fun _ _ => True)
      (fun ops => defsOf ops) D := by
  refine Dx.same (fun g x g' _ e => ?_) (fun g x g' e => ?_) (kc_kernLoop src ned [])
  · obtain ⟨A, eA, e1, l1, -, c1⟩ := sckf_loop ned src [] g g' x e
    rw [List.append_nil] at eA; subst eA
    exact ⟨l1, Nat.le_of_eq (congrArg Comp.Gen.bo e1).symm, cnt_noD c1, trivial, fun _ _ => trivial⟩
  · obtain ⟨A, -, e1, -⟩ := sckf_loop ned src [] g g' x e
    rw [e1]

/-- **`+kern` of the soft run**: its register is fresh; the tree is counted in (its sure needs are
asked of the soft calls). -/
theorem kurs_kernS (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) {P : GenSf Map → Prop} (o : Nat) (laz : Lazy S) :
    kurT GenSf.g I P (sarR laz) (kernS (Map := Map) o laz) (fun _ _ => True) (fun r => [r]) D (softX Rq) := by
  unfold kernS
  refine kur_bind (kurs_ku kuLift_liftS Ki.toKUStepsI (NC.re') (Dx.re' (sarR laz))) fun r => ?_
  have hc : ∀ y, ([r] : List Nat).count y ≤ (sarR laz ++ [r]).count y := fun y => by
    simp only [List.count_append]; omega
  refine kur_bind (kurs_rb (ro := fun _ => sarR laz ++ [r]) rbs_get fun _ _ => Nat.le_refl _) fun s => ?_
  refine kur_ite _ (kur_pure (fun _ _ => trivial) hc) ?_
  refine kur_bind (kurs_frameC (kurs_walkLazyS (fun oLaz sur => ?_) o laz) (X := [r]) fun y => by
    simp only [List.count_append]; omega)
    fun _ => kur_pure (fun _ _ => trivial) fun y => Nat.le_refl _
  refine kur_bind (kurs_ku kuLift_liftS Ki.toKUStepsI ((nc_sureRequireLook _)) (Dx.srl sur))
    fun ned => kur_ite _ (kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y) ?_
  refine kur_bind (kur_ite _ (kur_pure (ro := fun _ => flattenNeed ned) (fun _ _ => trivial) fun y => Nat.le_refl _)
    (kurs_rb (rbs_liftS kuLift_liftS Ki.toKUStepsI ((NC.proxy' _ _)) (Dx.proxy _ _ []))
      fun _ _ => Nat.le_refl _))
    fun src => kurs_withSoft fun sf => ?_
  exact kur_ite _ (kurs_softAsk Ki _ _ _) (kur_bind (kurs_ku kuLift_liftS Ki.toKUStepsI ((nc_kernLoop _ _ _))
    (kur_kernNeed Dx src ned)) fun ops => kurs_addOps Ki Dx _ ops fun y => by simp)

/-- **`+kerf` of the soft run**: its register is fresh; the tree is counted in. -/
theorem kurs_kerfS (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) {P : GenSf Map → Prop} (nex : NextL S)
    (hj : NoA nex.th) :
    kurT GenSf.g I P (sarR nex.laz) (kerfS (Map := Map) nex) (fun _ _ => True) (fun x => [x.2]) D (softX Rq) := by
  unfold kerfS
  refine kur_bind (kurs_rb (ro := fun _ => sarR nex.laz) (rbs_liftS kuLift_liftS Ki.toKUStepsI ((NC.emit' rfl (by nc_jmps))) (Dx.emit0 _ rfl []))
    fun _ _ => Nat.le_refl _) fun o => ?_
  exact kur_bind (kurs_kernS Ki Dx o nex.laz) fun r => kur_pure (fun _ _ => trivial) fun y => by simp

/-- **The label of a block just emitted is the last one** (track C9s; the pre `o + 1 = bo` of the field
`lazyShut`). -/
theorem liftS_emit_last {b : Blob} {s s' : GenSf Map} {o : Nat} (e : liftS (emit b : CM Map Nat) s = some (o, s')) :
    o + 1 = s'.g.bo := by
  unfold liftS at e
  obtain ⟨⟨a, g'⟩, e', h'⟩ := Option.map_eq_some_iff.mp e
  cases h'
  obtain ⟨rfl, rfl⟩ := emit_lab e'
  rfl

/-- **`+lazy-shut` of the soft run**: the lazy itself, or a fresh register. -/
theorem kurs_lazyShutS (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (o : Nat) (laz : Lazy S) :
    kurT GenSf.g I (fun s => LL laz s.g) (sarR laz) (lazyShutS (Map := Map) o laz) (fun x s => LL x s.g)
      (fun x => sarR x) D (softX Rq) := by
  unfold lazyShutS
  refine kurs_withSoft fun sf => kur_ite _ (kur_pure (fun _ h => h) fun _ => Nat.le_refl _) ?_
  refine kur_bind (kurs_kernS Ki Dx o laz) fun r => ?_
  refine kur_pure (fun s _ => ll_ofSure _ _) fun y => ?_
  rw [sarR_ofSure]; exact Nat.le_refl _

/-- **`+emit`**: its label is below the new `bo`. -/
theorem kur_emit {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (ri : List Nat) (b : Blob) (hb : blockDefs b = []) :
    kurT (Map := Map) id (fun _ => True) (fun _ => True) ri (emit b) (fun o g => o < g.bo) (fun _ => ri) D :=
  kur_post (Dx.emit0 b hb ri) fun g o g' _ e _ => by
    obtain ⟨rfl, rfl⟩ := emit_lab e
    simp [Gen.emitted]

theorem kurs_emit (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (ri : List Nat) (b : Blob)
    (hb : blockDefs b = []) (hj : ∀ j ∈ getJmps b.fin, NoA j) :
    kurT GenSf.g I (fun _ => True) ri (liftS (emit (Map := Map) b)) (fun o s => o < s.g.bo) (fun _ => ri) D (softX Rq) :=
  Ki.lift kuLift_liftS (NC.emit' (List.append_eq_nil_iff.mp hb).1 hj) (kur_emit Dx ri b hb)

/-- A lazy with one bond, at a label below `bo`, to a lazy with `LL` (`+soft-bond`, `+lazy-bound`). -/
theorem ll_bond1 {o : Nat} {l : Lazy S} {g : Comp.Gen Map} (h : o < g.bo) (hl : LL l g) :
    LL (mk Sure.bunt [] [(o, l)]) g := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · simp only [entries, bondEntries, forkEntries, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · simp
    · exact hl.1 (0, l) (List.mem_cons_self ..)
    · exact hl.1 e (List.mem_cons_of_mem _ he)
  · simp only [entries, bondEntries, forkEntries, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons] at he
    rcases he with rfl | he
    · exact h
    · exact hl.2 e he

theorem sarR_bond1 (o : Nat) (l : Lazy S) : sarR (mk Sure.bunt [] [(o, l)]) = sarR l := by
  rw [sarR_mk, regsL_bond_cons]
  simp [bondEntries, forkEntries, regsL, Sure.bunt, flattenNeed]

theorem count_sure_le (l : Lazy S) (y : Nat) : (flattenNeed l.sure.ned).count y ≤ (sarR l).count y := by
  simp only [sarR, List.count_append]; omega

/-- **`+soft-bond`**: the sure need of the lazy under one new bond. -/
theorem kurs_softBond (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (nex : NextL S) (region : List Nat)
    (hj : NoA nex.th) :
    kurT GenSf.g I (fun _ => True) (sarR nex.laz) (softBond (Map := Map) nex region) (fun x s => LG x.goal s.g)
      (fun x => sarR x.laz) D (softX Rq) := by
  unfold softBond
  refine kur_bind (kurs_rb (ro := fun _ => sarR nex.laz) (rbs_liftS kuLift_liftS Ki.toKUStepsI ((NC.emit' rfl (by nc_jmps))) (Dx.emit0 _ rfl [])) fun _ _ => Nat.le_refl _) fun l => ?_
  refine kur_bind (kurs_emit Ki Dx _ _ rfl (by nc_jmps)) fun o => ?_
  have up : ∀ s s' : GenSf Map, s.g.bo ≤ s'.g.bo → o < s.g.bo → o < s'.g.bo := fun _ _ k h => Nat.lt_of_lt_of_le h k
  refine kur_bind (kur_conseq (kur_frame (kurs_rb (P := fun _ => True) (ro := fun _ => sarR nex.laz)
    (rbs_liftS kuLift_liftS Ki.toKUStepsI ((NC.emit' rfl (by nc_jmps))) (Dx.emit0 _ rfl [])) fun _ _ => Nat.le_refl _) [] (F := fun s => o < s.g.bo) up)
    (ro' := fun _ => sarR nex.laz) (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h.2) (fun y => by simp)
    (fun _ _ => by simp)) fun h => ?_
  refine kur_bind (kur_conseq (kur_frame (kurs_rb (P := fun _ => True) (ro := fun _ => sarR nex.laz)
    (rbs_liftS kuLift_liftS Ki.toKUStepsI ((NC.setTag' _ _)) (Dx.setTag _ _)) fun _ _ => Nat.le_refl _) [] (F := fun s => o < s.g.bo) up)
    (ro' := fun _ => sarR nex.laz) (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h.2) (fun y => by simp)
    (fun _ _ => by simp)) fun _ => ?_
  refine kurs_same (fun s x s' e => ?_) (fun s x s' p e => ?_) (fun s x s' e y => ?_) (fun s x s' p e i _ => ?_)
  · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e; rfl
  · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e; exact ll_bond1 p (ll_ofSure _ _)
  · obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    have := Ki.pot.move s.soft _ o h l c hc y
    show _ + (sarR (mk Sure.bunt [] [(o, ofSure nex.laz.sure)])).count y ≤ _
    rw [sarR_bond1, sarR_ofSure]; have := count_sure_le nex.laz y; dsimp only; omega
  · obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
    cases e; exact Ki.move trivial s _ o h l c hc i


/-- **`%mean`'s prologue bond** (track C9f): `+soft-new` then `+soft-bond`, with the count. -/
theorem kurs_meanBondS (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (prol : Nat)
    (b : Bell) (subNed : Need) (t : Nat) (aux : Option (Nat × Noun)) (region : List Nat) :
    kurT GenSf.g I (fun _ => True) (sarR (ofSure (⟨subNed, HoonSet.empty⟩ : Sure S))) (meanBondS (S := S) (Map := Map) prol b subNed t aux region)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz) D (softX Rq) := by
  unfold meanBondS
  exact kur_bind (kurs_rb (ro := fun _ => sarR (ofSure (⟨subNed, HoonSet.empty⟩ : Sure S)))
    (rbs_softNew Ki _ _ _ _ _ _ _ _ _) fun _ _ => Nat.le_refl _) fun _ => kurs_softBond Ki Dx _ region rfl
/-- **`+need-ord-alloc-regs`**: its registers are fresh and distinct (at every measure: it keeps the
blocks). -/
theorem kus_needOrdAllocRegs {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) : ∀ (bNed : NeedOrd),
    kurT id (fun _ => True) (fun _ => True) [] (needOrdAllocRegs bNed : CM Map Need) (fun _ _ => True)
      (fun x => flattenNeed x) D
  | NeedOrd.none => by
    unfold needOrdAllocRegs; exact kur_pure (fun _ _ => trivial) fun y => by simp [flattenNeed]
  | NeedOrd.this => by
    unfold needOrdAllocRegs
    exact kur_bind (Dx.re' []) fun r => kur_pure (fun _ _ => trivial) fun y => by simp [flattenNeed]
  | NeedOrd.pair p q => by
    unfold needOrdAllocRegs
    refine kur_bind (kus_needOrdAllocRegs Dx p) fun h => ?_
    refine kur_bind (kur_conseq (kur_frame (kus_needOrdAllocRegs Dx q) (flattenNeed h) (F := fun _ => True)
      fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun y => by simp)
      (fun _ _ => Nat.le_refl _)) fun t => ?_
    exact kur_ite _ kur_fail (kur_pure (fun _ _ => trivial) fun y => by
      simp [flattenNeed, List.count_append]; omega)
  | NeedOrd.both p q => by
    unfold needOrdAllocRegs
    refine kur_bind (Dx.re' []) fun r => ?_
    refine kur_bind (kur_conseq (kur_frame (kus_needOrdAllocRegs Dx p) ([] ++ [r]) (F := fun _ => True)
      fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun y => by simp)
      (fun _ _ => Nat.le_refl _)) fun h => ?_
    refine kur_bind (kur_conseq (kur_frame (kus_needOrdAllocRegs Dx q) (flattenNeed h ++ ([] ++ [r]))
      (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun y => by simp) (fun _ _ => Nat.le_refl _)) fun t => ?_
    exact kur_ite _ kur_fail (kur_pure (fun _ _ => trivial) fun y => by
      simp [flattenNeed, List.count_append, List.count_cons]; omega)

/-! ## Frames and the trees `%6` builds -/

/-- A fact of the state that every growth of `bo` keeps. -/
abbrev BoMono {σ : Type} (π : σ → Comp.Gen Map) (F : σ → Prop) : Prop :=
  ∀ s s' : σ, (π s).bo ≤ (π s').bo → F s → F s'

theorem boMono_ll {σ : Type} {π : σ → Comp.Gen Map} (l : Lazy S) : BoMono π fun s => LL l (π s) :=
  fun _ _ k h => kur_ll_up _ _ k h

theorem boMono_lg {σ : Type} {π : σ → Comp.Gen Map} (goal : CGoalL S) : BoMono π fun s => LG goal (π s) :=
  fun _ _ k h => kum_lg_up h k

/-- **A step that grows `re` and `bo` keeps every `BoMono` fact and the count** (over any projection). -/
theorem kurs_rbF {σ α : Type} {π : σ → Comp.Gen Map} {Xq : σ → List Nat} {J : σ → Prop} {F : σ → Prop} {D : Comp.Gen Map → Nat → Nat} (hF : BoMono π F)
    {m : StateT σ Option α} {J' : α → σ → Prop} (h : kurT π J (fun _ => True) [] m (fun _ _ => True) (fun _ => []) D Xq J') (ri : List Nat) :
    kurT π J F ri m (fun _ s => F s) (fun _ => ri) D Xq J' := by
  intro s x s' p e
  obtain ⟨l, b, c, -, i⟩ := h s x s' trivial e
  exact ⟨l, b, fun y => by have c1 := c y; simp only [List.count_nil] at c1; dsimp only; omega, hF s s' b p,
    fun a gx => i a (gxd_sub gx fun y => by simp)⟩

/-- **A lifted step with a count keeps every `BoMono` fact** (over any lift). -/
theorem kurs_kuF {σ α : Type} {π : σ → Comp.Gen Map} {Xq : σ → List Nat} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    {D : Comp.Gen Map → Nat → Nat} (hl : KULift π lf D Xq) {J : σ → Prop} {C : ∀ α : Type, CM Map α → Prop} {Sk : Prop}
    (Ki : KUStepsI S Map π lf J C Sk) {F : σ → Prop} (hF : BoMono π F)
    {m : CM Map α} {ri : List Nat} {ro : α → List Nat} (hb : C α m)
    (h : kurT id (fun _ => True) (fun _ => True) ri m (fun _ _ => True) ro D) :
    kurT π J F ri (lf m) (fun _ s => F s) ro D Xq := by
  intro s x s' p e
  obtain ⟨l, b, c, -, i⟩ := Ki.lift hl hb h s x s' trivial e
  exact ⟨l, b, c, hF s s' b p, i⟩

theorem idM_blocks : ∀ (g : Comp.Gen Map) x g', (idM : CM Map Nat) g = some (x, g') → g'.blocks = g.blocks :=
  fun _ _ _ e => by cases e; rfl

theorem getCond_blocks : ∀ (g : Comp.Gen Map) x g', (getCond : CM Map (Map (Nat × List Nat))) g = some (x, g') →
    g'.blocks = g.blocks :=
  fun _ _ _ e => by cases e; rfl

/-- A cond read keeps the state and returns its cond (track C9j). -/
theorem liftS_getCond {s s' : GenSf Map} {c : Map (Nat × List Nat)}
    (e : liftS (getCond : CM Map (Map (Nat × List Nat))) s = some (c, s')) : s' = s ∧ s.g.cond = c := by
  simp only [liftS, getCond, Option.map_some] at e
  cases e; exact ⟨rfl, rfl⟩

/-- **The read of `cond` returns the state's `cond`** (track K1: the snapshot `kur_bindRem` asks). -/
theorem kur_getCondEq {I F : GenSf Map → Prop} {ri : List Nat} {D : Comp.Gen Map → Nat → Nat} {X : GenSf Map → List Nat}
    (h : kurT GenSf.g I F ri (liftS (getCond : CM Map (Map (Nat × List Nat)))) (fun _ s => F s) (fun _ => ri) D X) :
    kurT GenSf.g I F ri (liftS (getCond : CM Map (Map (Nat × List Nat)))) (fun c s => F s ∧ s.g.cond = c)
      (fun _ => ri) D X := fun s x s' p e => by
  obtain ⟨l, b, c, q, i⟩ := h s x s' p e
  refine ⟨l, b, c, ⟨q, ?_⟩, i⟩
  simp only [liftS, getCond, Option.map_some] at e
  cases e; rfl

/-- The fork of two lazies (the tree of `+sect` and of `%6` for `%pick`) has `LL`. -/
theorem ll_fork1 {y n : Nat} {l0 l1 : Lazy S} {g : Comp.Gen Map} (hy : y < g.bo) (hn : n < g.bo) (h0 : LL l0 g)
    (h1 : LL l1 g) : LL (mk Sure.bunt [((y, l0), (n, l1))] []) g := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · simp only [entries, bondEntries, forkEntries, List.nil_append, List.append_nil, List.cons_append,
      List.mem_cons, List.mem_append] at he
    rcases he with rfl | rfl | he | rfl | he
    · simp
    · exact h0.1 (0, l0) (List.mem_cons_self ..)
    · exact h0.1 _ (List.mem_cons_of_mem _ he)
    · exact h1.1 (0, l1) (List.mem_cons_self ..)
    · exact h1.1 _ (List.mem_cons_of_mem _ he)
  · simp only [entries, bondEntries, forkEntries, List.nil_append, List.append_nil, List.cons_append,
      List.mem_cons, List.mem_append] at he
    rcases he with rfl | he | rfl | he
    · exact hy
    · exact h0.2 _ he
    · exact hn
    · exact h1.2 _ he

/-- **`+past` of a fork** (through `liftO`). -/
theorem kur_pastFork {D : Comp.Gen Map → Nat → Nat} (Ss : KUStepsS S Map D) (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) :
    kurT (Map := Map) id (fun _ => True) (fun g => LL laz g) (sarR laz) (liftO (pastFork cod laz nom)) (fun x g => LL x g)
      (fun x => sarR x) D := by
  intro g x g' p e
  unfold liftO at e
  obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.mp e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨hc, hL⟩ := Ss.pastFork cod laz l nom hl
  exact ⟨Nat.le_refl _, Nat.le_refl _, fun y => by have := hc y; dsimp only; omega, hL _ p, fun _ _ => trivial⟩

/-- **The tail of `%6` for `%pick`** (`finS`): `+copy`, or a hop, `+lazy-shut` and `+copy`.  Track G1c:
over the goal stack, the test's result on top and the fork tree its first rider. -/
theorem kurs_finS {Γ : Type} {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (St : KUSteps S Map D)
    {IG : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Hh : Bool} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Dl : Option (Comp.Gen Map → Nat → Nat)} [OpBase Hh Op] [MsOk Ms] (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) (nexCond : NextL S) (lazy : Lazy S)
    (hj : NoA nexCond.th) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT GenSf.g (IG ((nexCond.goal, lazy :: R, γ) :: Gs)) (fun s => LL nexCond.laz s.g ∧ LL lazy s.g)
      (sarR nexCond.laz ++ sarR lazy) (finS (Map := Map) nexCond lazy)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz) D (softX Rq) (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  unfold finS
  refine kurs_withSoft fun sf => kur_ite _ (Kg.toKUBinI.copyK kuLift_liftS St nexCond lazy hj R γ Gs) ?_
  refine kur_bind (kur_preI (kur_past (fun _ => True) (kur_stepPost (E := fun o s => o + 1 = s.g.bo)
    (kurs_rbF (fun s s' k h => ⟨boMono_ll _ s s' k h.1, boMono_ll _ s s' k h.2⟩)
    (kur_addI (rbs_liftS kuLift_liftS (kuStepsI_true (S := S)) ((NC.emit' rfl (by nc_jmps))) (Dx.emit0 _ rfl []))
      (keepI_ofNoD (keepI_pre (Kg.hop _ nexCond.laz nexCond.th (lazy :: R) γ Gs (by blob_ok) (by nc_jmps) rfl)
        fun _ h => okSel_hopFree regFree_nil h))) _)
    fun _ _ _ _ e => liftS_emit_last e)) fun _ _ i => ⟨i, trivial⟩) fun o => ?_
  refine kur_bind (kur_conseq (kur_frame (kur_addI (kur_conseq (kurs_lazyShutS (kuStepsIS_true (Kg.sameS []).pot) Dx o lazy)
      (fun _ h => h.1) (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _))
    (Kg.lazyShutK o lazy nexCond.laz R γ Gs hT fun s h => let ⟨s1, _, i1, e1, _⟩ := h; ⟨s1, _, _, _, i1, e1⟩)) (sarR nexCond.laz)
    (F := fun s => LL nexCond.laz s.g) (boMono_ll _)) (fun _ h => ⟨⟨h.1.2, h.2⟩, h.1.1⟩) (fun _ _ h => h)
    (fun y => by simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)) fun lazy' => ?_
  exact kur_conseq (Kg.toKUBinI.copyK kuLift_liftS St (⟨nexCond.laz, jmp0 o⟩ : NextL S) lazy' rfl R γ Gs)
    (fun _ h => ⟨h.2, h.1⟩) (fun _ _ h => h) (fun y => by dsimp only; simp only [List.count_append]; omega)
    (fun _ _ => Nat.le_refl _)

/-! ## The case `%6` for a goal `%next` -/

/-- **`+fork` then `+sect`** (`sixNextForkCS`): the goal's tree forked on the test's fresh register,
each branch run on its half, the halves' results under one fork, `+past`, `+lazy-shut`, the test
run for `rCond`, `+copy`.  Track G1: over a goal stack (`kurRG`, `KUStepsGS`, `GFam`); G1b: with riders.
From `(next laz th, R, γ) :: Gs`: `+fork` puts the kids `g0`, `g1` on top with no rider and leaves `R` on a
tree-less goal at `th` below them; branch 1 runs over `g0` (`perm`), branch 0 over branch 1's result
(`perm`); `+sect` puts the `%pick` goal of its hops on top, its fork tree riding on it with `R` (G1c);
`+past` of the rider; the test's goal is put on top by `tail` (its riders the fork tree and `R`),
`+lazy-shut` shuts the first rider, the test runs, `+copy` merges the rider into its result.  The soft run's instance is
`kurs_sixNext`'s call at `fun _ => I` (`KUStepsIS.toG`, `kurRG_const`, `gFam_const`, `R = Gs = []`). -/
theorem kurs_sixNextFork {Γ : Type} {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} (Fm : DFam Df) {K : Nat → Bool}
    (Dx : DAx (Map := Map) (Df K)) (St : KUSteps S Map (Df K)) (Ss : ∀ K, KUStepsS S Map (Df K))
    {IG : List (GEl S Γ) → GenSf Map → Prop} {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} {Tp : Option (Γ → Prop)} (Fg : GFam IG Fr Fl Tp) {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Hh : Bool} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Dl : Option (Comp.Gen Map → Nat → Nat)} [OpBase Hh Op] [MsOk Ms] [DLo Dl Df] (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) (cod : Bell → Option Bool)
    {rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)} (hp : ∀ F R γ Gs, KRT Dl Sm R Gs (addD (Df K) F) (kurRG (Map := Map) GenSf.g IG R γ Gs rp (addD (Df K) F) NoA (softX Rq)))
    (hq : ∀ K F R γ Gs, KRT Dl Sm R Gs (addD (Df K) F) (kurRG (Map := Map) GenSf.g IG R γ Gs rq (addD (Df K) F) NoA (softX Rq)))
    (hr : ∀ F R γ Gs, KRT Dl Sm R Gs (addD (Df K) F) (kurRG (Map := Map) GenSf.g IG R γ Gs rr (addD (Df K) F) NoA (softX Rq))) (hpa : RunJ NoA rp)
    (hrun : Hr → SixRuns rq rr Rk) (p : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat) (hth : NoA th) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs (Df K)) :
    kurT GenSf.g (IG ((CGoalL.next laz th, R, γ) :: Gs)) (fun s => LL laz s.g) (sarR laz) (sixNextForkCS cod rp rq rr p laz th region)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz) (Df K) (softX Rq) (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  have K0 : KUStepsI S Map GenSf.g (fun m => liftS m) (fun _ => True) := kuStepsI_true
  refine kur_pinI fun s0 => ?_
  unfold sixNextForkCS
  refine kur_bind (kur_ride _ _ (kur_addI (kurs_kuF kuLift_liftS K0 (boMono_ll laz) (NC.re') (Dx.re' (sarR laz)))
    (Kg.keep _ ncrh_re rb_re))) fun rCond => ?_
  refine kur_bindE (kur_rideRead _ _ (kur_conseq (kur_frame (kur_addI (kuLift_liftS ((Ss K).fork ⟨laz, th⟩ rCond))
    (Kg.forkK ⟨laz, th⟩ rCond R γ Gs (fun s ⟨s00, _, e0, _, gx0, i00⟩ => ⟨s00, i00, e0, gx0⟩)
      (fun q e s => MsOk.all q e s) hT)) [rCond]
    (F := fun _ => True) (fun _ _ _ _ => trivial)) (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1)
    (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _))) (Ends.liftS (forkL_noA _ _)) fun gg hgg => ?_
  rcases gg with ⟨g0, g1⟩
  -- the riders of the goal, on a tree-less goal at its target
  let Ph : GEl S Γ := (CGoalL.next (ofSure Sure.bunt) th, R, pmG Pm (pdG Pd γ rCond))
  have F01 : BoMono (Map := Map) GenSf.g fun s => LL g0.laz s.g ∧ LL g1.laz s.g :=
    fun s s' k h => ⟨boMono_ll _ s s' k h.1, boMono_ll _ s s' k h.2⟩
  refine kur_bind (kur_ride _ _ (kurs_rbF F01 (kur_addI (rbs_liftS kuLift_liftS K0 (NC.idM') (Dx.rb rb_idM idM_blocks kc_idM))
    (Kg.keep _ ncrh_idM rb_idM)) _)) fun rid => ?_
  refine kur_bind (kur_ride _ _ (kur_getCondEq (kurs_rbF F01 (kur_addI (rbs_liftS kuLift_liftS K0 (NC.getCond') (Dx.rb rb_getCond getCond_blocks kc_getCond))
    (Kg.keep _ ncrh_getCond rb_getCond)) _))) fun cb => ?_
  -- branch 1 on top (`perm`), from a fresh ghost `γ1` recording `cb` (`kur_reset` at `rst`)
  refine kur_preIA (I' := IG ((g1.goal, [], γ) :: (g0.goal, [], γ) :: Ph :: Gs)) ?_
    fun s _ _ i => Fg.permTop s (List.Perm.swap (g1.goal, [], γ) (g0.goal, [], γ) (Ph :: Gs)) (Fg.top s i) i
  refine kur_resetA (I := IG) (Rk := fun γ' s => Ck γ' g1.goal s.g.cond) (C := fun γ' => Ck γ' g1.goal cb) (fun s i => Kg.rst s i)
    (fun s γ' p r => by rw [← p.2]; exact r) (Kg.ckAny g1.goal cb γ) fun γ1 hc1 => ?_
  refine kur_bind (kur_ride _ _ (kur_conseq (kur_frameX (KRT.app (hr (sarR g0.laz ++ [rCond]) [] γ1 ((g0.goal, [], γ) :: Ph :: Gs)) (hT.le fun g y => by tie_arith [Ph])
    (CGoalL.next g1.laz g1.th) (rid :: region) (goalJ_next hgg.2)) (sarR g0.laz ++ [rCond]) (fun _ => Nat.le_refl _)
    (F := fun s => LL g0.laz s.g) fun g g' _ => boMono_ll _ g g') (fun _ h => ⟨h.1.2, h.1.1⟩) (fun _ _ h => h)
    (fun y => by simp only [sarG_next, List.count_append]; omega) (fun _ _ => Nat.le_refl _))) fun nex1 => ?_
  refine kur_bind (kur_ride _ _ (kur_getCondEq (kurs_rbF (fun s s' k h => ⟨boMono_lg _ s s' k h.1, boMono_ll _ s s' k h.2⟩)
    (kur_addI (rbs_liftS kuLift_liftS K0 (NC.getCond') (Dx.rb rb_getCond getCond_blocks kc_getCond))
      (Kg.keep _ ncrh_getCond rb_getCond)) _))) fun cw => ?_
  -- branch 0 on top (`perm`), from a fresh ghost `γ0` recording `cw`; `+sect` reads both
  refine kur_preIA (I' := IG ((g0.goal, [], γ) :: (nex1.goal, [], γ1) :: Ph :: Gs)) ?_
    fun s _ a i => Fg.permTop s (List.Perm.swap (g0.goal, [], γ) (nex1.goal, [], γ1) (Ph :: Gs)) (Fg.top s0 a.1.1) i
  refine kur_resetA (I := IG) (Rk := fun γ' s => Ck γ' g0.goal s.g.cond) (C := fun γ' => Ck γ' g0.goal cw) (fun s i => Kg.rst s i)
    (fun s γ' p r => by rw [← p.2]; exact r) (Kg.ckAny g0.goal cw γ) fun γ0 hc0 => ?_
  refine kur_bindRem Fm (kur_ride _ _ (kur_conseq (kur_frameX (KRT.app (hq (remK K cw) (sarR nex1.laz ++ [rCond]) [] γ0 ((nex1.goal, [], γ1) :: Ph :: Gs))
    (hT.le fun g y => by have := Fm.mono K cw g y; tie_arith [Ph])
    (CGoalL.next g0.laz g0.th) (rid :: region) (goalJ_next hgg.1)) (sarR nex1.laz ++ [rCond]) (fun _ => Nat.le_refl _)
    (F := fun s => LL nex1.laz s.g) fun g g' _ => boMono_ll _ g g') (fun _ h => ⟨h.1.2, h.1.1⟩) (fun _ _ h => h)
    (fun y => by simp only [sarG_next, List.count_append]; omega) (fun _ _ => Nat.le_refl _))) (fun nex0 =>
    kur_conseq (kur_frameX (E := [rCond]) (kur_addI (kuLift_liftS (kur_addD ((Ss (remK K cw)).sect nex0 nex1 g0.th.there g1.th.there (rid :: region)
    cb cw (Fm.keys K cw)) [rCond])) fun s x s' _ e i gx => by
      obtain ⟨i0, ⟨i1, hll⟩, s4', ⟨s4, ⟨s3', ⟨s3, ⟨s2, ⟨s1, ⟨s00, rfl, e0, -⟩, e1, -⟩, e2, -⟩, e3, -⟩, e4, p4, gx4, i4⟩, e5, -⟩, e6, p6, gx6, i6⟩ := i
      obtain ⟨h3, c3⟩ := liftS_getCond e3
      obtain ⟨h5, c4⟩ := liftS_getCond e5
      exact Kg.sectK laz s00 nex0 nex1 g0.laz g1.laz g0.th g1.th (rid :: region) cb cw th γ0 γ1 R (pdG Pd γ rCond) Gs hc1 hc0 (pdStart_mark rCond i1)
        (D := addD (Df (remK K cw)) [rCond]) (hT.le fun g y => by have := Fm.mono K cw g y; simp only [addD]; omega) (DLo.at (remK K cw) [rCond]) s x s'
        (fun h => by
          obtain ⟨env, snd, sup, q, r, rfl, rfl⟩ := hrun h
          exact ⟨hth, hll, s2, s3, s4, rid, env, snd, sup, q, r, ⟨Or.inl ⟨rCond, s1, e0, e1⟩, e2, rfl, c3, h3 ▸ e4, c4, h5 ▸ e6, by subst h5; exact ⟨p6.1.2, gxl_sub (gxl_of_gxd gx6) fun y => by simp only [sarG_next, List.count_append]; omega,
            by subst h3; exact p4.1.2, by subst h3; exact gxl_sub (gxl_of_gxd gx4) fun y => by simp only [sarG_next, List.count_append]; omega⟩⟩,
            sectBD_of ⟨⟨γ, by subst h3; exact i4⟩, by subst h5; exact i6⟩
              (fun f hf => by subst h3; exact gxd_floor (DLo.le f hf K) gx4 fun y => by simp only [sarG_next, List.count_append]; omega)
              (fun f hf => by subst h5; exact gxd_floor (DLo.le f hf (remK K cw)) gx6 fun y => by simp only [sarG_next, List.count_append]; omega)⟩)
        e i0 gx) [rCond] (fun _ => Nat.le_refl _) (F := fun _ => True)
    (fun _ _ _ _ _ => trivial)) (fun _ h => ⟨⟨h.1, h.2⟩, trivial⟩)
    (fun _ _ h => h.1) (fun y => by simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)) fun t => ?_
  rcases t with ⟨lazy, yes, nuh⟩
  refine kur_bind (kur_conseq (kur_frame (kur_addI (K0.lift kuLift_liftS ((NC.liftO' _)) (kur_pastFork (Ss K) cod lazy p))
    (keepI_ofNoD (keepI_nil (Kg.pastFork cod lazy p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) R (pdG Pd γ rCond) Gs)))) [rCond]
    (F := fun _ => True) (fun _ _ _ _ => trivial)) (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1)
    (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun lazy1 => ?_
  refine kur_bind (kur_preI (kur_past (fun _ => True) (kur_stepPost (E := fun o s => o + 1 = s.g.bo) (kur_conseq (ro' := fun _ => sarR lazy1 ++ [rCond]) (kur_frame (kur_addI (kur_conseq (K0.lift kuLift_liftS (NC.emit' rfl (by nc_jmps))
    (Dx.emit0 _ rfl [rCond])) (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _))
    (keepI_ofNoD (Kg.brnK _ rCond
      (CGoalL.pick (jmp0 yes) (jmp0 nuh)) (lazy1 :: R) γ Gs (by blob_ok) (by nc_jmps) fun _ => ⟨_, _, rfl⟩))) (sarR lazy1)
      (F := fun s => LL lazy1 s.g) (boMono_ll lazy1))
    (fun _ h => ⟨⟨fun j hj => Or.inl hj, tailR_ri fun _ q hq => by simpa [tailRegs, flattenNeed] using hq⟩, h⟩) (fun _ _ h => h.2) (fun y => by simp only [List.count_append]; omega)
    (fun _ y => by simp only [List.count_append]; omega)) fun _ _ _ _ e => liftS_emit_last e)) fun _ _ i => ⟨i, trivial⟩) fun o => ?_
  refine kur_bind (kur_conseq (kur_frame (kur_addI (kur_conseq (kurs_lazyShutS (kuStepsIS_true (Kg.sameS []).pot) Dx o lazy1)
      (fun _ h => h.1) (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _))
    (Kg.lazyShutK o lazy1 (ofSure ⟨Need.this rCond, HoonSet.empty⟩) R γ Gs hT fun s h => let ⟨s1, _, i1, e1, _⟩ := h; ⟨s1, _, _, _, i1, e1⟩))
    [rCond] (F := fun _ => True)
    (fun _ _ _ _ => trivial)) (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1) (fun _ => Nat.le_refl _)
    (fun _ _ => Nat.le_refl _)) fun lazy2 => ?_
  refine kur_bindE (kur_conseq (kur_frameX (KRT.app (hp (sarR lazy2) (lazy2 :: R) γ Gs) (hT.le fun g y => by tie_arith)
    (CGoalL.next (ofSure ⟨Need.this rCond, HoonSet.empty⟩) (jmp0 o)) region
    (goalJ_next rfl)) (sarR lazy2) (fun _ => Nat.le_refl _) (F := fun s => LL lazy2 s.g) fun g g' _ => boMono_ll _ g g') (fun s h => ⟨lg_ofSure _ _ _, h⟩) (fun _ _ h => h)
    (fun y => by rw [sarG_next, sarR_ofSure]; simp only [flattenNeed, List.count_append]; omega)
    (fun _ _ => Nat.le_refl _)) (hpa.ends region goalJ_jmp0) fun nexCond hc => ?_
  exact kur_addI ((kuBinI_true (Jx := NoA)).copyK kuLift_liftS St nexCond lazy2 hc [] () []) (keepI_ofNoD (Kg.copy nexCond lazy2 R γ Gs hc))

theorem rb_oo : RB (Map := Map) (oo : CM Map Nat) := fun g x g' e => by
  cases e; exact ⟨Nat.le_refl _, Nat.le_succ _⟩

theorem oo_blocks : ∀ (g : Comp.Gen Map) x g', (oo : CM Map Nat) g = some (x, g') → g'.blocks = g.blocks :=
  fun _ _ _ e => by cases e; rfl

/-- `oo` takes a label and makes no block (track C9b: `NC`'s frame). -/
theorem freshNJ_oo : Raw.FreshNJ (oo : CM Map Nat) := fun g x g' hl e => by
  have hb := oo_blocks g x g' e
  have hr := rb_oo g x g' e
  refine ⟨hr.2, fun k b h => Nat.lt_of_lt_of_le (hl k b (hb ▸ h)) hr.2, fun k _ => by rw [hb]; exact SameAt.refl _ _,
    fun k b h hk => absurd (hl k b (hb ▸ h)) (Nat.not_lt.mpr hk)⟩

theorem NC.oo' : NC (oo : CM Map Nat) :=
  ⟨fun _ _ => bt_oo, freshNJ_oo, TieGrow.oo', SimM.oo', CFM.ofKC KC.oo' rb_oo⟩

/-- **`+fork-sure` then `+sect`** (`sixNextSimpleCS`): the sure need forked, each branch run on its
half, the halves' results under one fork, `+past`, the test run for `%pick`, the tail `finS`.  Track G1c:
over the goal stack, as `kurs_sixNextFork`: the kids on top, `+sect` puts the `%pick` goal of its hops
on top with the fork tree riding on it, `+past` of the rider, the test, `finS`. -/
theorem kurs_sixNextSimple {Γ : Type} {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} (Fm : DFam Df) {K : Nat → Bool}
    (Dx : DAx (Map := Map) (Df K)) (St : KUSteps S Map (Df K)) (Ss : ∀ K, KUStepsS S Map (Df K))
    {IG : List (GEl S Γ) → GenSf Map → Prop} {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} {Tp : Option (Γ → Prop)} (Fg : GFam IG Fr Fl Tp) {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Hh : Bool} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Dl : Option (Comp.Gen Map → Nat → Nat)} [OpBase Hh Op] [MsOk Ms] [DLo Dl Df] (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) (cod : Bell → Option Bool)
    {rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)} (hp : ∀ F R γ Gs, KRT Dl Sm R Gs (addD (Df K) F) (kurRG (Map := Map) GenSf.g IG R γ Gs rp (addD (Df K) F) NoA (softX Rq)))
    (hq : ∀ K F R γ Gs, KRT Dl Sm R Gs (addD (Df K) F) (kurRG (Map := Map) GenSf.g IG R γ Gs rq (addD (Df K) F) NoA (softX Rq)))
    (hr : ∀ F R γ Gs, KRT Dl Sm R Gs (addD (Df K) F) (kurRG (Map := Map) GenSf.g IG R γ Gs rr (addD (Df K) F) NoA (softX Rq))) (hpa : RunJ NoA rp)
    (hrun : Hr → SixRuns rq rr Rk) (p : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat) (hth : NoA th) (hne : noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs (Df K)) :
    kurT GenSf.g (IG ((CGoalL.next laz th, R, γ) :: Gs)) (fun s => LL laz s.g) (sarR laz) (sixNextSimpleCS cod rp rq rr p laz th region)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz) (Df K) (softX Rq) (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  refine kur_pinI fun z0 => ?_
  unfold sixNextSimpleCS
  rw [forkSureO_bind]
  let Ph : GEl S Γ := (CGoalL.next (ofSure Sure.bunt) th, R, pmG Pm γ)
  have FC : kurT GenSf.g (fun _ => True) (fun s => LL laz s.g) (sarR laz) (forkSureO (fun m => liftS m) laz.sure th.there)
      (fun _ s => LL laz s.g) (fun x => flattenNeed x.2.1.ned ++ flattenNeed x.2.2.ned) (Df K) (softX Rq) := by
    unfold forkSureO
    refine kur_bind (kurs_rbF (boMono_ll laz) (rbs_liftS kuLift_liftS (kuStepsI_true (S := S)) NC.oo' (Dx.rb rb_oo oo_blocks KC.oo')) _) fun o0 => ?_
    refine kur_bind (kurs_rbF (boMono_ll laz) (rbs_liftS kuLift_liftS (kuStepsI_true (S := S)) NC.oo' (Dx.rb rb_oo oo_blocks KC.oo')) _) fun o1 => ?_
    refine kur_bind (R := fun _ s => LL laz s.g) (r1 := fun x : Sure S × Sure S => flattenNeed x.1.ned ++ flattenNeed x.2.ned) (fun s x s' p e => ?_)
      fun pr => kur_pure (fun _ h => h) (fun y => Nat.le_refl _)
    obtain ⟨l, b, c, -, -⟩ := kuLift_liftS (kur_conseq ((Ss K).forkSure laz.sure th.there o0 o1) (fun _ h => h)
      (fun _ _ h => h) (count_sure_le laz) (fun _ _ => Nat.le_refl _)) s x s' trivial e
    exact ⟨l, b, c, boMono_ll laz s s' b p, fun _ _ => trivial⟩
  have FS : kurT GenSf.g (IG ((CGoalL.next laz th, R, γ) :: Gs)) (fun s => LL laz s.g) (sarR laz)
      (forkSureO (fun m => liftS m) laz.sure th.there)
      (fun _ s => LL laz s.g) (fun x => flattenNeed x.2.1.ned ++ flattenNeed x.2.2.ned) (Df K) (softX Rq)
      (fun x => IG ((CGoalL.next (ofSure x.2.1) (jmp0 x.1.1), [], γ) :: (CGoalL.next (ofSure x.2.2) (jmp0 x.1.2), [], γ) :: Ph :: Gs)) :=
    kur_addI FC fun s x s' _ e i x1 => Kg.forkSure laz th R γ Gs hth hne s x s' trivial e i
      (by have := gxd_of_gxl (gxl_of_gxd (gxd_sub (gxd_right x1) (count_sure_le laz))); exact this)
  refine kur_bind (kur_ride _ _ FS) fun ss => ?_
  rcases ss with ⟨⟨o0, o1⟩, s0, s1⟩
  refine kur_bind (kur_ride _ _ (kurs_rbF (boMono_ll laz) (rbs_liftS kuLift_liftS (Kg.same _) ncrh_idM (Dx.rb rb_idM idM_blocks kc_idM)) _)) fun rid => ?_
  refine kur_bind (kur_ride _ _ (kur_getCondEq (kurs_rbF (boMono_ll laz) (rbs_liftS kuLift_liftS (Kg.same _) ncrh_getCond (Dx.rb rb_getCond getCond_blocks kc_getCond)) _))) fun cb => ?_
  -- branch 1 on top (`perm`), from a fresh ghost `γ1` recording `cb` (`kur_reset` at `rst`)
  refine kur_preIA (I' := IG ((CGoalL.next (ofSure s1) (jmp0 o1), [], γ) :: (CGoalL.next (ofSure s0) (jmp0 o0), [], γ) ::
    Ph :: Gs)) ?_ fun s _ _ i => Fg.permTop s (List.Perm.swap (CGoalL.next (ofSure s1) (jmp0 o1), [], γ)
      (CGoalL.next (ofSure s0) (jmp0 o0), [], γ) (Ph :: Gs)) (Fg.top s i) i
  refine kur_resetA (I := IG) (Rk := fun γ' s => Ck γ' (CGoalL.next (ofSure s1) (jmp0 o1)) s.g.cond)
    (C := fun γ' => Ck γ' (CGoalL.next (ofSure s1) (jmp0 o1)) cb) (fun s i => Kg.rst s i)
    (fun s γ' p r => by rw [← p.2]; exact r) (Kg.ckAny _ cb γ) fun γ1 hc1 => ?_
  refine kur_bind (kur_ride _ _ (kur_conseq (kur_frameX (KRT.app (hr (flattenNeed s0.ned) [] γ1 ((CGoalL.next (ofSure s0) (jmp0 o0), [], γ) :: Ph :: Gs))
    (hT.le fun g y => by tie_arith [Ph, sarR_ofSure s0])
    (CGoalL.next (ofSure s1) (jmp0 o1)) (rid :: region) (goalJ_next rfl)) (flattenNeed s0.ned) (fun _ => Nat.le_refl _)
    (F := fun _ => True) (fun _ _ _ _ _ => trivial)) (fun _ _ => ⟨lg_ofSure _ _ _, trivial⟩) (fun _ _ h => h.1)
    (fun y => by rw [sarG_next, sarR_ofSure]; dsimp only; simp only [List.count_append]; omega)
    (fun _ _ => Nat.le_refl _))) fun nex1 => ?_
  refine kur_bind (kur_ride _ _ (kur_getCondEq (kurs_rbF (boMono_lg _) (rbs_liftS kuLift_liftS (Kg.same _) ncrh_getCond (Dx.rb rb_getCond getCond_blocks kc_getCond)) _))) fun cw => ?_
  -- branch 0 on top (`perm`), from a fresh ghost `γ0` recording `cw`; `+sect` reads both
  refine kur_preIA (I' := IG ((CGoalL.next (ofSure s0) (jmp0 o0), [], γ) :: (nex1.goal, [], γ1) :: Ph :: Gs)) ?_
    fun s _ a i => Fg.permTop s (List.Perm.swap (CGoalL.next (ofSure s0) (jmp0 o0), [], γ) (nex1.goal, [], γ1) (Ph :: Gs)) (Fg.top _ a.1.1) i
  refine kur_resetA (I := IG) (Rk := fun γ' s => Ck γ' (CGoalL.next (ofSure s0) (jmp0 o0)) s.g.cond)
    (C := fun γ' => Ck γ' (CGoalL.next (ofSure s0) (jmp0 o0)) cw) (fun s i => Kg.rst s i)
    (fun s γ' p r => by rw [← p.2]; exact r) (Kg.ckAny _ cw γ) fun γ0 hc0 => ?_
  refine kur_bindRem Fm (kur_ride _ _ (kur_conseq (kur_frameX (KRT.app (hq (remK K cw) (sarR nex1.laz) [] γ0 ((nex1.goal, [], γ1) :: Ph :: Gs))
    (hT.le fun g y => by have := Fm.mono K cw g y; tie_arith [Ph])
    (CGoalL.next (ofSure s0) (jmp0 o0)) (rid :: region) (goalJ_next rfl)) (sarR nex1.laz) (fun _ => Nat.le_refl _)
    (F := fun s => LL nex1.laz s.g) fun g g' _ => boMono_ll _ g g') (fun _ h => ⟨lg_ofSure _ _ _, h.1⟩) (fun _ _ h => h)
    (fun y => by rw [sarG_next, sarR_ofSure]; simp only [List.count_append]; omega)
    (fun _ _ => Nat.le_refl _))) (fun nex0 =>
    kur_addI (kuLift_liftS ((Ss (remK K cw)).sect nex0 nex1 o0 o1 (rid :: region) cb cw (Fm.keys K cw)))
      (fun s x s' _ e i gx => by
        obtain ⟨i0, ⟨i1, hll⟩, s4', ⟨s4, ⟨s3', ⟨s3, ⟨s2, ⟨s00, rfl, e1, -⟩, e2, -⟩, e3, -⟩, e4, -, gx4, i4⟩, e5, -⟩, e6, p6, gx6, i6⟩ := i
        obtain ⟨h3, c3⟩ := liftS_getCond e3
        obtain ⟨h5, c4⟩ := liftS_getCond e5
        exact Kg.sectK laz s00 nex0 nex1 (ofSure s0) (ofSure s1) (jmp0 o0) (jmp0 o1) (rid :: region) cb cw th γ0 γ1 R γ Gs
          hc1 hc0 (pdStart_self i1) (D := Df (remK K cw)) (hT.le fun g y => by have := Fm.mono K cw g y; omega) (fun f e g y => DLo.le f e (remK K cw) g y) s x s'
          (fun h => by
            obtain ⟨env, snd, sup, q, r, rfl, rfl⟩ := hrun h
            exact ⟨hth, hll, s2, s3, s4, rid, env, snd, sup, q, r, ⟨Or.inr ⟨o0, o1, (s0, s1), e1, rfl, rfl, rfl, rfl⟩, e2, rfl, c3,
              h3 ▸ e4, c4, h5 ▸ e6, by subst h5; exact ⟨lg_ofSure s0 (jmp0 o0) _, gxl_sub (gxl_of_gxd gx6) fun y => by rw [sarR_ofSure]; simp only [List.count_append]; omega,
                lg_ofSure s1 (jmp0 o1) _, by subst h3; exact gxl_sub (gxl_of_gxd gx4) fun y => by rw [sarR_ofSure]; simp only [List.count_append]; omega⟩⟩,
              sectBD_of ⟨⟨γ, by subst h3; exact i4⟩, by subst h5; exact i6⟩
                (fun f hf => by subst h3; exact gxd_floor (DLo.le f hf K) gx4 fun y => by rw [sarR_ofSure]; simp only [List.count_append]; omega)
                (fun f hf => by subst h5; exact gxd_floor (DLo.le f hf (remK K cw)) gx6 fun y => by rw [sarR_ofSure]; simp only [List.count_append]; omega)⟩)
          e i0 gx)) fun t => ?_
  rcases t with ⟨lazy, yes, nuh⟩
  refine kur_bind (kur_addI ((kuStepsI_true (S := S)).lift kuLift_liftS ((NC.liftO' _)) (kur_pastFork (Ss K) cod lazy p))
    (keepI_ofNoD (keepI_nil (Kg.pastFork cod lazy p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) R γ Gs)))) fun lazy1 => ?_
  refine kur_bindE (kur_conseq (kur_frameX (KRT.app (hp (sarR lazy1) (lazy1 :: R) γ Gs) (hT.le fun g y => by tie_arith) (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region goalJ_pick0)
    (sarR lazy1) (fun _ => Nat.le_refl _) (F := fun s => LL lazy1 s.g) fun g g' _ => boMono_ll _ g g') (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h)
    (fun y => by simp [sarG]) (fun _ _ => Nat.le_refl _)) (hpa.ends region goalJ_pick0) fun nexCond hc => ?_
  exact kurs_finS Dx St Kg nexCond lazy1 hc R γ Gs hT

/-- **`+copy` of each lazy of `bys`, in order.** -/
theorem copyL_noA {first : NextL S} {second : Lazy S} {g g' : Comp.Gen Map} {x : NextL S}
    (e : (copyL first second : CM Map (NextL S)) g = some (x, g')) : NoA x.th := by
  unfold copyL at e
  obtain ⟨o, g1, -, e⟩ := bind_some e
  obtain ⟨_, g2, -, e⟩ := bind_some e
  cases e; rfl

theorem nc_copyAll : ∀ (bys : List (Lazy S)) (nex : NextL S), NoA nex.th → NC (Map := Map) (copyAll nex bys)
  | [], nex, _ => by unfold copyAll; exact NC.pure' _
  | b :: rest, nex, hj => by
    unfold copyAll; exact NC.bindE (nc_copyL nex b hj) (fun _ _ _ e => copyL_noA e) fun nex' h => nc_copyAll rest nex' h

theorem kur_copyAll {D : Comp.Gen Map → Nat → Nat} (St : KUSteps S Map D) : ∀ (bys : List (Lazy S)) (nex : NextL S),
    kurT (Map := Map) id (fun _ => True) (fun g => LG nex.goal g ∧ ∀ b ∈ bys, LL b g) (sarR nex.laz ++ bys.flatMap sarR)
      (copyAll nex bys) (fun x g => LG x.goal g) (fun x => sarR x.laz) D
  | [], nex => by
    unfold copyAll; exact kur_pure (fun g h => h.1) (fun y => by simp)
  | b :: rest, nex => by
    unfold copyAll
    refine kur_bind (kur_conseq (kur_frame ((kuBinI_true (Jx := fun _ => True)).copyK kuLift_id St nex b trivial [] () []) (rest.flatMap sarR)
      (F := fun g => ∀ b ∈ rest, LL b g) (fun g g' k h b hb => kur_ll_up _ _ k (h b hb)))
      (fun g h => ⟨⟨h.1, h.2 b (List.mem_cons_self ..)⟩, fun b' hb' => h.2 b' (List.mem_cons_of_mem _ hb')⟩)
      (fun _ _ h => h) (fun y => by simp only [List.flatMap_cons, List.count_append]; omega)
      (fun _ _ => Nat.le_refl _)) fun nex' => ?_
    exact kur_copyAll St rest nex'

/-- **The case `%6` for a goal `%next`** (`sixNextLCS`, by its fuel): `+leap` and `+copy`, or the
goal's tree through `+kerf`, or `+fork` and `+sect`, or `+fork-sure` and `+sect`. -/
theorem kurs_sixNext {Γ : Type} {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} (Fm : DFam Df) {K : Nat → Bool}
    (Dx : DAx (Map := Map) (Df K)) (St : KUSteps S Map (Df K)) (Ss : ∀ K, KUStepsS S Map (Df K))
    {IG : List (GEl S Γ) → GenSf Map → Prop} {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} {Tp : Option (Γ → Prop)} (Fg : GFam IG Fr Fl Tp) {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Hh : Bool} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Pm : Option (Γ → Γ)} {Fk : Bool} {Cs : Bool} {Oh : Option (Γ → List Nat → Γ)} {Dl : Option (Comp.Gen Map → Nat → Nat)} [OpBase Hh Op] [MsOk Ms] [DLo Dl Df] (Kg : KUStepsGS S Map IG Rq Ck Hr Rk Nw Hh Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Cs := Cs) (Oh := Oh) (Ms := Ms)) (cod : Bell → Option Bool)
    (snd : Nomm → NeedOrd → Bool) {rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)}
    (hp : ∀ F R γ Gs, KRT Dl Sm R Gs (addD (Df K) F) (kurRG (Map := Map) GenSf.g IG R γ Gs rp (addD (Df K) F) NoA (softX Rq)))
    (hq : ∀ K F R γ Gs, KRT Dl Sm R Gs (addD (Df K) F) (kurRG (Map := Map) GenSf.g IG R γ Gs rq (addD (Df K) F) NoA (softX Rq)))
    (hr : ∀ F R γ Gs, KRT Dl Sm R Gs (addD (Df K) F) (kurRG (Map := Map) GenSf.g IG R γ Gs rr (addD (Df K) F) NoA (softX Rq)))
    (hpa : RunJ NoA rp) (p q r : Nomm) :
    ∀ (fuel : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat), NoA th →
    ∀ (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), (hrun : Hr → SixRuns rq rr Rk := by intro h; exact h.elim) →
    (hT : TieD Dl Sm R Gs (Df K) := by exact trivial) →
    kurT GenSf.g (IG ((CGoalL.next laz th, R, γ) :: Gs)) (fun s => LL laz s.g) (sarR laz)
      (sixNextLCS cod snd rp rq rr p q r fuel laz th region)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz) (Df K) (softX Rq) (fun x => IG ((x.goal, R, γ) :: Gs))
  | 0, laz, th, region, _, R, γ, Gs, _, _ => by unfold sixNextLCS; exact kur_fail
  | fuel + 1, laz, th, region, hth, R, γ, Gs, hrun, hT => by
    unfold sixNextLCS
    split
    · exact kur_fail
    · rename_i rest bys hl
      obtain ⟨hc, hll⟩ := (Ss K).leap laz rest q r bys hl
      refine kur_bind (kur_preI (kur_conseq (kur_frameX (kur_postE (kurs_sixNext (Fm.addD (bys.flatMap sarR))
        (Dx.addD (bys.flatMap sarR)) (St.addD (bys.flatMap sarR)) (fun K => (Ss K).addD (bys.flatMap sarR)) Fg Kg cod snd
        (fun F R γ Gs => by rw [addD_append]; exact hp (bys.flatMap sarR ++ F) R γ Gs)
        (fun K F R γ Gs => by rw [addD_append]; exact hq K (bys.flatMap sarR ++ F) R γ Gs)
        (fun F R γ Gs => by rw [addD_append]; exact hr (bys.flatMap sarR ++ F) R γ Gs) hpa p q r
        fuel rest th region hth (bys ++ R) γ Gs hrun (hT.le fun g y => by rw [count_stackRegsR]; simp only [addD]; omega)) fun s x s' _ e => sixNextLCS_ends cod snd rp rq rr p q r fuel rest th region s x s' e)
        (bys.flatMap sarR) (fun _ => Nat.le_refl _) (F := fun s => ∀ b ∈ bys, LL b s.g)
        (fun s s' _ k h b hb => kur_ll_up _ _ k (h b hb))) (fun s h => hll _ h) (fun _ _ h => h)
        (fun y => hc y) (fun _ _ => Nat.le_refl _)) fun s _ i => Kg.leap laz rest q r bys th R γ Gs s hl i) fun nex => ?_
      exact kur_conseq (kur_preA fun hj => kur_addI ((kuStepsI_true (S := S)).lift kuLift_liftS (nc_copyAll bys nex hj) (kur_copyAll St bys nex))
          (keepI_ofNoD (Kg.copyAll nex bys R γ Gs hj)))
        (fun s h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
    · split
      · refine kurs_withSoft fun sf => kur_ite _ ?_ (kurs_sixNextFork Fm Dx St Ss Fg Kg cod hp hq hr hpa hrun p laz th region hth R γ Gs hT)
        refine kur_bind (kur_conseq (kur_addI (kurs_kerfS (kuStepsIS_true (Kg.sameS []).pot) Dx (P := fun s => LL laz s.g) ⟨laz, th⟩ hth)
          ((Kg.kerf ⟨laz, th⟩ R γ Gs hth).keep hT)) (fun _ h => h) (fun _ _ h => h) (fun _ => Nat.le_refl _)
          (fun _ _ => Nat.le_refl _)) fun x => ?_
        rcases x with ⟨out, pro⟩
        exact kur_conseq (kurs_sixNext Fm Dx St Ss Fg Kg cod snd hp hq hr hpa p q r fuel _ (jmp0 out) region rfl R γ Gs hrun hT)
          (fun _ _ => ll_ofSure _ _) (fun _ _ h => h) (fun y => by rw [sarR_ofSure]; simp [flattenNeed])
          (fun _ _ => Nat.le_refl _)
      · rename_i hne
        exact kurs_sixNextSimple Fm Dx St Ss Fg Kg cod hp hq hr hpa hrun p laz th region hth (by simpa using hne) R γ Gs hT

#check @kuLift_liftS
#check @kurs_walkLazyS
#check @ku_sureRequireLook
#check @kurs_crashNeedS
#check @kurs_softAsk
#check @KUStepsIS
#check @kurs_rb
#check @kurs_ku
#check @kurs_same
#check @kurs_withSoft
#check @kurs_medeLS
#check @kurs_collapseLazyAtomLS0
#check @kurs_kernS
#check @kurs_kerfS
#check @kurs_lazyShutS
#check @liftS_emit_last
#check @kurs_softBond
#check @kus_needOrdAllocRegs
#check @kurs_rbF
#check @kurs_kuF
#check @ll_fork1
#check @kur_pastFork
#check @kurs_finS
#check @kurs_sixNextFork
#check @kurs_sixNextSimple
#check @kur_copyAll
#check @kurs_sixNext
#check @KUStepsS.addD
#check @forkSure_frame
#check @forkSureO_tie
#check @KUStepsS
#check @NCRh.base
#check @ncrh_kc_iff
#check @acG
#check @acG_none
#check @ColJ
#check @colJ_none
#check @colJ_old
#check @ColForlAt
#check @ColIncAt
#check @MsCol
#check @incO
#check @sarR_noneEq
#check @collapseLazyAtomLS_none
#check @ohG
#check @OhOn
#check @OhOn.imp
#check @OhOn.intro
#check @OhOff
#check @RegFree
#check @regFree_nil
#check @okSel_hopFree
#check @kur_ohMake
#check @acG_some
#check @KUStepsG.incK
#check @KUStepsG.tailI
#check @KUStepsG.tailK
#check @KUStepsG.ohOffI
#check @ohGs_none
#print axioms kurs_sixNext
#print axioms KUStepsG.incK
#print axioms kurs_finS
#check @DlSel
#check @dlSel_of
#check @DlSel.app
#check @DlSel.imp
#check @DLo
#check @SqSel
#check @SqSel.imp
#check @SqSel.mk
#check @dLo_none
#check @dLo_addD
#check @DLo.at
#print axioms DlSel.app
#print axioms KUStepsGS.sectK
#check @AddOk
#check @OkAdd
#check @NCRh
#check @addOk_opsIn
#check @ncrh_opsK
#print axioms addOk_opsIn
#print axioms ncrh_opsK
#print axioms kurs_softBond
#print axioms kus_needOrdAllocRegs

#check @kur_rbP
#check @KUStepsS
#check @KUStepsI.lift
#check @kurs_rb
#check @kur_emit
#check @kur_pastFork
#print axioms KUStepsI.lift
#print axioms kurs_rb

#check @softAsk_g
#check @defsOf_imm
#check @defsOf_cel_imm
#check @defsOf_imm_cel
#check @kurs_addOps
#check @srl_blocks
#check @proxy_blocks
#check @DAx.srl
#check @DAx.src
#check @kurs_medeLoopS
#check @kurs_collapseGateS
#check @kur_collapseHead
#check @kurs_collapseRootS
#check @kurs_collapseLazyAtomLSD
#check @kur_kernNeed
#check @idM_blocks
#check @getCond_blocks
#check @oo_blocks
#print axioms kurs_collapseLazyAtomLSD
#print axioms kurs_kernS
#print axioms kurs_crashNeedS

#check @NoA
#check @NPJ
#check @NC
#check @NC.np
#check @NC.ofQM
#check @NC.emit'
#check @NCRh
#check @NCRh.ncr
#check @NCR.hh
#check @keepOps_blocks
#check @keepOps_bind
#check @keepOps_emit
#check @keepOps_emitB
#check @OpR
#check @OpsIn
#check @OpBase
#check @BlobOk.ops
#check @blobOk_base
#check @ncrh_re
#check @ncrh_doneBlocks
#print axioms ncrh_doneBlocks
#check @NC.emit0
#check @NC.bindE
#check @NC.bind'
#check @NC.ite'
#check @NC.re'
#check @NC.proxy'
#check @nc_sureRequireLook
#check @nc_kernLoop
#check @nc_splitL
#check @nc_intoL
#check @nc_copyL
#check @nc_pastL
#check @nc_lazyBound
#check @nc_simpleNextL
#check @nc_bombL
#check @copyL_noA
#check @nc_copyAll
#check @np_h0
#check @KUStepsI.bin
#check @KUStepsI.neutral
#check @goalJ_noA_iff
#check @runJ_noA
#check @RunJ.ends
#check @GoalJ.th
#check @goalJ_pick_iff
#check @noA_jmp0
#check @goalJ_done
#check @goalJ_jmp0
#check @goalJ_pick0
#check @nc_doneBlocks
#check @nc_pastIfL
#check @softBond_noA
#check @forkL_noA
#check @kur_bindE

-- track G1
#check @KUStepsG
#check @KUStepsGS
#check @KUForkI
#check @kuForkI_true
#check @kurs_finS
#check @kurs_sixNextSimple
#check @KUStepsG.keep
#check @kurs_sixNextFork
#print axioms kurs_sixNextFork
#check @pdG
#check @PdOn
#check @PdStart
#check @pdOn_of
#check @pdStart_self
#check @pdStart_mark
#check @PdStart.imp
#check @pdStart_const
#check @pdStart_or
#check @KUStepsGS.brnK
#print axioms KUStepsGS.brnK
#check @SixFork
#check @SixHist
#check @BrSel
#check @SixHist.split
#check @SixHist.drop
#check @SixHist.mapB
#check @SectB
#check @SectBD
#check @sectBD_of
#check @SectBD.sectB
#check @SectBD.map
#check @forlTestO
#check @forlTestO_bind3
#check @forlTestO_bind5
#check @ncr_re
#check @SixRuns
#check @liftS_getCond
#check @NewSur
#check @EpilHist.mono
#check @SmSel
#check @KUStepsGS.sectK
#check @KUStepsGS.lazyShutK
#check @MsAt
#check @MsOk
#check @msT
#check @MsAt.keepP
#check @MsAt.keep
#check @MsAt.of
#check @MsAt.keepG
#check @MsHist
#check @MsHist.mk
#check @MsHist.fst
#check @MsHist.ofT

end Raw
end SkaModel
end Formalization
