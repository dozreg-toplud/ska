import proofs.Sound.Workers.CleanRen
import proofs.Sound.Optimizer.OptStep
namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}
variable {σ : Type} {O O' : Oracle σ} {l : Masks} {F : Frame → Frame}
    {R : Trace → Trace → Prop} {lib : Lib} {gul : Noun} {st st' : σ}
    {m m' r : Map (Option Noun)} {t t' : Trace} {a : Tone} {s : List Nat}
open Path
variable {c c' : Straight Map} {D : LiveSets} {seen : List Nat} {g : Termin}
variable {G : Frame → Frame} {vs : List Noun} {p : Pole} {ops : List Pole} {f : Termin}

theorem extract_eq {a' : Tone} (h : Result (Mapped F) a a') : a' = onTone F a := by
  cases h with
  | zero | one => rfl
  | two h => exact congrArg Tone.two (Eq.symm h)

def mappedRun (F : Frame → Frame) (r : Option (Tone × σ)) :=
  r.map fun (a,s) => (onTone F a,s)

def Starts (c : Straight Map) : Prop := ∀ b, HoonMap.get c.blocks 0 = some b → b.par = []

theorem Projects.entry (H : Projects l F G) (scan : Scanned l c.blocks c'.blocks D seen)
    (plain : NoLti c.blocks) (po : PassOK c.blocks) (ac : Acyclic c.blocks)
    (par : Starts c) (ok : EntryOK lib (pull l F G O) c gul st vs t)
    (ha : Agr (· ∈ seen) (regsOf vs) m') :
    (∀ b, HoonMap.get c'.blocks 0 = some b → Clean lib O c' gul ⟨0,b,[],m',t.map F,st⟩) ∧
    ((HoonMap.get c'.blocks 0).bind fun b => execBlob lib O c' gul st m' (t.map F) b []) =
      mappedRun F (execEntry lib (pull l F G O) st c vs t gul) := by
  obtain ⟨b,g,s,hb,hf,hout,hd,hj⟩ := scan.block _ .zero
  have hpar := par b hb
  have safe : Safe lib (pull l F G O) c gul (chunk 0 (regsOf vs) st t b.body b.fin) := by
    have h : Safe lib (pull l F G O) c gul ⟨0,b,[],regsOf vs,t,st⟩ :=
      ⟨_,_,_,_,ok,b,hb,.refl _⟩
    exact h.pass (by simp [hpar];rfl)
  have sub := scan.entry
  rw [hd] at sub
  have hs : Agr (· ∈ liveIn l b g s) (regsOf vs) m' := fun i hi => ha i (sub hi)
  constructor
  · intro b' e
    rw [hout] at e
    cases e
    unfold edited
    rw [hpar,List.filter_nil]
    exact trim_block H scan plain po ac hb .zero hf hj safe hs
  · cases e : execEntry lib (pull l F G O) st c vs t gul with
    | some y =>
      obtain ⟨a,q⟩ := y
      obtain ⟨_,h,he⟩ := (H.sim O gul).entry scan plain e ha
      rw [h,extract_eq he]
      rfl
    | none =>
      rw [hout,Option.bind_some]
      unfold edited
      rw [hpar,List.filter_nil]
      unfold execEntry at e
      rw [hb,Option.bind_some] at e
      have eq : (Path.run lib (pull l F G O) c gul (chunk 0 (regsOf vs) st t b.body b.fin)) = none := by
        simpa [Path.run,chunk,← hpar] using e
      apply Option.eq_none_iff_forall_not_mem.mpr
      intro y hy
      have hh := back_block H scan plain po ac hb .zero hf hj safe hs
        (Option.isSome_iff_exists.mpr ⟨y,hy⟩)
      rw [eq] at hh
      cases hh

open Formalization.SkaModel.Raw.RawStGenCheck RunSpec

structure SafeWorker [MapKeys Map] (y : Straight Map) (ks : List Nat) : Prop where
  order : OrderOK y.blocks ks
  plain : NoLti y.blocks
  passes : PassOK y.blocks
  acyclic : Acyclic y.blocks
  starts : Starts y
  ok : ∀ {lib : Lib} {vs : List Noun}, vs.length = y.nargs → EntryAll lib y vs

variable {raw : Straight TM} {out : TM Blob} {libS : Lib} [LibAt libS]

def Agrees (l : Masks) (y z : Straight TM) (vs ws : List Noun) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (t : Trace) (gul : Noun),
    EntryOK libT O z gul st ws (t.map (projectFrame l)) ∧
    execEntry libT O st z ws (t.map (projectFrame l)) gul =
      mappedRun (projectFrame l) (execEntry libT (pull l (projectFrame l) wrap O) st y vs t gul)

theorem SafeWorker.unary (h : SafeWorker raw ks) (hv : vs.length = raw.nargs)
    (hw : walk l raw.blocks ks.reverse HoonMap.empty [] = some (out,seen)) :
    Agrees l raw {raw with blocks := out} vs vs := by
  intro σ O st t gul
  obtain ⟨_,scan⟩ := h.order.scan hw
  obtain ⟨hc,he⟩ := (project_ok l).entry (c' := {raw with blocks := out})
    (lib := libT) (O := O) (gul := gul) (st := st) (t := t) (m' := regsOf vs)
    scan h.plain h.passes h.acyclic h.starts (h.ok hv _ _ _ _ _) (fun _ _ => rfl)
  exact ⟨Clean.entry hc,he⟩

theorem SafeWorker.split (h : SafeWorker raw ks) (hv : vs.length = raw.nargs)
    (hw : walk l raw.blocks ks.reverse HoonMap.empty [] = some (out,seen))
    {cut : Cut} (hc : cutInput (observed seen) raw.need 0 = some cut)
    {subj : Noun} (hs : SkaModel.split raw.need subj = some vs) :
    Agrees l raw ⟨cut.need,cut.keys.length,mapVals (renBlob cut.rename) out⟩ vs
      (select (observed seen) 0 vs) := by
  intro σ O st t gul
  obtain ⟨_,scan⟩ := h.order.scan hw
  obtain ⟨m,ha,hr⟩ := Cut.selected hc hs
  obtain ⟨clean,e⟩ := (project_ok l).entry (c' := {raw with blocks := out})
    (lib := libT) (O := O) (gul := gul) (st := st) (t := t)
    scan h.plain h.passes h.acyclic h.starts (h.ok hv _ _ _ _ _) ha
  have sup := (supported_walk (by intro _ _ he; rw [HoonMap.get_empty] at he; cases he) hw).2
  have hb := Cut.ren_supported hc sup
  constructor
  · apply Clean.entry
    intro b he
    rw [hb] at he
    obtain ⟨b₀,hb₀,rfl⟩ := Option.map_eq_some_iff.mp he
    exact (clean _ hb₀).ren (Cut.extend_inj hc) hb hr
  · change execAt O {raw with blocks := out} gul st m (t.map (projectFrame l)) (jmp0 0) = _ at e
    rw [execAt_runFrom] at e
    rw [execEntry_runFrom]
    exact (runFrom_ren (Cut.extend_inj hc) O out _ gul hb st _ _ _ (jmp0 0) hr).symm.trans e

theorem Agrees.switch {z : Straight TM} {ws : List Noun} {fuel : Nat}
    (h : Agrees l raw z vs ws) (ha : Acyclic z.blocks) (hs : switchChains fuel z.blocks = some out) :
    Agrees l raw (withBlocks z out) vs ws := by
  intro σ O st t gul
  obtain ⟨ok,he⟩ := h O st t gul
  obtain ⟨e,hk⟩ := (switch_preserves ha hs).2.2.2 _ _ _ _ _ _ _ ok
  exact ⟨hk,e.trans he⟩

end Formalization.SkaModel.Worker
