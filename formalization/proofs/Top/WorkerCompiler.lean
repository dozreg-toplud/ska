import proofs.Top.WorkerState

/-!
# From compilation of one known bell to all histories of the pill

The compiler answers a request at a bell in the code table. The nary
layout is a function of the code and jet environment. A scan extending
that environment must preserve existing layouts. A worker step writes
only the cache, so it cannot change the layout of any bell.

As in the fuelled model, the semantic function selects a derivation if
one exists. Each derivation must be witnessed by the candidate's Nock
gates, for every value of the pending registrations. Existence is
required for both modes at every bell with code.
-/
namespace Formalization.Top.Worker
open Nock SkaModel SkaModel.Comp SkaModel.Ana SkaModel.Bake SkaModel.Frame
open SkaModel.PokeM SkaModel.Total SkaModel.Top SkaModel.Raw.RawStGenCheck
open SkaModel.Glue Link Link.Gate Link.PokeCore Compiler

set_option autoImplicit false

abbrev Environment := JX FinMap Total.Regs
structure Layout where
  /-- Retain required cells with zero operands in the logical layout. -/
  split : LongB FinMap → Environment → Bell → NeedOrd
  valid : LongB FinMap → Environment → CacheX → Prop

namespace Layout

variable (D : Layout)

def Inv (s : SX) : Prop := Analysis s ∧ D.valid s.long s.jets s.cache

def shape (s : SX) (b : Bell) (m : Bool) : NeedOrd :=
  if m then .this else D.split s.long s.jets b

noncomputable def needs (s : SX) : Needs :=
  fun b m => (Treap.get s.long.code b).map fun _ => D.shape s b m

structure Answer (pend : Noun) (s : SX) (b : Bell) (m : Bool) (x : Straight TM) (c : CacheX) : Prop where
  gate : Workers.Step s pend b m (x,{s with cache := c})
  cache : D.valid s.long s.jets c
  unary : m = true → x.nargs = 1 ∧ x.need = .this
  calls : StraightDire (Known s) x
  semantics : BellContractAt libP (D.needs s) b m {x with need := D.shape s b m}

/-- The only change across a registration with a new ring table is the
loss of all compiled bodies and summaries. SCCs depend only on code. -/
structure Correct : Prop where
  empty : D.valid (emptyN () : SX).long (emptyN () : SX).jets (emptyN () : SX).cache
  drop : ∀ s : SX, D.Inv s → ∀ j, D.valid s.long j (dropCache s.cache)
  extend : ∀ s t : SX, D.Inv s → Analysis t → GrowS s.long s.jets t.long t.jets →
    D.valid t.long t.jets s.cache ∧ ∀ b, Known s b → D.split t.long t.jets b = D.split s.long s.jets b
  compile : ∀ s, D.Inv s → ∀ b, Known s b → ∀ m pend, ∃ x c, D.Answer pend s b m x c

def Result (pend : Noun) (s : SX) (b : Bell) (m : Bool) (p : Straight TM × SX) : Prop :=
  Known s b ∧ ∃ c, p.2 = {s with cache := c} ∧ D.Answer pend s b m p.1 c

noncomputable def step (pend : Noun) : Compile := fun new s b m =>
  open Classical in
  if h : ∃ p, D.Result (registered pend new) s b m p then some h.choose else none

noncomputable abbrev run (pend : Noun) := poke (D.step pend)

variable {D} {pend : Noun} {new : Option Noun} {s t : SX} {b : Bell} {m : Bool} {p : Prod TM}

theorem result {q} (e : D.step pend new s b m = some q) : D.Result (registered pend new) s b m q := by
  unfold step at e
  split at e
  · next h => cases e; exact h.choose_spec
  · cases e

theorem Correct.total (h : D.Correct) (hi : D.Inv s) (hb : Known s b) (m : Bool) (pend : Noun) (new : Option Noun) :
    ∃ p, D.step pend new s b m = some p := by
  obtain ⟨x,c,hx⟩ := h.compile s hi b hb m (registered pend new)
  have hq : ∃ p, D.Result (registered pend new) s b m p := ⟨(x,{s with cache := c}),hb,c,rfl,hx⟩
  unfold step
  rw [dite_eq_left hq]
  exact ⟨_,rfl⟩

theorem linked (hi : D.Inv s) : Linked (D.step pend) s pend where
  bake := ⟨_,hi.1.bake⟩
  tidy := hi.1.tidy
  dire := by
    rintro b m ⟨x,t⟩ e
    obtain ⟨hb,c,ht,hx⟩ := result e
    change t = _ at ht
    subst t
    exact ⟨hi.1.accept hb m,hx.gate⟩
  full := by
    rintro sub a b q _ _ ⟨x,t⟩ e
    obtain ⟨_,c,ht,hx⟩ := result e
    change t = _ at ht
    subst t
    exact hx.gate

theorem Correct.need (h : D.Correct) (hi : D.Inv s) : needOf (view D.shape (D.step pend)) s = D.needs s := by
  funext b m
  unfold needOf needs
  simp only [view]
  rw [poke]
  cases hg : Treap.get s.long.code b with
  | none =>
    cases he : D.step pend none s b m with
    | none => rfl
    | some x =>
      obtain ⟨e,he⟩ := (result he).1
      rw [hg] at he
      cases he
  | some e =>
    obtain ⟨q,he⟩ := h.total hi ⟨e,hg⟩ m pend none
    rw [he]
    rfl

theorem Correct.fast (h : D.Correct) {reset : Bool} {q : Noun}
    (hi : D.Inv s) (hp : D.run pend s (.fast reset q) = some (p,t)) : D.Inv t := by
  rw [run,poke] at hp
  obtain ⟨⟨j,c⟩,hj,e⟩ := Option.map_eq_some_iff.mp hp
  cases e
  obtain ⟨ha,hh⟩ := hi.1.fast hj
  refine ⟨ha,?_⟩
  rcases hh with ⟨rfl,hc⟩ | rfl
  · exact (h.extend _ _ hi ha ⟨fun _ _ e => e,fun b _ _ => congrArg (fun x => Treap.get x b) hc⟩).1
  · exact h.drop s hi j

theorem Correct.scan (h : D.Correct) {sub f : Noun} {r : ScanResult} (hi : D.Inv s)
    (hs : AP.skaPoke sub f s.long s.jets s.hot = some r) :
    D.Inv (scanned s r) ∧ D.needs s ≤ D.needs (scanned s r) := by
  have a := hi.1.scan hs
  obtain ⟨hc,hl⟩ := h.extend s _ hi a.valid a.grow
  refine ⟨⟨a.valid,hc⟩,?_⟩
  intro b m nd he
  obtain ⟨e,hb,rfl⟩ := Option.map_eq_some_iff.mp he
  have hg : Treap.get (scanned s r).long.code b = some e := a.grow.code b e hb
  rw [needs,hg,Option.map_some,shape,shape,hl b ⟨e,hb⟩]

theorem Correct.halts (h : D.Correct) : FullAnswers (D.run pend) D.Inv := by
  intro s u a b hi
  obtain ⟨r,hr⟩ := hi.1.total u a b
  obtain ⟨x,hx⟩ := h.total (h.scan hi hr).1 (hi.1.scan hr).root true pend (some r.2.2.2)
  unfold run
  rw [poke,hr,Option.bind_some]
  exact ⟨_,congrArg (Option.map _) hx⟩

/-- The code returned by either issuing path is checked in the state
that path leaves behind. -/
structure Issued (D : Layout) (s t : SX) (b : Bell) (m : Bool) (x : Straight TM) : Prop where
  after : D.Inv t
  old : ∀ a, Known s a → Known t a
  stable : D.needs s ≤ D.needs t
  arity : m = true → x.nargs = 1 ∧ x.need = .this
  calls : StraightDire (Known t) x
  spec : BellContractAt libP (D.needs t) b m {x with need := D.shape s b m}

theorem Answer.issued {x : Straight TM} {c : CacheX}
    (h : D.Answer pend s b m x c) (hi : D.Inv s) :
    Issued D s {s with cache := c} b m x :=
  ⟨⟨hi.1.cache c,h.cache⟩,fun _ ha => ha,Needs.le_refl _,
   h.unary,h.calls,h.semantics⟩

theorem dire (hi : D.Inv s) (hp : D.run pend s (.dire b m) = some (p,t)) :
    ∃ x, p = .ir b x (A 0) ∧ Issued D s t b m x := by
  rw [run,poke] at hp
  obtain ⟨⟨x,t'⟩,hr,he⟩ := Option.map_eq_some_iff.mp hp
  cases he
  obtain ⟨_,c,ht,hx⟩ := result hr
  change t' = _ at ht
  subst t'
  exact ⟨x,rfl,hx.issued hi⟩

theorem Correct.full (h : D.Correct) {sub f : Noun}
    (hi : D.Inv s) (hp : D.run pend s (.full sub f) = some (p,t)) :
    ∃ b x new, p = .ir b x new ∧ Issued D s t b true x ∧ b.fol = f ∧ SkaModel.Fits b.less sub := by
  rw [run,poke] at hp
  obtain ⟨r,hs,hp'⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨⟨x,t'⟩,hr,he⟩ := Option.map_eq_some_iff.mp hp'
  cases he
  have a := hi.1.scan hs
  obtain ⟨hi',hl⟩ := h.scan hi hs
  obtain ⟨_,c,ht,hx⟩ := result hr
  change t' = _ at ht
  subst t'
  have y := hx.issued hi'
  refine ⟨r.1,x,_,rfl,⟨y.after,?_,hl,y.arity,y.calls,y.spec⟩,a.fol,a.fits⟩
  rintro k ⟨e,hk⟩
  exact ⟨e,a.grow.code k e hk⟩

theorem view_dire (hi : D.Inv s) (hp : view D.shape (D.step pend) s (.dire b m) = some (p,t)) :
    ∃ x, p = .ir b {x with need := D.shape s b m} (A 0) ∧ Issued D s t b m x := by
  rw [view] at hp
  obtain ⟨⟨p',t'⟩,hr,he⟩ := Option.map_eq_some_iff.mp hp
  cases he
  obtain ⟨x,rfl,hx⟩ := dire hi hr
  exact ⟨x,rfl,hx⟩

theorem Correct.sound (h : D.Correct) : Sound libP (view D.shape (D.step pend)) D.Inv where
  dire := by
    intro s b m p t hi hp
    obtain ⟨_,_,hy⟩ := view_dire hi hp
    rw [h.need hi,h.need hy.after]
    exact ⟨hy.after,hy.stable⟩
  full := by
    intro s sub f p t hi hp
    obtain ⟨_,_,_,_,hy,_⟩ := h.full hi hp
    rw [h.need hi,h.need hy.after]
    exact ⟨hy.after,hy.stable⟩
  dire_code := by
    intro s b m p t hi hp
    obtain ⟨x,he,hy⟩ := view_dire hi hp
    rw [h.need hy.after]
    exact ⟨b,_,_,he,hy.spec⟩
  full_code := by
    intro s sub f p t hi hp
    obtain ⟨b,x,new,he,hy,hf,hs⟩ := h.full hi hp
    rw [h.need hy.after,← hf]
    have e : {x with need := D.shape s b true} = x := by
      change {x with need := .this} = x
      rw [← (hy.arity rfl).2]
    have spec := hy.spec
    rw [e] at spec
    exact ⟨b,x,new,he,(hy.arity rfl).1,(hy.arity rfl).2,spec sub hs [sub] rfl⟩

theorem Correct.calls (h : D.Correct) : DireLaws (D.run pend) D.Inv Known where
  keep := ⟨fun _ _ _ _ _ hi hp => (dire hi hp).choose_spec.2.after,
    fun _ _ _ _ _ hi hp => (h.sound.full _ _ _ _ _ hi hp).1⟩
  fast := fun _ _ _ _ _ hi hp => h.fast hi hp
  answered := by
    intro s b m hi hb
    obtain ⟨q,hq⟩ := h.total hi hb m pend none
    rw [run,poke,hq,Option.map_some]
    exact ⟨_,rfl⟩
  good := by
    intro s ov b x new t hi ho hp
    rcases ho with ⟨a,m,rfl⟩ | ⟨sub,f,rfl⟩
    · obtain ⟨_,he,hy⟩ := dire hi hp
      cases he
      exact hy.calls
    · obtain ⟨_,_,_,he,hy,_⟩ := h.full hi hp
      cases he
      exact hy.calls
  kept := by
    intro s ov p t a hi ho hp
    rcases ho with ⟨b,m,rfl⟩ | ⟨sub,f,rfl⟩
    · obtain ⟨_,_,hy⟩ := dire hi hp
      exact hy.old a
    · obtain ⟨_,_,_,_,hy,_⟩ := h.full hi hp
      exact hy.old a

theorem Correct.ska (h : D.Correct) : Ska.Full :=
  full_of_workers (I := D.Inv) (P := Known) D.step D.shape ⟨initial,h.empty⟩ (fun _ hi => hi.1.ok)
    (fun _ _ hi => linked hi) (fun _ => h.calls) (fun _ => h.sound) (fun _ => h.halts)
    (fun _ hi _ _ => (h.need hi).trans (h.need hi).symm)

end Layout
end Formalization.Top.Worker
