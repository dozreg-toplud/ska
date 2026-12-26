import proofs.Sound.Analysis.AnaFuel

/-!
# The analysis along a map of the registrations

The analysis model threads the registrations `regs.st` of a type `R` and reads them in one place, the `=?  gen` of
a `%fast` hint (`fastHint`), where it calls its parameter `Env.registerFast`.  So a run of the analysis can be moved
along any map `φ : R → R'` of the registrations: if `env'.registerFast h f (φ r)` returns `(miss, φ r')` wherever
`env.registerFast h f r` returns `(miss, r')` (`EnvMap`), then wherever an arm of the analysis returns at `env`, it
returns at `env'` from the mapped state, the same value with `φ` on its registrations (`skaPoke_map`).

WHY THE NOCK SIDE OF THE ANALYSIS STAYS ON FIVE NOUNS.  The hand links of `fol-loop` (`proofs/Link/Analysis`) are
equations at an environment whose `registerFast` IS the run of the pill's gate `+register-fast`, read back into `R`
(`RegisterFastIs`), so `R` must hold every value that the gate can return on the noun of an `R`.  Five nouns do
(`Regs5`, `registerFastQ`, `proofs/Link/Analysis/RegisterFastRegs.lean`); the typed `Total.Regs` does not: the gate
may return where the typed function gives nothing, for example at `+huge:so` on a sock that is not tidy, and the
generated links of the gate are one way (where the model returns).  So the model of the poke runs the analysis on
the typed registrations, the Nock is linked at their five nouns, and this file carries the run from the first to
the second (`φ = Regs5.of`).  No model of `+register-fast` on nouns is involved: `registerFastQ` is the gate of the
pill.

At `φ = id` this is the statement that the analysis is monotone in `+register-fast`: whatever it returns at
`env`, it returns at an `env'` whose `+register-fast` returns wherever that of `env` does.
-/

set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R R' : Type}

/-! ## Options -/

/-- Whatever `x` returns, `y` returns its image under `f`. -/
def OMap {α β : Type} (f : α → β) (x : Option α) (y : Option β) : Prop := ∀ a, x = some a → y = some (f a)

section OMap

variable {α α' β β' : Type}

theorem OMap.of_eq {f : α → β} {x : Option α} {y : Option β} (h : y = x.map f) : OMap f x y :=
  fun a ha => by rw [h, ha]; rfl

theorem OMap.pure {f : α → β} {a : α} {b : β} (h : b = f a) : OMap f (some a) (some b) :=
  fun _ ha => by cases ha; rw [h]

theorem OMap.none {f : α → β} {y : Option β} : OMap f Option.none y := fun _ h => by cases h

theorem OMap.bind {f : α → α'} {g : β → β'} {x : Option α} {y : Option α'} {k : α → Option β}
    {k' : α' → Option β'} (hx : OMap f x y) (hk : ∀ a, OMap g (k a) (k' (f a))) :
    OMap g (x.bind k) (y.bind k') := by
  intro b h
  obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.1 h
  rw [hx a ha]
  exact hk a b hb

theorem OMap.bind1 {g : β → β'} {x : Option α} {k : α → Option β} {k' : α → Option β'}
    (hk : ∀ a, OMap g (k a) (k' a)) : OMap g (x.bind k) (x.bind k') := by
  intro b h
  obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.1 h
  rw [ha]
  exact hk a b hb

theorem OMap.map {f : α → α'} {g : β → β'} {x : Option α} {y : Option α'} {k : α → β} {k' : α' → β'}
    (hx : OMap f x y) (hk : ∀ a, k' (f a) = g (k a)) : OMap g (x.map k) (y.map k') := by
  intro b h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [hx a ha, Option.map_some, hk]

theorem OMap.map1 {g : β → β'} {x : Option α} {k : α → β} {k' : α → β'} (hk : ∀ a, k' a = g (k a)) :
    OMap g (x.map k) (x.map k') := by
  intro b h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [ha, Option.map_some, hk]

theorem OMap.ite {f : α → β} {c c' : Prop} [Decidable c] [Decidable c'] (h : c ↔ c') {a b : Option α}
    {a' b' : Option β} (ha : OMap f a a') (hb : OMap f b b') :
    OMap f (if c then a else b) (if c' then a' else b') := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left (h.1 hc)]; exact ha
  · rw [ite_eq_right hc, ite_eq_right (fun x => hc (h.2 x))]; exact hb

end OMap

/-! ## The states along `φ` -/

/-- The state with `φ` on its registrations. -/
def SkaState.mapR (φ : R → R') (st : SkaState M R) : SkaState M R' :=
  ⟨st.g, st.done, st.order, st.stk, st.next, st.moved, st.tick, st.ticks, φ st.regs, st.stats⟩

/-- `gen` with `φ` on its registrations. -/
def GenS.mapR (φ : R → R') (g : GenS M R) : GenS M R' :=
  ⟨g.want, g.indi, g.seek, g.callees, g.area, g.low, g.back, g.st.mapR φ⟩

section Proj

omit [Treap M]

variable (φ : R → R') (st : SkaState M R) (g : GenS M R)

@[simp] theorem SkaState.mapR_g : (st.mapR φ).g = st.g := rfl
@[simp] theorem SkaState.mapR_done : (st.mapR φ).done = st.done := rfl
@[simp] theorem SkaState.mapR_order : (st.mapR φ).order = st.order := rfl
@[simp] theorem SkaState.mapR_stk : (st.mapR φ).stk = st.stk := rfl
@[simp] theorem SkaState.mapR_next : (st.mapR φ).next = st.next := rfl
@[simp] theorem SkaState.mapR_moved : (st.mapR φ).moved = st.moved := rfl
@[simp] theorem SkaState.mapR_tick : (st.mapR φ).tick = st.tick := rfl
@[simp] theorem SkaState.mapR_ticks : (st.mapR φ).ticks = st.ticks := rfl
@[simp] theorem SkaState.mapR_regs : (st.mapR φ).regs = φ st.regs := rfl
@[simp] theorem SkaState.mapR_stats : (st.mapR φ).stats = st.stats := rfl
@[simp] theorem GenS.mapR_want : (g.mapR φ).want = g.want := rfl
@[simp] theorem GenS.mapR_indi : (g.mapR φ).indi = g.indi := rfl
@[simp] theorem GenS.mapR_seek : (g.mapR φ).seek = g.seek := rfl
@[simp] theorem GenS.mapR_callees : (g.mapR φ).callees = g.callees := rfl
@[simp] theorem GenS.mapR_area : (g.mapR φ).area = g.area := rfl
@[simp] theorem GenS.mapR_low : (g.mapR φ).low = g.low := rfl
@[simp] theorem GenS.mapR_back : (g.mapR φ).back = g.back := rfl
@[simp] theorem GenS.mapR_st : (g.mapR φ).st = g.st.mapR φ := rfl
@[simp] theorem GenS.mapR_gen : (g.mapR φ).gen = g.gen := rfl

end Proj

/-- `env'` follows `env` along `φ`: the same `+he-sock`, `+soft-spot` and threshold, and its `+register-fast`
returns the image of whatever that of `env` returns. -/
structure EnvMap (φ : R → R') (env : Env R) (env' : Env R') : Prop where
  he : env'.he = env.he
  softSpot : env'.softSpot = env.softSpot
  threshold : env'.threshold = env.threshold
  registerFast : ∀ h f r, OMap (fun p => (p.1, φ p.2)) (env.registerFast h f r) (env'.registerFast h f (φ r))

/-- `go'` follows `go` along `φ`. -/
def GoMap (φ : R → R') (go : FolGoS M R) (go' : FolGoS M R') : Prop :=
  ∀ fol sub seat mk bc df gen,
    OMap (fun p => (p.1, p.2.mapR φ)) (go fol sub seat mk bc df gen) (go' fol sub seat mk bc df (gen.mapR φ))

def ResMap (φ : R → R') (res : ResGo M R) (res' : ResGo M R') : Prop :=
  ∀ i gen, OMap (fun p => (p.1, p.2.mapR φ)) (res i gen) (res' i (gen.mapR φ))

def AnaMap (φ : R → R') (an : AnaGo M R) (an' : AnaGo M R') : Prop :=
  ∀ i st, OMap (fun p => (p.1, p.2.mapR φ)) (an i st) (an' i (st.mapR φ))

def RunMap (φ : R → R') (run : RunGo M R) (run' : RunGo M R') : Prop :=
  ∀ i index st, OMap (fun p => (p.1, p.2.mapR φ)) (run i index st) (run' i index (st.mapR φ))

def PassMap (φ : R → R') (pl : PassGo M R) (pl' : PassGo M R') : Prop :=
  ∀ id index pass st, OMap (fun p => (p.1, p.2.mapR φ)) (pl id index pass st) (pl' id index pass (st.mapR φ))

def MemMap (φ : R → R') (ml : MemGo M R) (ml' : MemGo M R') : Prop :=
  ∀ index pass ms st, OMap (fun p => (p.1, p.2.mapR φ)) (ml index pass ms st) (ml' index pass ms (st.mapR φ))

/-! ## The steps of `fol-loop` -/

section Steps

variable {φ : R → R'}

theorem callStep_map {res : ResGo M R} {res' : ResGo M R'} {go : FolGoS M R} {go' : FolGoS M R'}
    (hres : ResMap φ res res') (hgo : GoMap φ go go') (seat mk : Option Noun) (bc df : Bool) (s f : FolOut)
    (gen : GenS M R) :
    OMap (fun p => (p.1, p.2.mapR φ)) (callStep res go seat mk bc df s f gen)
      (callStep res' go' seat mk bc df s f (gen.mapR φ)) := by
  unfold callStep
  split
  · exact OMap.pure rfl
  · split
    · split
      · exact OMap.bind (hgo _ _ _ _ _ _ _) fun i => OMap.pure rfl
      · refine OMap.bind (hres _ _) fun r => ?_
        dsimp only
        split
        · exact OMap.none
        · exact OMap.pure rfl
    · exact OMap.pure rfl

omit [Treap M] in
theorem meanArm_map {go : FolGoS M R} {go' : FolGoS M R'} (hgo : GoMap φ go go') (tag : Nat) (h : FolOut)
    (seat mk : Option Noun) (bc : Bool) (gen : GenS M R) :
    OMap (fun p => (p.1, p.2.mapR φ)) (meanArm go tag h seat mk bc gen)
      (meanArm go' tag h seat mk bc (gen.mapR φ)) := by
  unfold meanArm
  split
  · exact OMap.pure rfl
  · refine OMap.bind1 fun bat => ?_
    split
    · refine OMap.bind (hgo _ _ _ _ _ _ _) fun cg => ?_
      dsimp only
      split
      · exact OMap.pure rfl
      · exact OMap.none
    · exact OMap.pure rfl

omit [Treap M] in
theorem spotHint_map {env : Env R} {env' : Env R'} (he : EnvMap φ env env') (tag : Nat) (h1 h2 : Noun)
    (seat : Option Noun) (gen : GenS M R) :
    spotHint env' tag h1 h2 seat (gen.mapR φ)
      = ((spotHint env tag h1 h2 seat gen).1, (spotHint env tag h1 h2 seat gen).2.mapR φ) := by
  unfold spotHint
  rw [he.softSpot]
  by_cases hc : tag = Tag.spot ∧ h1 = A 1
  · simp only [ite_eq_left hc]
    cases env.softSpot h2 with
    | none => rfl
    | some pot =>
      dsimp only
      by_cases ha : gen.area = none
      · rw [ite_eq_left (show (gen.mapR φ).area = none from ha), ite_eq_left ha]; rfl
      · rw [ite_eq_right (show ¬ (gen.mapR φ).area = none from ha), ite_eq_right ha]
  · simp only [ite_eq_right hc]

omit [Treap M] in
theorem fastHint_map {env : Env R} {env' : Env R'} (he : EnvMap φ env env') (tag : Nat) (h f : FolOut)
    (gen : GenS M R) :
    OMap (GenS.mapR φ) (fastHint env tag h f gen) (fastHint env' tag h f (gen.mapR φ)) := by
  unfold fastHint
  split
  · refine OMap.map (he.registerFast _ _ _) fun r => ?_
    dsimp only
    split <;> rfl
  · exact OMap.pure rfl

/-- One level of `fol-loop` along `φ`. -/
theorem folStep_map {env : Env R} {env' : Env R'} (he : EnvMap φ env env') {res : ResGo M R}
    {res' : ResGo M R'} {go : FolGoS M R} {go' : FolGoS M R'} (hres : ResMap φ res res') (hgo : GoMap φ go go')
    (fol : Noun) (sub : Anno) (seat mk : Option Noun) (bc df : Bool) (gen : GenS M R) :
    OMap (fun p => (p.1, p.2.mapR φ)) (folStep env res go fol sub seat mk bc df gen)
      (folStep env' res' go' fol sub seat mk bc df (gen.mapR φ)) := by
  unfold folStep
  simp only [spotHint_map he]
  split <;> (try dsimp only) <;>
    repeat (first
      | exact OMap.pure rfl
      | exact hgo _ _ _ _ _ _ _
      | exact callStep_map hres hgo _ _ _ _ _ _ _
      | exact OMap.map1 fun _ => rfl
      | (refine OMap.bind (hgo _ _ _ _ _ _ _) fun _ => ?_; try dsimp only)
      | (refine OMap.bind (meanArm_map hgo _ _ _ _ _ _) fun _ => ?_; try dsimp only)
      | (refine OMap.bind (fastHint_map he _ _ _ _) fun _ => ?_; try dsimp only)
      | split)

/-- One turn of the `resolve` loop along `φ`. -/
theorem resolveStep_map {env : Env R} {env' : Env R'} (he : EnvMap φ env env') {rs : ResGo M R}
    {rs' : ResGo M R'} {an : AnaGo M R} {an' : AnaGo M R'} (hr : ResMap φ rs rs') (ha : AnaMap φ an an')
    (orig idT : Ident) (gen : GenS M R) :
    OMap (fun p => (p.1, p.2.mapR φ)) (resolveStep env rs an orig idT gen)
      (resolveStep env' rs' an' orig idT (gen.mapR φ)) := by
  unfold resolveStep
  simp only [GenS.mapR_st, SkaState.mapR_g, SkaState.mapR_order, SkaState.mapR_done, SkaState.mapR_stk, he.he,
    he.threshold, GenS.mapR_low]
  split
  · split <;> exact OMap.pure rfl
  · split
    · exact OMap.none
    · exact OMap.pure rfl
    · split
      · exact OMap.none
      · exact hr _ _
      · exact OMap.map1 fun _ => rfl
      · exact OMap.map (ha _ _) fun _ => rfl

/-! ## `+run`, the member loop, the pass loop, `+analyze` -/

theorem runEnd_map (id : Ident) (data : FDatum M) (out : FolOut) (gen : GenS M R) :
    runEnd id data out (gen.mapR φ) = (runEnd id data out gen).map fun p => (p.1, p.2.mapR φ) := by
  unfold runEnd
  simp only [GenS.mapR_st, SkaState.mapR_moved, GenS.mapR_gen, Option.map_map, GenS.mapR_callees, GenS.mapR_area,
    GenS.mapR_low, GenS.mapR_back]
  congr 1
  funext rd
  by_cases c : rd.2.1 = true
  · simp only [Function.comp, ite_eq_left c]; rfl
  · simp only [Function.comp, ite_eq_right c]; rfl

theorem runStep_map {fol : FolGoS M R} {fol' : FolGoS M R'} (hf : GoMap φ fol fol') (id : Ident) (index : Nat)
    (st : SkaState M R) :
    OMap (fun p => (p.1, p.2.mapR φ)) (runStep fol id index st) (runStep fol' id index (st.mapR φ)) := by
  unfold runStep
  refine OMap.bind (hf _ _ _ _ _ _ _) fun r => ?_
  exact OMap.of_eq (runEnd_map _ _ _ _)

theorem sweepLoop_map (st : SkaState M R) (was : M Ident Unit) :
    ∀ (n : Nat) (seen : M Ident Unit) (l : List (Ident × List Ident)) (out : List Ident),
      sweepLoop (st.mapR φ) was n seen l out = sweepLoop st was n seen l out
  | 0, _, _, _ => by simp [sweepLoop]
  | n + 1, seen, [], out => by simp [sweepLoop]
  | n + 1, seen, (i, []) :: rest, out => by simp only [sweepLoop]; exact sweepLoop_map st was n _ _ _
  | n + 1, seen, (i, k :: ks) :: rest, out => by
    simp only [sweepLoop]
    split
    · exact sweepLoop_map st was n _ _ _
    · exact sweepLoop_map st was n _ _ _

theorem liveLoop_map (st : SkaState M R) (members : M Ident Unit) :
    ∀ (n : Nat) (q : List Ident) (live : M Ident Unit),
      liveLoop (st.mapR φ) members n q live = liveLoop st members n q live
  | 0, _, _ => by simp [liveLoop]
  | n + 1, [], live => by simp [liveLoop]
  | n + 1, i :: q, live => by
    simp only [liveLoop]
    split
    · exact liveLoop_map st members n _ _
    · exact liveLoop_map st members n _ _

theorem sweep_map (n : Nat) (id : Ident) (was : M Ident Unit) (st : SkaState M R) :
    sweep n id was (st.mapR φ) = sweep n id was st := sweepLoop_map st was n _ _ _

omit [Treap M] in
theorem foldl_mapR {μ : Type} (f : SkaState M R → μ → SkaState M R) (f' : SkaState M R' → μ → SkaState M R')
    (h : ∀ st i, f' (st.mapR φ) i = (f st i).mapR φ) (l : List μ) :
    ∀ (st : SkaState M R) (st' : SkaState M R'), st' = st.mapR φ → l.foldl f' st' = (l.foldl f st).mapR φ := by
  induction l with
  | nil => intro st st' e; exact e
  | cons i l ih => intro st st' e; subst e; exact ih _ _ (h st i)

theorem cull_map (n : Nat) (id : Ident) (st : SkaState M R) :
    cull n id (st.mapR φ) = (cull n id st).map (SkaState.mapR φ) := by
  unfold cull
  simp only [SkaState.mapR_stk, liveLoop_map]
  cases above id st.stk with
  | none => rfl
  | some ab =>
    simp only [Option.bind_some]
    cases liveLoop st (Treap.silt ab) n [id] Treap.empty with
    | none => rfl
    | some live =>
      simp only [Option.map_some]
      congr 1
      split
      · rfl
      · exact foldl_mapR (fun (st : SkaState M R) (i : Ident × Unit) =>
          { st with order := Treap.del st.order i.1, ticks := Treap.del st.ticks i.1, g := Treap.del st.g i.1 })
          (fun (st : SkaState M R') (i : Ident × Unit) =>
          { st with order := Treap.del st.order i.1, ticks := Treap.del st.ticks i.1, g := Treap.del st.g i.1 })
          (fun _ _ => rfl) _ _ _ rfl

theorem popGo_map (id : Ident) : ∀ (l : List Ident) (st : SkaState M R),
    popGo id l (st.mapR φ) = (popGo id l st).map (SkaState.mapR φ)
  | [], _ => rfl
  | top :: rest, st => by
    simp only [popGo]
    by_cases ht : top = id
    · simp only [ite_eq_left ht]; rfl
    · simp only [ite_eq_right ht]
      exact popGo_map id rest
        (let st1 : SkaState M R :=
          { st with stk := rest, order := Treap.del st.order top, ticks := Treap.del st.ticks top }
         let d := gitG st1.g top
         let d := if d.prod = Sock.void then { d with prod := Sock.dunno } else d
         { st1 with g := Treap.put st1.g top d, done := putMi st1.done top d })

theorem pop_map (id : Ident) (st : SkaState M R) : pop id (st.mapR φ) = (pop id st).map (SkaState.mapR φ) :=
  popGo_map id _ st

theorem memberStep_map {run : RunGo M R} {run' : RunGo M R'} {ml : MemGo M R} {ml' : MemGo M R'}
    (hrun : RunMap φ run run') (hml : MemMap φ ml ml') (index pass : Nat) :
    ∀ (ms : List Ident) (st : SkaState M R),
      OMap (fun p => (p.1, p.2.mapR φ)) (memberStep run ml index pass ms st)
        (memberStep run' ml' index pass ms (st.mapR φ))
  | [], st => OMap.pure rfl
  | m :: ms, st => by
    simp only [memberStep]
    by_cases hd : dirty m st = false
    · rw [ite_eq_left hd, ite_eq_left (show dirty m (st.mapR φ) = false from hd)]
      exact hml _ _ _ _
    · rw [ite_eq_right hd, ite_eq_right (show ¬ dirty m (st.mapR φ) = false from hd)]
      by_cases hp : pass > 1
      · simp only [hp, ite_true]
        refine OMap.bind1 fun o => OMap.bind (hrun _ _ _) fun r => ?_
        dsimp only
        split
        · exact OMap.pure rfl
        · exact OMap.map (hml _ _ _ _) fun _ => rfl
      · simp only [hp, ite_false]
        refine OMap.bind1 fun o => OMap.bind (hrun _ _ _) fun r => ?_
        dsimp only
        split
        · exact OMap.pure rfl
        · exact OMap.map (hml _ _ _ _) fun _ => rfl

theorem passEnd_map (n : Nat) {pl : PassGo M R} {pl' : PassGo M R'} (hpl : PassMap φ pl pl') (id : Ident)
    (index pass : Nat) (st : SkaState M R) :
    OMap (fun p => (p.1, p.2.mapR φ)) (passEnd n pl id index pass st) (passEnd n pl' id index pass (st.mapR φ)) := by
  unfold passEnd
  simp only [SkaState.mapR_stk, sweep_map, SkaState.mapR_next]
  refine OMap.bind1 fun ab => OMap.bind1 fun ms => ?_
  have hd : (ms.any fun m => dirty m (st.mapR φ)) = ms.any fun m => dirty m st := rfl
  rw [hd]
  split
  · exact hpl _ _ _ _
  · rw [cull_map]
    refine OMap.bind (OMap.of_eq rfl) fun st' => ?_
    rw [pop_map]
    exact OMap.map (OMap.of_eq rfl) fun _ => rfl

theorem passStep_map (n : Nat) {ml : MemGo M R} {ml' : MemGo M R'} {pl : PassGo M R} {pl' : PassGo M R'}
    (hml : MemMap φ ml ml') (hpl : PassMap φ pl pl') (id : Ident) (index pass : Nat) (st : SkaState M R) :
    OMap (fun p => (p.1, p.2.mapR φ)) (passStep n ml pl id index pass st)
      (passStep n ml' pl' id index pass (st.mapR φ)) := by
  unfold passStep
  simp only [SkaState.mapR_stk, sweep_map]
  refine OMap.bind1 fun ab => OMap.bind1 fun members => ?_
  refine OMap.bind (hml _ _ _ _) fun r => ?_
  exact OMap.ite Iff.rfl (OMap.pure rfl) (OMap.ite Iff.rfl (passEnd_map n hpl _ _ _ _) (hpl _ _ _ _))

theorem cullPass_map (n : Nat) {pl : PassGo M R} {pl' : PassGo M R'} (hpl : PassMap φ pl pl') (id : Ident)
    (index : Nat) (st : SkaState M R) :
    OMap (fun p => (p.1, p.2.mapR φ)) (cullPass n pl id index st) (cullPass n pl' id index (st.mapR φ)) := by
  unfold cullPass
  rw [cull_map]
  exact OMap.bind (OMap.of_eq rfl) fun _ => hpl _ _ _ _

theorem analyzeStep_map (n : Nat) (memoF : Memo M) {run : RunGo M R} {run' : RunGo M R'} {pl : PassGo M R}
    {pl' : PassGo M R'} (hrun : RunMap φ run run') (hpl : PassMap φ pl pl') (id : Ident) (st : SkaState M R) :
    OMap (fun p => (p.1, p.2.mapR φ)) (analyzeStep n memoF run pl id st)
      (analyzeStep n memoF run' pl' id (st.mapR φ)) := by
  unfold analyzeStep
  split
  · exact OMap.none
  · exact OMap.pure rfl
  · refine OMap.bind (hrun _ _ _) fun r => ?_
    refine OMap.ite Iff.rfl (OMap.pure rfl) (OMap.ite Iff.rfl (cullPass_map n hpl _ _ _) ?_)
    refine OMap.bind1 fun ab => OMap.ite Iff.rfl (cullPass_map n hpl _ _ _) ?_
    exact OMap.map (OMap.of_eq (pop_map _ _)) fun _ => rfl

end Steps

/-! ## The recursion -/

section Rec

variable {φ : R → R'} {env : Env R} {env' : Env R'} (memoF : Memo M)

/-- The six arms at `env'` follow those at `env` along `φ`, at the fuel `n`. -/
structure MapStep (φ : R → R') (env : Env R) (env' : Env R') (memoF : Memo M) (n : Nat) : Prop where
  fol : GoMap φ (folLoop env memoF n) (folLoop env' memoF n)
  res : ∀ orig, ResMap φ (resolve env memoF n orig) (resolve env' memoF n orig)
  ana : AnaMap φ (analyze env memoF n) (analyze env' memoF n)
  run : RunMap φ (run env memoF n) (run env' memoF n)
  pass : PassMap φ (passLoop env memoF n) (passLoop env' memoF n)
  mem : MemMap φ (memberLoop env memoF n) (memberLoop env' memoF n)

/-- **The six arms of the analysis along a map of the registrations**, at every fuel. -/
theorem mapStep (he : EnvMap φ env env') : ∀ n, MapStep φ env env' memoF n
  | 0 => {
      fol := fun _ _ _ _ _ _ _ _ h => by simp [folLoop] at h
      res := fun _ _ _ _ h => by simp [resolve] at h
      ana := fun _ _ _ h => by simp [analyze] at h
      run := fun _ _ _ _ h => by simp [run] at h
      pass := fun _ _ _ _ _ h => by simp [passLoop] at h
      mem := fun _ _ _ _ _ h => by simp [memberLoop] at h }
  | n + 1 =>
    have ih := mapStep he n
    { fol := by
        intro fol sub seat mk bc df gen
        rw [folLoop_unfold env memoF n, folLoop_unfold env' memoF n]
        exact folStep_map he (fun i gen => OMap.bind1 fun s => ih.res i (s, i.2) gen) ih.fol _ _ _ _ _ _ _
      res := by
        intro orig i gen
        rw [resolve_unfold env memoF n, resolve_unfold env' memoF n]
        exact resolveStep_map he (ih.res orig) ih.ana _ _ _
      ana := by
        intro i st
        rw [analyze_unfold env memoF n, analyze_unfold env' memoF n]
        exact analyzeStep_map n memoF ih.run ih.pass _ _
      run := by
        intro i index st
        rw [run_unfold env memoF n, run_unfold env' memoF n]
        exact runStep_map ih.fol _ _ _
      pass := by
        intro id index pass st
        rw [passLoop_unfold env memoF n, passLoop_unfold env' memoF n]
        exact passStep_map n ih.mem ih.pass _ _ _ _
      mem := by
        intro index pass ms st
        rw [memberLoop_unfold env memoF n, memberLoop_unfold env' memoF n]
        exact memberStep_map ih.run ih.mem _ _ _ _ }

end Rec

/-! ## The poke -/

/-- `+ska-callgraph` along a map of the registrations. -/
theorem skaCallgraph_map {φ : R → R'} {env : Env R} {env' : Env R'} (he : EnvMap φ env env') (n : Nat)
    (root : Ident) (memoF : Memo M) (reg : R) :
    OMap (fun p => (p.1, φ p.2)) (skaCallgraph env n root memoF reg) (skaCallgraph env' n root memoF (φ reg)) := by
  unfold skaCallgraph
  exact OMap.map ((mapStep memoF he n).ana root (SkaState.init reg)) fun _ => rfl

/-- **The analysis part of `+ska-poke` along a map of the registrations**: wherever it returns at `env`, it returns
at `env'` from the mapped registrations, the same value with `φ` on its registrations. -/
theorem skaPoke_map {φ : R → R'} {env : Env R} {env' : Env R'} (he : EnvMap φ env env') (n : Nat)
    (root : Ident) (memo : Memo M) (reg : R) :
    OMap (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.1, φ p.2.2.2.2)) (skaPoke env n root memo reg)
      (skaPoke env' n root memo (φ reg)) := by
  unfold skaPoke
  refine OMap.bind (skaCallgraph_map he n root memo reg) fun gr => ?_
  dsimp only
  exact OMap.bind1 fun pruned => OMap.map1 fun _ => rfl

end Ana
end SkaModel
end Formalization
