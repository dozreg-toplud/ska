import lemmas.Ska.AnaInv

/-!
# The registrations of the analysis keep an invariant (track F, Gaps 16)

The analysis changes the registrations `regs` of its state in one place: the
`%fast` hint of `fol-loop` (`fastHint`, `+register-fast`).  So every arm
keeps a predicate `RG` of the registrations that every successful
`+register-fast` keeps (`FastKeep`): `allRG`, by induction on the fuel, one
step lemma per arm.  `KeepO P x`: every value of `x` is in `P`.
-/

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- Every value of `x` is in `P`. -/
def KeepO {α : Type} (P : α → Prop) (x : Option α) : Prop := ∀ a, x = some a → P a

theorem KeepO.some' {α : Type} {P : α → Prop} {a : α} (h : P a) : KeepO P (some a) :=
  fun _ e => by cases e; exact h

theorem KeepO.none' {α : Type} {P : α → Prop} : KeepO P (none : Option α) := fun _ e => by cases e

theorem KeepO.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {x : Option α} {f : α → Option β}
    (hx : KeepO P x) (hf : ∀ a, P a → KeepO Q (f a)) : KeepO Q (x.bind f) := by
  intro b e
  cases ex : x with
  | none => rw [ex] at e; cases e
  | some a => rw [ex, Option.bind_some] at e; exact hf a (hx a ex) b e

theorem KeepO.mapK {α β : Type} {Q : β → Prop} {x : Option α} {f : α → β} (hf : ∀ a, Q (f a)) :
    KeepO Q (x.map f) := by
  intro b e
  cases ex : x with
  | none => rw [ex] at e; cases e
  | some a => rw [ex] at e; cases e; exact hf a

theorem KeepO.triv {α : Type} (x : Option α) : KeepO (fun _ => True) x := fun _ _ => trivial

/-- Every successful `+register-fast` keeps `RG`. -/
def FastKeep (env : Env R) (RG : R → Prop) : Prop :=
  ∀ h f r p, RG r → env.registerFast h f r = some p → RG p.2

section RG

variable {RG : R → Prop}

def FolRG (RG : R → Prop) (go : FolGoS M R) : Prop :=
  ∀ fol sub seat mk bc df (gs : GenS M R), RG gs.st.regs →
    KeepO (fun p => RG p.2.st.regs) (go fol sub seat mk bc df gs)
def ResRG (RG : R → Prop) (res : ResGo M R) : Prop :=
  ∀ idT (gs : GenS M R), RG gs.st.regs → KeepO (fun p => RG p.2.st.regs) (res idT gs)
def AnaRG (RG : R → Prop) (ana : AnaGo M R) : Prop :=
  ∀ id (st : SkaState M R), RG st.regs → KeepO (fun p => RG p.2.regs) (ana id st)
def RunRG (RG : R → Prop) (run : RunGo M R) : Prop :=
  ∀ id index (st : SkaState M R), RG st.regs → KeepO (fun p => RG p.2.regs) (run id index st)
def PassRG (RG : R → Prop) (pass : PassGo M R) : Prop :=
  ∀ id index p (st : SkaState M R), RG st.regs → KeepO (fun p => RG p.2.regs) (pass id index p st)
def MemRG (RG : R → Prop) (mem : MemGo M R) : Prop :=
  ∀ index p ms (st : SkaState M R), RG st.regs → KeepO (fun p => RG p.2.regs) (mem index p ms st)

theorem spotHint_st (env : Env R) (tag : Nat) (h1 h2 : Noun) (seat : Option Noun) (gen : GenS M R) :
    (spotHint env tag h1 h2 seat gen).2.st = gen.st := by
  unfold spotHint
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

theorem fastHint_rg {env : Env R} (hF : FastKeep env RG) (tag : Nat) (h f : FolOut) {gen : GenS M R}
    (hr : RG gen.st.regs) : KeepO (fun g : GenS M R => RG g.st.regs) (fastHint env tag h f gen) := by
  unfold fastHint
  split
  · intro g e
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨p, hp, rfl⟩ := e
    have := hF _ _ _ p hr hp
    split <;> exact this
  · exact KeepO.some' hr

theorem callStep_rg {res : ResGo M R} {go : FolGoS M R} (hres : ResRG RG res) (hgo : FolRG RG go)
    (seat mk : Option Noun) (bc df : Bool) (s f : FolOut) {gen : GenS M R} (hr : RG gen.st.regs) :
    KeepO (fun p => RG p.2.st.regs) (callStep res go seat mk bc df s f gen) := by
  unfold callStep
  split
  · exact KeepO.some' hr
  · split
    · split
      · exact KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun a ha => KeepO.some' ha
      · refine KeepO.bind (hres _ _ hr) fun a ha => ?_
        split
        · exact KeepO.none'
        · exact KeepO.some' ha
    · exact KeepO.some' hr

theorem meanArm_rg {go : FolGoS M R} (hgo : FolRG RG go) (tag : Nat) (h : FolOut) (seat mk : Option Noun)
    (bc : Bool) {gen : GenS M R} (hr : RG gen.st.regs) :
    KeepO (fun p => RG p.2.st.regs) (meanArm go tag h seat mk bc gen) := by
  unfold meanArm
  split
  · exact KeepO.some' hr
  · refine KeepO.bind (KeepO.triv _) fun bat _ => ?_
    split
    · refine KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun cg hc => ?_
      split
      · exact KeepO.some' hc
      · exact KeepO.none'
    · exact KeepO.some' hr

/-- **One level of `fol-loop` keeps `RG`.** -/
theorem folStep_rg {env : Env R} (hF : FastKeep env RG) {res : ResGo M R} {go : FolGoS M R}
    (hres : ResRG RG res) (hgo : FolRG RG go) : FolRG RG (folStep env res go) := by
  intro fol sub seat mk bc df gs hr
  unfold folStep
  split
  · exact KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun a ha =>
      KeepO.bind (hgo _ _ _ _ _ _ _ ha) fun b hb => KeepO.some' hb
  · exact KeepO.mapK fun _ => hr
  · exact KeepO.some' hr
  · exact KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun a ha =>
      KeepO.bind (hgo _ _ _ _ _ _ _ ha) fun b hb => callStep_rg hres hgo _ _ _ _ _ _ hb
  · exact KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun a ha => KeepO.some' ha
  · exact KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun a ha => KeepO.some' ha
  · exact KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun a ha =>
      KeepO.bind (hgo _ _ _ _ _ _ _ ha) fun b hb => KeepO.some' hb
  · exact KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun a ha =>
      KeepO.bind (hgo _ _ _ _ _ _ _ ha) fun b hb =>
      KeepO.bind (hgo _ _ _ _ _ _ _ hb) fun c hc => KeepO.some' hc
  · exact KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun a ha =>
      KeepO.bind (hgo _ _ _ _ _ _ _ ha) fun b hb => KeepO.some' hb
  · exact hgo _ _ _ _ _ _ _ hr
  · exact hgo _ _ _ _ _ _ _ hr
  · split
    · exact KeepO.some' hr
    · exact KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun a ha =>
        KeepO.bind (hgo _ _ _ _ _ _ _ ha) fun b hb => KeepO.mapK fun _ => hb
  · split
    · exact hgo _ _ _ _ _ _ _ hr
    · exact KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun a ha => KeepO.some' ha
  · rename_i tag h1 h2 f _
    have hr0 : RG (spotHint env tag h1 h2 seat gs).2.st.regs := by rw [spotHint_st]; exact hr
    refine KeepO.bind (hgo _ _ _ _ _ _ _ hr0) fun a ha => ?_
    split
    · exact hgo _ _ _ _ _ _ _ ha
    · exact KeepO.bind (meanArm_rg hgo _ _ _ _ _ ha) fun b hb =>
        KeepO.bind (hgo _ _ _ _ _ _ _ hb) fun c hc =>
        KeepO.bind (fastHint_rg hF _ _ _ hc) fun d hd => KeepO.some' hd
  · exact hgo _ _ _ _ _ _ _ hr
  · exact KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun a ha =>
      KeepO.bind (hgo _ _ _ _ _ _ _ ha) fun b hb => KeepO.some' hb
  · exact KeepO.some' hr

theorem resolveStep_rg (env : Env R) {res : ResGo M R} {ana : AnaGo M R} (hres : ResRG RG res)
    (hana : AnaRG RG ana) (orig : Ident) : ResRG RG (resolveStep env res ana orig) := by
  intro idT gs hr
  unfold resolveStep
  split
  · split
    · exact KeepO.some' hr
    · exact KeepO.some' hr
  · split
    · exact KeepO.none'
    · exact KeepO.some' hr
    · split
      · exact KeepO.none'
      · exact hres _ _ hr
      · exact KeepO.mapK fun _ => hr
      · intro p e
        simp only [Option.map_eq_some_iff] at e
        obtain ⟨q, hq, rfl⟩ := e
        exact hana _ _ hr q hq

theorem cull_regs {n : Nat} {id : Ident} {st st' : SkaState M R} (h : cull n id st = some st') :
    st'.regs = st.regs := by
  unfold cull at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨ab, _, live, _, e⟩ := h
  subst e
  split
  · rfl
  · have key : ∀ (l : List (Ident × Unit)) (s : SkaState M R),
        (l.foldl (fun st i => { st with order := Treap.del st.order i.1, ticks := Treap.del st.ticks i.1, g := Treap.del st.g i.1 }) s).regs = s.regs := by
      intro l
      induction l with
      | nil => intro s; rfl
      | cons x l ih => intro s; exact ih _
    exact key _ _

theorem popGo_regs {id : Ident} : ∀ (l : List Ident) (st st' : SkaState M R), popGo id l st = some st' →
    st'.regs = st.regs
  | [], _, _, h => by cases h
  | top :: rest, st, st', h => by
    dsimp only [popGo] at h
    split at h
    · cases h; rfl
    · have := popGo_regs rest _ _ h
      exact this

theorem runEnd_regs (id : Ident) (data : FDatum M) (out : FolOut) (gen : GenS M R) :
    (runEnd id data out gen).2.regs = gen.st.regs := by
  unfold runEnd
  dsimp only
  split <;> rfl

theorem runStep_rg {fol : FolGoS M R} (hf : FolRG RG fol) : RunRG RG (runStep fol) := by
  intro id index st hr p e
  unfold runStep at e
  simp only [Option.map_eq_some_iff] at e
  obtain ⟨q, hq, rfl⟩ := e
  have := hf _ _ _ _ _ _ _ (by exact hr) q hq
  rw [runEnd_regs]; exact this

theorem memberStep_rg {run : RunGo M R} {mem : MemGo M R} (hrun : RunRG RG run) (hmem : MemRG RG mem)
    (index pass : Nat) : ∀ (ms : List Ident) (st : SkaState M R), RG st.regs →
      KeepO (fun p => RG p.2.regs) (memberStep run mem index pass ms st)
  | [], st, hr => KeepO.some' hr
  | m :: ms, st, hr => by
    simp only [memberStep]
    split
    · exact hmem _ _ _ _ hr
    · have hr' : RG (if pass > 1 then { st with stats := { st.stats with lateRuns := st.stats.lateRuns + 1 } }
          else st).regs := by split <;> exact hr
      refine KeepO.bind (KeepO.triv _) fun o _ => KeepO.bind (hrun _ _ _ hr') fun r hr2 => ?_
      split
      · exact KeepO.some' hr2
      · intro q e
        simp only [Option.map_eq_some_iff] at e
        obtain ⟨t, ht, rfl⟩ := e
        exact hmem _ _ _ _ hr2 t ht

theorem passStep_rg (n : Nat) {mem : MemGo M R} {pass : PassGo M R} (hmem : MemRG RG mem)
    (hpass : PassRG RG pass) : PassRG RG (passStep n mem pass) := by
  intro id index p st hr
  unfold passStep
  refine KeepO.bind (KeepO.triv _) fun ab _ => KeepO.bind (KeepO.triv _) fun ms _ => ?_
  refine KeepO.bind (hmem _ _ _ _ hr) fun r hr2 => ?_
  dsimp only
  split
  · exact KeepO.some' hr2
  · split
    · unfold passEnd
      refine KeepO.bind (KeepO.triv _) fun ab _ => KeepO.bind (KeepO.triv _) fun ms _ => ?_
      split
      · exact hpass _ _ _ _ hr2
      · intro q e
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨s1, h1, s2, h2, rfl⟩ := e
        show RG s2.regs
        rw [popGo_regs _ _ _ h2, cull_regs h1]; exact hr2
    · exact hpass _ _ _ _ hr2

theorem analyzeStep_rg (n : Nat) (memoF : Memo M) {run : RunGo M R} {pass : PassGo M R}
    (hrun : RunRG RG run) (hpass : PassRG RG pass) : AnaRG RG (analyzeStep n memoF run pass) := by
  intro id st hr
  unfold analyzeStep
  split
  · exact KeepO.none'
  · exact KeepO.some' hr
  · refine KeepO.bind (hrun _ _ _ hr) fun r hr2 => ?_
    have hcp : ∀ st2 : SkaState M R, RG st2.regs → KeepO (fun p => RG p.2.regs) (cullPass n pass id st.next st2) :=
      fun st2 h2 => by
        unfold cullPass
        intro q e
        simp only [Option.bind_eq_some_iff] at e
        obtain ⟨s1, h1, e⟩ := e
        exact hpass _ _ _ _ (by rw [cull_regs h1]; exact h2) q e
    split
    · exact KeepO.some' hr2
    · split
      · exact hcp _ hr2
      · refine KeepO.bind (KeepO.triv _) fun ab _ => ?_
        split
        · exact hcp _ hr2
        · intro q e
          simp only [Option.map_eq_some_iff] at e
          obtain ⟨s1, h1, rfl⟩ := e
          show RG s1.regs
          rw [popGo_regs _ _ _ h1]; exact hr2

/-- The arms at the fuel `n` keep `RG`. -/
def AllRG (env : Env R) (memoF : Memo M) (RG : R → Prop) (n : Nat) : Prop :=
  FolRG RG (folLoop env memoF n) ∧ (∀ orig, ResRG RG (resolve env memoF n orig)) ∧
    AnaRG RG (analyze env memoF n) ∧ RunRG RG (run env memoF n) ∧ PassRG RG (passLoop env memoF n) ∧
    MemRG RG (memberLoop env memoF n)

/-- **Every arm keeps `RG`**, at every fuel, when every successful
`+register-fast` does. -/
theorem allRG (env : Env R) (memoF : Memo M) (hF : FastKeep env RG) : ∀ n, AllRG env memoF RG n
  | 0 => by
    refine ⟨fun _ _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ _ _ _ h => ?_,
      fun _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ h => ?_⟩
    all_goals (first | rw [folLoop_zero] at h | rw [resolve_zero] at h | rw [analyze_zero] at h |
      rw [run_zero] at h | rw [passLoop_zero] at h | rw [memberLoop_zero] at h) <;> cases h
  | n + 1 => by
    obtain ⟨f, r, a, u, p, m⟩ := allRG env memoF hF n
    refine ⟨?_, fun orig => ?_, ?_, ?_, ?_, ?_⟩
    · rw [folLoop_succ]; exact folStep_rg hF (fun i => r i i) f
    · rw [resolve_succ]; exact resolveStep_rg env (r orig) a orig
    · rw [analyze_succ]; exact analyzeStep_rg n memoF u p
    · rw [run_succ]; exact runStep_rg f
    · rw [passLoop_succ]; exact passStep_rg n m p
    · rw [memberLoop_succ]; exact fun index pass ms st hr => memberStep_rg u m index pass ms st hr

end RG

end Ana
end SkaModel
end Formalization
