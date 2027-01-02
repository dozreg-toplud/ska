import proofs.Sound.Analysis.AnaInv

/-!
# The arms of the analysis keep an invariant of the state

ONE induction on the fuel, one step lemma per arm (`allKeep`), for a predicate `P` of the state and a predicate `I` of
the identities the arms are called at, under the conditions `ArmsKeep env P I` on the places where the analysis writes
its state.  The instance is `armsKeep_cells` (`IdentCell.lean`).

`KeepO P x`: every value of `x` is in `P`.
-/

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type} {cx : RunCtx} {kok : Cape}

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

theorem KeepO.bindE {α β : Type} {Q : β → Prop} {x : Option α} {f : α → Option β}
    (h : ∀ a, x = some a → KeepO Q (f a)) : KeepO Q (x.bind f) := by
  intro b e
  obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.1 e
  exact h a ha b hb

/-- **What a predicate `P` of the state and a predicate `I` of the identities must satisfy for
every arm to keep `P`** when it is called at identities of `I`: one condition per place where
the analysis writes its state or makes an identity. -/
structure ArmsKeep (env : Env R) (P : SkaState M R → Prop) (I : Ident → Prop) : Prop where
  /-- `+register-fast` of a `%fast` hint -/
  fast : ∀ h f (st : SkaState M R) p, P st → env.registerFast h f st.regs = some p → P { st with regs := p.2 }
  /-- the counters -/
  stats : ∀ (st : SkaState M R) s, P st → P { st with stats := s }
  /-- the budget of `+ev`, which a try lowers, and the batteries it has registered -/
  tries : ∀ (st : SkaState M R) b z, b ≤ st.bud → P st → P { st with bud := b, faz := z }
  /-- the identity of a direct call: a formula that is a cell -/
  call : ∀ s fa fb, I (s, C fa fb)
  /-- the identity a call is looked up at: the site's sock through `+fold-dark`, the same formula -/
  fold : ∀ i s, I i → foldDark i.1 = some s → I (s, i.2)
  /-- the identity `+recursive-call` answers with -/
  recur : ∀ idT (st : SkaState M R) f gc cap top kith b i, I idT → P st →
    recursiveCall env.mug env.he env.threshold idT (Treap.gut st.fam f []) gc cap top kith = some (some (b, i)) → I i
  /-- the state in which a new function, of the formula `f`, is analysed -/
  find : ∀ (st : SkaState M R) id f idT kok, idT.2 = f → P st → P (findNew st id f idT kok)
  /-- a memo hit of `+analyze` -/
  hit : ∀ (st : SkaState M R) id d dn kn, I id → P st →
    P { st with g := Treap.put st.g id d, done := dn, kons := kn, kith := Treap.del st.kith id }
  /-- the push of `+analyze` -/
  push : ∀ (st : SkaState M R) id nx od, I id → P st →
    P { st with next := nx, order := od, stk := id :: st.stk, fam := famPush st.fam id, g := Treap.put st.g id FDatum.bunt }
  /-- the end of `+run` -/
  runEnd : ∀ id data out (gen : GenS M R) r, I id → P gen.st → runEnd id data out gen = some r → P r.2
  cull : ∀ n id (st st' : SkaState M R), P st → cull n id st = some st' → P st'
  pop : ∀ id (st st' : SkaState M R), P st → pop id st = some st' → P st'
  /-- the members of a pass -/
  members : ∀ n id (st : SkaState M R) ab ms, P st → above id st.stk = some ab →
    sweep n id (Treap.silt ab) st = some ms → ∀ m ∈ ms, I m

section Keep

variable {P : SkaState M R → Prop} {I : Ident → Prop}

def FolK (P : SkaState M R → Prop) (go : FolGoS M R) : Prop :=
  ∀ fol sub seat mk bc df (gs : GenS M R), P gs.st → KeepO (fun p => P p.2.st) (go fol sub seat mk bc df gs)
def ResK (P : SkaState M R → Prop) (I : Ident → Prop) (res : ResGo M R) : Prop :=
  ∀ idT (gs : GenS M R), I idT → P gs.st → KeepO (fun p => P p.2.st) (res idT gs)
/-- `ResK` of the loop that began with the identity `orig`: its identities have the formula of `orig`. -/
def ResKF (P : SkaState M R → Prop) (I : Ident → Prop) (orig : Ident) (res : ResGo M R) : Prop :=
  ∀ idT (gs : GenS M R), idT.2 = orig.2 → I idT → P gs.st → KeepO (fun p => P p.2.st) (res idT gs)
def AnaK (P : SkaState M R → Prop) (I : Ident → Prop) (ana : AnaGo M R) : Prop :=
  ∀ id (st : SkaState M R), I id → P st → KeepO (fun p => P p.2) (ana id st)
def RunK (P : SkaState M R → Prop) (I : Ident → Prop) (run : RunGo M R) : Prop :=
  ∀ id index (st : SkaState M R), I id → P st → KeepO (fun p => P p.2) (run id index st)
def PassK (P : SkaState M R → Prop) (pass : PassGo M R) : Prop :=
  ∀ id index p (st : SkaState M R), P st → KeepO (fun p => P p.2) (pass id index p st)
def MemK (P : SkaState M R → Prop) (I : Ident → Prop) (mem : MemGo M R) : Prop :=
  ∀ index p ms (st : SkaState M R), (∀ m ∈ ms, I m) → P st → KeepO (fun p => P p.2) (mem index p ms st)

theorem spotHint_st (env : Env R) (tag : Nat) (h1 h2 : Noun) (seat : Option Noun) (gen : GenS M R) :
    (spotHint env tag h1 h2 seat gen).2.st = gen.st := by
  unfold spotHint
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

theorem fastHint_keep {env : Env R} (hK : ArmsKeep env P I) (tag : Nat) (h f : FolOut) {gen : GenS M R}
    (hr : P gen.st) : KeepO (fun g : GenS M R => P g.st) (fastHint env tag h f gen) := by
  unfold fastHint
  split
  · intro g e
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨p, hp, rfl⟩ := e
    have := hK.fast _ _ _ p hr hp
    split
    · exact hK.stats _ _ this
    · exact this
  · exact KeepO.some' hr

theorem callStep_keep {env : Env R} (hK : ArmsKeep env P I) {res : Cape → ResGo M R} {go : FolGoS M R}
    (hres : ∀ kok, ResK P I (res kok)) (hgo : FolK P go)
    (seat mk : Option Noun) (bc df : Bool) (s f : FolOut) {gen : GenS M R} (hr : P gen.st) :
    KeepO (fun p => P p.2.st) (callStep cx res go seat mk bc df s f gen) := by
  unfold callStep
  split
  · exact KeepO.some' hr
  · split
    · split
      · exact KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun a ha => KeepO.some' ha
      · refine KeepO.bind (hres _ _ _ (hK.call _ _ _) hr) fun a ha => ?_
        split
        · exact KeepO.none'
        · exact KeepO.some' ha
    · exact KeepO.some' hr

theorem regFas_keep {env : Env R} (hK : ArmsKeep env P I) :
    ∀ (fas : List (Sock × Sock)) (acc : M Noun Unit × R) (st : SkaState M R), P { st with regs := acc.2 } →
      KeepO (fun r : M Noun Unit × R => P { st with regs := r.2 }) (regFas env fas acc)
  | [], _, _, h => KeepO.some' h
  | (p, q) :: fas, (faz, regs), st, h => by
    have step : ∀ r, env.registerFast p q regs = some r → P { st with regs := r.2 } :=
      fun r hr => hK.fast p q { st with regs := regs } r h hr
    simp only [regFas]
    split
    · split
      · exact regFas_keep hK fas _ st h
      · exact KeepO.bindE fun r hr => regFas_keep hK fas (_, r.2) st (step r hr)
    · exact KeepO.bindE fun r hr => regFas_keep hK fas (_, r.2) st (step r hr)

theorem evStep_keep {env : Env R} (hK : ArmsKeep env P I) (bc df : Bool) (s f : FolOut) {gen : GenS M R}
    (hr : P gen.st) : KeepO (fun p => P p.2.st) (evStep env cx bc df s f gen) := by
  unfold evStep
  split
  · split
    · refine KeepO.bind (KeepO.triv _) fun e _ => ?_
      intro b h
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
      have hc : P (countTry e gen).st := hK.stats { gen.st with bud := gen.st.bud - 1 } _
        (hK.tries gen.st (gen.st.bud - 1) gen.st.faz (Nat.sub_le _ _) hr)
      show P g.st
      unfold pinRun at hg
      split at hg
      · cases hg; exact hc
      · obtain ⟨r, hr', rfl⟩ := Option.map_eq_some_iff.1 hg
        have := regFas_keep hK _ _ (countTry e gen).st
          hc r hr'
        exact this
    · exact KeepO.some' hr
  · exact KeepO.some' hr

theorem foldStep_keep {env : Env R} (hK : ArmsKeep env P I) {res : Cape → ResGo M R} {go : FolGoS M R}
    (hres : ∀ kok, ResK P I (res kok)) (hgo : FolK P go)
    (seat mk : Option Noun) (bc df : Bool) (s f : FolOut) {gen : GenS M R} (hr : P gen.st) :
    KeepO (fun p => P p.2.st) (foldStep env cx res go seat mk bc df s f gen) := by
  unfold foldStep
  refine KeepO.bind (evStep_keep hK bc df s f hr) fun r h => ?_
  split
  · exact KeepO.some' (hK.stats _ _ h)
  · intro b hb
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact callStep_keep hK hres hgo _ _ _ _ _ _ (gen := countPart r.2) (hK.stats _ _ h) o ho
  · exact callStep_keep hK hres hgo _ _ _ _ _ _ h

theorem meanArm_keep {go : FolGoS M R} (hgo : FolK P go) (tag : Nat) (h : FolOut) (seat mk : Option Noun)
    (bc : Bool) {gen : GenS M R} (hr : P gen.st) :
    KeepO (fun p => P p.2.st) (meanArm go tag h seat mk bc gen) := by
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

/-- **One level of `fol-loop` keeps `P`.** -/
theorem folStep_keep {env : Env R} (hK : ArmsKeep env P I) {res : Cape → ResGo M R} {go : FolGoS M R}
    (hres : ∀ kok, ResK P I (res kok)) (hgo : FolK P go) : FolK P (folStep env cx res go) := by
  intro fol sub seat mk bc df gs hr
  unfold folStep
  split
  · exact KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun a ha =>
      KeepO.bind (hgo _ _ _ _ _ _ _ ha) fun b hb => KeepO.some' hb
  · exact KeepO.mapK fun _ => hr
  · exact KeepO.some' hr
  · exact KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun a ha =>
      KeepO.bind (hgo _ _ _ _ _ _ _ ha) fun b hb => foldStep_keep hK hres hgo _ _ _ _ _ _ hb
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
    have hr0 : P (spotHint env tag h1 h2 seat gs).2.st := by rw [spotHint_st]; exact hr
    refine KeepO.bind (hgo _ _ _ _ _ _ _ hr0) fun a ha => ?_
    split
    · exact hgo _ _ _ _ _ _ _ ha
    · exact KeepO.bind (meanArm_keep hgo _ _ _ _ _ ha) fun b hb =>
        KeepO.bind (hgo _ _ _ _ _ _ _ hb) fun c hc =>
        KeepO.bind (fastHint_keep hK _ _ _ hc) fun d hd => KeepO.some' hd
  · exact hgo _ _ _ _ _ _ _ hr
  · exact KeepO.bind (hgo _ _ _ _ _ _ _ hr) fun a ha =>
      KeepO.bind (hgo _ _ _ _ _ _ _ ha) fun b hb => KeepO.some' hb
  · exact KeepO.some' hr

theorem resolveStep_keep {env : Env R} (hK : ArmsKeep env P I) {res : ResGo M R} {ana : AnaGo M R}
    {orig : Ident} (hres : ResKF P I orig res) (hana : AnaK P I ana) :
    ResKF P I orig (resolveStep env cx kok res ana orig) := by
  intro idT gs hf hi hr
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
      · rename_i i hrc
        refine hres _ _ ?_ (hK.recur _ _ _ _ _ _ _ _ _ hi hr hrc) hr
        rcases recursiveCall_cases hrc with ⟨hb, -⟩ | ⟨-, j, -, -, -, he⟩
        · cases hb
        · exact he.trans hf
      · exact KeepO.mapK fun _ => hr
      · intro p e
        simp only [Option.map_eq_some_iff] at e
        obtain ⟨q, hq, rfl⟩ := e
        exact hana _ _ hi (hK.find _ _ _ _ _ hf hr) q hq

theorem runStep_keep {env : Env R} (hK : ArmsKeep env P I) {fol : RunCtx → FolGoS M R} (hf : ∀ cx, FolK P (fol cx)) :
    RunK P I (runStep fol) := by
  intro id index st hi hr p e
  unfold runStep at e
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨q, hq, e⟩ := e
  have := hf _ _ _ _ _ _ _ _ (by exact hK.stats _ _ hr) q hq
  exact hK.runEnd _ _ _ _ _ hi this e

theorem memberStep_keep {env : Env R} (hK : ArmsKeep env P I) {run : RunGo M R} {mem : MemGo M R}
    (hrun : RunK P I run) (hmem : MemK P I mem)
    (index pass : Nat) : ∀ (ms : List Ident) (st : SkaState M R), (∀ m ∈ ms, I m) → P st →
      KeepO (fun p => P p.2) (memberStep run mem index pass ms st)
  | [], st, _, hr => KeepO.some' hr
  | m :: ms, st, hm, hr => by
    have hms : ∀ x ∈ ms, I x := fun x hx => hm x (List.mem_cons_of_mem _ hx)
    simp only [memberStep]
    split
    · exact hmem _ _ _ _ hms hr
    · have hr' : P (if pass > 1 then { st with stats := { st.stats with lateRuns := st.stats.lateRuns + 1 } }
          else st) := by split <;> first | exact hK.stats _ _ hr | exact hr
      refine KeepO.bind (KeepO.triv _) fun o _ => KeepO.bind (hrun _ _ _ (hm m List.mem_cons_self) hr') fun r hr2 => ?_
      split
      · exact KeepO.some' hr2
      · intro q e
        simp only [Option.map_eq_some_iff] at e
        obtain ⟨t, ht, rfl⟩ := e
        exact hmem _ _ _ _ hms hr2 t ht

theorem passStep_keep {env : Env R} (hK : ArmsKeep env P I) (n : Nat) {mem : MemGo M R} {pass : PassGo M R}
    (hmem : MemK P I mem) (hpass : PassK P pass) : PassK P (passStep n mem pass) := by
  intro id index p st hr
  unfold passStep
  refine KeepO.bindE fun ab hab => KeepO.bindE fun ms hms => ?_
  refine KeepO.bind (hmem _ _ _ _ (hK.members n id st ab ms hr hab hms) (hK.stats _ _ hr)) fun r hr2 => ?_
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
        exact hK.pop _ _ _ (hK.cull _ _ _ _ hr2 h1) h2
    · exact hpass _ _ _ _ hr2

theorem analyzeStep_keep {env : Env R} (hK : ArmsKeep env P I) (n : Nat) (memoF : Memo M) {run : RunGo M R}
    {pass : PassGo M R} (hrun : RunK P I run) (hpass : PassK P pass) : AnaK P I (analyzeStep n memoF run pass) := by
  intro id st hi hr
  unfold analyzeStep
  split
  · exact KeepO.none'
  · exact KeepO.some' (hK.hit _ _ _ _ _ hi hr)
  · refine KeepO.bind (hrun _ _ _ hi (hK.push _ _ _ _ hi hr)) fun r hr2 => ?_
    have hcp : ∀ st2 : SkaState M R, P st2 → KeepO (fun p => P p.2) (cullPass n pass id st.next st2) :=
      fun st2 h2 => by
        unfold cullPass
        intro q e
        simp only [Option.bind_eq_some_iff] at e
        obtain ⟨s1, h1, e⟩ := e
        exact hpass _ _ _ _ (hK.cull _ _ _ _ h2 h1) q e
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
          exact hK.pop _ _ _ hr2 h1

/-- The lookup of a call (`resolveR`: `+fold-dark` of the site's sock, then the `resolve` loop) keeps `P`. -/
theorem resolveR_keep {env : Env R} (hK : ArmsKeep env P I) {memoF : Memo M} {n : Nat}
    (r : ∀ orig, ResKF P I orig (resolve env memoF n cx kok orig)) : ResK P I (resolveR env memoF n cx kok) := by
  intro idT gs hi hr
  unfold resolveR
  exact KeepO.bindE fun s hs => r idT (s, idT.2) gs rfl (hK.fold idT s hi hs) hr

/-- The arms at the fuel `n` keep `P`. -/
def AllKeep (env : Env R) (memoF : Memo M) (P : SkaState M R → Prop) (I : Ident → Prop) (n : Nat) : Prop :=
  (∀ cx, FolK P (folLoop env memoF n cx)) ∧ (∀ cx kok orig, ResKF P I orig (resolve env memoF n cx kok orig)) ∧
    AnaK P I (analyze env memoF n) ∧ RunK P I (run env memoF n) ∧ PassK P (passLoop env memoF n) ∧
    MemK P I (memberLoop env memoF n)

/-- **Every arm keeps `P`**, at every fuel, under `ArmsKeep`. -/
theorem allKeep (env : Env R) (memoF : Memo M) (hK : ArmsKeep env P I) : ∀ n, AllKeep env memoF P I n
  | 0 => by
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ h => ?_,
      fun _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ h => ?_⟩
    all_goals (first | rw [folLoop_zero] at h | rw [resolve_zero] at h | rw [analyze_zero] at h |
      rw [run_zero] at h | rw [passLoop_zero] at h | rw [memberLoop_zero] at h) <;> cases h
  | n + 1 => by
    obtain ⟨f, r, a, u, p, m⟩ := allKeep env memoF hK n
    refine ⟨fun cx => ?_, fun cx kok orig => ?_, ?_, ?_, ?_, ?_⟩
    · rw [folLoop_succ]; exact folStep_keep hK (fun kok => resolveR_keep hK (r cx kok)) (f cx)
    · rw [resolve_succ]; exact resolveStep_keep hK (r cx kok orig) a
    · rw [analyze_succ]; exact analyzeStep_keep hK n memoF u p
    · rw [run_succ]; exact runStep_keep hK f
    · rw [passLoop_succ]; exact passStep_keep hK n m p
    · rw [memberLoop_succ]; exact fun index pass ms st hm hr => memberStep_keep hK u m index pass ms st hm hr

end Keep

end Ana
end SkaModel
end Formalization
