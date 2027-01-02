import proofs.Sound.Analysis.RegsKeep
import proofs.Sound.Analysis.PassTidyWrites
import proofs.Sound.Analysis.HeBound

/-!
# What every arm of the analysis keeps: the budget of `+ev`, and the finders by formula

Instances of `allKeep` (`RegsKeep.lean`).

* `allBud`: the budget `bud` of `+ev` never grows.  A try of `+ev` lowers it, so while it stands still no call was
  folded, and the nouns of the analysis come from the formula and the subject alone.
* `allKS`: the finders are kept by formula (`KithF`), and `sta` and `eva` stay what `+ska-callgraph` sets.
-/

set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- **The budget never grows.** -/
theorem armsKeep_bud (env : Env R) (b : Nat) : ArmsKeep env (fun st : SkaState M R => st.bud ≤ b) (fun _ => True) where
  fast := fun _ _ _ _ h _ => h
  stats := fun _ _ h => h
  tries := fun _ _ _ hb h => Nat.le_trans hb h
  call := fun _ _ _ => trivial
  fold := fun _ _ _ _ => trivial
  recur := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  find := fun _ _ _ _ _ _ h => h
  hit := fun _ _ _ _ _ _ h => h
  push := fun _ _ _ _ _ h => h
  runEnd := fun _ _ _ _ _ _ h e => by rw [(runEnd_rest e).1]; exact h
  cull := fun _ _ _ _ h e => by rw [(cull_rest e).1]; exact h
  pop := fun _ st st' h e => popGo_rest (P := fun st => st.bud ≤ b) (fun _ _ _ h e _ _ _ _ => by rw [e]; exact h) _ st st' h e
  members := fun _ _ _ _ _ _ _ _ _ _ => trivial

theorem allBud (env : Env R) (memoF : Memo M) (b n : Nat) :
    AllKeep env memoF (fun st : SkaState M R => st.bud ≤ b) (fun _ => True) n := allKeep env memoF (armsKeep_bud env b) n

/-! ## Where the budget stands still, no call was folded -/

/-- Arithmetic on budgets, through the pairs that a destructuring leaves. -/
macro "bud" : tactic => `(tactic| first | assumption | omega | (dsimp only at *; omega))

/-- A recursion of `fol-loop` that does not raise the budget. -/
def GoBud (go : FolGoS M R) : Prop :=
  ∀ fol sub seat mk bc df (gs : GenS M R) out gs', go fol sub seat mk bc df gs = some (out, gs') → gs'.st.bud ≤ gs.st.bud

def ResBud (res : ResGo M R) : Prop :=
  ∀ idT (gs : GenS M R) r gs', res idT gs = some (r, gs') → gs'.st.bud ≤ gs.st.bud

def RunBud (run : RunGo M R) : Prop :=
  ∀ id index (st : SkaState M R) r st', run id index st = some (r, st') → st'.bud ≤ st.bud

def MemBud (mem : MemGo M R) : Prop :=
  ∀ index pass ms (st : SkaState M R) r st', mem index pass ms st = some (r, st') → st'.bud ≤ st.bud

def PassBud (pass : PassGo M R) : Prop :=
  ∀ id index p (st : SkaState M R) low st', pass id index p st = some (low, st') → st'.bud ≤ st.bud

theorem pop_bud {id : Ident} {st st' : SkaState M R} (h : pop id st = some st') : st'.bud = st.bud :=
  popGo_rest (P := fun s => s.bud = st.bud) (fun _ _ _ h e _ _ _ _ => e.trans h) _ st st' rfl h

theorem folLoop_bud (env : Env R) (memoF : Memo M) (n : Nat) (cx : RunCtx) : GoBud (folLoop env memoF n cx) :=
  fun fol sub seat mk bc df gs _ _ h => (allBud env memoF gs.st.bud n).1 cx fol sub seat mk bc df gs (Nat.le_refl _) _ h

theorem resolve_bud (env : Env R) (memoF : Memo M) (n : Nat) (cx : RunCtx) (kok : Cape) (orig idT : Ident) (gs : GenS M R)
    {r : Ident × FDatum M} {gs' : GenS M R} (hf : idT.2 = orig.2) (h : resolve env memoF n cx kok orig idT gs = some (r, gs')) :
    gs'.st.bud ≤ gs.st.bud :=
  (allBud env memoF gs.st.bud n).2.1 cx kok orig idT gs hf trivial (Nat.le_refl _) _ h

theorem resolveR_bud (env : Env R) (memoF : Memo M) (n : Nat) (cx : RunCtx) (kok : Cape) :
    ResBud (resolveR env memoF n cx kok) := by
  intro idT gs r gs' h
  simp only [resolveR, Option.bind_eq_some_iff] at h
  obtain ⟨s, _, h⟩ := h
  exact resolve_bud env memoF n cx kok idT (s, idT.2) gs rfl h

theorem analyze_bud (env : Env R) (memoF : Memo M) (n : Nat) {id : Ident} {st : SkaState M R} {r : Nat × SkaState M R}
    (h : analyze env memoF n id st = some r) : r.2.bud ≤ st.bud :=
  (allBud env memoF st.bud n).2.2.1 id st trivial (Nat.le_refl _) r h

theorem run_bud (env : Env R) (memoF : Memo M) (n : Nat) {id : Ident} {index : Nat} {st : SkaState M R}
    {r : (Nat × Bool × Bool) × SkaState M R} (h : run env memoF n id index st = some r) : r.2.bud ≤ st.bud :=
  (allBud env memoF st.bud n).2.2.2.1 id index st trivial (Nat.le_refl _) r h

theorem passLoop_bud (env : Env R) (memoF : Memo M) (n : Nat) {id : Ident} {index pass : Nat} {st : SkaState M R}
    {r : Nat × SkaState M R} (h : passLoop env memoF n id index pass st = some r) : r.2.bud ≤ st.bud :=
  (allBud env memoF st.bud n).2.2.2.2.1 id index pass st (Nat.le_refl _) r h

theorem memberLoop_bud (env : Env R) (memoF : Memo M) (n : Nat) {index pass : Nat} {ms : List Ident} {st : SkaState M R}
    {r : (Nat × Bool) × SkaState M R} (h : memberLoop env memoF n index pass ms st = some r) : r.2.bud ≤ st.bud :=
  (allBud env memoF st.bud n).2.2.2.2.2 index pass ms st (fun _ _ => trivial) (Nat.le_refl _) r h

theorem callStep_bud {cx : RunCtx} {res : Cape → ResGo M R} {go : FolGoS M R} (hres : ∀ kok, ResBud (res kok))
    (hgo : GoBud go) {seat mk : Option Noun} {bc df : Bool} {s f out : FolOut} {g g' : GenS M R}
    (h : callStep cx res go seat mk bc df s f g = some (out, g')) : g'.st.bud ≤ g.st.bud := by
  unfold callStep at h
  split at h
  · cases h; exact Nat.le_refl _
  · split at h
    · split at h
      · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨i, g3⟩, h4, rfl, rfl⟩ := h
        have := hgo _ _ _ _ _ _ _ _ _ h4
        exact this
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨r1, g3⟩, h4, h⟩ := h
        split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have := hres _ _ _ _ _ h4
          exact this
    · cases h; exact Nat.le_refl _

/-- A try of `+ev` lowers the budget. -/
theorem evStep_bud {env : Env R} {cx : RunCtx} {bc df : Bool} {s f : FolOut} {g g' : GenS M R} {r : Option EvEnd}
    (h : evStep env cx bc df s f g = some (r, g')) : (r = none ∧ g' = g) ∨ g'.st.bud < g.st.bud := by
  unfold evStep at h
  split at h
  · split at h
    · rename_i hc
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, gp, hp, rfl, rfl⟩ := h
      refine Or.inr ?_
      have hb : gp.st.bud = g.st.bud - 1 := by
        unfold pinRun at hp
        split at hp
        · cases hp; rfl
        · simp only [Option.map_eq_some_iff] at hp
          obtain ⟨w, _, rfl⟩ := hp; rfl
      have := hc.2.2.1
      omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨h.1.symm, h.2.symm⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨h.1.symm, h.2.symm⟩

/-- **A `%2` that leaves the budget as it was is a call**: `+ev` was not tried. -/
theorem foldStep_quiet {env : Env R} {cx : RunCtx} {res : Cape → ResGo M R} {go : FolGoS M R}
    (hres : ∀ kok, ResBud (res kok)) (hgo : GoBud go) {seat mk : Option Noun} {bc df : Bool} {s f out : FolOut}
    {g g' : GenS M R} (h : foldStep env cx res go seat mk bc df s f g = some (out, g')) (hb : g'.st.bud = g.st.bud) :
    callStep cx res go seat mk bc df s f g = some (out, g') := by
  unfold foldStep at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨r, g1⟩, h1, h⟩ := h
  rcases evStep_bud h1 with ⟨rfl, rfl⟩ | hlt
  · exact h
  · exfalso
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp only [countFold] at hb; omega
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨o, g2⟩, ho, -, rfl⟩ := h
      have := callStep_bud hres hgo ho
      simp only [countPart] at this hb; omega
    · have := callStep_bud hres hgo h; omega

theorem foldStep_bud {env : Env R} {cx : RunCtx} {res : Cape → ResGo M R} {go : FolGoS M R}
    (hres : ∀ kok, ResBud (res kok)) (hgo : GoBud go) {seat mk : Option Noun} {bc df : Bool} {s f out : FolOut}
    {g g' : GenS M R} (h : foldStep env cx res go seat mk bc df s f g = some (out, g')) : g'.st.bud ≤ g.st.bud := by
  unfold foldStep at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨r, g1⟩, h1, h⟩ := h
  have hle : g1.st.bud ≤ g.st.bud := by
    rcases evStep_bud h1 with ⟨_, rfl⟩ | hlt
    · exact Nat.le_refl _
    · omega
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact hle
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨o, g2⟩, ho, -, rfl⟩ := h
    have := callStep_bud hres hgo ho
    simp only [countPart] at this ⊢; omega
  · have := callStep_bud hres hgo h; omega

theorem spotHint_bud (env : Env R) (tag : Nat) (h1 h2 : Noun) (seat : Option Noun) (gs : GenS M R) :
    (spotHint env tag h1 h2 seat gs).2.st.bud = gs.st.bud := by rw [spotHint_st]

theorem meanArm_bud {go : FolGoS M R} (hgo : GoBud go) {tag : Nat} {h : FolOut} {seat mk : Option Noun} {bc : Bool}
    {g g' : GenS M R} {arm : Option (Bell × Option Noun)} (e : meanArm go tag h seat mk bc g = some (arm, g')) :
    g'.st.bud ≤ g.st.bud := by
  rcases meanArm_cases e with ⟨rfl, _⟩ | ⟨cg, hcg, rfl, _⟩
  · exact Nat.le_refl _
  · exact hgo _ _ _ _ _ _ _ _ _ hcg

theorem fastHint_bud {env : Env R} {tag : Nat} {h f : FolOut} {g g' : GenS M R} (e : fastHint env tag h f g = some g') :
    g'.st.bud = g.st.bud := by
  unfold fastHint at e
  split at e
  · simp only [Option.map_eq_some_iff] at e
    obtain ⟨r, _, rfl⟩ := e
    split <;> rfl
  · cases e; rfl

/-- What the calls of `+ev` and the walk of the finders read of the state: the finders are kept by formula, `sta` is off
and the fuel of a try is the one of the environment. -/
def KS (env : Env R) (st : SkaState M R) : Prop := KithF st ∧ st.sta = false ∧ st.eva = env.eva

/-- **Every arm keeps `KS`.** -/
theorem armsKeep_ks (env : Env R) : ArmsKeep env (KS (M := M) env) (fun _ => True) where
  fast := fun _ _ _ _ h _ => h
  stats := fun _ _ h => h
  tries := fun _ _ _ _ h => h
  call := fun _ _ _ => trivial
  fold := fun _ _ _ _ => trivial
  recur := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  find := fun _ id _ _ kok hf h => ⟨h.1.find id hf kok, h.2⟩
  hit := fun _ id _ _ _ _ h => ⟨h.1.del rfl, h.2⟩
  push := fun _ _ _ _ _ h => h
  runEnd := fun _ _ _ gen _ _ h e => by
    obtain ⟨-, e1, -, e2, e3⟩ := runEnd_rest e
    have h1 : KithF gen.st := h.1
    exact ⟨by unfold KithF; rw [e1]; exact h1, e2.trans h.2.1, e3.trans h.2.2⟩
  cull := fun _ _ st _ h e => by
    obtain ⟨-, e1, -, e2, e3⟩ := cull_rest e
    have h1 : KithF st := h.1
    exact ⟨by unfold KithF; rw [e1]; exact h1, e2.trans h.2.1, e3.trans h.2.2⟩
  pop := fun _ st st' h e => popGo_rest (P := KS env)
    (fun _ _ _ h _ e _ e2 e3 => ⟨h.1.del e, e2.trans h.2.1, e3.trans h.2.2⟩) _ st st' h e
  members := fun _ _ _ _ _ _ _ _ _ _ => trivial

theorem allKS (env : Env R) (memoF : Memo M) (n : Nat) : AllKeep env memoF (KS (M := M) env) (fun _ => True) n :=
  allKeep env memoF (armsKeep_ks env) n

end Ana
end SkaModel
end Formalization
