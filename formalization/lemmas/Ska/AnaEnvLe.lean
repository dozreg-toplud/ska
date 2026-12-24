import lemmas.Ska.AnaFuel

/-!
# The analysis is monotone in `+register-fast` (track ANA, run one, 2026-12-24)

The analysis model reads its parameter `Env.registerFast` in one place, the `=?  gen` of a `%fast` hint
(`fastHint`), and only through `Option.map`.  So if whatever `+register-fast` of `env` returns, another function
`rf'` returns too (`RfLe`), then whatever an arm of the analysis returns at `env`, it returns at `env` with `rf'` in
the place of `registerFast` (`Env.withRf`), at the same fuel.  For example, if `env.registerFast` is a model that is
`none` on registrations that are no jugs, and `rf'` is the run of the pill's gate, which returns the same wherever
the model returns, then `skaPoke env n root memo reg = some r` gives `skaPoke (env.withRf rf') n root memo reg =
some r`.

This is how a ONE-WAY link of `+register-fast` is enough for a one-way link of `+ska-poke`: the hand proofs of
`lemmas/Compiler` (`ska_callgraph_iff` ..) are equations at an `env` whose `registerFast` IS the pill's run
(`RegisterFastIs`), and the model of the top is below that `env`.

The proof follows `AnaFuel.lean`: one step (`rfStep`, the six arms at once, by induction on the fuel), each step
being monotone in the arms it calls (`folStep_le` .. of `AnaFuel.lean`, and their variants at one fuel here).
-/

set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- `rf` below `rf'`: whatever `rf` returns, `rf'` returns. -/
def RfLe (rf rf' : Sock → Sock → R → Option (Bool × R)) : Prop := ∀ h f r, OLe (rf h f r) (rf' h f r)

/-- The environment with another `+register-fast`. -/
def Env.withRf (env : Env R) (rf' : Sock → Sock → R → Option (Bool × R)) : Env R :=
  { env with registerFast := rf' }

theorem Env.withRf_self (env : Env R) : env.withRf env.registerFast = env := rfl

omit [Treap M] in
theorem fastHint_rfLe (env : Env R) {rf' : Sock → Sock → R → Option (Bool × R)} (h : RfLe env.registerFast rf')
    (tag : Nat) (hh f : FolOut) (gen : GenS M R) :
    OLe (fastHint env tag hh f gen) (fastHint (env.withRf rf') tag hh f gen) := by
  unfold fastHint
  by_cases hc : tag = Tag.fast
  · rw [if_pos hc, if_pos hc]; exact OLe.map _ (h _ _ _)
  · rw [if_neg hc, if_neg hc]; exact OLe.refl _

omit [Treap M] in
theorem spotHint_withRf (env : Env R) (rf' : Sock → Sock → R → Option (Bool × R)) (tag : Nat) (h1 h2 : Noun)
    (seat : Option Noun) (gen : GenS M R) :
    spotHint (env.withRf rf') tag h1 h2 seat gen = spotHint env tag h1 h2 seat gen := rfl

/-- One level of `fol-loop` is monotone in `+register-fast`. -/
theorem folStep_rfLe (env : Env R) {rf' : Sock → Sock → R → Option (Bool × R)} (h : RfLe env.registerFast rf')
    (res : ResGo M R) (go : FolGoS M R) (fol : Noun) (sub : Anno) (seat mk : Option Noun) (bc df : Bool)
    (gen : GenS M R) :
    OLe (folStep env res go fol sub seat mk bc df gen)
      (folStep (env.withRf rf') res go fol sub seat mk bc df gen) := by
  unfold folStep
  simp only [spotHint_withRf]
  split <;> (try dsimp only) <;>
    repeat (first
      | exact OLe.refl _
      | (refine OLe.bind (fastHint_rfLe env h _ _ _ _) fun _ => ?_)
      | (refine OLe.bind (OLe.refl _) fun _ => ?_)
      | split)

theorem resolveStep_withRf (env : Env R) (rf' : Sock → Sock → R → Option (Bool × R)) (rs : ResGo M R)
    (an : AnaGo M R) (orig idT : Ident) (gen : GenS M R) :
    resolveStep (env.withRf rf') rs an orig idT gen = resolveStep env rs an orig idT gen := rfl

/-! ## The steps of `+analyze` at one fuel -/

theorem passEnd_le1 (n : Nat) {pl pl' : PassGo M R}
    (hpl : ∀ id index pass st, OLe (pl id index pass st) (pl' id index pass st))
    (id : Ident) (index pass : Nat) (st : SkaState M R) :
    OLe (passEnd n pl id index pass st) (passEnd n pl' id index pass st) := by
  unfold passEnd
  refine OLe.bind (OLe.refl _) fun ab => OLe.bind (OLe.refl _) fun ms => ?_
  split
  · exact hpl _ _ _ _
  · exact OLe.refl _

theorem passStep_le1 (n : Nat) {ml ml' : MemGo M R} {pl pl' : PassGo M R}
    (hml : ∀ index pass ms st, OLe (ml index pass ms st) (ml' index pass ms st))
    (hpl : ∀ id index pass st, OLe (pl id index pass st) (pl' id index pass st))
    (id : Ident) (index pass : Nat) (st : SkaState M R) :
    OLe (passStep n ml pl id index pass st) (passStep n ml' pl' id index pass st) := by
  unfold passStep
  refine OLe.bind (OLe.refl _) fun ab => OLe.bind (OLe.refl _) fun members => ?_
  refine OLe.bind (hml _ _ _ _) fun r => ?_
  split
  · exact OLe.refl _
  · by_cases hc : r.1.2 = false ∧ r.2.next = st.next
    · rw [if_pos hc, if_pos hc]; exact passEnd_le1 n hpl _ _ _ _
    · rw [if_neg hc, if_neg hc]; exact hpl _ _ _ _

theorem cullPass_le1 (n : Nat) {pl pl' : PassGo M R}
    (hpl : ∀ id index pass st, OLe (pl id index pass st) (pl' id index pass st))
    (id : Ident) (index : Nat) (st : SkaState M R) :
    OLe (cullPass n pl id index st) (cullPass n pl' id index st) :=
  OLe.bind (OLe.refl _) fun _ => hpl _ _ _ _

theorem analyzeStep_le1 (n : Nat) (memoF : Memo M) {run run' : RunGo M R} {pl pl' : PassGo M R}
    (hrun : ∀ i index st, OLe (run i index st) (run' i index st))
    (hpl : ∀ id index pass st, OLe (pl id index pass st) (pl' id index pass st))
    (id : Ident) (st : SkaState M R) :
    OLe (analyzeStep n memoF run pl id st) (analyzeStep n memoF run' pl' id st) := by
  unfold analyzeStep
  split
  · exact OLe.refl _
  · exact OLe.refl _
  · refine OLe.bind (hrun _ _ _) fun r => ?_
    split
    · exact OLe.refl _
    · split
      · exact cullPass_le1 n hpl _ _ _
      · refine OLe.bind (OLe.refl _) fun ab => ?_
        split
        · exact cullPass_le1 n hpl _ _ _
        · exact OLe.refl _

/-! ## The recursion -/

section Rec

variable (env : Env R) (rf' : Sock → Sock → R → Option (Bool × R)) (memoF : Memo M)

/-- The six arms at `env` are below themselves at `env.withRf rf'`, at the fuel `n`. -/
structure RfStep (n : Nat) : Prop where
  fol : GoLe (folLoop env memoF n) (folLoop (env.withRf rf') memoF n)
  res : ∀ orig, ResLe (resolve env memoF n orig) (resolve (env.withRf rf') memoF n orig)
  ana : ∀ i st, OLe (analyze env memoF n i st) (analyze (env.withRf rf') memoF n i st)
  run : ∀ i index st, OLe (run env memoF n i index st) (run (env.withRf rf') memoF n i index st)
  pass : ∀ id index pass st,
    OLe (passLoop env memoF n id index pass st) (passLoop (env.withRf rf') memoF n id index pass st)
  mem : ∀ index pass ms st,
    OLe (memberLoop env memoF n index pass ms st) (memberLoop (env.withRf rf') memoF n index pass ms st)

/-- **The six arms are monotone in `+register-fast`**, at every fuel. -/
theorem rfStep (h : RfLe env.registerFast rf') : ∀ n, RfStep env rf' memoF n
  | 0 => {
      fol := fun _ _ _ _ _ _ _ _ h => by simp [folLoop] at h
      res := fun _ _ _ _ h => by simp [resolve] at h
      ana := fun _ _ _ h => by simp [analyze] at h
      run := fun _ _ _ _ h => by simp [run] at h
      pass := fun _ _ _ _ _ h => by simp [passLoop] at h
      mem := fun _ _ _ _ _ h => by simp [memberLoop] at h }
  | n + 1 =>
    have ih := rfStep h n
    { fol := by
        intro fol sub seat mk bc df gen
        rw [folLoop_unfold env memoF n, folLoop_unfold (env.withRf rf') memoF n]
        exact (folStep_rfLe env h _ _ _ _ _ _ _ _ _).trans
          (folStep_le (env.withRf rf') (fun i gen => ih.res i i gen) ih.fol _ _ _ _ _ _ _)
      res := by
        intro orig i gen
        rw [resolve_unfold env memoF n, resolve_unfold (env.withRf rf') memoF n, resolveStep_withRf]
        exact resolveStep_le env (ih.res orig) ih.ana _ _ _
      ana := by
        intro i st
        rw [analyze_unfold env memoF n, analyze_unfold (env.withRf rf') memoF n]
        exact analyzeStep_le1 n memoF ih.run ih.pass _ _
      run := by
        intro i index st
        rw [run_unfold env memoF n, run_unfold (env.withRf rf') memoF n]
        exact runStep_le ih.fol _ _ _
      pass := by
        intro id index pass st
        rw [passLoop_unfold env memoF n, passLoop_unfold (env.withRf rf') memoF n]
        exact passStep_le1 n ih.mem ih.pass _ _ _ _
      mem := by
        intro index pass ms st
        rw [memberLoop_unfold env memoF n, memberLoop_unfold (env.withRf rf') memoF n]
        exact memberStep_le ih.run ih.mem _ _ _ _ }

end Rec

/-! ## The poke -/

/-- `+ska-callgraph` is monotone in `+register-fast`. -/
theorem skaCallgraph_rfLe (env : Env R) {rf' : Sock → Sock → R → Option (Bool × R)} (h : RfLe env.registerFast rf')
    (n : Nat) (root : Ident) (memoF : Memo M) (reg : R) :
    OLe (skaCallgraph env n root memoF reg) (skaCallgraph (env.withRf rf') n root memoF reg) := by
  unfold skaCallgraph
  exact OLe.map _ ((rfStep env rf' memoF h n).ana _ _)

/-- **The analysis part of `+ska-poke` is monotone in `+register-fast`**: whatever it returns at `env`, it returns at
`env` with a `+register-fast` that returns wherever that of `env` does. -/
theorem skaPoke_rfLe (env : Env R) {rf' : Sock → Sock → R → Option (Bool × R)} (h : RfLe env.registerFast rf')
    (n : Nat) (root : Ident) (memo : Memo M) (reg : R) :
    OLe (skaPoke env n root memo reg) (skaPoke (env.withRf rf') n root memo reg) := by
  unfold skaPoke
  exact OLe.bind (skaCallgraph_rfLe env h _ _ _ _) fun gr => OLe.refl _

end Ana
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Ana.rfStep
#print axioms Formalization.SkaModel.Ana.skaPoke_rfLe
