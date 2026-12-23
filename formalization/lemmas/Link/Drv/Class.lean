import lemmas.Link.Drv.GrowK
import lemmas.Link.Drv.GrowDem

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The compile of a class on the model's side, cut at the member step (track DRV, run two)

`Drv.compileScc` (`lemmas/Fin/FinEnvDef.lean`) threads ONE cache through the members: it reads the straights and
the sure needs of the callees outside the class in it, and writes the sure needs of the members into it.  The
Nock's cache also GROWS between two member steps (the compiles on demand of `+callee-compiled`), so the member
step of the closing induction cannot be stated on that one cache.  Here the compile of a class is written a
second time, as a TWIN that takes the outer cache `C` as an environment it only reads and keeps the running sure
needs of the members in its own state (`run`); the cache a member step reads is `over run C`.

* `sweepS`, `doneS`: `member` in a sweep and at `%done` on the twin's state; `sweepMember_over`,
  `doneMember_over`: the model's member steps at the cache `over run C` are the twins (by unfolding).
* `mayOneE`, `sweepOneE`, `sweepLoopE`, `finalOneE`, `finalE`, `sccE`: the passes, word for word as
  `Drv.mayOne`, `Drv.sweepOne`, `Drv.sweepLoop`, `Drv.finalOne`, `Drv.final` and the miss branch of
  `Drv.compileScc`, with no log.
* **`compileScc_twin`**: at a cache without the class, `Drv.compileScc T fuel scc order C log` returns exactly
  where `sccE T fuel scc order C` does, with the same straights, and its cache is `classEnd C` of the twin's
  product (`C` with the sure needs of the run and the straights made).  The log plays no part.
* The twins are monotone in the cache (`CacheLe X`, `scc ⊆ X`): `sweepS_mono` .. `sweepLoopE_mono`.
* **`armGrowK_class`**: an arm's theorem (`ArmGrowK`, `GrowK.lean`) for each member step gives one for the
  class.  The Nock's side is abstract: an invariant per pass and the steps between the passes.
* **`dem_miss_of_grow`**, **`dem_of_class`**: the `GrowK` of the class twin at the end `cn` of a chain `DemL` of
  compiles on demand IS TOT's `Dem.miss` (`lemmas/Total/DemBridge.lean`): the first half is "the compile returns
  under `cn`", the second half the clause "asked".
* `growLaws_cache`: the laws of `Grow.lean` at the order `CacheLe X` of caches, with the clause NAMED.
* `rDem_one`, `armGrowK_leaf`: the leaf of the induction, one compile on demand at a read of a need.

No model of the compiler is opened: the member steps are used through `Drv.sweepMember`, `Drv.doneMember` and
TOT's `sweepMember_le`, `doneMember_le`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total

/-! ## Two folds in `Option` that agree through a view -/

theorem map_sim_bind {α α' β β' γ δ : Type} {A : Option α} {A' : Option α'} {er : α → γ} {emb : α' → γ}
    (h : A.map er = A'.map emb) {f : α → Option β} {f' : α' → Option β'} {k : β → δ} {k' : β' → δ}
    (hf : ∀ a a', er a = emb a' → (f a).map k = (f' a').map k') :
    (A.bind f).map k = (A'.bind f').map k' := by
  cases A with
  | none =>
    cases A' with
    | none => rfl
    | some a' => simp at h
  | some a =>
    cases A' with
    | none => simp at h
    | some a' => exact hf a a' (Option.some.inj h)

theorem map_sim_map {α α' γ δ : Type} {A : Option α} {A' : Option α'} {er : α → γ} {emb : α' → γ}
    (h : A.map er = A'.map emb) {k : α → δ} {k' : α' → δ} (hk : ∀ a a', er a = emb a' → k a = k' a') :
    A.map k = A'.map k' := by
  cases A with
  | none =>
    cases A' with
    | none => rfl
    | some a' => simp at h
  | some a =>
    cases A' with
    | none => simp at h
    | some a' => exact congrArg some (hk a a' (Option.some.inj h))

/-- Two folds whose steps agree through a view agree through it. -/
theorem foldlM_sim {σ σ' γ β : Type} (er : σ → γ) (emb : σ' → γ) {f : σ → β → Option σ}
    {g : σ' → β → Option σ'} :
    ∀ (l : List β), (∀ b ∈ l, ∀ x y, er x = emb y → (f x b).map er = (g y b).map emb) →
      ∀ x y, er x = emb y → (l.foldlM f x).map er = (l.foldlM g y).map emb
  | [], _, x, y, h => congrArg some h
  | b :: l, hs, x, y, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind]
    exact map_sim_bind (hs b List.mem_cons_self x y h) (fun a a' ha =>
      foldlM_sim er emb l (fun b hb => hs b (List.mem_cons_of_mem _ hb)) a a' ha)

theorem ite_map_sim {α α' γ : Type} {d : Bool} {x : α} {y : α'} {A : Option α} {A' : Option α'} {er : α → γ}
    {emb : α' → γ} (h1 : er x = emb y) (h2 : A.map er = A'.map emb) :
    (if d then some x else A).map er = (if d then some y else A').map emb := by
  cases d with
  | false => exact h2
  | true => exact congrArg some h1

theorem ite_mono {α : Type} {d : Bool} {a : α} {A A' : Option α} {r : α} (h : A = some r → A' = some r)
    (h1 : (if d then some a else A) = some r) : (if d then some a else A') = some r := by
  cases d with
  | false => exact h h1
  | true => exact h1

theorem monoK_map {ε σ ρ ρ' : Type} {Le : ε → ε → Prop} {p : ε → σ → Option ρ} (hp : MonoK Le p) (k : ρ → ρ') :
    MonoK Le (fun e s => (p e s).map k) := by
  intro e e' hl g r h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
  show (p e' g).map k = some (k z)
  rw [hp e e' hl g z hz]
  rfl

/-! ## The twins -/

/-- **The cache a member step reads**: the outer cache `C` with the running sure needs of the members in front. -/
def over (run : Drv.Tbl NeedOrd) (C : Drv.Cache) : Drv.Cache := { C with sure := run ++ C.sure }

/-- The state of a sweep of the twin: `map-local` and the running sure needs. -/
abbrev ESw := Drv.Tbl NeedOrd × Drv.Tbl NeedOrd

/-- The state of the final pass of the twin: `map-local`, the straights made, the running sure needs. -/
abbrev EFin := Drv.Tbl NeedOrd × Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd

/-- **`member` in a sweep, on the twin's state.** -/
def sweepS (T : Drv.Tab) (scc : List Bell) (must keep : Bool) (top : Drv.Tbl NeedOrd) (b : Bell) (C : Drv.Cache)
    (x : ESw) : Option (SweepOut × ESw) :=
  (Drv.sweepMember T scc must keep top b x.1 (over x.2 C)).map fun r => (r.1, r.2.1, Drv.put x.2 b r.1.sur)

/-- **`member` at `%done`, on the twin's state.** -/
def doneS (T : Drv.Tab) (scc : List Bell) (keep : Bool) (b : Bell) (C : Drv.Cache) (x : ESw) :
    Option (MemOut TM × ESw) :=
  (Drv.doneMember T scc keep b x.1 (over x.2 C)).map fun r => (r.1, r.2.1, Drv.put x.2 b r.1.sur)

/-- The model's member step in a sweep, at the cache `over run C`, is the twin. -/
theorem sweepMember_over (T : Drv.Tab) (scc : List Bell) (must keep : Bool) (top : Drv.Tbl NeedOrd) (b : Bell)
    (C : Drv.Cache) (ml run : Drv.Tbl NeedOrd) :
    Drv.sweepMember T scc must keep top b ml (over run C) =
      (sweepS T scc must keep top b C (ml, run)).map fun r => (r.1, r.2.1, over r.2.2 C) := by
  unfold sweepS Drv.sweepMember
  cases T.inl b with
  | none => rfl
  | some nm =>
    simp only [Option.bind_some, Option.map_map]
    rfl

/-- The model's member step at `%done`, at the cache `over run C`, is the twin. -/
theorem doneMember_over (T : Drv.Tab) (scc : List Bell) (keep : Bool) (b : Bell) (C : Drv.Cache)
    (ml run : Drv.Tbl NeedOrd) :
    Drv.doneMember T scc keep b ml (over run C) =
      (doneS T scc keep b C (ml, run)).map fun r => (r.1, r.2.1, over r.2.2 C) := by
  unfold doneS Drv.doneMember
  cases T.inl b with
  | none => rfl
  | some nm =>
    simp only [Option.bind_some, Option.map_map]
    rfl

/-- One member of the `%may` sweep (`Drv.mayOne`). -/
def mayOneE (T : Drv.Tab) (scc : List Bell) (C : Drv.Cache) (x : ESw) (b : Bell) : Option ESw :=
  (sweepS T scc false false [] b C x).map fun r => r.2

/-- One member of a `%must` sweep (`Drv.sweepOne`). -/
def sweepOneE (T : Drv.Tab) (scc : List Bell) (top : Drv.Tbl NeedOrd) (C : Drv.Cache) (x : Drv.Tick × ESw)
    (b : Bell) : Option (Drv.Tick × ESw) :=
  let st := x.1
  let dirty : Bool := match Drv.get st.ran b with
    | Option.none => true
    | some r => (Drv.kids T scc b).any fun k => decide (r ≤ (Drv.get st.chg k).getD 0)
  if !dirty then some x else
  let t := st.tick + 1
  let free : Bool := match Drv.get st.ran b with
    | Option.none => true
    | some l => decide (l ≤ st.ned)
  (sweepS T scc true (!free) top b C x.2).map fun r =>
    let nee : Bool := match Drv.get x.2.1 b with
      | Option.none => true
      | some n => n != r.1.need
    (⟨true, t, if nee then t else st.ned, Drv.put st.ran b t, if r.1.chg then Drv.put st.chg b t else st.chg⟩, r.2)

/-- The sweep loop (`Drv.sweepLoop`). -/
def sweepLoopE (T : Drv.Tab) (scc order : List Bell) (top : Drv.Tbl NeedOrd) (C : Drv.Cache) :
    Nat → Drv.Tick → ESw → Option ESw
  | 0, _, _ => Option.none
  | k + 1, st, x =>
    (order.foldlM (sweepOneE T scc top C) (st, x)).bind fun r =>
      if !r.1.any then some x else sweepLoopE T scc order top C k { r.1 with any := false } r.2

/-- One member of the final pass (`Drv.finalOne`). -/
def finalOneE (T : Drv.Tab) (scc : List Bell) (keep : Bool) (C : Drv.Cache) (x : EFin) (b : Bell) : Option EFin :=
  (doneS T scc keep b C (x.1, x.2.2)).map fun r => (r.2.1, Drv.put x.2.1 b r.1.str, r.2.2)

/-- The final pass (`Drv.final`): the straights made and the running sure needs. -/
def finalE (T : Drv.Tab) (scc : List Bell) (keep : Bool) (C : Drv.Cache) (x : ESw) :
    Option (Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd) :=
  (scc.foldlM (finalOneE T scc keep C) (x.1, [], x.2)).map fun r => (r.2.1, r.2.2)

/-- **The compile of a class that is not in the cache** (the miss branch of `Drv.compileScc`), reading the outer
cache `C`: the straights made and the sure needs of the members. -/
def sccE (T : Drv.Tab) (fuel : Nat) (scc order : List Bell) (C : Drv.Cache) :
    Option (Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd) :=
  if Drv.alone T scc then finalE T scc false C ([], [])
  else
    (order.foldlM (mayOneE T scc C) ([], [])).bind fun m =>
      (sweepLoopE T scc order m.1 C fuel ⟨false, 0, 0, [], []⟩ ([], m.2)).bind fun x => finalE T scc true C x

/-- **The cache behind the compile of a class**: the outer cache with the sure needs of the run and the straights
made. -/
def classEnd (C : Drv.Cache) (r : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd) : Drv.Cache :=
  { over r.2 C with nary := r.1 ++ C.nary }

/-! ## The twins are the model's passes -/

/-- The view of a sweep state of the model: no log. -/
def erSw (x : Drv.SwSt) : Drv.Tbl NeedOrd × Drv.Cache := (x.1, x.2.1)

/-- The view of a sweep state of the twin under the outer cache. -/
def embSw (C : Drv.Cache) (y : ESw) : Drv.Tbl NeedOrd × Drv.Cache := (y.1, over y.2 C)

def erTk (x : Drv.Tick × Drv.SwSt) : Drv.Tick × Drv.Tbl NeedOrd × Drv.Cache := (x.1, x.2.1, x.2.2.1)

def embTk (C : Drv.Cache) (y : Drv.Tick × ESw) : Drv.Tick × Drv.Tbl NeedOrd × Drv.Cache :=
  (y.1, y.2.1, over y.2.2 C)

def erFin (x : Drv.FinSt) : Drv.Tbl NeedOrd × Drv.Tbl (Straight TM) × Drv.Cache := (x.1, x.2.1, x.2.2.1)

def embFin (C : Drv.Cache) (y : EFin) : Drv.Tbl NeedOrd × Drv.Tbl (Straight TM) × Drv.Cache :=
  (y.1, y.2.1, over y.2.2 C)

theorem mayOne_twin (T : Drv.Tab) (scc : List Bell) (C : Drv.Cache) (x : Drv.SwSt) (y : ESw) (b : Bell)
    (h : erSw x = embSw C y) : (Drv.mayOne T scc x b).map erSw = (mayOneE T scc C y b).map (embSw C) := by
  obtain ⟨ml, c, log⟩ := x
  obtain ⟨ml', run⟩ := y
  have h1 : ml = ml' := congrArg (·.1) h
  have h2 : c = over run C := congrArg (·.2) h
  subst h1 h2
  unfold Drv.mayOne mayOneE
  dsimp only
  rw [sweepMember_over]
  simp only [Option.map_map]
  rfl

theorem sweepOne_twin (T : Drv.Tab) (scc : List Bell) (top : Drv.Tbl NeedOrd) (C : Drv.Cache)
    (x : Drv.Tick × Drv.SwSt) (y : Drv.Tick × ESw) (b : Bell) (h : erTk x = embTk C y) :
    (Drv.sweepOne T scc top x b).map erTk = (sweepOneE T scc top C y b).map (embTk C) := by
  obtain ⟨st, ml, c, log⟩ := x
  obtain ⟨st', ml', run⟩ := y
  have h1 : st = st' := congrArg (·.1) h
  have h2 : ml = ml' := congrArg (·.2.1) h
  have h3 : c = over run C := congrArg (·.2.2) h
  subst h1 h2 h3
  unfold Drv.sweepOne sweepOneE
  dsimp only
  refine ite_map_sim rfl ?_
  rw [sweepMember_over]
  simp only [Option.map_map]
  rfl

theorem finalOne_twin (T : Drv.Tab) (scc : List Bell) (keep : Bool) (C : Drv.Cache) (x : Drv.FinSt) (y : EFin)
    (b : Bell) (h : erFin x = embFin C y) :
    (Drv.finalOne T scc keep x b).map erFin = (finalOneE T scc keep C y b).map (embFin C) := by
  obtain ⟨ml, fin, c, log⟩ := x
  obtain ⟨ml', fin', run⟩ := y
  have h1 : ml = ml' := congrArg (·.1) h
  have h2 : fin = fin' := congrArg (·.2.1) h
  have h3 : c = over run C := congrArg (·.2.2) h
  subst h1 h2 h3
  unfold Drv.finalOne finalOneE
  dsimp only
  rw [doneMember_over]
  simp only [Option.map_map]
  rfl

theorem sweepLoop_twin (T : Drv.Tab) (scc order : List Bell) (top : Drv.Tbl NeedOrd) (C : Drv.Cache) :
    ∀ (k : Nat) (st : Drv.Tick) (x : Drv.SwSt) (y : ESw), erSw x = embSw C y →
      (Drv.sweepLoop T scc order top k st x).map erSw = (sweepLoopE T scc order top C k st y).map (embSw C)
  | 0, _, _, _, _ => rfl
  | k + 1, st, x, y, h => by
    rw [Drv.sweepLoop, sweepLoopE]
    refine map_sim_bind (er := erTk) (emb := embTk C)
      (foldlM_sim erTk (embTk C) order (fun b _ x y hxy => sweepOne_twin T scc top C x y b hxy) (st, x) (st, y)
        (congrArg (fun p => (st, p)) h)) ?_
    intro r r' hr
    have e1 : r.1 = r'.1 := congrArg (·.1) hr
    have e2 : erSw r.2 = embSw C r'.2 := congrArg (·.2) hr
    rw [e1]
    by_cases ha : (!r'.1.any) = true
    · rw [if_pos ha, if_pos ha]
      exact congrArg some h
    · rw [if_neg ha, if_neg ha]
      exact sweepLoop_twin T scc order top C k _ r.2 r'.2 e2

theorem final_twin (T : Drv.Tab) (scc : List Bell) (keep : Bool) (C : Drv.Cache) (ml run : Drv.Tbl NeedOrd)
    (log : List Drv.Ev) :
    (Drv.final T scc keep ml (over run C) log).map (fun r => (r.1, r.2.1)) =
      (finalE T scc keep C (ml, run)).map fun r => (r.1, classEnd C r) := by
  unfold Drv.final finalE
  have h := foldlM_sim erFin (embFin C) scc (fun b _ x y hxy => finalOne_twin T scc keep C x y b hxy)
    (ml, [], over run C, log) (ml, [], run) rfl
  rw [Option.map_map, Option.map_map]
  refine map_sim_map h ?_
  intro a a' ha
  obtain ⟨ml1, fin1, c1, log1⟩ := a
  obtain ⟨ml2, fin2, run2⟩ := a'
  have h2 : fin1 = fin2 := congrArg (·.2.1) ha
  have h3 : c1 = over run2 C := congrArg (·.2.2) ha
  subst h2 h3
  rfl

/-- **The compile of a class at a cache without it is the twin**: it returns where the twin does, with the same
straights, and leaves `classEnd C` of the twin's product.  The log plays no part. -/
theorem compileScc_twin (T : Drv.Tab) (fuel : Nat) (scc order : List Bell) (C : Drv.Cache)
    (hmiss : (scc.all fun b => (Drv.get C.nary b).isSome) = false) (log : List Drv.Ev) :
    (Drv.compileScc T fuel scc order C log).map (fun r => (r.1, r.2.1)) =
      (sccE T fuel scc order C).map fun r => (r.1, classEnd C r) := by
  unfold Drv.compileScc sccE
  rw [if_neg (by rw [hmiss]; exact Bool.false_ne_true)]
  by_cases ha : Drv.alone T scc = true
  · rw [if_pos ha, if_pos ha]
    exact final_twin T scc false C [] [] log
  · rw [if_neg ha, if_neg ha]
    refine map_sim_bind (er := erSw) (emb := embSw C)
      (foldlM_sim erSw (embSw C) order (fun b _ x y hxy => mayOne_twin T scc C x y b hxy) ([], C, log) ([], [])
        rfl) ?_
    intro m m' hm
    have e1 : m.1 = m'.1 := congrArg (·.1) hm
    have e2 : m.2.1 = over m'.2 C := congrArg (·.2) hm
    rw [e1]
    refine map_sim_bind (er := erSw) (emb := embSw C)
      (sweepLoop_twin T scc order m'.1 C fuel _ ([], m.2.1, m.2.2) ([], m'.2) (congrArg (fun p => ([], p)) e2)) ?_
    intro x x' hx
    have e3 : x.1 = x'.1 := congrArg (·.1) hx
    have e4 : x.2.1 = over x'.2 C := congrArg (·.2) hx
    rw [e3, e4]
    exact final_twin T scc true C x'.1 x'.2 x.2.2

/-- The compile at a cache without the class returns nowhere where the twin does not. -/
theorem compileScc_none (T : Drv.Tab) (fuel : Nat) (scc order : List Bell) (C : Drv.Cache)
    (hmiss : (scc.all fun b => (Drv.get C.nary b).isSome) = false) (log : List Drv.Ev)
    (h : sccE T fuel scc order C = Option.none) : Drv.compileScc T fuel scc order C log = Option.none := by
  have e := compileScc_twin T fuel scc order C hmiss log
  rw [h] at e
  exact Option.map_eq_none_iff.mp e

/-- Where the twin returns, the compile returns the same straights and leaves `classEnd`. -/
theorem compileScc_some (T : Drv.Tab) (fuel : Nat) (scc order : List Bell) (C : Drv.Cache)
    (hmiss : (scc.all fun b => (Drv.get C.nary b).isSome) = false) (log : List Drv.Ev)
    {r : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd} (h : sccE T fuel scc order C = some r) :
    ∃ r', Drv.compileScc T fuel scc order C log = some r' ∧ r'.1 = r.1 ∧ r'.2.1 = classEnd C r := by
  have e := compileScc_twin T fuel scc order C hmiss log
  rw [h] at e
  obtain ⟨r', hr', e'⟩ := Option.map_eq_some_iff.mp e
  exact ⟨r', hr', congrArg (·.1) e', congrArg (·.2) e'⟩

/-! ## The twins are monotone in the outer cache -/

section Mono

variable {T : Drv.Tab} {scc X : List Bell}

theorem over_le {C C' : Drv.Cache} (h : CacheLe X C C') (run : Drv.Tbl NeedOrd) :
    CacheLe X (over run C) (over run C') :=
  ⟨h.1, fun b hb => by
    show Drv.get (run ++ C'.sure) b = Drv.get (run ++ C.sure) b
    rw [Total.get_append, Total.get_append, h.2 b hb]⟩

theorem sweepS_mono (hsub : ∀ b ∈ scc, b ∈ X) {must keep : Bool} {top : Drv.Tbl NeedOrd} {b : Bell}
    (hb : b ∈ scc) : MonoK (CacheLe X) (fun C x => sweepS T scc must keep top b C x) := by
  intro C C' hl x r h
  have h' : (Drv.sweepMember T scc must keep top b x.1 (over x.2 C)).map
      (fun r => (r.1, r.2.1, Drv.put x.2 b r.1.sur)) = some r := h
  obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.mp h'
  show (Drv.sweepMember T scc must keep top b x.1 (over x.2 C')).map _ = _
  rw [(sweepMember_le (over_le hl x.2) hsub hb h0).1]
  rfl

theorem doneS_mono (hsub : ∀ b ∈ scc, b ∈ X) {keep : Bool} {b : Bell} (hb : b ∈ scc) :
    MonoK (CacheLe X) (fun C x => doneS T scc keep b C x) := by
  intro C C' hl x r h
  have h' : (Drv.doneMember T scc keep b x.1 (over x.2 C)).map
      (fun r => (r.1, r.2.1, Drv.put x.2 b r.1.sur)) = some r := h
  obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.mp h'
  show (Drv.doneMember T scc keep b x.1 (over x.2 C')).map _ = _
  rw [(doneMember_le (over_le hl x.2) hsub hb h0).1]
  rfl

theorem mayOneE_mono (hsub : ∀ b ∈ scc, b ∈ X) {b : Bell} (hb : b ∈ scc) :
    MonoK (CacheLe X) (fun C x => mayOneE T scc C x b) :=
  monoK_map (sweepS_mono hsub hb) _

theorem sweepOneE_mono (hsub : ∀ b ∈ scc, b ∈ X) {top : Drv.Tbl NeedOrd} {b : Bell} (hb : b ∈ scc) :
    MonoK (CacheLe X) (fun C x => sweepOneE T scc top C x b) := by
  intro C C' hl x r h
  have h' : sweepOneE T scc top C x b = some r := h
  show sweepOneE T scc top C' x b = some r
  unfold sweepOneE at h' ⊢
  dsimp only at h' ⊢
  refine ite_mono (fun hr => ?_) h'
  exact monoK_map (sweepS_mono hsub hb) _ C C' hl x.2 r hr

theorem finalOneE_mono (hsub : ∀ b ∈ scc, b ∈ X) {keep : Bool} {b : Bell} (hb : b ∈ scc) :
    MonoK (CacheLe X) (fun C x => finalOneE T scc keep C x b) := by
  intro C C' hl x r h
  exact monoK_map (doneS_mono hsub hb) _ C C' hl (x.1, x.2.2) r h

theorem sweepLoopE_mono (hsub : ∀ b ∈ scc, b ∈ X) {order : List Bell} (hord : ∀ b ∈ order, b ∈ scc)
    {top : Drv.Tbl NeedOrd} :
    ∀ k, MonoK (CacheLe X) (fun C (p : Drv.Tick × ESw) => sweepLoopE T scc order top C k p.1 p.2)
  | 0 => fun C C' hl p r h => by
    have h' : sweepLoopE T scc order top C 0 p.1 p.2 = some r := h
    rw [sweepLoopE] at h'
    cases h'
  | k + 1 => by
    intro C C' hl p r h
    have h' : sweepLoopE T scc order top C (k + 1) p.1 p.2 = some r := h
    show sweepLoopE T scc order top C' (k + 1) p.1 p.2 = some r
    rw [sweepLoopE] at h' ⊢
    obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.mp h'
    have hz' : order.foldlM (sweepOneE T scc top C') (p.1, p.2) = some z :=
      monoK_foldlM (fun C x b => sweepOneE T scc top C x b) order
        (fun b hb => sweepOneE_mono hsub (hord b hb)) C C' hl _ z hz
    refine Option.bind_eq_some_iff.mpr ⟨z, hz', ?_⟩
    try dsimp only at hy ⊢
    by_cases ha : (!z.1.any) = true
    · rw [if_pos ha] at hy ⊢
      exact hy
    · rw [if_neg ha] at hy ⊢
      exact sweepLoopE_mono hsub hord k C C' hl ({ z.1 with any := false }, z.2) r hy

theorem finalE_mono (hsub : ∀ b ∈ scc, b ∈ X) {keep : Bool} :
    MonoK (CacheLe X) (fun C x => finalE T scc keep C x) := by
  intro C C' hl x r h
  exact monoK_map (monoK_foldlM (fun C x b => finalOneE T scc keep C x b) scc
    (fun b hb => finalOneE_mono hsub hb)) _ C C' hl (x.1, [], x.2) r h

end Mono

/-! ## An arm's theorem per member step gives one for the class -/

section ClassGrow

variable {κ : Type} {R : κ → List Bell → κ → Prop} {P : κ → Prop} {E : κ → Drv.Cache}
  {B : List Bell → κ → Drv.Cache → Prop} {T : Drv.Tab} {scc X order : List Bell}

/-- **The final pass.**  `IF` is the Nock's side between two members of the pass. -/
theorem armGrowK_final (L : GrowLaws (CacheLe X) R E B) (hsub : ∀ b ∈ scc, b ∈ X) (V : Drv.Cache)
    (IF : EFin → κ → Prop) (keep : Bool)
    (hF : ∀ b ∈ scc, ∀ x y c, finalOneE T scc keep V x b = some y → P c → IF x c →
      ArmGrowK R P E B (fun C x => finalOneE T scc keep C x b) x c y (IF y))
    (x : ESw) (r : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd) (c : κ) (h : finalE T scc keep V x = some r)
    (hP : P c) (hI : IF (x.1, [], x.2) c) :
    ArmGrowK R P E B (fun C x => finalE T scc keep C x) x c r (fun c' => ∃ y, IF y c' ∧ r = (y.2.1, y.2.2)) := by
  have h' : (scc.foldlM (finalOneE T scc keep V) (x.1, [], x.2)).map (fun r => (r.2.1, r.2.2)) = some r := h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h'
  have h1 := armGrowK_foldlM L (fun C x b => finalOneE T scc keep C x b) V IF scc
    (fun b hb => finalOneE_mono hsub hb) hF (x.1, [], x.2) y c hy hP hI
  have h2 := (h1.map (fun r : EFin => (r.2.1, r.2.2))).run (run' := fun c' => ∃ y', IF y' c' ∧
    (y.2.1, y.2.2) = (y'.2.1, y'.2.2)) (fun c' _ hc' => ⟨y, hc', rfl⟩)
  exact (ArmGrowK.pre (g := x) (fun x : ESw => ((x.1, [], x.2) : EFin)) h2).congr (fun e => rfl)

/-- **The sweep loop.**  `IH st x`: the Nock at the head of the loop; `IS x r`: inside the roll of a sweep that
started from `x`; `IE x`: behind the loop, which hands the state `x` of the last sweep's start to the final
pass. -/
theorem armGrowK_sweepLoop (L : GrowLaws (CacheLe X) R E B) (hsub : ∀ b ∈ scc, b ∈ X)
    (hord : ∀ b ∈ order, b ∈ scc) (V : Drv.Cache) (top : Drv.Tbl NeedOrd)
    (IH : Drv.Tick → ESw → κ → Prop) (IS : ESw → Drv.Tick × ESw → κ → Prop) (IE : ESw → κ → Prop)
    (hS : ∀ x0, ∀ b ∈ order, ∀ x y c, sweepOneE T scc top V x b = some y → P c → IS x0 x c →
      ArmGrowK R P E B (fun C x => sweepOneE T scc top C x b) x c y (IS x0 y))
    (g4 : ∀ st x c, P c → IH st x c → IS x (st, x) c)
    (g5 : ∀ x r c, P c → IS x r c → r.1.any = false → IE x c)
    (g6 : ∀ x r c, P c → IS x r c → r.1.any = true → IH { r.1 with any := false } r.2 c) :
    ∀ (k : Nat) (st : Drv.Tick) (x y : ESw) (c : κ), sweepLoopE T scc order top V k st x = some y → P c →
      IH st x c →
      ArmGrowK R P E B (fun C (p : Drv.Tick × ESw) => sweepLoopE T scc order top C k p.1 p.2) (st, x) c y (IE y)
  | 0, st, x, y, c, h, _, _ => by
    rw [sweepLoopE] at h
    cases h
  | k + 1, st, x, y, c, h, hP, hI => by
    rw [sweepLoopE] at h
    obtain ⟨r, hr, hy⟩ := Option.bind_eq_some_iff.mp h
    try dsimp only at hy
    have h1 := armGrowK_foldlM L (fun C x b => sweepOneE T scc top C x b) V (IS x) order
      (fun b hb => sweepOneE_mono hsub (hord b hb)) (hS x) (st, x) r c hr hP (g4 st x c hP hI)
    have h2 : ∀ c1, P c1 → IS x r c1 →
        ArmGrowK R P E B (fun C (r : Drv.Tick × ESw) =>
          if !r.1.any then some x else sweepLoopE T scc order top C k { r.1 with any := false } r.2)
          r c1 y (IE y) := by
      intro c1 hP1 hI1
      by_cases ha : (!r.1.any) = true
      · rw [if_pos ha] at hy
        cases hy
        refine (armGrowK_const L (m := fun _ : Drv.Tick × ESw => some x) hP1 rfl
          (g5 x r c1 hP1 hI1 (by simpa using ha))).congr (fun e => ?_)
        try dsimp only
        rw [if_pos ha]
      · rw [if_neg ha] at hy
        have h3 := armGrowK_sweepLoop L hsub hord V top IH IS IE hS g4 g5 g6 k { r.1 with any := false } r.2 y c1
          hy hP1 (g6 x r c1 hP1 hI1 (by simpa using ha))
        refine (ArmGrowK.pre (g := r) (fun r : Drv.Tick × ESw => (({ r.1 with any := false }, r.2) :
          Drv.Tick × ESw)) h3).congr (fun e => ?_)
        try dsimp only
        rw [if_neg ha]
    have h4 := armGrowK_bind L (monoK_foldlM (fun C x b => sweepOneE T scc top C x b) order
      (fun b hb => sweepOneE_mono hsub (hord b hb))) h1 h2
    refine h4.congr (fun e => ?_)
    try dsimp only
    rw [sweepLoopE]

/-- **The class.**  An arm's theorem for each member step, where the twin returns under the driving cache `V`,
gives one for the compile of the class.  The Nock's side: `I0` at the entry (behind the miss test, `kids` and
`done`), `IM` in the `%may` roll, `IH` / `IS` at the head of the sweep loop and in its roll, `IF` in the final
pass, `IEnd` at the end; `g1` to `g7` are the Nock's steps between them, which keep the cache. -/
theorem armGrowK_class (L : GrowLaws (CacheLe X) R E B) (hsub : ∀ b ∈ scc, b ∈ X)
    (hord : ∀ b ∈ order, b ∈ scc) (V : Drv.Cache) (fuel : Nat)
    (I0 : κ → Prop) (IM : ESw → κ → Prop) (IH : Drv.Tbl NeedOrd → Drv.Tick → ESw → κ → Prop)
    (IS : Drv.Tbl NeedOrd → ESw → Drv.Tick × ESw → κ → Prop) (IF : Bool → EFin → κ → Prop)
    (IEnd : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd → κ → Prop)
    (hM : ∀ b ∈ order, ∀ x y c, mayOneE T scc V x b = some y → P c → IM x c →
      ArmGrowK R P E B (fun C x => mayOneE T scc C x b) x c y (IM y))
    (hS : ∀ top x0, ∀ b ∈ order, ∀ x y c, sweepOneE T scc top V x b = some y → P c → IS top x0 x c →
      ArmGrowK R P E B (fun C x => sweepOneE T scc top C x b) x c y (IS top x0 y))
    (hF : ∀ keep, ∀ b ∈ scc, ∀ x y c, finalOneE T scc keep V x b = some y → P c → IF keep x c →
      ArmGrowK R P E B (fun C x => finalOneE T scc keep C x b) x c y (IF keep y))
    (g1 : ∀ c, P c → I0 c → Drv.alone T scc = true → IF false ([], [], []) c)
    (g2 : ∀ c, P c → I0 c → ¬ Drv.alone T scc = true → IM ([], []) c)
    (g3 : ∀ m c, P c → IM m c → IH m.1 ⟨false, 0, 0, [], []⟩ ([], m.2) c)
    (g4 : ∀ top st x c, P c → IH top st x c → IS top x (st, x) c)
    (g5 : ∀ top x r c, P c → IS top x r c → r.1.any = false → IF true (x.1, [], x.2) c)
    (g6 : ∀ top x r c, P c → IS top x r c → r.1.any = true → IH top { r.1 with any := false } r.2 c)
    (g7 : ∀ keep y c, P c → IF keep y c → IEnd (y.2.1, y.2.2) c)
    (r : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd) (c : κ) (h : sccE T fuel scc order V = some r) (hP : P c)
    (h0 : I0 c) :
    ArmGrowK R P E B (fun C (_ : Unit) => sccE T fuel scc order C) () c r (IEnd r) := by
  unfold sccE at h
  by_cases ha : Drv.alone T scc = true
  · rw [if_pos ha] at h
    have h1 := (armGrowK_final L hsub V (IF false) false (hF false) ([], []) r c h hP (g1 c hP h0 ha)).run
      (run' := IEnd r) (fun c' hP' hc' => by
        obtain ⟨y, hy, e⟩ := hc'
        rw [e]
        exact g7 false y c' hP' hy)
    refine (ArmGrowK.pre (g := ()) (fun _ : Unit => (([], []) : ESw)) h1).congr (fun e => ?_)
    try dsimp only
    unfold sccE
    rw [if_pos ha]
  · rw [if_neg ha] at h
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
    try dsimp only at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    try dsimp only at h
    have hMay := armGrowK_foldlM L (fun C x b => mayOneE T scc C x b) V IM order
      (fun b hb => mayOneE_mono hsub (hord b hb)) hM ([], []) m c hm hP (g2 c hP h0 ha)
    have hrest : ∀ c1, P c1 → IM m c1 →
        ArmGrowK R P E B (fun C (m : ESw) =>
          (sweepLoopE T scc order m.1 C fuel ⟨false, 0, 0, [], []⟩ ([], m.2)).bind fun x =>
            finalE T scc true C x) m c1 r (IEnd r) := by
      intro c1 hP1 hI1
      have hLoop := armGrowK_sweepLoop L hsub hord V m.1 (IH m.1) (IS m.1)
        (fun x c => IF true (x.1, [], x.2) c) (hS m.1) (g4 m.1) (g5 m.1) (g6 m.1) fuel ⟨false, 0, 0, [], []⟩
        ([], m.2) x c1 hx hP1 (g3 m c1 hP1 hI1)
      have hb := armGrowK_bind L (sweepLoopE_mono hsub hord fuel) hLoop (fun c2 hP2 hI2 =>
        (armGrowK_final L hsub V (IF true) true (hF true) x r c2 h hP2 hI2).run (run' := IEnd r)
          (fun c' hP' hc' => by
            obtain ⟨y, hy, e⟩ := hc'
            rw [e]
            exact g7 true y c' hP' hy))
      exact (ArmGrowK.pre (g := m) (fun m : ESw => (((⟨false, 0, 0, [], []⟩ : Drv.Tick), ([], m.2)) :
        Drv.Tick × ESw)) hb).congr (fun e => rfl)
    have hall := armGrowK_bind L (monoK_foldlM (fun C x b => mayOneE T scc C x b) order
      (fun b hb => mayOneE_mono hsub (hord b hb))) hMay hrest
    refine (ArmGrowK.pre (g := ()) (fun _ : Unit => (([], []) : ESw)) hall).congr (fun e => ?_)
    try dsimp only
    unfold sccE
    rw [if_neg ha]

end ClassGrow

/-! ## The class twin against `Dem.miss` -/

/-- The need of a bell in a cache (`need.u.s` of `+callee-compiled`, Hoon 4592). -/
def needN (e : Drv.Cache) (k : Bell) : Option NeedOrd := (Drv.get e.nary k).map (·.need)

theorem all_false_of_none {c : Drv.Cache} {l : List Bell} (hl : l ≠ [])
    (h : ∀ b ∈ l, Drv.get c.nary b = Option.none) : (l.all fun b => (Drv.get c.nary b).isSome) = false := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l =>
    rw [List.all_cons, h b List.mem_cons_self]
    rfl

theorem ne_nil_of_all_false {c : Drv.Cache} {l : List Bell}
    (h : (l.all fun b => (Drv.get c.nary b).isSome) = false) : l ≠ [] := by
  intro e
  rw [e] at h
  cases h

/-- **The `GrowK` of the class twin at the end of a chain of compiles on demand is `Dem.miss`.**  `cn` is the
end of the chain, a cache without the class; the twin returns `r` under it (TIGHT) and nowhere under a cache
that is above `cn` without the straight of an ask and has none (ASKED). -/
theorem dem_miss_of_grow {T : Drv.Tab} {S : Bell → List Bell × List Bell} {so : List Bell × List Bell}
    {c cn : Drv.Cache} {asks : List Bell} {fuel : Nat} {r : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd}
    (hc : (so.1.all fun b => (Drv.get c.nary b).isSome) = false)
    (hcn : ∀ b ∈ so.1, Drv.get cn.nary b = Option.none)
    (hL : DemL T S so.1 c asks cn) (hA : ∀ k ∈ asks, k ∈ asksOf T so)
    (hG : GrowK (fun C (_ : Unit) => sccE T fuel so.1 so.2 C) () cn
      (BGen so.1 (CacheLe so.1) id needN asks cn) r) :
    Dem T S c so (classEnd cn r) := by
  have hne := ne_nil_of_all_false hc
  obtain ⟨r', hr', -, e⟩ := compileScc_some T fuel so.1 so.2 cn (all_false_of_none hne hcn) [] hG.1
  rw [← e]
  refine Dem.miss asks fuel [] r' hc hL hA ?_ hr'
  intro k hk c2 log2 hle hk2 hmem
  refine compileScc_none T fuel so.1 so.2 c2 (all_false_of_none hne hmem) log2 (hG.2 c2 ?_)
  refine ⟨k, hk, cn, CacheLe.refl _ _, hle, ?_⟩
  show (Drv.get c2.nary k).map _ = Option.none
  rw [hk2]
  rfl

/-- **The laws of `Grow.lean` at the order of caches**, with the clause NAMED (`asks ⊆ A`) beside the chain. -/
theorem growLaws_cache {κ : Type} (f : κ → Drv.Cache) (T : Drv.Tab) (S : Bell → List Bell × List Bell)
    (X A : List Bell) :
    GrowLaws (CacheLe X) (fun c a c' => RDem T S X (f c) a (f c') ∧ ∀ k ∈ a, k ∈ A) f
      (fun a c' e2 => BGen X (CacheLe X) id needN a (f c') e2) :=
  (growLaws_of f T S (CacheLe X) id needN (fun _ _ _ => CacheLe.trans) (fun _ _ h => h)).and
    (fun a => ∀ k ∈ a, k ∈ A) (fun _ hk => nomatch hk) (fun a b ha hb k hk => by
      rcases List.mem_append.mp hk with h | h
      · exact ha k h
      · exact hb k h)

/-- **The class, from an arm's theorem of its twin**: the Nock's cache `c'` behind the passes, with `Dem` from
the cache at the entry to `classEnd` of it.  `P` says that no member has a straight. -/
theorem dem_of_class {κ : Type} {f : κ → Drv.Cache} {T : Drv.Tab} {S : Bell → List Bell × List Bell}
    {so : List Bell × List Bell} {P : κ → Prop} {run : κ → Prop} {c : κ} {fuel : Nat}
    {r : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd}
    (hc : (so.1.all fun b => (Drv.get (f c).nary b).isSome) = false)
    (hPn : ∀ c', P c' → ∀ b ∈ so.1, Drv.get (f c').nary b = Option.none)
    (h : ArmGrowK (fun c a c' => RDem T S so.1 (f c) a (f c') ∧ ∀ k ∈ a, k ∈ asksOf T so) P f
      (fun a c' e2 => BGen so.1 (CacheLe so.1) id needN a (f c') e2)
      (fun C (_ : Unit) => sccE T fuel so.1 so.2 C) () c r run) :
    ∃ c', P c' ∧ run c' ∧ Dem T S (f c) so (classEnd (f c') r) := by
  obtain ⟨c', asks, hR, hP, hG, hr⟩ := h
  exact ⟨c', hP, hr, dem_miss_of_grow hc (hPn c' hP) hR.1.1 hR.2 hG⟩

/-! ## The leaf: one compile on demand at a read of a need -/

/-- One compile on demand as a chain. -/
theorem rDem_one {T : Drv.Tab} {S : Bell → List Bell × List Bell} {X : List Bell} {c d d' c1 : Drv.Cache}
    {k : Bell} (hk : Drv.get c.nary k = Option.none) (hkX : k ∉ X) (hs : SameBut X c d)
    (hD : Dem T S d (S k) d') (hs' : SameBut X d' c1) (hsure : ∀ b ∈ X, Drv.get c1.sure b = Drv.get c.sure b)
    (hle : CacheLe X c c1) : RDem T S X c [k] c1 :=
  ⟨DemL.cons hk hkX hs hD hs' hsure DemL.nil, hle, fun k' hk' => by
    cases hk' with
    | head => exact hk
    | tail _ h => cases h⟩

/-- **The leaf of an arm's theorem**: a read `f` of the environment lifted into a walk, where the cache grew from
`c` to `c'` by the asks `asks`: the environment of `c'` has the value, the excluded ones do not. -/
theorem armGrowK_leaf {ε σ α κ ι : Type} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} (f : ε → Option α) (g : σ) {c c' : κ} {asks : List ι} {a : α} {run : κ → Prop}
    (hR : R c asks c') (hP : P c') (ht : f (E c') = some a) (hB : ∀ e2, B asks c' e2 → f e2 = Option.none)
    (hr : run c') :
    ArmGrowK R P E B (fun e (s : σ) => (f e).map fun v => (v, s)) g c (a, g) run := by
  refine ⟨c', asks, hR, hP, ⟨?_, fun e2 h2 => ?_⟩, hr⟩
  · show (f (E c')).map (fun v => (v, g)) = some (a, g)
    rw [ht]
    rfl
  · show (f e2).map (fun v => (v, g)) = Option.none
    rw [hB e2 h2]
    rfl

/-- At one ask the excluded caches have no need of it. -/
theorem bGen_one {X : List Bell} {k : Bell} {c' e2 : Drv.Cache}
    (h : BGen X (CacheLe X) id needN [k] c' e2) : needN e2 k = Option.none := by
  obtain ⟨k', hk', -, -, -, hn⟩ := h
  cases hk' with
  | head => exact hn
  | tail _ h => cases h

end Formalization.Link

#print axioms Formalization.Link.compileScc_twin
#print axioms Formalization.Link.sweepLoopE_mono
#print axioms Formalization.Link.armGrowK_class
#print axioms Formalization.Link.dem_miss_of_grow
#print axioms Formalization.Link.growLaws_cache
#print axioms Formalization.Link.dem_of_class
#print axioms Formalization.Link.rDem_one
#print axioms Formalization.Link.armGrowK_leaf
