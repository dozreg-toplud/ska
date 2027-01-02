import proofs.Link.Analysis.EvRegs
import proofs.Link.Library.OptSy

/-!
# `+go:ev`, one level

`EvDoor.goF` recurses on its first number.  Here a level of it is a function of the run below (`goStep`), so that the
link of each opcode is a theorem of its own, from what the arm returns where it calls itself (`GoRuns`).  What the
callees of the arm ask of their arguments is an invariant of the run (`EvOk`).
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Jug Formalization.Compiler

noncomputable section

/-- A Nock 2 on a formula from the battery of a core of the subject: that core runs. -/
def goCal2 (x y : EvVal) (st : EvSt FinMap) : EvSt FinMap :=
  match x, y with
  | EvVal.rest a, EvVal.rest e => if evBatAt a e then { st with cal := Treap.ins st.cal a } else st
  | _, _ => st

/-- A Nock 9 on a core of the subject: it runs. -/
def goCal9 (x : EvVal) (st : EvSt FinMap) : EvSt FinMap :=
  match x with
  | EvVal.rest a => { st with cal := Treap.ins st.cal a }
  | _ => st

/-- The branches of a Nock 6. -/
def goIf (run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal) (s : EvVal) (c d z : Noun) (st : EvSt FinMap) :
    EvR FinMap EvVal :=
  match z with
  | Noun.atom 0 => run s c st
  | Noun.atom 1 => run s d st
  | _ => some (EvRan.stop st.fel)

/-- A level of `+go:ev` once its step is paid for; `run` is the level below. -/
def goStep (D : EvDoor) (run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal) (s : EvVal) (f : Noun) (st : EvSt FinMap) :
    EvR FinMap EvVal :=
  match f with
  | Noun.atom _ => some (EvRan.stop st.fel)
  | Noun.cell (Noun.cell p q) t =>
    (run s (C p q) st).andThen fun h hst =>
    (run s t hst).andThen fun t tst => some (EvRan.ran (evCons h t) tst)
  | Noun.cell (Noun.atom 0) (Noun.atom b) => some (D.slot s b st)
  | Noun.cell (Noun.atom 1) c => some (EvRan.ran (EvVal.konst c) st)
  | Noun.cell (Noun.atom 2) (Noun.cell b c) =>
    (run s b st).andThen fun x xst =>
    (run s c xst).andThen fun y yst =>
    (D.real y yst true).andThen fun z zst =>
    run x z (goCal2 x y zst)
  | Noun.cell (Noun.atom 3) b =>
    (run s b st).andThen fun x xst =>
    (D.cell x xst).andThen fun c cst => some (EvRan.ran (EvVal.konst (A (if c then 0 else 1))) cst)
  | Noun.cell (Noun.atom 4) b =>
    (run s b st).andThen fun x xst =>
    (D.real x xst false).andThen fun z zst =>
    match z with
    | Noun.cell _ _ => some (EvRan.stop zst.fel)
    | Noun.atom n => some (EvRan.ran (EvVal.konst (A (n + 1))) zst)
  | Noun.cell (Noun.atom 5) (Noun.cell b c) =>
    (run s b st).andThen fun x xst =>
    (run s c xst).andThen fun y yst =>
    if x = y then some (EvRan.ran (EvVal.konst (A 0)) yst) else
    (D.shape x).bind fun sx => (D.shape y).bind fun sy =>
    if (match sx, sy with | some p, some q => p != q | _, _ => false) = true then
      some (EvRan.ran (EvVal.konst (A 1)) yst) else
    (D.real x yst false).andThen fun p pst =>
    (D.real y pst false).andThen fun q qst =>
    some (EvRan.ran (EvVal.konst (A (if p = q then 0 else 1))) qst)
  | Noun.cell (Noun.atom 6) (Noun.cell b (Noun.cell c d)) =>
    (run s b st).andThen fun x xst =>
    (D.flag x xst).andThen fun z zst =>
    goIf run s c d z zst
  | Noun.cell (Noun.atom 7) (Noun.cell b c) =>
    (run s b st).andThen fun x xst => run x c xst
  | Noun.cell (Noun.atom 8) (Noun.cell b c) =>
    (run s b st).andThen fun x xst => run (evCons x s) c xst
  | Noun.cell (Noun.atom 9) (Noun.cell (Noun.atom b) c) =>
    (run s c st).andThen fun x xst =>
    (D.jetFuel x xst).bind fun n =>
    EvR.andThen (some (D.slot x b { xst with fel := n })) fun y yst =>
    (D.real y yst true).andThen fun z zst =>
    run x z (goCal9 x zst)
  | Noun.cell (Noun.atom 10) (Noun.cell (Noun.cell (Noun.atom b) c) d) =>
    (run s c st).andThen fun x xst =>
    (run s d xst).andThen fun y yst => some (D.edit y b x yst)
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.atom b) c) =>
    if evHintRun b = false then some (EvRan.stop st.fel) else run s c st
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.cell (Noun.atom b) d) c) =>
    if evHintRun b = false then some (EvRan.stop st.fel) else
    (run s d st).andThen fun x xst => D.hint b s c (run s c) x xst
  | _ => some (EvRan.stop st.fel)

/-- A level of `+go:ev`. -/
def goTop (D : EvDoor) (run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal) (s : EvVal) (f : Noun) (st : EvSt FinMap) :
    EvR FinMap EvVal :=
  if st.fel = 0 then some (EvRan.stop 0) else goStep D run s f { st with fel := st.fel - 1 }

theorem goF_succ (D : EvDoor) (g : Nat) (s : EvVal) (f : Noun) (st : EvSt FinMap) :
    D.goF (g + 1) s f st = goTop D (D.goF g) s f st := by
  rw [EvDoor.goF.eq_def]; rfl

/-! The ways these go, each with its value as a run finds it. -/

section
variable {run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal} {r : EvRan FinMap EvVal}

theorem goCal2_cases {x y : EvVal} {z : Noun} {st : EvSt FinMap} (h : run x z (goCal2 x y st) = some r) :
    (∃ n, x = EvVal.konst n ∧ run x z st = some r) ∨ (∃ a b, x = EvVal.pair a b ∧ run x z st = some r) ∨
    (∃ a, x = EvVal.rest a ∧ ((∃ n, y = EvVal.konst n ∧ run x z st = some r) ∨
      (∃ a b, y = EvVal.pair a b ∧ run x z st = some r) ∨
      (∃ e, y = EvVal.rest e ∧ ((evBatAt a e = true ∧ run x z { st with cal := Treap.ins st.cal a } = some r) ∨
        (evBatAt a e = false ∧ run x z st = some r))))) := by
  cases x with
  | konst n => exact Or.inl ⟨n, rfl, h⟩
  | pair a b => exact Or.inr (Or.inl ⟨a, b, rfl, h⟩)
  | rest a =>
    refine Or.inr (Or.inr ⟨a, rfl, ?_⟩)
    cases y with
    | konst n => exact Or.inl ⟨n, rfl, h⟩
    | pair a b => exact Or.inr (Or.inl ⟨a, b, rfl, h⟩)
    | rest e =>
      refine Or.inr (Or.inr ⟨e, rfl, ?_⟩)
      unfold goCal2 at h
      cases hb : evBatAt a e with
      | true => simp only [hb, if_true] at h; exact Or.inl ⟨rfl, h⟩
      | false => simp only [hb, Bool.false_eq_true, if_false] at h; exact Or.inr ⟨rfl, h⟩

theorem goCal9_cases {x : EvVal} {z : Noun} {st : EvSt FinMap} (h : run x z (goCal9 x st) = some r) :
    (∃ n, x = EvVal.konst n ∧ run x z st = some r) ∨ (∃ a b, x = EvVal.pair a b ∧ run x z st = some r) ∨
    (∃ a, x = EvVal.rest a ∧ run x z { st with cal := Treap.ins st.cal a } = some r) := by
  cases x with
  | konst n => exact Or.inl ⟨n, rfl, h⟩
  | pair a b => exact Or.inr (Or.inl ⟨a, b, rfl, h⟩)
  | rest a => exact Or.inr (Or.inr ⟨a, rfl, h⟩)

theorem goIf_cases {s : EvVal} {c d z : Noun} {st : EvSt FinMap} (h : goIf run s c d z st = some r) :
    (z = A 0 ∧ run s c st = some r) ∨ (z = A 1 ∧ run s d st = some r) ∨
    (∃ n, z = A (n + 2) ∧ r = EvRan.stop st.fel) ∨ (∃ a b, z = C a b ∧ r = EvRan.stop st.fel) := by
  rcases z with (_ | _ | n) | ⟨a, b⟩
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr (Or.inl ⟨rfl, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨n, rfl, (Option.some.inj h).symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, b, rfl, (Option.some.inj h).symm⟩))

theorem evCons_cases {x s : EvVal} {c : Noun} {st : EvSt FinMap} (h : run (evCons x s) c st = some r) :
    (∃ n m, x = EvVal.konst n ∧ s = EvVal.konst m ∧ run (EvVal.konst (C n m)) c st = some r) ∨
    (∃ n a b, x = EvVal.konst n ∧ s = EvVal.pair a b ∧ run (EvVal.pair x s) c st = some r) ∨
    (∃ n a, x = EvVal.konst n ∧ s = EvVal.rest a ∧ run (EvVal.pair x s) c st = some r) ∨
    (∃ a b, x = EvVal.pair a b ∧ run (EvVal.pair x s) c st = some r) ∨
    (∃ a, x = EvVal.rest a ∧ run (EvVal.pair x s) c st = some r) := by
  cases x with
  | konst n =>
    cases s with
    | konst m => exact Or.inl ⟨n, m, rfl, rfl, h⟩
    | pair a b => exact Or.inr (Or.inl ⟨n, a, b, rfl, rfl, h⟩)
    | rest a => exact Or.inr (Or.inr (Or.inl ⟨n, a, rfl, rfl, h⟩))
  | pair a b => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, rfl, h⟩)))
  | rest a => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl, h⟩)))

/-- The branch that the model takes, with the values opened as the run tests them. -/
macro "go_case" : tactic => `(tactic| first
  | ((with_reducible rename _ = some _ => hm_)
     have hn_ := goCal2_cases hm_
     clear hm_
     rcases hn_ with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩⟩ <;> subst_vars)
  | ((with_reducible rename _ = some _ => hm_)
     have hn_ := goCal9_cases hm_
     clear hm_
     rcases hn_ with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> subst_vars)
  | ((with_reducible rename goIf _ _ _ _ _ _ = some _ => hm_)
     have hn_ := goIf_cases hm_
     clear hm_
     rcases hn_ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> subst_vars)
  | ((with_reducible rename _ = some _ => hm_)
     have hn_ := evCons_cases hm_
     clear hm_
     rcases hn_ with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩) <;> subst_vars)

/-- The tag of a hint is none that runs, or `%sort`, a trace tag, `%fast`, `%memo`: the order of the tests of the run. -/
theorem evHint_cases (b : Nat) : (evHintRun b = false ∧ b ≠ 1936945012 ∧ b ≠ 1802401128 ∧ b ≠ 1684955496 ∧
    b ≠ 1851876717 ∧ b ≠ 1702063980 ∧ b ≠ 1953460339 ∧ b ≠ 1953718630 ∧ b ≠ 1869440365) ∨ b = 1936945012 ∨
    b = 1802401128 ∨ b = 1684955496 ∨ b = 1851876717 ∨ b = 1702063980 ∨ b = 1953460339 ∨ b = 1953718630 ∨
    b = 1869440365 := by
  by_cases h : b = 1936945012 ∨ b = 1802401128 ∨ b = 1684955496 ∨ b = 1851876717 ∨ b = 1702063980 ∨ b = 1953460339 ∨
      b = 1953718630 ∨ b = 1869440365
  · exact Or.inr h
  · simp only [not_or] at h
    refine Or.inl ⟨?_, h⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    simp [evHintRun, Bake.hintFree, hintSafe, stopTag, Tag.hunk, Tag.hand, Tag.lose, Tag.mean, Tag.spot, Tag.fast,
      Tag.memo, h1, h2, h3, h4, h5, h6, h7, h8]

/-- What the model does at a hint that runs, its tag read. -/
theorem evHint_run : evHintRun 1936945012 = true ∧ evHintRun 1802401128 = true ∧ evHintRun 1684955496 = true ∧
    evHintRun 1851876717 = true ∧ evHintRun 1702063980 = true ∧ evHintRun 1953460339 = true ∧
    evHintRun 1953718630 = true ∧ evHintRun 1869440365 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

open Lean Elab Tactic Meta in
/-- The cases of the first value `c …` in the goal, an option, read in the hypotheses too. -/
elab "go_opt " c:ident : tactic => withMainContext do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let g ← instantiateMVars (← getMainTarget)
  let some x := g.find? (fun e => e.isAppOf n && !e.hasLooseBVars && !e.hasMVar)
    | throwError "go_opt: no such value"
  unless (← whnfR (← inferType x)).isAppOf ``Option do throwError "go_opt: not an option"
  let t ← Term.exprToSyntax x
  evalTactic (← `(tactic| (rcases hb_ : $t with _ | _ <;> simp only [hb_] at *)))

/-! The sets of axes and the memo map, with the encoders written out. -/

theorem putNat_link (lib : Lib) (s : FinMap Nat Unit) (n : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.in.put.battery (C (A n) (C Pill.in.battery (C (Treap.setNoun s) Pill.layer2))))
      Pill.in.put.battery = some (Tone.zero (Treap.setNoun (Treap.ins s n))) := putInT_link lib s n gul tr

theorem putBat_link (lib : Lib) (s : FinMap Noun Unit) (n : Noun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.in.put.battery (C n (C Pill.in.battery (C (Treap.setNoun s) Pill.layer2))))
      Pill.in.put.battery = some (Tone.zero (Treap.setNoun (Treap.ins s n))) := putInT_link lib s n gul tr

theorem hasBat_link (lib : Lib) (s : FinMap Noun Unit) (n : Noun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.in.has.battery (C n (C Pill.in.battery (C (Treap.setNoun s) Pill.layer2))))
      Pill.in.has.battery = some (Tone.zero (flag (Treap.has s n))) := hasInT_link lib s n gul tr

theorem getMem_link (lib : Lib) (m : FinMap (EvVal × Noun) EvVal) (s : EvVal) (c : Noun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.get.battery (C (C s.toNoun c) (C Pill.by.battery (C (Treap.toNoun EvVal.toNoun m) Pill.layer2))))
      Pill.by.get.battery = some (Tone.zero (unitNoun EvVal.toNoun (Treap.get m (s, c)))) :=
  getByT_link lib EvVal.toNoun m (s, c) gul tr

theorem putMem_link (lib : Lib) (m : FinMap (EvVal × Noun) EvVal) (s v : EvVal) (c : Noun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.put.battery (C (C (C s.toNoun c) v.toNoun) (C Pill.by.battery
      (C (Treap.toNoun EvVal.toNoun m) Pill.layer2)))) Pill.by.put.battery
      = some (Tone.zero (Treap.toNoun EvVal.toNoun (Treap.put m (s, c) v))) :=
  putByT_link lib EvVal.toNoun m (s, c) v gul tr

/-- A registration put on the list. -/
theorem evFas_fold (a b : Sock) (l : List (Sock × Sock)) :
    C (C a.toNoun b.toNoun) (Compiler.fasNoun l) = Compiler.fasNoun ((a, b) :: l) := rfl

/-- A state that a run put together again. -/
theorem evSt_eta (st : EvSt FinMap) : EvSt.mk st.fel st.rid st.cal st.fas st.faz st.mem st.shy = st := rfl

theorem evVal_eq (x y : EvVal) : (x.toNoun = y.toNoun) = (x = y) :=
  propext ⟨fun h => by have := TKey.enc_inj (x, A 0) (y, A 0) (by show C _ _ = C _ _; rw [h]); cases this; rfl, fun h => h ▸ rfl⟩

end

/-! ## The invariant of the state -/

/-- `g` bounds the fuel; no axis in `shy` is 0, and no part of a value in `mem` is at axis 0. -/
structure EvOk (g : Nat) (st : EvSt FinMap) : Prop where
  fel : st.fel ≤ g
  shy : ∀ i, Treap.has st.shy i = true → i ≠ 0
  mem : ∀ k v, Treap.get st.mem k = some v → v.NoAx0

theorem EvOk.keeps {g : Nat} {st st' : EvSt FinMap} (h : EvOk g st) (hf : st'.fel ≤ st.fel) (hs : st'.shy = st.shy)
    (hm : st'.mem = st.mem) : EvOk g st' :=
  ⟨Nat.le_trans hf h.fel, hs ▸ h.shy, hm ▸ h.mem⟩

theorem EvOk.up {g : Nat} {st : EvSt FinMap} (h : EvOk g st) : EvOk (g + 1) st := ⟨Nat.le_succ_of_le h.fel, h.shy, h.mem⟩

theorem EvOk.pred {g : Nat} {st : EvSt FinMap} (h : EvOk (g + 1) st) (_ : st.fel ≠ 0) :
    EvOk g { st with fel := st.fel - 1 } := ⟨by have := h.fel; simp only; omega, h.shy, h.mem⟩

theorem EvOk.setCal {g : Nat} {st : EvSt FinMap} (h : EvOk g st) (c : FinMap Nat Unit) : EvOk g { st with cal := c } :=
  ⟨h.fel, h.shy, h.mem⟩

theorem EvOk.setFel {g : Nat} {st : EvSt FinMap} (h : EvOk g st) {n : Nat} (hn : n ≤ st.fel) : EvOk g { st with fel := n } :=
  ⟨Nat.le_trans hn h.fel, h.shy, h.mem⟩

theorem EvOk.setFas {g : Nat} {st : EvSt FinMap} (h : EvOk g st) (l : List (Sock × Sock)) (z : FinMap Noun Unit) :
    EvOk g { st with fas := l, faz := z } := ⟨h.fel, h.shy, h.mem⟩

theorem EvOk.putMem {g : Nat} {st : EvSt FinMap} (h : EvOk g st) (k : EvVal × Noun) {v : EvVal} (hv : v.NoAx0) :
    EvOk g { st with mem := Treap.put st.mem k v } := by
  refine ⟨h.fel, h.shy, fun k' v' e => ?_⟩
  simp only [Treap.get_put] at e
  split at e
  · cases e; exact hv
  · exact h.mem _ _ e

/-! ## The arms keep it -/

theorem read_keeps {st st' : EvSt FinMap} {a : Nat} (h : st.read a = some st') :
    st'.fel ≤ st.fel ∧ st'.shy = st.shy ∧ st'.mem = st.mem := by
  unfold EvSt.read at h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨Nat.le_refl _, rfl, rfl⟩

theorem real_keeps (D : EvDoor) : ∀ (v : EvVal) (st : EvSt FinMap) (cod : Bool) (z : Noun) (zst : EvSt FinMap),
    D.real v st cod = some (EvRan.ran z zst) → zst.fel ≤ st.fel ∧ zst.shy = st.shy ∧ zst.mem = st.mem
  | EvVal.konst n, st, cod, z, zst, h => by
    unfold EvDoor.real at h; cases h; exact ⟨Nat.le_refl _, rfl, rfl⟩
  | EvVal.pair a b, st, cod, z, zst, h => by
    unfold EvDoor.real at h
    split at h
    · cases h
    · rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨x, xst, hx, h⟩
      · cases e
      rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨y, yst, hy, h⟩
      · cases e
      cases h
      have h1 := real_keeps D a _ cod x xst hx
      have h2 := real_keeps D b _ cod y _ hy
      refine ⟨?_, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
      have := h1.1; have := h2.1; simp only at *; omega
  | EvVal.rest a, st, cod, z, zst, h => by
    unfold EvDoor.real at h
    obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
    obtain ⟨s, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨s', hr, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact read_keeps hr

theorem EvOk.real {g : Nat} {D : EvDoor} {v : EvVal} {st zst : EvSt FinMap} {cod : Bool} {z : Noun} (h : EvOk g st)
    (e : D.real v st cod = some (EvRan.ran z zst)) : EvOk g zst :=
  have k := real_keeps D v st cod z zst e
  h.keeps k.1 k.2.1 k.2.2

theorem EvOk.flag {g : Nat} {D : EvDoor} {v : EvVal} {st zst : EvSt FinMap} {z : Noun} (h : EvOk g st)
    (e : D.flag v st = some (EvRan.ran z zst)) : EvOk g zst := by
  unfold EvDoor.flag at e
  obtain ⟨r, hr, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · cases e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · cases e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · split at e
      · obtain ⟨_, hs, e⟩ := Option.map_eq_some_iff.1 e
        cases e
        have k := read_keeps hs
        exact h.keeps k.1 k.2.1 k.2.2
      · cases e
    · cases e
  · cases e; exact h.real hr

theorem EvOk.cell {g : Nat} {D : EvDoor} {v : EvVal} {st zst : EvSt FinMap} {z : Bool} (h : EvOk g st)
    (e : D.cell v st = some (EvRan.ran z zst)) : EvOk g zst := by
  unfold EvDoor.cell at e
  split at e
  · cases e; exact h
  · cases e; exact h
  · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · cases e; exact h
    · obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 e
      split at e
      · cases e
      · cases e; exact h.real hr

theorem two_le_peg {a b : Nat} (ha : a ≠ 0) (hb : 2 ≤ b) : 2 ≤ peg a b := by
  rw [← Compiler.pegF_eq_peg]
  unfold Hoon.pegF
  have := Hoon.pegF_pos a (by omega) (b / 2) (by omega)
  repeat' split
  all_goals omega

theorem EvOk.slotLoop {g : Nat} {D : EvDoor} : ∀ (v : EvVal) (b : Nat) (st : EvSt FinMap) (r : EvVal) (rst : EvSt FinMap),
    v.NoAx0 → b ≠ 0 → EvOk g st → D.slotLoop v b st = EvRan.ran r rst → EvOk g rst
  | EvVal.konst n, b, st, r, rst, _, _, h, e => by
    unfold EvDoor.slotLoop at e
    split at e
    · cases e; exact h
    · split at e
      · cases e
      · cases e; exact h
  | EvVal.pair x y, b, st, r, rst, hv, h0, h, e => by
    unfold EvDoor.slotLoop at e
    split at e
    · cases e; exact h
    · have hm := Nat.ne_of_gt (mas_pos b (by omega))
      split at e
      · exact EvOk.slotLoop x _ st r rst hv.1 hm h e
      · exact EvOk.slotLoop y _ st r rst hv.2 hm h e
  | EvVal.rest a, b, st, r, rst, hv, h0, h, e => by
    unfold EvDoor.slotLoop at e
    split at e
    · cases e; exact h
    · dsimp only at e
      split at e
      · cases e
        refine ⟨h.fel, fun i hi => ?_, h.mem⟩
        rcases (Treap.has_ins _ _ _).1 hi with rfl | hi
        · have := two_le_peg (a := a) (b := b) hv (by omega)
          omega
        · exact h.shy i hi
      · cases e

theorem EvOk.slot {g : Nat} {D : EvDoor} {v : EvVal} {b : Nat} {st rst : EvSt FinMap} {r : EvVal} (hv : v.NoAx0)
    (h : EvOk g st) (e : D.slot v b st = EvRan.ran r rst) : EvOk g rst := by
  unfold EvDoor.slot at e
  split at e
  · cases e
  · exact EvOk.slotLoop v b st r rst hv (by assumption) h e

theorem EvOk.editLoop {g : Nat} {D : EvDoor} {new : EvVal} : ∀ (n : Nat) (v : EvVal) (b : Nat)
    (st : EvSt FinMap) (r : EvVal) (rst : EvSt FinMap), b ≤ n → v.NoAx0 → EvOk g st →
    D.editLoop new v b st = EvRan.ran r rst → EvOk g rst := by
  intro n
  induction n with
  | zero =>
    intro v b st r rst hb _ h e
    unfold EvDoor.editLoop at e
    rw [dite_eq_left (by omega)] at e
    cases e; exact h
  | succ n ih =>
    intro v b st r rst hb hv h e
    unfold EvDoor.editLoop at e
    split at e
    · cases e; exact h
    · have hm := mas_lt b (by omega)
      split at e
      · cases e
      · rename_i l lst hl
        have h1 := EvOk.slotLoop v 2 st l lst hv (by decide) h hl
        have v1 := EvDoor.slotLoop_noAx0 D v 2 st l lst hv (by decide) hl
        split at e
        · cases e
        · rename_i x xst hx
          have h2 := EvOk.slotLoop v 3 lst x xst hv (by decide) h1 hx
          have v2 := EvDoor.slotLoop_noAx0 D v 3 lst x xst hv (by decide) hx
          split at e
          · split at e
            · cases e
            · rename_i w est he
              cases e
              exact ih l _ xst w _ (by omega) v1 h2 he
          · split at e
            · cases e
            · rename_i w est he
              cases e
              exact ih x _ xst w _ (by omega) v2 h2 he

theorem EvOk.edit {g : Nat} {D : EvDoor} {v new : EvVal} {b : Nat} {st rst : EvSt FinMap} {r : EvVal} (hv : v.NoAx0)
    (h : EvOk g st) (e : D.edit v b new st = EvRan.ran r rst) : EvOk g rst := by
  unfold EvDoor.edit at e
  split at e
  · cases e
  · exact EvOk.editLoop b v b st r rst (Nat.le_refl b) hv h e

/-! ## The fuel that the arms leave -/

theorem slotLoop_fel (D : EvDoor) : ∀ (v : EvVal) (b : Nat) (st : EvSt FinMap) (r : EvVal) (rst : EvSt FinMap),
    D.slotLoop v b st = EvRan.ran r rst → rst.fel = st.fel
  | EvVal.konst n, b, st, r, rst, e => by
    unfold EvDoor.slotLoop at e
    repeat' split at e
    all_goals (cases e; try rfl)
  | EvVal.pair x y, b, st, r, rst, e => by
    unfold EvDoor.slotLoop at e
    split at e
    · cases e; rfl
    · split at e
      · exact slotLoop_fel D x _ st r rst e
      · exact slotLoop_fel D y _ st r rst e
  | EvVal.rest a, b, st, r, rst, e => by
    unfold EvDoor.slotLoop at e
    dsimp only at e
    repeat' split at e
    all_goals (cases e; try rfl)

theorem real_stop (D : EvDoor) : ∀ (v : EvVal) (st : EvSt FinMap) (cod : Bool) (n : Nat),
    D.real v st cod = some (EvRan.stop n) → n ≤ st.fel
  | EvVal.konst n, st, cod, m, h => by unfold EvDoor.real at h; cases h
  | EvVal.pair a b, st, cod, n, h => by
    unfold EvDoor.real at h
    split at h
    · cases h; omega
    · rcases EvR.andThen_cases h with ⟨m, hm, e⟩ | ⟨x, xst, hx, h⟩
      · cases e; have := real_stop D a _ cod n hm; simp only at this; omega
      rcases EvR.andThen_cases h with ⟨m, hm, e⟩ | ⟨y, yst, hy, h⟩
      · cases e
        have h1 := (real_keeps D a _ cod x xst hx).1
        have h2 := real_stop D b _ cod n hm
        simp only at h1; omega
      cases h
  | EvVal.rest a, st, cod, n, h => by
    unfold EvDoor.real at h
    obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h; exact Nat.le_refl _
    obtain ⟨s, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h; exact Nat.le_refl _
    split at h
    · cases h; exact Nat.le_refl _
    obtain ⟨s', hr, h⟩ := Option.map_eq_some_iff.1 h
    cases h

theorem cell_stop {D : EvDoor} {v : EvVal} {st : EvSt FinMap} {n : Nat} (h : D.cell v st = some (EvRan.stop n)) :
    n = st.fel := by
  unfold EvDoor.cell at h
  split at h
  · cases h
  · cases h
  · obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
    · obtain ⟨z, -, h⟩ := Option.map_eq_some_iff.1 h
      split at h
      · cases h; rfl
      · cases h

theorem jetFuel_le {D : EvDoor} {v : EvVal} {st : EvSt FinMap} {n : Nat} (h : D.jetFuel v st = some n) : n ≤ st.fel := by
  unfold EvDoor.jetFuel at h
  split at h
  · cases h; exact Nat.le_refl _
  · rename_i b bst hb
    have h1 : bst.fel = st.fel := by
      unfold EvDoor.slot at hb
      split at hb
      · cases hb
      · exact slotLoop_fel D v 2 st b bst hb
    obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.1 h
    split at h
    · cases h; exact h1 ▸ real_stop D b bst true n hr
    · cases h; exact h1 ▸ (real_keeps D b bst true _ _ hr).1

theorem EvOk.jet {g : Nat} {D : EvDoor} {v : EvVal} {st : EvSt FinMap} {n : Nat} (h : EvOk g st)
    (e : D.jetFuel v st = some n) : EvOk g { st with fel := n } := h.setFel (jetFuel_le e)

/-! ## The run below -/

/-- What a run returns keeps the invariant. -/
def EvOkR (g : Nat) : EvRan FinMap EvVal → Prop
  | EvRan.stop n => n ≤ g
  | EvRan.ran v st => v.NoAx0 ∧ EvOk g st

/-- `run` keeps the invariant at the fuel `g`. -/
def GoKeeps (g : Nat) (run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal) : Prop :=
  ∀ s f st r, run s f st = some r → s.NoAx0 → EvOk g st → EvOkR g r

theorem GoKeeps.val {g : Nat} {run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal} (h : GoKeeps g run) {s x : EvVal}
    {f : Noun} {st xst : EvSt FinMap} (e : run s f st = some (EvRan.ran x xst)) (hs : s.NoAx0) (hst : EvOk g st) : x.NoAx0 :=
  (h _ _ _ _ e hs hst).1

theorem GoKeeps.st {g : Nat} {run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal} (h : GoKeeps g run) {s x : EvVal}
    {f : Noun} {st xst : EvSt FinMap} (e : run s f st = some (EvRan.ran x xst)) (hs : s.NoAx0) (hst : EvOk g st) : EvOk g xst :=
  (h _ _ _ _ e hs hst).2

theorem GoKeeps.stop {g : Nat} {run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal} (h : GoKeeps g run) {s : EvVal}
    {f : Noun} {st : EvSt FinMap} {n : Nat} (e : run s f st = some (EvRan.stop n)) (hs : s.NoAx0) (hst : EvOk g st) :
    EvOkR g (EvRan.stop n) := h _ _ _ _ e hs hst

theorem GoKeeps.get {g : Nat} {run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal} (_ : GoKeeps g run) {st : EvSt FinMap}
    {k : EvVal × Noun} {v : EvVal} (e : Treap.get st.mem k = some v) (h : EvOk g st) : v.NoAx0 := h.mem _ _ e

/-- The arm with the formula `f` returns what `run` returns, at states that `g` bounds. -/
def GoRuns (lib : Lib) (f ctx : Noun) (g : Nat) (run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal) : Prop :=
  ∀ s fo st r, run s fo st = some r → s.NoAx0 → EvOk g st → ∀ (gul : Noun) (tr : Trace),
    minkR lib gul tr (C f (C (C s.toNoun (C fo st.toNoun)) ctx)) f = some (Tone.zero (r.toNoun EvVal.toNoun))

theorem GoRuns.run {lib : Lib} {f ctx : Noun} {g : Nat} {run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal}
    (h : GoRuns lib f ctx g run) {s : EvVal} {fo sn : Noun} {st : EvSt FinMap} {r : EvRan FinMap EvVal} {gul : Noun}
    {tr : Trace} (e : run s fo st = some r) (hn : sn = s.toNoun) (hs : s.NoAx0) (hst : EvOk g st) :
    minkR lib gul tr (C f (C (C sn (C fo st.toNoun)) ctx)) f = some (Tone.zero (r.toNoun EvVal.toNoun)) :=
  hn ▸ h _ _ _ _ e hs hst gul tr

open Lean Elab Tactic Meta in
/-- The last argument of the goal is written as a structure or a constructor. -/
elab "is_built" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isApp && (← isConstructorApp t.appArg!) do throwError "is_built: a name"

/-- `EvOk` of a state of a run and `NoAx0` of a value of it, from the equations that made them. -/
syntax "go_ok" : tactic
macro_rules
  | `(tactic| go_ok) => `(tactic| first
    | assumption
    | exact trivial
    | (is_built; refine EvOk.pred ?_ ?_ <;> assumption)
    | (refine GoKeeps.val (by assumption) (by assumption) ?_ ?_ <;> go_ok)
    | (refine GoKeeps.st (by assumption) (by assumption) ?_ ?_ <;> go_ok)
    | (refine EvDoor.slot_noAx0 _ ?_ (by assumption) <;> go_ok)
    | (refine EvDoor.edit_noAx0 _ ?_ ?_ (by assumption) <;> go_ok)
    | (refine EvOk.real ?_ (by assumption) <;> go_ok)
    | (refine EvOk.flag ?_ (by assumption) <;> go_ok)
    | (refine EvOk.cell ?_ (by assumption) <;> go_ok)
    | (refine EvOk.slot ?_ ?_ (by assumption) <;> go_ok)
    | (refine EvOk.edit ?_ ?_ (by assumption) <;> go_ok)
    | (is_built; refine EvOk.jet ?_ (by assumption) <;> go_ok)
    | (is_built; refine EvOk.setCal ?_ _ <;> go_ok)
    | (is_built; refine EvOk.setFas ?_ _ _ <;> go_ok)
    | (is_built; refine EvOk.putMem ?_ _ ?_ <;> go_ok)
    | (refine evCons_noAx0 ?_ ?_ <;> go_ok)
    | (refine GoKeeps.get (by assumption) (by assumption) ?_ <;> go_ok)
    | (refine ⟨?_, ?_⟩ <;> go_ok))

theorem slotLoop_stop (D : EvDoor) : ∀ (v : EvVal) (b : Nat) (st : EvSt FinMap) (n : Nat),
    D.slotLoop v b st = EvRan.stop n → n = st.fel
  | EvVal.konst n, b, st, r, e => by
    unfold EvDoor.slotLoop at e
    repeat' split at e
    all_goals (cases e; try rfl)
  | EvVal.pair x y, b, st, r, e => by
    unfold EvDoor.slotLoop at e
    split at e
    · cases e
    · split at e
      · exact slotLoop_stop D x _ st r e
      · exact slotLoop_stop D y _ st r e
  | EvVal.rest a, b, st, r, e => by
    unfold EvDoor.slotLoop at e
    dsimp only at e
    repeat' split at e
    all_goals (cases e; try rfl)

theorem slot_stop {D : EvDoor} {v : EvVal} {b : Nat} {st : EvSt FinMap} {n : Nat} (e : D.slot v b st = EvRan.stop n) :
    n = st.fel := by
  unfold EvDoor.slot at e
  split at e
  · cases e; rfl
  · exact slotLoop_stop D v b st n e

theorem editLoop_stop {D : EvDoor} {new : EvVal} : ∀ (k : Nat) (v : EvVal) (b : Nat) (st : EvSt FinMap) (n : Nat),
    b ≤ k → D.editLoop new v b st = EvRan.stop n → n = st.fel := by
  intro k
  induction k with
  | zero =>
    intro v b st n hb e
    unfold EvDoor.editLoop at e
    rw [dite_eq_left (by omega)] at e
    cases e
  | succ k ih =>
    intro v b st n hb e
    unfold EvDoor.editLoop at e
    split at e
    · cases e
    · have hm := mas_lt b (by omega)
      split at e
      · rename_i hl
        cases e
        exact slotLoop_stop D v 2 st _ hl
      · rename_i l lst hl
        have h1 := slotLoop_fel D v 2 st l lst hl
        split at e
        · rename_i hx
          cases e
          exact (slotLoop_stop D v 3 lst _ hx).trans h1
        · rename_i x xst hx
          have h2 := slotLoop_fel D v 3 lst x xst hx
          split at e
          · split at e
            · rename_i he
              cases e
              exact (ih l _ xst _ (by omega) he).trans (h2.trans h1)
            · cases e
          · split at e
            · rename_i he
              cases e
              exact (ih x _ xst _ (by omega) he).trans (h2.trans h1)
            · cases e

theorem edit_stop {D : EvDoor} {v new : EvVal} {b : Nat} {st : EvSt FinMap} {n : Nat}
    (e : D.edit v b new st = EvRan.stop n) : n = st.fel := by
  unfold EvDoor.edit at e
  split at e
  · cases e; rfl
  · exact editLoop_stop b v b st n (Nat.le_refl b) e

theorem flag_stop {D : EvDoor} {v : EvVal} {st : EvSt FinMap} {n : Nat} (e : D.flag v st = some (EvRan.stop n)) :
    n ≤ st.fel := by
  unfold EvDoor.flag at e
  obtain ⟨z, hz, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  · have hm := real_stop D _ st false _ hz
    obtain ⟨k, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · cases e; exact hm
    obtain ⟨k, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · cases e; exact hm
    obtain ⟨s, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · split at e
      · obtain ⟨st', -, e⟩ := Option.map_eq_some_iff.1 e
        cases e
      · cases e; exact hm
    · cases e; exact hm
  · cases e; exact real_stop D _ st false n hz

/-- The fuel where a run stops is bounded. -/
syntax "go_fel" : tactic
macro_rules
  | `(tactic| go_fel) => `(tactic| first
    | (refine EvOk.fel (st := _) ?_; go_ok; done)
    | (show _ ≤ _; refine Nat.le_trans (real_stop _ _ _ _ _ (by assumption)) (EvOk.fel ?_); go_ok; done)
    | (show _ ≤ _; refine Nat.le_trans (flag_stop (by assumption)) (EvOk.fel ?_); go_ok; done)
    | (show _ ≤ _; refine Nat.le_trans (Nat.le_of_eq (cell_stop (by assumption))) (EvOk.fel ?_); go_ok; done)
    | (show _ ≤ _; refine Nat.le_trans (Nat.le_of_eq (slot_stop (by assumption))) (EvOk.fel ?_); go_ok; done)
    | (show _ ≤ _; refine Nat.le_trans (Nat.le_of_eq (slot_stop (Option.some.inj (by assumption)))) (EvOk.fel ?_); go_ok; done)
    | (show _ ≤ _; refine Nat.le_trans (Nat.le_of_eq (edit_stop (by assumption))) (EvOk.fel ?_); go_ok; done)
    | (refine GoKeeps.stop (by assumption) (by assumption) ?_ ?_ <;> go_ok))

theorem slot_okR {g : Nat} {D : EvDoor} {v : EvVal} {b : Nat} {st : EvSt FinMap} (hv : v.NoAx0) (h : EvOk g st) :
    EvOkR g (D.slot v b st) := by
  cases e : D.slot v b st with
  | stop _ => exact Nat.le_trans (Nat.le_of_eq (slot_stop e)) h.fel
  | ran r rst => exact ⟨EvDoor.slot_noAx0 D hv e, h.slot hv e⟩

theorem edit_okR {g : Nat} {D : EvDoor} {v new : EvVal} {b : Nat} {st : EvSt FinMap} (hv : v.NoAx0) (hn : new.NoAx0)
    (h : EvOk g st) : EvOkR g (D.edit v b new st) := by
  cases e : D.edit v b new st with
  | stop _ => exact Nat.le_trans (Nat.le_of_eq (edit_stop e)) h.fel
  | ran r rst => exact ⟨EvDoor.edit_noAx0 D hv hn e, h.edit hv e⟩

/-- `ev_step`, and the matches of `goStep` on a noun. -/
macro "go_step" : tactic => `(tactic| first
  | ev_step
  | (rename goIf _ _ _ _ _ _ = some _ => hv_; unfold goIf at hv_)
  | ((with_reducible rename some _ = some (EvRan.ran _ _) => hv_); have hw_ := Option.some.inj hv_; clear hv_)
  | (rename _ = some _ => hv_; dsimp only at hv_)
  | (rename _ = some _ => hv_; split at hv_))

theorem EvOk.cal2 {g : Nat} {x y : EvVal} {st : EvSt FinMap} (h : EvOk g st) : EvOk g (goCal2 x y st) := by
  unfold goCal2; split
  · split
    · exact h.setCal _
    · exact h
  · exact h

theorem EvOk.cal9 {g : Nat} {x : EvVal} {st : EvSt FinMap} (h : EvOk g st) : EvOk g (goCal9 x st) := by
  unfold goCal9; split
  · exact h.setCal _
  · exact h

theorem goStep_keeps {D : EvDoor} {g : Nat} {run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal} (hk : GoKeeps g run)
    {s : EvVal} {f : Noun} {st : EvSt FinMap} {r : EvRan FinMap EvVal} (e : goStep D run s f st = some r) (hs : s.NoAx0)
    (hst : EvOk g st) : EvOkR g r := by
  unfold goStep at e
  split at e
  all_goals (try unfold EvDoor.hint at e)
  all_goals (repeat' go_step)
  all_goals (try subst_vars)
  all_goals first
    | (go_fel; done)
    | (refine slot_okR ?_ ?_ <;> go_ok)
    | (refine edit_okR ?_ ?_ ?_ <;> go_ok)
    | (refine hk _ _ _ _ (by assumption) ?_ ?_ <;> first
        | (refine EvOk.cal2 ?_ <;> go_ok)
        | (refine EvOk.cal9 ?_ <;> go_ok)
        | go_ok)
    | go_ok

theorem goTop_keeps {D : EvDoor} {g : Nat} {run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal} (hk : GoKeeps g run) :
    GoKeeps (g + 1) (goTop D run) := by
  intro s f st r e hs hst
  unfold goTop at e
  split at e
  · cases e; exact Nat.zero_le _
  · have h := goStep_keeps hk e hs (hst.pred (by assumption))
    cases r with
    | stop _ => exact Nat.le_succ_of_le h
    | ran v st' => exact ⟨h.1, h.2.up⟩

theorem goF_keeps (D : EvDoor) : ∀ g, GoKeeps g (D.goF g)
  | 0 => fun s f st r e _ _ => by rw [EvDoor.goF.eq_def] at e; cases e; exact Nat.le_refl _
  | g + 1 => fun s f st r e => by rw [goF_succ] at e; exact goTop_keeps (goF_keeps D g) s f st r e

/-! ## `+eval` -/

theorem EvOk.init (fel : Nat) (cor : Bool) : EvOk fel (EvSt.init fel cor : EvSt FinMap) where
  fel := Nat.le_refl _
  shy := by intro i hi; cases hi
  mem := by intro k v h; cases h

/-- A part of the subject read as code stops, or is read, at the fuel of the state. -/
theorem real_rest_code (D : EvDoor) {a : Nat} (ha : a ≠ 0) (st : EvSt FinMap) :
    D.real (EvVal.rest a) st true = some (EvRan.stop st.fel) ∨
    ∃ n zst, D.real (EvVal.rest a) st true = some (EvRan.ran n zst) ∧ zst.fel = st.fel := by
  unfold EvDoor.real
  obtain ⟨p, hp⟩ := Compiler.so_pull_some ha D.suk
  obtain ⟨q, -, hq⟩ := EvSt.read_eq st ha
  simp only [Bool.or_true, ite_true, Option.bind_some, Bool.true_eq_false, ite_false, hp, hq, Option.map_some]
  cases p with
  | void => exact Or.inl rfl
  | mk c d =>
    simp only
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨d, _, rfl, rfl⟩

/-- A slot of the subject is a part of it, at the same fuel, or the slot stops. -/
theorem slot_rest (D : EvDoor) {b : Nat} (hb : 2 ≤ b) (st : EvSt FinMap) :
    D.slot (EvVal.rest 1) b st = EvRan.stop st.fel ∨
    ∃ a rst, a ≠ 0 ∧ D.slot (EvVal.rest 1) b st = EvRan.ran (EvVal.rest a) rst ∧ rst.fel = st.fel := by
  unfold EvDoor.slot
  rw [ite_eq_right (by omega : ¬ b = 0)]
  unfold EvDoor.slotLoop
  rw [ite_eq_right (by omega : ¬ b = 1)]
  dsimp only
  split
  · exact Or.inr ⟨_, _, by have := two_le_peg (a := 1) (b := b) (by decide) hb; omega, rfl, rfl⟩
  · exact Or.inl rfl

/-- **The try of `+peak` gives its fuel back.** -/
theorem evPeak_fel (D : EvDoor) (fol : Noun) (st : EvSt FinMap) : evPeak D fol st = some st.fel := by
  unfold evPeak
  rcases slot_rest D (b := 2) (by decide) st with h | ⟨a, bst, ha, h, e⟩
  · rw [h]
  rw [h]; dsimp only
  rcases real_rest_code D ha bst with h | ⟨n, zst, h, -⟩
  · rw [h]; rfl
  rw [h]; simp only [Option.bind_some]
  split
  · rfl
  rcases slot_rest D (b := 6) (by decide) st with h | ⟨s, sst, -, h, e1⟩
  · rw [h]
  rw [h]; dsimp only
  rcases slot_rest D (b := 7) (by decide) sst with h | ⟨c, cst, -, h, e2⟩
  · rw [h]
  rw [h]; dsimp only
  have hs : D.slot (EvVal.pair (EvVal.rest a) (EvVal.pair (EvVal.rest s) (EvVal.rest c))) 2 cst =
      EvRan.ran (EvVal.rest a) cst := by
    have h2 : cap 2 = 2 ∧ mas 2 = 1 := by constructor <;> simp [cap, mas]
    unfold EvDoor.slot EvDoor.slotLoop EvDoor.slotLoop
    simp [h2.1, h2.2]
  unfold EvDoor.jetFuel
  rw [hs]; dsimp only
  rcases real_rest_code D ha cst with h | ⟨n, zst, h, e3⟩
  · rw [h]; simp only [Option.map_some]; rw [e2, e1]
  · rw [h]; simp only [Option.map_some]; rw [e3, e2, e1]

/-- `+eval:ev` with `run` for `+go`. -/
def evalTop (D : EvDoor) (run : EvVal → Noun → EvSt FinMap → EvR FinMap EvVal) (fol : Noun) (fel : Nat) (cor : Bool) :
    Option EvEnd :=
  (run (EvVal.rest 1) fol (EvSt.init fel cor)).bind fun r =>
  match r with
  | EvRan.stop n => some (EvEnd.fail (fel - n))
  | EvRan.ran v rst =>
    (D.real v rst false).bind fun z =>
    match z with
    | EvRan.stop _ =>
      if evWide v = false then some (EvEnd.fail (fel - rst.fel)) else
      (evSockOf D.suk v).map fun sok =>
        EvEnd.part v sok (evSpringOf v) rst.rid rst.fas (fel - rst.fel)
    | EvRan.ran n zst =>
      (D.firm zst).map fun pin =>
      match pin with
      | none => EvEnd.fail (fel - zst.fel)
      | some pin => EvEnd.full n pin zst.fas (fel - zst.fel)

theorem eval_eq_top (D : EvDoor) (fol : Noun) (fel : Nat) (cor : Bool) :
    EvDoor.eval FinMap D fol fel cor = evalTop D (D.goF fel) fol fel cor := by
  unfold EvDoor.eval evalTop
  refine congrArg (Option.bind _) (funext fun r => ?_)
  cases r with
  | stop n => rfl
  | ran v rst =>
    refine congrArg (Option.bind _) (funext fun z => ?_)
    cases z with
    | stop n => rfl
    | ran n zst =>
      refine congrArg (fun f => Option.map f _) (funext fun pin => ?_)
      cases pin <;> rfl

theorem EvOk.pins {g : Nat} {st : EvSt FinMap} (h : EvOk g st) : ∀ i ∈ (Treap.tap st.shy).map Prod.fst, i ≠ 0 := by
  intro i hi
  obtain ⟨⟨k, u⟩, hm, rfl⟩ := List.mem_map.1 hi
  refine h.shy k ?_
  have := (FinMap.mem_tap st.shy k u).1 hm
  unfold Treap.has
  show Option.isSome _ = true
  exact (Option.isSome_iff_exists).2 ⟨u, this⟩

/-- The noun of the state at the start. -/
theorem evInit_false (fel : Nat) : (EvSt.init fel false : EvSt FinMap).toNoun =
    C (A fel) (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) := by
  have h1 : Treap.setNoun (Treap.empty : FinMap Nat Unit) = A 0 := fs_empty
  have h2 : Treap.setNoun (Treap.empty : FinMap Noun Unit) = A 0 := fs_empty
  have h3 : Treap.toNoun EvVal.toNoun (Treap.empty : FinMap (EvVal × Noun) EvVal) = A 0 := FinMap.toNoun_empty _
  unfold EvSt.init EvSt.toNoun
  simp only [Bool.false_eq_true, ite_false, h1, h2, h3]
  rfl

theorem evInit_true (fel : Nat) : (EvSt.init fel true : EvSt FinMap).toNoun =
    C (A fel) (C (A 1) (C (Treap.setNoun (Treap.ins Treap.empty 1 : FinMap Nat Unit))
      (C (A 0) (C (A 0) (C (A 0) (A 0)))))) := by
  have h1 : Treap.setNoun (Treap.empty : FinMap Nat Unit) = A 0 := fs_empty
  have h2 : Treap.setNoun (Treap.empty : FinMap Noun Unit) = A 0 := fs_empty
  have h3 : Treap.toNoun EvVal.toNoun (Treap.empty : FinMap (EvVal × Noun) EvVal) = A 0 := FinMap.toNoun_empty _
  unfold EvSt.init EvSt.toNoun
  simp only [ite_true, h1, h2, h3]
  rfl

/-- **`(sy ~[1])`**: the calls that are finished where the run starts as the callee. -/
theorem sy_one_link (lib : Lib) (B gul : Noun) (tr : Trace) :
    minkR lib gul tr (C syBat (C (C (A 1) (A 0)) (C B Pill.layer2))) syBat
      = some (Tone.zero (Treap.setNoun (Treap.ins Treap.empty 1 : FinMap Nat Unit))) := by
  have h := gasInF_fs [1] (Treap.empty : FinMap Nat Unit)
  rw [fs_empty] at h
  exact minkR_of_nock lib gul tr (sy_gate [A 1] B _ h)

end

end Link
end Formalization
