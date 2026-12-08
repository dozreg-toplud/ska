import lemmas.Glue.ProxPlain

/-!
# Every split register is defined earlier in its body: the frame (track G)

LEDGER 2.c, the body-local leaf `SplitDefEnd` of `Glue/ProxPlain.lean`.
`SDS g`: every body of `g` meets `SDBody` (each `%hed s` / `%tal s` comes
after an op of the same body that writes `s`).  `KS P m`: every run of `m`
from a state with `SDS` ends in one, with a result in `P` (the shape of
`KP`, `Glue/GuardStep.lean`, with `SDBody` for `GuardedBody` and no jump
clause).

* `SDx X`: `SDBody` with the splits of the registers in `X` allowed (the
  intermediate lists of `kernBoth`); `sdx_mov`: a `%mov` into `d` in front
  closes `d`; `sdBody_append` (`+add-ops` puts ops in FRONT, the old body's
  indices shift), `sdBody_of_noSplit`.
* `KS` kept by `pure`, `bind`, `if`, the steps that leave the blocks alone,
  `+add-ops` of an `SDBody` list, `+emit` of a block whose body meets
  `SDBody`; the tactic `ksb`.
* Since track H3 the frame takes the state invariant as a parameter: `KS I P m`
  for any `I` with `SDInv I` (kept by the primitive steps: `+re`, a put of an
  `SDBody` block, `+add-ops` of an `SDBody` list, `+proxy`, any step that leaves
  blocks, `cond` and `re` alone).  Track G's frame is `I = SDS` (`sdInv_sds`);
  the runs with direct calls use `SDWK` (`Glue/SplitDefW.lean`).
* **`kernLoop_sdx`**, **`kernNeed_sd`**: the output of `+kern-need` meets
  `SDBody` (every split register is the `%mov` destination in front of its
  `%cel`), with no hypothesis on the need.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Raw

/-! ## Lists -/

/-- `SDBody` with the splits of the registers in `X` allowed. -/
def SDx (X : List Nat) (body : List Pole) : Prop :=
  ∀ i p s, body[i]? = some p → splitReg p = some s →
    s ∈ X ∨ ∃ j : Nat, j < i ∧ ∃ q, body[j]? = some q ∧ aliasDst q = some s

theorem sdBody_of_sdx {body : List Pole} (h : SDx [] body) : SDBody body := by
  intro i p s hp hs
  rcases h i p s hp hs with h | h
  · simp at h
  · exact h

theorem sdx_of_sdBody (X : List Nat) {body : List Pole} (h : SDBody body) : SDx X body :=
  fun i p s hp hs => Or.inr (h i p s hp hs)

theorem sdx_nil (X : List Nat) : SDx X [] := fun i p s h => by simp at h

theorem sdx_mono {X Y : List Nat} (hXY : ∀ x ∈ X, x ∈ Y) {body : List Pole} (h : SDx X body) : SDx Y body := by
  intro i p s hp hs
  rcases h i p s hp hs with h | h
  · exact Or.inl (hXY s h)
  · exact Or.inr h

/-- An op in front whose split register (if any) is allowed. -/
theorem sdx_cons {X : List Nat} {p0 : Pole} {B : List Pole} (h0 : ∀ s, splitReg p0 = some s → s ∈ X)
    (h : SDx X B) : SDx X (p0 :: B) := by
  intro i p s hp hs
  cases i with
  | zero => simp at hp; subst hp; exact Or.inl (h0 s hs)
  | succ i =>
    simp only [List.getElem?_cons_succ] at hp
    rcases h i p s hp hs with h | ⟨j, hj, q, hq, hd⟩
    · exact Or.inl h
    · exact Or.inr ⟨j + 1, by omega, q, by simpa using hq, hd⟩

theorem sdx_ite {X : List Nat} (c : Prop) [Decidable c] {p0 : Pole} {B : List Pole}
    (h0 : ∀ s, splitReg p0 = some s → s ∈ X) (h : SDx X B) : SDx X (if c then p0 :: B else B) := by
  split
  · exact sdx_cons h0 h
  · exact h

theorem sdx_cons_ns {X : List Nat} {p0 : Pole} {B : List Pole} (h0 : splitReg p0 = Option.none) (h : SDx X B) :
    SDx X (p0 :: B) :=
  sdx_cons (fun s hs => by rw [h0] at hs; cases hs) h

/-- **A write of `d` in front closes `d`.** -/
theorem sdx_mov {X : List Nat} {d : Nat} {p0 : Pole} {B : List Pole} (h0 : splitReg p0 = Option.none)
    (hd : aliasDst p0 = some d) (h : SDx (d :: X) B) : SDx X (p0 :: B) := by
  intro i p s hp hs
  cases i with
  | zero => simp at hp; subst hp; rw [h0] at hs; cases hs
  | succ i =>
    simp only [List.getElem?_cons_succ] at hp
    rcases h i p s hp hs with h | ⟨j, hj, q, hq, hd'⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ⟨0, by omega, p0, rfl, hd⟩
      · exact Or.inl h
    · exact Or.inr ⟨j + 1, by omega, q, by simpa using hq, hd'⟩

theorem sdBody_append {A B : List Pole} (hA : SDBody A) (hB : SDBody B) : SDBody (A ++ B) := by
  intro i p s hp hs
  rcases Nat.lt_or_ge i A.length with hi | hi
  · rw [List.getElem?_append_left hi] at hp
    obtain ⟨j, hj, q, hq, hd⟩ := hA i p s hp hs
    exact ⟨j, hj, q, by rw [List.getElem?_append_left (by omega)]; exact hq, hd⟩
  · rw [List.getElem?_append_right hi] at hp
    obtain ⟨j, hj, q, hq, hd⟩ := hB (i - A.length) p s hp hs
    exact ⟨j + A.length, by omega, q, by rw [List.getElem?_append_right (by omega)]; simpa using hq, hd⟩

theorem sdBody_of_noSplit {A : List Pole} (h : NoSplit A) : SDBody A := by
  intro i p s hp hs
  rw [h p (List.mem_of_getElem? hp)] at hs; cases hs

variable {Map : Type → Type} [HoonMap Map]

/-! ## The frame -/

/-- **Every body of the state meets `SDBody`.** -/
def SDS (g : Comp.Gen Map) : Prop := ∀ o b, HoonMap.get g.blocks o = some b → SDBody b.body

theorem sds_put {bl : Map Blob} {o : Nat} {b : Blob} (h : ∀ k x, HoonMap.get bl k = some x → SDBody x.body)
    (hb : SDBody b.body) : ∀ k x, HoonMap.get (HoonMap.put bl o b) k = some x → SDBody x.body := by
  intro k x hx
  rw [HoonMap.get_put] at hx
  split at hx
  · cases hx; exact hb
  · exact h k x hx

/-- **A state invariant of the frame** (track H3: `SDS`, and `SDWK` of `Glue/SplitDefW.lean` for the runs with
direct calls): kept by the primitive steps.  `frame`: a step that leaves the blocks, `cond` and `re` alone;
`re`: `+re`; `put`: a block whose body meets `SDBody` put at any label; `front`: a block whose body is an
`SDBody` list in front of the body of a block of the state (at any label: `+add-ops` at the same label, and since
track H4 `+insert-hop`'s move of a body and `+sect`'s `jab`s of a parameter list or an end); `proxy`: `+proxy`;
`recond` (track H4): a new value at a key of `cond` (`+sect`'s threading). -/
class SDInv (I : Comp.Gen Map → Prop) : Prop where
  frame : ∀ g g' : Comp.Gen Map, g'.blocks = g.blocks → g'.cond = g.cond → g'.re = g.re → I g → I g'
  re : ∀ g : Comp.Gen Map, I g → I { g with re := g.re + 1 }
  put : ∀ (g : Comp.Gen Map) (o : Nat) (b : Blob), I g → SDBody b.body →
    I { g with blocks := HoonMap.put g.blocks o b }
  front : ∀ (g : Comp.Gen Map) (o o' : Nat) (b b' : Blob) (ops : List Pole), I g → HoonMap.get g.blocks o' = some b →
    SDBody ops → b'.body = ops ++ b.body → I { g with blocks := HoonMap.put g.blocks o b' }
  proxy : ∀ (g g' : Comp.Gen Map) (r o p : Nat), proxy r o g = some (p, g') → I g → I g'
  recond : ∀ (g : Comp.Gen Map) (k : Nat) (v : Nat × List Nat), I g → (HoonMap.get g.cond k).isSome = true →
    I { g with cond := HoonMap.put g.cond k v }

/-- **Every run of `m` keeps the invariant `I` and returns a result in `P`** (track G's frame at `I = SDS`;
the parameter `I` since track H3). -/
structure KS {α : Type} (I : Comp.Gen Map → Prop) (P : α → Prop) (m : CM Map α) : Prop where
  k : ∀ g x g', I g → m g = some (x, g') → I g' ∧ P x

/-- A step that keeps `I`, whatever it returns. -/
abbrev KSB {α : Type} (I : Comp.Gen Map → Prop) (m : CM Map α) : Prop := KS I (fun _ : α => True) m

/-- **`SDS` is an invariant of the frame.** -/
instance sdInv_sds : SDInv (SDS (Map := Map)) where
  frame g g' hb _ _ h := fun o b hb' => h o b (by rw [← hb]; exact hb')
  re g h := h
  put g o b h hb := sds_put h hb
  front g o o' b b' ops h hg hops hb' := sds_put h (by rw [hb']; exact sdBody_append hops (h o' b hg))
  proxy g g' r o p e h := by
    unfold proxy at e
    simp only at e
    split at e
    · cases e; exact h
    · obtain ⟨tag, _, e⟩ := Option.map_eq_some_iff.mp e
      cases e; exact h
  recond g k v h _ := h

/-- **Every key of `c` is a key of `cond`** (track H4): `+sect` gives new values only at keys of `cond`
(`SDInv.recond`), the keys that the branches made; this invariant carries them across a branch's run. -/
def KeysSup (c : Map (Nat × List Nat)) (g : Comp.Gen Map) : Prop :=
  ∀ k, (HoonMap.get c k).isSome = true → (HoonMap.get g.cond k).isSome = true

theorem keysSup_self (g : Comp.Gen Map) : KeysSup g.cond g := fun _ h => h

theorem keysSup_empty (g : Comp.Gen Map) : KeysSup HoonMap.empty g := fun k h => by
  rw [HoonMap.get_empty] at h; cases h

theorem keysSup_put {c : Map (Nat × List Nat)} {g : Comp.Gen Map} (h : KeysSup c g) (k : Nat) (v : Nat × List Nat) :
    ∀ j, (HoonMap.get c j).isSome = true → (HoonMap.get (HoonMap.put g.cond k v) j).isSome = true := fun j hj => by
  rw [HoonMap.get_put]; split
  · rfl
  · exact h j hj

/-- **`KeysSup c` is an invariant of the frame** (only `+proxy` and `+sect` write `cond`, and both put). -/
instance sdInv_keysSup (c : Map (Nat × List Nat)) : SDInv (KeysSup (Map := Map) c) where
  frame g g' _ hc _ h := fun k hk => by rw [hc]; exact h k hk
  re g h := h
  put g o b h _ := h
  front g o o' b b' ops h _ _ _ := h
  proxy g g' r o p e h := by
    unfold proxy at e
    simp only at e
    split at e
    · cases e; exact h
    · obtain ⟨tag, _, e⟩ := Option.map_eq_some_iff.mp e
      cases e; exact keysSup_put h _ _
  recond g k v h _ := keysSup_put h k v

/-- **An invariant with the keys of `c`** (track H4). -/
def IK (I : Comp.Gen Map → Prop) (c : Map (Nat × List Nat)) (g : Comp.Gen Map) : Prop := I g ∧ KeysSup c g

instance sdInv_ik (I : Comp.Gen Map → Prop) [SDInv I] (c : Map (Nat × List Nat)) : SDInv (IK I c) where
  frame g g' hb hc hr h := ⟨SDInv.frame g g' hb hc hr h.1, SDInv.frame g g' hb hc hr h.2⟩
  re g h := ⟨SDInv.re g h.1, SDInv.re g h.2⟩
  put g o b h hb := ⟨SDInv.put g o b h.1 hb, SDInv.put g o b h.2 hb⟩
  front g o o' b b' ops h hg hops hb' := ⟨SDInv.front g o o' b b' ops h.1 hg hops hb',
    SDInv.front g o o' b b' ops h.2 hg hops hb'⟩
  proxy g g' r o p e h := ⟨SDInv.proxy g g' r o p e h.1, SDInv.proxy g g' r o p e h.2⟩
  recond g k v h hk := ⟨SDInv.recond g k v h.1 hk, SDInv.recond g k v h.2 hk⟩

namespace KS

variable {I : Comp.Gen Map → Prop}

theorem pure' {α : Type} {P : α → Prop} {a : α} (h : P a) : KS I P (pure a : CM Map α) := by
  constructor; intro g x g' hb e; cases e; exact ⟨hb, h⟩

theorem bind' {α β : Type} {P : α → Prop} {Q : β → Prop} {m : CM Map α} {f : α → CM Map β}
    (hm : KS I P m) (hf : ∀ a, P a → KS I Q (f a)) : KS I Q (m >>= f) := by
  constructor
  intro g x g' hb e
  obtain ⟨a, g1, h1, h2⟩ := bind_some e
  obtain ⟨b1, pa⟩ := hm.k g a g1 hb h1
  exact (hf a pa).k g1 x g' b1 h2

theorem mono {α : Type} {P Q : α → Prop} {m : CM Map α} (h : KS I P m) (hpq : ∀ a, P a → Q a) : KS I Q m := by
  constructor
  intro g x g' hb e
  obtain ⟨b1, p⟩ := h.k g x g' hb e
  exact ⟨b1, hpq x p⟩

/-- A step in the frame whose every result meets `P`. -/
theorem and' {α : Type} {P : α → Prop} {m : CM Map α} (h : KSB I m) (hp : ∀ g x g', m g = some (x, g') → P x) :
    KS I P m :=
  ⟨fun g x g' hb e => ⟨(h.k g x g' hb e).1, hp g x g' e⟩⟩

theorem fail {α : Type} {P : α → Prop} : KS I P (fun _ => Option.none : CM Map α) := by
  constructor; intro g x g' _ h; cases h

theorem crash {α : Type} {P : α → Prop} : KS I P (crashM : CM Map α) := fail

theorem ite' {α : Type} {P : α → Prop} (c : Prop) [Decidable c] {a b : CM Map α} (ha : KS I P a) (hb : KS I P b) :
    KS I P (if c then a else b) := by
  split
  · exact ha
  · exact hb

variable [SDInv I]

/-- A step that leaves the blocks, `cond` and `re` alone. -/
theorem same {α : Type} {m : CM Map α}
    (h : ∀ g x g', m g = some (x, g') → g'.blocks = g.blocks ∧ g'.cond = g.cond ∧ g'.re = g.re) : KSB I m := by
  constructor
  intro g x g' hb e
  obtain ⟨e1, e2, e3⟩ := h g x g' e
  exact ⟨SDInv.frame g g' e1 e2 e3 hb, trivial⟩

theorem re' : KSB I (re : CM Map Nat) := by
  constructor
  intro g x g' hb e
  rw [re_apply] at e; cases e
  exact ⟨SDInv.re g hb, trivial⟩

theorem oo' : KSB I (oo : CM Map Nat) := same fun g x g' h => by cases h; exact ⟨rfl, rfl, rfl⟩

theorem freshId' : KSB I (freshId : CM Map Nat) := same fun g x g' h => by cases h; exact ⟨rfl, rfl, rfl⟩

theorem idM' : KSB I (idM : CM Map Nat) := same fun g x g' h => by cases h; exact ⟨rfl, rfl, rfl⟩

theorem get' : KSB I (get : CM Map (Comp.Gen Map)) :=
  same fun g x g' h => by rw [get_apply] at h; cases h; exact ⟨rfl, rfl, rfl⟩

theorem getCond' : KSB I (getCond : CM Map (Map (Nat × List Nat))) := same fun g x g' h => by cases h; exact ⟨rfl, rfl, rfl⟩

theorem setTag' (o : Nat) (region : List Nat) : KSB I (setTag o region : CM Map Unit) :=
  same fun g x g' h => by
    cases h
    split <;> exact ⟨rfl, rfl, rfl⟩

theorem copyTag' (frm : Nat) (tos : List Nat) : KSB I (copyTag frm tos : CM Map Unit) :=
  same fun g x g' h => by
    unfold copyTag at h
    split at h
    · cases h; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨rg, _, e⟩ := Option.map_eq_some_iff.mp h
      cases e; exact ⟨rfl, rfl, rfl⟩

theorem proxy' (r o : Nat) : KSB I (proxy r o : CM Map Nat) :=
  ⟨fun g x g' hb e => ⟨SDInv.proxy g g' r o x e hb, trivial⟩⟩

theorem liftO' {α : Type} (x : Option α) : KSB I (liftO x : CM Map α) :=
  same fun g a g' h => by
    obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h
    cases e; exact ⟨rfl, rfl, rfl⟩

theorem lift' {α : Type} (x : Option α) : KSB I ((fun g => x.map fun a => (a, g)) : CM Map α) :=
  same fun g a g' h => by
    obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h
    cases e; exact ⟨rfl, rfl, rfl⟩

/-- **`+add-ops` of an `SDBody` list.** -/
theorem addOps' (o : Nat) {ops : List Pole} (h : SDBody ops) : KSB I (addOps o ops : CM Map Unit) := by
  constructor
  intro g x g' hb e
  refine ⟨?_, trivial⟩
  unfold addOps at e
  split at e
  · cases e; exact hb
  · obtain ⟨b, hb0, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    exact SDInv.front g o o b _ ops hb hb0 h rfl

/-- **`+add-ops` of a list with no split.** -/
theorem addOpsN (o : Nat) {ops : List Pole} (h : NoSplit ops) : KSB I (addOps o ops : CM Map Unit) :=
  addOps' o (sdBody_of_noSplit h)

/-- **`+emit` of a block whose body meets `SDBody`.** -/
theorem emit' {b : Blob} (h : SDBody b.body) : KSB I (emit b : CM Map Nat) := by
  constructor
  intro g x g' hb e
  rw [emit_apply] at e
  cases e
  refine ⟨?_, trivial⟩
  have h1 : I { g with bo := g.bo + 1 } := SDInv.frame g _ rfl rfl rfl hb
  simp only [Gen.emitted]
  split
  · exact h1
  · exact SDInv.put _ g.bo b h1 h

theorem foldl' {α β : Type} (f : CM Map α → β → CM Map α) (hf : ∀ acc b, KSB I acc → KSB I (f acc b)) :
    ∀ (l : List β) (acc : CM Map α), KSB I acc → KSB I (l.foldl f acc)
  | [], _, h => h
  | b :: l, acc, h => foldl' f hf l (f acc b) (hf acc b h)

/-- `get` followed by a step chosen from the state. -/
theorem getThen {α : Type} {P : α → Prop} {f : Comp.Gen Map → CM Map α} (hf : ∀ g, KS I P (f g)) :
    KS I P (get >>= f) :=
  bind' get' fun g _ => hf g

/-- `+emir` of a block whose body meets `SDBody` (track H4). -/
theorem emir' (o : Nat) {b : Blob} (h : SDBody b.body) : KSB I (emir o b : CM Map Unit) := by
  constructor
  intro g x g' hb e
  cases e
  refine ⟨?_, trivial⟩
  split
  · exact hb
  · exact SDInv.put g o b hb h

/-- `+insert-hop` (track H4): the body of `a` moves to `o2`, `a` gets an empty body. -/
theorem insertHop' (a o1 o2 : Nat) : KSB I (insertHop a o1 o2 : CM Map Unit) := by
  constructor
  intro g x g' hb e
  refine ⟨?_, trivial⟩
  unfold insertHop at e
  split at e
  · cases e; exact hb
  obtain ⟨b, hb0, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · split at e
    · cases e
    · cases e
      have h1 := SDInv.front g o2 a b ⟨[], b.body, b.fin⟩ [] hb hb0 (sdBody_of_noSplit noSplit_nil) rfl
      exact SDInv.put _ a _ h1 (sdBody_of_noSplit noSplit_nil)
  · cases e

/-- `~(jab by blocks)` with a gate that keeps the body (track H4). -/
theorem jabBlock' (o : Nat) {f : Blob → Option Blob} (hf : ∀ b b', f b = some b' → b'.body = b.body) :
    KSB I (jabBlock o f : CM Map Unit) := by
  constructor
  intro g x g' hb e
  refine ⟨?_, trivial⟩
  unfold jabBlock at e
  obtain ⟨b, hb0, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b', hb', e⟩ := Option.map_eq_some_iff.mp e
  cases e
  exact SDInv.front g o o b b' [] hb hb0 (sdBody_of_noSplit noSplit_nil) (hf b b' hb')

theorem foldlM' {α β : Type} (f : α → β → CM Map α) (hf : ∀ a b, KSB I (f a b)) :
    ∀ (l : List β) (a : α), KSB I (l.foldlM f a : CM Map α)
  | [], a => by rw [List.foldlM_nil]; exact pure' trivial
  | b :: l, a => by rw [List.foldlM_cons]; exact bind' (hf a b) fun a' _ => foldlM' f hf l a'

end KS

/-! ## Invariants with keys (track H4) -/

namespace KS

variable {I : Comp.Gen Map → Prop}

/-- A step that keeps `I` and the keys of `c` keeps `IK I c`. -/
theorem ik {α : Type} {P : α → Prop} {m : CM Map α} {c : Map (Nat × List Nat)} (h : KS I P m)
    (hc : KSB (KeysSup c) m) : KS (IK I c) P m :=
  ⟨fun g x g' hb e => ⟨⟨(h.k g x g' hb.1 e).1, (hc.k g x g' hb.2 e).1⟩, (h.k g x g' hb.1 e).2⟩⟩

/-- `IK I ~` is `I`. -/
theorem of_ik {α : Type} {P : α → Prop} {m : CM Map α} (h : KS (IK I HoonMap.empty) P m) : KS I P m :=
  ⟨fun g x g' hb e => let r := h.k g x g' ⟨hb, keysSup_empty g⟩ e; ⟨r.1.1, r.2⟩⟩

/-- **`getCond` followed by a step that keeps the keys it read**: `+sect`'s `cond-between`. -/
theorem getCondThen {α : Type} {P : α → Prop} {f : Map (Nat × List Nat) → CM Map α}
    (hf : ∀ c, KS (IK I c) P (f c)) : KS I P (getCond >>= f) := by
  constructor
  intro g x g' hb e
  obtain ⟨c, g1, e1, e⟩ := bind_some e
  cases e1
  exact ((hf g.cond).k g x g' ⟨hb, keysSup_self g⟩ e).imp (fun h => h.1) id

end KS

/-- The side goal of an `+emit` or `+add-ops` of a literal list. -/
macro "ksblk" : tactic => `(tactic| (apply sdBody_of_noSplit; simp_all [NoSplit, splitReg]))

/-- One step of the tactic `ksb`. -/
macro "ksb_step" : tactic => `(tactic| first
  | exact KS.re' | exact KS.oo' | exact KS.freshId' | exact KS.idM' | exact KS.get'
  | exact KS.getCond' | exact KS.setTag' _ _ | exact KS.copyTag' _ _ | exact KS.proxy' _ _
  | exact KS.fail | exact KS.crash | exact KS.liftO' _ | exact KS.lift' _
  | exact KS.addOps' _ (by ksblk)
  | exact KS.emit' (by ksblk)
  | exact KS.pure' trivial
  | apply KS.bind' | apply KS.ite' | split | intro _)

/-- Prove `KS` of a computation built from the primitives. -/
macro "ksb" : tactic => `(tactic| repeat ksb_step)

/-! ## `+kern-need` -/

/-- **The case `%both` of the loop of `+kern-need`**: the head's and tail's
ops behind a `%hed d` / `%tal d`, the `%cel d`, then the `%mov` into `d`
that closes `d`. -/
theorem kernBoth_sdx {r d : Nat} {kh kt : Nat → List Pole → CM Map (List Pole)}
    (Kh : ∀ X x acc (g g' : Comp.Gen Map) ops, kh x acc g = some (ops, g') → SDx X acc → SDx X ops)
    (Kt : ∀ X x acc (g g' : Comp.Gen Map) ops, kt x acc g = some (ops, g') → SDx X acc → SDx X ops)
    {X : List Nat} {acc ops : List Pole} {g g' : Comp.Gen Map}
    (hk : kernBoth r d kh kt acc g = some (ops, g')) (ha : SDx X acc) : SDx X ops := by
  simp only [kernBoth] at hk
  obtain ⟨rt, g1, h1, hk⟩ := bind_some hk
  obtain ⟨ops1, g2, h2, hk⟩ := bind_some hk
  have s1 := Kt (d :: X) _ _ _ _ _ h2 (sdx_mono (fun x hx => List.mem_cons_of_mem d hx) ha)
  obtain ⟨rh, g3, h3, hk⟩ := bind_some hk
  obtain ⟨ops3, g4, h4, hk⟩ := bind_some hk
  have hsd : ∀ x, ∀ s, splitReg (Pole.tal d x) = some s ∨ splitReg (Pole.hed d x) = some s → s ∈ d :: X := by
    intro x s hs
    rcases hs with hs | hs <;> (simp only [splitReg, Option.some.injEq] at hs; subst hs; exact List.mem_cons_self)
  have s2 := sdx_ite (ops1 ≠ acc) (fun s hs => hsd rt s (Or.inl hs)) s1
  have s3 := Kh (d :: X) _ _ _ _ _ h4 s2
  have s4 := sdx_cons_ns (p0 := Pole.cel d) rfl
    (sdx_ite (ops3 ≠ (if ops1 ≠ acc then Pole.tal d rt :: ops1 else ops1)) (fun s hs => hsd rh s (Or.inr hs)) s3)
  by_cases hrd : r = d
  · simp [hrd] at hk; cases hk
  simp only [hrd, if_false, pure_apply, Option.some.injEq, Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  exact sdx_mov rfl rfl s4

/-- **The loop of `+kern-need` keeps `SDx X`** of its accumulator. -/
theorem kernLoop_sdx : ∀ (tgt : Need) (X : List Nat) (r : Nat) (acc : List Pole) (g g' : Comp.Gen Map)
    (ops : List Pole), kernLoop r tgt acc g = some (ops, g') → SDx X acc → SDx X ops := by
  intro tgt
  induction tgt with
  | none =>
    intro X r acc g g' ops h ha
    simp only [kernLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ha
  | this d =>
    intro X r acc g g' ops h ha
    simp only [kernLoop] at h
    by_cases e : r = d
    · rw [if_pos e] at h; cases h
    rw [if_neg e] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact sdx_cons_ns rfl ha
  | pair p q ihp ihq =>
    intro X r acc g g' ops h ha
    simp only [kernLoop] at h
    obtain ⟨rn, g1, h1, h⟩ := bind_some h
    exact kernBoth_sdx (fun X x acc g g' ops hk hx => ihp X x acc g g' ops hk hx)
      (fun X x acc g g' ops hk hx => ihq X x acc g g' ops hk hx) h ha
  | both d h t ihh iht =>
    intro X r acc g g' ops hk ha
    simp only [kernLoop] at hk
    exact kernBoth_sdx (fun X x acc g g' ops hk hx => ihh X x acc g g' ops hk hx)
      (fun X x acc g g' ops hk hx => iht X x acc g g' ops hk hx) hk ha

/-- **`+kern-need`**: its output meets `SDBody`. -/
theorem kernNeed_sd {tgt : Need} {r : Nat} {g g' : Comp.Gen Map} {ops : List Pole}
    (h : kernNeed r tgt g = some (ops, g')) : SDBody ops :=
  sdBody_of_sdx (kernLoop_sdx tgt [] r [] g g' ops h (sdx_nil []))

theorem ks_kernBoth {I : Comp.Gen Map → Prop} [SDInv I] {r d : Nat} {kh kt : Nat → List Pole → CM Map (List Pole)}
    (hh : ∀ x a, KSB I (kh x a)) (ht : ∀ x a, KSB I (kt x a)) (ops : List Pole) :
    KSB I (kernBoth r d kh kt ops) := by
  unfold kernBoth
  exact KS.bind' KS.re' fun _ _ => KS.bind' (ht _ _) fun _ _ => KS.bind' KS.re' fun _ _ =>
    KS.bind' (hh _ _) fun _ _ => KS.ite' _ KS.crash (KS.pure' trivial)

theorem ks_kernLoop {I : Comp.Gen Map → Prop} [SDInv I] :
    ∀ (tgt : Need) (r : Nat) (acc : List Pole), KSB I (kernLoop r tgt acc : CM Map (List Pole))
  | Need.none, r, acc => by rw [kernLoop]; exact KS.pure' trivial
  | Need.this d, r, acc => by rw [kernLoop]; exact KS.ite' _ KS.crash (KS.pure' trivial)
  | Need.pair p q, r, acc => by
    rw [kernLoop]
    exact KS.bind' KS.re' fun _ _ => ks_kernBoth (fun x a => ks_kernLoop p x a) (fun x a => ks_kernLoop q x a) acc
  | Need.both d h t, r, acc => by
    rw [kernLoop]
    exact ks_kernBoth (fun x a => ks_kernLoop h x a) (fun x a => ks_kernLoop t x a) acc

/-- `+kern-need` as a `KS` step with its result. -/
theorem ks_kernNeed {I : Comp.Gen Map → Prop} [SDInv I] (r : Nat) (tgt : Need) :
    KS I (fun ops => SDBody ops) (kernNeed r tgt : CM Map (List Pole)) :=
  KS.and' (ks_kernLoop tgt r []) fun _ _ _ e => kernNeed_sd e

end Glue
end SkaModel
end Formalization
