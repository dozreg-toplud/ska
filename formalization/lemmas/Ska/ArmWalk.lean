import lemmas.Ska.ArmWalkPost
import lemmas.Ska.ForkWalk

/-!
# One walk of the lazy loops and the arms of `+comp` for every step predicate closed under their steps (track M16)

The walks over lazy needs (`+walk-lazy`, the loops of `+split`, `+into`, `+copy-lazy`) and the arms
`+collapse-lazy-atom` (with its gate), `+kern`, `+kerf`, `+lazy-shut`, `+mede`, `+split`, `+into`, `+copy`, `+sect`
(with its threading) are made of the need loops (`Ska/ArmWalkNeed.lean`) and a few more steps.  A predicate `P E`
that holds of those steps holds of the walks, by ONE walk each; the tracks that walked them for their own predicate
(`QM`, `SimM`, `KC`, `KD`, `KT`, `FB`, `BK`, `TKS`, and for the loops of `+split`, `+into` and `+walk-lazy`
`KSB`) are instances.

* The laws besides `QuietSteps`: `GetDropLaw` (a step that reads the state through `drop` only), `ProxyLaw`,
  `EmitLaw` (a fresh block, which the rest may write), and for `+sect` `SectSteps` (`get`, `+set-tag` at a label of
  `E`, a step of its `rep`s, its two `~(jab by blocks)`).
* `aw_walkLazy` / `aw_walkForks` / `aw_walkBonds` (a gate that has `P` at every entry);
  `aw_splitLoop`, `aw_intoLoopL`, `aw_copyLazyL` and their fork / bond loops (at the root and the tree's entries).
* `aw_collapseGate`, `aw_kern`, `aw_lazyShut`, `aw_kerf`, `aw_medeL`, `aw_collapseLazyAtomL`, `aw_splitL`,
  `aw_intoL`, `aw_copyL`; `sectThreadAt`, `sectThread_get`, `lensHop_body`, `aw_sectThread`, `aw_sect`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- `get` read through `drop` only: `SimM` has it, every predicate with `get` has it. -/
abbrev GetDropLaw (P : (Nat → Prop) → (α : Type) → CM Map α → Prop) : Prop :=
  ∀ {α : Type} {E : Nat → Prop} {f : Gen Map → CM Map α}, (∀ g g' : Gen Map, g.drop = g'.drop → f g = f g') →
    (∀ g, P E α (f g)) → P E α (get >>= f)

/-- `+proxy`. -/
abbrev ProxyLaw (P : (Nat → Prop) → (α : Type) → CM Map α → Prop) : Prop := ∀ {E : Nat → Prop} (r o : Nat), P E Nat (proxy r o)

/-- `+emit` of a block with no parameter and no body (the arms below emit only those): a fresh block, which the
rest may write. -/
abbrev EmitLaw (P : (Nat → Prop) → (α : Type) → CM Map α → Prop) : Prop :=
  ∀ {β : Type} {E : Nat → Prop} {fin : Termin} {f : Nat → CM Map β}, (∀ o, P (fun y => E y ∨ y = o) β (f o)) →
    P E β (emit ⟨[], [], fin⟩ >>= f)

/-- **The laws of `+sect` besides `BindSteps` and `EmitLaw`**: `get`, `+set-tag` at a label of `E`, a step of the
`rep`s of its threading, its two `~(jab by blocks)` (the join's parameters, an end's arguments). -/
structure SectSteps [HoonMapKeys Map] (P : (Nat → Prop) → (α : Type) → CM Map α → Prop) : Prop where
  get : ∀ {E : Nat → Prop}, P E (Gen Map) get
  setTag : ∀ {E : Nat → Prop} {o : Nat} (region : List Nat), E o → P E Unit (setTag o region)
  sectStep : ∀ {E : Nat → Prop} (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) (acc : SectAcc Map) (k : Nat),
    P E (SectAcc Map) (sectStep rid yes made acc k)
  jabPar : ∀ {E : Nat → Prop} (o : Nat) (ps : List Nat), P E Unit (jabBlock o fun b => some { b with par := ps })
  jabLens : ∀ {E : Nat → Prop} (o : Nat) (args : List (Option Nat)), P E Unit (jabBlock o (lensHop args))

/-- The `lens-hop` of `+sect` keeps the body. -/
theorem lensHop_body {args : List (Option Nat)} {b b' : Blob} (h : lensHop args b = some b') : b'.body = b.body := by
  unfold lensHop at h
  split at h
  · cases h; rfl
  · cases h

/-- The steps of `+sect`'s threading, from the state `g0` it reads. -/
def sectThreadAt [HoonMapKeys Map] (rid o0end o1end : Nat) (cB cW : Map (Nat × List Nat)) (g0 : Gen Map) :
    CM Map Unit :=
  match HoonMap.get g0.blocks o0end, HoonMap.get g0.blocks o1end with
  | some b0, some b1 =>
    match b0.fin, b1.fin with
    | Termin.hop t0, Termin.hop t1 =>
      if t0.there ≠ t1.there then fun _ => Option.none else
      match HoonMap.get g0.blocks t0.there with
      | some bt => do
        let acc ← (HoonMapKeys.keys (difM g0.cond cW)).foldlM (sectStep rid true (difM g0.cond cW))
          ((HoonMap.empty, t0.args, t1.args, bt.par) : SectAcc Map)
        let acc ← (HoonMapKeys.keys (difM cW cB)).foldlM (sectStep rid false (difM cW cB)) acc
        jabBlock t0.there (fun b => some { b with par := acc.2.2.2 })
        jabBlock o0end (lensHop acc.2.1)
        jabBlock o1end (lensHop acc.2.2.1)
      | Option.none => fun _ => Option.none
    | _, _ => fun _ => Option.none
  | _, _ => fun _ => Option.none

/-- **`+sect`'s threading reads the state, then runs `sectThreadAt`.** -/
theorem sectThread_get [HoonMapKeys Map] (rid o0end o1end : Nat) (cB cW : Map (Nat × List Nat)) :
    (sectThread rid o0end o1end cB cW : CM Map Unit) = get >>= sectThreadAt rid o0end o1end cB cW := by
  funext g
  rw [bind_apply]
  show _ = sectThreadAt rid o0end o1end cB cW g g
  unfold sectThread sectThreadAt
  dsimp only
  cases HoonMap.get g.blocks o0end with
  | none => rfl
  | some b0 =>
    cases HoonMap.get g.blocks o1end with
    | none => rfl
    | some b1 =>
      simp only [Option.bind_some]
      generalize b0.fin = f0
      generalize b1.fin = f1
      cases f0 <;> cases f1 <;> try rfl
      rename_i t0 t1
      dsimp only
      split
      · rfl
      · cases HoonMap.get g.blocks t0.there <;> rfl

section Lazy
variable {P : (Nat → Prop) → (α : Type) → CM Map α → Prop} (C : BindSteps P)
include C

mutual
/-- **`+walk-lazy`**: a gate that has `P` at every entry. -/
theorem aw_walkLazy {E : Nat → Prop} {f : Nat → Sure S → CM Map Unit} : ∀ (o : Nat) (l : Lazy S),
    (∀ e ∈ (o, l) :: entries l, P E Unit (f e.1 e.2.sure)) → P E Unit (walkLazy f o l)
  | o, mk s fk bd, hf => by
    rw [walkLazy]
    refine C.bind (hf (o, mk s fk bd) List.mem_cons_self) fun _ => bs_ite C _ (C.pure _) ?_
    refine C.bind (aw_walkForks fk fun e he => hf e (List.mem_cons_of_mem _ ?_)) fun _ =>
      aw_walkBonds bd fun e he => hf e (List.mem_cons_of_mem _ ?_)
    · simp only [entries, List.mem_append]; exact Or.inr he
    · simp only [entries, List.mem_append]; exact Or.inl he

theorem aw_walkForks {E : Nat → Prop} {f : Nat → Sure S → CM Map Unit} : ∀ (l : List (ForkE S)),
    (∀ e ∈ forkEntries l, P E Unit (f e.1 e.2.sure)) → P E Unit (walkForks f l)
  | [], _ => by rw [walkForks]; exact C.pure _
  | ((oy, y), (on, n)) :: rest, h => by
    rw [walkForks]
    refine C.bind (aw_walkLazy oy y fun e he => h e ?_) fun _ =>
      C.bind (aw_walkLazy on n fun e he => h e ?_) fun _ => aw_walkForks rest fun e he => h e ?_
    · rw [forkEntries]; exact List.mem_append_left _ (List.mem_append_left _ he)
    · rw [forkEntries]; exact List.mem_append_left _ (List.mem_append_right _ he)
    · rw [forkEntries]; exact List.mem_append_right _ he

theorem aw_walkBonds {E : Nat → Prop} {f : Nat → Sure S → CM Map Unit} : ∀ (l : List (Nat × Lazy S)),
    (∀ e ∈ bondEntries l, P E Unit (f e.1 e.2.sure)) → P E Unit (walkBonds f l)
  | [], _ => by rw [walkBonds]; exact C.pure _
  | (o, l) :: rest, h => by
    rw [walkBonds]
    refine C.bind (aw_walkLazy o l fun e he => h e ?_) fun _ => aw_walkBonds rest fun e he => h e ?_
    · rw [bondEntries]; exact List.mem_append_left _ he
    · rw [bondEntries]; exact List.mem_append_right _ he
end

variable {E : Nat → Prop}

mutual
/-- **The loop of `+split`**: at its root and the tree's entries, given `+split-sure` at a label of `E`. -/
theorem aw_splitLoop (hs : ∀ (s : Sure S) (o : Nat), E o → P E (Sure S × Sure S) (splitSure s o)) :
    ∀ (l : Lazy S) (o : Nat), E o → (∀ e ∈ entries l, E e.1) → P E (Lazy S × Lazy S) (splitLoop l o)
  | mk s f b, o, ho, he => by
    rw [splitLoop]
    obtain ⟨hf, hb⟩ := fb_entries_mk he
    refine C.bind (hs s o ho) fun a => ?_
    rcases a with ⟨sh, st⟩
    refine bs_ite C _ (C.pure _) (C.bind (aw_splitForks hs f hf) fun x => ?_)
    rcases x with ⟨fh, ft⟩
    refine C.bind (aw_splitBonds hs b hb) fun y => ?_
    rcases y with ⟨bh, bt⟩
    exact C.pure _

theorem aw_splitForks (hs : ∀ (s : Sure S) (o : Nat), E o → P E (Sure S × Sure S) (splitSure s o)) :
    ∀ (l : List (ForkE S)), (∀ e ∈ forkEntries l, E e.1) →
    P E (List (ForkE S) × List (ForkE S)) (splitForks l)
  | [], _ => by rw [splitForks]; exact C.pure _
  | ((oy, y), (on, n)) :: rest, h => by
    rw [splitForks]
    obtain ⟨⟨hy, hy'⟩, ⟨hn, hn'⟩, hr⟩ := fb_entries_fork h
    refine C.bind (aw_splitLoop hs y oy hy hy') fun a => ?_
    rcases a with ⟨yh, yt⟩
    refine C.bind (aw_splitLoop hs n on hn hn') fun b => ?_
    rcases b with ⟨nh, nt⟩
    refine C.bind (aw_splitForks hs rest hr) fun c => ?_
    rcases c with ⟨rh, rt⟩
    exact C.pure _

theorem aw_splitBonds (hs : ∀ (s : Sure S) (o : Nat), E o → P E (Sure S × Sure S) (splitSure s o)) :
    ∀ (l : List (Nat × Lazy S)), (∀ e ∈ bondEntries l, E e.1) →
    P E (List (Nat × Lazy S) × List (Nat × Lazy S)) (splitBonds l)
  | [], _ => by rw [splitBonds]; exact C.pure _
  | (o, l) :: rest, h => by
    rw [splitBonds]
    obtain ⟨⟨ho, hl⟩, hr⟩ := fb_entries_bond h
    refine C.bind (aw_splitLoop hs l o ho hl) fun a => ?_
    rcases a with ⟨lh, lt⟩
    refine C.bind (aw_splitBonds hs rest hr) fun c => ?_
    rcases c with ⟨rh, rt⟩
    exact C.pure _
end

mutual
/-- **The loop of `+into`**: at its root and the tree's entries, given `+into-sure` at a label of `E`. -/
theorem aw_intoLoopL (axe : Nat) (hs : ∀ (s : Sure S) (o : Nat), E o → P E (Sure S × Sure S) (intoSure axe s o)) :
    ∀ (l : Lazy S) (o : Nat), E o → (∀ e ∈ entries l, E e.1) → P E (Lazy S × Lazy S) (intoLoopL axe l o)
  | mk s f b, o, ho, he => by
    rw [intoLoopL]
    obtain ⟨hf, hb⟩ := fb_entries_mk he
    refine C.bind (hs s o ho) fun a => ?_
    rcases a with ⟨sd, sr⟩
    refine bs_ite C _ (C.pure _) (C.bind (aw_intoForks axe hs f hf) fun x => ?_)
    rcases x with ⟨fd, fr⟩
    refine C.bind (aw_intoBonds axe hs b hb) fun y => ?_
    rcases y with ⟨bd', br⟩
    exact C.pure _

theorem aw_intoForks (axe : Nat) (hs : ∀ (s : Sure S) (o : Nat), E o → P E (Sure S × Sure S) (intoSure axe s o)) :
    ∀ (l : List (ForkE S)), (∀ e ∈ forkEntries l, E e.1) →
    P E (List (ForkE S) × List (ForkE S)) (intoForks axe l)
  | [], _ => by rw [intoForks]; exact C.pure _
  | ((oy, y), (on, n)) :: rest, h => by
    rw [intoForks]
    obtain ⟨⟨hy, hy'⟩, ⟨hn, hn'⟩, hr⟩ := fb_entries_fork h
    refine C.bind (aw_intoLoopL axe hs y oy hy hy') fun a => ?_
    rcases a with ⟨yd, yr⟩
    refine C.bind (aw_intoLoopL axe hs n on hn hn') fun b => ?_
    rcases b with ⟨nd, nr⟩
    refine C.bind (aw_intoForks axe hs rest hr) fun c => ?_
    rcases c with ⟨rd, rr⟩
    exact C.pure _

theorem aw_intoBonds (axe : Nat) (hs : ∀ (s : Sure S) (o : Nat), E o → P E (Sure S × Sure S) (intoSure axe s o)) :
    ∀ (l : List (Nat × Lazy S)), (∀ e ∈ bondEntries l, E e.1) →
    P E (List (Nat × Lazy S) × List (Nat × Lazy S)) (intoBonds axe l)
  | [], _ => by rw [intoBonds]; exact C.pure _
  | (o, l) :: rest, h => by
    rw [intoBonds]
    obtain ⟨⟨ho, hl⟩, hr⟩ := fb_entries_bond h
    refine C.bind (aw_intoLoopL axe hs l o ho hl) fun a => ?_
    rcases a with ⟨ld, lr⟩
    refine C.bind (aw_intoBonds axe hs rest hr) fun c => ?_
    rcases c with ⟨rd, rr⟩
    exact C.pure _
end

end Lazy

section Copy
variable {P : (Nat → Prop) → (α : Type) → CM Map α → Prop} (C : QuietSteps P)
include C
variable {E : Nat → Prop}

mutual
/-- **`+copy-lazy`**: at `o` and the entries of `first`. -/
theorem aw_copyLazyL : ∀ (o : Nat) (a b : Lazy S), E o → (∀ e ∈ entries a, E e.1) → P E (Lazy S) (copyLazyL o a b)
  | o, mk s1 f1 b1, second, ho, he => by
    rw [copyLazyL]
    obtain ⟨hf, hb⟩ := fb_entries_mk he
    refine C.bind (qs_copyNeed C _ _ _) fun a => ?_
    rcases a with ⟨ned, ops⟩
    refine C.bind (C.addOps _ ho) fun _ => C.bind ?_ fun _ => C.bind ?_ fun _ => C.pure _
    · split
      · exact C.pure _
      · split
        · exact C.pure _
        · exact C.bind (aw_mergeForks _ f1 hf) fun _ => C.pure _
    · split
      · exact C.pure _
      · split
        · exact C.pure _
        · exact C.bind (aw_mergeBonds _ b1 hb) fun _ => C.pure _

theorem aw_mergeForks (idx : Map (ForkE S)) : ∀ (l : List (ForkE S)), (∀ e ∈ forkEntries l, E e.1) →
    P E (List (ForkE S)) (mergeForks idx l)
  | [], _ => by rw [mergeForks]; exact C.pure _
  | ((oy, y), (on, n)) :: rest, h => by
    rw [mergeForks]
    obtain ⟨⟨hy, hy'⟩, ⟨hn, hn'⟩, hr⟩ := fb_entries_fork h
    refine C.bind ?_ fun _ => C.bind (aw_mergeForks idx rest hr) fun _ => C.pure _
    split
    · exact C.pure _
    · split
      · exact C.bind (aw_copyLazyL oy y _ hy hy') fun _ => C.bind (aw_copyLazyL on n _ hn hn') fun _ => C.pure _
      · exact C.fail

theorem aw_mergeBonds (idx : Map (Nat × Lazy S)) : ∀ (l : List (Nat × Lazy S)), (∀ e ∈ bondEntries l, E e.1) →
    P E (List (Nat × Lazy S)) (mergeBonds idx l)
  | [], _ => by rw [mergeBonds]; exact C.pure _
  | (ob, l) :: rest, h => by
    rw [mergeBonds]
    obtain ⟨⟨ho, hl⟩, hr⟩ := fb_entries_bond h
    refine C.bind ?_ fun _ => C.bind (aw_mergeBonds idx rest hr) fun _ => C.pure _
    split
    · exact C.pure _
    · exact C.bind (aw_copyLazyL ob l _ ho hl) fun _ => C.pure _
end

end Copy

section Arms
variable {P : (Nat → Prop) → (α : Type) → CM Map α → Prop} (C : QuietSteps P)
include C
variable {E : Nat → Prop}

/-- **The gate of `+collapse-lazy-atom`**: at its node. -/
theorem aw_collapseGate (hp : ProxyLaw P) {r o oLaz : Nat} {sur : Sure S} (ho : E oLaz) :
    P E Unit (collapseGate r o oLaz sur) := by
  unfold collapseGate
  refine C.bind (qs_sureRequireLook C _) fun ned => ?_
  split
  · exact C.pure _
  · exact bs_ite C.toBindSteps _ (C.pure _)
      (C.bind (bs_ite C.toBindSteps _ (C.pure _) (hp _ _)) fun _ => C.addOps _ ho)
  · exact C.bind (bs_ite C.toBindSteps _ (C.pure _) (hp _ _)) fun _ => qs_crashNeed C _ _ ho

/-- **`+kern`**: at its block and the need's entries. -/
theorem aw_kern (hg : GetDropLaw P) (hp : ProxyLaw P) {o : Nat} {laz : Lazy S} (ho : E o)
    (he : ∀ e ∈ entries laz, E e.1) : P E Nat (kern o laz) := by
  unfold kern
  refine C.bind C.re fun r => hg (fun g g' e => by simp only [e]) fun g => ?_
  refine bs_ite C.toBindSteps _ (C.pure _) (C.bind (aw_walkLazy C.toBindSteps _ _ fun e h => ?_) fun _ => C.pure _)
  have hE : E e.1 := by
    rcases List.mem_cons.mp h with rfl | h
    · exact ho
    · exact he e h
  refine C.bind (qs_sureRequireLook C _) fun ned => bs_ite C.toBindSteps _ (C.pure _) ?_
  refine C.bind (bs_ite C.toBindSteps _ (C.pure _) (hp _ _)) fun src => bs_ite C.toBindSteps _ C.fail ?_
  exact C.bind (qs_kernNeed C _ _) fun _ => C.addOps _ hE

/-- **`+lazy-shut`**: at its block and the need's entries. -/
theorem aw_lazyShut (hg : GetDropLaw P) (hp : ProxyLaw P) {o : Nat} {laz : Lazy S} (ho : E o)
    (he : ∀ e ∈ entries laz, E e.1) : P E (Lazy S) (lazyShut o laz) := by
  unfold lazyShut
  exact bs_ite C.toBindSteps _ (C.pure _) (C.bind (aw_kern C hg hp ho he) fun _ => C.pure _)

/-- **`+kerf`**: at the need's entries and its fresh block. -/
theorem aw_kerf (hg : GetDropLaw P) (hp : ProxyLaw P) (hm : EmitLaw P) {nex : NextL S}
    (he : ∀ e ∈ entries nex.laz, E e.1) : P E (Nat × Nat) (kerf nex) := by
  unfold kerf
  exact hm fun o => C.bind (aw_kern C hg hp (Or.inr rfl) fun e h => Or.inl (he e h)) fun _ => C.pure _

/-- **`+mede`**: at the need's entries and its fresh block. -/
theorem aw_medeL (hg : GetDropLaw P) (hm : EmitLaw P) {th : Jmp} {som : Noun} {laz : Lazy S}
    (he : ∀ e ∈ entries laz, E e.1) : P E Nat (medeL th som laz) := by
  unfold medeL
  refine hm fun o => hg (fun g g' e => by simp only [e]) fun g => ?_
  refine bs_ite C.toBindSteps _ (C.pure _) (C.bind (aw_walkLazy C.toBindSteps _ _ fun e h => ?_) fun _ => C.pure _)
  have hE : E e.1 ∨ e.1 = o := by
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    · exact Or.inl (he e h)
  exact C.bind (qs_sureRequireLook C _) fun ned => qs_medeLoop C hE _ _

/-- **`+collapse-lazy-atom`**, for a predicate that may write anywhere. -/
theorem aw_collapseLazyAtomL (hg : GetDropLaw P) (hp : ProxyLaw P) (hm : EmitLaw P) (hE : ∀ x, E x)
    {nex : NextL S} : P E (Option (Nat × Nat)) (collapseLazyAtomL nex) := by
  unfold collapseLazyAtomL
  refine bs_ite C.toBindSteps _ C.fail (bs_ite C.toBindSteps _ (C.pure _)
    (C.bind (qs_sureRequireLook C _) fun ned => ?_))
  refine C.bind (?_ : P E (Nat × Nat) _) fun p => ?_
  · split
    · exact C.pure _
    · exact C.bind C.re fun _ => C.pure _
    · exact C.bind C.re fun _ => hm fun _ => C.pure _
    · exact hm fun _ => C.pure _
  · rcases p with ⟨r, there⟩
    refine hg (fun g g' e => by simp only [e]) fun g => ?_
    exact bs_ite C.toBindSteps _ (C.pure _)
      (C.bind (aw_walkLazy C.toBindSteps _ _ fun e _ => aw_collapseGate C hp (hE _)) fun _ => C.pure _)

/-- **`+split`**: at the need's entries and its fresh block. -/
theorem aw_splitL (hm : EmitLaw P) {nex : NextL S} (he : ∀ e ∈ entries nex.laz, E e.1) :
    P E (Lazy S × Lazy S × Nat) (splitL nex) := by
  unfold splitL
  refine hm fun o => C.bind (aw_splitLoop C.toBindSteps (fun s _ h => qs_splitSure C s h) _ _ (Or.inr rfl)
    fun e h => Or.inl (he e h)) fun x => ?_
  rcases x with ⟨h, t⟩
  exact C.pure _

/-- **`+into`**: at the need's entries and its fresh block. -/
theorem aw_intoL (hm : EmitLaw P) {nex : NextL S} {axe : Nat} (he : ∀ e ∈ entries nex.laz, E e.1) :
    P E (Lazy S × Lazy S × Nat) (intoL nex axe) := by
  unfold intoL
  refine hm fun o => C.bind (aw_intoLoopL C.toBindSteps axe (fun s _ h => qs_intoSure C axe s h) _ _
    (Or.inr rfl) fun e h => Or.inl (he e h)) fun x => ?_
  rcases x with ⟨d, r⟩
  exact C.pure _

/-- **`+copy`**: at the entries of `first` and its fresh block. -/
theorem aw_copyL (hm : EmitLaw P) {first : NextL S} {second : Lazy S} (he : ∀ e ∈ entries first.laz, E e.1) :
    P E (NextL S) (copyL first second) := by
  unfold copyL
  exact hm fun o => C.bind (aw_copyLazyL C _ _ _ (Or.inr rfl) fun e h => Or.inl (he e h)) fun _ => C.pure _

end Arms

section Sect
variable [HoonMapKeys Map] {P : (Nat → Prop) → (α : Type) → CM Map α → Prop} (C : BindSteps P) (D : SectSteps P)
include C D
variable {E : Nat → Prop}

/-- **`+sect`'s threading**: the join's parameters and the ends' arguments. -/
theorem aw_sectThread {rid o0end o1end : Nat} {cB cW : Map (Nat × List Nat)} :
    P E Unit (sectThread rid o0end o1end cB cW) := by
  rw [sectThread_get]
  refine C.bind D.get fun g0 => ?_
  unfold sectThreadAt
  split
  · split
    · split
      · exact C.fail
      · split
        · exact C.bind (bs_foldlM C (fun a k => D.sectStep _ _ _ a k) _ _) fun _ =>
            C.bind (bs_foldlM C (fun a k => D.sectStep _ _ _ a k) _ _) fun _ =>
            C.bind (D.jabPar _ _) fun _ => C.bind (D.jabLens _ _) fun _ => D.jabLens _ _
        · exact C.fail
    · exact C.fail
  · exact C.fail

/-- **`+sect`**: it writes and tags only its two fresh blocks. -/
theorem aw_sect (hm : EmitLaw P) {nex0 nex1 : NextL S} {o0end o1end : Nat} {rb : List Nat}
    {cB cW : Map (Nat × List Nat)} : P E (Lazy S × Nat × Nat) (sect nex0 nex1 o0end o1end rb cB cW) := by
  unfold sect
  split
  · exact C.fail
  · refine hm fun o0b => hm fun o1b => ?_
    refine C.bind (D.setTag _ (Or.inl (Or.inr rfl))) fun _ => C.bind (D.setTag _ (Or.inr rfl)) fun _ => ?_
    refine C.bind D.get fun g => ?_
    dsimp only
    split
    · exact bs_ite C _ C.fail (bs_ite C _ C.fail (C.pure _))
    · exact C.bind (aw_sectThread C D) fun _ => bs_ite C _ C.fail (bs_ite C _ C.fail (C.pure _))

end Sect

end Comp
end SkaModel
end Formalization
