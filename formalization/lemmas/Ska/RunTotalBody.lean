import lemmas.Ska.RunTotal
import lemmas.Ska.RawInvCLPair

/-!
# The body frame of the composite steps (track W26; track W27b)

The soft run's invariant `SoftHeads` keeps, at every entry, the shapes `+soft-emit` asks
(`SoftEntG`), along the frame `FrOff` of every step (`OkUp`).  `FrOff` lets an untagged old block
gain ops in front (`+add-ops`), so it cannot keep `last`'s empty body, the one item `MemFinS2` still
asks (`Comp.SoftRest`).  W21 section 7.1 (route (a)): a second frame, **`FrB E g g'`**: off a set `E`
of labels, an untagged block below the old label counter stays untagged and keeps its body.
`FrB`, its frame lemmas (`FrB.refl`, `mono`, `trans`, `tagged`, `fresh`, `of_get`, `of_eq`,
`body_up`), the primitives (`frB_re`, `_oo`, `_emit`, `_emir`, `_setTag`, `_proxy`, `_addOps`,
`_onlyRe`, `_sureRequireLook`) and the class **`FB E m`** (every run of `m` has `FrB E`; `FB.bind'`,
`bindF` (a step off labels the first made), `ooF`, `emitF`, `ite'`, `copyTag'`, `insertHop'`,
`jabBlock'`, `foldlM'`, the tactic `fbb`; `fb_kernLoop`) are in `RunTotal.lean` (track W27b moved
them there, beside `FrOff`, for the switch of `OkUp`).

Here, as partial correctness (`FB`, no precondition; the written labels are in the set):

* `frB_walkLazy`, `fb_walkLazy`: a walk whose gate has the frame at every node has it.
* The need steps: `fb_must`, `fb_splitNeed` / `fb_splitSure` / `fb_intoLoop` / `fb_intoSure` /
  `fb_crashNeed` / `fb_medeLoop` (at their block), `fb_copyNeed`, `fb_needOrdAllocRegs`,
  `fb_forkNeedGo` (no block), `fb_forkNeed`, `fb_forkSure` (at the two kids).
* The walks (mutual, as `qm_copyLazyL`): `fb_splitLoop`, `fb_intoLoopL`, `fb_copyLazyL`, `fb_forkLoop`
  and their fork / bond loops: at the root and at the tree's entries (`fb_forkLoop`: at the kids, the
  tree's entries, and labels it makes).
* The arms: `fb_splitL`, `fb_intoL`, `fb_copyL` (at the need's entries), `fb_kern` (at its block and
  the entries), `fb_kerf`, `fb_lazyShut`, `fb_medeL`, `fb_collapseGate` (at its node), `fb_forkL`
  (at the entries), and off ANY set: `fb_pastL`, `fb_pastIfL`, `fb_lazyBound`, `fb_simpleNextL`,
  `fb_bombL`, `fb_forl`, `fb_doneBlocks`, `fb_getCond`, `fb_sectThread` (it changes parameters and
  ends only), `fb_sect`.

Track W27c: `OkUp` asks the body frame of the run (off its set and the labels tagged at the start),
and every site passes the `FB` of its step (`OkUp.up` / `OkUp.grow` / `LiftRet.ok`; `fbany` for the
steps that write no body); entries are tagged under `LOK`, and writes at a block the arm made before
go into the `ok` set (`OkUp.grow`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

section Prim
variable {E : Nat → Prop} {g g' : Gen Map}

/-- **A walk whose gate has the frame off `E` at every entry has it.** -/
theorem frB_walkLazy {f : Nat → Sure S → CM Map Unit} {o : Nat} {l : Lazy S}
    (hf : ∀ e ∈ (o, l) :: entries l, ∀ a b, FrB E g a → f e.1 e.2.sure a = some ((), b) → FrB E a b)
    (h : walkLazy f o l g = some ((), g')) : FrB E g g' :=
  Raw.walkLazy_inv (W := fun a => FrB E g a) (fun e he a b ha hb => ha.trans (hf e he a b ha hb) fun _ h _ => h) (FrB.refl E g) h

/-- **A walk whose gate has the frame off `E` at every node**, as `FB` (track W27b). -/
theorem fb_walkLazy {f : Nat → Sure S → CM Map Unit} {o : Nat} {l : Lazy S}
    (hf : ∀ e ∈ (o, l) :: entries l, FB E (f e.1 e.2.sure)) : FB E (walkLazy f o l : CM Map Unit) :=
  fun g x g' h => by cases x; exact frB_walkLazy (fun e he a b _ hb => hf e he a () b hb) h

end Prim

/-! ## The need steps (track W27b) -/

section Need
variable {E : Nat → Prop}

theorem fb_must (ned : Need) : FB E (must ned : CM Map (Nat × Need)) := by unfold must; split <;> fbb

theorem fb_splitNeed {o : Nat} (ned : Need) (ho : E o) : FB E (splitNeed ned o : CM Map (Need × Need)) := by
  unfold splitNeed
  split
  · exact FB.pure' _
  · exact FB.pure' _
  · exact FB.bind' FB.re' fun _ => FB.bind' FB.re' fun _ => FB.bind' (FB.addOps' _ ho) fun _ => FB.pure' _
  · exact FB.bind' (fb_must _) fun _ => FB.bind' (fb_must _) fun _ => FB.bind' (FB.addOps' _ ho) fun _ => FB.pure' _

theorem fb_splitSure {o : Nat} (sur : Sure S) (ho : E o) : FB E (splitSure sur o : CM Map (Sure S × Sure S)) := by
  intro g x g1 h
  unfold splitSure at h
  obtain ⟨⟨l1, l2⟩, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨y, g2⟩, h1, e⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact fb_splitNeed sur.ned ho g y g2 h1

theorem fb_intoLoop {o : Nat} (ho : E o) : ∀ (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole),
    FB E (intoLoop o axe ned tack ops : CM Map (Need × Need)) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro ned tack ops
    rw [intoLoop]
    split
    · exact FB.bind' (FB.addOps' _ ho) fun _ => FB.pure' _
    · have hl : mas axe < axe := mas_lt axe (by omega)
      split
      · exact ih _ hl _ _ _
      · exact FB.bind' FB.re' fun _ => FB.bind' FB.re' fun _ => ih _ hl _ _ _
      · exact ih _ hl _ _ _
      · exact FB.bind' (fb_must _) fun _ => FB.bind' (fb_must _) fun _ => ih _ hl _ _ _

theorem fb_intoSure {o : Nat} (axe : Nat) (sur : Sure S) (ho : E o) :
    FB E (intoSure axe sur o : CM Map (Sure S × Sure S)) := by
  intro g x g1 h
  unfold intoSure at h
  obtain ⟨⟨l1, l2⟩, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨y, g2⟩, h1, e⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hn : FB E (intoNeed axe sur.ned o : CM Map (Need × Need)) := by
    unfold intoNeed
    exact FB.ite' _ FB.fail (FB.ite' _ (FB.pure' _) (fb_intoLoop ho _ _ _ _))
  exact hn g y g2 h1

theorem fb_copyNeed (l r : Need) (ops : List Pole) : FB E (copyNeed l r ops : CM Map (Need × List Pole)) :=
  fun g x g' e => by
    obtain ⟨A, -, C⟩ := copyNeed_spec _ _ _ _ _ _ e
    rw [C.gen]; exact FrB.of_eq rfl rfl rfl

theorem fb_crashNeed {o : Nat} (atom : Sum Nat Nat) (ned : Need) (ho : E o) : FB E (crashNeed o atom ned : CM Map Unit) := by
  unfold crashNeed
  split
  · exact FB.addOps' _ ho
  · exact FB.bind' FB.re' fun _ => FB.addOps' _ ho

theorem fb_medeLoop {o : Nat} (ho : E o) : ∀ (som : Noun) (ned : Need), FB E (medeLoop o som ned : CM Map Unit)
  | _, Need.none => by rw [medeLoop]; exact FB.pure' _
  | _, Need.this _ => by rw [medeLoop]; exact FB.addOps' _ ho
  | Noun.atom _, Need.pair _ _ => by rw [medeLoop]; exact fb_crashNeed _ _ ho
  | Noun.cell a b, Need.pair p q => by
    rw [medeLoop]; exact FB.bind' (fb_medeLoop ho a p) fun _ => fb_medeLoop ho b q
  | Noun.atom _, Need.both _ _ _ => by rw [medeLoop]; exact fb_crashNeed _ _ ho
  | Noun.cell a b, Need.both _ h t => by
    rw [medeLoop]
    exact FB.bind' (FB.addOps' _ ho) fun _ => FB.bind' (fb_medeLoop ho a h) fun _ => fb_medeLoop ho b t

theorem fb_needOrdAllocRegs : ∀ (ord : NeedOrd), FB E (needOrdAllocRegs ord : CM Map Need)
  | NeedOrd.none => by rw [needOrdAllocRegs]; exact FB.pure' _
  | NeedOrd.this => by rw [needOrdAllocRegs]; exact FB.bind' FB.re' fun _ => FB.pure' _
  | NeedOrd.pair p q => by
    rw [needOrdAllocRegs]
    exact FB.bind' (fb_needOrdAllocRegs p) fun _ => FB.bind' (fb_needOrdAllocRegs q) fun _ =>
      FB.ite' _ FB.crash (FB.pure' _)
  | NeedOrd.both p q => by
    rw [needOrdAllocRegs]
    exact FB.bind' FB.re' fun _ => FB.bind' (fb_needOrdAllocRegs p) fun _ => FB.bind' (fb_needOrdAllocRegs q) fun _ =>
      FB.ite' _ FB.crash (FB.pure' _)

theorem fb_forkNeedGo : ∀ (ned : Need), FB E (forkNeedGo ned : CM Map (Need × Need))
  | Need.none => by rw [forkNeedGo]; exact FB.pure' _
  | Need.this _ => by rw [forkNeedGo]; exact FB.bind' FB.re' fun _ => FB.bind' FB.re' fun _ => FB.pure' _
  | Need.pair p q => by
    rw [forkNeedGo]
    refine FB.bind' (fb_forkNeedGo p) fun x => ?_
    rcases x with ⟨h0, h1⟩
    refine FB.bind' (fb_forkNeedGo q) fun y => ?_
    rcases y with ⟨t0, t1⟩
    exact FB.pure' _
  | Need.both _ h t => by
    rw [forkNeedGo]
    refine FB.bind' FB.re' fun _ => FB.bind' FB.re' fun _ => FB.bind' (fb_forkNeedGo h) fun x => ?_
    rcases x with ⟨h0, h1⟩
    refine FB.bind' (fb_forkNeedGo t) fun y => ?_
    rcases y with ⟨t0, t1⟩
    exact FB.pure' _

/-- `+fork-need` writes its two kids `o0`, `o1` (labels of `+oo`, with no block) and a fresh join. -/
theorem fb_forkNeed {o o0 o1 : Nat} (ned : Need) (h0 : E o0) (h1 : E o1) :
    FB E (forkNeed ned o o0 o1 : CM Map (Need × Need)) := by
  unfold forkNeed
  refine FB.bind' (fb_forkNeedGo ned) fun x => ?_
  rcases x with ⟨n0, n1⟩
  exact FB.bind' (FB.emit' _) fun _ => FB.bind' (FB.emir' _ h0) fun _ => FB.bind' (FB.emir' _ h1) fun _ => FB.pure' _

theorem fb_forkSure {o o0 o1 : Nat} (sur : Sure S) (h0 : E o0) (h1 : E o1) :
    FB E (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) := by
  unfold forkSure
  refine FB.bind' (fb_forkNeed _ h0 h1) fun x => ?_
  rcases x with ⟨n0, n1⟩
  exact FB.pure' _

end Need

/-! ## The walks over lazy needs (track W27b): each writes at its root and at the tree's entries -/

section Loops

theorem fb_entries_mk {E : Nat → Prop} {s : Sure S} {f : List (ForkE S)} {b : List (Nat × Lazy S)}
    (he : ∀ e ∈ entries (mk s f b), E e.1) :
    (∀ e ∈ forkEntries f, E e.1) ∧ ∀ e ∈ bondEntries b, E e.1 :=
  ⟨fun e h => he e (by simp only [entries, List.mem_append]; exact Or.inr h),
    fun e h => he e (by simp only [entries, List.mem_append]; exact Or.inl h)⟩

theorem fb_entries_fork {E : Nat → Prop} {oy on : Nat} {y n : Lazy S} {rest : List (ForkE S)}
    (h : ∀ e ∈ forkEntries (((oy, y), (on, n)) :: rest), E e.1) :
    (E oy ∧ ∀ e ∈ entries y, E e.1) ∧ (E on ∧ ∀ e ∈ entries n, E e.1) ∧ ∀ e ∈ forkEntries rest, E e.1 :=
  ⟨⟨h (oy, y) (by simp [forkEntries]), fun e he => h e (by simp [forkEntries, he])⟩,
    ⟨h (on, n) (by simp [forkEntries]), fun e he => h e (by simp [forkEntries, he])⟩,
    fun e he => h e (by simp [forkEntries, he])⟩

theorem fb_entries_bond {E : Nat → Prop} {o : Nat} {l : Lazy S} {rest : List (Nat × Lazy S)}
    (h : ∀ e ∈ bondEntries ((o, l) :: rest), E e.1) :
    (E o ∧ ∀ e ∈ entries l, E e.1) ∧ ∀ e ∈ bondEntries rest, E e.1 :=
  ⟨⟨h (o, l) (by simp [bondEntries]), fun e he => h e (by simp [bondEntries, he])⟩,
    fun e he => h e (by simp [bondEntries, he])⟩

variable {E : Nat → Prop}

mutual
theorem fb_splitLoop : ∀ (l : Lazy S) (o : Nat), E o → (∀ e ∈ entries l, E e.1) →
    FB E (splitLoop l o : CM Map (Lazy S × Lazy S))
  | mk s f b, o, ho, he => by
    rw [splitLoop]
    obtain ⟨hf, hb⟩ := fb_entries_mk he
    refine FB.bind' (fb_splitSure s ho) fun a => ?_
    rcases a with ⟨sh, st⟩
    refine FB.ite' _ (FB.pure' _) (FB.bind' (fb_splitForks f hf) fun x => ?_)
    rcases x with ⟨fh, ft⟩
    refine FB.bind' (fb_splitBonds b hb) fun y => ?_
    rcases y with ⟨bh, bt⟩
    exact FB.pure' _

theorem fb_splitForks : ∀ (l : List (ForkE S)), (∀ e ∈ forkEntries l, E e.1) →
    FB E (splitForks l : CM Map (List (ForkE S) × List (ForkE S)))
  | [], _ => by rw [splitForks]; exact FB.pure' _
  | ((oy, y), (on, n)) :: rest, h => by
    rw [splitForks]
    obtain ⟨⟨hy, hy'⟩, ⟨hn, hn'⟩, hr⟩ := fb_entries_fork h
    refine FB.bind' (fb_splitLoop y oy hy hy') fun a => ?_
    rcases a with ⟨yh, yt⟩
    refine FB.bind' (fb_splitLoop n on hn hn') fun b => ?_
    rcases b with ⟨nh, nt⟩
    refine FB.bind' (fb_splitForks rest hr) fun c => ?_
    rcases c with ⟨rh, rt⟩
    exact FB.pure' _

theorem fb_splitBonds : ∀ (l : List (Nat × Lazy S)), (∀ e ∈ bondEntries l, E e.1) →
    FB E (splitBonds l : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S)))
  | [], _ => by rw [splitBonds]; exact FB.pure' _
  | (o, l) :: rest, h => by
    rw [splitBonds]
    obtain ⟨⟨ho, hl⟩, hr⟩ := fb_entries_bond h
    refine FB.bind' (fb_splitLoop l o ho hl) fun a => ?_
    rcases a with ⟨lh, lt⟩
    refine FB.bind' (fb_splitBonds rest hr) fun c => ?_
    rcases c with ⟨rh, rt⟩
    exact FB.pure' _
end

mutual
theorem fb_intoLoopL (axe : Nat) : ∀ (l : Lazy S) (o : Nat), E o → (∀ e ∈ entries l, E e.1) →
    FB E (intoLoopL axe l o : CM Map (Lazy S × Lazy S))
  | mk s f b, o, ho, he => by
    rw [intoLoopL]
    obtain ⟨hf, hb⟩ := fb_entries_mk he
    refine FB.bind' (fb_intoSure axe s ho) fun a => ?_
    rcases a with ⟨sd, sr⟩
    refine FB.ite' _ (FB.pure' _) (FB.bind' (fb_intoForks axe f hf) fun x => ?_)
    rcases x with ⟨fd, fr⟩
    refine FB.bind' (fb_intoBonds axe b hb) fun y => ?_
    rcases y with ⟨bd', br⟩
    exact FB.pure' _

theorem fb_intoForks (axe : Nat) : ∀ (l : List (ForkE S)), (∀ e ∈ forkEntries l, E e.1) →
    FB E (intoForks axe l : CM Map (List (ForkE S) × List (ForkE S)))
  | [], _ => by rw [intoForks]; exact FB.pure' _
  | ((oy, y), (on, n)) :: rest, h => by
    rw [intoForks]
    obtain ⟨⟨hy, hy'⟩, ⟨hn, hn'⟩, hr⟩ := fb_entries_fork h
    refine FB.bind' (fb_intoLoopL axe y oy hy hy') fun a => ?_
    rcases a with ⟨yd, yr⟩
    refine FB.bind' (fb_intoLoopL axe n on hn hn') fun b => ?_
    rcases b with ⟨nd, nr⟩
    refine FB.bind' (fb_intoForks axe rest hr) fun c => ?_
    rcases c with ⟨rd, rr⟩
    exact FB.pure' _

theorem fb_intoBonds (axe : Nat) : ∀ (l : List (Nat × Lazy S)), (∀ e ∈ bondEntries l, E e.1) →
    FB E (intoBonds axe l : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S)))
  | [], _ => by rw [intoBonds]; exact FB.pure' _
  | (o, l) :: rest, h => by
    rw [intoBonds]
    obtain ⟨⟨ho, hl⟩, hr⟩ := fb_entries_bond h
    refine FB.bind' (fb_intoLoopL axe l o ho hl) fun a => ?_
    rcases a with ⟨ld, lr⟩
    refine FB.bind' (fb_intoBonds axe rest hr) fun c => ?_
    rcases c with ⟨rd, rr⟩
    exact FB.pure' _
end

mutual
/-- `+copy-lazy` writes at `o` and at the entries of `first`. -/
theorem fb_copyLazyL : ∀ (o : Nat) (a b : Lazy S), E o → (∀ e ∈ entries a, E e.1) → FB E (copyLazyL o a b : CM Map (Lazy S))
  | o, mk s1 f1 b1, second, ho, he => by
    rw [copyLazyL]
    obtain ⟨hf, hb⟩ := fb_entries_mk he
    refine FB.bind' (fb_copyNeed _ _ _) fun a => ?_
    rcases a with ⟨ned, ops⟩
    refine FB.bind' (FB.addOps' _ ho) fun _ => FB.bind' ?_ fun _ => FB.bind' ?_ fun _ => FB.pure' _
    · split
      · exact FB.pure' _
      · split
        · exact FB.pure' _
        · exact FB.bind' (fb_mergeForks _ f1 hf) fun _ => FB.pure' _
    · split
      · exact FB.pure' _
      · split
        · exact FB.pure' _
        · exact FB.bind' (fb_mergeBonds _ b1 hb) fun _ => FB.pure' _

theorem fb_mergeForks (idx : Map (ForkE S)) : ∀ (l : List (ForkE S)), (∀ e ∈ forkEntries l, E e.1) →
    FB E (mergeForks idx l : CM Map (List (ForkE S)))
  | [], _ => by rw [mergeForks]; exact FB.pure' _
  | ((oy, y), (on, n)) :: rest, h => by
    rw [mergeForks]
    obtain ⟨⟨hy, hy'⟩, ⟨hn, hn'⟩, hr⟩ := fb_entries_fork h
    refine FB.bind' ?_ fun _ => FB.bind' (fb_mergeForks idx rest hr) fun _ => FB.pure' _
    split
    · exact FB.pure' _
    · split
      · exact FB.bind' (fb_copyLazyL oy y _ hy hy') fun _ => FB.bind' (fb_copyLazyL on n _ hn hn') fun _ => FB.pure' _
      · exact FB.fail

theorem fb_mergeBonds (idx : Map (Nat × Lazy S)) : ∀ (l : List (Nat × Lazy S)), (∀ e ∈ bondEntries l, E e.1) →
    FB E (mergeBonds idx l : CM Map (List (Nat × Lazy S)))
  | [], _ => by rw [mergeBonds]; exact FB.pure' _
  | (ob, l) :: rest, h => by
    rw [mergeBonds]
    obtain ⟨⟨ho, hl⟩, hr⟩ := fb_entries_bond h
    refine FB.bind' ?_ fun _ => FB.bind' (fb_mergeBonds idx rest hr) fun _ => FB.pure' _
    split
    · exact FB.pure' _
    · exact FB.bind' (fb_copyLazyL ob l _ ho hl) fun _ => FB.pure' _
end

mutual
/-- `+fork`'s loop writes its kids `o0`, `o1`, re-points the tree's entries (`+insert-hop`), and
writes and tags only labels it makes. -/
theorem fb_forkLoop (rc : Nat) : ∀ (l : Lazy S) (E : Nat → Prop) (o o0 o1 : Nat), E o0 → E o1 →
    (∀ e ∈ entries l, E e.1) → FB E (forkLoop rc l o o0 o1 : CM Map (Lazy S × Lazy S))
  | mk sur fk bd, E, o, o0, o1, h0, h1, he => by
    rw [forkLoop]
    obtain ⟨hf, hb⟩ := fb_entries_mk he
    refine FB.bind' (fb_forkSure sur h0 h1) fun x => ?_
    rcases x with ⟨s0, s1⟩
    refine FB.bind' (fb_forkForks rc fk E hf) fun x => ?_
    rcases x with ⟨f0, f1⟩
    refine FB.bind' (fb_forkBonds rc bd E hb) fun x => ?_
    rcases x with ⟨b0, b1⟩
    exact FB.pure' _

theorem fb_forkForks (rc : Nat) : ∀ (l : List (ForkE S)) (E : Nat → Prop), (∀ e ∈ forkEntries l, E e.1) →
    FB E (forkForks rc l : CM Map (List (ForkE S) × List (ForkE S)))
  | [], E, _ => by rw [forkForks]; exact FB.pure' _
  | ((oy, y), (on, n)) :: rest, E, h => by
    rw [forkForks]
    obtain ⟨⟨hy, hy'⟩, ⟨hn, hn'⟩, hr⟩ := fb_entries_fork h
    refine FB.ooF fun o0ky => FB.ooF fun o1ky => FB.ooF fun o0kn => FB.ooF fun o1kn => FB.ooF fun oi2y =>
      FB.ooF fun oi2n => ?_
    refine FB.bind' (FB.copyTag' (by simp)) fun _ => FB.bind' (FB.copyTag' (by simp)) fun _ => ?_
    refine FB.bind' (fb_forkLoop rc y _ oi2y o0ky o1ky (by simp) (by simp) fun e he => by simp [hy' e he])
      fun x => ?_
    rcases x with ⟨ly0, ly1⟩
    refine FB.bind' (fb_forkLoop rc n _ oi2n o0kn o1kn (by simp) (by simp) fun e he => by simp [hn' e he])
      fun x => ?_
    rcases x with ⟨ln0, ln1⟩
    refine FB.bind' (FB.proxy' _ _) fun _ => FB.bind' (FB.proxy' _ _) fun _ => FB.bind' (FB.emit' _) fun _ =>
      FB.bind' (FB.emit' _) fun _ => ?_
    refine FB.bind' (FB.insertHop' (by simp [hy]) (by simp)) fun _ =>
      FB.bind' (FB.insertHop' (by simp [hn]) (by simp)) fun _ => ?_
    refine FB.bind' ((fb_forkForks rc rest E hr).mono fun x hx => by simp [hx]) fun x => ?_
    rcases x with ⟨r0, r1⟩
    exact FB.pure' _

theorem fb_forkBonds (rc : Nat) : ∀ (l : List (Nat × Lazy S)) (E : Nat → Prop), (∀ e ∈ bondEntries l, E e.1) →
    FB E (forkBonds rc l : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S)))
  | [], E, _ => by rw [forkBonds]; exact FB.pure' _
  | (ob, lb) :: rest, E, h => by
    rw [forkBonds]
    obtain ⟨⟨ho, hl⟩, hr⟩ := fb_entries_bond h
    refine FB.ooF fun o0k => FB.ooF fun o1k => FB.ooF fun oi2 => ?_
    refine FB.bind' (FB.copyTag' (by simp)) fun _ => ?_
    refine FB.bind' (fb_forkLoop rc lb _ oi2 o0k o1k (by simp) (by simp) fun e he => by simp [hl e he]) fun x => ?_
    rcases x with ⟨l0, l1⟩
    refine FB.bind' (FB.proxy' _ _) fun _ => FB.bind' (FB.emit' _) fun _ => ?_
    refine FB.bind' (FB.insertHop' (by simp [ho]) (by simp)) fun _ => ?_
    refine FB.bind' ((fb_forkBonds rc rest E hr).mono fun x hx => by simp [hx]) fun x => ?_
    rcases x with ⟨r0, r1⟩
    exact FB.pure' _
end

end Loops

/-! ## The arms (track W27b): partial correctness of the body frame -/

section Arms
variable {E : Nat → Prop}

/-- `+split` writes at its fresh block and at the need's entries. -/
theorem fb_splitL {nex : NextL S} (he : ∀ e ∈ entries nex.laz, E e.1) :
    FB E (splitL nex : CM Map (Lazy S × Lazy S × Nat)) := by
  unfold splitL
  refine FB.emitF fun o => FB.bind' (fb_splitLoop _ _ (Or.inr rfl) fun e h => Or.inl (he e h)) fun x => ?_
  rcases x with ⟨h, t⟩
  exact FB.pure' _

theorem fb_intoL {nex : NextL S} {axe : Nat} (he : ∀ e ∈ entries nex.laz, E e.1) :
    FB E (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) := by
  unfold intoL
  refine FB.emitF fun o => FB.bind' (fb_intoLoopL axe _ _ (Or.inr rfl) fun e h => Or.inl (he e h)) fun x => ?_
  rcases x with ⟨d, r⟩
  exact FB.pure' _

/-- `+copy` writes at its fresh block and at the entries of `first`. -/
theorem fb_copyL {first : NextL S} {second : Lazy S} (he : ∀ e ∈ entries first.laz, E e.1) :
    FB E (copyL first second : CM Map (NextL S)) := by
  unfold copyL
  exact FB.emitF fun o => FB.bind' (fb_copyLazyL _ _ _ (Or.inr rfl) fun e h => Or.inl (he e h)) fun _ => FB.pure' _

theorem fb_pastL (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    FB E (pastL cod nex nom region : CM Map (NextL S)) := by
  unfold pastL
  refine FB.ite' _ (FB.pure' _) ?_
  split
  · exact FB.fail
  · exact FB.pure' _
  · exact FB.emitF fun o => FB.bind' (FB.setTag' _ (Or.inr rfl)) fun _ => FB.pure' _

theorem fb_pastIfL (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    FB E (pastIfL snd nex nom region : CM Map (NextL S)) := by
  unfold pastIfL
  exact FB.ite' _ (FB.pure' _) (FB.emitF fun o => FB.bind' (FB.setTag' _ (Or.inr rfl)) fun _ => FB.pure' _)

theorem fb_lazyBound (nex : NextL S) (region : List Nat) : FB E (lazyBound nex region : CM Map (NextL S)) := by
  unfold lazyBound
  exact FB.emitF fun o => FB.bind' (FB.setTag' _ (Or.inr rfl)) fun _ => FB.ite' _ (FB.pure' _) FB.fail

theorem fb_simpleNextL (goal : CGoalL S) : FB E (simpleNextL goal : CM Map (NextL S)) := by
  unfold simpleNextL
  split <;> fbb

theorem fb_bombL (miss : Option Nat) : FB E (bombL miss : CM Map (NextL S)) := by unfold bombL; fbb

theorem fb_forl (r o : Nat) : FB E (forl r o : CM Map (Nat × Nat)) := by unfold forl; fbb

theorem fb_doneBlocks : FB E (doneBlocks : CM Map (Nat × Nat)) := by unfold doneBlocks; fbb

theorem fb_getCond : FB E (getCond : CM Map (Map (Nat × List Nat))) := fun g x g' e => by
  cases e; exact FrB.refl E g

/-- `+kern` writes at its block `o` and at the need's entries. -/
theorem fb_kern {o : Nat} {laz : Lazy S} (ho : E o) (he : ∀ e ∈ entries laz, E e.1) : FB E (kern o laz : CM Map Nat) := by
  unfold kern
  refine FB.bind' FB.re' fun r => FB.bind' FB.get' fun g =>
    FB.ite' _ (FB.pure' _) (FB.bind' (fb_walkLazy fun e h => ?_) fun _ => FB.pure' _)
  have hE : E e.1 := by
    rcases List.mem_cons.mp h with rfl | h
    · exact ho
    · exact he e h
  refine FB.bind' (FB.sureRequireLook' _) fun ned => FB.ite' _ (FB.pure' _) ?_
  refine FB.bind' (FB.ite' _ (FB.pure' _) (FB.proxy' _ _)) fun src => FB.ite' _ FB.fail ?_
  exact FB.bind' (fb_kernLoop _ _ _) fun _ => FB.addOps' _ hE

theorem fb_kerf {nex : NextL S} (he : ∀ e ∈ entries nex.laz, E e.1) : FB E (kerf nex : CM Map (Nat × Nat)) := by
  unfold kerf
  exact FB.emitF fun o => FB.bind' (fb_kern (Or.inr rfl) fun e h => Or.inl (he e h)) fun _ => FB.pure' _

theorem fb_lazyShut {o : Nat} {laz : Lazy S} (ho : E o) (he : ∀ e ∈ entries laz, E e.1) :
    FB E (lazyShut o laz : CM Map (Lazy S)) := by
  unfold lazyShut
  exact FB.ite' _ (FB.pure' _) (FB.bind' (fb_kern ho he) fun _ => FB.pure' _)

/-- `+mede` writes at its fresh block and at the need's entries. -/
theorem fb_medeL {th : Jmp} {som : Noun} {laz : Lazy S} (he : ∀ e ∈ entries laz, E e.1) :
    FB E (medeL th som laz : CM Map Nat) := by
  unfold medeL
  refine FB.emitF fun o => FB.bind' FB.get' fun g =>
    FB.ite' _ (FB.pure' _) (FB.bind' (fb_walkLazy fun e h => ?_) fun _ => FB.pure' _)
  have hE : E e.1 ∨ e.1 = o := by
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    · exact Or.inl (he e h)
  exact FB.bind' (FB.sureRequireLook' _) fun ned => fb_medeLoop hE _ _

theorem fb_collapseGate {r o oLaz : Nat} {sur : Sure S} (ho : E oLaz) :
    FB E (collapseGate r o oLaz sur : CM Map Unit) := by
  unfold collapseGate
  refine FB.bind' (FB.sureRequireLook' _) fun ned => ?_
  split
  · exact FB.pure' _
  · exact FB.ite' _ (FB.pure' _) (FB.bind' (FB.ite' _ (FB.pure' _) (FB.proxy' _ _)) fun _ => FB.addOps' _ ho)
  · exact FB.bind' (FB.ite' _ (FB.pure' _) (FB.proxy' _ _)) fun _ => fb_crashNeed _ _ ho

/-- `+fork` writes its two fresh kids, re-points the need's entries, and makes the rest. -/
theorem fb_forkL {nex : NextL S} {rc : Nat} (he : ∀ e ∈ entries nex.laz, E e.1) :
    FB E (forkL nex rc : CM Map (NextL S × NextL S)) := by
  unfold forkL
  refine FB.ooF fun o0 => FB.ooF fun o1 => FB.ite' _ FB.fail ?_
  refine FB.bind' (fb_forkLoop rc _ _ _ _ _ (by simp) (by simp) fun e h => by simp [he e h]) fun x => ?_
  rcases x with ⟨l0, l1⟩
  exact FB.pure' _

theorem fb_sectStep {rid : Nat} {yes : Bool} {made : Map (Nat × List Nat)} (acc : SectAcc Map) (k : Nat) :
    FB E (sectStep rid yes made acc k : CM Map (SectAcc Map)) :=
  FB.of_eq fun g x g' e => by
    unfold sectStep at e
    split at e
    · cases e; exact ⟨rfl, rfl, rfl⟩
    · split at e
      · cases e; exact ⟨rfl, rfl, rfl⟩
      · split at e
        · cases e; exact ⟨rfl, rfl, rfl⟩
        · cases e; exact ⟨rfl, rfl, rfl⟩

/-- **The thread of `+sect` keeps every body**: it changes the join's parameters and the ends'
arguments only. -/
theorem fb_sectThread [HoonMapKeys Map] {rid o0end o1end : Nat} {cB cW : Map (Nat × List Nat)} :
    FB E (sectThread rid o0end o1end cB cW : CM Map Unit) := fun g x g' e => by
  unfold sectThread at e
  obtain ⟨b0, -, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b1, -, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · split at e
    · cases e
    · obtain ⟨bt, -, e⟩ := Option.bind_eq_some_iff.mp e
      have hl : ∀ args b b', lensHop args b = some b' → b'.body = b.body := fun args b b' h => by
        unfold lensHop at h
        split at h
        · cases h; rfl
        · cases h
      exact (FB.bind' (FB.foldlM' (fun a k => fb_sectStep a k) _ _) fun _ =>
        FB.bind' (FB.foldlM' (fun a k => fb_sectStep a k) _ _) fun _ => FB.bind' (FB.jabBlock' fun b b' h => by cases h; rfl) fun _ =>
        FB.bind' (FB.jabBlock' (hl _)) fun _ => FB.jabBlock' (hl _)) g x g' e
  · cases e

/-- **`+sect` writes and tags only its two fresh blocks**, and keeps every body. -/
theorem fb_sect [HoonMapKeys Map] {nex0 nex1 : NextL S} {o0end o1end : Nat} {rb : List Nat}
    {cB cW : Map (Nat × List Nat)} : FB E (sect nex0 nex1 o0end o1end rb cB cW : CM Map (Lazy S × Nat × Nat)) := by
  unfold sect
  split
  · exact FB.fail
  · refine FB.emitF fun o0b => FB.emitF fun o1b => ?_
    refine FB.bind' (FB.setTag' _ (Or.inl (Or.inr rfl))) fun _ => FB.bind' (FB.setTag' _ (Or.inr rfl)) fun _ => ?_
    refine FB.bind' FB.get' fun g => ?_
    dsimp only
    split
    · exact FB.ite' _ FB.fail (FB.ite' _ FB.fail (FB.pure' _))
    · exact FB.bind' fb_sectThread fun _ => FB.ite' _ FB.fail (FB.ite' _ FB.fail (FB.pure' _))

end Arms

#check @FB
#check @FB.bindF
#check @FB.ooF
#check @FB.emitF
#check @fb_walkLazy
#check @fb_splitLoop
#check @fb_intoLoopL
#check @fb_copyLazyL
#check @fb_forkLoop
#check @fb_splitL
#check @fb_intoL
#check @fb_copyL
#check @fb_pastL
#check @fb_pastIfL
#check @fb_lazyBound
#check @fb_simpleNextL
#check @fb_forl
#check @fb_doneBlocks
#check @fb_kern
#check @fb_kerf
#check @fb_lazyShut
#check @fb_medeL
#check @fb_collapseGate
#check @fb_forkL
#check @fb_sectThread
#check @fb_sect
#check @fb_needOrdAllocRegs
#print axioms fb_forkL
#print axioms fb_sect
#print axioms fb_copyL


/-- (track W27c) `FB` off any set of a step that writes no body: the primitives (`fbb`) and the
arms above that write none (the argument a site of `OkUp.up` / `OkUp.grow` / `LiftRet.ok` passes). -/
macro "fbany" : tactic => `(tactic| first
  | exact fb_simpleNextL _ | exact fb_pastL _ _ _ _ | exact fb_pastIfL _ _ _ _ | exact fb_lazyBound _ _
  | exact fb_bombL _ | exact fb_forl _ _ | exact fb_doneBlocks | exact fb_getCond | exact fb_needOrdAllocRegs _
  | exact FB.sureRequireLook' _ | exact fb_sect | fbb)

#check @FrB.trans
#check @FrB.tagged
#check @FrB.fresh
#check @body_up
#check @frB_emit
#check @frB_emir
#check @frB_setTag
#check @frB_proxy
#check @frB_addOps
#check @frB_sureRequireLook
#check @frB_walkLazy
#print axioms frB_addOps
#print axioms frB_walkLazy

end Comp
end SkaModel
end Formalization
