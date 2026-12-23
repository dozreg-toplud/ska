import lemmas.RunS.RunViewOf
import lemmas.RunS.RunPreOptRead2
import lemmas.RunS.RunBondPos

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (ONCE-ALL) of the view at the end, assembled (track V, run two, 2026-12-23)

`OnceAll (preViewN nex s)`: a register has one defining place among all the blocks of the view, block 0 included.
The defining places of the view are (A) the fills of block 0 (the sure need), (B) the parameters of a block, (C1)
the fills of the entries at the block, in front, (C2) the ops of the body, (C3) the fills of the needs of the
requests at the end of a head block, (C4) the fills of the entries at a soft label of a call whose head the block
is.

* `onceAll_of_blocks`, `OnceAll.blk`, `OnceAll.apart`: (ONCE-ALL) of a graph IS "every block defines a register at
  one place (`BlkOnce`), and two blocks define no register in common".
* `preViewN_mem_defs`, `preViewN_blk_defs`: the definitions of a block of the view, by the six kinds, when the
  definitions of the raw blocks and of the requests are no proxies.
* **`onceAll_preViewN`** (THE ASSEMBLY, over lists): from `RawOnce s` (B, C2), and of the lists that the view
  adds (`sure`; `entOwn k`, the request destinations `Q k`, `entSoft k`): each without a register twice, apart
  from one another, and defined by no raw block.
* **`onceAll_preViewN_need`**: the same with everything about the NEED paid by named posts:
  `(needRegs nex).Nodup` (`Post.nodup`; `PreOptN.need`), `nodef` (`Post.once`; `PreOptN.nodef`), `nreq`
  (`PreOptN.nreq`); what is left is about the requests alone (`ReqDefs`).
* **`reqDefs_fam`**: of `ReqDefs`, the clauses "no proxy" (`Home.nprox`), "two head blocks share no request
  register" (`Home.oth`, `Home.ned`-free: the family of a call) and "no parameter" (`Home.par`) from (FAM-HOME) and
  `StOK`; LEFT as hypotheses, with the clause of the walk that has each: `nodup` (one head block names no request
  register twice: `CallP.nodup` of `PreR`, `run_preR_of`, with `CallShape.pos` and `Raw.tap_keys_nodup`) and `dst`
  (no op of a raw block writes a request register: `Home.blk` off the home blocks, `CallP.bond` at the bond, the
  shapes `plain0` / `plain1` / `plain2x` / `lastE` and `Home.epi` at the others).

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-! ## (ONCE-ALL) of a graph, block by block -/

/-- A block defines a register at one place: no destination twice, and no parameter is a destination. -/
def BlkOnce (b : Blob) : Prop :=
  (b.body.filterMap aliasDst).Nodup ∧ ∀ r ∈ b.par, r ∉ b.body.filterMap aliasDst

theorem nodup_filterMap_of_idx {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ (i i' : Nat) (a a' : α) (r : β), l[i]? = some a → l[i']? = some a' → f a = some r →
      f a' = some r → i = i') → (l.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    have ih : (l.filterMap f).Nodup := nodup_filterMap_of_idx (fun i i' a a' r hi hi' hf hf' => by
      have := h (i + 1) (i' + 1) a a' r (by simpa using hi) (by simpa using hi') hf hf'
      omega)
    cases hx : f x with
    | none => rw [List.filterMap_cons_none hx]; exact ih
    | some y =>
      rw [List.filterMap_cons_some hx]
      refine List.nodup_cons.2 ⟨fun hm => ?_, ih⟩
      obtain ⟨a', ha', hf'⟩ := List.mem_filterMap.1 hm
      obtain ⟨n, hn⟩ := List.getElem?_of_mem ha'
      have := h 0 (n + 1) x a' y (by simp) (by simpa using hn) hx hf'
      omega

theorem gDefSite_defs {G : BG} {r o : Nat} {x : Option Nat} (h : GDefSite G r (o, x)) :
    ∃ b, G o = some b ∧ r ∈ blockDefs b := by
  cases x with
  | none =>
    obtain ⟨b, hb, hr⟩ := h
    exact ⟨b, hb, List.mem_append_left _ hr⟩
  | some i =>
    obtain ⟨b, op, hb, hi, hd⟩ := h
    exact ⟨b, hb, List.mem_append_right _ (List.mem_filterMap.2 ⟨op, List.mem_of_getElem? hi, hd⟩)⟩

theorem gDefSite_of_defs {G : BG} {r o : Nat} {b : Blob} (hb : G o = some b) (hr : r ∈ blockDefs b) :
    ∃ x, GDefSite G r (o, x) := by
  have hr' : r ∈ b.par ++ b.body.filterMap aliasDst := hr
  rcases List.mem_append.1 hr' with h | h
  · exact ⟨none, b, hb, h⟩
  · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 h
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hop
    exact ⟨some n, b, op, hb, hn, hd⟩

/-- **(ONCE-ALL) from the blocks**: every block defines a register at one place, and two blocks define no
register in common. -/
theorem onceAll_of_blocks {G : BG} (h1 : ∀ o b, G o = some b → BlkOnce b)
    (h2 : ∀ o o' b b', o ≠ o' → G o = some b → G o' = some b' → ∀ r ∈ blockDefs b, r ∉ blockDefs b') :
    OnceAll G := by
  intro r p p' hp hp'
  obtain ⟨o, x⟩ := p
  obtain ⟨o', x'⟩ := p'
  by_cases ho : o = o'
  · subst ho
    cases x with
    | none =>
      cases x' with
      | none => rfl
      | some i' =>
        obtain ⟨b, hb, hr⟩ := hp
        obtain ⟨b', op, hb', hi, hd⟩ := hp'
        rw [hb] at hb'; cases hb'
        exact absurd (List.mem_filterMap.2 ⟨op, List.mem_of_getElem? hi, hd⟩) ((h1 o b hb).2 r hr)
    | some i =>
      cases x' with
      | none =>
        obtain ⟨b, hb, hr⟩ := hp'
        obtain ⟨b', op, hb', hi, hd⟩ := hp
        rw [hb] at hb'; cases hb'
        exact absurd (List.mem_filterMap.2 ⟨op, List.mem_of_getElem? hi, hd⟩) ((h1 o b hb).2 r hr)
      | some i' =>
        obtain ⟨b, op, hb, hi, hd⟩ := hp
        obtain ⟨b', op', hb', hi', hd'⟩ := hp'
        rw [hb] at hb'; cases hb'
        rw [filterMap_nodup_idx (h1 o b hb).1 hi hi' hd hd']
  · obtain ⟨b, hb, hr⟩ := gDefSite_defs hp
    obtain ⟨b', hb', hr'⟩ := gDefSite_defs hp'
    exact absurd hr' (h2 o o' b b' ho hb hb' r hr)

/-- (ONCE-ALL) gives every block one place per register. -/
theorem OnceAll.blk {G : BG} (h : OnceAll G) {o : Nat} {b : Blob} (hb : G o = some b) : BlkOnce b := by
  refine ⟨nodup_filterMap_of_idx (fun i i' a a' r hi hi' hf hf' => ?_), fun r hr hm => ?_⟩
  · have e := h r (o, some i) (o, some i') ⟨b, a, hb, hi, hf⟩ ⟨b, a', hb, hi', hf'⟩
    exact Option.some.inj (Prod.mk.inj e).2
  · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 hm
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hop
    have e := h r (o, none) (o, some n) ⟨b, hb, hr⟩ ⟨b, op, hb, hn, hd⟩
    exact absurd (Prod.mk.inj e).2 (by simp)

/-- (ONCE-ALL): two blocks define no register in common. -/
theorem OnceAll.apart {G : BG} (h : OnceAll G) {o o' : Nat} {b b' : Blob} (ho : o ≠ o') (hb : G o = some b)
    (hb' : G o' = some b') : ∀ r ∈ blockDefs b, r ∉ blockDefs b' := by
  intro r hr hr'
  obtain ⟨x, hx⟩ := gDefSite_of_defs hb hr
  obtain ⟨x', hx'⟩ := gDefSite_of_defs hb' hr'
  exact ho (Prod.mk.inj (h r _ _ hx hx')).1

/-! ## Lists -/

theorem mem_flatMap_filter {α β : Type} {f : α → List β} {p : α → Bool} {l : List α} {r : β}
    (h : r ∈ (l.filter p).flatMap f) : r ∈ l.flatMap f := by
  obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 h
  exact List.mem_flatMap.2 ⟨a, (List.mem_filter.1 ha).1, hr⟩

theorem nodup_flatMap_filter {α β : Type} (f : α → List β) (p : α → Bool) :
    ∀ {l : List α}, (l.flatMap f).Nodup → ((l.filter p).flatMap f).Nodup
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨h1, h2, h3⟩ := List.nodup_append.1 h
    have ih := nodup_flatMap_filter f p h2
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.flatMap_cons]
      exact List.nodup_append.2 ⟨h1, ih, fun x hx y hy => h3 x hx y (mem_flatMap_filter hy)⟩
    · rw [List.filter_cons_of_neg hp]; exact ih

/-- In a `flatMap` without an element twice, an element has one owner. -/
theorem flatMap_owner {α β : Type} (f : α → List β) :
    ∀ {l : List α}, (l.flatMap f).Nodup → ∀ {a a' : α} {r : β}, a ∈ l → a' ∈ l → r ∈ f a → r ∈ f a' → a = a'
  | [], _, _, _, _, ha, _, _, _ => by cases ha
  | x :: l, h, a, a', r, ha, ha', hr, hr' => by
    rw [List.flatMap_cons] at h
    obtain ⟨h1, h2, h3⟩ := List.nodup_append.1 h
    rcases List.mem_cons.1 ha with e | hm
    · rcases List.mem_cons.1 ha' with e' | hm'
      · rw [e, e']
      · rw [e] at hr
        exact absurd rfl (h3 r hr r (List.mem_flatMap.2 ⟨a', hm', hr'⟩))
    · rcases List.mem_cons.1 ha' with e' | hm'
      · rw [e'] at hr'
        exact absurd rfl (h3 r hr' r (List.mem_flatMap.2 ⟨a, hm, hr⟩))
      · exact flatMap_owner f h2 hm hm' hr hr'

/-- Four lists in the order of the body of a view block: the fills in front, the raw destinations, the request
destinations, the fills at the end. -/
theorem nodup_mix {α : Type} {E D Q S : List α} (hX : (E ++ (Q ++ S)).Nodup) (hD : D.Nodup)
    (hdis : ∀ r ∈ D, r ∉ E ++ (Q ++ S)) : (E ++ (D ++ Q) ++ S).Nodup := by
  obtain ⟨hE, hQS, hEQS⟩ := List.nodup_append.1 hX
  obtain ⟨hQ, hS, hQS'⟩ := List.nodup_append.1 hQS
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hE, List.nodup_append.2 ⟨hD, hQ, fun a ha b hb e => ?_⟩,
    fun a ha b hb e => ?_⟩, hS, fun a ha b hb e => ?_⟩
  · subst e
    exact hdis a ha (List.mem_append_right _ (List.mem_append_left _ hb))
  · subst e
    rcases List.mem_append.1 hb with h | h
    · exact hdis a h (List.mem_append_left _ ha)
    · exact hEQS a ha a (List.mem_append_left _ h) rfl
  · subst e
    rcases List.mem_append.1 ha with h | h
    · exact hEQS a h a (List.mem_append_right _ hb) rfl
    · rcases List.mem_append.1 h with h | h
      · exact hdis a h (List.mem_append_right _ (List.mem_append_right _ hb))
      · exact hQS' a h a hb rfl

/-! ## The definitions of a block of the view -/

theorem dsts_renV (u : Nat → Nat) (l : List Pole) :
    (l.map (renPole u)).filterMap aliasDst = (l.filterMap aliasDst).map u := dsts_ren u l

theorem map_unproxy_id {cond : TM (Nat × List Nat)} {l : List Nat} (h : ∀ r ∈ l, HoonMap.get cond r = none) :
    l.map (unproxy cond) = l := by
  have : ∀ r ∈ l, unproxy cond r = r := fun r hr => by simp [unproxy, h r hr]
  calc l.map (unproxy cond) = l.map id := List.map_congr_left this
    _ = l := List.map_id l

/-- The request destinations at a block, in the view. -/
abbrev reqDst (s : GenSf TM) (k : Nat) : List Nat := (reqOps s.soft k).filterMap aliasDst

/-- **The block of the view at a label that is not 0**: the parameters of the raw block, and as destinations the
fills in front, the raw destinations, the request destinations, the fills at the end, when the definitions of
the raw block and of the requests at it are no proxies. -/
theorem preViewN_blk_defs (nex : NextL LS) {s : GenSf TM} {k : Nat} {b : Blob} (hk : k ≠ 0)
    (hb : HoonMap.get s.g.blocks k = some b) (hprox : ∀ r ∈ blockDefs b, HoonMap.get s.g.cond r = none)
    (hq : ∀ r ∈ reqDst s k, HoonMap.get s.g.cond r = none) :
    ∃ vb, preViewN nex s k = some vb ∧ vb.par = b.par ∧
      vb.body.filterMap aliasDst = entOwn nex s k ++ (b.body.filterMap aliasDst ++ reqDst s k) ++ entSoft nex s k := by
  refine ⟨_, by unfold preViewN; rw [if_neg hk, hb]; rfl, ?_, ?_⟩
  · exact map_unproxy_id (fun r hr => hprox r (List.mem_append_left _ hr))
  · show (fillOps (entOwn nex s k) ++ (b.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)) ++
        fillOps (entSoft nex s k)).filterMap aliasDst = _
    rw [List.filterMap_append, List.filterMap_append, fillOps_dst, fillOps_dst, List.map_append,
      List.filterMap_append, dsts_renV, dsts_renV,
      map_unproxy_id (fun r hr => hprox r (List.mem_append_right _ hr)), map_unproxy_id hq]

/-- A definition of a block of the view, by its kind. -/
theorem preViewN_mem_defs (nex : NextL LS) {s : GenSf TM}
    (hprox : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ r ∈ blockDefs b, HoonMap.get s.g.cond r = none)
    (hq : ∀ k, ∀ r ∈ reqDst s k, HoonMap.get s.g.cond r = none) {k : Nat} {vb : Blob}
    (hv : preViewN nex s k = some vb) {r : Nat} (hr : r ∈ blockDefs vb) :
    (k = 0 ∧ r ∈ flattenNeed nex.laz.sure.ned) ∨
      (k ≠ 0 ∧ ((∃ b, HoonMap.get s.g.blocks k = some b ∧ r ∈ blockDefs b) ∨ r ∈ entOwn nex s k ∨
        r ∈ reqDst s k ∨ r ∈ entSoft nex s k)) := by
  by_cases hk : k = 0
  · subst hk
    rw [preViewN_zero] at hv
    cases hv
    have hr' : r ∈ ([] : List Nat) ++ (fillOps (flattenNeed nex.laz.sure.ned)).filterMap aliasDst := hr
    rw [fillOps_dst] at hr'
    exact Or.inl ⟨rfl, by simpa using hr'⟩
  · right
    refine ⟨hk, ?_⟩
    cases hg : HoonMap.get s.g.blocks k with
    | none =>
      unfold preViewN at hv
      rw [if_neg hk, hg] at hv
      cases hv
    | some b =>
      obtain ⟨vb', hv', hp, hd⟩ := preViewN_blk_defs nex hk hg (hprox k b hg) (hq k)
      rw [hv] at hv'
      cases hv'
      have hr' : r ∈ vb.par ++ vb.body.filterMap aliasDst := hr
      rw [hp, hd] at hr'
      rcases List.mem_append.1 hr' with h | h
      · exact Or.inl ⟨b, rfl, List.mem_append_left _ h⟩
      · rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · exact Or.inr (Or.inl h)
          · rcases List.mem_append.1 h with h | h
            · exact Or.inl ⟨b, rfl, List.mem_append_right _ h⟩
            · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))

/-! ## The assembly -/

/-- **THE ASSEMBLY OF (ONCE-ALL), over lists**: `RawOnce s` and, of the lists that the view adds to the raw
blocks (the sure need at block 0; at a block the fills in front `entOwn`, the request destinations, the fills at
the end `entSoft`): none holds a register twice, two of them at different blocks share none, none shares one with
the sure need, and no raw block defines a register of one. -/
theorem onceAll_preViewN {nex : NextL LS} {s : GenSf TM} (hraw : RawOnce s)
    (hprox : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ r ∈ blockDefs b, HoonMap.get s.g.cond r = none)
    (hq : ∀ k, ∀ r ∈ reqDst s k, HoonMap.get s.g.cond r = none)
    (hsnd : (flattenNeed nex.laz.sure.ned).Nodup)
    (hXnd : ∀ k, (entOwn nex s k ++ (reqDst s k ++ entSoft nex s k)).Nodup)
    (hXX : ∀ k k', k ≠ k' → ∀ r ∈ entOwn nex s k ++ (reqDst s k ++ entSoft nex s k),
      r ∉ entOwn nex s k' ++ (reqDst s k' ++ entSoft nex s k'))
    (hXs : ∀ k, ∀ r ∈ entOwn nex s k ++ (reqDst s k ++ entSoft nex s k), r ∉ flattenNeed nex.laz.sure.ned)
    (hXraw : ∀ k, ∀ r ∈ entOwn nex s k ++ (reqDst s k ++ entSoft nex s k), ∀ o b,
      HoonMap.get s.g.blocks o = some b → r ∉ blockDefs b)
    (hsraw : ∀ r ∈ flattenNeed nex.laz.sure.ned, ∀ o b, HoonMap.get s.g.blocks o = some b → r ∉ blockDefs b) :
    OnceAll (preViewN nex s) := by
  have hX : ∀ {k r}, (r ∈ entOwn nex s k ∨ r ∈ reqDst s k ∨ r ∈ entSoft nex s k) →
      r ∈ entOwn nex s k ++ (reqDst s k ++ entSoft nex s k) := by
    intro k r h
    rcases h with h | h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ (List.mem_append_right _ h)
  refine onceAll_of_blocks (fun o vb hv => ?_) (fun o o' vb vb' ho hv hv' r hr hr' => ?_)
  · by_cases hk : o = 0
    · subst hk
      rw [preViewN_zero] at hv
      cases hv
      refine ⟨?_, fun r hr => by cases hr⟩
      show ((fillOps (flattenNeed nex.laz.sure.ned)).filterMap aliasDst).Nodup
      rw [fillOps_dst]; exact hsnd
    · cases hg : HoonMap.get s.g.blocks o with
      | none =>
        unfold preViewN at hv
        rw [if_neg hk, hg] at hv
        cases hv
      | some b =>
        obtain ⟨vb', hv', hp, hd⟩ := preViewN_blk_defs nex hk hg (hprox o b hg) (hq o)
        rw [hv] at hv'
        cases hv'
        have hB : BlkOnce b := OnceAll.blk hraw hg
        rw [BlkOnce, hp, hd]
        refine ⟨nodup_mix (hXnd o) hB.1 (fun r hr hm =>
          hXraw o r hm o b hg (List.mem_append_right _ hr)), fun r hr hm => ?_⟩
        rcases List.mem_append.1 hm with h | h
        · rcases List.mem_append.1 h with h | h
          · exact hXraw o r (hX (Or.inl h)) o b hg (List.mem_append_left _ hr)
          · rcases List.mem_append.1 h with h | h
            · exact hB.2 r hr h
            · exact hXraw o r (hX (Or.inr (Or.inl h))) o b hg (List.mem_append_left _ hr)
        · exact hXraw o r (hX (Or.inr (Or.inr h))) o b hg (List.mem_append_left _ hr)
  · rcases preViewN_mem_defs nex hprox hq hv hr with ⟨h0, hs⟩ | ⟨hn, h⟩
    · rcases preViewN_mem_defs nex hprox hq hv' hr' with ⟨h0', _⟩ | ⟨hn', h'⟩
      · exact ho (h0.trans h0'.symm)
      · rcases h' with ⟨b', hb', hd'⟩ | h'
        · exact hsraw r hs o' b' hb' hd'
        · exact hXs o' r (hX h') hs
    · rcases preViewN_mem_defs nex hprox hq hv' hr' with ⟨h0', hs'⟩ | ⟨hn', h'⟩
      · rcases h with ⟨b, hb, hd⟩ | h
        · exact hsraw r hs' o b hb hd
        · exact hXs o r (hX h) hs'
      · rcases h with ⟨b, hb, hd⟩ | h
        · rcases h' with ⟨b', hb', hd'⟩ | h'
          · exact OnceAll.apart hraw ho hb hb' r hd hd'
          · exact hXraw o' r (hX h') o b hb hd
        · rcases h' with ⟨b', hb', hd'⟩ | h'
          · exact hXraw o r (hX h) o' b' hb' hd'
          · exact hXX o o' ho r (hX h) (hX h')

/-! ## The need: `Post.nodup`, `Post.once`, `PreOptN.nreq` -/

theorem softHome_none_some {s : GenSf TM} {o k : Nat} (h1 : (softHome s o == Option.none) = true)
    (h2 : (softHome s o == some k) = true) : False := by
  have e1 : softHome s o = Option.none := by simpa using h1
  rw [e1] at h2
  simp at h2

/-- An entry is filled at one place of the view. -/
theorem ent_apart {nex : NextL LS} {s : GenSf TM} (hnd : (needRegs nex).Nodup) :
    (∀ k, (entOwn nex s k).Nodup ∧ (entSoft nex s k).Nodup) ∧
    (∀ k k' r, r ∈ entOwn nex s k → r ∈ entOwn nex s k' → k = k') ∧
    (∀ k k' r, r ∈ entSoft nex s k → r ∈ entSoft nex s k' → k = k') ∧
    (∀ k k' r, r ∈ entOwn nex s k → r ∉ entSoft nex s k') ∧
    (∀ k r, r ∈ entOwn nex s k ∨ r ∈ entSoft nex s k → r ∈ needRegs nex ∧ r ∉ flattenNeed nex.laz.sure.ned) := by
  obtain ⟨hs, he, hse⟩ := List.nodup_append.1 hnd
  refine ⟨fun k => ⟨nodup_flatMap_filter _ _ he, nodup_flatMap_filter _ _ he⟩, fun k k' r h h' => ?_,
    fun k k' r h h' => ?_, fun k k' r h h' => ?_, fun k r h => ?_⟩
  · obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 h
    obtain ⟨a', ha', hr'⟩ := List.mem_flatMap.1 h'
    obtain ⟨m, p⟩ := List.mem_filter.1 ha
    obtain ⟨m', p'⟩ := List.mem_filter.1 ha'
    have e := flatMap_owner _ he m m' hr hr'
    subst e
    simp only [Bool.and_eq_true, beq_iff_eq] at p p'
    exact p.2.symm.trans p'.2
  · obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 h
    obtain ⟨a', ha', hr'⟩ := List.mem_flatMap.1 h'
    obtain ⟨m, p⟩ := List.mem_filter.1 ha
    obtain ⟨m', p'⟩ := List.mem_filter.1 ha'
    have e := flatMap_owner _ he m m' hr hr'
    subst e
    have e1 : softHome s a.o = some k := by simpa using p
    have e2 : softHome s a.o = some k' := by simpa using p'
    rw [e1] at e2
    exact Option.some.inj e2
  · obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 h
    obtain ⟨a', ha', hr'⟩ := List.mem_flatMap.1 h'
    obtain ⟨m, p⟩ := List.mem_filter.1 ha
    obtain ⟨m', p'⟩ := List.mem_filter.1 ha'
    have e := flatMap_owner _ he m m' hr hr'
    subst e
    simp only [Bool.and_eq_true] at p
    exact softHome_none_some p.1 p'
  · have hm : r ∈ nex.laz.ents.flatMap fun e => flattenNeed e.sure.ned := by
      rcases h with h | h
      · exact mem_flatMap_filter h
      · exact mem_flatMap_filter h
    exact ⟨List.mem_append_right _ hm, fun hsr => hse r hsr r hm rfl⟩

/-- **What the assembly asks of the requests alone.** -/
structure ReqDefs (s : GenSf TM) : Prop where
  /-- a request register is no proxy (`Home.nprox` of (FAM-HOME)) -/
  nprox : ∀ k, ∀ r ∈ reqDst s k, HoonMap.get s.g.cond r = none
  /-- one head block names no request register twice (`CallP.nodup` of `PreR`, one call per head) -/
  nodup : ∀ k, (reqDst s k).Nodup
  /-- two head blocks share no request register (`Home.oth` of (FAM-HOME)) -/
  apart : ∀ k k', k ≠ k' → ∀ r ∈ reqDst s k, r ∉ reqDst s k'
  /-- no raw block defines a request register (`Home.par`; `Home.blk`, `CallP.bond`, the shapes of `plain`) -/
  raw : ∀ k, ∀ r ∈ reqDst s k, ∀ o b, HoonMap.get s.g.blocks o = some b → r ∉ blockDefs b

/-- **THE ASSEMBLY OF (ONCE-ALL) AT THE END**: `RawOnce s`, the posts of the need (`(needRegs nex).Nodup`:
`Post.nodup`; `nodef`: `Post.once`; `nreq`: `PreOptN.nreq`), the field `proxy` (first half), and `ReqDefs`. -/
theorem onceAll_preViewN_need {nex : NextL LS} {s : GenSf TM} (hraw : RawOnce s)
    (hprox : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ r ∈ blockDefs b, HoonMap.get s.g.cond r = none)
    (hnd : (needRegs nex).Nodup)
    (hnodef : ∀ r ∈ needRegs nex, ∀ o b, HoonMap.get s.g.blocks o = some b → r ∉ blockDefs b)
    (hnreq : ∀ r ∈ needRegs nex, ∀ k, r ∉ (reqOps s.soft k).filterMap aliasDst)
    (hQ : ReqDefs s) : OnceAll (preViewN nex s) := by
  obtain ⟨hE1, hE2, hE3, hE4, hE5⟩ := ent_apart (s := s) hnd
  have cases3 : ∀ {k r}, r ∈ entOwn nex s k ++ (reqDst s k ++ entSoft nex s k) →
      r ∈ entOwn nex s k ∨ r ∈ reqDst s k ∨ r ∈ entSoft nex s k := by
    intro k r h
    rcases List.mem_append.1 h with h | h
    · exact Or.inl h
    · rcases List.mem_append.1 h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  refine onceAll_preViewN hraw hprox hQ.nprox (List.nodup_append.1 hnd).1 (fun k => ?_)
    (fun k k' hk r hr hr' => ?_) (fun k r hr hs => ?_) (fun k r hr o b hb hd => ?_)
    (fun r hr => hnodef r (List.mem_append_left _ hr))
  · refine List.nodup_append.2 ⟨(hE1 k).1, List.nodup_append.2 ⟨hQ.nodup k, (hE1 k).2, fun a ha b hb e => ?_⟩,
      fun a ha b hb e => ?_⟩
    · subst e
      exact hnreq a (hE5 k a (Or.inr hb)).1 k ha
    · subst e
      rcases List.mem_append.1 hb with h | h
      · exact hnreq a (hE5 k a (Or.inl ha)).1 k h
      · exact hE4 k k a ha h
  · rcases cases3 hr with h | h | h
    · rcases cases3 hr' with h' | h' | h'
      · exact hk (hE2 k k' r h h')
      · exact hnreq r (hE5 k r (Or.inl h)).1 k' h'
      · exact hE4 k k' r h h'
    · rcases cases3 hr' with h' | h' | h'
      · exact hnreq r (hE5 k' r (Or.inl h')).1 k h
      · exact hQ.apart k k' hk r h h'
      · exact hnreq r (hE5 k' r (Or.inr h')).1 k h
    · rcases cases3 hr' with h' | h' | h'
      · exact hE4 k' k r h' h
      · exact hnreq r (hE5 k r (Or.inr h)).1 k' h'
      · exact hk (hE3 k k' r h h')
  · rcases cases3 hr with h | h | h
    · exact (hE5 k r (Or.inl h)).2 hs
    · exact hnreq r (List.mem_append_left _ hs) k h
    · exact (hE5 k r (Or.inr h)).2 hs
  · rcases cases3 hr with h | h | h
    · exact hnodef r (hE5 k r (Or.inl h)).1 o b hb hd
    · exact hQ.raw k r h o b hb hd
    · exact hnodef r (hE5 k r (Or.inr h)).1 o b hb hd

/-! ## The requests: what (FAM-HOME) pays -/

/-- A request register at a head block is a register of the need of a recorded request of an open call with that
head, so of the family of the call. -/
theorem reqDst_fam {s : GenSf TM} {k r : Nat} (h : r ∈ reqDst s k) :
    ∃ x e, HoonMap.get s.soft x = some e ∧ e.head = k ∧ Fam s x e r := by
  obtain ⟨x, e, q, hx, hk, hq, hrq⟩ := dsts_reqOps1 (show r ∈ dsts (reqOps s.soft k) from h)
  exact ⟨x, e, hx, hk, Or.inr (Or.inl ⟨q, hq, hrq⟩)⟩

/-! ## (Q-NODUP): one head block names no request register twice -/

theorem dsts_flatMap {α : Type} (l : List α) (f : α → List Pole) :
    dsts (l.flatMap f) = l.flatMap fun a => dsts (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, dsts_append, ih]

/-- The request destinations of a head block: the registers of the needs of the requests of the open calls whose
head it is. -/
theorem reqDst_eq (s : GenSf TM) (k : Nat) :
    reqDst s k = ((TreapMap.tap s.soft).filter fun p => p.2.head == k).flatMap fun p =>
      p.2.req.flatMap fun q => flattenNeed q.2.1 := by
  show dsts (reqOps s.soft k) = _
  rw [reqOps_split, dsts_append, dsts_none (fun op hop => by
    obtain ⟨x, e, q, -, -, -, rfl⟩ := mem_celsOf hop
    rfl), List.nil_append]
  simp only [fillsOf, dsts_flatMap, dsts_fillOps]

/-- A filter of a list of pairs with distinct keys whose hits share their key keeps at most one pair. -/
theorem filter_le_one {α : Type} (P : Nat × α → Bool) :
    ∀ {l : List (Nat × α)}, (l.map Prod.fst).Nodup →
      (∀ p p', p ∈ l → p' ∈ l → P p = true → P p' = true → p.1 = p'.1) →
      l.filter P = [] ∨ ∃ p ∈ l, l.filter P = [p]
  | [], _, _ => Or.inl rfl
  | a :: l, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases ha : P a = true
    · right
      refine ⟨a, List.mem_cons_self, ?_⟩
      rw [List.filter_cons_of_pos ha]
      have : l.filter P = [] := by
        rw [List.filter_eq_nil_iff]
        intro p' hp' hP'
        have e := h a p' List.mem_cons_self (List.mem_cons_of_mem _ hp') ha hP'
        exact hnd.1 (e ▸ List.mem_map.2 ⟨p', hp', rfl⟩)
      rw [this]
    · rw [List.filter_cons_of_neg ha]
      rcases filter_le_one P hnd.2 (fun p p' hp hp' => h p p' (List.mem_cons_of_mem _ hp)
        (List.mem_cons_of_mem _ hp')) with e | ⟨p, hp, e⟩
      · exact Or.inl e
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, e⟩

/-- **(Q-NODUP)**: one head block names no request register twice.  `hok`: `StOK` (the head of a call is its
label plus one, `CallShape.pos`, so a head block is the head of one call); `hcall`: `CallP.nodup` of every open
call (`PreR.call`, at the walk's end by `run_preR_of`). -/
theorem reqDst_nodup {s : GenSf TM} (hok : StOK s)
    (hcall : ∀ o e, HoonMap.get s.soft o = some e → (e.req.reverse.flatMap fun q => flattenNeed q.2.1).Nodup)
    (k : Nat) : (reqDst s k).Nodup := by
  rw [reqDst_eq]
  have hget : ∀ p ∈ TreapMap.tap s.soft, HoonMap.get s.soft p.1 = some p.2 :=
    fun p hp => (TreapMap.mem_tap s.soft p.1 p.2).1 hp
  rcases filter_le_one (fun p : Nat × SoftCall => p.2.head == k) (by
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        exact (TreapMap.tap_pairwise s.soft).imp fun h => h.1)
      (fun p p' hp hp' h1 h2 => by
        have e1 := (hok.dom.shape p.1 p.2 (hget p hp)).pos.2.2
        have e2 := (hok.dom.shape p'.1 p'.2 (hget p' hp')).pos.2.2
        have a1 : p.2.head = k := by simpa using h1
        have a2 : p'.2.head = k := by simpa using h2
        omega) with e | ⟨p, hp, e⟩
  · rw [e]; exact List.nodup_nil
  · rw [e, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have := nodup_flatMap_reverse p.2.req.reverse (fun q => flattenNeed q.2.1) (hcall p.1 p.2 (hget p hp))
    rwa [List.reverse_reverse] at this

/-- **`ReqDefs` from (FAM-HOME) and `StOK`**, with the two clauses that (FAM-HOME) does not pay as hypotheses:
`nodup` (pairs 4 and 8 of the list of run one) and "no op of a raw block writes a request register" (pair 6, the
half of the ops). -/
theorem reqDefs_fam {s : GenSf TM} (hok : StOK s) (hH : FamHome s)
    (hprox : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ r ∈ blockDefs b, HoonMap.get s.g.cond r = none)
    (hnd : ∀ k, (reqDst s k).Nodup)
    (hdst : ∀ k, ∀ r ∈ reqDst s k, ∀ o b, HoonMap.get s.g.blocks o = some b → r ∉ b.body.filterMap aliasDst) :
    ReqDefs s := by
  refine ⟨fun k r hr => ?_, hnd, fun k k' hk r hr hr' => ?_, fun k r hr o b hb hd => ?_⟩
  · obtain ⟨x, e, hx, -, hf⟩ := reqDst_fam hr
    exact (hH x e hx r hf).nprox
  · obtain ⟨x, e, hx, hh, hf⟩ := reqDst_fam hr
    obtain ⟨x', e', q', hx', hh', hq', hrq'⟩ := dsts_reqOps1 (show r ∈ dsts (reqOps s.soft k') from hr')
    have hne : x' ≠ x := by
      intro e1
      subst e1
      rw [hx] at hx'
      cases hx'
      exact hk (hh.symm.trans hh')
    exact (hH x e hx r hf).oth x' e' hx' hne q' hq' hrq'
  · obtain ⟨x, e, hx, -, hf⟩ := reqDst_fam hr
    have hd' : r ∈ b.par ++ b.body.filterMap aliasDst := hd
    rcases List.mem_append.1 hd' with h | h
    · have hu : HoonMap.get (unpM s.g) o = some (renBlob (unproxy s.g.cond) b) := by rw [get_unpM, hb]; rfl
      refine (hH x e hx r hf).par o _ hu ?_
      show r ∈ b.par.map (unproxy s.g.cond)
      rw [map_unproxy_id (fun y hy => hprox o b hb y (List.mem_append_left _ hy))]
      exact h
    · exact hdst k r hr o b hb h

/-! ## (Q-DST): no op of a raw block writes a request register -/

theorem dst_ren_mem {u : Nat → Nat} {l : List Pole} {r : Nat} (hr : r ∈ dsts l) (hu : u r = r) :
    r ∈ (l.map (renPole u)).flatMap poleRegs := by
  have h1 : u r ∈ dsts (l.map (renPole u)) := by rw [dsts_ren]; exact List.mem_map.2 ⟨r, hr, rfl⟩
  rw [hu] at h1
  obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 h1
  exact List.mem_flatMap.2 ⟨op, hop, aliasDst_mem hd⟩

theorem hme_noDst {p : Pole} (h : Pole.isHme p = true) : aliasDst p = none := by
  cases p <;> first | rfl | cases h

theorem dropLast_mapV {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).dropLast = l.dropLast.map f
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by
    show f a :: ((b :: l).map f).dropLast = f a :: (b :: l).dropLast.map f
    rw [dropLast_mapV f (b :: l)]

/-- A destination of a body that ends in a `%hme` is a destination of the body without its last op. -/
theorem dsts_dropLast_hme : ∀ {l : List Pole}, l.getLast?.map Pole.isHme = some true →
    ∀ {r : Nat}, r ∈ dsts l → r ∈ dsts l.dropLast
  | [], _, r, hr => by cases hr
  | [a], h, r, hr => by
    have ha : Pole.isHme a = true := by simpa using h
    simp [dsts, hme_noDst ha] at hr
  | a :: b :: l, h, r, hr => by
    have h' : (b :: l).getLast?.map Pole.isHme = some true := by simpa [List.getLast?_cons_cons] using h
    have hr' : r ∈ dsts [a] ++ dsts (b :: l) := by rw [← dsts_append]; exact hr
    show r ∈ dsts ([a] ++ (b :: l).dropLast)
    rw [dsts_append]
    rcases List.mem_append.1 hr' with h1 | h1
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (dsts_dropLast_hme h' h1)

/-- **(Q-DST)**: no op of a raw block writes a register of the need of a recorded request.  Off the home blocks
of the call: `Home.blk`.  At the block of the bond: `hbond` (`CallP.bond` of `PreR`).  At `plain`: its shape by
the kind (`plain0` and `Home.pro`; `plain1`; `plain2x`).  At the epilogue of a deferred `%mean`: `Home.epi` and
(EPI-SHAPE).  At `last`: (LAST-EMPTY). -/
theorem reqDst_noDst {s : GenSf TM} (hok : StOK s) (hH : FamHome s)
    (hprox : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ r ∈ blockDefs b, HoonMap.get s.g.cond r = none)
    (hbond : ∀ o e, HoonMap.get s.soft o = some e → ∀ bO, HoonMap.get s.g.blocks o = some bO →
      ∀ r, (∃ q ∈ e.req, r ∈ flattenNeed q.2.1) →
        r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap aliasDst) :
    ∀ k, ∀ r ∈ reqDst s k, ∀ y b, HoonMap.get s.g.blocks y = some b → r ∉ b.body.filterMap aliasDst := by
  intro k r hr y b hb hd
  obtain ⟨x, e, q, hx, hk, hq, hrq⟩ := dsts_reqOps1 (show r ∈ dsts (reqOps s.soft k) from hr)
  have hHome := hH x e hx r (Or.inr (Or.inl ⟨q, hq, hrq⟩))
  have hS := hok.dom.shape x e hx
  have hu : unproxy s.g.cond r = r := by
    simp [unproxy, hprox y b hb r (List.mem_append_right _ hd)]
  have hub : HoonMap.get (unpM s.g) y = some (renBlob (unproxy s.g.cond) b) := by rw [get_unpM, hb]; rfl
  by_cases hhome : HomeB x e y
  · rcases hhome with h | h | ⟨hk2, body, haux⟩ | h
    · rw [h] at hb
      refine hbond x e hx b hb r ⟨q, hq, hrq⟩ ?_
      have h1 : unproxy s.g.cond r ∈ dsts (b.body.map (renPole (unproxy s.g.cond))) := by
        rw [dsts_ren]; exact List.mem_map.2 ⟨r, hd, rfl⟩
      rw [hu] at h1
      exact h1
    · rw [h] at hb
      have hkin := hS.kin
      rcases Nat.lt_or_ge e.kin 1 with h0 | h1
      · have k0 : e.kin = 0 := by omega
        rw [hS.plain0 k0] at hb
        cases hb
        have hd' : r = e.pro := by simpa [softCallP_dst] using hd
        exact hHome.pro x e hx k0 hd'.symm
      · rcases Nat.lt_or_ge e.kin 2 with h1' | h2
        · have k1 : e.kin = 1 := by omega
          rw [hS.plain1 k1] at hb
          cases hb
          simp at hd
        · have k2 : e.kin = 2 := by omega
          obtain ⟨ep, body, haux, -⟩ := hS.aux2 k2
          rw [hS.plain2x k2 ep body haux] at hb
          cases hb
          simp [aliasDst] at hd
    · obtain ⟨b', hb', -, -, hl⟩ := hS.epi hk2 y body haux
      rw [hb] at hb'
      cases hb'
      have h1 : r ∈ dsts b.body.dropLast := dsts_dropLast_hme hl hd
      refine (hHome.epi y body _ hk2 haux hub) (List.mem_append_left _ ?_)
      show r ∈ ((b.body.map (renPole (unproxy s.g.cond))).dropLast).flatMap poleRegs
      rw [dropLast_mapV]
      exact dst_ren_mem h1 hu
    · rw [h] at hb
      rw [hS.lastE] at hb
      cases hb
      simp at hd
  · exact hHome.blk y _ hub hhome (List.mem_append_left _ (dst_ren_mem hd hu))

/-- **`ReqDefs` at a state with `PreR`** (the walk's end: `run_preR_of`, `run_preR_of_none`), (FAM-HOME) and the
first half of the field `proxy`. -/
theorem reqDefs_preR {need : Bell → Option NeedOrd} {P : Nat → Nat → Prop} {s : GenSf TM} (hR : PreR need s P)
    (hH : FamHome s)
    (hprox : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ r ∈ blockDefs b, HoonMap.get s.g.cond r = none) :
    ReqDefs s :=
  reqDefs_fam hR.ok hH hprox (reqDst_nodup hR.ok (fun o e he => (hR.call o e he).nodup))
    (reqDst_noDst hR.ok hH hprox (fun o e he bO hbO r hr => ((hR.call o e he).bond bO hbO).2.1 r (Or.inl hr)))

/-- **(ONCE-ALL) OF THE VIEW AT A STATE OF THE WALK**: `RawOnce s`, the first half of the field `proxy`, the
three posts of the need, `PreR` and (FAM-HOME). -/
theorem onceAll_preViewN_preR {need : Bell → Option NeedOrd} {P : Nat → Nat → Prop} {nex : NextL LS}
    {s : GenSf TM} (hraw : RawOnce s)
    (hprox : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ r ∈ blockDefs b, HoonMap.get s.g.cond r = none)
    (hnd : (needRegs nex).Nodup)
    (hnodef : ∀ r ∈ needRegs nex, ∀ o b, HoonMap.get s.g.blocks o = some b → r ∉ blockDefs b)
    (hnreq : ∀ r ∈ needRegs nex, ∀ k, r ∉ (reqOps s.soft k).filterMap aliasDst)
    (hR : PreR need s P) (hH : FamHome s) : OnceAll (preViewN nex s) :=
  onceAll_preViewN_need hraw hprox hnd hnodef hnreq (reqDefs_preR hR hH hprox)

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.onceAll_of_blocks
#print axioms Formalization.SkaModel.Total.OnceAll.blk
#print axioms Formalization.SkaModel.Total.OnceAll.apart
#print axioms Formalization.SkaModel.Total.preViewN_blk_defs
#print axioms Formalization.SkaModel.Total.onceAll_preViewN
#print axioms Formalization.SkaModel.Total.onceAll_preViewN_need
#print axioms Formalization.SkaModel.Total.reqDst_nodup
#print axioms Formalization.SkaModel.Total.reqDefs_fam
#print axioms Formalization.SkaModel.Total.reqDst_noDst
#print axioms Formalization.SkaModel.Total.onceAll_preViewN_preR
