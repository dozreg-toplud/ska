import lemmas.Glue.GuardCallsH

/-!
# `SixNextA false`: the `%6` arm for a goal `%next` keeps `InvA false` (track H8, 2026-12-09)

The one open arm of `runGX_lch` (`Glue/GuardCallsH.lean`), proved at `nn = false`:

* puts at a label with no annotation (`invA_put`), and the steps of `+fork`: `KPA.oo'`, `KPA.emir'`,
  `KPA.insertHop'` (the body moves to `o2`: its edges into annotated labels were `CellOut` by the body,
  since `a` has no annotation), `KPA.copyTag'`, `KPA.idM'`, `KPA.getCond'`, `KPA.proxy'`, `kpa_forkNeedGo`,
  `kpa_forkSure`, the mutual `kpa_forkLoop` / `kpa_forkForks` / `kpa_forkBonds`, `kpa_forkL`;
* `+sect`: the folds of `sectStep` touch `cond` and `re` only and give the join fresh parameters; the
  `jabBlock` of the join's parameters keeps `par` since every annotated register is below `re`
  (`InvA.kre`, track H8) and no old parameter is annotated; the `lens-hop`s of the fork ends keep the
  edges (same body, same target) at `nn = false` (they pass `~`); no frame through the branch runs is
  needed;
* the register facts of the branch goals (`rs_forkL`, `rs_forkSure`, `leap_gu`) from track U's counts;
  `lzL_of_ent` (the converse of `lzL_ent`);
* **`kpa_sixNextLC`**, **`sixNextA_false`**, and the consequences at `nn = false` with no `%6` premise:
  **`runGX_lch_false`**, **`topKerfA_lch_false`**.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map] [HoonMapKeys Map] {nn : Bool}

/-! ## A put at a label with no annotation -/

/-- **A put at a label `o` with no annotation** keeps `InvA`, for a block whose jumps go below `bo` (and
pass no `~` if `nn`), whose edges into annotated labels are `ClqYes` or `CellOut` at `o`, and whose splits
are guarded in its body. -/
theorem invA_put {K : Nat → Nat → Prop} {g : Comp.Gen Map} (hI : InvA nn K g) {o : Nat} (ho : FL K g.bo o)
    {b : Blob} (hn : nn = true → ∀ j ∈ getJmps b.fin, Option.none ∉ j.args)
    (hj : ∀ j ∈ getJmps b.fin, j.there < g.bo)
    (he : ∀ j ∈ getJmps b.fin, ∀ s, K j.there s → ClqYes b.fin s j.there ∨ CellOut K o b s)
    (hs : GuardedBody b.body) : InvA nn K { g with blocks := HoonMap.put g.blocks o b } := by
  have hget : ∀ o', HoonMap.get (HoonMap.put g.blocks o b) o' =
      if o' = o then some b else HoonMap.get g.blocks o' := by
    intro o'; rw [HoonMap.get_put]
  refine ⟨⟨?_, ?_, hI.ok.zero, ?_, ?_⟩, hI.drop, ?_, hI.kin, hI.kre⟩
  · intro hnn o' b' hb' j hjm
    rw [hget] at hb'; split at hb'
    · cases hb'; exact hn hnn j hjm
    · exact hI.ok.noNone hnn o' b' hb' j hjm
  · intro o' b' s hb' hk
    rw [hget] at hb'; split at hb'
    · rename_i eo; subst eo; exact absurd hk (ho.2 s)
    · exact hI.ok.par o' b' s hb' hk
  · intro o' b' j s hb' hjm hk
    rw [hget] at hb'; split at hb'
    · rename_i eo; subst eo; cases hb'; exact he j hjm s hk
    · exact hI.ok.edge o' b' j s hb' hjm hk
  · intro o' b' hb' i p s hp hsp
    rw [hget] at hb'; split at hb'
    · cases hb'; exact Or.inl (hs i p s hp hsp)
    · exact hI.ok.split o' b' hb' i p s hp hsp
  · intro o' b' hb'
    rw [hget] at hb'; split at hb'
    · rename_i eo; subst eo; cases hb'; exact ⟨ho.1, hj⟩
    · exact hI.below o' b' hb'

/-- **New parameters of a block** keep `InvA` when none of them is annotated there. -/
theorem invA_setPar {K : Nat → Nat → Prop} {g : Comp.Gen Map} (hI : InvA nn K g) {o : Nat} {b : Blob}
    (hb : HoonMap.get g.blocks o = some b) (P : List Nat) (hP : ∀ s, K o s → s ∉ P) :
    InvA nn K { g with blocks := HoonMap.put g.blocks o { b with par := P } } := by
  have hget : ∀ o', HoonMap.get (HoonMap.put g.blocks o { b with par := P }) o' =
      if o' = o then some { b with par := P } else HoonMap.get g.blocks o' := by
    intro o'; rw [HoonMap.get_put]
  refine ⟨⟨?_, ?_, hI.ok.zero, ?_, ?_⟩, hI.drop, ?_, hI.kin, hI.kre⟩
  · intro hnn o' b' hb' j hjm
    rw [hget] at hb'; split at hb'
    · cases hb'; exact hI.ok.noNone hnn o b hb j hjm
    · exact hI.ok.noNone hnn o' b' hb' j hjm
  · intro o' b' s hb' hk
    rw [hget] at hb'; split at hb'
    · rename_i eo; subst eo; cases hb'; exact hP s hk
    · exact hI.ok.par o' b' s hb' hk
  · intro o' b' j s hb' hjm hk
    rw [hget] at hb'; split at hb'
    · rename_i eo; subst eo; cases hb'; exact hI.ok.edge _ b j s hb hjm hk
    · exact hI.ok.edge o' b' j s hb' hjm hk
  · intro o' b' hb' i p s hp hsp
    rw [hget] at hb'; split at hb'
    · rename_i eo; subst eo; cases hb'; exact hI.ok.split _ b hb i p s hp hsp
    · exact hI.ok.split o' b' hb' i p s hp hsp
  · intro o' b' hb'
    rw [hget] at hb'; split at hb'
    · rename_i eo; subst eo; cases hb'; exact hI.below _ b hb
    · exact hI.below o' b' hb'

/-! ## The steps of `+fork` and `+sect` -/

namespace KPA

variable {K0 : Nat → Nat → Prop} {b0 r0 : Nat}

/-- **`+oo`**: a reserved label, with no annotation. -/
theorem oo' : KPA nn K0 b0 r0 (fun K b _ o => FL K b o) (oo : CM Map Nat) := by
  constructor
  intro K g x g' hI h0 hX e
  cases e
  refine ⟨K, ⟨hI.ok, hI.drop, fun o b hb => ?_, fun o s hk => Nat.lt_succ_of_lt (hI.kin o s hk), hI.kre⟩,
    ⟨Nat.le_succ _, Nat.le_refl _, fun _ _ _ => Iff.rfl⟩,
    ⟨Nat.lt_succ_self _, fun s hk => Nat.lt_irrefl _ (hI.kin _ s hk)⟩⟩
  have := hI.below o b hb
  exact ⟨Nat.lt_succ_of_lt this.1, fun j hj => Nat.lt_succ_of_lt (this.2 j hj)⟩

/-- **`+emir` at a label with no annotation** of a block that meets `BlockOK` and jumps to `FL` labels. -/
theorem emir' {o : Nat} {b : Blob} (ho : FL K0 b0 o) (hb : BlockOK b) (hj : ∀ j ∈ getJmps b.fin, FL K0 b0 j.there) :
    KPA nn K0 b0 r0 (fun _ _ _ _ => True) (emir o b : CM Map Unit) := by
  constructor
  intro K g x g' hI h0 hX e
  unfold emir at e
  rw [if_neg (by rw [hI.drop]; exact Bool.false_ne_true)] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  refine ⟨K, invA_put hI (ho.up hX) (fun _ => hb.1) (fun j hm => ((hj j hm).up hX).1)
    (fun j hm s hk => absurd hk (((hj j hm).up hX).2 s)) hb.2, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ => Iff.rfl⟩,
    trivial⟩

/-- **`+insert-hop` at labels with no annotation**: the body of `a` moves to `o2` with its end; `a` hops to
`o1`. -/
theorem insertHop' {a o1 o2 : Nat} (ha : FL K0 b0 a) (h1 : FL K0 b0 o1) (h2 : FL K0 b0 o2) :
    KPA nn K0 b0 r0 (fun _ _ _ _ => True) (insertHop a o1 o2 : CM Map Unit) := by
  constructor
  intro K g x g' hI h0 hX e
  have ha' := ha.up hX
  have h1' := h1.up hX
  have h2' := h2.up hX
  unfold insertHop at e
  rw [if_neg (by rw [hI.drop]; exact Bool.false_ne_true)] at e
  obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · split at e
    · cases e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      have hI1 : InvA nn K { g with blocks := HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩ } := by
        refine invA_put hI h2' (fun hn j hj => hI.ok.noNone hn a b hb j hj) (fun j hj => (hI.below a b hb).2 j hj)
          (fun j hj s hk => ?_) (fun i p s hp hs => ?_)
        · rcases hI.ok.edge a b j s hb hj hk with h | h
          · exact Or.inl h
          · rcases h with ⟨hk', -⟩ | h
            · exact absurd hk' (ha'.2 s)
            · exact Or.inr (Or.inr h)
        · rcases hI.ok.split a b hb i p s hp hs with h | ⟨hk', -⟩
          · exact h
          · exact absurd hk' (ha'.2 s)
      refine ⟨K, invA_put hI1 ha' (fun _ j hj => ?_) (fun j hj => ?_) (fun j hj s hk => ?_) ?_,
        ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ => Iff.rfl⟩, trivial⟩
      · simp only [getJmps, List.mem_singleton] at hj; subst hj; simp
      · simp only [getJmps, List.mem_singleton] at hj; subst hj; exact h1'.1
      · simp only [getJmps, List.mem_singleton] at hj; subst hj; exact absurd hk (h1'.2 s)
      · intro i p s hp; simp at hp
  · cases e

theorem copyTag' (frm : Nat) (tos : List Nat) : KPA nn K0 b0 r0 (fun _ _ _ _ => True) (copyTag frm tos : CM Map Unit) :=
  KPA.same fun g x g' e => by
    unfold copyTag at e
    split at e
    · cases e; exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
    · obtain ⟨r, -, e⟩ := Option.map_eq_some_iff.mp e
      cases e; exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩

theorem idM' : KPA nn K0 b0 r0 (fun _ _ _ _ => True) (idM : CM Map Nat) :=
  KPA.same fun g x g' e => by cases e; exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩

theorem getCond' : KPA nn K0 b0 r0 (fun _ _ _ _ => True) (getCond : CM Map (Map (Nat × List Nat))) :=
  KPA.same fun g x g' e => by cases e; exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩

/-- `get`: the state, which does not drop. -/
theorem get'' : KPA nn K0 b0 r0 (fun _ _ _ (x : Comp.Gen Map) => x.drop = false) (get : CM Map (Comp.Gen Map)) := by
  constructor
  intro K g x g' hI h0 hX e
  rw [get_apply] at e; cases e
  exact ⟨K, hI, XB.refl _ _ _, hI.drop⟩

/-- **A `lens-hop` at a label with no annotation** keeps `InvA false`: same body, same target. -/
theorem jabLens {o : Nat} (ho : FL K0 b0 o) (args : List (Option Nat)) :
    KPA false K0 b0 r0 (fun _ _ _ _ => True) (jabBlock o (lensHop args) : CM Map Unit) := by
  constructor
  intro K g x g' hI h0 hX e
  have ho' := ho.up hX
  unfold jabBlock at e
  obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b', hb', e⟩ := Option.map_eq_some_iff.mp e
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  unfold lensHop at hb'
  split at hb'
  · rename_i t ht
    cases hb'
    refine ⟨K, invA_put hI ho' (fun h => absurd h Bool.false_ne_true) (fun j hj => ?_) (fun j hj s hk => ?_) ?_,
      ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ => Iff.rfl⟩, trivial⟩
    · simp only [getJmps, List.mem_singleton] at hj; subst hj
      exact (hI.below o b hb).2 t (by rw [ht]; exact List.mem_singleton_self _)
    · simp only [getJmps, List.mem_singleton] at hj; subst hj
      rcases hI.ok.edge o b t s hb (by rw [ht]; exact List.mem_singleton_self _) hk with ⟨z, w, hz, -⟩ | h
      · rw [ht] at hz; cases hz
      · rcases h with ⟨hk', -⟩ | h
        · exact absurd hk' (ho'.2 s)
        · exact Or.inr (Or.inr h)
    · intro i p s hp hs
      rcases hI.ok.split o b hb i p s hp hs with h | ⟨hk', -⟩
      · exact h
      · exact absurd hk' (ho'.2 s)
  · cases hb'

/-- **New parameters of the block at `tgt`** below the base, none annotated there at the base. -/
theorem jabPar {tgt : Nat} (ht : tgt < b0) (P : List Nat) (hP : ∀ s, K0 tgt s → s ∉ P) :
    KPA nn K0 b0 r0 (fun _ _ _ _ => True) (jabBlock tgt (fun b => some { b with par := P }) : CM Map Unit) := by
  constructor
  intro K g x g' hI h0 hX e
  unfold jabBlock at e
  obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.mp e
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact ⟨K, invA_setPar hI hb P fun s hk => hP s ((hX.2.2 tgt s ht).mp hk),
    ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ => Iff.rfl⟩, trivial⟩

end KPA

/-! ## `+fork` -/

theorem kpa_forkNeedGo : ∀ {K0 : Nat → Nat → Prop} {b0 r0 : Nat} (ned : Need),
    KPA nn K0 b0 r0 (fun _ _ _ _ => True) (forkNeedGo ned : CM Map (Need × Need))
  | _, _, _, Need.none => by rw [forkNeedGo]; exact KPA.pure' fun _ _ _ _ => trivial
  | _, _, _, Need.this _ => by
    rw [forkNeedGo]
    exact KPA.bind' KPA.re' fun _ _ _ _ _ _ => KPA.bind' KPA.re' fun _ _ _ _ _ _ => KPA.pure' fun _ _ _ _ => trivial
  | _, _, _, Need.pair p q => by
    rw [forkNeedGo]
    refine KPA.bind' (kpa_forkNeedGo p) fun x _ _ _ _ _ => ?_
    obtain ⟨_, _⟩ := x
    refine KPA.bind' (kpa_forkNeedGo q) fun y _ _ _ _ _ => ?_
    obtain ⟨_, _⟩ := y
    exact KPA.pure' fun _ _ _ _ => trivial
  | _, _, _, Need.both _ h t => by
    rw [forkNeedGo]
    refine KPA.bind' KPA.re' fun _ _ _ _ _ _ => KPA.bind' KPA.re' fun _ _ _ _ _ _ =>
      KPA.bind' (kpa_forkNeedGo h) fun x _ _ _ _ _ => ?_
    obtain ⟨_, _⟩ := x
    refine KPA.bind' (kpa_forkNeedGo t) fun y _ _ _ _ _ => ?_
    obtain ⟨_, _⟩ := y
    exact KPA.pure' fun _ _ _ _ => trivial

theorem fl_jmps_hop {K : Nat → Nat → Prop} {b : Nat} {t : Jmp} (h : FL K b t.there) :
    ∀ j ∈ getJmps (Termin.hop t), FL K b j.there := by
  intro j hj; simp only [getJmps, List.mem_singleton] at hj; subst hj; exact h

theorem fl_jmps_two {K : Nat → Nat → Prop} {b : Nat} {f : Termin} {z w : Jmp} (hf : getJmps f = [z, w])
    (hz : FL K b z.there) (hw : FL K b w.there) : ∀ j ∈ getJmps f, FL K b j.there := by
  intro j hj; rw [hf] at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact hz
  · exact hw

/-- **`+fork-sure`** at `FL` labels: the join block hops to `o`, the two fork blocks pass registers. -/
theorem kpa_forkSure (sur : Sure S) {o o0 o1 : Nat} {K0 : Nat → Nat → Prop} {b0 r0 : Nat} (ho : FL K0 b0 o)
    (h0 : FL K0 b0 o0) (h1 : FL K0 b0 o1) :
    KPA nn K0 b0 r0 (fun _ _ _ _ => True) (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) := by
  unfold forkSure forkNeed
  refine KPA.bind' (P := fun _ _ _ _ => True) (KPA.bind' (kpa_forkNeedGo _) fun x K1 b1 r1 X1 _ => ?_)
    fun y _ _ _ _ _ => ?_
  · obtain ⟨n0, n1⟩ := x
    refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (by simp [getJmps, jok_jmp0])) (fl_jmps_hop (ho.up X1)))
      fun barg K2 b2 r2 X2 hbarg => ?_
    refine KPA.bind' (KPA.emir' ((h0.up X1).up X2) (blockOK_nil _ _ (by simp [getJmps, JOK]))
      (fl_jmps_hop hbarg)) fun _ K3 b3 r3 X3 _ => ?_
    exact KPA.bind' (KPA.emir' (((h1.up X1).up X2).up X3) (blockOK_nil _ _ (by simp [getJmps, JOK]))
      (fl_jmps_hop (hbarg.up X3))) fun _ _ _ _ _ _ => KPA.pure' fun _ _ _ _ => trivial
  · obtain ⟨n0, n1⟩ := y
    exact KPA.pure' fun _ _ _ _ => trivial

mutual
/-- **The loop of `+fork`** at `FL` labels: both halves' labels are `FL`. -/
theorem kpa_forkLoop (rc : Nat) : ∀ {K0 : Nat → Nat → Prop} {b0 r0 : Nat} (l : Lazy S) (o o0 o1 : Nat),
    LzL (FL K0 b0) l → FL K0 b0 o → FL K0 b0 o0 → FL K0 b0 o1 →
    KPA nn K0 b0 r0 (fun K b _ (x : Lazy S × Lazy S) => LzL (FL K b) x.1 ∧ LzL (FL K b) x.2)
      (forkLoop rc l o o0 o1 : CM Map (Lazy S × Lazy S))
  | K0, b0, r0, mk sur fk bd, o, o0, o1, hl, ho, h0, h1 => by
    rw [forkLoop]
    obtain ⟨hf, hb⟩ := lzL_parts hl
    refine KPA.bind' (kpa_forkSure sur ho h0 h1) fun x K1 b1 r1 X1 _ => ?_
    obtain ⟨s0, s1⟩ := x
    refine KPA.bind' (kpa_forkForks rc fk fun e he => (hf e he).up X1) fun y K2 b2 r2 X2 hy => ?_
    obtain ⟨f0, f1⟩ := y
    refine KPA.bind' (kpa_forkBonds rc bd fun e he => ((hb e he).up X1).up X2) fun z K3 b3 r3 X3 hz => ?_
    obtain ⟨c0, c1⟩ := z
    exact KPA.pure' fun K b r X =>
      ⟨lzL_of_parts (fun e he => ((hy.1 e he).up X3).up X) (fun e he => (hz.1 e he).up X),
       lzL_of_parts (fun e he => ((hy.2 e he).up X3).up X) (fun e he => (hz.2 e he).up X)⟩

/-- Its `spin-split` over the forks. -/
theorem kpa_forkForks (rc : Nat) : ∀ {K0 : Nat → Nat → Prop} {b0 r0 : Nat} (fk : List (ForkE S)),
    (∀ e ∈ fk, FkL K0 b0 e) →
    KPA nn K0 b0 r0 (fun K b _ (x : List (ForkE S) × List (ForkE S)) => (∀ e ∈ x.1, FkL K b e) ∧ ∀ e ∈ x.2, FkL K b e)
      (forkForks rc fk : CM Map (List (ForkE S) × List (ForkE S)))
  | K0, b0, r0, [], _ => by
    rw [forkForks]
    exact KPA.pure' fun _ _ _ _ => ⟨fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil⟩
  | K0, b0, r0, ((oy, y), (on, n)) :: rest, hf => by
    rw [forkForks]
    have he := hf _ List.mem_cons_self
    have hr : ∀ e ∈ rest, FkL K0 b0 e := fun e h => hf e (List.mem_cons_of_mem _ h)
    refine KPA.bind' KPA.oo' fun o0ky K1 b1 r1 X1 f1 => ?_
    refine KPA.bind' KPA.oo' fun o1ky K2 b2 r2 X2 f2 => ?_
    refine KPA.bind' KPA.oo' fun o0kn K3 b3 r3 X3 f3 => ?_
    refine KPA.bind' KPA.oo' fun o1kn K4 b4 r4 X4 f4 => ?_
    refine KPA.bind' KPA.oo' fun oi2y K5 b5 r5 X5 f5 => ?_
    refine KPA.bind' KPA.oo' fun oi2n K6 b6 r6 X6 f6 => ?_
    refine KPA.bind' (KPA.copyTag' _ _) fun _ K7 b7 r7 X7 _ => ?_
    refine KPA.bind' (KPA.copyTag' _ _) fun _ K8 b8 r8 X8 _ => ?_
    have X78 := X7.trans X8
    have X68 := X6.trans X78
    have X58 := X5.trans X68
    have X48 := X4.trans X58
    have X38 := X3.trans X48
    have X28 := X2.trans X38
    have X08 := X1.trans X28
    refine KPA.bind' (kpa_forkLoop rc y oi2y o0ky o1ky (he.2.1.up X08) (f5.up X68) (f1.up X28) (f2.up X38))
      fun ly K9 b9 r9 X9 hly => ?_
    obtain ⟨ly0, ly1⟩ := ly
    refine KPA.bind' (kpa_forkLoop rc n oi2n o0kn o1kn ((he.2.2.2.up X08).up X9) ((f6.up X78).up X9)
      ((f3.up X48).up X9) ((f4.up X58).up X9)) fun ln K10 b10 r10 X10 hln => ?_
    obtain ⟨ln0, ln1⟩ := ln
    refine KPA.bind' (KPA.proxy' _ _) fun py K11 b11 r11 X11 _ => ?_
    refine KPA.bind' (KPA.proxy' _ _) fun pn K12 b12 r12 X12 _ => ?_
    have X9c := X9.trans (X10.trans (X11.trans X12))
    have Y := X08.trans X9c
    refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (by simp [getJmps, jok_jmp0]))
      (fl_jmps_two rfl ((f1.up X28).up X9c) ((f2.up X38).up X9c))) fun oi1y K13 b13 r13 X13 g13 => ?_
    refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (by simp [getJmps, jok_jmp0]))
      (fl_jmps_two rfl (((f3.up X48).up X9c).up X13) (((f4.up X58).up X9c).up X13))) fun oi1n K14 b14 r14 X14 g14 => ?_
    have Z := X13.trans X14
    refine KPA.bind' (KPA.insertHop' ((he.1.up Y).up Z) (g13.up X14) (((f5.up X68).up X9c).up Z))
      fun _ K15 b15 r15 X15 _ => ?_
    refine KPA.bind' (KPA.insertHop' (((he.2.2.1.up Y).up Z).up X15) (g14.up X15) ((((f6.up X78).up X9c).up Z).up X15))
      fun _ K16 b16 r16 X16 _ => ?_
    have W := Z.trans (X15.trans X16)
    refine KPA.bind' (kpa_forkForks rc rest fun e h => (((hr e h).up Y).up W)) fun rr K17 b17 r17 X17 hrr => ?_
    obtain ⟨r0', r1'⟩ := rr
    have V := W.trans X17
    have W10 := (X11.trans X12).trans V
    exact KPA.pure' fun K b r X => by
      refine ⟨fun e he' => ?_, fun e he' => ?_⟩
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact ⟨(((f1.up X28).up X9c).up V).up X, ((hly.1.up X10).up W10).up X,
            (((f3.up X48).up X9c).up V).up X, (hln.1.up W10).up X⟩
        · exact (hrr.1 e he').up X
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact ⟨(((f2.up X38).up X9c).up V).up X, ((hly.2.up X10).up W10).up X,
            (((f4.up X58).up X9c).up V).up X, (hln.2.up W10).up X⟩
        · exact (hrr.2 e he').up X

/-- Its `spin-split` over the bonds. -/
theorem kpa_forkBonds (rc : Nat) : ∀ {K0 : Nat → Nat → Prop} {b0 r0 : Nat} (bd : List (Nat × Lazy S)),
    (∀ e ∈ bd, BdL K0 b0 e) →
    KPA nn K0 b0 r0 (fun K b _ (x : List (Nat × Lazy S) × List (Nat × Lazy S)) => (∀ e ∈ x.1, BdL K b e) ∧
      ∀ e ∈ x.2, BdL K b e) (forkBonds rc bd : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S)))
  | K0, b0, r0, [], _ => by
    rw [forkBonds]
    exact KPA.pure' fun _ _ _ _ => ⟨fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil⟩
  | K0, b0, r0, (ob, lb) :: rest, hb => by
    rw [forkBonds]
    have he := hb _ List.mem_cons_self
    have hr : ∀ e ∈ rest, BdL K0 b0 e := fun e h => hb e (List.mem_cons_of_mem _ h)
    refine KPA.bind' KPA.oo' fun o0k K1 b1 r1 X1 f1 => ?_
    refine KPA.bind' KPA.oo' fun o1k K2 b2 r2 X2 f2 => ?_
    refine KPA.bind' KPA.oo' fun oi2 K3 b3 r3 X3 f3 => ?_
    refine KPA.bind' (KPA.copyTag' _ _) fun _ K4 b4 r4 X4 _ => ?_
    have X34 := X3.trans X4
    have X24 := X2.trans X34
    have X04 := X1.trans X24
    refine KPA.bind' (kpa_forkLoop rc lb oi2 o0k o1k (he.2.up X04) (f3.up X4) (f1.up X24) (f2.up X34))
      fun l K5 b5 r5 X5 hl => ?_
    obtain ⟨l0, l1⟩ := l
    refine KPA.bind' (KPA.proxy' _ _) fun p K6 b6 r6 X6 _ => ?_
    have X56 := X5.trans X6
    refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (by simp [getJmps, jok_jmp0]))
      (fl_jmps_two rfl ((f1.up X24).up X56) ((f2.up X34).up X56))) fun oi1 K7 b7 r7 X7 g7 => ?_
    have Y := X04.trans (X56.trans X7)
    refine KPA.bind' (KPA.insertHop' (he.1.up Y) g7 (((f3.up X4).up X56).up X7)) fun _ K8 b8 r8 X8 _ => ?_
    refine KPA.bind' (kpa_forkBonds rc rest fun e h => ((hr e h).up Y).up X8) fun rr K9 b9 r9 X9 hrr => ?_
    obtain ⟨r0', r1'⟩ := rr
    have V := X6.trans (X7.trans (X8.trans X9))
    exact KPA.pure' fun K b r X => by
      refine ⟨fun e he' => ?_, fun e he' => ?_⟩
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact ⟨(((f1.up X24).up X5).up V).up X, (hl.1.up V).up X⟩
        · exact (hrr.1 e he').up X
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact ⟨(((f2.up X34).up X5).up V).up X, (hl.2.up V).up X⟩
        · exact (hrr.2 e he').up X
end

/-- **`+fork`** at `FL` labels: both branch goals jump to new labels with no annotation, passing nothing,
and their lazy needs' labels are `FL`. -/
theorem kpa_forkL {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {nex : NextL S} (hl : LzL (FL K0 b0) nex.laz)
    (ht : FL K0 b0 nex.th.there) (rc : Nat) :
    KPA nn K0 b0 r0 (fun K b _ (x : NextL S × NextL S) => (RN K b 0 x.1 ∧ Raw.NoA x.1.th) ∧
      (RN K b 0 x.2 ∧ Raw.NoA x.2.th)) (forkL nex rc : CM Map (NextL S × NextL S)) := by
  unfold forkL
  refine KPA.bind' KPA.oo' fun o0 K1 b1 r1 X1 f1 => KPA.bind' KPA.oo' fun o1 K2 b2 r2 X2 f2 => ?_
  refine KPA.ite' _ (fun _ => KPA.fail) fun _ => ?_
  refine KPA.bind' (kpa_forkLoop rc _ _ _ _ ((hl.up X1).up X2) ((ht.up X1).up X2) (f1.up X2) f2)
    fun x K3 b3 r3 X3 hx => ?_
  obtain ⟨l0, l1⟩ := x
  exact KPA.pure' fun K b r X =>
    ⟨⟨⟨((f1.up X2).up X3).up X, jok_jmp0 _, (hx.1.up X)⟩, noA_jmp0 _⟩,
    ⟨⟨(f2.up X3).up X, jok_jmp0 _, (hx.2.up X)⟩, noA_jmp0 _⟩⟩

/-! ## `+sect` -/

/-- **A step of `+sect`'s threading** leaves the blocks, `drop` and `bo` alone; the join's parameters grow
by fresh registers (at least `R ≤ re`). -/
theorem kpa_sectStep {K0 : Nat → Nat → Prop} {b0 r0 : Nat} (L : List Nat) (R : Nat) (hR : R ≤ r0) (rid : Nat)
    (yes : Bool) (made : Map (Nat × List Nat)) (acc : SectAcc Map) (k : Nat) (ha : ∀ y ∈ acc.2.2.2, y ∈ L ∨ R ≤ y) :
    KPA nn K0 b0 r0 (fun _ _ _ (a : SectAcc Map) => ∀ y ∈ a.2.2.2, y ∈ L ∨ R ≤ y)
      (sectStep rid yes made acc k : CM Map (SectAcc Map)) := by
  constructor
  intro K g x g' hI h0 hX e
  have done : ∀ g1 : Comp.Gen Map, g' = g1 → g1.blocks = g.blocks → g1.drop = g.drop → g1.bo = g.bo → g.re ≤ g1.re →
      (∀ y ∈ x.2.2.2, y ∈ L ∨ R ≤ y) → ∃ K', InvA nn K' g' ∧ XB K g.bo g.re K' g'.bo g'.re ∧
        ∀ y ∈ x.2.2.2, y ∈ L ∨ R ≤ y := by
    intro g1 eg e1 e2 e3 e4 hx; subst eg
    exact ⟨K, hI.same e1 e2 e3 e4, ⟨by rw [e3]; exact Nat.le_refl _, e4, fun _ _ _ => Iff.rfl⟩, hx⟩
  unfold sectStep at e
  cases hk : HoonMap.get made k with
  | none => simp only [hk, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
            exact done _ rfl rfl rfl rfl (Nat.le_refl _) ha
  | some v =>
    obtain ⟨df, tag⟩ := v
    simp only [hk] at e
    split at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact done _ rfl rfl rfl rfl (Nat.le_refl _) ha
    · split at e
      · simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        exact done _ rfl rfl rfl rfl (Nat.le_refl _) ha
      · simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        have hg : R ≤ g.re := Nat.le_trans hR hX.2.1
        refine done _ rfl rfl rfl rfl (Nat.le_succ _) ?_
        intro y hy
        split at hy <;>
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact Or.inr hg
          · exact ha y hy

/-- The folds of `sectStep`. -/
theorem kpa_sectFold (L : List Nat) (R : Nat) (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) :
    ∀ (ks : List Nat) {K0 : Nat → Nat → Prop} {b0 r0 : Nat} (acc : SectAcc Map), R ≤ r0 →
      (∀ y ∈ acc.2.2.2, y ∈ L ∨ R ≤ y) →
      KPA nn K0 b0 r0 (fun _ _ _ (a : SectAcc Map) => ∀ y ∈ a.2.2.2, y ∈ L ∨ R ≤ y)
        (ks.foldlM (sectStep rid yes made) acc : CM Map (SectAcc Map))
  | [], _, _, _, acc, _, h => by rw [List.foldlM_nil]; exact KPA.pure' fun _ _ _ _ => h
  | k :: ks, _, _, _, acc, hR, h => by
    rw [List.foldlM_cons]
    exact KPA.bind' (kpa_sectStep L R hR rid yes made acc k h) fun a K1 b1 r1 X1 ha =>
      kpa_sectFold L R rid yes made ks a (Nat.le_trans hR X1.2.1) ha

/-- **`+sect`'s threading keeps `InvA false`** at fork ends with no annotation: the join's new parameters are
fresh (`InvA.kre`), the `lens-hop`s keep the edges. -/
theorem kpa_sectThread {K0 : Nat → Nat → Prop} {b0 r0 : Nat} (rid o0end o1end : Nat) (cB cW : Map (Nat × List Nat))
    (f0 : FL K0 b0 o0end) (f1 : FL K0 b0 o1end) :
    KPA false K0 b0 r0 (fun _ _ _ _ => True) (sectThread rid o0end o1end cB cW : CM Map Unit) := by
  constructor
  intro K g x g' hI hb0 hX e
  unfold sectThread at e
  dsimp only at e
  obtain ⟨c0, hc0, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨c1, hc1, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · rename_i t0 t1 _ _
    split at e
    · cases e
    · obtain ⟨bt, hbt, e⟩ := Option.bind_eq_some_iff.mp e
      have htl : t0.there < g.bo := (hI.below _ bt hbt).1
      refine (KPA.bind' (kpa_sectFold bt.par g.re rid true _ _ _ (Nat.le_refl _) fun y hy => Or.inl hy)
        fun a K1 b1 r1 X1 ha => KPA.bind' (kpa_sectFold bt.par g.re rid false _ _ a X1.2.1 ha)
        fun a2 K2 b2 r2 X2 ha2 => KPA.bind' (KPA.jabPar (Nat.lt_of_lt_of_le htl (X1.trans X2).1) _ ?_)
        fun _ K3 b3 r3 X3 _ => KPA.bind' (KPA.jabLens (((f0.up hX).up (X1.trans X2)).up X3) _)
        fun _ K4 b4 r4 X4 _ => KPA.jabLens ((((f1.up hX).up (X1.trans X2)).up X3).up X4) _ :
        KPA false K g.bo g.re (fun _ _ _ _ => True) _).k K g x g' hI hb0 (XB.refl _ _ _) e
      intro s hk hs
      have hk0 : K t0.there s := ((X1.trans X2).2.2 _ s htl).mp hk
      rcases ha2 s hs with h | h
      · exact hI.ok.par _ bt s hbt hk0 h
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hI.kre _ s hk0) h)
  · cases e

/-- **`+sect`** keeps `InvA false` at fork ends with no annotation, for two branch results `RN`: its two
blocks are `FL`, the lazy need is the one fork of them. -/
theorem kpa_sect {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {nex0 nex1 : NextL S} (h0 : RN K0 b0 r0 nex0)
    (h1 : RN K0 b0 r0 nex1) {o0end o1end : Nat} (f0 : FL K0 b0 o0end) (f1 : FL K0 b0 o1end) (rb : List Nat)
    (cB cW : Map (Nat × List Nat)) :
    KPA false K0 b0 r0 (fun K b _ (x : Lazy S × Nat × Nat) =>
      x.1 = mk Sure.bunt [((x.2.1, nex0.laz), (x.2.2, nex1.laz))] [] ∧ FL K b x.2.1 ∧ FL K b x.2.2)
      (sect nex0 nex1 o0end o1end rb cB cW : CM Map (Lazy S × Nat × Nat)) := by
  unfold sect
  split
  · exact KPA.fail
  · refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (by simpa [getJmps] using h0.2.1)) (fl_jmps_hop h0.1))
      fun o0b K1 b1 r1 X1 g1 => ?_
    refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (by simpa [getJmps] using h1.2.1)) (fl_jmps_hop (h1.1.up X1)))
      fun o1b K2 b2 r2 X2 g2 => ?_
    refine KPA.bind' (kpa_setTag _ _) fun _ K3 b3 r3 X3 _ => KPA.bind' (kpa_setTag _ _) fun _ K4 b4 r4 X4 _ =>
      KPA.bind' KPA.get'' fun gg K5 b5 r5 X5 hgg => ?_
    have X25 := X3.trans (X4.trans X5)
    dsimp only
    refine KPA.ite' _ (fun hd => absurd hd (by rw [hgg]; exact Bool.false_ne_true)) fun _ => ?_
    refine KPA.bind' (kpa_sectThread _ _ _ _ _ (((f0.up X1).up X2).up X25) (((f1.up X1).up X2).up X25))
      fun _ K6 b6 r6 X6 _ => ?_
    refine KPA.ite' _ (fun _ => KPA.fail) fun _ => KPA.ite' _ (fun _ => KPA.fail) fun _ => ?_
    exact KPA.pure' fun K b r X => ⟨rfl, (((g1.up X2).up X25).up X6).up X, ((g2.up X25).up X6).up X⟩

/-! ## The register facts of the branch goals -/

/-- **`+fork`'s halves meet `GXL` and `LabUniq`** (track U's `kur_forkL` at `noD`). -/
theorem rs_forkL (rc : Nat) {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {nex : NextL S} (hx : Raw.GXL r0 nex.laz)
    (hu : Raw.LabUniq nex.laz) (hl : LzL (FL K0 b0) nex.laz) :
    RSB (Map := Map) b0 r0 (fun r (x : NextL S × NextL S) => (Raw.GXL r x.1.laz ∧ Raw.LabUniq x.1.laz) ∧
      (Raw.GXL r x.2.laz ∧ Raw.LabUniq x.2.laz)) (forkL nex rc) := by
  intro g x g' hb hr e
  obtain ⟨le, -, c, ⟨u1, u2⟩, -⟩ := Raw.kur_forkL rc Raw.dAx_noD nex g x g' (ll_of hl hu hb) e
  have G := Raw.gxl_up hx hr
  obtain ⟨A, B⟩ := Raw.gxl_parts (Raw.gx_of_count G.1 G.2 le (Raw.cnt_ofNoD c))
  exact ⟨⟨A, u1.1⟩, B, u2.1⟩

/-- **`+fork-sure`'s halves meet `GXL`** (track U's `kus_forkSure`). -/
theorem rs_forkSure (sur : Sure S) (o o0 o1 : Nat) {b0 r0 : Nat} :
    RSB (Map := Map) b0 r0 (fun r (x : Sure S × Sure S) => (Raw.GXL r (ofSure x.1) ∧ Raw.LabUniq (ofSure x.1)) ∧
      (Raw.GXL r (ofSure x.2) ∧ Raw.LabUniq (ofSure x.2))) (forkSure sur o o0 o1) := by
  intro g x g' hb hr e
  obtain ⟨le, -, c⟩ := Raw.kus_forkSure (Map := Map) sur o o0 o1 g x g' e
  have G := Raw.gx_of_count (ri := []) List.nodup_nil (fun y hy => absurd hy List.not_mem_nil) le c
  obtain ⟨A, B⟩ := Raw.gxl_parts (a := ofSure x.1) (b := ofSure x.2) (by rw [Raw.sarR_ofSure, Raw.sarR_ofSure]; exact G)
  exact ⟨⟨A, Raw.labUniq_ofSure _⟩, B, Raw.labUniq_ofSure _⟩

mutual
/-- **`LzL` from the entries' labels** (the converse of `lzL_ent`). -/
theorem lzL_of_ent {P : Nat → Prop} : ∀ (l : Lazy S), (∀ e ∈ entries l, P e.1) → LzL P l
  | mk s f b, h => by
    obtain ⟨b1, b2⟩ := lzL_of_entB b fun e he => h e (by simp only [entries, List.mem_append]; exact Or.inl he)
    obtain ⟨f1, f2, f3, f4⟩ := lzL_of_entF f fun e he => h e (by simp only [entries, List.mem_append]; exact Or.inr he)
    exact LzL.mk f1 f2 f3 f4 b1 b2

theorem lzL_of_entB {P : Nat → Prop} : ∀ (b : List (Nat × Lazy S)), (∀ e ∈ bondEntries b, P e.1) →
    (∀ e ∈ b, P e.1) ∧ ∀ e ∈ b, LzL P e.2
  | [], _ => ⟨fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil⟩
  | (o, l) :: rest, h => by
    have h1 : P o := h (o, l) (by simp [bondEntries])
    have h2 : LzL P l := lzL_of_ent l fun e he =>
      h e (by simp only [bondEntries, List.mem_append, List.mem_cons]; exact Or.inl (Or.inr he))
    obtain ⟨r1, r2⟩ := lzL_of_entB rest fun e he => h e (by simp only [bondEntries, List.mem_append]; exact Or.inr he)
    exact ⟨fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; exact h1) (r1 e),
      fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; exact h2) (r2 e)⟩

theorem lzL_of_entF {P : Nat → Prop} : ∀ (f : List (ForkE S)), (∀ e ∈ forkEntries f, P e.1) →
    (∀ e ∈ f, P e.1.1) ∧ (∀ e ∈ f, LzL P e.1.2) ∧ (∀ e ∈ f, P e.2.1) ∧ ∀ e ∈ f, LzL P e.2.2
  | [], _ => ⟨fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil,
      fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil⟩
  | ((oy, y), (on, n)) :: rest, h => by
    have h1 : P oy := h (oy, y) (by simp [forkEntries])
    have h2 : LzL P y := lzL_of_ent y fun e he =>
      h e (by simp only [forkEntries, List.mem_append, List.mem_cons]; exact Or.inl (Or.inl (Or.inr he)))
    have h3 : P on := h (on, n) (by simp [forkEntries])
    have h4 : LzL P n := lzL_of_ent n fun e he =>
      h e (by simp only [forkEntries, List.mem_append, List.mem_cons]; exact Or.inl (Or.inr (Or.inr he)))
    obtain ⟨r1, r2, r3, r4⟩ := lzL_of_entF rest fun e he =>
      h e (by simp only [forkEntries, List.mem_append]; exact Or.inr he)
    exact ⟨fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; exact h1) (r1 e),
      fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; exact h2) (r2 e),
      fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; exact h3) (r3 e),
      fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; exact h4) (r4 e)⟩
end

include Map in
/-- **`+leap`'s rest and `by`s**: the rest meets `GXL` and `LabUniq`, every label of the rest and of the
`by`s is `FL` (track U's `leap_count_ll`, `leap_lab`). -/
theorem leap_gu {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {laz rest : Lazy S} {q r : Nomm} {bys : List (Lazy S)}
    (h : leap laz q r = some (some (rest, bys))) (hx : Raw.GXL r0 laz) (hu : Raw.LabUniq laz)
    (hl : LzL (FL K0 b0) laz) :
    (Raw.GXL r0 rest ∧ Raw.LabUniq rest ∧ LzL (FL K0 b0) rest) ∧ ∀ b ∈ bys, LzL (FL K0 b0) b := by
  obtain ⟨c, L⟩ := Raw.leap_count_ll (Map := Map) h
  obtain ⟨Lr, -⟩ := L { (gen0 : Comp.Gen Map) with bo := b0 } ⟨hu, fun e he => (lzL_ent laz hl e he).1⟩
  obtain ⟨Er, Eb⟩ := Raw.leap_lab (Q := FL K0 b0) h (lzL_ent laz hl)
  refine ⟨⟨Raw.gxl_sub (ri := Raw.sarR laz) hx fun y => ?_, Lr.1, lzL_of_ent rest Er⟩, fun b hb => lzL_of_ent b (Eb b hb)⟩
  have := c y; simp only [List.count_append] at this; omega

/-- **`+copy` of each need of `bys`.** -/
theorem kpa_copyAll : ∀ {K0 : Nat → Nat → Prop} {b0 r0 : Nat} (bys : List (Lazy S)) (nex : NextL S),
    RN K0 b0 r0 nex → (∀ b ∈ bys, LzL (FL K0 b0) b) → KPA nn K0 b0 r0 RN (copyAll nex bys : CM Map (NextL S))
  | _, _, _, [], nex, h, _ => by rw [copyAll]; exact KPA.pure' fun K b r X => h.up X r
  | _, _, _, b :: rest, nex, h, hb => by
    rw [copyAll]
    exact KPA.bind' (kpa_copyL h (hb b List.mem_cons_self)) fun n K1 b1 r1 X1 hn =>
      kpa_copyAll rest n hn fun c hc => (hb c (List.mem_cons_of_mem _ hc)).up X1

/-! ## The `%6` arm for a goal `%next` -/

section six

variable (cod : Bell → Option Bool) {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)}
  (ihp : RunGX false Raw.NoA rp) (ihq : RunGX false Raw.NoA rq) (ihr : RunGX false Raw.NoA rr)
  (dq : RunRX Raw.NoA rq) (dr : RunRX Raw.NoA rr)

include ihp ihq ihr dq dr

/-- **The fork branch** (`+fork` on the test's register, the branches, `+sect`, `+past-fork`, the `brn`
block, `+lazy-shut`, the test, `+copy`). -/
theorem kpa_sixNextFork (p : Nomm) {K0 : Nat → Nat → Prop} {b0 r0 : Nat} (laz : Lazy S) (th : Jmp)
    (region : List Nat) (hg : GFL K0 b0 (CGoalL.next laz th)) (hd : GU r0 (CGoalL.next laz th)) :
    KPA false K0 b0 r0 RN (sixNextForkC cod rp rq rr p laz th region : CM Map (NextL S)) := by
  unfold sixNextForkC
  refine KPA.bind' KPA.re' fun rc K1 b1 r1 X1 hrc => ?_
  refine KPA.bind' (KPA.andRB (kpa_forkL (nex := ⟨laz, th⟩) (hg.2.2.up X1) (hg.1.up X1) rc)
    (rs_forkL rc (nex := ⟨laz, th⟩) (Raw.gxl_up hd.1 X1.2.1) hd.2 (hg.2.2.up X1))) fun gg K2 b2 r2 X2 hgg => ?_
  obtain ⟨g0, g1⟩ := gg
  obtain ⟨⟨⟨R0, N0⟩, R1, N1⟩, ⟨G0, U0⟩, G1, U1⟩ := hgg
  refine KPA.bind' KPA.idM' fun rid K3 b3 r3 X3 _ => ?_
  refine KPA.bind' KPA.getCond' fun cB K4 b4 r4 X4 _ => ?_
  have X24 := X3.trans X4
  have S1 := R1.up X24 0
  refine KPA.bind' (KPA.andRB (ihr _ _ _ _ _ ⟨S1.1, S1.2.1, S1.2.2⟩ ⟨Raw.gxl_up G1 X24.2.1, U1⟩ (Raw.goalJ_next N1))
    (dr _ _ _ _ _ ⟨S1.1, S1.2.1, S1.2.2⟩ ⟨Raw.gxl_up G1 X24.2.1, U1⟩ (Raw.goalJ_next N1))) fun nex1 K5 b5 r5 X5 h1 => ?_
  refine KPA.bind' KPA.getCond' fun cW K6 b6 r6 X6 _ => ?_
  have X26 := X24.trans (X5.trans X6)
  have S0 := R0.up X26 0
  refine KPA.bind' (KPA.andRB (ihq _ _ _ _ _ ⟨S0.1, S0.2.1, S0.2.2⟩ ⟨Raw.gxl_up G0 X26.2.1, U0⟩ (Raw.goalJ_next N0))
    (dq _ _ _ _ _ ⟨S0.1, S0.2.1, S0.2.2⟩ ⟨Raw.gxl_up G0 X26.2.1, U0⟩ (Raw.goalJ_next N0))) fun nex0 K7 b7 r7 X7 h0 => ?_
  have X67 := X6.trans X7
  refine KPA.bind' (kpa_sect h0.1 (h1.1.up X67 r7) (S0.1.up X7) (S1.1.up (X5.trans X67)) (rid :: region) cB cW)
    fun sx K8 b8 r8 X8 hs => ?_
  obtain ⟨lz, yes, nuh⟩ := sx
  dsimp only at hs
  obtain ⟨rfl, fy, fn⟩ := hs
  refine KPA.bind' (kpa_liftO (Q := fun l => LzL (FL K8 b8) l ∧ LzS (DN r8) l) fun lw hw =>
    pastFork_two_ok hw fy fn (h0.1.2.2.up X8) ((h1.1.2.2.up X67).up X8) ((Raw.lzS_dn_of_gxl h0.2.1).upD X8.2.1)
      ((Raw.lzS_dn_of_gxl h1.2.1).upD (X67.trans X8).2.1)) fun lazy K9 b9 r9 X9 hl => ?_
  refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (by simp [getJmps, jok_jmp0])) (fl_jmps_two rfl (fy.up X9) (fn.up X9)))
    fun o K10 b10 r10 X10 ho => ?_
  refine KPA.bind' (kpa_lazyShut o lazy ho (hl.1.up (X9.trans X10)) (hl.2.upD (X9.trans X10).2.1))
    fun lz2 K11 b11 r11 X11 hl2 => ?_
  have hrc' : rc < r11 := lt_up (lt_up (lt_up (lt_up (lt_up hrc.2 X2) X26) (X7.trans X8)) (X9.trans X10)) X11
  refine KPA.bind' (ihp _ _ _ _ _ (gfl_next (ho.up X11) (jok_jmp0 _) (lzL_ofSure _ _))
    ⟨gxl_this hrc', Raw.labUniq_ofSure _⟩ (Raw.goalJ_next (noA_jmp0 _))) fun nc K12 b12 r12 X12 hc => ?_
  exact kpa_copyL hc (hl2.up X12)

/-- **The simple branch** (`+fork-sure` of the sure need, the branches, `+sect`, `+past-fork`, the test toward
`%pick`, the tail `finM`). -/
theorem kpa_sixNextSimple (p : Nomm) {K0 : Nat → Nat → Prop} {b0 r0 : Nat} (laz : Lazy S) (th : Jmp)
    (region : List Nat) (hg : GFL K0 b0 (CGoalL.next laz th)) :
    KPA false K0 b0 r0 RN (sixNextSimpleC cod rp rq rr p laz th region : CM Map (NextL S)) := by
  unfold sixNextSimpleC
  refine KPA.bind' KPA.oo' fun o0 K1 b1 r1 X1 f0 => KPA.bind' KPA.oo' fun o1 K2 b2 r2 X2 f1 => ?_
  refine KPA.bind' (KPA.andRB (kpa_forkSure laz.sure ((hg.1.up X1).up X2) (f0.up X2) f1) (rs_forkSure laz.sure _ _ _))
    fun ss K3 b3 r3 X3 hss => ?_
  obtain ⟨s0, s1⟩ := ss
  obtain ⟨-, ⟨G0, U0⟩, G1, U1⟩ := hss
  refine KPA.bind' KPA.idM' fun rid K4 b4 r4 X4 _ => ?_
  refine KPA.bind' KPA.getCond' fun cB K5 b5 r5 X5 _ => ?_
  have X35 := X4.trans X5
  have F1 : FL K5 b5 o1 := (f1.up X3).up X35
  refine KPA.bind' (KPA.andRB (ihr _ _ _ _ _ (gfl_next F1 (jok_jmp0 _) (lzL_ofSure _ _))
    ⟨Raw.gxl_up G1 X35.2.1, U1⟩ (Raw.goalJ_next (noA_jmp0 _))) (dr _ _ _ _ _ (gfl_next F1 (jok_jmp0 _) (lzL_ofSure _ _))
    ⟨Raw.gxl_up G1 X35.2.1, U1⟩ (Raw.goalJ_next (noA_jmp0 _)))) fun nex1 K6 b6 r6 X6 h1 => ?_
  refine KPA.bind' KPA.getCond' fun cW K7 b7 r7 X7 _ => ?_
  have X57 := X6.trans X7
  have F0 : FL K7 b7 o0 := (((f0.up X2).up X3).up X35).up X57
  refine KPA.bind' (KPA.andRB (ihq _ _ _ _ _ (gfl_next F0 (jok_jmp0 _) (lzL_ofSure _ _))
    ⟨Raw.gxl_up G0 (X35.trans X57).2.1, U0⟩ (Raw.goalJ_next (noA_jmp0 _))) (dq _ _ _ _ _
    (gfl_next F0 (jok_jmp0 _) (lzL_ofSure _ _)) ⟨Raw.gxl_up G0 (X35.trans X57).2.1, U0⟩
    (Raw.goalJ_next (noA_jmp0 _)))) fun nex0 K8 b8 r8 X8 h0 => ?_
  refine KPA.bind' (kpa_sect h0.1 (h1.1.up (X7.trans X8) r8) (F0.up X8) ((F1.up X57).up X8) (rid :: region) cB cW)
    fun sx K9 b9 r9 X9 hs => ?_
  obtain ⟨lz, yes, nuh⟩ := sx
  dsimp only at hs
  obtain ⟨rfl, fy, fn⟩ := hs
  refine KPA.bind' (kpa_liftO (Q := fun l => LzL (FL K9 b9) l ∧ LzS (DN r9) l) fun lw hw =>
    pastFork_two_ok hw fy fn (h0.1.2.2.up X9) ((h1.1.2.2.up (X7.trans X8)).up X9) ((Raw.lzS_dn_of_gxl h0.2.1).upD X9.2.1)
      ((Raw.lzS_dn_of_gxl h1.2.1).upD ((X7.trans X8).trans X9).2.1)) fun lazy K10 b10 r10 X10 hl => ?_
  have hjp : Raw.GoalJ Raw.NoA (CGoalL.pick (jmp0 yes) (jmp0 nuh) : CGoalL S) := by
    intro j hj; simp only [Raw.goalJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> exact noA_jmp0 _
  refine KPA.bind' (ihp _ _ _ _ _ ⟨fy.up X10, jok_jmp0 _, fn.up X10, jok_jmp0 _⟩ ⟨trivial, trivial⟩ hjp)
    fun nc K11 b11 r11 X11 hc => ?_
  exact kpa_finM hc (hl.1.up (X10.trans X11)) (hl.2.upD (X10.trans X11).2.1)

/-- **`sixNextLC` keeps `InvA false`** for every goal `%next` with `FL` labels that meets `GU` and passes
nothing (`+leap` and `copyAll`, `+kerf` and the rerun, the fork and the simple branch). -/
theorem kpa_sixNextLC (p q r : Nomm) : ∀ (fuel : Nat) {K0 : Nat → Nat → Prop} {b0 r0 : Nat} (laz : Lazy S) (th : Jmp)
    (region : List Nat), GFL K0 b0 (CGoalL.next laz th) → GU r0 (CGoalL.next laz th) → Raw.NoA th →
    KPA false K0 b0 r0 RN (sixNextLC cod rp rq rr p q r fuel laz th region : CM Map (NextL S))
  | 0, _, _, _, laz, th, region, _, _, _ => by rw [sixNextLC]; exact KPA.fail
  | fuel + 1, K0, b0, r0, laz, th, region, hg, hd, hj => by
    rw [sixNextLC]
    split
    · exact KPA.fail
    · rename_i rest bys hlp
      obtain ⟨⟨Gr, Ur, Lr⟩, Lb⟩ := leap_gu (Map := Map) hlp hd.1 hd.2 hg.2.2
      exact KPA.bind' (kpa_sixNextLC p q r fuel rest th region ⟨hg.1, hg.2.1, Lr⟩ ⟨Gr, Ur⟩ hj)
        fun nex K1 b1 r1 X1 hn => kpa_copyAll bys nex hn fun b hb => (Lb b hb).up X1
    · split
      · split
        · refine KPA.bind' (kerfG (nn := false) K0 b0 r0 ⟨laz, th⟩ hg.1 hg.2.1 hg.2.2 (Raw.lzS_dn_of_gxl hd.1))
            fun op K1 b1 r1 X1 hop => ?_
          obtain ⟨out, pro⟩ := op
          exact kpa_sixNextLC p q r fuel _ _ region (gfl_next hop.1 (jok_jmp0 _) (lzL_ofSure _ _))
            ⟨gxl_this hop.2, Raw.labUniq_ofSure _⟩ (noA_jmp0 _)
        · exact kpa_sixNextFork cod ihp ihq ihr dq dr p laz th region hg hd
      · exact kpa_sixNextSimple cod ihp ihq ihr dq dr p laz th region hg

end six

/-- **`SixNextA false`**: the `%6` arm for a goal `%next` keeps `InvA false` at the whole-subject hinted
run with no ring (`kpa_sixNextLC` at the branch runs' `RunRX` from track D's `kimidX_lch`). -/
theorem sixNextA_false (env : CallEnv) (hr : ∀ b, env.ring b = Option.none) (snd : Nomm → NeedOrd → Bool)
    (p q r : Nomm) : SixNextA S Map false env snd p q r := by
  intro sup ihp ihq ihr K0 b0 r0 laz th region hg hd hj
  exact kpa_sixNextLC env.cod ihp ihq ihr (rs_runX (Raw.kimidX_lch (S := S) (Map := Map) env hr snd) trivial sup)
    (rs_runX (Raw.kimidX_lch (S := S) (Map := Map) env hr snd) trivial sup) p q r 3 laz th region hg hd hj

/-- **Every run of the whole-subject hinted run with no ring keeps `InvA false`**, on EVERY nomm
(`runGX_lch` at `sixNextA_false`). -/
theorem runGX_lch_false (env : CallEnv) (hr : ∀ b, env.ring b = Option.none) (snd : Nomm → NeedOrd → Bool)
    (nm : Nomm) (sup : Option Nomm) : RunGX false Raw.NoA (runLCH (S := S) (Map := Map) env snd true sup nm) :=
  runGX_lch (S := S) (Map := Map) (nn := false) env hr snd nm
    (sixAll_of _ (sixNextA_false (S := S) (Map := Map) env hr snd) nm) sup

/-- **`TopKerfA false` at the whole-subject hinted run with no ring, on every nomm.** -/
theorem topKerfA_lch_false (env : CallEnv) (hr : ∀ b, env.ring b = Option.none) (snd : Nomm → NeedOrd → Bool) :
    TopKerfA S Map false (runLCH env snd true Option.none) (fun _ => True) :=
  (topKerfA_lch (S := S) (Map := Map) (nn := false) env hr snd).sub fun nm _ =>
    sixAll_of _ (sixNextA_false (S := S) (Map := Map) env hr snd) nm

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.invA_put
open Formalization SkaModel Glue in
#check @Glue.invA_setPar
open Formalization SkaModel Glue in
#check @Glue.KPA.jabLens
open Formalization SkaModel Glue in
#check @Glue.KPA.jabPar
open Formalization SkaModel Glue in
#check @Glue.kpa_forkL
open Formalization SkaModel Glue in
#check @Glue.kpa_sect
open Formalization SkaModel Glue in
#check @Glue.lzL_of_ent
open Formalization SkaModel Glue in
#check @Glue.leap_gu
open Formalization SkaModel Glue in
#check @Glue.kpa_sixNextLC
open Formalization SkaModel Glue in
#check @Glue.sixNextA_false
open Formalization SkaModel Glue in
#check @Glue.runGX_lch_false
open Formalization SkaModel Glue in
#check @Glue.topKerfA_lch_false
