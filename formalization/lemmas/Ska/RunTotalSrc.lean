import lemmas.Ska.RunTotalFin
import lemmas.Ska.CoerceOKOf
import lemmas.Ska.RunTotalBody

/-! # The source registers of `req` where `+soft-done` starts (track W21)

`SoftRest` (`Ska/RunTotalEmit.lean`) asked of every entry of the soft map where `+soft-done` starts
that the source registers of its `req` are below the register counter.  Here it is a theorem,
`softSrc_fin`:

* the run keeps it: `SoftHeads.src` (`Ska/RunTotalSoft.lean`), each `+soft-ask` of the run (in
  `kernS`, its source a register of the node's need or a fresh one; in `crashNeedS`, the fresh
  register of the atom or the register `+collapse-lazy-atom` passes, `CrashRet`) asks below the
  counter;
* `+need-ord-alloc-regs` grows the counter;
* `+coerce-lazy`'s soft steps (`sure-loop`'s `+soft-ask`) ask from a register of its input need or
  the register of `.up`, a `%both`'s register of the input need (`kcsSrc_sureLoopS`): the input need
  is `+need-ord-alloc-regs`'s answer, whose registers are below the counter after it.  The walk over
  the tree is `Raw.kcsQ_coerceLazyLS` at an invariant of the soft map alone (`SoftSrc R`, a fixed
  bound `R`); the counter after `+coerce-lazy` is at least `R` (`Raw.coerceOK_holds.re`).

Track W23: the walk of `sure-loop` is one walk over a predicate of the source and the need
(`kcsP_sureLoopS`, `kcsP_coerceLazyLS`); `SoftSrc` and `Compiler.ReqOA` are its instances.  C1's
`Raw.kcsT_sureLoopS` reads the target only and asks `fromPath` of every target, `[%none ~]` too
(`OrdAlloc` does not pass there), so it stays apart.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- A lifted step keeps the soft map, so every invariant of it. -/
theorem kcs_liftS_soft {P : Map SoftCall → Prop} {α : Type} (m : CM Map α) :
    KCS (fun s : GenSf Map => P s.soft) (liftS m) := by
  constructor
  intro s x s' h hI
  unfold liftS at h
  obtain ⟨⟨a, g1⟩, -, e⟩ := Option.map_eq_some_iff.mp h
  cases e; exact hI

/-- `+soft-ask` from a source below `R` keeps the sources of `req` below `R`. -/
theorem kcs_softAsk_src {R o src : Nat} {N : Need} (h : src < R) :
    KCS (fun s : GenSf Map => SoftSrc R s.soft) (softAsk o src N : CMS Map Unit) := by
  constructor
  intro s x s' e hI
  unfold softAsk at e
  split at e
  · cases e; exact hI
  · obtain ⟨c, ec, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    intro k c' e' p hp
    simp only [HoonMap.get_put] at e'
    split at e'
    · cases e'
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h
      · exact hI _ c ec p hp
    · exact hI k c' e' p hp

/-- A step that returns where its first part returns with a fact of its answer (track W23). -/
theorem kcs_bindR {I : GenSf Map → Prop} {α β : Type} {m : CMS Map α} {f : α → CMS Map β} (P : α → Prop)
    (hm : KCS I m) (hP : ∀ s a s', m s = some (a, s') → P a) (hf : ∀ a, P a → KCS I (f a)) :
    KCS I (m >>= f) := by
  constructor
  intro s x s' h hI
  simp only [bind, StateT.bind] at h
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact (hf a (hP s a s1 h1)).keep s1 x s' h2 (hm.keep s a s1 h1 hI)

/-! ## `sure-loop` over a predicate of the source and the need (track W23)

One walk of `sure-loop` for every invariant of the soft map that `+soft-ask` keeps at a source
meeting `A` and a need meeting `T`: the source is a register of the input need or the register of
`.up` (a `%both`'s register of the input need), the need is the target, a part of it, or `fromPath`
of a part that is not `[%none ~]`.  `SoftSrc` is the case `A := (· < R)`, `T := True` (track W21);
the needs in the author's normal form (`Compiler.ReqOA`) the case `A := True`, `T := OrdAlloc`. -/

/-- **A `CM` step writes no untagged old body but at `o`** (track W26): its body frame off `{o}`
(`FrB`).  The lifted steps of `sure-loop` at the node `o` have it: `+add-ops` at `o`, `+kern-need`
then `+add-ops` at `o`, `crashM`; and the steps before it, `+coerce-lok` and `+sure-require-look`. -/
def BodyAt {α : Type} (o : Nat) (m : CM Map α) : Prop :=
  ∀ g x g', m g = some (x, g') → FrB (· = o) g g'

theorem bodyAt_crashM {α : Type} {o : Nat} : BodyAt o (crashM : CM Map α) :=
  fun g x g' e => by simp [crashM] at e

theorem bodyAt_addOps {o : Nat} {ops : List Pole} : BodyAt o (addOps o ops : CM Map Unit) :=
  fun _ _ _ e => frB_addOps e (Or.inl rfl)

theorem bodyAt_kernAdd {o r : Nat} {t : Need} :
    BodyAt o (do let ops ← kernNeed r t; addOps o ops : CM Map Unit) := fun g x g' e => by
  simp only [bind, StateT.bind] at e
  obtain ⟨⟨ops, g1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨A, -, K⟩ := kernLoop_spec t r [] g g1 ops e1
  obtain ⟨n, rfl⟩ := K.gen
  simp only at e2
  exact FrB.trans (g1 := { g with re := n }) (FrB.of_eq rfl rfl rfl) (frB_addOps (E := (· = o)) e2 (Or.inl rfl)) fun _ h _ => h

theorem bodyAt_lok {o : Nat} (lok : S) (less : Cape) (ned : Need) :
    BodyAt o (fun g => (coerceLok lok less ned).map fun l => (l, g) : CM Map S) := fun g x g' e => by
  obtain ⟨l, -, e'⟩ := Option.map_eq_some_iff.mp e
  cases e'; exact FrB.refl _ _

theorem bodyAt_sure {o : Nat} (sur : Sure S) : BodyAt o (sureRequireLook sur : CM Map Need) :=
  fun _ _ _ e => frB_sureRequireLook e

section Sure
variable {I : GenSf Map → Prop} (o : Nat) {A : Nat → Prop} {T : Need → Prop}
  (hlift : ∀ {α : Type} (m : CM Map α), Raw.RB (Map := Map) m → BodyAt o m → KCS I (liftS m))
  (hask : ∀ src N, A src → T N → KCS I (softAsk o src N : CMS Map Unit))
  (hsub : ∀ N, T N → ∀ a b, (N = Need.pair a b ∨ ∃ r, N = Need.both r a b) → T a ∧ T b)
  (hpath : ∀ N a, T N → N ≠ Need.none → T (fromPath N a))
include hlift hask hsub hpath

theorem kcsP_sureNoneS (up : Option (Nat × Nat)) (tgt : Need) (hu : ∀ r a, up = some (r, a) → A r) (ht : T tgt) :
    KCS I (sureNoneS o up tgt : CMS Map Unit) := by
  unfold sureNoneS
  split
  · exact KCS.pure' _
  · rename_i hne
    match up, hu with
    | Option.none, _ => exact hlift _ Raw.kum_crashM bodyAt_crashM
    | some (r, a), hu =>
      exact KCS.withSoft' fun _ => KCS.ite' _ (hask _ _ (hu r a rfl) (hpath _ _ ht hne))
        (hlift _ (Raw.rb_bind (Raw.kuc_kernLoop _ _ _) fun _ => Raw.rb_addOps _ _) bodyAt_kernAdd)

/-- **`sure-loop` asks from a register of its input need or of `.up`, for a part of its target.** -/
theorem kcsP_sureLoopS : ∀ (up : Option (Nat × Nat)) (ned tgt : Need), (∀ r a, up = some (r, a) → A r) →
    (∀ x, NMem ned x → A x) → T tgt → KCS I (sureLoopS o up ned tgt : CMS Map Unit)
  | up, Need.none, tgt, hu, _, ht => by
    unfold sureLoopS
    exact kcsP_sureNoneS o hlift hask hsub hpath up tgt hu ht
  | _, Need.this r, tgt, _, hn, ht => by
    unfold sureLoopS
    exact KCS.withSoft' fun _ => KCS.ite' _ (hask _ _ (hn r rfl) ht)
      (hlift _ (Raw.rb_bind (Raw.kuc_kernLoop _ _ _) fun _ => Raw.rb_addOps _ _) bodyAt_kernAdd)
  | up, Need.pair p q, tgt, hu, hn, ht => by
    have hu' : ∀ i r a, upDown up i = some (r, a) → A r := fun i r a e => by
      obtain ⟨a', e'⟩ := upDown_reg e; exact hu r a' e'
    unfold sureLoopS
    cases tgt with
    | pair tp tq =>
      have h2 := hsub _ ht tp tq (Or.inl rfl)
      exact KCS.bind' (kcsP_sureLoopS _ p tp (hu' 2) (fun x hx => hn x (Or.inl hx)) h2.1) fun _ =>
        kcsP_sureLoopS _ q tq (hu' 3) (fun x hx => hn x (Or.inr hx)) h2.2
    | none => exact KCS.pure' _
    | this _ => exact kcsP_sureNoneS o hlift hask hsub hpath up _ hu ht
    | both _ _ _ => exact kcsP_sureNoneS o hlift hask hsub hpath up _ hu ht
  | _, Need.both r h t, tgt, _, hn, ht => by
    have hr : ∀ (i r' a : Nat), (some (r, i) : Option (Nat × Nat)) = some (r', a) → A r' := fun i r' a e => by
      cases e; exact hn r (Or.inl rfl)
    unfold sureLoopS
    cases tgt with
    | pair tp tq =>
      have h2 := hsub _ ht tp tq (Or.inl rfl)
      exact KCS.bind' (kcsP_sureLoopS _ h tp (hr 2) (fun x hx => hn x (Or.inr (Or.inl hx))) h2.1) fun _ =>
        kcsP_sureLoopS _ t tq (hr 3) (fun x hx => hn x (Or.inr (Or.inr hx))) h2.2
    | both d th tt =>
      have h2 := hsub _ ht th tt (Or.inr ⟨d, rfl⟩)
      exact KCS.ite' _ (hlift _ Raw.kum_crashM bodyAt_crashM) (KCS.bind' (hlift _ (Raw.rb_addOps _ _) bodyAt_addOps) fun _ =>
        KCS.bind' (kcsP_sureLoopS _ h th (hr 2) (fun x hx => hn x (Or.inr (Or.inl hx))) h2.1) fun _ =>
          kcsP_sureLoopS _ t tt (hr 3) (fun x hx => hn x (Or.inr (Or.inr hx))) h2.2)
    | this _ => exact KCS.ite' _ (hlift _ Raw.kum_crashM bodyAt_crashM) (hlift _ (Raw.rb_addOps _ _) bodyAt_addOps)
    | none => exact KCS.pure' _

end Sure

/-- **`+coerce-lazy` keeps an invariant of the soft map** that `+soft-ask` keeps at a source meeting
`A` and a need meeting `T`, when the registers of its input need meet `A` and `+sure-require-look`
of every node's sure need (with any looks) meets `T`.  Track W26: the lifted steps keep it at every
node `o` with the body frame off `{o}` (`BodyAt`). -/
theorem kcsP_coerceLazyLS {I : GenSf Map → Prop} {A : Nat → Prop} {T : Need → Prop} (o : Nat)
    (hlift : ∀ (o : Nat) {α : Type} (m : CM Map α), Raw.RB (Map := Map) m → BodyAt o m → KCS I (liftS m))
    (hask : ∀ o src N, A src → T N → KCS I (softAsk o src N : CMS Map Unit))
    (hsub : ∀ N, T N → ∀ a b, (N = Need.pair a b ∨ ∃ r, N = Need.both r a b) → T a ∧ T b)
    (hpath : ∀ N a, T N → N ≠ Need.none → T (fromPath N a))
    {ned : Need} (less : Cape) (hn : ∀ x, NMem ned x → A x) {Q : Sure S → Prop}
    (hQ : ∀ (s : Sure S) (lok : S) (g : Gen Map) (tgt : Need) (g' : Gen Map), Q s →
      (sureRequireLook (⟨s.ned, lok⟩ : Sure S) : CM Map Need) g = some (tgt, g') → T tgt)
    (l : Lazy S) (hl : Glue.LzS Q l) :
    KCS I (coerceLazyLS ned less o l : CMS Map Unit) :=
  Raw.kcsQ_coerceLazyLS (Q := Q) (fun o s hs => by
    unfold coerceLazyS
    exact KCS.bind' (hlift o _ (Raw.rb_coerceLok _ _ _) (bodyAt_lok _ _ _)) fun lok =>
      kcs_bindR T (hlift o _ (Raw.kuc_sure _) (bodyAt_sure _))
      (fun st tgt st' e => hQ s lok _ tgt _ hs (Raw.liftS_run e).1) fun tgt ht =>
      kcsP_sureLoopS o (hlift o) (hask o) hsub hpath Option.none ned tgt (fun _ _ e => by cases e) hn ht) o l hl

/-- **`+coerce-lazy` keeps the sources of `req` below `R`** when the registers of its input need
are below `R` (`kcsP_coerceLazyLS` at `A := (· < R)`, `T := True`). -/
theorem kcsSrc_coerceLazyLS {R : Nat} {ned : Need} (less : Cape) (hn : ∀ x, NMem ned x → x < R) (o : Nat)
    (l : Lazy S) : KCS (fun s : GenSf Map => SoftSrc R s.soft) (coerceLazyLS ned less o l : CMS Map Unit) :=
  kcsP_coerceLazyLS (T := fun _ => True) o (fun _ {_} m _ _ => kcs_liftS_soft m) (fun _ _ _ hs _ => kcs_softAsk_src hs) (fun _ _ _ _ _ => ⟨trivial, trivial⟩)
    (fun _ _ _ _ => trivial) less hn (Q := fun _ => True) (fun _ _ _ _ _ _ _ => trivial) l (Raw.lzS_true l)

/-- **The source registers of `req` are below `re` where `+soft-done` starts** (track W21): the
run's invariant (`SoftHeads.src`), `+need-ord-alloc-regs` (grows `re`, its answer's registers
below the new `re`) and `+coerce-lazy` (`kcsSrc_coerceLazyLS`, then `re` grows). -/
theorem softSrc_fin {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hpre : RunPre env snd true Option.none nm) (hC : SoftCases env nm)
    {nex : NextL S} {g1 : GenSf Map} {nedF : Need} {g2 : Gen Map} {u : Unit} {g3 : GenSf Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf Map) = some (u, g3)) :
    SoftSrc g3.g.re g3.soft := by
  obtain ⟨x, g1', e, -, -, -, -, hok, -⟩ := runLCS2_ret (S := S) (Map := Map) env snd nm Option.none hpre hC
    (fun o => o) CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below bgx_gen0 trivial (softHeads_ofGen gen0)
  rw [h1] at e
  cases e
  obtain ⟨⟨k, rfl, hk⟩, hge⟩ := needOrdAllocRegs_ge ord g1.g nedF g2 h2
  have A : SoftSrc g1.g.re g1.soft := hok.src
  have B := (kcsSrc_coerceLazyLS less (fun x hx => (hge x hx).2) nex.th.there nex.laz).keep _ u g3 h3
    (A.mono hk)
  exact B.mono (Raw.coerceOK_holds.re _ _ _ _ _ _ _ h3)

/-! ## Every source off its need at the finish (track W25)

`+sure-loop` at the finish asks from a register of the fresh need of `+need-ord-alloc-regs` (in
`[L, H)`, `L` the counter after the run, `H` after the allocation) for a part of the node's need after
`+sure-require-look`, whose registers are the node's (below `L`) or fresh (at least `H`): the walk
`kcsP_sureLoopS` at the invariant `TopAt H` (`re` at least `H`, and the run's `SoftHeads.top`). -/

/-- Every requirement's source is not a register of its need. -/
def SoftTop (m : Map SoftCall) : Prop := ∀ k c, HoonMap.get m k = some c → ∀ p ∈ c.req, ¬ NMem p.2 p.1

/-- `SoftTop` at a lower bound `H` of `re`. -/
def TopAt (H : Nat) (s : GenSf Map) : Prop := H ≤ s.g.re ∧ SoftTop s.soft

/-- `+soft-ask` keeps `SoftTop` from a source off its need. -/
theorem kcs_softAsk_top {H o src : Nat} {N : Need} (h : ¬ NMem N src) :
    KCS (TopAt (Map := Map) H) (softAsk o src N : CMS Map Unit) := by
  constructor
  intro s x s' e hI
  unfold softAsk at e
  split at e
  · cases e; exact hI
  · obtain ⟨c, ec, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    refine ⟨hI.1, fun k c' e' p hp => ?_⟩
    simp only [HoonMap.get_put] at e'
    split at e'
    · cases e'
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h
      · exact hI.2 _ c ec p hp
    · exact hI.2 k c' e' p hp

/-- **`SoftTop` is kept at a node** whose sure need has its registers below `L`, from an input need
whose registers are in `[L, H)`, at `re` at least `H`. -/
theorem top_coerceLazyS {L H : Nat} {ned : Need} (hn : ∀ x, NMem ned x → L ≤ x ∧ x < H) (o : Nat) (laz : Sure S)
    (less : Cape) (hl : Glue.DN L laz) :
    KCS (TopAt (Map := Map) H) (coerceLazyS ned o laz less : CMS Map Unit) := by
  constructor
  intro s x s' h hs
  unfold coerceLazyS at h
  simp only [bind, StateT.bind] at h
  obtain ⟨⟨lok, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨tgt, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  have e1 : s1 = s := by
    unfold liftS at h1
    obtain ⟨⟨a, g1⟩, h1', e⟩ := Option.map_eq_some_iff.mp h1
    obtain ⟨l, -, e'⟩ := Option.map_eq_some_iff.mp h1'
    cases e'; cases e; rfl
  subst e1
  unfold liftS at h2
  obtain ⟨⟨t, g2⟩, h2', e2⟩ := Option.map_eq_some_iff.mp h2
  cases e2
  have L' := sureRequireLook_spec h2'
  have ht : ∀ y, NMem t y → y < L ∨ H ≤ y := fun y hy =>
    (L'.mem y hy).imp (fun h => hl.2 y h) fun h => Nat.le_trans hs.1 h.1
  have hlift : ∀ {α : Type} (m : CM Map α), Raw.RB (Map := Map) m → KCS (TopAt (Map := Map) H) (liftS m) :=
    fun m hm => Raw.kcs_liftS_rb (fun _ _ _ h1 h2 => ⟨Nat.le_trans h2.1 h1, h2.2⟩) m hm
  exact (kcsP_sureLoopS (I := TopAt (Map := Map) H) (A := fun x => L ≤ x ∧ x < H)
    (T := fun N => ∀ y, NMem N y → y < L ∨ H ≤ y) o (fun m hm _ => hlift m hm)
    (fun src N hA hT => kcs_softAsk_top fun hm => by
      have := hA.1; have := hA.2; rcases hT src hm with h | h <;> omega)
    (fun N hN a b hab => by
      rcases hab with rfl | ⟨r, rfl⟩
      · exact ⟨fun y hy => hN y (Or.inl hy), fun y hy => hN y (Or.inr hy)⟩
      · exact ⟨fun y hy => hN y (Or.inr (Or.inl hy)), fun y hy => hN y (Or.inr (Or.inr hy))⟩)
    (fun N a hN _ y hy => hN y (nmem_fromPath N a y hy)) Option.none ned t (fun _ _ e => by cases e) hn ht).keep
    _ x s' h ⟨Nat.le_trans hs.1 L'.le, hs.2⟩

/-- **`+coerce-lazy` keeps `SoftTop`** on a tree whose sure needs have their registers below `L`, from
an input need whose registers are in `[L, H)`, at `re` at least `H`. -/
theorem top_coerceLazyLS {L H : Nat} {ned : Need} (less : Cape) (hn : ∀ x, NMem ned x → L ≤ x ∧ x < H) (o : Nat)
    (l : Lazy S) (hl : Glue.LzS (Glue.DN L) l) :
    KCS (TopAt (Map := Map) H) (coerceLazyLS ned less o l : CMS Map Unit) :=
  Raw.kcsQ_coerceLazyLS (Q := Glue.DN L) (fun o s hs => top_coerceLazyS hn o s less hs) o l hl

/-- **Every requirement's source is off its need where `+soft-done` starts** (track W25): the run's
invariant (`SoftHeads.top`), `+need-ord-alloc-regs` (fresh registers in `[g1.re, g2.re)`) and
`+coerce-lazy` (`top_coerceLazyLS`; the run's tree has its registers below `g1.re`, `Raw.gx_runLCS2`). -/
theorem softTop_fin {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hpre : RunPre env snd true Option.none nm) (hC : SoftCases env nm)
    {nex : NextL S} {g1 : GenSf Map} {nedF : Need} {g2 : Gen Map} {u : Unit} {g3 : GenSf Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf Map) = some (u, g3)) :
    SoftTop g3.soft := by
  obtain ⟨x, g1', e, -, -, -, -, hok, -⟩ := runLCS2_ret (S := S) (Map := Map) env snd nm Option.none hpre hC
    (fun o => o) CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below bgx_gen0 trivial (softHeads_ofGen gen0)
  rw [h1] at e
  cases e
  have G1 := (Raw.gx_runLCS2 env snd nm Option.none CGoalL.done [] _ _ nex trivial trivial h1).1
  have hge := (needOrdAllocRegs_ge ord g1.g nedF g2 h2).2
  exact ((top_coerceLazyLS less hge nex.th.there nex.laz
    (Raw.lzS_dn_of_gxl (show Raw.GXL g1.g.re nex.laz from ⟨G1.1, G1.2⟩))).keep _ u g3 h3
    ⟨Nat.le_refl _, fun k c ec => (hok.top k c ec).2⟩).2

/-! ## The body frame of `+coerce-lazy` (track W26)

`+coerce-lazy` writes ops only at its nodes: the run's entry and the entries of the run's tree, which
are tagged.  `Raw.kcsQ_coerceLazyLS` walks the tree at an invariant that every node step keeps at ANY
label; the body frame is kept at the nodes only, so its walk takes the node labels (`kcsB_*`). -/

/-- **One node of `+coerce-lazy` has the frame off a set holding its label.** -/
theorem kcsB_node {F : Nat → Prop} {g0 : Gen Map} {ned : Need} {o : Nat} (hF : F o) (s : Sure S) (less : Cape) :
    KCS (fun st : GenSf Map => FrB F g0 st.g) (coerceLazyS ned o s less : CMS Map Unit) := by
  have hlift : ∀ {α : Type} (m : CM Map α), Raw.RB (Map := Map) m → BodyAt o m →
      KCS (fun st : GenSf Map => FrB F g0 st.g) (liftS m) :=
    fun m _ hb => ⟨fun st x st' e h => by
      obtain ⟨e1, -⟩ := Raw.liftS_run e
      exact h.trans ((hb _ _ _ e1).mono fun y hy => by subst hy; exact hF) fun _ h _ => h⟩
  have hask : ∀ (o' src : Nat) (N : Need), True → True →
      KCS (fun st : GenSf Map => FrB F g0 st.g) (softAsk o' src N : CMS Map Unit) :=
    fun o' src N _ _ => ⟨fun st x st' e h => by
      unfold softAsk at e
      split at e
      · cases e; exact h
      · obtain ⟨c, -, e'⟩ := Option.map_eq_some_iff.mp e
        cases e'; exact h⟩
  unfold coerceLazyS
  exact KCS.bind' (hlift _ (Raw.rb_coerceLok _ _ _) (bodyAt_lok _ _ _)) fun lok =>
    KCS.bind' (hlift _ (Raw.kuc_sure _) (bodyAt_sure _)) fun tgt =>
    kcsP_sureLoopS (A := fun _ => True) (T := fun _ => True) o hlift (hask o) (fun _ _ _ _ _ => ⟨trivial, trivial⟩)
      (fun _ _ _ _ => trivial) Option.none ned tgt (fun _ _ _ => trivial) (fun _ _ => trivial) trivial

section WalkAt
variable {I : GenSf Map → Prop} {Q : Nat → Sure S → Prop} {ned : Need} {less : Cape}
  (hf : ∀ o s, Q o s → KCS I (coerceLazyS ned o s less : CMS Map Unit))
include hf

mutual
/-- **`+coerce-lazy` keeps an invariant its node step keeps at every node meeting `Q` at its label**
(the root and every entry of the tree).  Track C9b: generalized from the body frame (`F o`, the
instance in `frB_coerceLazyLS`) to any invariant and any labelled node predicate. -/
theorem kcsB_coerceLazyLS :
    ∀ (o : Nat) (l : Lazy S), Q o l.sure → (∀ e ∈ entries l, Q e.1 e.2.sure) →
    KCS I (coerceLazyLS ned less o l : CMS Map Unit)
  | o, mk s f b, ho, he => by
    unfold coerceLazyLS
    exact KCS.bind' (hf o s ho) fun _ => KCS.ite' _ (KCS.pure' _)
      (KCS.bind' (kcsB_coerceBondsS b fun e h => he e (by simp only [entries, List.mem_append]; exact Or.inl h))
        fun _ => kcsB_coerceForksS f fun e h => he e (by simp only [entries, List.mem_append]; exact Or.inr h))

theorem kcsB_coerceBondsS :
    ∀ (b : List (Nat × Lazy S)), (∀ e ∈ bondEntries b, Q e.1 e.2.sure) →
    KCS I (coerceBondsS ned less b : CMS Map Unit)
  | [], _ => by unfold coerceBondsS; exact KCS.pure' _
  | (o, l) :: rest, h => by
    unfold coerceBondsS
    exact KCS.bind' (kcsB_coerceLazyLS o l (h (o, l) (by simp [bondEntries]))
      fun e he => h e (by simp [bondEntries, he])) fun _ =>
      kcsB_coerceBondsS rest fun e he => h e (by simp [bondEntries, he])

theorem kcsB_coerceForksS :
    ∀ (f : List (ForkE S)), (∀ e ∈ forkEntries f, Q e.1 e.2.sure) →
    KCS I (coerceForksS ned less f : CMS Map Unit)
  | [], _ => by unfold coerceForksS; exact KCS.pure' _
  | ((oy, y), (on, n)) :: rest, h => by
    unfold coerceForksS
    exact KCS.bind' (kcsB_coerceLazyLS oy y (h (oy, y) (by simp [forkEntries]))
      fun e he => h e (by simp [forkEntries, he])) fun _ =>
      KCS.bind' (kcsB_coerceLazyLS on n (h (on, n) (by simp [forkEntries]))
        fun e he => h e (by simp [forkEntries, he])) fun _ =>
        kcsB_coerceForksS rest fun e he => h e (by simp [forkEntries, he])
end

end WalkAt

/-- **`+coerce-lazy` writes no untagged old body but at its root** where every entry of its tree is
tagged (`FrB.tagged`). -/
theorem frB_coerceLazyLS {nedF : Need} {less : Cape} {there : Nat} {laz : Lazy S} {s s' : GenSf Map} {u : Unit}
    (ht : ∀ e ∈ entries laz, HasT s.g e.1) (h : coerceLazyLS nedF less there laz s = some (u, s')) :
    FrB (· = there) s.g s'.g :=
  FrB.tagged ((kcsB_coerceLazyLS (Q := fun x _ => x = there ∨ HasT s.g x)
    (fun _ x ho => kcsB_node (F := fun x => x = there ∨ HasT s.g x) (g0 := s.g) ho x less) there laz (Or.inl rfl)
    fun e he => Or.inr (ht e he)).keep _ _ _ h (FrB.refl _ _))

/-- **The body frame of the finish** (track W27c, cut out of `emptyBody_fin`): from the end of the
`%done` run to where `+soft-done` starts, off the run's entry: `+need-ord-alloc-regs` grows `re`
only, and `+coerce-lazy` writes at the entry and at the entries of the run's tree, which are tagged
(`lok_nodes`). -/
theorem frB_fin {ord : NeedOrd} {less : Cape} {nex : NextL S} {π : Nat → Nat} {g1 : GenSf Map} {nedF : Need}
    {g2 : Gen Map} {u : Unit} {g3 : GenSf Map} (hn : NOK π g1.g nex)
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf Map) = some (u, g3)) :
    FrB (· = nex.th.there) g1.g g3.g := by
  obtain ⟨o12, -⟩ := needOrdAllocRegs_ge ord g1.g nedF g2 h2
  have F1 : FrB (· = nex.th.there) g1.g g2 := frB_onlyRe o12
  obtain ⟨k, e12, -⟩ := o12
  have ht : ∀ e ∈ entries nex.laz, HasT g2 e.1 := fun e he => by
    rw [e12]; exact ((lok_nodes hn.laz).2 e he).2
  exact F1.trans (frB_coerceLazyLS (s := (⟨g2, g1.soft⟩ : GenSf Map)) ht h3) fun _ h _ => h

/-- **An empty body passes the finish** (track W26, aim 2 after the run): from the end of the `%done`
run to where `+soft-done` starts, an untagged old block with an empty body, other than the run's entry,
keeps its empty body (`frB_fin`).  At a soft `last` this is `SoftRest`, given `last.body = []` at the
run's end and `last ≠ there`. -/
theorem emptyBody_fin {ord : NeedOrd} {less : Cape} {nex : NextL S} {π : Nat → Nat} {g1 : GenSf Map} {nedF : Need}
    {g2 : Gen Map} {u : Unit} {g3 : GenSf Map} (hn : NOK π g1.g nex)
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf Map) = some (u, g3))
    {x : Nat} (hx : x ≠ nex.th.there) (hlt : x < g1.g.bo) (hT : ¬ HasT g1.g x) (hb : HasB g1.g x)
    (h0 : ∀ b, HoonMap.get g1.g.blocks x = some b → b.body = []) :
    ∀ b, HoonMap.get g3.g.blocks x = some b → b.body = [] :=
  body_up (frB_fin hn h2 h3) hx hlt hT hb h0

#check @SoftTop
#check @TopAt
#check @kcs_softAsk_top
#check @top_coerceLazyS
#check @top_coerceLazyLS
#check @softTop_fin
#print axioms softTop_fin
#check @kcs_liftS_soft
#check @kcs_softAsk_src
#check @kcs_bindR
#check @kcsP_sureNoneS
#check @kcsP_sureLoopS
#check @kcsP_coerceLazyLS
#check @BodyAt
#check @kcsB_node
#check @kcsB_coerceLazyLS
#check @frB_coerceLazyLS
#check @emptyBody_fin
#print axioms emptyBody_fin
#check @kcsSrc_coerceLazyLS
#check @softSrc_fin
#print axioms softSrc_fin

end Comp
end SkaModel
end Formalization
