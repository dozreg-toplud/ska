import lemmas.Ska.RunTotalFin
import lemmas.Ska.CoerceOKOf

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

section Sure
variable {P : Map SoftCall → Prop} (o : Nat) {A : Nat → Prop} {T : Need → Prop}
  (hask : ∀ o src N, A src → T N → KCS (fun s : GenSf Map => P s.soft) (softAsk o src N : CMS Map Unit))
  (hsub : ∀ N, T N → ∀ a b, (N = Need.pair a b ∨ ∃ r, N = Need.both r a b) → T a ∧ T b)
  (hpath : ∀ N a, T N → N ≠ Need.none → T (fromPath N a))
include hask hsub hpath

theorem kcsP_sureNoneS (up : Option (Nat × Nat)) (tgt : Need) (hu : ∀ r a, up = some (r, a) → A r) (ht : T tgt) :
    KCS (fun s : GenSf Map => P s.soft) (sureNoneS o up tgt : CMS Map Unit) := by
  unfold sureNoneS
  split
  · exact KCS.pure' _
  · rename_i hne
    match up, hu with
    | Option.none, _ => exact kcs_liftS_soft _
    | some (r, a), hu =>
      exact KCS.withSoft' fun _ => KCS.ite' _ (hask _ _ _ (hu r a rfl) (hpath _ _ ht hne)) (kcs_liftS_soft _)

/-- **`sure-loop` asks from a register of its input need or of `.up`, for a part of its target.** -/
theorem kcsP_sureLoopS : ∀ (up : Option (Nat × Nat)) (ned tgt : Need), (∀ r a, up = some (r, a) → A r) →
    (∀ x, NMem ned x → A x) → T tgt → KCS (fun s : GenSf Map => P s.soft) (sureLoopS o up ned tgt : CMS Map Unit)
  | up, Need.none, tgt, hu, _, ht => by
    unfold sureLoopS
    exact kcsP_sureNoneS o hask hsub hpath up tgt hu ht
  | _, Need.this r, tgt, _, hn, ht => by
    unfold sureLoopS
    exact KCS.withSoft' fun _ => KCS.ite' _ (hask _ _ _ (hn r rfl) ht) (kcs_liftS_soft _)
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
    | this _ => exact kcsP_sureNoneS o hask hsub hpath up _ hu ht
    | both _ _ _ => exact kcsP_sureNoneS o hask hsub hpath up _ hu ht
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
      exact KCS.ite' _ (kcs_liftS_soft _) (KCS.bind' (kcs_liftS_soft _) fun _ =>
        KCS.bind' (kcsP_sureLoopS _ h th (hr 2) (fun x hx => hn x (Or.inr (Or.inl hx))) h2.1) fun _ =>
          kcsP_sureLoopS _ t tt (hr 3) (fun x hx => hn x (Or.inr (Or.inr hx))) h2.2)
    | this _ => exact KCS.ite' _ (kcs_liftS_soft _) (kcs_liftS_soft _)
    | none => exact KCS.pure' _

/-- **`+coerce-lazy` keeps an invariant of the soft map** that `+soft-ask` keeps at a source meeting
`A` and a need meeting `T`, when the registers of its input need meet `A` and `+sure-require-look`
of every node's sure need (with any looks) meets `T`. -/
theorem kcsP_coerceLazyLS {ned : Need} (less : Cape) (hn : ∀ x, NMem ned x → A x) {Q : Sure S → Prop}
    (hQ : ∀ (s : Sure S) (lok : S) (g : Gen Map) (tgt : Need) (g' : Gen Map), Q s →
      (sureRequireLook (⟨s.ned, lok⟩ : Sure S) : CM Map Need) g = some (tgt, g') → T tgt)
    (l : Lazy S) (hl : Glue.LzS Q l) :
    KCS (fun s : GenSf Map => P s.soft) (coerceLazyLS ned less o l : CMS Map Unit) :=
  Raw.kcsQ_coerceLazyLS (Q := Q) (fun o s hs => by
    unfold coerceLazyS
    exact KCS.bind' (kcs_liftS_soft _) fun lok => kcs_bindR T (kcs_liftS_soft _)
      (fun st tgt st' e => hQ s lok _ tgt _ hs (Raw.liftS_run e).1) fun tgt ht =>
      kcsP_sureLoopS o hask hsub hpath Option.none ned tgt (fun _ _ e => by cases e) hn ht) o l hl

end Sure

/-- **`+coerce-lazy` keeps the sources of `req` below `R`** when the registers of its input need
are below `R` (`kcsP_coerceLazyLS` at `A := (· < R)`, `T := True`). -/
theorem kcsSrc_coerceLazyLS {R : Nat} {ned : Need} (less : Cape) (hn : ∀ x, NMem ned x → x < R) (o : Nat)
    (l : Lazy S) : KCS (fun s : GenSf Map => SoftSrc R s.soft) (coerceLazyLS ned less o l : CMS Map Unit) :=
  kcsP_coerceLazyLS (T := fun _ => True) o (fun _ _ _ hs _ => kcs_softAsk_src hs) (fun _ _ _ _ _ => ⟨trivial, trivial⟩)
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
    (fun o => o) CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below trivial (softHeads_ofGen gen0)
  rw [h1] at e
  cases e
  obtain ⟨⟨k, rfl, hk⟩, hge⟩ := needOrdAllocRegs_ge ord g1.g nedF g2 h2
  have A : SoftSrc g1.g.re g1.soft := hok.src
  have B := (kcsSrc_coerceLazyLS less (fun x hx => (hge x hx).2) nex.th.there nex.laz).keep _ u g3 h3
    (A.mono hk)
  exact B.mono (Raw.coerceOK_holds.re _ _ _ _ _ _ _ h3)

#check @kcs_liftS_soft
#check @kcs_softAsk_src
#check @kcs_bindR
#check @kcsP_sureNoneS
#check @kcsP_sureLoopS
#check @kcsP_coerceLazyLS
#check @kcsSrc_coerceLazyLS
#check @softSrc_fin
#print axioms softSrc_fin

end Comp
end SkaModel
end Formalization
