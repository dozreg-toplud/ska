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

The walk of `sure-loop` is that of `Raw.kcsT_sureLoopS` (track C1), which reads the target of each
`+soft-ask`, not its source: the two could be one walk over a predicate of both.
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

section Sure
variable (R o : Nat)

theorem kcsSrc_sureNoneS (up : Option (Nat × Nat)) (tgt : Need) (hu : ∀ r a, up = some (r, a) → r < R) :
    KCS (fun s : GenSf Map => SoftSrc R s.soft) (sureNoneS o up tgt : CMS Map Unit) := by
  unfold sureNoneS
  refine KCS.ite' _ (KCS.pure' _) ?_
  match up, hu with
  | Option.none, _ => exact kcs_liftS_soft _
  | some (r, a), hu =>
    exact KCS.withSoft' fun _ => KCS.ite' _ (kcs_softAsk_src (hu r a rfl)) (kcs_liftS_soft _)

/-- **`sure-loop` asks from a register of its input need or of `.up`**: below `R` when those are. -/
theorem kcsSrc_sureLoopS : ∀ (up : Option (Nat × Nat)) (ned tgt : Need), (∀ r a, up = some (r, a) → r < R) →
    (∀ x, NMem ned x → x < R) → KCS (fun s : GenSf Map => SoftSrc R s.soft) (sureLoopS o up ned tgt : CMS Map Unit)
  | up, Need.none, tgt, hu, _ => by
    unfold sureLoopS
    exact kcsSrc_sureNoneS R o up tgt hu
  | _, Need.this r, tgt, _, hn => by
    unfold sureLoopS
    exact KCS.withSoft' fun _ => KCS.ite' _ (kcs_softAsk_src (hn r rfl)) (kcs_liftS_soft _)
  | up, Need.pair p q, tgt, hu, hn => by
    have hu' : ∀ i r a, upDown up i = some (r, a) → r < R := fun i r a e => by
      obtain ⟨a', e'⟩ := upDown_reg e; exact hu r a' e'
    unfold sureLoopS
    cases tgt with
    | pair tp tq =>
      exact KCS.bind' (kcsSrc_sureLoopS _ p tp (hu' 2) fun x hx => hn x (Or.inl hx)) fun _ =>
        kcsSrc_sureLoopS _ q tq (hu' 3) fun x hx => hn x (Or.inr hx)
    | none => exact KCS.pure' _
    | this _ => exact kcsSrc_sureNoneS R o up _ hu
    | both _ _ _ => exact kcsSrc_sureNoneS R o up _ hu
  | _, Need.both r h t, tgt, _, hn => by
    have hr : ∀ (i r' a : Nat), (some (r, i) : Option (Nat × Nat)) = some (r', a) → r' < R := fun i r' a e => by
      cases e; exact hn r (Or.inl rfl)
    unfold sureLoopS
    cases tgt with
    | pair tp tq =>
      exact KCS.bind' (kcsSrc_sureLoopS _ h tp (hr 2) fun x hx => hn x (Or.inr (Or.inl hx))) fun _ =>
        kcsSrc_sureLoopS _ t tq (hr 3) fun x hx => hn x (Or.inr (Or.inr hx))
    | both d th tt =>
      exact KCS.ite' _ (kcs_liftS_soft _) (KCS.bind' (kcs_liftS_soft _) fun _ =>
        KCS.bind' (kcsSrc_sureLoopS _ h th (hr 2) fun x hx => hn x (Or.inr (Or.inl hx))) fun _ =>
          kcsSrc_sureLoopS _ t tt (hr 3) fun x hx => hn x (Or.inr (Or.inr hx)))
    | this _ => exact KCS.ite' _ (kcs_liftS_soft _) (kcs_liftS_soft _)
    | none => exact KCS.pure' _

end Sure

/-- **`+coerce-lazy` keeps the sources of `req` below `R`** when the registers of its input need
are below `R`. -/
theorem kcsSrc_coerceLazyLS {R : Nat} {ned : Need} (less : Cape) (hn : ∀ x, NMem ned x → x < R) (o : Nat)
    (l : Lazy S) : KCS (fun s : GenSf Map => SoftSrc R s.soft) (coerceLazyLS ned less o l : CMS Map Unit) :=
  Raw.kcsQ_coerceLazyLS (Q := fun _ => True) (fun o s _ => by
    unfold coerceLazyS
    exact KCS.bind' (kcs_liftS_soft _) fun _ => KCS.bind' (kcs_liftS_soft _) fun _ =>
      kcsSrc_sureLoopS R o Option.none ned _ (fun _ _ e => by cases e) hn) o l (Raw.lzS_true l)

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
#check @kcsSrc_sureNoneS
#check @kcsSrc_sureLoopS
#check @kcsSrc_coerceLazyLS
#check @softSrc_fin
#print axioms softSrc_fin

end Comp
end SkaModel
end Formalization
