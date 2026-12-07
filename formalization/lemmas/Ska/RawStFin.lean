import lemmas.Ska.RawStRunLCH

/-!
# The post-run steps of the n-ary soft finish (track O14)

`finishLFCS2` runs `runLCS2` toward `%done` (`runOK_runLCS2`: `RG` and `JFit` of the result's jump),
then `+need-ord-alloc-regs` (quiet), `+coerce-lazy` (`coerceLazyLS`: quiet on the `Gen` part,
`qs_coerceLazyLS`), `+soft-done` (`softDone softEmit`), the baked immediates (`addOps`, quiet) and
`finPes`: `+coerce-soft` (`coerceSoftM`, `o_coerceSoftM`: fresh blocks only) at a pessimized need.

* `qs_sureLoopS`, **`qs_coerceLazyLS`**: `+coerce-lazy` with soft calls makes no label.
* `qm_coerceSoftW`, `qm_softConsM`, **`o_coerceSoftM`** (the outer frame of O11 at a goal whose
  frame holds the start label), **`finPesSt_of_rg`**: `RG` and a fitting start give `FinPesSt`.
* **`SoftDoneSt`**: what `+soft-done` owes (from the state after `+coerce-lazy`: `RG` again and a
  frame); **`runLFSt_of_softDone`**: `RunLFSt` from it.  So `finishLFCS2_stInv` needs only
  `SoftDoneSt` (`stInv_finishLFCS2`).  `SoftDoneSt` is a theorem on treaps (`softDoneSt_treap`,
  `RawStSoftEmit.lean`, track O18), where `runLFSt_treap` and `stInv_finishLFCS2_treap` have no premise.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-! ## `+coerce-lazy` with soft calls makes no label -/

theorem qs_sureNoneS (o : Nat) (up : Option (Nat × Nat)) (tgt : Need) :
    QuietOn (fun s : GenSf Map => s.g) (sureNoneS o up tgt : CMS Map Unit) := by
  unfold sureNoneS
  refine QuietOn.ite' _ (QuietOn.pure' _) ?_
  split
  · exact QuietOn.liftS QM.crash
  · exact qs_withSoft fun sf => QuietOn.ite' _ (qs_softAsk _ _ _)
      (QuietOn.liftS (QM.bind' (by unfold kernNeed; exact qm_kernLoop _ _ _) fun _ => QM.addOps' _ _))

theorem qs_sureLoopS (o : Nat) :
    ∀ (up : Option (Nat × Nat)) (ned tgt : Need), QuietOn (fun s : GenSf Map => s.g) (sureLoopS o up ned tgt : CMS Map Unit)
  | up, Need.none, tgt => by
    simp only [sureLoopS]; exact qs_sureNoneS o up tgt
  | _, Need.this r, tgt => by
    simp only [sureLoopS]
    exact qs_withSoft fun sf => QuietOn.ite' _ (qs_softAsk _ _ _)
      (QuietOn.liftS (QM.bind' (by unfold kernNeed; exact qm_kernLoop _ _ _) fun _ => QM.addOps' _ _))
  | up, Need.pair p q, tgt => by
    cases tgt with
    | none => simp only [sureLoopS]; exact QuietOn.pure' _
    | this d => simp only [sureLoopS]; exact qs_sureNoneS o up _
    | pair tp tq => simp only [sureLoopS]; exact QuietOn.bind' (qs_sureLoopS o _ p tp) fun _ => qs_sureLoopS o _ q tq
    | both d th tt => simp only [sureLoopS]; exact qs_sureNoneS o up _
  | _, Need.both r h t, tgt => by
    cases tgt with
    | none => simp only [sureLoopS]; exact QuietOn.pure' _
    | this d => simp only [sureLoopS]; exact QuietOn.ite' _ (QuietOn.liftS QM.crash) (QuietOn.liftS (QM.addOps' _ _))
    | pair tp tq => simp only [sureLoopS]; exact QuietOn.bind' (qs_sureLoopS o _ h tp) fun _ => qs_sureLoopS o _ t tq
    | both d th tt =>
      simp only [sureLoopS]
      exact QuietOn.ite' _ (QuietOn.liftS QM.crash) (QuietOn.bind' (QuietOn.liftS (QM.addOps' _ _)) fun _ =>
        QuietOn.bind' (qs_sureLoopS o _ h th) fun _ => qs_sureLoopS o _ t tt)

theorem qs_coerceLazyS (ned : Need) (o : Nat) (laz : Sure S) (less : Cape) :
    QuietOn (fun s : GenSf Map => s.g) (coerceLazyS ned o laz less : CMS Map Unit) := by
  unfold coerceLazyS
  exact QuietOn.bind' (QuietOn.liftS (QM.lift' _)) fun _ =>
    QuietOn.bind' (QuietOn.liftS (qm_sureRequireLook _)) fun tgt => qs_sureLoopS o Option.none ned tgt

mutual
/-- **`+coerce-lazy` with soft calls makes no label.** -/
theorem qs_coerceLazyLS (ned : Need) (less : Cape) :
    ∀ (o : Nat) (l : Lazy S), QuietOn (fun s : GenSf Map => s.g) (coerceLazyLS ned less o l : CMS Map Unit)
  | o, mk s fk bd => by
    rw [coerceLazyLS]
    exact QuietOn.bind' (qs_coerceLazyS ned o s less) fun _ => QuietOn.ite' _ (QuietOn.pure' _)
      (QuietOn.bind' (qs_coerceBondsS ned less bd) fun _ => qs_coerceForksS ned less fk)

theorem qs_coerceBondsS (ned : Need) (less : Cape) :
    ∀ (l : List (Nat × Lazy S)), QuietOn (fun s : GenSf Map => s.g) (coerceBondsS ned less l : CMS Map Unit)
  | [] => by rw [coerceBondsS]; exact QuietOn.pure' _
  | (o, l) :: rest => by
    rw [coerceBondsS]
    exact QuietOn.bind' (qs_coerceLazyLS ned less o l) fun _ => qs_coerceBondsS ned less rest

theorem qs_coerceForksS (ned : Need) (less : Cape) :
    ∀ (l : List (ForkE S)), QuietOn (fun s : GenSf Map => s.g) (coerceForksS ned less l : CMS Map Unit)
  | [] => by rw [coerceForksS]; exact QuietOn.pure' _
  | ((oy, y), (on, n)) :: rest => by
    rw [coerceForksS]
    exact QuietOn.bind' (qs_coerceLazyLS ned less oy y) fun _ => QuietOn.bind' (qs_coerceLazyLS ned less on n) fun _ =>
      qs_coerceForksS ned less rest
end

/-! ## `+coerce-soft`: fresh blocks only -/

theorem qm_coerceSoftW : ∀ (np : NeedOrd) (ned : Need) (req : List (Nat × Need)),
    QM (coerceSoftW np ned req : CM Map (Need × List (Nat × Need)))
  | NeedOrd.none, ned, req => by unfold coerceSoftW; qmb
  | NeedOrd.this, ned, req => by unfold coerceSoftW; qmb
  | NeedOrd.pair p q, ned, req => by
    have go : ∀ (h t : Need), QM ((do
        let (hed, req1) ← coerceSoftW p h req
        let (tel, req2) ← coerceSoftW q t req1
        if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.pair hed tel, req2)) :
          CM Map (Need × List (Nat × Need))) := fun h t =>
      QM.bind' (qm_coerceSoftW p h req) fun x =>
        QM.bind' (qm_coerceSoftW q t x.2) fun y => QM.ite' _ QM.crash (QM.pure' _)
    unfold coerceSoftW
    cases ned <;> first | exact go _ _ | exact QM.crash
  | NeedOrd.both p q, ned, req => by
    have go : ∀ (r : Nat) (h t : Need), QM ((do
        let (hed, req1) ← coerceSoftW p h req
        let (tel, req2) ← coerceSoftW q t req1
        if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.both r hed tel, req2)) :
          CM Map (Need × List (Nat × Need))) := fun r h t =>
      QM.bind' (qm_coerceSoftW p h req) fun x =>
        QM.bind' (qm_coerceSoftW q t x.2) fun y => QM.ite' _ QM.crash (QM.pure' _)
    unfold coerceSoftW
    cases ned <;> first | exact go _ _ _ | exact QM.bind' QM.re' fun r => go r _ _

theorem qm_softConsM (tom : List (Nat × Nat)) :
    ∀ (ned : Need) (axe : Nat) (k : Sock), QM (softConsM tom ned axe k : CM Map (List Pole × Nat))
  | ned, axe, k => by
    unfold softConsM
    split
    · exact QM.pure' _
    · split
      · exact QM.pure' _
      · exact QM.pure' _
      · exact QM.bind' QM.re' fun r => by split <;> first | exact QM.pure' _ | exact QM.crash
      · exact QM.bind' (qm_softConsM tom _ _ _) fun _ => QM.bind' (qm_softConsM tom _ _ _) fun _ =>
          QM.bind' QM.re' fun _ => QM.pure' _

/-- **`+coerce-soft` in the outer frame**: its blocks are fresh, their jumps go to the start label
`o` (`OJ`), to each other and to its fail block (an end). -/
theorem o_coerceSoftM {goal : CGoalL S} {g0 g g' : Comp.Gen Map} {b : Bell} {rin : Option Noun} {np : NeedOrd}
    {ned : Need} {o : Nat} {x : Need × Nat} {sm0 sm : Map SoftCall} (O : OSt goal g0 g sm0 sm) (J : OJ goal g0 g (jmp0 o))
    (e : (coerceSoftM b rin np ned o : CM Map (Need × Nat)) g = some (x, g')) : OSt goal g0 g' sm0 sm := by
  unfold coerceSoftM at e
  obtain ⟨⟨nd, req⟩, g1, e1, e⟩ := bind_some e
  obtain ⟨O1, F1⟩ := O.quiet ((qm_coerceSoftW _ _ _).q _ _ _ e1)
  obtain ⟨gq, g2, e2, e⟩ := bind_some e
  rw [get_apply, Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  split at e
  · cases e; exact O1
  obtain ⟨⟨kon, rub⟩, g3, e3, e⟩ := bind_some e
  obtain ⟨O3, F3⟩ := O1.quiet ((qm_softConsM _ _ _ _).q _ _ _ e3)
  obtain ⟨fail, g4, e4, e⟩ := bind_some e
  obtain ⟨O4, F4, Jf, hf⟩ := O3.emit rfl (fun j hj => by rw [finJumps_jumpOpR] at hj; cases hj) e4
  obtain ⟨first, g5, e5, e⟩ := bind_some e
  rw [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  have Jo := ((J.fr F1).fr F3).fr F4
  have loop : ∀ (l : List (Nat × Need)) (nxt : Nat) {ga gb : Comp.Gen Map} {y : Nat}, OSt goal g0 ga sm0 sm →
      OJ goal g0 ga (jmp0 nxt) → OJ goal g0 ga (jmp0 fail) →
      (l.foldlM (fun nxt (p : Nat × Need) => monoTryCall p.2 nxt p.1 fail) nxt : CM Map Nat) ga = some (y, gb) →
      OSt goal g0 gb sm0 sm := by
    intro l
    induction l with
    | nil =>
      intro nxt ga gb y Oa Ja Jfa ea
      simp only [List.foldlM, pure_apply, Option.some.injEq, Prod.mk.injEq] at ea
      obtain ⟨-, rfl⟩ := ea; exact Oa
    | cons p rest ih =>
      intro nxt ga gb y Oa Ja Jfa ea
      simp only [List.foldlM] at ea
      obtain ⟨n1, gc, ec, ea⟩ := bind_some ea
      obtain ⟨Oc, Fc, Jc⟩ := o_monoTryLoop fail p.2 p.1 nxt Oa Ja Jfa ec
      exact ih n1 Oc Jc (Jfa.fr Fc) ea
  exact loop req o O4 Jo (oJ_new Jf hf) e5

/-! ## `RunLFSt` from what `+soft-done` owes -/

/-- **What `+soft-done` owes** in the n-ary soft finish: from the state after the run,
`+need-ord-alloc-regs` and `+coerce-lazy`, with `RG`, `RG` again and a frame (old blocks keep their
parameters, a block put at an old label with no block has none). -/
def SoftDoneSt (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tapS : Map SoftCall → List (Nat × SoftCall))
    (nm : Nomm) (ord : NeedOrd) (less : Cape) : Prop :=
  ∀ nex g1 nedFinal g2 u g3 g3',
    runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
    needOrdAllocRegs ord g1.g = some (nedFinal, g2) →
    coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    softDone softEmit tapS g3 = some g3' → RG g3.g → RG g3' ∧ Fr (fun _ => True) g3.g g3'

/-- **`RunLFSt` from `SoftDoneSt`**: the run (`runOK_runLCS2`), the quiet steps, the baked
immediates and `+coerce-soft` keep `RG`. -/
theorem runLFSt_of_softDone {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    (hS : SoftDoneSt (S := S) (Map := Map) env snd tapS nm ord less) :
    RunLFSt (S := S) (Map := Map) env snd tapS nm ord less bake pes := by
  intro nex g1 nedFinal g2 u g3 g3' u' g4 h1 h2 h3 h3' h4
  have P := runOK_runLCS2 env snd nm Option.none _ _ _ _ _ h1 rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx), softI_empty _, fun x hp => absurd hp (pl_empty x)⟩
  obtain ⟨R2, F2, -, -⟩ := rg_qm (T := fun _ => True) (kdl_qm_needOrd ord) P.rg h2
  obtain ⟨R3, F3⟩ := rg_quiet (T := fun _ => True) R2 ((qs_coerceLazyLS nedFinal less _ _).q _ _ _ h3)
  obtain ⟨R3', F3'⟩ := hS nex g1 nedFinal g2 u g3 g3' h1 h2 h3 h3' R3
  obtain ⟨R4, F4, -, -⟩ := rg_qm (T := fun _ => True) (QM.addOps' _ _) R3' h4
  have J4 : JFit g4 (jmp0 nex.th.there) := jfit_jmp0 ((((P.jf.fr F2).fr F3).fr F3').fr F4) P.args
  unfold FinPesSt
  rcases pes with _ | ⟨b, np⟩
  · exact R4.rawSt
  · intro x g' e
    exact (o_coerceSoftM (goal := (CGoalL.pick (jmp0 nex.th.there) (jmp0 nex.th.there) : CGoalL S))
      (⟨R4, Fr.refl _ _, Keep.refl _ _, softI_empty _, fun x hx => False.elim hx, fun _ hp => Or.inl hp⟩ :
        OSt (CGoalL.pick (jmp0 nex.th.there) (jmp0 nex.th.there) : CGoalL S) g4 g4 softNil softNil) ⟨J4, rfl, Or.inl (Or.inl rfl)⟩ e).rg.rawSt

/-- **`StInv` of the n-ary soft straight** given `SoftDoneSt` only. -/
theorem stInv_finishLFCS2 {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)} {c : Straight Map}
    (h : finishLFCS2 (S := S) env snd tapS nm ord less bake pes = some c)
    (hS : SoftDoneSt (S := S) (Map := Map) env snd tapS nm ord less) :
    ∃ ρ, Compiler.StInv ρ (HoonMapKeys.keys c.blocks) c.blocks :=
  finishLFCS2_stInv h (runLFSt_of_softDone hS)

#check @qs_sureLoopS
#check @qs_coerceLazyS
#check @qs_coerceLazyLS
#check @qm_coerceSoftW
#check @qm_softConsM
#check @o_coerceSoftM
#check @SoftDoneSt
#check @runLFSt_of_softDone
#check @stInv_finishLFCS2
#print axioms runLFSt_of_softDone
#print axioms stInv_finishLFCS2

end Raw
end SkaModel
end Formalization
