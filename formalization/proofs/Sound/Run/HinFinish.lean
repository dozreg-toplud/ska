import proofs.Sound.Run.HinSoft
import proofs.Sound.Run.HinStraight
import proofs.Model.Ska.Member
import proofs.Sound.Compile.FinMono

/-! # Behind the walk: the finish keeps the bracket of the hints

The steps of `finish` of `member` behind `+run`: `+collapse-shape`, `+coerce-lazy`, the load of the baked registers
and `+coerce-soft`.  None of them writes a hint op.  Each has a frame (`fr_foo`, the order of
`proofs/Sound/Run/ArFinish.lean`); `+coerce-soft` hands back the block to enter, and has a value: with no hint open
at the block of the function, no hint is open at the first block (`vl_coerceSoftM`). -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.HK

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {G : GP} {h : List Hin}

/-! ## `+coerce-soft` -/

/-- A value of a product type that is a variable: by its parts. -/
theorem ok1_prodv {α β : Type} [Hk α] [Hk β] (p : α × β) : Hk.ok1 G p ↔ (Hk.ok1 G p.1 ∧ Hk.ok1 G p.2) := Iff.rfl

/-- The ops are the conses of the cells. -/
theorem fr_wholeNeed : Hk.ok1 G (@Comp.wholeNeed Map) := by
  intro ned
  induction ned <;> intro _ <;> unfold Comp.wholeNeed <;> hk_run

theorem fr_coerceSoftW : Hk.ok1 G (@Comp.coerceSoftW Map) := by
  intro np hnp
  induction np with
  | _ =>
    (repeat intro _); unfold Comp.coerceSoftW; (try dsimp only)
    hk_run <;> ((try dsimp +zetaDelta only); hk_run)
    all_goals (simp only [ok1_prodv, hk_simp, true_and] at * <;> first | assumption | exact ⟨by assumption, by assumption⟩)

/-- `+soft-cons` writes no block; its ops are conses. -/
theorem fr_softConsM : Hk.ok1 G (@Comp.softConsM Map) := fun tom _ ned _ axe _ k _ =>
  Fr.of_same fun g a g' e => by
    obtain ⟨hb, hbo⟩ := KeepsB.softConsM tom ned axe k g a g' e
    exact ⟨hb, (KeepsCD.softConsM tom ned axe k g a g' e).2, Nat.le_of_eq hbo.symm, HkT1.t1 _ _,
      softConsM_rs tom ned axe k g a g' e, trivial⟩

theorem fr_softBack : Hk.ok1 G (@Comp.softBack Map _) := by hk_def Comp.softBack

/-- `+soft-back` writes a block that ends the activation. -/
theorem vl_softBack (mine : Rets) (kon : List Pole) (hk : Hk.ok1 G kon) (b : Bell) (rin : Option Ring) (rub : Nat) :
    Val G [] Fresh (Emb G) (softBack mine kon b rin rub : CM Map Nat) (fun o => G o []) := by
  unfold Comp.softBack; hk_run

/-- The tries of `+coerce-soft`, one per noun that the pessimized shape wants whole. -/
def triesM (fail : Nat) (req : List (Nat × Need)) (body : Nat) : CM Map Nat :=
  req.foldlM (fun nxt (r, n) => monoTryCall n nxt r fail) body

theorem fr_triesM : Hk.ok1 G (@triesM Map _) := fun fail _ _ _ _ _ =>
  Fr.foldlM trivial (fun a x _ => fr_monoTryCall x.2 trivial a trivial x.1 trivial fail trivial)

theorem vl_triesM (fail : Nat) (hf : G fail h) (req : List (Nat × Need)) (body : Nat) (hb : G body h) :
    Val G h Fresh (Emb G) (triesM fail req body : CM Map Nat) (fun o => G o h) :=
  Val.foldlM (Q := fun o => G o h) trivial hb
    (fun a x _ => fr_monoTryCall x.2 trivial a trivial x.1 trivial fail trivial)
    (fun a x _ ha => vl_monoTryCall x.2 a x.1 fail ha hf)

/-- The text of `coerceSoftM` with its fold under a name. -/
def coerceSoftT (mine : Rets) (b : Bell) (rin : Option Ring) (np : NeedOrd) (ned : Need) (o : Nat) :
    CM Map (Need × Nat) := do
  let (nd, req, kon) ← coerceSoftW np ned [] []
  let g ← get
  let body ← (if kon = [] ∨ g.drop = true then pure o else emit ⟨[], kon, Termin.hop (jmp0 o)⟩ : CM Map Nat)
  if req = [] ∨ g.drop = true then pure (nd, body) else do
  let (_, kon', rub) ← softConsM [] nd 1 b.less
  let fail ← softBack mine kon' b rin rub
  let first ← triesM fail req body
  pure (nd, first)

theorem coerceSoftM_text (mine : Rets) (b : Bell) (rin : Option Ring) (np : NeedOrd) (ned : Need) (o : Nat) :
    (coerceSoftM mine b rin np ned o : CM Map (Need × Nat)) = coerceSoftT mine b rin np ned o := rfl

theorem fr_coerceSoftT : Hk.ok1 G (@coerceSoftT Map _) := by hk_def coerceSoftT

/-- **`+coerce-soft` keeps the bracket**: no hint is open at the first block, when none is at the block of the
function. -/
theorem vl_coerceSoftT (mine : Rets) (b : Bell) (rin : Option Ring) (np : NeedOrd) (ned : Need) (o : Nat)
    (ho : G o []) :
    Val G [] Fresh (Emb G) (coerceSoftT mine b rin np ned o : CM Map (Need × Nat)) (fun p => G p.2 []) := by
  unfold coerceSoftT; hk_run

/-! ## `+coerce-lazy` -/

/-- `+soft-sane` reads `sofp.gen`. -/
theorem fr_softSane : Hk.ok1 G (@Comp.softSane S _ Map _) := fun l _ sur _ => Fr.of_g fun s a s' e => by
  unfold softSane at e
  obtain ⟨p, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨b, -, e⟩ := Option.map_eq_some_iff.1 e
  cases e; exact ⟨rfl, trivial⟩

theorem fr_sureNoneS : Hk.ok1 G (@Comp.sureNoneS Map _) := by hk_def Comp.sureNoneS

theorem fr_sureLoopS : Hk.ok1 G (@Comp.sureLoopS Map _) := by
  intro o ho blk hblk sof hsof up hup x hx ned hned
  induction ned generalizing up x with
  | _ => (repeat intro _); unfold Comp.sureLoopS; (try dsimp only); hk_run

/-- `+lax-open` on one path: the ops in front are those of `laxPartsOps`. -/
theorem laxOpenPath_quiet (n t : Need) (axe : Nat) (lop : List Pole) (hl : Hk.ok1 G lop) :
    Hk.ok1 G (laxOpenPath n t axe lop).2 := by
  fun_induction laxOpenPath n t axe lop <;>
    first
    | exact hl
    | (rename_i ih; exact ih hl)
    | (rename_i ih; exact ih ((ok1_append _ _).2 ⟨of_eq_true (ok1_laxPartsOps _ _), hl⟩))

/-- `+lax-open`: the ops are those of `laxPartsOps`. -/
theorem laxOpen_quiet (ned tgt : Need) (lok : List Nat) : Hk.ok1 G (laxOpen ned tgt lok).2 := by
  unfold laxOpen
  have key : ∀ (l : List Nat) (acc : Need × List Pole), Hk.ok1 G acc.2 →
      Hk.ok1 G (l.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).2 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x l ih => intro acc h; exact ih _ (laxOpenPath_quiet _ _ _ _ h)
  exact key _ _ (fun _ h => nomatch h)

/-- The form the walk meets: `laxOpen` matched against a pair. -/
theorem laxOpen_eq {ned tgt : Need} {lok : List Nat} {t : Need} {lop : List Pole}
    (e : laxOpen ned tgt lok = (t, lop)) : Hk.ok1 G lop := by
  have h := laxOpen_quiet (G := G) ned tgt lok
  rw [e] at h; exact h

theorem fr_wholePre : Hk.ok1 G (@Comp.wholePre Map) := by
  intro ned
  induction ned with
  | pair p q ihp ihq =>
    intro _ tar _ kon hkon
    cases tar <;> unfold Comp.wholePre <;> dsimp only <;> hk_run
    all_goals (simp only [ok1_prodv, hk_simp, true_and] at * <;>
      first | assumption | exact ⟨by assumption, by assumption⟩)
  | _ => (repeat intro _); unfold Comp.wholePre; hk_run

theorem fr_coerceKon : Hk.ok1 G (@Comp.coerceKon Map _) := by hk_def Comp.coerceKon

theorem fr_coerceLazyS : Hk.ok1 G (@Comp.coerceLazyS S _ Map _) := by
  hk_def Comp.coerceLazyS
  all_goals exact laxOpen_eq (by assumption)

theorem fr_konAdd : Hk.ok1 G (@Comp.konAdd Map _) := by hk_def Comp.konAdd

theorem fr_coerceEntS : Hk.ok1 G (@Comp.coerceEntS S _ Map _) := by hk_def Comp.coerceEntS

theorem fr_coerceLazyLS : Hk.ok1 G (@Comp.coerceLazyLS S _ Map _) := by hk_def Comp.coerceLazyLS

/-! ## `finish` of `member` -/

/-- `+collapse-shape`: a raw step, the registers by `needOrdAllocRegs`. -/
theorem fr_collapseShapeS (nex : NextL S) (less : Lore) (fre : Cape) :
    Fr G Fresh (Emb G) (collapseShapeS nex less fre : CM Map (Need × Lazy S × Nat)) := ⟨fun g a g' e => by
  unfold collapseShapeS at e
  split at e
  · exact nomatch e
  · obtain ⟨ord, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨nedF, g1⟩, h, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    have k := (fr_needOrdAllocRegs (G := G) ord trivial).keep g _ _ h
    exact ⟨HkT1.t1 _ _, k.2.1, k.2.2⟩⟩

variable {mine : Formalization.SkaModel.Rets}

/-- **`+soft-done` keeps the bracket**, from a state of the invariant of the open calls. -/
theorem softDone_emb {need : Bell → Option NeedOrd} {s3 : GenSf TM} {g3 : Comp.Gen TM}
    (hA : AllOK mine need ⟨s3.g, s3.soft, HoonMap.empty⟩) (hfr : Fresh s3.g)
    (hs : softDone (softEmit mine) TreapMap.tap s3 = some g3) :
    Fresh g3 ∧ ∀ G : GP, Emb G g3 → Emb G s3.g := by
  unfold Comp.softDone at hs
  rw [ite_eq_right (by rw [hfr.1]; exact Bool.false_ne_true)] at hs
  obtain ⟨⟨u, gF⟩, hF, e⟩ := Option.map_eq_some_iff.1 hs
  cases e
  exact softDoneL_emb (TreapMap.tap s3.soft) ⟨s3.g, s3.soft, HoonMap.empty⟩ hA (fun x => HoonMap.get_empty x)
    (by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (TreapMap.tap_pairwise s3.soft).imp fun h => h.1)
    (fun x e => (TreapMap.mem_tap s3.soft x e).symm) hfr gF hF

/-- The state that a compile starts from holds no block. -/
theorem fresh_gen0 : Fresh (gen0 : Comp.Gen TM) := ⟨rfl, fun o _ => HoonMap.get_empty o⟩

/-- **The finish of a compile by arguments, up to the load of the baked registers, keeps the bracket**: the labels
from `bo-gen` up are free behind it, and in the sense of any `G` tied to the state behind it no hint is open at the
block of the function. -/
theorem member_emb {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {nex : NextL LS} {s1 s3 : GenSf TM}
    {lore : Lore} {fre cape : Cape} {nedF : Need} {laz : Lazy LS} {o : Nat} {g2 g3 g4 : Comp.Gen TM}
    {ops : List Pole} {need : Bell → Option NeedOrd}
    (hw : runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (hcol : collapseShapeS nex lore fre s1.g = some ((nedF, laz, o), g2))
    (h3 : coerceLazyLS nedF cape o laz { s1 with g := g2 } = some ((), s3))
    (hA : AllOK mine need ⟨s3.g, s3.soft, HoonMap.empty⟩)
    (hs : softDone (softEmit mine) TreapMap.tap s3 = some g3)
    (h4 : addOps o ops g3 = some ((), g4)) (hops : ∀ p ∈ ops, hq p = true) :
    Fresh g4 ∧ ∀ G : GP, Emb G g4 → G nex.th.there [] := by
  have hw' : runLCS2 env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := hw
  have F1 := fun G : GP => (fr_runLCS2 (G := G) env (HkT1.t1 _ _) snd (HkT1.t1 _ _) nm (HkT1.t1 _ _) CGoalL.done
    (HkT1.t1 _ _) [] (HkT1.t1 _ _)).keep _ _ _ hw'
  have F2 := fun G : GP => (fr_collapseShapeS (G := G) nex lore fre).keep _ _ _ hcol
  have F3 := fun G : GP => (fr_coerceLazyLS (G := G) nedF (HkT1.t1 _ _) cape (HkT1.t1 _ _) o (HkT1.t1 _ _) laz
    (HkT1.t1 _ _)).keep _ _ _ h3
  have F5 := fun G : GP => (fr_addOps (G := G) o (HkT1.t1 _ _) ops hops).keep _ _ _ h4
  have W1 : Fresh s1.g := (F1 (fun _ _ => True)).2.1 fresh_gen0
  have W2 : Fresh g2 := (F2 (fun _ _ => True)).2.1 W1
  have W3 : Fresh s3.g := (F3 (fun _ _ => True)).2.1 W2
  obtain ⟨W4, B4⟩ := softDone_emb hA W3 hs
  refine ⟨(F5 (fun _ _ => True)).2.1 W4, fun G hi => ?_⟩
  have I4 := (F5 G).2.2 W4 hi
  have I3 := B4 G I4
  have I2 := (F3 G).2.2 W2 I3
  have I1 := (F2 G).2.2 W1 I2
  exact (vl_runLCS2 (G := G) env snd nm [] CGoalL.done [] rfl).keep _ _ _ hw' fresh_gen0 I1

/-- **`+coerce-soft` keeps the bracket**, on states: the first block is safe with no hint open. -/
theorem coerceSoftM_safe {g4 g5 : Comp.Gen TM} {b : Bell} {rin : Option Ring} {np : NeedOrd} {ned nd : Need}
    {o first : Nat} (hfr : Fresh g4) (e : coerceSoftM mine b rin np ned o g4 = some ((nd, first), g5))
    (ho : ∀ G : GP, Emb G g4 → G o []) : SkaModel.Safe g5.blocks first [] := by
  rw [coerceSoftM_text] at e
  have I5 := emb_safe g5
  have I4 := ((fr_coerceSoftT (G := SkaModel.Safe g5.blocks) mine (HkT1.t1 _ _) b (HkT1.t1 _ _) rin (HkT1.t1 _ _) np
    (HkT1.t1 _ _) ned (HkT1.t1 _ _) o (HkT1.t1 _ _)).keep g4 _ g5 e).2.2 hfr I5
  exact (vl_coerceSoftT mine b rin np ned o (ho _ I4)).keep g4 _ g5 e hfr I5

/-- **The walk and `+kerf` of a compile by subject keep the bracket**: the block of `+kerf` is safe with no hint
open. -/
theorem unary_safe {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {nex : NextL LS} {s1 s2 : GenSf TM}
    {o sub : Nat} (e1 : runModel true env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (e2 : kerfS nex s1 = some ((o, sub), s2)) : SkaModel.Safe s2.g.blocks o [] := by
  have e1' : liftS (runLCHR env snd true nm CGoalL.done []) (GenSf.ofGen gen0) = some (nex, s1) := e1
  have F1 := fun G : GP => (fr_liftS (fr_runLCHR (G := G) env (HkT1.t1 _ _) snd (HkT1.t1 _ _) true (HkT1.t1 _ _) nm
    (HkT1.t1 _ _) CGoalL.done (HkT1.t1 _ _) [] (HkT1.t1 _ _))).keep _ _ _ e1'
  have F2 := fun G : GP => (fr_kerfS (G := G) nex (HkT1.t1 _ _)).keep _ _ _ e2
  have W1 : Fresh s1.g := (F1 (fun _ _ => True)).2.1 fresh_gen0
  have I2 := emb_safe s2.g
  have I1 := (F2 _).2.2 W1 I2
  have V1 := (vl_liftS (vl_runLCHR (G := SkaModel.Safe s2.g.blocks) env snd true nm CGoalL.done [] rfl)).keep
    _ _ _ e1' fresh_gen0 I1
  exact (vl_kerfS nex V1).keep _ _ _ e2 W1 I2

end Formalization.SkaModel.HK
