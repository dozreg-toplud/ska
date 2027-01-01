import proofs.Sound.Run.HinDefs

/-! # Every definition under the walks: its value

The second statement.  A definition that hands back a jump (in a `$next`) has the statement that the type gives,
`Hk.ok2 G h foo`: with the targets of its arguments safe at the stack `h`, the target it hands back is safe at `h`.
A definition that hands back a label as a number has its statement written out, with the label named.  A definition
that hands back no label has no lemma here (`Val.triv`).  The frames of `proofs/Sound/Run/HinDefs.lean` are used
at every bind: the frame of what follows a step carries the tie to `G` back to the state behind the step.

A block that ends the activation (`%don`, `%dox`, a tail jump) is safe at the empty stack only; the goal `%done`
says that the stack is empty (`ok2_goal_done`), so the definitions that write such a block take the goal, or the
fact, as a hypothesis. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.HK

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {G : GP} {h : List Hin}

theorem vl_bombL : Hk.ok2 G h (@Comp.bombL S _ Map _) := by hk_def Comp.bombL

theorem vl_simpleNextL : Hk.ok2 G h (@Comp.simpleNextL S _ Map _) := by hk_def Comp.simpleNextL

theorem vl_kerf (nex : NextL S) (hn : Hk.ok2 G h nex) :
    Val G h Fresh (Emb G) (kerf nex : CM Map (Nat × Nat)) (fun p => G p.1 h) := by
  unfold Comp.kerf; hk_run

theorem vl_callBlockL (b : Bell) (key : Option Noun) (subV : List Nat) (goal : CGoalL S)
    (hg : Hk.ok2 G h goal) :
    Val G h Fresh (Emb G) (callBlockL b key subV goal : CM Map Nat) (fun o => G o h) := by
  unfold Comp.callBlockL; hk_run

theorem vl_copyL : Hk.ok2 G h (@Comp.copyL S _ Map _) := by hk_def Comp.copyL

theorem vl_pastL : Hk.ok2 G h (@Comp.pastL S _ Map _) := by hk_def Comp.pastL

theorem vl_callPathL : Hk.ok2 G h (@Comp.callPathL S _ Map _) := by hk_def Comp.callPathL

/-- The target that a call of a pure function drops to is the target of the goal. -/
theorem drop_ok {env : CallEnv} {b : Bell} {goal : CGoalL S} {th : Jmp}
    (e : (match goal with
      | CGoalL.next laz th => if (env.pure b && noneEquivalentL laz) = true then some th else Option.none
      | _ => Option.none) = some th) (hg : Hk.ok2 G h goal) : G th.there h := by
  cases goal with
  | next laz t =>
    dsimp only at e
    split at e
    · cases e; exact hg
    · exact nomatch e
  | pick z o => exact nomatch e
  | done => exact nomatch e

theorem vl_callL : Hk.ok2 G h (@Comp.callL S _ Map _) := by
  hk_def Comp.callL
  all_goals exact drop_ok (by assumption) (by assumption)

theorem vl_softBond : Hk.ok2 G h (@Comp.softBond S _ Map _) := by hk_def Comp.softBond

theorem vl_kerfS (nex : NextL S) (hn : Hk.ok2 G h nex) :
    Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (kerfS nex : CMS Map (Nat × Nat))
      (fun p => G p.1 h) := by
  unfold Comp.kerfS; hk_run

theorem vl_copyLS : Hk.ok2 G h (@Comp.copyLS S _ Map _) := by hk_def Comp.copyLS

/-- `+done-next` writes the block that returns: the stack is empty there. -/
theorem vl_doneNext (r : Rets) (hh : h = []) :
    Val G h Fresh (Emb G) (doneNext r : CM Map (NextL S)) (Hk.ok2 G h) := by
  cases r <;> simp only [doneNext] <;> hk_run

theorem vl_simpleNextM (mine : Rets) (goal : CGoalL S) (hg : Hk.ok2 G h goal) :
    Val G h Fresh (Emb G) (simpleNextM mine goal : CM Map (NextL S)) (Hk.ok2 G h) := by
  unfold Comp.simpleNextM; hk_run

theorem vl_keyBlockS (env : CallEnv) (sof : Bool) (b : Bell) (k : Noun) (subNed : Need) (goal : CGoalL S)
    (hg : Hk.ok2 G h goal) :
    Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g)
      (keyBlockS env sof b k subNed goal : CMS Map Nat) (fun o => G o h) := by
  unfold Comp.keyBlockS; hk_run

theorem vl_collapseHead (nedSure : Need) (there : Nat) (ht : G there h) :
    Val G h Fresh (Emb G) (collapseHead nedSure there : CM Map (Nat × Nat)) (fun p => G p.2 h) := by
  unfold Comp.collapseHead; hk_run

theorem vl_collapseLazyAtomL (nex : NextL S) (hn : Hk.ok2 G h nex) :
    Val G h Fresh (Emb G) (collapseLazyAtomL nex : CM Map (Option (Nat × Nat)))
      (fun a => match a with | some p => G p.2 h | Option.none => True) := by
  unfold Comp.collapseLazyAtomL; hk_run

theorem vl_collapseLazyAtomLS (nex : NextL S) (hn : Hk.ok2 G h nex) :
    Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g)
      (collapseLazyAtomLS nex : CMS Map (Option (Nat × Nat)))
      (fun a => match a with | some p => G p.2 h | Option.none => True) := by
  unfold Comp.collapseLazyAtomLS; hk_run

/-- `+done-blocks` writes two blocks that return: the stack is empty there. -/
theorem vl_doneBlocks (hh : h = []) :
    Val G h Fresh (Emb G) (doneBlocks : CM Map (Nat × Nat)) (fun p => G p.1 h ∧ G p.2 h) := by
  unfold Comp.doneBlocks; hk_run

theorem vl_forl (r o : Nat) (ho : G o h) :
    Val G h Fresh (Emb G) (forl r o : CM Map (Nat × Nat)) (fun p => G p.1 h ∧ G p.2 h) := by
  unfold Comp.forl; hk_run

theorem vl_intoL (nex : NextL S) (axe : Nat) (hn : Hk.ok2 G h nex) :
    Val G h Fresh (Emb G) (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) (fun p => G p.2.2 h) := by
  unfold Comp.intoL; hk_run

theorem vl_intoLS (nex : NextL S) (axe : Nat) (hn : Hk.ok2 G h nex) :
    Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g)
      (intoLS nex axe : CMS Map (Lazy S × Lazy S × Nat)) (fun p => G p.2.2 h) := by
  unfold Comp.intoLS; hk_run

theorem vl_lazyBound : Hk.ok2 G h (@Comp.lazyBound S _ Map _) := by hk_def Comp.lazyBound

theorem vl_lerf : Hk.ok2 G h (@Comp.lerf S _ Map _) := by hk_def Comp.lerf

theorem vl_lerfS : Hk.ok2 G h (@Comp.lerfS S _ Map _) := by hk_def Comp.lerfS

theorem vl_medeL (th : Jmp) (som : Noun) (laz : Lazy S) (ht : G th.there h) :
    Val G h Fresh (Emb G) (medeL th som laz : CM Map Nat) (fun o => G o h) := by
  unfold Comp.medeL; hk_run

theorem vl_medeLS (th : Jmp) (som : Noun) (laz : Lazy S) (ht : G th.there h) :
    Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (medeLS th som laz : CMS Map Nat)
      (fun o => G o h) := by
  unfold Comp.medeLS; hk_run

theorem vl_pastIfL : Hk.ok2 G h (@Comp.pastIfL S _ Map _) := by hk_def Comp.pastIfL

theorem vl_sect [HoonMapKeys Map] (nex0 nex1 : NextL S) (o0end o1end : Nat) (rb : List Nat)
    (condBefore condBetween : Map (Nat × List Nat)) (h0 : Hk.ok2 G h nex0) (h1 : Hk.ok2 G h nex1) :
    Val G h Fresh (Emb G) (sect nex0 nex1 o0end o1end rb condBefore condBetween : CM Map (Lazy S × Nat × Nat))
      (fun p => G p.2.1 h ∧ G p.2.2 h) := by
  unfold Comp.sect; hk_run

/-- The fork of `%6`: the two labels of the fork are safe where its target is. -/
theorem vl_sixNextSimpleC [HoonMapKeys Map] : Hk.ok2 G h (@Comp.sixNextSimpleC S _ Map _ _) := by
  intro rp hrp1 hrp2 rq hrq1 hrq2 rr hrr1 hrr2 laz _ _ th _ hth region _ _
  unfold Comp.sixNextSimpleC
  refine vl_fork _ _ hth ?_ ?_
  · intro o0 o1 x; hk_run
  · intro o0 o1 x ho0 ho1; hk_run

theorem vl_sixNextLC [HoonMapKeys Map] : Hk.ok2 G h (@Comp.sixNextLC S _ Map _ _) := by hk_def Comp.sixNextLC

theorem vl_splitL (nex : NextL S) (hn : Hk.ok2 G h nex) :
    Val G h Fresh (Emb G) (splitL nex : CM Map (Lazy S × Lazy S × Nat)) (fun p => G p.2.2 h) := by
  unfold Comp.splitL; hk_run

theorem vl_splitLS (nex : NextL S) (hn : Hk.ok2 G h nex) :
    Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g)
      (splitLS nex : CMS Map (Lazy S × Lazy S × Nat)) (fun p => G p.2.2 h) := by
  unfold Comp.splitLS; hk_run

theorem vl_sixNextSimpleCS [HoonMapKeys Map] : Hk.ok2 G h (@Comp.sixNextSimpleCS S _ Map _ _) := by
  intro rp hrp1 hrp2 rq hrq1 hrq2 rr hrr1 hrr2 laz _ _ th _ hth region _ _
  unfold Comp.sixNextSimpleCS
  refine vlS_fork _ _ hth ?_ ?_
  · intro o0 o1 x; hk_run
  · intro o0 o1 x ho0 ho1; hk_run

theorem vl_sixNextLCS [HoonMapKeys Map] : Hk.ok2 G h (@Comp.sixNextLCS S _ Map _ _) := by hk_def Comp.sixNextLCS

theorem vl_spread : ∀ (ret : Rets) (nex : NextL S), Hk.ok2 G h nex →
    Val G h Fresh (Emb G) (spread nex ret : CM Map (List Nat × Nat)) (fun p => G p.2 h) := by
  intro ret
  induction ret with
  | one => intro nex hn; simp only [spread]; hk_run
  | pair p q ihp ihq => intro nex hn; simp only [spread]; hk_run

theorem vl_spreadS : ∀ (ret : Rets) (nex : NextL S), Hk.ok2 G h nex →
    Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g)
      (spreadS nex ret : CMS Map (List Nat × Nat)) (fun p => G p.2 h) := by
  intro ret
  induction ret with
  | one => intro nex hn; simp only [spreadS]; hk_run
  | pair p q ihp ihq => intro nex hn; simp only [spreadS]; hk_run

theorem vl_recvBlock (mine ret : Rets) (op : Nat → Pole) (goal : CGoalL S) (hop : ∀ r, hq (op r) = true)
    (hg : Hk.ok2 G h goal) :
    Val G h Fresh (Emb G) (recvBlock mine ret op goal : CM Map (Nat × List Nat × Nat)) (fun p => G p.1 h) := by
  unfold Comp.recvBlock; hk_run

theorem vl_recvBlockS (mine ret : Rets) (op : Nat → Pole) (goal : CGoalL S) (hop : ∀ r, hq (op r) = true)
    (hg : Hk.ok2 G h goal) :
    Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g)
      (recvBlockS mine ret op goal : CMS Map (Nat × List Nat × Nat)) (fun p => G p.1 h) := by
  unfold Comp.recvBlockS; hk_run

theorem vl_callLS : Hk.ok2 G h (@Comp.callLS S _ Map _) := by
  hk_def Comp.callLS
  all_goals exact drop_ok (by assumption) (by assumption)

/-! ## `mono` `&` -/

theorem vl_callLR : Hk.ok2 G h (@Comp.callLR S _ Map _) := by
  hk_def Comp.callLR
  all_goals exact drop_ok (by assumption) (by assumption)

theorem vl_monoTryLoop (fail : Nat) (hf : G fail h) : ∀ (ned : Need) (r o : Nat), G o h →
    Val G h Fresh (Emb G) (monoTryLoop fail ned r o : CM Map Nat) (fun x => G x h) := by
  intro ned
  induction ned with
  | none => intro r o ho; simp only [monoTryLoop]; hk_run
  | this rn => intro r o ho; simp only [monoTryLoop]; hk_run
  | pair a t iha iht => intro r o ho; simp only [monoTryLoop]; hk_run
  | both rn a t iha iht => intro r o ho; simp only [monoTryLoop]; hk_run
  | lax g r' a t iha iht => intro r o ho; simp only [monoTryLoop]; hk_run

theorem vl_monoTryCall (ned : Need) (opt sub pes : Nat) (ho : G opt h) (hp : G pes h) :
    Val G h Fresh (Emb G) (monoTryCall ned opt sub pes : CM Map Nat) (fun x => G x h) := by
  unfold Comp.monoTryCall
  exact vl_monoTryLoop pes hp ned sub opt ho

theorem vl_monoBlocksR (b : Bell) (rin : Option Ring) (key : Option Noun) (subNed : Need) (goal : CGoalL S)
    (ret : Rets) (hg : Hk.ok2 G h goal) :
    Val G h Fresh (Emb G) (monoBlocksR b rin key subNed goal ret : CM Map (Nat × Nat)) (fun p => G p.2 h) := by
  unfold Comp.monoBlocksR; hk_run

theorem vl_callDMR : Hk.ok2 G h (@Comp.callDMR S _ Map _) := by
  hk_def Comp.callDMR
  all_goals exact drop_ok (by assumption) (by assumption)

theorem vl_callLMR : Hk.ok2 G h (@Comp.callLMR S _ Map _) := by hk_def Comp.callLMR

end Formalization.SkaModel.HK
