import lemmas.Ska.CompGenKerf
import lemmas.Ska.CompCollapsePre

/-!
# Phase S of a `%6` at a goal whose entries ask nothing (track B27)

`sixNextLC`'s fourth step: `+leap` finds nothing and the goal without its sure part is
`+none-equivalent`, so the `%6` runs phase S (`sixNextSimpleC`), which reads only the goal's sure part.
The run is then the run at `ofSure L.sure`, an entry-free goal, where `closed0_n6_ent` gives the class.
**`RunOKGen.noneEnt`** lifts a run at `ofSure L.sure` to `L` when every entry of `L` asks nothing
(`+none-equivalent`) and the run keeps the entries' blocks: the fronts are no ops in front of each
entry's block (a fill of needs that ask nothing runs nothing and fits every noun), the goal's registers
are its sure part's.  **`nextG7_sixNone`**: the `%6` in `NextG7` at the goals of `SimpleStep`.  The
parked head's phase S (B26: 16,512 of its 49,536 runs per env; `Glue.ParkSix`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- A need that asks nothing fits every noun and every register map holds it. -/
theorem noneEq_fitsHolds {l : Lazy S} (h : noneEquivalentL l = true) (v : Noun) :
    FitsS l.sure v ∧ ∀ R : Map (Option Noun), HoldsS l.sure R v := by
  obtain ⟨hs, hl⟩ := noneEq_sure h
  exact ⟨⟨by rw [hs]; trivial, looks_one hl _⟩, fun _ => ⟨by rw [hs]; trivial, looks_one hl _⟩⟩


/-- **A run at `ofSure L.sure` is a run at `L` whose entries ask nothing** (and whose blocks are old):
no ops in front of each entry's block (`FrontBlk` with `[]`: the run keeps every old block), the fill of
the entries' needs at a label is the input fill (it asks nothing, fits every noun; the registers it
must keep beyond the input's are the witness's, fresh, and the goal's sure ones, old), and the goal's
registers are its sure part's (`GoalReg`). -/
theorem RunOKGen.noneEnt {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {L : Lazy S} {th : Jmp} {Q : Wit}
    {x : Bool} {g0 g1 : Gen Map} {nex : NextL S}
    (R : RunOKGen lib N P f (ofSure L.sure) th Q x g0 g1 nex)
    (hn : ∀ e ∈ entries L, noneEquivalentL e.2 = true) (hlab : ∀ e ∈ entries L, e.1 < g0.bo)
    (hsr : ∀ r, NMem L.sure.ned r → r < g0.re) :
    RunOKGen lib N P f L th Q x g0 g1 nex := by
  have e0 : entries (ofSure L.sure : Lazy S) = [] := entries_ofSure _
  have nE : ∀ y, y ∉ (entries (ofSure L.sure : Lazy S)).map Prod.fst := fun y h => by rw [e0] at h; cases h
  have hgr : GoalReg L = GoalReg (ofSure L.sure : Lazy S) := by
    funext r
    apply propext
    constructor
    · rintro (h | ⟨e, he, h⟩)
      · exact Or.inl h
      · rw [(noneEq_sure (hn e he)).1] at h; exact h.elim
    · rintro (h | ⟨e, he, -⟩)
      · exact Or.inl h
      · rw [e0] at he; cases he
  have Fr : FrameG (Map := Map) L th Q g0 g1 nex :=
    ⟨R.re, R.bo, R.drop, fun o ho _ => R.keep o ho (nE o),
      ⟨fun k b hk hb => let ⟨b', h1, h2, h3⟩ := R.grow.keep k b hk hb
        ⟨b', h1, h2, h3.imp_right fun h => absurd h.1 (nE k)⟩, R.grow.new⟩, R.cfr, R.lo, R.hi,
      R.ent, R.regs, R.dist,
      fun e he => ⟨(R.eregs e he).1, fun r hr => ((R.eregs e he).2 r hr).imp_left fun ⟨e0', h0, _⟩ =>
        absurd h0 (by rw [e0]; simp)⟩,
      fun e he => ⟨(R.labs e he).1.imp_left fun h => absurd h (nE e.1), (R.labs e he).2⟩,
      R.labDisj, R.dreg, R.ncond, R.econd,
      fun e he => Or.inl ⟨[], fun B fin h0 => by rw [R.keep e.1 (hlab e he) (nE e.1)]; exact h0⟩⟩
  refine { toFrameG := Fr, nec := R.nec, front := ?_, sem := ?_, semB := ?_ }
  · intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    have hnl : e.1 ∉ (entries nex.laz).map Prod.fst := fun h => by
      obtain ⟨e', he', h1⟩ := List.mem_map.mp h
      have := ((R.labs e' he').1.resolve_left (nE e'.1)).1
      have := hlab e he
      omega
    refine Or.inl ⟨[], fun B fin h0 => by rw [R.keep e.1 (hlab e he) (nE e.1)]; exact h0, fun cf hcf => ?_⟩
    rw [suresAt_nil hnl]
    intro lib' σ O c gul st t ned A s0 s v d w hned hQ hF Rg hR
    have nf : ∀ u ∈ suresAt L e.1, FitsS u v ∧ ∀ R' : Map (Option Noun), HoldsS u R' v := fun u hu => by
      obtain ⟨e', he', -, rfl⟩ := mem_suresAt hu
      exact noneEq_fitsHolds (hn e' he') v
    simp only [List.map_nil, List.append_nil]
    refine ⟨fun _ => ?_, fun ⟨u, hu, h⟩ => absurd (nf u hu).1 h⟩
    obtain ⟨R', hrun, -, hk⟩ := (hF Rg hR.1.1).1 (fun _ h => by cases h)
    refine ⟨R', hrun, fun u hu => (nf u hu).2 R', fun y hy _ => hk y ?_ (fun _ h => by cases h)⟩
    rcases hy with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (R.dreg s v d w y hQ h).2
    · unfold gsE at h
      cases x with
      | false => exact h.elim
      | true => exact Or.inr (Nat.lt_of_lt_of_le (hsr y h) R.re)
    · exact Or.inr (Nat.lt_of_lt_of_le h R.re)
  · intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned
    exact R.sem cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag (hgr ▸ hned)
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned
    exact R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag (hgr ▸ hned)

/-- **A goal is in `PremG` with its sure part only.** -/
theorem PremG.toSure {L : Lazy S} {th : Jmp} {g : Gen Map} (G : PremG (Map := Map) L th g) :
    PremG (Map := Map) (ofSure L.sure) th g := by
  have e : th = jmp0 th.there := by
    obtain ⟨args, there⟩ := th
    have h : args = [] := G.ta
    subst h; rfl
  rw [e]
  exact premG_ofSure G.bo G.goal.jmp.1 G.goal.jmp.2 G.goal.dist (fun r h => ⟨G.goal.sregs r h, G.nc r h⟩) G.cl
    G.drop G.up G.clr G.cb

/-- **The first step of `sixNextLC` at `L` is phase S**: `+leap` finds nothing and the goal's forks
and bonds ask nothing. -/
def SimpleStep (L : Lazy S) (a b : Nomm) : Prop :=
  leap L a b = some Option.none ∧ noneEquivalentL (mk Sure.bunt L.fork L.bond) = true

/-- **The first step of `sixNextLC` at `L` is `+fork`** (phase F, `sixNextForkC`; track B28): `+leap`
finds nothing, the goal's forks and bonds ask something, and none of `+kerf`'s tests holds (`KerfStep`
with its last clause false).  At a goal whose `+leap` finds nothing, exactly one of `KerfStep`,
`SimpleStep`, `ForkStep` holds. -/
def ForkStep (L : Lazy S) (a b : Nomm) : Prop :=
  leap L a b = some Option.none ∧ noneEquivalentL (mk Sure.bunt L.fork L.bond) = false ∧
    ((whole a && whole b) || thisOnly L || lazyBig (softLess noSoft L) || softFork noSoft (fun _ => false) L) = false

/-- **A `%6` whose first step is phase S** (`NextG7` at `SimpleStep`, any goal): the run is the run at
`ofSure L.sure` (phase S reads only the sure part), which `closed0_n6_ent` puts in the class
(a test in the class at `%pick`, pure or hinted (track B29), the branches in `NextGC0`); `RunOKGen.noneEnt` lifts it to `L`.
No goal entry re-pointed (`ca_not_repoint`). -/
theorem nextG7_sixNone (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fc fa fb : Noun}
    {c a b : Nomm} (M : MinkC6 lib P f fc fa fb) (Hc : DoneGS S Map lib N env P fc c true)
    (Ha : NextGC0 (S := S) (Map := Map) lib N env P fa a) (Hb : NextGC0 (S := S) (Map := Map) lib N env P fb b) :
    NextG7 (S := S) (Map := Map) (fun L => SimpleStep L a b) lib N env P f (Nomm.n6 c a b) := by
  intro sup region g0 g1 L th nex G hE hT hr
  obtain ⟨hl, hne⟩ := hE
  have hr' : runLC env sup (Nomm.n6 c a b) (CGoalL.next (ofSure L.sure) th) region g0 = some (nex, g1) := by
    rw [runLC_six_nextE env sup c a b (entries_ofSure _) th region]
    simp only [runLC, runLCG, runLCX, sixNextLC, hl, hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
    exact hr
  obtain ⟨Q, R, GR, Res, T, E⟩ := closed0_n6_ent lib N env M Hc Ha Hb G.toSure (entries_ofSure _) hr'
  have hn : ∀ e ∈ entries L, noneEquivalentL e.2 = true := by
    obtain ⟨s, fk, bd⟩ := L
    exact noneEq_entries (mk Sure.bunt fk bd) hne
  refine ⟨Q, R.noneEnt hn (fun e he => (G.goal.lab e he).2.1) G.goal.sregs, GR.toFrom, ca_not_repoint G.goal G.up GR,
    ⟨Res.lu, Res.cl, Res.ecl, Res.sa, fun e he y hy => ?_⟩, T, E⟩
  rcases Res.eat e he y hy with ⟨e0, h0, _⟩ | h | h
  · rw [entries_ofSure] at h0; cases h0
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

#check @noneEq_fitsHolds
#check @RunOKGen.noneEnt
#check @PremG.toSure
#check @SimpleStep
#check @ForkStep
#check @nextG7_sixNone

end Comp
end SkaModel
end Formalization
