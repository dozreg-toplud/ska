import lemmas.RunS.RunViewOfEnd
import lemmas.RunS.RunViewOfOnce

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (ARG-ND): the clause of the walk that gives `GInv.down` at every block (track V, run two, 2026-12-23)

`GInv.down` speaks of every block of the view, reached from block 0 or not, and it has to: its one consumer
(`gInv_map`, `lemmas/Total/PreOpt.lean`) hands it to the optimizer's `Opt.DownPar` over every block of the straight,
and the straight keeps the blocks that nothing jumps to (`toStraight`).  At the blocks that block 0 reaches `down`
follows from (LIVE-END) and (ONCE-ALL) (`Scope.downReach`, `RunViewOfEnd.lean`); at the others it does not (the
hand-built graph in the head of that file), and 1,112 of 5,701 end states of the short run have such a block whose
jump passes an argument.  The clause for all blocks, ruled by the coordinator 2026-12-23 in place of (SEP):

* **(ARG-ND)** `ArgND G`: no jump of a block passes a register that the view defines at or below the jump's
  target (a parameter, the destination of an op, a fill of an entry of the need, a fill of a request).
* **(ARG-NS)** `ArgNS G t sure`, its half for a need in flight: a jump whose target reaches `t` (the target of the
  jump of the need) passes no register of `sure` (the sure registers of the need, which the view of the END state
  fills at block 0 and which a later `+fork-need` makes parameters of a join in front of `t`).
* **(SRC-ND)** `SrcND nex s`, the twin for the field `psrc`: the source of a recorded request of an open soft call,
  read through the proxies, is defined by nothing at or below the block of the bond (the target of the head block).

## Rows (executed 2026-12-23, the wide run: 306 shards, 281,113 states per mode; `S/v/h/mid5.m{0,1}.sum`)

False of the rows, mono `|` and mono `&`: `ArgND` (per block of the view behind) 0 of 8,379,828 and 0 of 9,542,917;
`ArgNS` 0 of 8,098,715 and 0 of 9,261,804; the same two before each call, on the goal's side (`ArgNDG`, `ArgNSG`)
0 of 6,294,067 and 0 of 7,323,181; `SrcND` (per recorded request) 0 of 121,225 at mono `|` (no request at mono `&`).
One end state of 22,722 at mono `|` has a head block with a request op that block 0 does not reach.

## Theorems

* `ArgND.down`, `ArgND.downAt`: (ARG-ND) is `GInv.down` at every block.
* `argND_preViewN`: (ARG-ND) of the view without block 0 is (ARG-ND) of the view.
* **`preViewN_gInvA`, `preView_gInvA`**: the field `view` at the two modes from (LIVE-END), (ONCE-ALL), (ARG-ND) and
  the posts `Post.th_args`, `TermOK`, `Post.th_blk`.  No (SEP).
* **`preViewN_psrcA`**: the field `psrc` from `StOK` and (SRC-ND).
* `argND_own`: at a jump that passes a register defined IN ITS OWN BLOCK, (ARG-ND) follows from (ONCE-ALL) and the
  rank.  So the clause is a real hypothesis only at the copies of `+fork-need` (see below).
* `ArgND.step`: the kit lemma of a step (the shape of `downParV_grow`, `lemmas/Ska/DownParV.lean`).
* `ArgField`, `ArgFieldFlat`: the proposed text of the field, in the shape of `LiveField`.

## The jumps that pass an argument (by reading the model, `lemmas/Run/Model/Ska`)

The walk makes a jump with arguments at three places, and at no other (grep of `Termin.hop ⟨` with a list that is
not `[]`):

* (J1) `forkNeed` (`CompLazyRun.lean` 249): the copies `o0`, `o1` are `[~ ~ %hop [n0 barg]]`, `n0` / `n1` NEW
  registers (`forkNeedGo` takes them from `re`), `barg = [(flatten ned) ~ %hop [~ o]]`.  Called by `+fork-sure`
  (the sure need of the goal of a `%6`) and by `+meet-lax`.
* (J2) the loobean join (`CompModel.lean` 457): `if0 = [~ [%imm 0 r0]~ %hop [[r0] barg]]`, `r0` new.
* (J3) the call blocks at mono `&` (`CompDirectM.lean` 99, `CompRingCall.lean` 154): `opt = [~ [call .. proOpt]~
  %hop [[proOpt] merge]]`, `proOpt` new, `merge = [[merged] [%mov merged pro]~ %hop [~ out]]`.

(`+soft-try` and `+soft-emit` make three more: `good`, `bad`, `atm` / `con`; they run behind the walk's end state,
on the side of the finish track, where `GInv` is carried by `gInv_ext` with the field `psrc`.)

## The written attempt to refute (ARG-ND) (the five states the coordinator named), before any step proof

By reading, with the facts above; the rows are quoted where a step of the argument is not a theorem yet.

1. A constant condition whose other branch defines a register live at the goal (`[6 [1 0] a b]`, goal with a
   need).  `+fork-sure` makes `o0`, `o1`, `barg`; the walk of `b` toward `o1` is dead code at the end.  The copy
   `o1` passes `n1`.  Blocks at or below `barg`: `barg` (parameters: the goal's registers, not `n1`, which are new)
   and the goal's continuation.  For a break, a register of `n1` must get a definition at or below `barg` LATER.
   `n1` is the sure need of the goal of `b`'s walk, at the target `o1`, which is ABOVE `barg`.  What a walk defines
   below its own target: nothing of its goal's sure need (it defines those in new blocks and in front of its
   target).  What a later walk defines at old blocks: ops in front of ITS target or of the block of an entry of ITS
   need, of registers of that need or new ones.  `n1`'s registers that stay undefined go up in the need handed
   back, as sure registers at a NEW target or as registers of an entry at a new block; they are never registers of
   an entry at an old block below `o1` (EXECUTED, not a theorem yet: row `ArgND` itself, and the entries' clause of
   `PostN0` "the entries of the need handed back are at new blocks or at blocks of entries of the goal's need").
   No break found.  That the branch is dead plays no part: the argument never uses that block 0 reaches `o1`.
2. A dead block inside an open soft call.  The home blocks of a call (head, bond, `last`, `plain`, the epilogue)
   end in `%hop [~ ..]` or in a tail call (`CallShape`): they pass nothing.  A register that the view defines at a
   head block as a request fill or as an entry at a soft label is named by no jump at all: THEOREM today at the
   end state, the field `args` of `PreOptN` (`args_post`, from (FAM-HOME)).  No break.
3. A cut block that becomes dead.  `+meet-lax` cuts the block of an entry `E`: the label keeps a block, `barg` gets
   the entry's registers as parameters, the copies pass new registers.  A jump ABOVE `E` that passes a register of
   the entry would break (ARG-ND) after the cut; but before the cut that register is a FILL of the view at `E`
   (`entOwn`), so (ARG-ND) before the cut forbids exactly that jump.  This is why the clause speaks of the view's
   definitions and not of parameters only: it is closed under "a fill becomes a parameter" and "a fill becomes an
   op in front".  No break.
4. A join whose jump passes an ARGUMENT, whose target later gets ops in front ((J2), (J3), and `barg` of (J1)).
   (J2), (J3): the passed register is the destination of an op of the passing block itself; by (ONCE-ALL) no other
   block defines it, whatever is put in front of the target later: THEOREM `argND_own`.  (J1): an op put in front
   of `barg` or below it would have to define a register of `n0`; ops are put in front of a goal's target or of an
   entry's block, and `barg` is neither (it is handed back by no walk; EXECUTED only, row `ArgND`).  No break.
5. The cold path of `+soft-emit` (`atm` passes the source of a request to `mer`).  It is made behind the walk's
   end state; what the walk owes for it is the field `psrc`, the twin (SRC-ND): THEOREM `preViewN_psrcA`.  A break
   of (SRC-ND) needs a definition of the source at or below the bond; the source is read at the head, above the
   bond; EXECUTED: rows `SrcND`, `SrcNP`, `SrcNH` of the wide run.

What the attempts show about the STEP form: it needs (a) the half (ARG-NS) for the sure registers in flight (case
3 for the goal's target instead of an entry's block: ops in front of the target, and the parameters of `barg` at
`+fork-sure`, define registers that the view does not show yet), and (b) "the arguments of a new jump are new
registers or are defined in the jump's own block" (the three kinds (J1) to (J3)).

## `DownParV` (`lemmas/Ska/DownParV*.lean`, 13 files, the old run calculus)

`DownParV bl V`: no jump of the MAP `bl` passes a parameter, or a virtual parameter `V z`, of a label at or below
its target.  (ARG-ND) is `DownParV` restated on the view with three differences: the virtual parameters are the
view's fills (they are ops of the view, so they need no `V`); the destinations of ops count too (the old header
says the executed check had them, the proof did not); and registers are read through the proxies.  The roots of
the needs in flight (`elsV` of `DI`, `DownParVRun.lean`) are (ARG-NS).  Reusable as is: nothing, the view is a
function `Nat → Option Blob` and not a `Map Blob`; reusable as a text: the generic layer of `DownParV.lean` (150
lines: `.up`, `.mono`, `downParV_grow`, `safeV_fresh`), restated here as `ArgND.step` (20 lines), and the list of
side facts of `DI` (`ArgLt`: arguments below `re-gen`; virtual parameters below `re-gen`, none at a label from
`bo-gen` on).  The 12 run files prove the laws of the stack calculus `GFam` of `runLCS2`, which today's law
(`Post`, `PostN0`) replaced; none applies.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-! ## The clauses -/

/-- `r` is defined at or below the block `x`. -/
def DefB (G : BG) (x r : Nat) : Prop := ∃ z bz, GFrom G x z ∧ G z = some bz ∧ r ∈ blockDefs bz

/-- **(ARG-ND)**: no jump of a block passes a register that a block at or below the jump's target defines. -/
def ArgND (G : BG) : Prop :=
  ∀ y b j, G y = some b → j ∈ getJmps b.fin → ∀ r, some r ∈ j.args → ¬ DefB G j.there r

/-- **(ARG-NS)**: a jump whose target reaches `t` passes no register of `sure`. -/
def ArgNS (G : BG) (t : Nat) (sure : List Nat) : Prop :=
  ∀ y b j, G y = some b → j ∈ getJmps b.fin → ∀ r, some r ∈ j.args → GFrom G j.there t → r ∉ sure

/-- **(SRC-ND)**: the source of a recorded request of an open soft call, read through the proxies, is defined by
nothing at or below the block of the bond of the call. -/
def SrcND (nex : NextL LS) (s : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, ¬ DefB (preViewN nex s) o (unproxy s.g.cond q.1)

/-! ## (ARG-ND) is `down` at every block -/

theorem ArgND.down {G : BG} (h : ArgND G) : ∀ y b j, G y = some b → j ∈ getJmps b.fin → ∀ r, some r ∈ j.args →
    ∀ z bz, GFrom G j.there z → G z = some bz → r ∉ bz.par :=
  fun y b j hb hj r hr z bz hz hbz hm => h y b j hb hj r hr ⟨z, bz, hz, hbz, List.mem_append_left _ hm⟩

theorem ArgND.downAt {G : BG} (h : ArgND G) (P : Nat → Prop) : DownAt G P :=
  fun y b j _ hb hj r hr z bz hz hbz => h.down y b j hb hj r hr z bz hz hbz

/-- Reach from a label that is not 0, in a graph with no jump to the label 0, is reach in the graph without its
block 0. -/
theorem gFrom_noZero {G : BG} (h0 : ∀ o b j, G o = some b → j ∈ getJmps b.fin → j.there ≠ 0) :
    ∀ {x z : Nat}, GFrom G x z → x ≠ 0 → GFrom (noZero G) x z ∧ z ≠ 0 := by
  intro x z h
  induction h with
  | refl x => exact fun hx => ⟨GFrom.refl _, hx⟩
  | step hb hj _ ih =>
    intro hx
    obtain ⟨h1, h2⟩ := ih (h0 _ _ _ hb hj)
    exact ⟨GFrom.step (by rw [noZero_ne _ hx]; exact hb) hj h1, h2⟩

/-- **(ARG-ND) of the view from (ARG-ND) of the view without its block 0**: block 0 passes nothing (`Post.th_args`)
and no jump goes to it. -/
theorem argND_preViewN {nex : NextL LS} {s : GenSf TM} (h : ArgND (viewE nex.laz.ents s))
    (hth : nex.th.args = [])
    (h0 : ∀ o b j, preViewN nex s o = some b → j ∈ getJmps b.fin → j.there ≠ 0) : ArgND (preViewN nex s) := by
  intro y b j hb hj r hr ⟨z, bz, hz, hbz, hd⟩
  by_cases hy : y = 0
  · subst hy
    rw [preViewN_zero] at hb
    cases hb
    simp only [getJmps, List.mem_singleton] at hj
    subst hj
    rw [hth] at hr
    cases hr
  · obtain ⟨hz', hz0⟩ := gFrom_noZero h0 hz (h0 y b j hb hj)
    rw [noZero_preViewN] at hz'
    have hbV : viewE nex.laz.ents s y = some b := by rw [← noZero_preViewN, noZero_ne _ hy]; exact hb
    have hbzV : viewE nex.laz.ents s z = some bz := by rw [← noZero_preViewN, noZero_ne _ hz0]; exact hbz
    exact h y b j hbV hj r hr ⟨z, bz, hz', hbzV, hd⟩

/-! ## The end derivations with no (SEP) -/

/-- **THE END DERIVATION, mono `|`** (the field `view` of `PreOptNRest`): (LIVE-END), (ONCE-ALL), (ARG-ND), and the
posts `Post.th_args`, `TermOK`, `Post.th_blk`. -/
theorem preViewN_gInvA {nex : NextL LS} {s : GenSf TM} (hL : LiveEnd nex s) (hU : OnceAll (preViewN nex s))
    (hA : ArgND (viewE nex.laz.ents s)) (hth : nex.th.args = []) (hT : TermOK s.g)
    (hb : (HoonMap.get s.g.blocks nex.th.there).isSome = true) :
    GInv (fun _ => False) (preViewN nex s) 0 :=
  preViewN_gInvR hL hU hth hT hb
    ((argND_preViewN hA hth (view_term (preViewN_zero nex s) (preViewN_viewOf nex s) hT hb).1).downAt _)

/-- **THE END DERIVATION, mono `&`** (the field `view` of `PreOptRest`). -/
theorem preView_gInvA {nex : NextL LS} {s : GenSf TM} (hL : LiveEnd nex s) (hU : OnceAll (preViewN nex s))
    (hA : ArgND (viewE nex.laz.ents s)) (hth : nex.th.args = []) (hT : TermOK s.g)
    (hb : (HoonMap.get s.g.blocks nex.th.there).isSome = true)
    (hs : ∀ o, HoonMap.get s.sofp o = none) (hq : s.soft = HoonMap.empty) :
    GInv (fun _ => False) (preView nex s) 0 :=
  preView_gInvR hL hU hth hT hb hs hq
    ((argND_preViewN hA hth (view_term (preViewN_zero nex s) (preViewN_viewOf nex s) hT hb).1).downAt _)

/-- **THE END DERIVATION OF `psrc`** (the field `psrc` of `PreOptNRest`) from `StOK` and (SRC-ND): the request ops
stand at the head block of their call, which has no parameter and hops to the block of the bond. -/
theorem preViewN_psrcA {nex : NextL LS} {s : GenSf TM} (hok : StOK s) (hS : SrcND nex s) :
    ∀ k op r z bz, op ∈ reqOps s.soft k → r ∈ aliasReads (renPole (unproxy s.g.cond) op) →
      GFrom (preViewN nex s) k z → preViewN nex s z = some bz → r ∉ bz.par := by
  intro k op r z bz hop hr hz hbz
  obtain ⟨x, hx, rfl⟩ := reads_ren _ hr
  obtain ⟨o, c, q, hc, rfl, hq, rfl⟩ := reads_reqOps1 hop hx
  have hsh := hok.dom.shape o c hc
  obtain ⟨b, hb, hp, hf⟩ := hsh.head
  have hk0 : c.head ≠ 0 := by have := hsh.pos; omega
  have e : preViewN nex s c.head = some ⟨b.par.map (unproxy s.g.cond),
      fillOps (entOwn nex s c.head) ++ (b.body ++ reqOps s.soft c.head).map (renPole (unproxy s.g.cond)) ++
        fillOps (entSoft nex s c.head), renFin (unproxy s.g.cond) b.fin⟩ := by
    unfold preViewN; rw [if_neg hk0, hb]; rfl
  cases hz with
  | refl =>
    rw [e] at hbz
    cases hbz
    simp [hp]
  | step hb' hj hz' =>
    obtain ⟨b0, hb0, hjt⟩ := preViewN_viewOf nex s c.head _ hk0 hb'
    rw [hb] at hb0
    cases hb0
    have ht := hjt _ hj
    rw [hf] at ht
    simp only [finTargets, jmp0, List.mem_singleton] at ht
    rw [ht] at hz'
    exact fun hm => hS o c hc q hq ⟨z, bz, hz', hbz, List.mem_append_left _ hm⟩

/-! ## The jumps that pass a register of their own block -/

/-- **(ARG-ND) at a jump that passes a register defined in its own block** ((J2): the loobean join; (J3): the call
blocks at mono `&`): from (ONCE-ALL) and the falling rank. -/
theorem argND_own {G : BG} (hU : OnceAll G) {ρ : Nat → Nat}
    (hρ : ∀ o b j, G o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) {y : Nat} {b : Blob} {j : Jmp} {r : Nat}
    (hb : G y = some b) (hj : j ∈ getJmps b.fin) (hd : r ∈ blockDefs b) : ¬ DefB G j.there r := by
  rintro ⟨z, bz, hz, hbz, hdz⟩
  have h1 := rank_from hρ hz
  have h2 := hρ y b j hb hj
  have hne : y ≠ z := fun e => by rw [e] at h2; omega
  exact OnceAll.apart hU hne hb hbz r hd hdz

/-! ## The kit lemma of a step -/

/-- **(K-ARG)**, the shape of `downParV_grow`: a step from the view `G` to the view `G'` keeps (ARG-ND) when
* (`hold`) a block at a label of `Old` keeps its jumps;
* (`hdef`) what is defined behind at or below the target of an old jump was defined there before, or is of a set
  `Nw` of registers that no old jump passes toward that target (new registers; the goal's sure registers at the
  goal's target, by (ARG-NS) before);
* (`hnew`) the jumps of the other blocks pass nothing that is defined at or below their targets (new registers,
  `NoDef`; a register of their own block, `argND_own`). -/
theorem ArgND.step {G G' : BG} (h : ArgND G) (Old : Nat → Prop) (Nw : Nat → Nat → Prop)
    (hold : ∀ y b' j, Old y → G' y = some b' → j ∈ getJmps b'.fin → ∃ b, G y = some b ∧ j ∈ getJmps b.fin)
    (hdef : ∀ y b j r, Old y → G y = some b → j ∈ getJmps b.fin → some r ∈ j.args → DefB G' j.there r →
      DefB G j.there r ∨ Nw j.there r)
    (hNw : ∀ y b j r, Old y → G y = some b → j ∈ getJmps b.fin → some r ∈ j.args → ¬ Nw j.there r)
    (hnew : ∀ y b' j r, ¬ Old y → G' y = some b' → j ∈ getJmps b'.fin → some r ∈ j.args → ¬ DefB G' j.there r) :
    ArgND G' := by
  intro y b' j hb' hj r hr hd
  by_cases hy : Old y
  · obtain ⟨b, hb, hj0⟩ := hold y b' j hy hb' hj
    rcases hdef y b j r hy hb hj0 hr hd with h1 | h1
    · exact h y b j hb hj0 r hr h1
    · exact hNw y b j r hy hb hj0 hr h1
  · exact hnew y b' j r hy hb' hj hr hd

/-! ## The proposed text of the field -/

/-- **(ARG-ND) as the field of `PostN0 sa sb laz th region nex`** (the proposed text, in the shape of
`LiveField`).  `F`: the entries in flight beside the goal's (their fills are definitions of the view).  `X`: the
sure registers in flight beside the goal's, which ride on the goal's target (the roots of the riders of
`DownParVRun.lean`): old registers that the goal's need does not name.

The registers of `F` are OLD (run three, accepted by the coordinator 2026-12-23 17:25).  Without that hypothesis
the text is FALSE, by a hand-built `F`: toward `[%next (this r) th]` at a `%6`, `+fork-need` takes `r0 = re-gen`
and emits `o0 = [~ ~ hop [[r0] barg]]`, `barg = [[r] ~ hop [~ th]]`; with `F := [⟨th.there, [], this r0⟩]`
(ARG-ND) and (ARG-NS) hold before (nothing passes `r0`), and behind `o0` passes `r0` while the fill of `r0` at
`th.there` is a definition below `barg`.  (`FlightOK` and `FlightApart` hold for this `F`.) -/
def ArgField (sa sb : GenSf TM) (laz : Lazy LS) (th : Jmp) (nex : NextL LS) : Prop :=
  ∀ (F : List (LazyEnt LS)) (X : List Nat), FlightOK sa F → FlightApart sa laz F →
    (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < sa.g.re) →
    (∀ r ∈ X, r < sa.g.re ∧ r ∉ lazyRegs laz) →
    ArgND (viewE (laz.ents ++ F) sa) →
    ArgNS (viewE (laz.ents ++ F) sa) th.there (flattenNeed laz.sure.ned ++ X) →
    ArgND (viewE (nex.laz.ents ++ F) sb) ∧
      ArgNS (viewE (nex.laz.ents ++ F) sb) nex.th.there (flattenNeed nex.laz.sure.ned ++ X)

/-- **(ARG-ND) as the field of `Post sa sb goal region nex`** for a flat goal with the heads `H` (none for
`%done`, the two targets for `%pick`). -/
def ArgFieldFlat (sa sb : GenSf TM) (H : List Nat) (nex : NextL LS) : Prop :=
  ∀ (F : List (LazyEnt LS)) (X : List Nat), FlightOK sa F →
    (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < sa.g.re) → (∀ r ∈ X, r < sa.g.re) →
    ArgND (viewE F sa) → (∀ h ∈ H, ArgNS (viewE F sa) h X) →
    ArgND (viewE (nex.laz.ents ++ F) sb) ∧
      ArgNS (viewE (nex.laz.ents ++ F) sb) nex.th.there (flattenNeed nex.laz.sure.ned ++ X)

/-- The flat field of a top run, from a state whose view passes no argument, gives (ARG-ND) of the end state. -/
theorem ArgFieldFlat.argND {sa sb : GenSf TM} {nex : NextL LS} (h : ArgFieldFlat sa sb [] nex)
    (h0 : ArgND (viewE [] sa)) : ArgND (viewE nex.laz.ents sb) := by
  have := (h [] [] (fun e he => by cases he) (fun e he => by cases he) (fun r hr => by cases hr) h0
    (fun x hx => by cases hx)).1
  rwa [List.append_nil] at this

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.ArgND.down
#print axioms Formalization.SkaModel.Total.argND_preViewN
#print axioms Formalization.SkaModel.Total.preViewN_gInvA
#print axioms Formalization.SkaModel.Total.preView_gInvA
#print axioms Formalization.SkaModel.Total.preViewN_psrcA
#print axioms Formalization.SkaModel.Total.argND_own
#print axioms Formalization.SkaModel.Total.ArgND.step
#print axioms Formalization.SkaModel.Total.ArgFieldFlat.argND
