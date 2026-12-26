import proofs.Sound.Run.RunViewOfEnd
import proofs.Sound.Run.RunViewOfOnce

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (ARG-ND): the clause of the walk that gives `GInv.down` at every block

`GInv.down` speaks of every block of the view, reached from block 0 or not, and it has to: its one consumer
(`gInv_map`, `proofs/Total/PreOpt.lean`) hands it to the optimizer's `Opt.DownPar` over every block of the straight,
and the straight keeps the blocks that nothing jumps to (`toStraightF`).  At the blocks that block 0 reaches `down`
follows from (LIVE-END) and (ONCE-ALL) (`Scope.downReach`, `RunViewOfEnd.lean`); at the others it does not (the
hand-built graph in the head of that file).  The clause for all blocks:

* **(ARG-ND)** `ArgND G`: no jump of a block passes a register that the view defines at or below the jump's
  target (a parameter, the destination of an op, a fill of an entry of the need, a fill of a request).
* **(ARG-NS)** `ArgNS G t sure`, its half for a need in flight: a jump whose target reaches `t` (the target of the
  jump of the need) passes no register of `sure` (the sure registers of the need, which the view of the END state
  fills at block 0 and which a later `+fork-need` makes parameters of a join in front of `t`).
* **(SRC-ND)** `SrcND nex s`, the same for the field `psrc`: the source of a recorded request of an open soft call,
  read through the proxies, is defined by nothing at or below the block of the bond (the target of the head block).

## Theorems

* `ArgND.down`, `ArgND.downAt`: (ARG-ND) is `GInv.down` at every block.
* `argND_preViewN`: (ARG-ND) of the view without block 0 is (ARG-ND) of the view.
* **`preViewN_gInvA`, `preView_gInvA`**: the field `view` at the two modes from (LIVE-END), (ONCE-ALL), (ARG-ND) and
  the posts `Post.th_args`, `TermOK`, `Post.th_blk`.  No (SEP).
* **`preViewN_psrcA`**: the field `psrc` from `StOK` and (SRC-ND).
* `ArgField`, `ArgFieldFlat` (`RunVwDef.lean`): the clause as a field of the law, in the shape of `LiveField`.

## The jumps that pass an argument (by reading the model, `proofs/Model/Ska`)

The walk makes a jump with arguments at three places, and at no other (grep of `Termin.hop ⟨` with a list that is
not `[]`):

* (J1) `forkNeed` (`CompLazyRun.lean`): the copies `o0`, `o1` are `[~ ~ %hop [n0 barg]]`, `n0` / `n1` NEW
  registers (`forkNeedGo` takes them from `re`), `barg = [(flatten ned) ~ %hop [~ o]]`.  Called by `+fork-sure`
  (the sure need of the goal of a `%6`) and by `+meet-lax`.
* (J2) the loobean join (`CompModel.lean`): `if0 = [~ [%imm 0 r0]~ %hop [[r0] barg]]`, `r0` new.
* (J3) the call blocks at mono `&` (`CompDirectM.lean`, `CompRingCall.lean`): `opt = [~ [call .. proOpt]~
  %hop [[proOpt] merge]]`, `proOpt` new, `merge = [[merged] [%mov merged pro]~ %hop [~ out]]`.

(`+soft-try` and `+soft-emit` make three more: `good`, `bad`, `atm` / `con`; they run behind the walk's end state,
where `GInv` is kept by `gInv_ext` with the field `psrc`.)

## Why the clause holds

The registers that a jump of (J1) passes are new, and are the sure need of the goal of the walk of a branch at a target
ABOVE `barg`.  A walk defines nothing of its goal's sure need below its own target: it defines those registers in new
blocks and in front of its target.  The passed register of (J2) and (J3) is the destination of an op of the passing
block itself, and by (ONCE-ALL) no other block defines it.  When `+meet-lax` cuts the block of an entry, the
registers of the entry become parameters of `barg`; before the cut they are FILLS of the view at the entry, so (ARG-ND)
already forbids a jump above that passes one of them.  This is why the clause speaks of the view's definitions and not
of parameters only: it is closed under "a fill becomes a parameter" and "a fill becomes an op in front".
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
open Formalization.SkaModel.Opt (ReadAt)

/-! ## The clauses -/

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
    unfold preViewN; rw [ite_eq_right hk0, hb]; rfl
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

end Formalization.SkaModel.Total
