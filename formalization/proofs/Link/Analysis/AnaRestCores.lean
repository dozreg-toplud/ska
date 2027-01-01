import proofs.Link.Analysis.AnaRestTail
import proofs.Link.Analysis.AnaRestRegs
import proofs.Link.Library.JugOps
import proofs.Link.Poke.Jugs
import proofs.Link.Hoon.Lists
import proofs.Link.Hoon.Layer2

/-!
# Pushes 11 and 12 of `spRest`: `new-cores` and the edit of `jets.lon`

    =/  new-cores=(jug path sock)                                              ::  Hoon 2166
      (~(gas ju *(jug path sock)) (turn new.regs |=([p=path s=sock *] [p s])))
    =.  jets.lon                                                               ::  Hoon 2169
      %=  jets.lon
        root  root.regs   core  core.regs   batt  batt.regs   arms  arms.regs
        pend  ((uni-ju pend.jets.lon) new-cores)
      ==

Here the two pushes are proved on the tail's subject `srT11` (`AnaRestTail.lean`), against the functions of the state
bridge (`Jug.gasJu`, `Jug.uniJu`, `Jug.newPairs`), from:

* push 11: `+turn` (`Hoon.turn_gate_mapM`) with the gate `[[0 12] [0 26]]` (`coresBat_run`: `triPair`), then
  `+gas:ju` (`Link.ju_gas_gate`, `Link.juGasF_T`); **`srCores_run`**: on registrations whose `new` is a list of
  triples (`NewTri`, a theorem about the analysis: `tri_ana`, `AnaRestRegs.lean`) the push is `newCoresN new`,
  the noun of `gasJu ~ (newPairs new)`;
* push 12: `((uni-ju pend) new-cores)` by `Link.Fast.ujOuter` and `Link.Fast.ujInner` (the row of the inner gate of
  `+uni-ju` at the pill's `ana`); **`srJetsF_run`**: on a `pend` that is a jug (`JugOK`) the value written at
  `jets.lon` is `[root core batt arms]` of the registrations with `pend = jugNoun (uniJu (jugOf pend) (gasJu ~
  (newPairs new)))` (this is `Top.pendFull pend new`) and the old `cole`.

The gate of the `turn` crashes on an element that is no `[p [s c]]`; `NewTri` excludes it.  `+uni-ju` crashes on a
`pend` that is no jug of sets; `JugOK pend` excludes it.
-/

namespace Formalization
namespace Compiler
namespace AnaR

set_option autoImplicit false

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM SkaModel.Total SkaModel.Jug

/-! ## Push 11: `new-cores` -/

/-- The battery of the gate of `+turn` in `new-cores`. -/
def coresBat : Noun := C (C (A 0) (A 12)) (C (A 0) (A 26))

/-- Its bunt sample. -/
def coresSam : Noun := C (A 0) (C (C (A 1) (A 0)) (A 0))

theorem coresBat_run (x S : Noun) : nock (C coresBat (C x S)) coresBat = triPair x := by
  match x with
  | Noun.atom _ => simp [coresBat, triPair, nock_exec]
  | Noun.cell p (Noun.atom _) => simp [coresBat, triPair, nock_exec]
  | Noun.cell p (Noun.cell s _) => simp [coresBat, triPair, nock_exec]

/-- The noun of `new-cores`: `(~(gas ju ~) pairs)` of the pairs `[pax tem]` of the registrations. -/
noncomputable def newCoresN (nw : Noun) : Noun :=
  jugNoun (gasJu (Treap.empty : FinMap Noun (FinMap Noun Unit)) (newPairs nw))

/-- `+gas:ju` from `~` on the pairs of the registrations is `newCoresN`. -/
theorem gas_newPairs (nw : Noun) : juGasF mugF (A 0) (newPairs nw) = some (newCoresN nw) := by
  have h := Link.juGasF_T (newPairs nw) (Treap.empty : FinMap Noun (FinMap Noun Unit))
  have e1 : (newPairs nw).map (fun p : Noun × Noun => ((TKey.enc p.1 : Noun), (TKey.enc p.2 : Noun))) = newPairs nw := by
    have e : (fun p : Noun × Noun => ((TKey.enc p.1 : Noun), (TKey.enc p.2 : Noun))) = id := by
      funext p
      rfl
    rw [e, List.map_id]
  have e0 : Link.jugN (Treap.empty : FinMap Noun (FinMap Noun Unit)) = A 0 := Link.fm_empty _
  rw [e1, e0] at h
  exact h

set_option maxHeartbeats 2000000 in
/-- **Push 11 linked**: on the tail's subject whose regs are `[ro co ba ar nw]`, `nw` a list of triples,
`srCores` returns the noun of `new-cores`. -/
theorem srCores_run (q ncN hlN bkN g0 rN a b c g1 ro co ba ar nw e e0 J mN cN caN vN lN sN hN : Noun) (h : NewTri nw) :
    nock (srT11 q ncN hlN bkN g0 rN a b c (C g1 (C ro (C co (C ba (C ar nw))))) e e0 J mN cN caN vN lN sN hN) srCores =
      some (newCoresN nw) := by
  have hl := newTri_list nw h
  have hps := newPairs_list nw h
  generalize triList nw = l at hl hps
  subst hl
  have hL2 : slot? 0xfffffff (srT11 q ncN hlN bkN g0 rN a b c (C g1 (C ro (C co (C ba (C ar (listN l)))))) e e0 J mN cN
      caN vN lN sN hN) = some layer2 := by
    simp [srT11, srS3x, srSk, srSam, nock_exec, ana_layer2_slot]
  have hNw : slot? 0x1ffdf (srT11 q ncN hlN bkN g0 rN a b c (C g1 (C ro (C co (C ba (C ar (listN l)))))) e e0 J mN cN
      caN vN lN sN hN) = some (listN l) := by
    simp [srT11, srS3x, srSk, srSam, nock_exec]
  generalize srT11 q ncN hlN bkN g0 rN a b c (C g1 (C ro (C co (C ba (C ar (listN l)))))) e e0 J mN cN caN vN lN sN hN = S
    at hL2 hNw ⊢
  have hturn : nock (C turn.battery (C (C (listN l) (C coresBat (C coresSam S))) layer2)) turn.battery =
      some (listN ((newPairs (listN l)).map pairNoun)) := by
    rw [turn_gate_mapM layer2 homoIn_layer2 coresBat coresSam S triPair l (fun x _ => coresBat_run x S), hps]
    rfl
  have hgas := Link.ju_gas_gate (newPairs (listN l)) (A 0) _ (gas_newPairs (listN l))
  unfold srCores
  simp only [nock_exec, hL2, hNw, ju.arm_at, ju_arm, ju.gas.arm_at, ju_gas_arm, turn.arm_at, turn_arm,
    Option.bind_some]
  simp only [coresBat, coresSam] at hturn
  rw [hturn]
  simp [nock_exec, hgas]

/-! ## Push 12: the edit of `jets.lon` -/

/-- `((uni-ju pend.jets.lon) new-cores)` in `srJetsF`. -/
def ujCall : Noun :=
  C (A 8) (C (C (A 8) (C (C (A 9) (C (A 1404) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 0x3fffe9e))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))

theorem srJetsF_eq : srJetsF =
    C (A 10) (C (C (A 62) ujCall) (C (A 10) (C (C (A 30) (C (A 0) (A 0x3ffde))) (C (A 10) (C (C (A 14) (C (A 0) (A 0x1ffee))) (C (A 10) (C (C (A 6) (C (A 0) (A 0xfff6))) (C (A 10) (C (C (A 2) (C (A 0) (A 0x7ffa))) (C (A 0) (A 0xffff4))))))))))) := rfl

/-- The arm `+uni-ju` of `ana` builds the outer gate with the bunt sample. -/
theorem ujArm_run : nock ana Link.Fast.ujArm = some (C Link.Fast.ujFol (C (A 0) ana)) := by
  rw [Link.Fast.ujArm_eq]
  simp [FastM.gateArmS, nock_exec]

/-- **`((uni-ju pend) new-cores)`** on a subject that holds `ana`, a `pend` that is a jug and the noun of a jug
at its head. -/
theorem ujCall_run (U pd : Noun) (b : FinMap Noun (FinMap Noun Unit)) (hp : JugOK pd)
    (hA : slot? 0x1ffff U = some ana) (hP : slot? 0x1fffe9e U = some pd) (hN : slot? 2 U = some (jugNoun b)) :
    nock U ujCall = some (jugNoun (uniJu (jugOf pd) b)) := by
  have hi := Link.Fast.ujInner (jugOf pd) b
  rw [Link.Fast.jugNoun_jugOf hp] at hi
  unfold ujCall
  simp [nock_exec, hA, Link.Fast.ana_ujArm, ujArm_run, hP, hN, Link.Fast.ujOuter, hi]

set_option maxHeartbeats 2000000 in
/-- **Push 12 linked**: on the tail's subject with `new-cores` pushed, whose regs are `[ro co ba ar nw]` and jets
`[r1 r2 r3 r4 pd cole]`, `pd` a jug, `srJetsF` returns the regs' four maps, `pend` united with `new-cores`, and
the old `cole`. -/
theorem srJetsF_run (q ncN hlN bkN g0 rN a b c g1 ro co ba ar nw e e0 r1 r2 r3 r4 pd cole mN cN caN vN lN sN hN : Noun)
    (hp : JugOK pd) :
    nock (C (newCoresN nw) (srT11 q ncN hlN bkN g0 rN a b c (C g1 (C ro (C co (C ba (C ar nw))))) e e0
      (C r1 (C r2 (C r3 (C r4 (C pd cole))))) mN cN caN vN lN sN hN)) srJetsF =
      some (C ro (C co (C ba (C ar (C (jugNoun (uniJu (jugOf pd)
        (gasJu (Treap.empty : FinMap Noun (FinMap Noun Unit)) (newPairs nw)))) cole))))) := by
  have hc := ujCall_run (C (newCoresN nw) (srT11 q ncN hlN bkN g0 rN a b c (C g1 (C ro (C co (C ba (C ar nw))))) e e0
      (C r1 (C r2 (C r3 (C r4 (C pd cole))))) mN cN caN vN lN sN hN)) pd
    (gasJu (Treap.empty : FinMap Noun (FinMap Noun Unit)) (newPairs nw)) hp
    (by simp [srT11, srS3x, srSk, srSam, nock_exec]) (by simp [srT11, srS3x, srSk, srSam, nock_exec])
    (by simp [nock_exec, newCoresN])
  rw [srJetsF_eq]
  simp only [srT11, srS3x, srSk, srSam] at hc ⊢
  simp only [nock_exec, hc, Option.bind_some]

end AnaR
end Compiler
end Formalization
