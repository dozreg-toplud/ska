import proofs.Link.Analysis.AnaRestCores
import proofs.Link.Poke.Restore
import proofs.Sound.Analysis.TarjanSccOfTotal
import proofs.Total.ScanLoopRet

/-!
# The end of `spRest` and the whole tail: `TailLinkAt` is a theorem

    :-  [root-bell (flop new.regs)]                              ::  Hoon 2195
    (ska-cole-update lon ~(key by new-code) hot)

`srEnd` (45 cells) on the tail's subject `srTS` (`AnaRestSeek.lean`): `+flop` of `new.regs`, `+key:by` of `new-code`,
and the gate `+ska-cole-update` (arm 0x2aea of `ana`, under `~% %ska-cole-update`) on `[lon keys hot]`.  The gate is the
generated row `Gen.ColeUpdate.«s8/ska-cole-update».link` against `Link.coleUpdR` on typed registrations with the pair
`[call back]` as a `ColeM`.

* `get_newCode`, `addCode_new`, **`newCodeOf_add`**: the model's scan reads `new-code` back from the tables
  (`newCodeOf old (addCode old nc)`); on `nc = newCode old baked` that is `nc`;
* `rap_keys_nodupF`: the keys of `FinMap.rap` are distinct;
* `coh_inv`, **`fresh_fold`**: the fold of `+ska-cole-update` over distinct bells that have no ring keeps
  "`back` is the inverse of `call`".  (`backInv_fold` asks that every ringed bell has the ring the
  matcher gives it at the registrations of the fold; the rings of the state were matched at older
  registrations, so here the argument is that the new bells are new: `+cole-put` on a bell with no ring.)
* `cuArm_run`, `cu_nock`: the arm builds its gate under the hint; the row at the pill's `ana` in plain `nock`,
  with no ring hot;
* **`srEnd_run`**: `srEnd` on registrations whose `new` is a list of triples;
* **`tailLinkAt`**: `TailLinkAt` (`AnaRest.lean`: pushes 11 to 15 and the end) at `nc = newCode code baked`, with
  `j'` the bridge's noun of the new jets (`pend` as `Top.pendFull`, `call.cole` the model's `coleUpdate`,
  `back.cole` its inverse jug) and `newN = (flop new.regs)`.

Its hypotheses: `JugOK pend` (premise of
the top), "a bell with a ring has code" (`OkX.coleIn`), and the model's `coleUpdate` returning.
-/

namespace Formalization
namespace Compiler
namespace AnaR

set_option autoImplicit false
set_option maxRecDepth 100000

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM SkaModel.Total SkaModel.Jug SkaModel.Frame
open Formalization.SkaModel.Glue (libP)
open Formalization.Link (coleUpdR coleStepR coleMN keySetT mapV)

/-! ## `new-code` read back from the tables -/

theorem get_newCode (code baked : FinMap Bell (VarEntry FinMap)) (b : Bell) :
    Treap.get (newCode code baked) b = if Treap.has code b = true then none else Treap.get baked b := by
  have e2 := foldl_putIf baked (Treap.has code) (Treap.rap baked) Treap.empty (rap_ok baked) b
  unfold newCode
  rw [e2, any_rap]
  cases Treap.has code b <;> cases hg : Treap.get baked b <;> simp [Treap.get_empty]

/-- A new bell is in the table after the poke with its entry, and was not in the table before. -/
theorem addCode_new {code baked : FinMap Bell (VarEntry FinMap)} {b : Bell} {e : VarEntry FinMap}
    (h : Treap.get (newCode code baked) b = some e) :
    Treap.get (addCode code (newCode code baked)) b = some e ∧ Treap.get code b = none := by
  rw [get_newCode] at h
  rw [addCode_get]
  unfold Treap.has at h
  cases hc : Treap.get code b with
  | none =>
    rw [hc] at h
    simp at h
    simp [h]
  | some e0 =>
    rw [hc] at h
    simp at h

/-- **`new-code` read back from the tables is `new-code`.** -/
theorem newCodeOf_add (code baked : FinMap Bell (VarEntry FinMap)) :
    newCodeOf code (addCode code (newCode code baked)) = newCode code baked := by
  apply Subtype.ext
  funext b
  show Treap.get (newCodeOf code (addCode code (newCode code baked))) b = Treap.get (newCode code baked) b
  rw [get_newCodeOf, addCode_get, get_newCode]
  unfold Treap.has
  cases hc : Treap.get code b <;> simp

/-! ## The keys of `rap` are distinct -/

/-- The key of a node `[k v]`. -/
def keyOfN : Noun → Noun
  | Noun.cell k _ => k
  | x => x

theorem rap_keys_nodupF {κ ν : Type} [DecidableEq κ] [TKey κ] (m : FinMap κ ν) :
    ((FinMap.rap m).map Prod.fst).Nodup := by
  have h := Tarjan.preorder_keys_nodup (FinMap.isMap_toNoun (fun _ => A 0) m) keyOfN (fun _ _ => rfl)
  rw [FinMap.preorder_toNoun, List.map_map] at h
  have e : (keyOfN ∘ fun e : κ × ν => C (TKey.enc e.1) (A 0)) = TKey.enc ∘ Prod.fst := by
    funext e
    rfl
  rw [e, ← List.map_map] at h
  exact List.Pairwise.of_map TKey.enc (fun a b h e => h (congrArg TKey.enc e)) h

/-! ## The fold over new bells keeps `back` the inverse of `call` -/

/-- The pair of a `call` and its inverse jug is coherent. -/
theorem coh_inv (cole : FinMap Bell Noun) : ColeCohM (⟨cole, invJu cole⟩ : ColeM Bell Noun) := by
  intro b r
  exact ((memJu_invJu cole b r).symm).trans (Link.Fast.memJu_iff (invJu cole) r b)

/-- **The fold of `+ska-cole-update` over distinct bells with no ring keeps the coherence.** -/
theorem fresh_fold {seek : FinMap Bell Cape} {core : FinMap Noun (FinMap Sock Unit)}
    {arms : FinMap Noun (FinMap Noun Unit)} {hot : FinMap Noun Unit} :
    ∀ (l : List Bell) (c r : ColeM Bell Noun), ColeCohM c → Link.Fast.NoEmp c.back → l.Nodup →
      (∀ b ∈ l, c.call.get b = none) →
      l.foldlM (fun s b => coleStepR seek core arms hot b s) c = some r → ColeCohM r ∧ Link.Fast.NoEmp r.back
  | [], c, r, hc, hn, _, _, hf => by
    have e : some c = some r := hf
    cases e
    exact ⟨hc, hn⟩
  | b :: l, c, r, hc, hn, hd, hfr, hf => by
    rw [List.foldlM_cons] at hf
    have hd' := List.nodup_cons.mp hd
    cases hs : coleStepR seek core arms hot b c with
    | none =>
      rw [hs] at hf
      have e : (none : Option (ColeM Bell Noun)) = some r := hf
      cases e
    | some c1 =>
      rw [hs] at hf
      have hf' : l.foldlM (fun s b => coleStepR seek core arms hot b s) c1 = some r := hf
      unfold coleStepR at hs
      obtain ⟨sek, -, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨ro, -, hs⟩ := Option.map_eq_some_iff.mp hs
      cases ro with
      | none =>
        have e : c = c1 := hs
        subst e
        exact fresh_fold l c r hc hn hd'.2 (fun b' hb' => hfr b' (List.mem_cons_of_mem _ hb')) hf'
      | some rg =>
        have e : colePutM b rg c = c1 := hs
        subst e
        refine fresh_fold l _ r (coleCohM_put rg hc (hfr b List.mem_cons_self))
          (Link.Fast.noEmp_putJu hn rg b) hd'.2 (fun b' hb' => ?_) hf'
        have hne : b' ≠ b := fun e => hd'.1 (e ▸ hb')
        show (if b' = b then some rg else c.call.1 b') = none
        rw [ite_eq_right hne]
        exact hfr b' (List.mem_cons_of_mem _ hb')

/-! ## The gate `+ska-cole-update` at the pill's core -/

/-- The arm `+ska-cole-update` of the compiler's core `ana`. -/
noncomputable def cuArm : Noun := (slot? 10938 ana).getD (A 0)
/-- The bunt of the sample of its gate. -/
noncomputable def cuSam : Noun := (slot? 53 cuArm).getD (A 0)
/-- The battery of its gate. -/
noncomputable def cuFol : Noun := (slot? 109 cuArm).getD (A 0)
/-- The clue of its hint `~%  %ska-cole-update  ..ride  ~`. -/
noncomputable def cuClue : Noun := (slot? 123 cuArm).getD (A 0)

theorem ana_cuArm : slot? 10938 ana = some cuArm := by kernel_rfl

theorem cuArm_eq : cuArm = C (A 7) (C (C (A 8) (C (C (A 1) cuSam) (C (C (A 1) cuFol) (C (A 0) (A 1)))))
    (C (A 11) (C (C (A 0x74736166) (C (A 1) cuClue)) (C (A 0) (A 1))))) := by kernel_rfl

/-- The battery of the gate of `+ska-cole-update` is the formula of row 6 of table `ColeUpdate`. -/
theorem cuFol_fol6 : cuFol = Link.Gen.ColeUpdate.formula6 := by kernel_rfl

/-- The arm builds its gate (the hint is a constant clue). -/
theorem cuArm_run (d : Noun) : nock d cuArm = some (C cuFol (C cuSam d)) := by
  rw [cuArm_eq]
  generalize cuFol = B
  generalize cuSam = U
  generalize cuClue = Knowledge
  simp [nock_exec]

/-- The pill's core `ana` fits what the bell of `+ska-cole-update` knows of its context. -/
theorem fits_ana_cu : Link.fits Link.Gen.ColeUpdate.store Link.Gen.ColeUpdate.ska_cole_update_context ana := by
  prove_fits_constant

/-- **`+ska-cole-update` at the pill's core, with no ring hot**: the row in plain `nock`. -/
theorem cu_nock (rt bt pd me co cs va hd : Noun) (seek : FinMap Bell Cape) (core : FinMap Noun (FinMap Sock Unit))
    (arms : FinMap Noun (FinMap Noun Unit)) (c r : ColeM Bell Noun) (bells : FinMap Bell Unit)
    (h : coleUpdR seek core arms (Treap.empty : FinMap Noun Unit) bells c = some r) :
    nock (C cuFol (C (C (C (C rt (C (Treap.toNoun Treap.setNoun core) (C bt (C (Treap.toNoun Treap.setNoun arms)
        (C pd (coleMN c)))))) (C me (C co (C cs (C va (C hd (Treap.toNoun Cape.toNoun seek)))))))
        (C (Treap.setNoun bells) (A 0))) ana)) cuFol =
      some (C (C rt (C (Treap.toNoun Treap.setNoun core) (C bt (C (Treap.toNoun Treap.setNoun arms)
        (C pd (coleMN r)))))) (C me (C co (C cs (C va (C hd (Treap.toNoun Cape.toNoun seek))))))) := by
  have hm := Link.Gen.ColeUpdate.«s8/ska-cole-update».link libP fits_ana_cu rt bt pd me co cs va hd seek core arms c bells
    (Treap.empty : FinMap Noun Unit) Link.Fast.ana_layer1 FastC.ana_layer2 FastC.ana_lib r h (A 0) []
  have e0 : Treap.setNoun (Treap.empty : FinMap Noun Unit) = A 0 := Link.State.setNoun_empty
  rw [e0] at hm
  rw [cuFol_fol6]
  exact nock_of_minkR hm

/-! ## `srEnd` -/

set_option maxHeartbeats 4000000 in
/-- **The end of `spRest` linked**: on the tail's subject whose regs are `[ro co ba ar nw]`, `nw` a list of
triples, whose jets are typed registrations with the pair `cl`, and whose `seek` is the noun of `seek`, where
`+ska-cole-update` over the keys of `new-code` returns `r`, `srEnd` returns `[[root-bell (flop nw)] lon']`. -/
theorem srEnd_run (nco q hlN bkN g0 rN a b c g1 ro co ba ar nw e e0 rt bt pd mN cN caN vN lN evN : Noun)
    (nc : FinMap Bell (VarEntry FinMap)) (seek : FinMap Bell Cape) (core : FinMap Noun (FinMap Sock Unit))
    (arms : FinMap Noun (FinMap Noun Unit)) (cl r : ColeM Bell Noun) (hnw : NewTri nw)
    (h : coleUpdR seek core arms (Treap.empty : FinMap Noun Unit) (keySetT nc) cl = some r) :
    nock (srTS nco q (nc.toNoun varEntryNoun) hlN bkN g0 rN a b c (C g1 (C ro (C co (C ba (C ar nw))))) e e0
        (C rt (C (Treap.toNoun Treap.setNoun core) (C bt (C (Treap.toNoun Treap.setNoun arms)
          (C pd (coleMN cl)))))) mN cN caN vN lN (Treap.toNoun Cape.toNoun seek) (C (A 0) evN)) srEnd =
      some (C (C rN (flopN nw (A 0)))
        (C (C rt (C (Treap.toNoun Treap.setNoun core) (C bt (C (Treap.toNoun Treap.setNoun arms)
          (C pd (coleMN r)))))) (C mN (C cN (C caN (C vN (C lN (Treap.toNoun Cape.toNoun seek)))))))) := by
  have hl := newTri_list nw hnw
  rw [flopN_list nw hnw]
  generalize triList nw = l at hl ⊢
  subst hl
  have hfl := flop_gate layer2 homoIn_layer2 l
  have hkey : nock (C by.battery (C (nc.toNoun varEntryNoun) layer2)) by.key.arm =
      some (Treap.setNoun (keySetT nc)) :=
    nock_of_minkR (Link.keyByT_link libP varEntryNoun nc (A 0) [])
  have hcu := cu_nock rt bt pd mN cN caN vN lN seek core arms cl r (keySetT nc) h
  unfold srEnd
  simp [srTS, srS3x, srSk, srSam, nock_exec, ana_layer2_slot, flop.arm_at, hfl, ana_cuArm, cuArm_run, by.arm_at,
    by.key.arm_at, hkey, hcu]

/-! ## The tail -/

set_option maxHeartbeats 4000000 in
/-- **`TailLinkAt` is a theorem** (pushes 11 to 15 and the end), at `nc = newCode code baked`. -/
theorem tailLinkAt (root : Ident) (r1 r2 r3 r4 pd codeN varsN evN : Noun) (cole cole' : FinMap Bell Ring)
    (gr1 : Callgraph FinMap) (reg : Regs)
    (r : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Noun)
    (fl : Flags) (code baked : FinMap Bell (VarEntry FinMap)) (helds held : FinMap Bell (Cape × Cape)) (vr : Noun)
    (hp : JugOK pd)
    (hcole : ∀ b g, Treap.get cole b = some g → ∃ e, Treap.get code b = some e)
    (hc : coleUpdate (XN.core reg) (XN.arms reg) (fun _ _ => false)
      ((Treap.rap (newCode code baked)).map fun p => (p.1, p.2.seek)) cole = some cole') :
    TailLinkAt root r1 r2 r3 r4 (C pd (C (FinMap.toNoun Ring.toNoun cole) (backNoun cole))) codeN
      (code.toNoun fun e => FinMap.setNoun e.calls) varsN
      (C (held.toNoun heldNoun) (code.toNoun fun e => e.seek.toNoun)) (C (A 0) evN)
      (gr1, reg.toNoun) r fl code (newCode code baked) baked (helds.toNoun heldNoun) vr
      ((Held.heldAdd helds (newCode code baked) held).toNoun heldNoun)
      (C reg.root.jugNoun (C (XN.core reg) (C reg.batt.jugNoun (C (XN.arms reg) (C (jugNoun (uniJu (jugOf pd)
        (gasJu (Treap.empty : FinMap Noun (FinMap Noun Unit)) (newPairs (listNoun newNoun reg.new)))))
        (C (FinMap.toNoun Ring.toNoun cole') (backNoun cole')))))))
      (flopN (listNoun newNoun reg.new) (A 0)) := by
  rw [← Link.Fast.coleMN_ring cole, ← Link.Fast.coleMN_ring cole']
  obtain ⟨coreT, hcore⟩ := Link.Fast.exists_jugSock reg
  have hpaths : PathKeys (coreT.toNoun FinMap.setNoun) := hcore ▸ Link.pathKeys_core reg
  obtain ⟨armsT, harms⟩ := Link.Fast.exists_jugN (jugOK_toNoun reg.arms)
  have hT : NewTri (listNoun newNoun reg.new) := newTri_new reg.new
  show TailLinkAt root r1 r2 r3 r4 _ codeN _ varsN _ (C (A 0) evN)
    (gr1, C reg.root.jugNoun (C (XN.core reg) (C reg.batt.jugNoun (C (XN.arms reg) (listNoun newNoun reg.new)))))
    r fl code (newCode code baked) baked _ vr _ _ _
  have harms' : armsT.toNoun FinMap.setNoun = XN.arms reg := harms
  rw [← hcore, ← harms'] at hc ⊢
  generalize reg.root.jugNoun = rroot, reg.batt.jugNoun = rbatt, listNoun newNoun reg.new = rnew at hT ⊢
  have hfun : (fun (p : Noun) (a : Nat) => Treap.has (Treap.empty : FinMap Noun Unit) (C p (A a))) =
      fun _ _ => false := by
    funext p a
    rfl
  have hseek : ∀ p ∈ (Treap.rap (newCode code baked)).map (fun p => (p.1, p.2.seek)),
      Treap.get (mapV (fun e : VarEntry FinMap => e.seek) (addCode code (newCode code baked))) p.1 = some p.2 := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    have hg := (Treap.mem_rap (newCode code baked) x.1 x.2).mp hx
    show ((addCode code (newCode code baked)).1 x.1).map (fun e : VarEntry FinMap => e.seek) = some x.2.seek
    rw [show (addCode code (newCode code baked)).1 x.1 = some x.2 from (addCode_new hg).1]
    rfl
  have hcall := Link.coleFold_call coreT armsT (Treap.empty : FinMap Noun Unit) hpaths
    ((Treap.rap (newCode code baked)).map fun p => (p.1, p.2.seek))
    ⟨mapV Ring.toNoun cole, invJu (mapV Ring.toNoun cole)⟩ cole rfl hseek
  rw [hfun] at hcall
  have hc' : coleUpdate (Treap.toNoun Treap.setNoun coreT) (Treap.toNoun Treap.setNoun armsT) (fun _ _ => false)
      ((Treap.rap (newCode code baked)).map fun p => (p.1, p.2.seek)) cole = some cole' := hc
  rw [hc', Option.map_some] at hcall
  obtain ⟨rr, hr, hrc⟩ := Option.map_eq_some_iff.mp hcall
  have hL : ((Treap.rap (newCode code baked)).map fun p => (p.1, p.2.seek)).map Prod.fst =
      (FinMap.rap (newCode code baked)).map Prod.fst := by
    rw [List.map_map]
    rfl
  rw [hL] at hr
  have hinv := fresh_fold _ _ rr (coh_inv (mapV Ring.toNoun cole)) (Link.Fast.noEmp_invJu (mapV Ring.toNoun cole))
    (rap_keys_nodupF (newCode code baked))
    (fun b hb => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      have hg := (Treap.mem_rap (newCode code baked) x.1 x.2).mp hx
      have hn := (addCode_new hg).2
      show (cole.1 x.1).map Ring.toNoun = none
      cases hcl : cole.1 x.1 with
      | none => rfl
      | some g =>
        obtain ⟨e, he⟩ := hcole _ _ hcl
        rw [hn] at he
        cases he) hr
  have hback := Link.Fast.back_eq_invJu hinv.1 hinv.2
  obtain ⟨rcall, rback⟩ := rr
  have hrc' : rcall = mapV Ring.toNoun cole' := hrc
  have hback' : rback = invJu rcall := hback
  subst hrc' hback'
  have hupd : coleUpdR (mapV (fun e : VarEntry FinMap => e.seek) (addCode code (newCode code baked))) coreT armsT
      (Treap.empty : FinMap Noun Unit) (keySetT (newCode code baked))
      ⟨mapV Ring.toNoun cole, invJu (mapV Ring.toNoun cole)⟩ =
      some ⟨mapV Ring.toNoun cole', invJu (mapV Ring.toNoun cole')⟩ := by
    have e : (Treap.rap (keySetT (newCode code baked))).map Prod.fst =
        (FinMap.rap (newCode code baked)).map Prod.fst := Link.keySetT_rap _
    rw [Link.coleUpdR_list, e]
    exact hr
  have hseekN : Treap.toNoun Cape.toNoun (mapV (fun e : VarEntry FinMap => e.seek) (addCode code (newCode code baked))) =
      (addCode code (newCode code baked)).toNoun fun e => e.seek.toNoun := Link.mapV_toNoun _ _ _
  refine tailLinkAt_of root r1 r2 r3 r4 _ codeN varsN (C (A 0) evN) _ r fl code _ baked helds held vr _ _ ?_
  intro q
  refine ⟨newCoresN rnew, _, srCores_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT,
    srJetsF_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp, ?_⟩
  · rw [← hseekN]
    exact srEnd_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ coreT armsT
      ⟨mapV Ring.toNoun cole, invJu (mapV Ring.toNoun cole)⟩
      ⟨mapV Ring.toNoun cole', invJu (mapV Ring.toNoun cole')⟩ hT hupd

end AnaR
end Compiler
end Formalization
