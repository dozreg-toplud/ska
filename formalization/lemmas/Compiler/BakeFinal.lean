import lemmas.Compiler.BakeStep
import lemmas.Compiler.RegisterFastHalts

/-!
# `+bake-graph`: the final pass, the gate, the call (track P)

* `map_mold_nil`: the bunt of `(map key value)`, for any key and value molds
  that are gates: `~` (the mold runs `(tree (pair key value))` on `~`, which
  runs neither mold, and its validator on `~`).
* `bg_finBunt`: the bunt of the sample of the final gate,
  `[[*bell *sock] *(map bell MOLD) vars]`.
* **`bg_finGate`**: the gate of the final `~(rep by bak.st)` is `finalStep`.
* **`bg_end`**: the end of the worklist (the print, then the final pass) is
  the fold of `finalStep` over `bak.st`.
* **`bg_gate`**: the gate of `+bake-graph` on `[root dat jetted vars]` is
  `bakeGraph E (bakeFuel E)` (`frozen` is `|` in this pill).
* **`bakeLinkAt_of`**: `BakeLinkAt` (`Compiler/PokeLinkRest.lean`) from the
  link of the gate `jetted` (`JetLinkAt`) and `NoAx0Dat` of the datums.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM

/-! ## The bunt of `(map key value)` -/

/-- The mold `(tree node)` on `~` is `~`, whatever the node mold. -/
theorem tree_mold_nil (ctx : Noun) : nock (C treeMold (C (A 0) ctx)) treeMold = some (A 0) := by
  rw [congrArg (nock (C treeMold _)) treeMold_eq]
  simp [nock_exec, eqCode]

theorem tree_builder_run (s c : Noun) :
    nock (C treeBuilder (C s c)) treeBuilder = some (C treeMold (C (A 0) (C treeBuilder (C s c)))) := by
  rw [congrArg (nock (C treeBuilder _)) treeBuilder_eq]
  simp [nock_exec]

theorem map_builder_run (s c : Noun) :
    nock (C mapBuilder (C s c)) mapBuilder = some (C mapMold (C (A 0) (C mapBuilder (C s c)))) := by
  rw [congrArg (nock (C mapBuilder _)) mapBuilder_eq]
  simp [nock_exec]

/-- The builder of `+pair` on two gates: the mold, its sample the two gates' samples. -/
theorem pair_builder_run (K V ks vs c : Noun) (hK : slot? 6 K = some ks) (hV : slot? 6 V = some vs) :
    nock (C pairBuilder (C (C K V) c)) pairBuilder
      = some (C pairMold (C (C ks vs) (C pairBuilder (C (C K V) c)))) := by
  rw [congrArg (nock (C pairBuilder _)) pairBuilder_eq]
  simp [nock_exec, hK, hV]

theorem tree_arm_run (c : Noun) : ∃ N, nock c treeArm = some (C treeBuilder (C N c)) := by
  have h : nock c treeArm = nock c treeArm := rfl
  conv at h => rhs; arg 2; rw [treeArm_eq]
  simp only [nock_exec] at h
  exact ⟨_, h⟩

theorem pair_arm_run (c : Noun) : ∃ N, nock c pairArm = some (C pairBuilder (C N c)) := by
  have h : nock c pairArm = nock c pairArm := rfl
  conv at h => rhs; arg 2; rw [pairArm_eq]
  simp only [nock_exec] at h
  exact ⟨_, h⟩

theorem map_arm_run (c : Noun) : ∃ N, nock c mapArm = some (C mapBuilder (C N c)) := by
  have h : nock c mapArm = nock c mapArm := rfl
  conv at h => rhs; arg 2; rw [mapArm_eq]
  simp only [nock_exec] at h
  exact ⟨_, h⟩

set_option maxHeartbeats 1000000 in
/-- **The bunt of `(map key value)`** for any two molds that are gates (the
builder of `+pair` reads their samples): `~`.  `L2` the core of `+map`, `L1`
its context with `+tree` and `+pair`. -/
theorem map_mold_nil (L2 L1 K V ks vs : Noun) (h21 : slot? 3 L2 = some L1)
    (ht : slot? armtab.«s16/tree».cax L1 = some treeArm) (hp : slot? armtab.«s16/pair».cax L1 = some pairArm)
    (hK : slot? 6 K = some ks) (hV : slot? 6 V = some vs) :
    nock (C mapMold (C (A 0) (C mapBuilder (C (C K V) L2)))) mapMold = some (A 0) := by
  obtain ⟨N1, hN1⟩ := tree_arm_run L1
  obtain ⟨N2, hN2⟩ := pair_arm_run L1
  have hpb := pair_builder_run K V ks vs L1 hK hV
  have htb := tree_builder_run (C pairMold (C (C ks vs) (C pairBuilder (C (C K V) L1)))) L1
  have htm := tree_mold_nil (C treeBuilder (C (C pairMold (C (C ks vs) (C pairBuilder (C (C K V) L1)))) L1))
  rw [congrArg (nock (C mapMold _)) mapMold_eq]
  simp [nock_exec, h21, ht, hp, hN1, hN2, hpb, htb, htm, eqCode]

/-! ## The bunt of the sample of the final gate -/

theorem bell_mold_sam : (slot? 6 bellMold).isSome = true := by kernel_rfl

set_option maxHeartbeats 1000000 in
/-- **The bunt of the sample of the final gate**, `[[*bell *sock] *(map bell MOLD) vars]`,
on any subject that holds the core of the mold `bell`, of the mold `sock`,
layer 2 and `vars` where the formula reads them. -/
theorem bg_finBunt (S varsN : Noun) (h1 : slot? 4095 S = some anaTail) (h2 : slot? 0x3fff S = some vS11)
    (h3 : slot? 0x7fffff S = some layer2) (h4 : slot? 0x3ff7 S = some varsN) :
    nock S bgFinBunt = some (C (C bellBunt (C (A 1) (A 0))) (C (A 0) varsN)) := by
  obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp bell_mold_sam
  obtain ⟨N, hN⟩ := map_arm_run layer2
  have hmb := fun V => map_builder_run (C bellMold V) layer2
  have hmm := fun vb vs vc => map_mold_nil layer2 layer1 bellMold (C vb (C vs vc)) ks vs layer2_layer1
    layer1_treeArm layer1_pairArm hks (by simp only [nock_exec])
  rw [bgFinBunt_eq]
  simp [nock_exec, h1, h2, h3, h4, anaTail_bell, bell_mold, bell_mold_bat, bell_mold_bunt, vS11_sockArm, sockArm_eq,
    sock_bunt, layer2_mapArm, hN, hmb, hmm]

/-! ## The gate of the final `rep` -/

/-- `+put:ju` on the noun of a jug. -/
theorem juPutF_toNoun (vars : FinMap Bell (FinMap Bell Unit)) (t v : Bell) :
    juPutF mugF (TKey.enc t) (TKey.enc v) (vars.toNoun FinMap.setNoun)
      = some ((Treap.put vars t (Treap.put (Treap.gut vars t Treap.empty) v ()) :
          FinMap Bell (FinMap Bell Unit)).toNoun FinMap.setNoun) := by
  unfold juPutF juGetF
  rw [FinMap.getF_toNoun]
  simp only [Option.map_some, Option.bind_some]
  rw [jug_getF, FinMap.putInF_setNoun]
  simp only [Option.bind_some]
  exact FinMap.putF_toNoun FinMap.setNoun vars t _

/-- **The gate `|=(site (res b k))`** of the `turn` over the sites, on any
subject that holds the gate `res` where the formula reads it. -/
theorem bg_turnGate (Y resS resC : Noun) (res : Bell → Sock → Option Bell)
    (hy : slot? 126 Y = some (C bgResBat (C resS resC)))
    (hres : ∀ b k, nock (C bgResBat (C (C b.toNoun k.toNoun) resC)) bgResBat = (res b k).map Bell.toNoun)
    (a : Site) : nock (C bgFgTurnGB (C (siteN a) Y)) bgFgTurnGB = (res a.1 a.2).map Bell.toNoun := by
  rw [congrArg (nock (C bgFgTurnGB _)) bgFgTurnGB_eq]
  simp [nock_exec, siteN, hy, hres]


section Final

variable {E : BEnv FinMap} {idcS idcC pb gb datB datS datC jetB jetS jetC : Noun}
  {datF : Bell → Option (FDatum FinMap)}

/-- `+silt` of a list of bells is the noun of `Treap.silt`. -/
theorem silt_bells (vs : List Bell) :
    nock (C siltBattery (C (listN (vs.map Bell.toNoun)) layer2)) siltBattery
      = some (FinMap.setNoun (Treap.silt vs : FinMap Bell Unit)) := by
  have h := gasInF_setNoun vs Treap.empty
  rw [show FinMap.setNoun (Treap.empty : FinMap Bell Unit) = A 0 from FinMap.setNoun_empty] at h
  exact silt_gate _ _ h

set_option maxHeartbeats 8000000 in
/-- **The gate of the final `~(rep by bak.st)`**, on an entry `[t s]` of
`bak.st` and the accumulator `[out vars]`, in the subject of the end with
the gate `res` pushed: `finalStep`. -/
theorem bg_finGate (H : BgHyp E datB datC jetB jetC datF) (resS qsN qN frN idcN pb gb rootN jetN : Noun)
    (st : BSt FinMap) (t : Bell) (s : Sock) (out : FinMap Bell (VarEntry FinMap))
    (vars : FinMap Bell (FinMap Bell Unit)) :
    nock (C bgFinGB (C (C (C t.toNoun s.toNoun) (C (out.toNoun varEntryNoun) (vars.toNoun FinMap.setNoun)))
        (C (C bgResBat (C resS (bgW bgWork qsN qN (bstN st) frN idcN pb
            (bgG0 gb rootN (C datB (C datS datC)) jetN (E.vars.toNoun FinMap.setNoun)))))
          (bgW bgWork qsN qN (bstN st) frN idcN pb
            (bgG0 gb rootN (C datB (C datS datC)) jetN (E.vars.toNoun FinMap.setNoun)))))) bgFinGB
      = (finalStep E st (some (out, vars)) (t, s)).map fun r =>
          C (r.1.toNoun varEntryNoun) (r.2.toNoun FinMap.setNoun) := by
  obtain ⟨bak, fix, sout, inn, evals, grew⟩ := st
  have hres : ∀ b k, nock (C bgResBat (C (C b.toNoun k.toNoun) (bgW bgWork qsN qN
      (bstN ⟨bak, fix, sout, inn, evals, grew⟩) frN idcN pb
      (bgG0 gb rootN (C datB (C datS datC)) jetN (E.vars.toNoun FinMap.setNoun))))) bgResBat
      = (bakeRes E ⟨bak, fix, sout, inn, evals, grew⟩ b k).map Bell.toNoun :=
    fun b k => bg_res bgWork qsN qN _ frN idcN pb gb rootN (C datB (C datS datC)) jetN E
      ⟨bak, fix, sout, inn, evals, grew⟩ b k
  have hdt := H.dat t
  have hk := fun d hd => know_gate E.dat (bakeRes E ⟨bak, fix, sout, inn, evals, grew⟩) (C datB (C datS datC))
    (C bgResBat (C resS (bgW bgWork qsN qN (bstN ⟨bak, fix, sout, inn, evals, grew⟩) frN idcN pb
      (bgG0 gb rootN (C datB (C datS datC)) jetN (E.vars.toNoun FinMap.setNoun))))) d.nomm s
    (H.kw (bakeRes E ⟨bak, fix, sout, inn, evals, grew⟩) bgResBat resS _ hres s.toNoun t d hd)
  have hturn := fun Y hy sites => turn_gate_mapT siteN Bell.toNoun layer2 homoIn_layer2 bgFgTurnGB
    (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 1) (A 0))) Y
    (fun a : Site => bakeRes E ⟨bak, fix, sout, inn, evals, grew⟩ a.1 a.2) sites
    (fun a _ => bg_turnGate Y resS _ (bakeRes E ⟨bak, fix, sout, inn, evals, grew⟩) hy hres a)
  have hput := fun e => by_put_toNoun varEntryNoun out (⟨s, t.fol⟩ : Bell) e
  have hju := ju_put_gate (mug := mugF) layer2 juIn_layer2' (TKey.enc t) (TKey.enc (⟨s, t.fol⟩ : Bell))
    (vars.toNoun FinMap.setNoun) _ (juPutF_toNoun vars t ⟨s, t.fol⟩)
  have hc : ∀ b : Bell, (TKey.enc b : Noun) = C b.less.toNoun b.fol := fun _ => rfl
  rw [hc] at hju
  unfold finalStep
  simp only [Option.bind_some]
  rw [H.datEq t, H.fold]
  rw [congrArg (nock (C bgFinGB _)) bgFinGB_eq, bgFgNeed_eq, bgFgKnow_eq, bgFgOut_eq, bgFgVars_eq]
  rcases hdf : datF t with _ | d <;> rw [hdf] at hdt
  · simp only [bstN, bgW, bgG0, Bell.toNoun] at hdt ⊢
    simp [nock_exec, need.arm_at, need_gate_nil, hdt, unitNoun]
  have hkd := hk d hdf
  simp only [unitNoun] at hdt
  rcases hkn : know true d.nomm s E.dat (bakeRes E ⟨bak, fix, sout, inn, evals, grew⟩) with _ | ⟨nomm, sites⟩ <;>
    rw [hkn] at hkd
  · simp only [bstN, bgW, bgG0, Bell.toNoun, FDatum.toNoun] at hdt hkd ⊢
    simp [nock_exec, need.arm_at, hdt, FDatum.core, ana_kwArm, kwArm_eq, hkd, hkn]
  have ht := hturn (C (C s.toNoun t.fol) (C (C nomm.toNoun (listN (sites.map siteN))) (C d.toNoun
    (C bgFinGB (C (C (C t.toNoun s.toNoun) (C (out.toNoun varEntryNoun) (vars.toNoun FinMap.setNoun)))
      (C (C bgResBat (C resS (bgW bgWork qsN qN (bstN ⟨bak, fix, sout, inn, evals, grew⟩) frN idcN pb
          (bgG0 gb rootN (C datB (C datS datC)) jetN (E.vars.toNoun FinMap.setNoun)))))
        (bgW bgWork qsN qN (bstN ⟨bak, fix, sout, inn, evals, grew⟩) frN idcN pb
          (bgG0 gb rootN (C datB (C datS datC)) jetN (E.vars.toNoun FinMap.setNoun))))))))) (by simp only [nock_exec])
    sites
  rcases hm : sites.mapM (fun a : Site => bakeRes E ⟨bak, fix, sout, inn, evals, grew⟩ a.1 a.2) with _ | vs <;>
    rw [hm] at ht
  · simp only [bstN, bgW, bgG0, Bell.toNoun, FDatum.toNoun] at hdt hkd ht ⊢
    simp [nock_exec, need.arm_at, hdt, FDatum.core, ana_kwArm, kwArm_eq, hkd, hkn, turn.arm_at, turn_arm, ht, hm,
      silt_arm_at, silt_arm]
  · have hsl := silt_bells vs
    have hp := hput ⟨nomm, Treap.silt vs, d.seek⟩
    simp only [varEntryNoun] at hp
    simp only [bstN, bgW, bgG0, Bell.toNoun, FDatum.toNoun, hc] at hdt hkd ht hp hju ⊢
    simp [nock_exec, need.arm_at, hdt, FDatum.core, ana_kwArm, kwArm_eq, hkd, hkn, turn.arm_at, turn_arm, ht, hm,
      silt_arm_at, silt_arm, hsl, by.arm_at, by_arm, by.put.arm_at, put_arm, hp, ju.arm_at, ju_arm, ju.put.arm_at,
      ju_put_arm, hju]
    rfl

end Final

end Compiler
end Formalization
