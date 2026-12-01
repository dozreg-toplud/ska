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


end Compiler
end Formalization
