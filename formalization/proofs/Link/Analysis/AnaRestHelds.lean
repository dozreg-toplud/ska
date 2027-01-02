import proofs.Link.Analysis.AnaRestSeek
import proofs.Link.Analysis.HeldGraphLink
import proofs.Link.Library.MapOps
import proofs.Link.Library.LibPill
import proofs.Link.State.PokeArm
import proofs.generated.Link.Held.SecondFact

/-!
# The held pass in `spRest`: the push `helds` and the write of `held.lon`

    =/  helds=(map bell [hel=cape fre=cape])  (held-graph root-bell baked)
    ...
    =.  held.lon
      %-  ~(rep by new-code)
      |=  [[b=bell *] acc=_held.lon]
      =/  h=[hel=cape fre=cape]  (~(gut by helds) b [| |])
      ?:  ?=(@ hel.h)  acc
      (~(put by acc) b h)

* **`heldsLinkAt`** (`HeldsLinkAt`, push 7): the call of `+held-graph` (arm 683 of `ana`, under `~% %held-graph`) on
  `root-bell` and `baked` returns the noun of the model's `heldGraph`, by the generated second fact of table `Held`;
* **`srHeld_run`** (push 14): the write of `held.lon` is `Held.heldAdd`.
-/

namespace Formalization
/-! The declarations are in the namespace `AnaR`. -/

namespace Compiler
namespace AnaR

set_option maxRecDepth 100000

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM SkaModel.Frame
open Formalization.SkaModel.Glue (libP)

/-! ## The gate `+held-graph` at the pill's core -/

/-- The arm `+held-graph` of the compiler's core `ana`. -/
noncomputable def hgArm : Noun := (slot? 10927 ana).getD (A 0)
/-- The bunt of the sample of its gate. -/
noncomputable def hgSam : Noun := (slot? 53 hgArm).getD (A 0)
/-- The battery of its gate. -/
noncomputable def hgFol : Noun := (slot? 109 hgArm).getD (A 0)
/-- The clue of its hint `~%  %held-graph  ..ride  ~`. -/
noncomputable def hgClue : Noun := (slot? 123 hgArm).getD (A 0)

theorem ana_hgArm : slot? 10927 ana = some hgArm := by kernel_rfl

theorem hgArm_eq : hgArm = C (A 7) (C (C (A 8) (C (C (A 1) hgSam) (C (C (A 1) hgFol) (C (A 0) (A 1)))))
    (C (A 11) (C (C (A 0x74736166) (C (A 1) hgClue)) (C (A 0) (A 1))))) := by kernel_rfl

/-- The battery of the gate of `+held-graph` is the formula of row 12 of table `Held`. -/
theorem hgFol_fol12 : hgFol = Link.Gen.Held.formula12 := by kernel_rfl

/-- The arm builds its gate (the hint is a constant clue). -/
theorem hgArm_run (d : Noun) : nock d hgArm = some (C hgFol (C hgSam d)) := by
  rw [hgArm_eq]
  generalize hgFol = B
  generalize hgSam = U
  generalize hgClue = Knowledge
  simp [nock_exec]

/-- The pill's core `ana` fits what the bell of `+held-graph` knows of its context. -/
theorem fits_ana_hg : Link.fits Link.Gen.Held.store Link.Gen.Held.held_graph_context ana := by
  prove_fits_constant

section Helds

variable (root : Ident) (r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN : Noun)
  (gr : Callgraph FinMap × Noun)
  (r : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Noun)

set_option maxHeartbeats 1000000 in
/-- **`HeldsLinkAt` is a theorem** (push 7): where the model's `heldGraph` returns `helds`, the pill returns its noun. -/
theorem heldsLinkAt (baked : FinMap Bell (VarEntry FinMap)) (vr : Noun) (n : Nat)
    (helds : FinMap Bell (Cape × Cape))
    (h : Held.heldGraph ⟨r.2.2.2.1.less, root.2⟩ baked n = some helds) :
    HeldsLinkAt root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r baked vr (helds.toNoun heldNoun) := by
  have hk : nock (C hgFol (C (C (srRootN root r) (baked.toNoun varEntryNoun)) ana)) hgFol =
      some (helds.toNoun heldNoun) := by
    rw [hgFol_fol12]
    exact nock_of_minkR (Link.Gen.Held.«s8/held-graph».link libP fits_ana_hg n _ baked (by kernel_rfl)
      ana_layer2_slot helds h (A 0) [])
  unfold HeldsLinkAt srHelds
  simp [srSp, srS3x, srS0, spAfter, spT0, nock_exec, ana_hgArm, hgArm_run, hk]

end Helds

/-! ## The write of `held.lon` -/

/-- The bunt `[*bell ~]` of the gate of push 14. -/
def srHeldBuntH : Noun :=
  C (C (A 7) (C (C (A 9) (C (A 766) (C (A 0) (A 0x3ffff)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 1) (A 0))

/-- The lookup `(~(gut by helds) b [| |])`. -/
def srHeldGut : Noun :=
  C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7fffffff)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 254))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1) (A 1))))))) (C (A 0) (A 2)))))))

/-- The battery of the gate of push 14. -/
def srHeldGB : Noun :=
  C (A 8) (C srHeldGut (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0xffffffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 61))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 120)) (C (A 0) (A 6)))) (C (A 0) (A 2))))))))))))

theorem srHeld_eq : srHeld =
    C (A 10) (C (C (A 0x1fffebe) (C (A 8) (C srTailDoor (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3))
      (C (A 8) (C (C srHeldBuntH (C (A 0) (A 0x1fffebe))) (C (C (A 1) srHeldGB) (C (A 0) (A 1)))))))) (C (A 0) (A 2)))))))))
      (C (A 0) (A 1))) := rfl

/-- The value of the bunt, on the pill. -/
noncomputable def srHeldBuntV : Noun :=
  (evalFuel 3000 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (srS3x (A 0) (srSk (A 0) (A 0) (A 0) (A 0) (A 0) (A 0)) (A 0)))))))
    srHeldBuntH).getD (A 0)

theorem heldBunt_run (nco q ncN hlN bkN g0 rN a b c d e f : Noun) :
    nock (C nco (C q (C ncN (C hlN (C bkN (srS3x g0 (srSk a b c d e f) rN)))))) srHeldBuntH = some srHeldBuntV :=
  nock_of_evalFuel (fuel := 3000) (by kernel_rfl)

theorem nock_heldBunt_pair (s g : Noun) :
    nock s (C srHeldBuntH g) = (nock s srHeldBuntH).bind fun a => (nock s g).bind fun b => some (C a b) :=
  nock_pair_of s srHeldBuntH g ⟨_, _, rfl⟩

/-- The gate of `Held.heldAdd` at a bell. -/
noncomputable def heldPut (helds : FinMap Bell (Cape × Cape)) (b : Bell) (s : FinMap Bell (Cape × Cape)) :
    FinMap Bell (Cape × Cape) :=
  match Treap.gut helds b (Cape.no, Cape.no) with
  | (Cape.cell h t, f) => Treap.put s b (Cape.cell h t, f)
  | _ => s

/-- The step of the write, on a node noun of `new-code`. -/
noncomputable def heldF (helds : FinMap Bell (Cape × Cape)) (nc : FinMap Bell (VarEntry FinMap)) (x : Noun)
    (s : FinMap Bell (Cape × Cape)) : FinMap Bell (Cape × Cape) :=
  match FinMap.entry nc x with
  | some e => heldPut helds e.1 s
  | none => s

theorem heldF_foldl (helds : FinMap Bell (Cape × Cape)) (nc : FinMap Bell (VarEntry FinMap)) :
    ∀ (L : List (Bell × VarEntry FinMap)), (∀ e ∈ L, nc.1 e.1 = some e.2) → ∀ s,
    (L.map fun e => C (TKey.enc e.1) (varEntryNoun e.2)).foldl (fun s x => heldF helds nc x s) s
      = L.foldl (fun acc e => heldPut helds e.1 acc) s
  | [], _, _ => rfl
  | e :: L, h, s => by
    have he := h e List.mem_cons_self
    simp only [List.map_cons, List.foldl_cons]
    have : heldF helds nc (C (TKey.enc e.1) (varEntryNoun e.2)) s = heldPut helds e.1 s := by
      simp [heldF, FinMap.entry, FinMap.decode?_enc, he]
    rw [this]
    exact heldF_foldl helds nc L (fun e' he' => h e' (List.mem_cons_of_mem _ he')) _

section Tail

set_option maxHeartbeats 2000000 in
/-- **The gate of the write of `held.lon`** on a node `[k v]` of `new-code`. -/
theorem held_gate (helds : FinMap Bell (Cape × Cape)) (nco q ncN bkN g0 rN a b c d e e0 J mN cN caN vN lN sN hN w : Noun)
    (k : Bell) (s : FinMap Bell (Cape × Cape)) :
    nock (C srHeldGB (C (C (C (TKey.enc k) w) (s.toNoun heldNoun))
        (srTS nco q ncN (helds.toNoun heldNoun) bkN g0 rN a b c d e e0 J mN cN caN vN lN sN hN))) srHeldGB
      = some ((heldPut helds k s).toNoun heldNoun) := by
  have hg : nock (C by.gut.battery (C (C (TKey.enc k) (C (A 1) (A 1))) (C by.battery (C (helds.toNoun heldNoun) layer2))))
      by.gut.battery = some (heldNoun (Treap.gut helds k (Cape.no, Cape.no))) := by
    have h := nock_of_minkR (Link.gutByT_link libP heldNoun helds k (heldNoun (Cape.no, Cape.no)) (A 0) [])
    rw [Link.gutT_enc] at h
    exact h
  have hgut : nock (C srHeldGB (C (C (C (TKey.enc k) w) (s.toNoun heldNoun))
        (srTS nco q ncN (helds.toNoun heldNoun) bkN g0 rN a b c d e e0 J mN cN caN vN lN sN hN))) srHeldGut
      = some (heldNoun (Treap.gut helds k (Cape.no, Cape.no))) := by
    unfold srHeldGut
    simp [srTS, srS3x, srSk, srSam, nock_exec, ana_layer2_slot, by.arm_at, by_arm, by.gut.arm_at, gut_arm, hg]
  conv => lhs; arg 2; unfold srHeldGB
  rw [nock_op8, hgut, Option.bind_some]
  unfold heldPut
  generalize Treap.gut helds k (Cape.no, Cape.no) = p
  obtain ⟨hh, ff⟩ := p
  cases hh with
  | yes => simp [heldNoun, Cape.toNoun, nock_exec]
  | no => simp [heldNoun, Cape.toNoun, nock_exec]
  | cell x y =>
    have hput := put_gate (mug := mugF) layer2 gorIn_morIn_layer2 (TKey.enc k) (heldNoun (Cape.cell x y, ff))
      (s.toNoun heldNoun) _ (FinMap.putF_toNoun heldNoun s k (Cape.cell x y, ff))
    simp only [heldNoun, Cape.toNoun] at hput ⊢
    simp [srTS, srS3x, srSk, srSam, nock_exec, ana_layer2_slot, by.arm_at, by_arm, by.put.arm_at, put_arm, hput]
    rfl

set_option maxHeartbeats 2000000 in
/-- **The write of `held.lon`** (push 14): `~(rep by new-code)` with the gate above writes `Held.heldAdd`. -/
theorem srHeld_run (helds held : FinMap Bell (Cape × Cape)) (nc : FinMap Bell (VarEntry FinMap))
    (nco q bkN g0 rN a b c d e e0 J mN cN caN vN sN hN : Noun) :
    nock (srTS nco q (nc.toNoun varEntryNoun) (helds.toNoun heldNoun) bkN g0 rN a b c d e e0 J mN cN caN vN
        (held.toNoun heldNoun) sN hN) srHeld
      = some (srTS nco q (nc.toNoun varEntryNoun) (helds.toNoun heldNoun) bkN g0 rN a b c d e e0 J mN cN caN vN
        ((Held.heldAdd helds nc held).toNoun heldNoun) sN hN) := by
  have hb := heldBunt_run nco q (nc.toNoun varEntryNoun) (helds.toNoun heldNoun) bkN g0 rN a b c d e
    (srSam e0 J mN cN caN vN (held.toNoun heldNoun) sN hN)
  have hr := rep_gate_on (fun s : FinMap Bell (Cape × Cape) => s.toNoun heldNoun) (heldF helds nc)
    by.battery layer2 srHeldGB srHeldBuntV
    (srTS nco q (nc.toNoun varEntryNoun) (helds.toNoun heldNoun) bkN g0 rN a b c d e e0 J mN cN caN vN
      (held.toNoun heldNoun) sN hN)
    (nc.toNoun varEntryNoun) (Tree.of_isMap (FinMap.isMap_toNoun varEntryNoun nc)) held ?hf
  · rw [FinMap.preorder_toNoun, heldF_foldl helds nc _ (fun e he => (FinMap.mem_rap nc e.1 e.2).1 he)] at hr
    have ha : (FinMap.rap nc).foldl (fun acc e => heldPut helds e.1 acc) held = Held.heldAdd helds nc held := rfl
    rw [ha] at hr
    simp only [srTS, srS3x, srSk, srSam] at hr hb
    rw [srHeld_eq]
    unfold srTailDoor
    simp [srTS, srS3x, srSk, srSam, nock_exec, ana_layer2_slot, by.arm_at, by_arm, by.rep.arm_at, rep_arm,
      nock_heldBunt_pair, hb, hr]
  · intro x hx s
    rw [FinMap.preorder_toNoun] at hx
    obtain ⟨⟨k, v⟩, hm, rfl⟩ := List.mem_map.1 hx
    have hkv := (FinMap.mem_rap nc k v).1 hm
    have : heldF helds nc (C (TKey.enc k) (varEntryNoun v)) s = heldPut helds k s := by
      simp [heldF, FinMap.entry, FinMap.decode?_enc, hkv]
    rw [this]
    exact held_gate helds nco q _ bkN g0 rN a b c d e e0 J mN cN caN vN _ sN hN _ k s

end Tail

end AnaR
end Compiler
end Formalization
