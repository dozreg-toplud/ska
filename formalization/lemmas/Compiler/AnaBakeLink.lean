import lemmas.Compiler.AnaBakeCut

/-!
# `+bake-graph`, linked piece by piece (track P)

The pill's `+bake-graph` against the model `bakeGraph` (`Ska/BakeGraph.lean`),
on the cut of `Compiler/BakeCut.lean`.  Each piece is its own lemma against
the model's function:

* `bg_pkGate`: the gate of the `~(rep in ..)` of `pick` is `pickGate`;
* `bg_pick`: the gate `pick`, built by the gate of `+bake-graph` on any
  sample whose `vars` is the noun of a jug, is `pick`;
* `nmBat_run`, `nm_run`: `+norm-sock` is `normSockH`;
* `bg_res`: the gate `res` of the final pass is `bakeRes`.

The touched gate and its roll are in `Compiler/BakeTouch.lean`, `+know` in
`Compiler/BakeKnow.lean`, the step and the worklist in `Compiler/BakeStep.lean`,
the final pass, the gate and `BakeLinkAt` (from `JetLinkAt`) in
`Compiler/BakeFinal.lean`.
-/

namespace Formalization
/-! PORT (track BAKE, 2026-12-24): the text of `lemmas/Compiler/BakeLink.lean` with its imports of the old compile
side dropped (`AnaBakeBase.lean` restates what it read from them), its imports of the old bake modules replaced by
the ported copies, and the declarations in the namespace `AnaR`. -/

namespace Compiler
namespace AnaR

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM

/-! ## `pick` -/

/-- **The gate of the `~(rep in ..)` of `pick`** on a variant `v` and the
best so far, in the gate `pick` slammed on `[c k]`: `pickGate`. -/
theorem bg_pkGate (X cN gb sam : Noun) (k : Sock) (v : Bell) (best : Option Bell) :
    nock (C bgPkGB (C (C v.toNoun (unitNoun Bell.toNoun best)) (C X (C (C cN k.toNoun) (C gb (C sam ana))))))
      bgPkGB = (pickGate k (some best) v).map (unitNoun Bell.toNoun) := by
  rw [bgPkGB_eq, bgPgFit_eq, bgPgMore_eq]
  unfold pickGate
  cases h1 : So.huge v.less k with
  | none =>
    simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
      so_huge_gate, Bell.toNoun, h1]
  | some b1 =>
    cases b1 with
    | false =>
      simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
        so_huge_gate, Bell.toNoun, h1, loob]
    | true =>
      cases best with
      | none =>
        simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
          so_huge_gate, Bell.toNoun, h1, loob, unitNoun]
      | some u =>
        cases h2 : So.huge u.less v.less with
        | none =>
          simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
            so_huge_gate, Bell.toNoun, h1, h2, loob, unitNoun]
        | some b2 =>
          cases b2 <;>
          simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
            so_huge_gate, Bell.toNoun, h1, h2, loob, unitNoun]

/-- A fold of a gate that may crash, over an accumulator that may have
crashed, is the monadic fold. -/
theorem foldl_bind_eq_foldlM {α σ : Type} (g : σ → α → Option σ) :
    ∀ (l : List α) (s : σ), l.foldl (fun acc x => acc.bind fun s => g s x) (some s) = l.foldlM g s
  | [], _ => rfl
  | x :: l, s => by
    simp only [List.foldl_cons, List.foldlM_cons, Option.bind_some]
    cases h : g s x with
    | none =>
      simp only [Option.bind_none, Option.bind_eq_bind]
      induction l with
      | nil => rfl
      | cons y l ih => simpa using ih
    | some t => simpa using foldl_bind_eq_foldlM g l t

/-- The set under `c` in the noun of a jug: the noun of `gut .. ~`. -/
theorem jug_getF (vars : FinMap Bell (FinMap Bell Unit)) (c : Bell) :
    unUnit (unitNoun FinMap.setNoun (FinMap.get vars c)) = (Treap.gut vars c Treap.empty : FinMap Bell Unit).setNoun := by
  have e : (Treap.gut vars c Treap.empty : FinMap Bell Unit) = (FinMap.get vars c).getD FinMap.empty := rfl
  rw [e]
  cases FinMap.get vars c with
  | none => simp [unitNoun, unUnit, FinMap.setNoun_empty]
  | some s => simp [unitNoun, unUnit]

set_option maxHeartbeats 1000000 in
/-- **The gate `pick`** of `+bake-graph`, slammed on a code bell `c` and a
subject `k`, in the gate of `+bake-graph` on a sample whose `vars` is the
noun of the jug: `pick`. -/
theorem bg_pick (gb rootN datN jetN : Noun) (vars : FinMap Bell (FinMap Bell Unit)) (c : Bell) (k : Sock) :
    nock (C bgPickBat (C (C c.toNoun k.toNoun)
        (C gb (C (C rootN (C datN (C jetN (vars.toNoun FinMap.setNoun)))) ana)))) bgPickBat
      = (Bake.pick vars c k).map (unitNoun Bell.toNoun) := by
  have hget := ju_get_gate (mug := mugF) layer2 juIn_layer2 ju.battery (TKey.enc c)
    (vars.toNoun FinMap.setNoun) _ (FinMap.getF_toNoun FinMap.setNoun vars c)
  rw [jug_getF] at hget
  have hrep := rep_gate_list (fun v : Bell => TKey.enc v) (unitNoun Bell.toNoun)
    (fun v best => pickGate k (some best) v) in.battery layer2 bgPkGB
    (C (C (A 1) (A 0)) (C (A 0) (A 0)))
    (C bgPickBat (C (C c.toNoun k.toNoun) (C gb (C (C rootN (C datN (C jetN (vars.toNoun FinMap.setNoun)))) ana))))
    (Treap.gut vars c Treap.empty : FinMap Bell Unit).setNoun
    (Tree.of_isSet (FinMap.isSet_setNoun _))
    ((FinMap.rap (Treap.gut vars c Treap.empty : FinMap Bell Unit)).map Prod.fst)
    (by rw [FinMap.preorder_setNoun', List.map_map]; rfl) none
    (fun v _ best => bg_pkGate _ _ _ _ k v best)
  unfold Bake.pick
  rw [congrArg (nock (C bgPickBat _)) bgPickBat_eq, bgPkFit_eq, bgPkDoor_eq, bgPkGet_eq]
  have hfold : ((Treap.rap (Treap.gut vars c Treap.empty : FinMap Bell Unit)).map Prod.fst).foldl (pickGate k) (some none)
      = ((FinMap.rap (Treap.gut vars c Treap.empty : FinMap Bell Unit)).map Prod.fst).foldlM
          (fun best v => pickGate k (some best) v) none := by
    rw [← foldl_bind_eq_foldlM]
    congr 1
  rw [hfold]
  have hc : (TKey.enc c : Noun) = c.toNoun := rfl
  rw [hc] at hget
  cases h1 : So.huge c.less k with
  | none =>
    simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
      so_huge_gate, Bell.toNoun, h1]
  | some b1 =>
    cases b1 with
    | false =>
      simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
        so_huge_gate, Bell.toNoun, h1, loob, unitNoun]
    | true =>
      simp only [unitNoun] at hrep
      simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
        so_huge_gate, h1, loob, ana_l2, in_arm, in.arm_at, in.rep.arm_at, rep_arm, ju_arm, ju.arm_at,
        ju.get.arm_at, ju_get_arm, hget, hrep]

/-! ## `+norm-sock` -/

/-- **`+norm-sock` on a sock that is a cell is `normCD`**, a crash where a
cell of the cape lies over an atom: induction on the cape, the two recursive
calls on the halves (the `~+` is a hint). -/
theorem nmBat_mk (X : Noun) : ∀ (c : Cape) (d : Noun),
    nock (C nmBat (C (C c.toNoun d) X)) nmBat = (Bake.normCD c d).map fun p => C p.1.toNoun p.2
  | Cape.yes, d => by
    rw [congrArg (nock (C nmBat _)) nmBat_eq]; simp [nock_exec, Cape.toNoun, Bake.normCD]
  | Cape.no, d => by
    rw [congrArg (nock (C nmBat _)) nmBat_eq]; simp [nock_exec, Cape.toNoun, Bake.normCD]
  | Cape.cell c1 c2, Noun.atom a => by
    rw [congrArg (nock (C nmBat _)) nmBat_eq]; simp [nock_exec, Cape.toNoun, Bake.normCD]
  | Cape.cell c1 c2, Noun.cell d1 d2 => by
    have e1 := nmBat_mk X c1 d1
    have e2 := nmBat_mk X c2 d2
    rw [congrArg (nock (C nmBat _)) nmBat_eq]
    rcases h1 : Bake.normCD c1 d1 with _ | ⟨cl, dl⟩
    · rw [h1] at e1
      simp [nock_exec, Cape.toNoun, Bake.normCD, e1, h1]
    rcases h2 : Bake.normCD c2 d2 with _ | ⟨cr, dr⟩
    · rw [h1] at e1; rw [h2] at e2
      simp [nock_exec, Cape.toNoun, Bake.normCD, e1, e2, h1, h2]
    rw [h1] at e1; rw [h2] at e2
    rcases cl with _ | _ | ⟨_, _⟩ <;> rcases cr with _ | _ | ⟨_, _⟩ <;>
      simp [nock_exec, Cape.toNoun, Bake.normCD, e1, e2, h1, h2]

/-- **The gate `+norm-sock`** slammed on a sock, in any context: `normSockH`. -/
theorem nmBat_run (X : Noun) (s : Sock) :
    nock (C nmBat (C s.toNoun X)) nmBat = (normSockH s).map Sock.toNoun := by
  cases s with
  | void => rw [congrArg (nock (C nmBat _)) nmBat_eq]; simp [nock_exec, Sock.toNoun, normSockH, Tag.void]
  | mk c d =>
    simp only [Sock.toNoun, normSockH, Option.map_map]
    rw [nmBat_mk]
    rfl

/-- The arm `+norm-sock` builds its gate (under `~%`). -/
theorem nm_arm (c : Noun) : nock c nmArm = some (C nmBat (C (C (A 1) (A 0)) c)) := by
  rw [nmArm_eq]; simp [nock_exec]

/-! ## `+uni-sock` -/

/-- The arm `+uni-sock` builds its gate (under `~%`). -/
theorem us_arm (c : Noun) : nock c usArm = some (C usBat (C (C (C (A 1) (A 0)) (C (A 1) (A 0))) c)) := by
  rw [usArm_eq]; simp [nock_exec]

set_option maxHeartbeats 2000000 in
/-- **The gate `+uni-sock`** slammed on two socks, in `ana`: `uniSock` (the
`~+` is a hint; `all:ca`, `hed:so`, `tel:so`, `knit:so` are the library's). -/
theorem usBat_run : ∀ (n : Nat) (a b : Sock), So.depth a + So.depth b < n →
    nock (C usBat (C (C a.toNoun b.toNoun) ana)) usBat = some (uniSock a b).toNoun := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
  intro a b hn
  rw [uniSock.eq_def]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, congrArg (nock (C usBat _)) usBat_eq]
    simp [nock_exec]
  rw [if_neg hab]
  have h5 : eqCode a.toNoun b.toNoun = A 1 := by
    unfold eqCode; rw [if_neg fun h => hab (Sock.toNoun_inj _ _ h)]
  rcases a with _ | ⟨c1, d1⟩ <;> rcases b with _ | ⟨c2, d2⟩
  · exact absurd rfl hab
  · rw [congrArg (nock (C usBat _)) usBat_eq]
    simp only [Sock.toNoun] at h5 ⊢
    simp [nock_exec, h5, Tag.void]
  · rw [congrArg (nock (C usBat _)) usBat_eq]
    simp only [Sock.toNoun] at h5 ⊢
    simp [nock_exec, h5, Tag.void]
  have tm : ∀ (c : Cape) (d : Noun), (Sock.mk c d).toNoun = C c.toNoun d := fun _ _ => rfl
  simp only [tm] at h5 ⊢
  have a1 := ca_all_gate (C ca.battery lib) c1
  have a2 := ca_all_gate (C ca.battery lib) c2
  by_cases h1 : Ca.all c1 = true
  · rw [congrArg (nock (C usBat _)) usBat_eq]
    rw [h1] at a1
    simp [nock_exec, h5, Tag.void, tm, knit_anno.lib.arm_at, ca.lib.arm_at, ca_lib_arm,
      ca.all.arm_at, ca_all_arm, a1, h1, loob]
  by_cases h2 : Ca.all c2 = true
  · rw [congrArg (nock (C usBat _)) usBat_eq]
    rw [Bool.not_eq_true] at h1
    rw [h1] at a1; rw [h2] at a2
    simp [nock_exec, h5, Tag.void, tm, knit_anno.lib.arm_at, ca.lib.arm_at, ca_lib_arm,
      ca.all.arm_at, ca_all_arm, a1, a2, h1, h2, loob]
  rw [Bool.not_eq_true] at h1 h2
  rw [h1] at a1; rw [h2] at a2
  rcases c1 with _ | _ | ⟨ah, aT⟩
  · exact absurd h1 (by simp [Ca.all])
  · rw [congrArg (nock (C usBat _)) usBat_eq]
    simp only [Cape.toNoun] at h5 a1
    simp [nock_exec, h5, Tag.void, tm, knit_anno.lib.arm_at, ca.lib.arm_at, ca_lib_arm,
      ca.all.arm_at, ca_all_arm, a1, a2, h1, h2, loob, Cape.toNoun]
  rcases c2 with _ | _ | ⟨bh, bT⟩
  · exact absurd h2 (by simp [Ca.all])
  · rw [congrArg (nock (C usBat _)) usBat_eq]
    simp only [Cape.toNoun] at h5 a1 a2
    simp [nock_exec, h5, Tag.void, tm, knit_anno.lib.arm_at, ca.lib.arm_at, ca_lib_arm,
      ca.all.arm_at, ca_all_arm, a1, a2, h1, h2, loob, Cape.toNoun]
  have e1 := So.depth_hed_lt (ch := ah) (ct := aT) (d := d1)
  have e2 := So.depth_hed_lt (ch := bh) (ct := bT) (d := d2)
  have e3 := So.depth_tel_lt (ch := ah) (ct := aT) (d := d1)
  have e4 := So.depth_tel_lt (ch := bh) (ct := bT) (d := d2)
  have i1 := ih (So.hed (Sock.mk (Cape.cell ah aT) d1)) (So.hed (Sock.mk (Cape.cell bh bT) d2)) (by omega)
  have i2 := ih (So.tel (Sock.mk (Cape.cell ah aT) d1)) (So.tel (Sock.mk (Cape.cell bh bT) d2)) (by omega)
  have g1 := so_hed_gate (C so.battery lib) (Sock.mk (Cape.cell ah aT) d1)
  have g2 := so_hed_gate (C so.battery lib) (Sock.mk (Cape.cell bh bT) d2)
  have g3 := so_tel_gate (C so.battery lib) (Sock.mk (Cape.cell ah aT) d1)
  have g4 := so_tel_gate (C so.battery lib) (Sock.mk (Cape.cell bh bT) d2)
  have gk := so_knit_pill (uniSock (So.hed (Sock.mk (Cape.cell ah aT) d1)) (So.hed (Sock.mk (Cape.cell bh bT) d2)))
    (uniSock (So.tel (Sock.mk (Cape.cell ah aT) d1)) (So.tel (Sock.mk (Cape.cell bh bT) d2)))
  simp only [tm, Cape.toNoun] at g1 g2 g3 g4 h5 a1 a2
  simp only [h1, h2, Bool.false_eq_true, if_false, reduceCtorEq]
  rw [congrArg (nock (C usBat _)) usBat_eq]
  simp [nock_exec, h5, Tag.void, tm, knit_anno.lib.arm_at, ca.lib.arm_at, ca_lib_arm,
    ca.all.arm_at, ca_all_arm, a1, a2, loob, Cape.toNoun, so.lib.arm_at, so_lib_arm,
    so.hed.arm_at, so_hed_arm, so.tel.arm_at, so_tel_arm, so.knit.arm_at, so_knit_arm, g1, g2, g3, g4,
    i1, i2, gk]

/-! ## The subject of the worklist -/

/-- The gate of `+bake-graph` on its sample: the subject `pick`, `idc` and
the worklist are built on (`gb` its battery). -/
def bgG0 (gb rootN datN jetN varsN : Noun) : Noun := C gb (C (C rootN (C datN (C jetN varsN))) ana)

/-- The subject of the worklist `|-`: `[work qs q st frozen idc pick gate]`,
with the state `[bak fix out inn evals grew]`. -/
def bgW (wb qsN qN stN frN idcN pb g0 : Noun) : Noun :=
  C wb (C qsN (C qN (C stN (C frN (C idcN (C (C bgPickBat (C pb g0)) g0))))))

/-- The noun of the lists `new` holds: what the sites of a callee know. -/
noncomputable def socksN (ks : List Sock) : Noun := listNoun Sock.toNoun ks

set_option maxHeartbeats 2000000 in
/-- **The gate `res` of the final pass**, slammed on a site `[c k]` in the
subject of the worklist: an existing variant `pick` finds, or the bake of
`c` (a crash if it has none): `bakeRes`. -/
theorem bg_res (wb qsN qN stR frN idcN pb gb rootN datN jetN : Noun) (E : BEnv FinMap) (st : BSt FinMap)
    (c : Bell) (k : Sock) :
    nock (C bgResBat (C (C c.toNoun k.toNoun)
        (bgW wb qsN qN (C (st.bak.toNoun Sock.toNoun) stR) frN idcN pb
          (bgG0 gb rootN datN jetN (E.vars.toNoun FinMap.setNoun))))) bgResBat
      = (bakeRes E st c k).map Bell.toNoun := by
  have hp := bg_pick gb rootN datN jetN E.vars c k
  have hg := FinMap.getF_toNoun Sock.toNoun st.bak c
  have hc : (TKey.enc c : Noun) = C c.less.toNoun c.fol := rfl
  rw [hc] at hg
  rw [congrArg (nock (C bgResBat _)) bgResBat_eq]
  unfold bakeRes
  simp only [Bell.toNoun] at hp
  rcases e1 : Bake.pick E.vars c k with _ | (_ | v)
  · rw [e1] at hp
    simp [nock_exec, bgW, bgG0, hp, Bell.toNoun]
  · rw [e1] at hp
    simp only [Option.map_some, unitNoun] at hp
    rcases e2 : FinMap.get st.bak c with _ | s
    · rw [e2] at hg
      have e2' : Treap.get st.bak c = none := e2
      have hgot := got_gate_nil (mug := mugF) layer2 ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
        _ (st.bak.toNoun Sock.toNoun) hg
      simp [nock_exec, bgW, bgG0, hp, e2', ana_l2, by.arm_at, by_arm, by.got.arm_at, got_arm, hgot,
        Bell.toNoun]
    · rw [e2] at hg
      have e2' : Treap.get st.bak c = some s := e2
      have hgot := got_gate (mug := mugF) layer2 ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
        _ (st.bak.toNoun Sock.toNoun) s.toNoun hg
      simp [nock_exec, bgW, bgG0, hp, e2', ana_l2, by.arm_at, by_arm, by.got.arm_at, got_arm, hgot,
        Bell.toNoun]
  · rw [e1] at hp
    simp only [Option.map_some, unitNoun] at hp
    simp [nock_exec, bgW, bgG0, hp, Bell.toNoun]

set_option maxHeartbeats 2000000 in
/-- **The gate of the `roll` over the sites**, on a site and the map so far,
in the step of the worklist (`sites`, `rest`, `cur` pushed): a site that
`pick` sends to no variant adds what it knows to its callee's list: `newStep`. -/
theorem bg_newGate (sitesN restN curN wb qsN qN stN frN idcN pb gb rootN datN jetN : Noun)
    (vars : FinMap Bell (FinMap Bell Unit)) (s : Site) (new : FinMap Bell (List Sock)) :
    nock (C bgNewGB (C (C (C s.1.toNoun s.2.toNoun) (new.toNoun socksN))
        (C sitesN (C restN (C curN (bgW wb qsN qN stN frN idcN pb
          (bgG0 gb rootN datN jetN (vars.toNoun FinMap.setNoun)))))))) bgNewGB
      = (newStep vars (some new) s).map fun m => m.toNoun socksN := by
  have hp := bg_pick gb rootN datN jetN vars s.1 s.2
  have hc : (TKey.enc s.1 : Noun) = C s.1.less.toNoun s.1.fol := rfl
  rw [congrArg (nock (C bgNewGB _)) bgNewGB_eq]
  unfold newStep
  simp only [Option.bind_some]
  simp only [Bell.toNoun] at hp
  rcases e1 : Bake.pick vars s.1 s.2 with _ | (_ | v)
  · rw [e1] at hp
    simp [nock_exec, bgW, bgG0, hp, Bell.toNoun]
  · rw [e1] at hp
    simp only [Option.map_some, unitNoun] at hp
    have eg : (Treap.gut new s.1 [] : List Sock) = (FinMap.get new s.1).getD [] := rfl
    have hg := FinMap.getF_toNoun socksN new s.1
    have hput := put_gate (mug := mugF) layer2 gorIn_morIn_layer2 (C s.1.less.toNoun s.1.fol)
      (socksN (s.2 :: Treap.gut new s.1 [])) (new.toNoun socksN) _
      (FinMap.putF_toNoun socksN new s.1 (s.2 :: Treap.gut new s.1 []))
    rw [hc] at hg
    rw [eg] at hput ⊢
    rcases e2 : FinMap.get new s.1 with _ | ks
    · rw [e2] at hg hput
      simp only [unitNoun] at hg
      have hgut := gut_gate (mug := mugF) layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
        _ (A 0) (new.toNoun socksN) _ hg (Or.inl rfl)
      simp only [if_true, Option.getD_none, socksN, listNoun] at hgut hput
      simp [nock_exec, bgW, bgG0, hp, ana_l2, by.arm_at, by_arm, by.gut.arm_at, gut_arm, hgut,
        by.put.arm_at, put_arm, hput, Bell.toNoun, socksN]
      rfl
    · rw [e2] at hg hput
      simp only [unitNoun] at hg
      have hgut := gut_gate (mug := mugF) layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
        _ (A 0) (new.toNoun socksN) _ hg (Or.inr ⟨_, rfl⟩)
      simp only [reduceCtorEq, if_false, Option.getD_some, socksN, listNoun] at hgut hput
      simp [nock_exec, bgW, bgG0, hp, ana_l2, by.arm_at, by_arm, by.gut.arm_at, gut_arm, hgut,
        by.put.arm_at, put_arm, hput, Bell.toNoun, socksN]
      rfl
  · rw [e1] at hp
    simp only [Option.map_some, unitNoun] at hp
    simp [nock_exec, bgW, bgG0, hp, Bell.toNoun]

/-- The noun of a site `[b k]`. -/
def siteN (s : Site) : Noun := C s.1.toNoun s.2.toNoun

set_option maxHeartbeats 1000000 in
/-- **The `roll` over the sites** (`new`), in the step of the worklist with
`sites`, `rest`, `cur` pushed: the fold of `newStep` from the empty map. -/
theorem bg_newRoll (restN curN wb qsN qN stN frN idcN pb gb rootN datN jetN : Noun)
    (vars : FinMap Bell (FinMap Bell Unit)) (sites : List Site) :
    nock (C (listN (sites.map siteN)) (C restN (C curN (bgW wb qsN qN stN frN idcN pb
        (bgG0 gb rootN datN jetN (vars.toNoun FinMap.setNoun)))))) bgNewRoll
      = (sites.foldl (newStep vars) (some Treap.empty)).map fun m => m.toNoun socksN := by
  have hr := roll_gate_list siteN (fun m : FinMap Bell (List Sock) => m.toNoun socksN)
    (fun s new => newStep vars (some new) s) layer2 bgNewGB
    (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 1) (A 0)))
    (C (listN (sites.map siteN)) (C restN (C curN (bgW wb qsN qN stN frN idcN pb
      (bgG0 gb rootN datN jetN (vars.toNoun FinMap.setNoun))))))
    sites Treap.empty
    (fun s _ new => bg_newGate _ restN curN wb qsN qN stN frN idcN pb gb rootN datN jetN vars s new)
  have he : FinMap.toNoun socksN (Treap.empty : FinMap Bell (List Sock)) = A 0 := FinMap.toNoun_empty _
  rw [he] at hr
  have hfold : sites.foldl (newStep vars) (some Treap.empty)
      = sites.foldlM (fun new s => newStep vars (some new) s) Treap.empty := by
    rw [← foldl_bind_eq_foldlM]
    congr 1
  rw [hfold, bgNewRoll_eq]
  simp only [bgW, bgG0] at hr
  simp [nock_exec, bgW, bgG0, ana_l2, roll.arm_at, roll_arm, hr]

end AnaR
end Compiler
end Formalization

#print axioms Formalization.Compiler.AnaR.bg_res
#print axioms Formalization.Compiler.AnaR.bg_newRoll
