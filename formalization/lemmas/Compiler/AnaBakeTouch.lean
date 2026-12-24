import lemmas.Compiler.AnaBakeLink
import lemmas.Ska.BakeHalt

/-!
# `+bake-graph`: the gate of the `roll` over the touched callees (track P)

The pill's gate `|=([c=bell changed=(list bell) =_st] ..)` of the worklist's
second `roll` against the model's `touchStep` (`Ska/BakeGraph.lean`), on the
cut of `Compiler/BakeCut.lean`:

* `val_by_toNoun`: `~(val by m)` on the noun of any map is the list of the
  values in `tap` order (`valF`, `val_loop`, `valF_list` for any map noun);
* `bstN`: the noun of the state `BSt`; `tgS`: the subject of the gate;
* `bg_meetGate`, `bg_bake` (`bakeOf`), `bg_rebake` (`rebakeG`), `bg_touchGate`
  (`touchStep`).  The gate `jetted` is slammed by the touched gate: that the
  noun passed as `jetted` computes the model's `E.jetted` is the hypothesis
  `GateIs` of `bg_touchGate`, in the shape of `JetLinkAt`
  (`Compiler/PokeLinkRest.lean`).
-/

namespace Formalization
/-! PORT (track BAKE, 2026-12-24): the text of `lemmas/Compiler/BakeTouch.lean` with its imports of the old compile
side dropped (`AnaBakeBase.lean` restates what it read from them), its imports of the old bake modules replaced by
the ported copies, and the declarations in the namespace `AnaR`. -/

namespace Compiler
namespace AnaR

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM

/-! ## `+val:by` -/

/-- `+val:by` with accumulator `b`, as the Nock computes it. -/
def valF : Noun → Noun → Option Noun
  | Noun.atom 0, b => some b
  | Noun.cell (Noun.cell _ q) (Noun.cell l r), b => (valF l b).bind fun x => valF r (C q x)
  | _, _ => none

/-- The trap of `+val:by` in the door whose map is `a`, with accumulator
`b`: `valF`, crashes included. -/
theorem val_loop (B ctx : Noun) : ∀ (a b : Noun),
    nock (C bvLoop (C b (C B (C a ctx)))) bvLoop = valF a b
  | Noun.atom 0, b => by
    rw [congrArg (nock (C bvLoop _)) bvLoop_eq]; simp [nock_exec, valF]
  | Noun.atom (k + 1), b => by
    rw [congrArg (nock (C bvLoop _)) bvLoop_eq]; simp [nock_exec, valF]
  | Noun.cell n (Noun.atom k), b => by
    rw [congrArg (nock (C bvLoop _)) bvLoop_eq]; simp [nock_exec, valF]
  | Noun.cell (Noun.atom j) (Noun.cell l r), b => by
    have hl := val_loop B ctx l b
    rw [congrArg (nock (C bvLoop _)) bvLoop_eq]; simp [nock_exec, valF, hl]
  | Noun.cell (Noun.cell p q) (Noun.cell l r), b => by
    have hl := val_loop B ctx l b
    have hr := fun x => val_loop B ctx r (C q x)
    rw [congrArg (nock (C bvLoop _)) bvLoop_eq]
    simp [nock_exec, valF, hl, hr, tap_bind_bind]

/-- The values of the nodes of a tree of pairs, in the order of `tapList`. -/
def valList : Noun → List Noun
  | Noun.cell (Noun.cell _ q) (Noun.cell l r) => valList r ++ q :: valList l
  | _ => []

theorem valF_list {mug : Noun → Nat} {a : Noun} (h : IsMap mug a) :
    ∀ acc, valF a (listN acc) = some (listN (valList a ++ acc)) := by
  induction h with
  | nil => intro acc; rfl
  | @node p q l r _ _ _ _ ihl ihr =>
    intro acc
    simp only [valF, valList, ihl acc, Option.bind_some]
    rw [show C q (listN (valList l ++ acc)) = listN (q :: (valList l ++ acc)) from rfl, ihr]
    simp

/-- The tail of a pair. -/
def pairVal : Noun → Noun
  | Noun.cell _ q => q
  | n => n

theorem valList_eq_tapList {mug : Noun → Nat} {a : Noun} (h : IsMap mug a) :
    valList a = (tapList a).map pairVal := by
  induction h with
  | nil => rfl
  | @node p q l r _ _ _ _ ihl ihr => simp [valList, tapList, ihl, ihr, pairVal]

/-- The arm `+val:by` of the door `by`. -/
theorem by_val_at (x : Noun) : slot? armtab.«s15/by/val».cax (C by.battery x) = some bvArm := by
  kernel_rfl

/-- **`~(val by a)` on any map noun**: the values, in the order of `~(tap by a)`. -/
theorem val_by {mug : Noun → Nat} (ctx a : Noun) (h : IsMap mug a) :
    nock (C by.battery (C a ctx)) bvArm = some (listN (valList a)) := by
  rw [bvArm_eq]
  have hl := val_loop by.battery ctx a (A 0)
  rw [show A 0 = listN [] from rfl, valF_list h, List.append_nil] at hl
  simp [nock_exec]
  exact hl

/-- **`~(val by m)` on the noun of a map**, under every encoding `f` of the
values: the values of `Treap.tap m`. -/
theorem val_by_toNoun {κ ν : Type} [DecidableEq κ] [TKey κ] (f : ν → Noun) (m : FinMap κ ν) (ctx : Noun) :
    nock (C by.battery (C (m.toNoun f) ctx)) bvArm = some (listN ((FinMap.tap m).map fun e => f e.2)) := by
  rw [val_by ctx _ (FinMap.isMap_toNoun f m), valList_eq_tapList (FinMap.isMap_toNoun f m),
    FinMap.tapList_toNoun, List.map_map]
  rfl

/-! ## The bunt of the gate's sample: the mold `bell` -/

/-- The arm `bell` of the core under `ana`. -/
theorem anaTail_bell : slot? armtab.«s9/bell».cax anaTail = some armtab.«s9/bell».arm := by kernel_rfl

/-- The mold `bell`, a gate. -/
noncomputable def bellMold : Noun := (evalFuel 2000 anaTail armtab.«s9/bell».arm).getD (A 0)

theorem bell_mold : nock anaTail armtab.«s9/bell».arm = some bellMold :=
  nock_of_evalFuel (fuel := 2000) (by kernel_rfl)

noncomputable def bellMoldBat : Noun := (slot? 2 bellMold).getD (A 0)

theorem bell_mold_bat : slot? 2 bellMold = some bellMoldBat := by kernel_rfl

/-- `*bell`, by the mold: the noun `bellBunt` of `Compiler/CompSccGate.lean`. -/
theorem bell_mold_bunt : nock bellMold bellMoldBat = some bellBunt :=
  nock_of_evalFuel (fuel := 2000) (by kernel_rfl)

/-! ## The gates of `by` on the noun of a map, under every encoding of the values -/

section ByGates

variable {κ ν : Type} [DecidableEq κ] [TKey κ]

theorem by_get_toNoun (f : ν → Noun) (m : FinMap κ ν) (k : κ) :
    nock (C by.get.battery (C (TKey.enc k) (C by.battery (C (m.toNoun f) layer2)))) by.get.battery
      = some (unitNoun f (FinMap.get m k)) :=
  get_gate (mug := mugF) layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ _ _ _ (FinMap.getF_toNoun f m k)

theorem by_put_toNoun (f : ν → Noun) (m : FinMap κ ν) (k : κ) (v : ν) :
    nock (C by.put.battery (C (C (TKey.enc k) (f v)) (C by.battery (C (m.toNoun f) layer2)))) by.put.battery
      = some ((FinMap.put m k v).toNoun f) :=
  put_gate (mug := mugF) layer2 gorIn_morIn_layer2 _ _ _ _ (FinMap.putF_toNoun f m k v)

theorem by_del_toNoun (f : ν → Noun) (m : FinMap κ ν) (k : κ) :
    nock (C by.del.battery (C (TKey.enc k) (C by.battery (C (m.toNoun f) layer2)))) by.del.battery
      = some ((FinMap.del m k).toNoun f) :=
  del_gate (mug := mugF) layer2 gorIn_morIn_layer2 _ _ _ (FinMap.delF_toNoun f m k)

/-- `(~(gut by m) k d)`: the value under `k`, or the default. -/
theorem by_gut_toNoun (f : ν → Noun) (m : FinMap κ ν) (k : κ) (d : ν) :
    nock (C by.gut.battery (C (C (TKey.enc k) (f d)) (C by.battery (C (m.toNoun f) layer2)))) by.gut.battery
      = some (f ((FinMap.get m k).getD d)) := by
  have hg := FinMap.getF_toNoun f m k
  cases e : FinMap.get m k with
  | none =>
    rw [e] at hg
    rw [gut_gate (mug := mugF) layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ _ _ _ _ hg (Or.inl rfl)]
    simp [unitNoun]
  | some v =>
    rw [e] at hg
    rw [gut_gate (mug := mugF) layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ _ _ _ _ hg
      (Or.inr ⟨_, rfl⟩)]
    simp [unitNoun]

end ByGates

/-! ## The subject of the gate -/

/-- The noun of the worklist's state `[bak fix out inn evals grew]`. -/
noncomputable def bstN (st : BSt FinMap) : Noun :=
  C (st.bak.toNoun Sock.toNoun) (C (FinMap.setNoun st.fix) (C (st.out.toNoun FinMap.setNoun)
    (C (st.inn.toNoun fun m => m.toNoun socksN) (C (A st.evals) (A st.grew)))))

/-- The subject of the `roll` over the touched callees: `touched`, `prev`,
`new-bells`, `new`, `sites`, `rest`, `cur` pushed on the worklist's subject. -/
def tgS (touchedN prevN nbN newN sitesN restN curN w : Noun) : Noun :=
  C touchedN (C prevN (C nbN (C newN (C sitesN (C restN (C curN w))))))

theorem ana_vS11 : slot? 15 ana = some vS11 := by kernel_rfl

-- PORT: `sock_bunt` (`*sock`, by the mold) is in `AnaBakeBase.lean`, proved there by the kernel: the old proof read
-- the run of the mold `sock` (`sockBat_run`) from `PokeLinkFast`.

/-- `*sock` on any subject that holds the core of the mold `sock` at `ax`. -/
theorem sock_bunt_at (X : Noun) (ax : Nat) (h : slot? ax X = some vS11) :
    nock X (C (A 7) (C (C (A 9) (C (A armtab.«s11/sock».cax) (C (A 0) (A ax)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))
      = some (C (A 1) (A 0)) := by
  rw [nock_op7, nock_op9, nock_op0, h]
  simp [nock_exec, vS11_sockArm, sockArm_eq, sock_bunt]

/-- The bunt of the sample of the meet gate, on any subject that holds the
core of the mold `sock` and `i.ks` where the formula reads them. -/
theorem bg_meetBunt (S x : Noun) (h1 : slot? 16777215 S = some vS11) (h2 : slot? 4 S = some x) :
    nock S bgMeetBunt = some (C (C (A 1) (A 0)) x) := by
  rw [bgMeetBunt_eq, nock_cell, sock_bunt_at S _ h1, nock_op0, h2]; rfl

/-! ## The bake of a callee -/

/-- **The gate of the meet**, `|=([k=sock acc=_i.ks] (purr:so k acc))`, in
the touched gate with `m` and `ks` pushed. -/
theorem bg_meetGate (ksN mN tb smp a1 a2 a3 a4 a5 a6 a7 wb qsN qN stN frN idcN pb gb rootN datN jetN varsN : Noun)
    (k acc : Sock) :
    nock (C bgMeetGB (C (C k.toNoun acc.toNoun) (C ksN (C mN (C tb (C smp (tgS a1 a2 a3 a4 a5 a6 a7
        (bgW wb qsN qN stN frN idcN pb (bgG0 gb rootN datN jetN varsN))))))))) bgMeetGB
      = some (So.purr k acc).toNoun := by
  rw [bgMeetGB_eq]
  simp [nock_exec, tgS, bgW, bgG0, so.lib.arm_at, so_lib_arm, so.purr.arm_at, so_purr_arm,
    so_purr_pill]

theorem meet_foldlM (k : Sock) (ks : List Sock) :
    ks.foldlM (fun acc k' => some (So.purr k' acc)) k = some (meet k ks) :=
  foldlM_some (fun acc k' => So.purr k' acc) ks k

set_option maxHeartbeats 4000000 in
/-- **The bake of a callee** (`bake=sock` of the touched gate), with `m`
pushed on the gate whose state holds `fix`: `bakeOf` on the lists of `m` in
`tap` order. -/
theorem bg_bake (tb chN bakN stR a1 a2 a3 a4 a5 a6 a7 wb qsN qN stN idcN pb gb rootN datN jetN varsN : Noun)
    (frozen : Bool) (fix : FinMap Bell Unit) (m : FinMap Bell (List Sock)) (c : Bell) :
    nock (C (m.toNoun socksN) (C tb (C (C c.toNoun (C chN (C bakN (C (FinMap.setNoun fix) stR))))
        (tgS a1 a2 a3 a4 a5 a6 a7 (bgW wb qsN qN stN (loob frozen) idcN pb (bgG0 gb rootN datN jetN varsN))))))
        bgTgBake
      = (bakeOf (frozen || Treap.has fix c) c.less ((Treap.tap m).map Prod.snd).flatten).map Sock.toNoun := by
  have hhas : nock (C in.has.battery (C (C c.less.toNoun c.fol) (C in.battery (C (FinMap.setNoun fix) layer2))))
      in.has.battery = some (loob (Treap.has fix c)) := has_in_setNoun fix c
  have hval := val_by_toNoun socksN m layer2
  have hzing := zing_gate layer2 welp.arm_at ((FinMap.tap m).map fun e => e.2.map Sock.toNoun)
  have e1 : ((FinMap.tap m).map fun e => e.2.map Sock.toNoun).map listN = (FinMap.tap m).map fun e => socksN e.2 := by
    rw [List.map_map]; congr 1; funext e; exact (listNoun_eq_listN Sock.toNoun e.2).symm
  have e2 : ((FinMap.tap m).map fun e => e.2.map Sock.toNoun).flatten
      = (((Treap.tap m).map Prod.snd).flatten).map Sock.toNoun := by
    rw [List.map_flatten, List.map_map]; rfl
  rw [e1, e2] at hzing
  generalize ((Treap.tap m).map Prod.snd).flatten = ks at hzing ⊢
  rw [bgTgBake_eq, bgTgHasFix_eq, bgTgKs_eq, bgTgFloor_eq, bgTgMeet_eq, bgTgBoth_eq, bgTgGuard_eq]
  unfold bakeOf
  cases frozen with
  | true => simp [nock_exec, tgS, bgW, bgG0, Bell.toNoun]
  | false =>
    cases hf : Treap.has fix c with
    | true =>
      rw [hf] at hhas
      simp [nock_exec, tgS, bgW, bgG0, Bell.toNoun, in.arm_at, in_arm, in.has.arm_at, has_in_arm, hhas]
    | false =>
      rw [hf] at hhas
      have hn0 := nmBat_run ana c.less
      cases ks with
      | nil =>
        replace hzing : nock (C zing.battery (C (listN ((FinMap.tap m).map fun e => socksN e.2)) layer2)) zing.battery
            = some (A 0) := hzing
        simp [nock_exec, tgS, bgW, bgG0, Bell.toNoun, in.arm_at, in_arm, in.has.arm_at, has_in_arm, hhas,
          by.arm_at, by_arm, by_val_at, hval, zing.arm_at, zing_arm', hzing, ana_nmArm, nm_arm, hn0]
      | cons k ks =>
        replace hzing : nock (C zing.battery (C (listN ((FinMap.tap m).map fun e => socksN e.2)) layer2)) zing.battery
            = some (C k.toNoun (listN (ks.map Sock.toNoun))) := hzing
        have hroll := roll_gate_list Sock.toNoun Sock.toNoun (fun k acc => some (So.purr k acc)) layer2 bgMeetGB
          (C (A 1) (A 0))
          (C (C k.toNoun (listN (ks.map Sock.toNoun))) (C (m.toNoun socksN) (C tb (C (C (C c.less.toNoun c.fol) (C chN (C bakN (C (FinMap.setNoun fix) stR))))
            (tgS a1 a2 a3 a4 a5 a6 a7 (bgW wb qsN qN stN (loob false) idcN pb (bgG0 gb rootN datN jetN varsN)))))))
          ks k (fun p _ s => bg_meetGate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p s)
        rw [meet_foldlM] at hroll
        simp only [tgS, bgW, bgG0, loob, Bool.false_eq_true, if_false, Option.map_some] at hroll
        have hsb := bg_meetBunt
          (C (C k.toNoun (listN (ks.map Sock.toNoun))) (C (m.toNoun socksN) (C tb (C (C (C c.less.toNoun c.fol) (C chN (C bakN (C (FinMap.setNoun fix) stR))))
            (tgS a1 a2 a3 a4 a5 a6 a7 (bgW wb qsN qN stN (loob false) idcN pb (bgG0 gb rootN datN jetN varsN)))))))
          k.toNoun (by simp only [nock_exec, tgS, bgW, bgG0]; kernel_rfl) (by simp only [nock_exec])
        simp only [tgS, bgW, bgG0, loob, Bool.false_eq_true, if_false] at hsb
        have hu := usBat_run (So.depth c.less + So.depth (meet k ks) + 1) c.less (meet k ks) (by omega)
        have hnb := nmBat_run ana (uniSock c.less (meet k ks))
        cases hb : normSockH (uniSock c.less (meet k ks)) with
        | none =>
          rw [hb] at hnb
          simp [nock_exec, tgS, bgW, bgG0, Bell.toNoun, in.arm_at, in_arm, in.has.arm_at, has_in_arm, hhas,
            by.arm_at, by_arm, by_val_at, hval, zing.arm_at, zing_arm', hzing, ana_nmArm, nm_arm,
            roll.arm_at, roll_arm, hsb, hroll, ana_usArm, us_arm, hu, hnb, hb]
        | some both =>
          rw [hb] at hnb
          have hh := so_huge_gate (C so.battery lib) c.less both
          cases hg : So.huge c.less both with
          | none =>
            rw [hg] at hh
            simp [nock_exec, tgS, bgW, bgG0, Bell.toNoun, in.arm_at, in_arm, in.has.arm_at, has_in_arm, hhas,
              by.arm_at, by_arm, by_val_at, hval, zing.arm_at, zing_arm', hzing, ana_nmArm, nm_arm,
              roll.arm_at, roll_arm, hsb, hroll, ana_usArm, us_arm, hu, hnb, hb, hg,
              so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm, hh]
          | some g =>
            rw [hg] at hh
            cases g <;>
            simp [nock_exec, tgS, bgW, bgG0, Bell.toNoun, in.arm_at, in_arm, in.has.arm_at, has_in_arm, hhas,
              by.arm_at, by_arm, by_val_at, hval, zing.arm_at, zing_arm', hzing, ana_nmArm, nm_arm, hn0,
              roll.arm_at, roll_arm, hsb, hroll, ana_usArm, us_arm, hu, hnb, hb, hg,
              so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm, hh, loob]

set_option maxHeartbeats 2000000 in
/-- **The bake against the old one**, with `old`, `bake` and `m` pushed on
the gate whose state ends in `grew`: `rebakeG`, as the pair `[bake grew]`. -/
theorem bg_rebake (mN tb cN chN bakN fixN outN innN evN a1 a2 a3 a4 a5 a6 a7 wb qsN qN stN frN idcN pb gb rootN datN
    jetN varsN : Noun) (bake : Sock) (old : Option Sock) (grew : Nat) :
    nock (C (unitNoun Sock.toNoun old) (C bake.toNoun (C mN (C tb
        (C (C cN (C chN (C bakN (C fixN (C outN (C innN (C evN (A grew))))))))
          (tgS a1 a2 a3 a4 a5 a6 a7 (bgW wb qsN qN stN frN idcN pb (bgG0 gb rootN datN jetN varsN))))))))
        bgTgRebake
      = (rebakeG bake old grew).map fun p => C p.1.toNoun (A p.2) := by
  rw [bgTgRebake_eq]
  unfold rebakeG
  cases old with
  | none => simp [nock_exec, unitNoun]
  | some o =>
    have hh := so_huge_gate (C so.battery lib) bake o
    have hp := so_purr_pill bake o
    have hn := nmBat_run ana (So.purr bake o)
    cases hg : So.huge bake o with
    | none =>
      rw [hg] at hh
      simp [nock_exec, unitNoun, tgS, bgW, bgG0, so.lib.arm_at, so_lib_arm, so.huge.arm_at,
        so_huge_arm, hh, hg]
    | some g =>
      rw [hg] at hh
      cases g with
      | true =>
        simp [nock_exec, unitNoun, tgS, bgW, bgG0, so.lib.arm_at, so_lib_arm, so.huge.arm_at,
          so_huge_arm, hh, hg, loob]
      | false =>
        cases hb : normSockH (So.purr bake o) <;> rw [hb] at hn <;>
        simp [nock_exec, unitNoun, tgS, bgW, bgG0, so.lib.arm_at, so_lib_arm, so.huge.arm_at,
          so_huge_arm, hh, hg, hb, loob, so.purr.arm_at, so_purr_arm, hp, ana_nmArm, nm_arm, hn]

set_option maxHeartbeats 2000000 in
/-- **What `cur` now tells the callee `c`** (the new `m`), with the old `m`
pushed on the gate: `innUpd`. -/
theorem bg_innUpd (tb chN stR a1 a2 a3 a5 a6 wb qsN qN stN frN idcN pb gb rootN datN jetN varsN : Noun)
    (new m : FinMap Bell (List Sock)) (cur c : Bell) :
    nock (C (m.toNoun socksN) (C tb (C (C c.toNoun (C chN stR))
        (tgS a1 a2 a3 (new.toNoun socksN) a5 a6 cur.toNoun
          (bgW wb qsN qN stN frN idcN pb (bgG0 gb rootN datN jetN varsN)))))) bgTgUpd
      = some ((innUpd new cur c m).toNoun socksN) := by
  have hget := by_get_toNoun socksN new c
  have hdel := by_del_toNoun socksN m cur
  have hc : ∀ b : Bell, (TKey.enc b : Noun) = C b.less.toNoun b.fol := fun _ => rfl
  rw [hc] at hget hdel
  rw [bgTgUpd_eq]
  unfold innUpd
  have eg : Treap.get new c = FinMap.get new c := rfl
  rw [eg]
  cases e : FinMap.get new c with
  | none =>
    rw [e] at hget
    simp only [unitNoun] at hget
    simp [nock_exec, tgS, bgW, bgG0, Bell.toNoun, by.arm_at, by_arm, by.get.arm_at, get_arm, hget,
      by.del.arm_at, del_arm, hdel]
    rfl
  | some ks =>
    rw [e] at hget
    simp only [unitNoun] at hget
    have hput := by_put_toNoun socksN m cur ks
    rw [hc] at hput
    simp [nock_exec, tgS, bgW, bgG0, Bell.toNoun, by.arm_at, by_arm, by.get.arm_at, get_arm, hget,
      by.put.arm_at, put_arm, hput]
    rfl

/-! ## The touched gate -/

set_option maxHeartbeats 4000000 in
/-- **The rest of the touched gate**, after `fix.st`, with `m` pushed: the
bake of `c`, the bake against the old one with `grew.st`, and `c` queued
with its new bake if it changed. -/
theorem bg_touchRest (a1 a2 a3 a4 a5 a6 a7 wb qsN qN stN idcN pb gb rootN datN jetN varsN : Noun)
    (frozen : Bool) (m : FinMap Bell (List Sock)) (c : Bell) (changed : List Bell) (st : BSt FinMap) :
    nock (C (m.toNoun socksN) (C bgTouchGB (C (C c.toNoun (C (listN (changed.map Bell.toNoun)) (bstN st)))
        (tgS a1 a2 a3 a4 a5 a6 a7 (bgW wb qsN qN stN (loob frozen) idcN pb (bgG0 gb rootN datN jetN varsN))))))
        bgTgRest
      = ((bakeOf (frozen || Treap.has st.fix c) c.less ((Treap.tap m).map Prod.snd).flatten).bind fun bake =>
          (rebakeG bake (Treap.get st.bak c) st.grew).bind fun p =>
            if some p.1 = Treap.get st.bak c then some (changed, { st with grew := p.2 })
            else some (c :: changed, { st with grew := p.2, bak := Treap.put st.bak c p.1 })).map
          fun r => C (listN (r.1.map Bell.toNoun)) (bstN r.2) := by
  obtain ⟨bak, fix, out, inn, evals, grew⟩ := st
  have hbake := bg_bake bgTouchGB (listN (changed.map Bell.toNoun)) (bak.toNoun Sock.toNoun)
    (C (out.toNoun FinMap.setNoun) (C (inn.toNoun fun m => m.toNoun socksN) (C (A evals) (A grew))))
    a1 a2 a3 a4 a5 a6 a7 wb qsN qN stN idcN pb gb rootN datN jetN varsN frozen fix m c
  have hold : nock (C by.get.battery (C (C c.less.toNoun c.fol) (C by.battery (C (bak.toNoun Sock.toNoun) layer2))))
      by.get.battery = some (unitNoun Sock.toNoun (Treap.get bak c)) := by_get_toNoun Sock.toNoun bak c
  rw [bgTgRest_eq, bgTgOld_eq, bgTgPut_eq]
  simp only [bstN, tgS, bgW, bgG0, Bell.toNoun] at hbake ⊢
  rcases hb : bakeOf (frozen || Treap.has fix c) c.less ((Treap.tap m).map Prod.snd).flatten with _ | bake
  · rw [hb] at hbake
    simp [nock_exec, hbake]
  · rw [hb] at hbake
    have hreb := bg_rebake (m.toNoun socksN) bgTouchGB (C c.less.toNoun c.fol) (listN (changed.map Bell.toNoun))
      (bak.toNoun Sock.toNoun) (FinMap.setNoun fix) (out.toNoun FinMap.setNoun)
      (inn.toNoun fun m => m.toNoun socksN) (A evals) a1 a2 a3 a4 a5 a6 a7 wb qsN qN stN (loob frozen) idcN pb gb rootN
      datN jetN varsN bake (Treap.get bak c) grew
    simp only [tgS, bgW, bgG0] at hreb
    rcases hrb : rebakeG bake (Treap.get bak c) grew with _ | ⟨bake', grew'⟩
    · rw [hrb] at hreb
      simp [nock_exec, hbake, by.arm_at, by_arm, by.get.arm_at, get_arm, hold, hreb, hrb]
    · rw [hrb] at hreb
      have hput : nock (C by.put.battery (C (C (C c.less.toNoun c.fol) bake'.toNoun) (C by.battery
          (C (bak.toNoun Sock.toNoun) layer2)))) by.put.battery
          = some ((Treap.put bak c bake' : FinMap Bell Sock).toNoun Sock.toNoun) := by_put_toNoun Sock.toNoun bak c bake'
      by_cases he : some bake' = Treap.get bak c
      · have h5 : eqCode (C (A 0) bake'.toNoun) (unitNoun Sock.toNoun (Treap.get bak c)) = A 0 := by
          rw [← he]; exact eqCode_self _
        simp [nock_exec, hbake, by.arm_at, by_arm, by.get.arm_at, get_arm, hold, hreb, hrb, h5, he]
      · have h5 : eqCode (C (A 0) bake'.toNoun) (unitNoun Sock.toNoun (Treap.get bak c)) = A 1 := by
          unfold eqCode
          rw [if_neg]
          intro h
          apply he
          cases hq : Treap.get bak c with
          | none => rw [hq] at h; simp [unitNoun] at h
          | some o =>
            rw [hq] at h
            simp only [unitNoun, Noun.cell.injEq, true_and] at h
            rw [Sock.toNoun_inj _ _ h]
        simp [nock_exec, hbake, by.arm_at, by_arm, by.get.arm_at, get_arm, hold, hreb, hrb, h5, he, by.put.arm_at,
          put_arm, hput, Bell.toNoun]

set_option maxHeartbeats 4000000 in
/-- **The gate of the `roll` over the touched callees**, on a callee `c` and
the accumulator `[changed st]`, in the step of the worklist (`touched`,
`prev`, `new-bells`, `new`, `sites`, `rest`, `cur` pushed): `touchStep`.
`hj`: the gate noun passed as `jetted` computes `E.jetted` at `c` (the shape of
`JetLinkAt`; the gate is slammed only where `c` is not the root). -/
theorem bg_touchGate (a1 a2 a3 a5 a6 wb qsN qN stN idcN pb gb datN jetB jetS jetC varsN : Noun)
    (E : BEnv FinMap) (cur : Bell) (new : FinMap Bell (List Sock)) (c : Bell)
    (hj : nock (C jetB (C c.toNoun jetC)) jetB = some (A (if E.jetted c then 0 else 1)))
    (changed : List Bell) (st : BSt FinMap) :
    nock (C bgTouchGB (C (C c.toNoun (C (listN (changed.map Bell.toNoun)) (bstN st)))
        (tgS a1 a2 a3 (new.toNoun socksN) a5 a6 cur.toNoun
          (bgW wb qsN qN stN (loob E.frozen) idcN pb (bgG0 gb E.root.toNoun datN (C jetB (C jetS jetC)) varsN)))))
        bgTouchGB
      = (touchStep E cur new (some (changed, st)) c).map fun r => C (listN (r.1.map Bell.toNoun)) (bstN r.2) := by
  obtain ⟨bak, fix, out, inn, evals, grew⟩ := st
  unfold touchStep
  simp only [Option.bind_some]
  have hgut : nock (C by.gut.battery (C (C (C c.less.toNoun c.fol) (A 0)) (C by.battery
      (C (inn.toNoun fun m => m.toNoun socksN) layer2)))) by.gut.battery
      = some ((Treap.gut inn c Treap.empty : FinMap Bell (List Sock)).toNoun socksN) := by
    have h := by_gut_toNoun (fun m : FinMap Bell (List Sock) => m.toNoun socksN) inn c FinMap.empty
    simp only [FinMap.toNoun_empty] at h
    exact h
  have hupd := bg_innUpd bgTouchGB (listN (changed.map Bell.toNoun)) (bstN ⟨bak, fix, out, inn, evals, grew⟩)
    a1 a2 a3 a5 a6 wb qsN qN stN (loob E.frozen) idcN pb gb E.root.toNoun datN (C jetB (C jetS jetC)) varsN new
    (Treap.gut inn c Treap.empty) cur c
  generalize (Treap.gut inn c Treap.empty : FinMap Bell (List Sock)) = m0 at hgut hupd ⊢
  generalize innUpd new cur c m0 = m at hupd ⊢
  have hinn : nock (C by.put.battery (C (C (C c.less.toNoun c.fol) (m.toNoun socksN)) (C by.battery
      (C (inn.toNoun fun m => m.toNoun socksN) layer2)))) by.put.battery
      = some ((Treap.put inn c m : FinMap Bell (FinMap Bell (List Sock))).toNoun fun m => m.toNoun socksN) :=
    by_put_toNoun (fun m : FinMap Bell (List Sock) => m.toNoun socksN) inn c m
  generalize (Treap.put inn c m : FinMap Bell (FinMap Bell (List Sock))) = inn' at hinn ⊢
  rw [congrArg (nock (C bgTouchGB _)) bgTouchGB_eq, bgTgGut_eq, bgTgInn_eq, bgTgFix_eq]
  by_cases hr : c = E.root
  · subst hr
    rw [if_pos rfl]
    simp only [bstN, tgS, bgW, bgG0, Bell.toNoun] at hupd ⊢
    simp [nock_exec, by.arm_at, by_arm, by.gut.arm_at, gut_arm, hgut, hupd, by.put.arm_at, put_arm, hinn,
      eqCode_self]
  · have h5 : eqCode (C c.less.toNoun c.fol) (C E.root.less.toNoun E.root.fol) = A 1 := by
      unfold eqCode
      exact if_neg fun h => hr (bell_toNoun_inj h)
    rw [if_neg hr]
    have hpf : nock (C in.put.battery (C (C c.less.toNoun c.fol) (C in.battery (C (FinMap.setNoun fix) layer2))))
        in.put.battery = some (FinMap.setNoun (Treap.put fix c ())) :=
      put_in_gate layer2 gorIn_morIn_layer2 _ _ _ (FinMap.putInF_setNoun fix c)
    have hrest := fun fix' => bg_touchRest a1 a2 a3 (new.toNoun socksN) a5 a6 cur.toNoun wb qsN qN stN idcN pb gb
      E.root.toNoun datN (C jetB (C jetS jetC)) varsN E.frozen m c changed ⟨bak, fix', out, inn', evals, grew⟩
    simp only [bstN, tgS, bgW, bgG0, Bell.toNoun] at hupd hj hrest ⊢
    cases hjc : E.jetted c with
    | false =>
      rw [hjc] at hj
      simp [nock_exec, by.arm_at, by_arm, by.gut.arm_at, gut_arm, hgut, hupd, by.put.arm_at, put_arm, hinn, h5, hj,
        hrest]
    | true =>
      rw [hjc] at hj
      simp [nock_exec, by.arm_at, by_arm, by.gut.arm_at, gut_arm, hgut, hupd, by.put.arm_at, put_arm, hinn, h5, hj,
        in.arm_at, in_arm, in.put.arm_at, put_in_arm, hpf, hrest]

/-! ## Sets through their contents -/

theorem finHas_iff {κ : Type} [DecidableEq κ] [TKey κ] (s : FinMap κ Unit) (k : κ) :
    Treap.has s k = true ↔ s.1 k = some () := by
  show (s.1 k).isSome = true ↔ _
  cases s.1 k <;> simp

/-- **A set noun is the noun of the model's set with the same members**: the
tie between a set the pill builds (`~(key by ..)`, `~(uni in ..)`) and a
model's set built by a fold of `put` (`keySet`, `uniIn`, `gasIn`). -/
theorem setNoun_of_has {κ : Type} [DecidableEq κ] [TKey κ] (s : FinMap κ Unit) {N : Noun} (hN : IsSet mugF N)
    (h : ∀ kn, Has N kn ↔ ∃ k, Treap.has s k = true ∧ kn = TKey.enc k) : N = FinMap.setNoun s := by
  apply isSet_ext hN (FinMap.isSet_setNoun s)
  intro kn
  rw [h, FinMap.has_setNoun]
  simp only [finHas_iff]

/-- **`~(key by m)` on the noun of a map** is the noun of `keySet m`. -/
theorem key_by_toNoun {ν : Type} (f : ν → Noun) (m : FinMap Bell ν) :
    nock (C by.battery (C (m.toNoun f) layer2)) by.key.arm = some (FinMap.setNoun (keySet m)) := by
  obtain ⟨out, hk, hs, hh⟩ := key_by (mug := mugF) layer2 inIn_layer2 (m.toNoun f) (FinMap.isMap_toNoun f m)
  rw [nock_of_eval hk]
  congr 1
  apply setNoun_of_has _ hs
  intro kn
  rw [hh]
  simp only [FinMap.get_toNoun, has_keySet]
  constructor
  · rintro ⟨_, k, v, h1, rfl, rfl⟩
    exact ⟨k, ⟨v, h1⟩, rfl⟩
  · rintro ⟨k, ⟨v, h1⟩, rfl⟩
    exact ⟨f v, k, v, h1, rfl, rfl⟩

/-- **`(~(uni in a) b)` on the nouns of two sets** is the noun of `uniIn a b`. -/
theorem uni_in_setNoun (a b : FinMap Bell Unit) :
    nock (C in.uni.battery (C (FinMap.setNoun b) (C in.battery (C (FinMap.setNoun a) layer2)))) in.uni.battery
      = some (FinMap.setNoun (uniIn a b)) := by
  obtain ⟨out, hn, hs, hh⟩ := uni_in (mug := mugF) layer2 gorIn_morIn_layer2 _ _ (FinMap.isSet_setNoun a)
    (FinMap.isSet_setNoun b)
  rw [hn]
  congr 1
  apply setNoun_of_has _ hs
  intro kn
  rw [hh, FinMap.has_setNoun, FinMap.has_setNoun]
  simp only [← finHas_iff, has_uniIn]
  constructor
  · rintro (⟨k, h1, rfl⟩ | ⟨k, h1, rfl⟩)
    · exact ⟨k, Or.inl h1, rfl⟩
    · exact ⟨k, Or.inr h1, rfl⟩
  · rintro ⟨k, h1 | h1, rfl⟩
    · exact Or.inl ⟨k, h1, rfl⟩
    · exact Or.inr ⟨k, h1, rfl⟩

/-! ## `new-bells`, `prev`, `out.st`, `touched` -/

/-- **`~(key by new)`** in the step of the worklist, with `new` pushed. -/
theorem bg_key (sitesN restN curN wb qsN qN stN frN idcN pb gb rootN datN jetN varsN : Noun)
    (new : FinMap Bell (List Sock)) :
    nock (C (new.toNoun socksN) (C sitesN (C restN (C curN (bgW wb qsN qN stN frN idcN pb
        (bgG0 gb rootN datN jetN varsN)))))) bgKey = some (FinMap.setNoun (keySet new)) := by
  have hk := key_by_toNoun socksN new
  rw [bgKey_eq]
  simp [nock_exec, bgW, bgG0, by.arm_at, by_arm, by.key.arm_at, hk]

/-- **`(~(gut by out.st) cur ~)`** in the step, with `new-bells` and `new` pushed. -/
theorem bg_prev (nbN newN sitesN restN wb qsN qN bakN fixN stR frN idcN pb gb rootN datN jetN varsN : Noun)
    (out : FinMap Bell (FinMap Bell Unit)) (cur : Bell) :
    nock (C nbN (C newN (C sitesN (C restN (C cur.toNoun (bgW wb qsN qN
        (C bakN (C fixN (C (out.toNoun FinMap.setNoun) stR))) frN idcN pb (bgG0 gb rootN datN jetN varsN))))))) bgPrev
      = some (FinMap.setNoun (Treap.gut out cur Treap.empty)) := by
  have hg : nock (C by.gut.battery (C (C (C cur.less.toNoun cur.fol) (A 0)) (C by.battery
      (C (out.toNoun FinMap.setNoun) layer2)))) by.gut.battery
      = some (FinMap.setNoun (Treap.gut out cur Treap.empty)) := by
    have h := by_gut_toNoun FinMap.setNoun out cur FinMap.empty
    rw [FinMap.setNoun_empty] at h
    exact h
  rw [bgPrev_eq]
  simp [nock_exec, bgW, bgG0, Bell.toNoun, by.arm_at, by_arm, by.gut.arm_at, gut_arm, hg]

/-- **`(~(put by out.st) cur new-bells)`** in the step, with `prev`,
`new-bells` and `new` pushed. -/
theorem bg_outPut (prevN newN sitesN restN wb qsN qN bakN fixN stR frN idcN pb gb rootN datN jetN varsN : Noun)
    (out : FinMap Bell (FinMap Bell Unit)) (cur : Bell) (nb : FinMap Bell Unit) :
    nock (C prevN (C (FinMap.setNoun nb) (C newN (C sitesN (C restN (C cur.toNoun (bgW wb qsN qN
        (C bakN (C fixN (C (out.toNoun FinMap.setNoun) stR))) frN idcN pb (bgG0 gb rootN datN jetN varsN))))))))
        bgOutPut
      = some ((Treap.put out cur nb : FinMap Bell (FinMap Bell Unit)).toNoun FinMap.setNoun) := by
  have hp : nock (C by.put.battery (C (C (C cur.less.toNoun cur.fol) (FinMap.setNoun nb)) (C by.battery
      (C (out.toNoun FinMap.setNoun) layer2)))) by.put.battery
      = some ((Treap.put out cur nb : FinMap Bell (FinMap Bell Unit)).toNoun FinMap.setNoun) :=
    by_put_toNoun FinMap.setNoun out cur nb
  rw [bgOutPut_eq]
  simp [nock_exec, bgW, bgG0, Bell.toNoun, by.arm_at, by_arm, by.put.arm_at, put_arm, hp]

/-- **`(~(uni in prev) new-bells)`** in the step, with `prev`, `new-bells`
and `new` pushed. -/
theorem bg_touched (newN sitesN restN curN wb qsN qN stN frN idcN pb gb rootN datN jetN varsN : Noun)
    (prev nb : FinMap Bell Unit) :
    nock (C (FinMap.setNoun prev) (C (FinMap.setNoun nb) (C newN (C sitesN (C restN (C curN (bgW wb qsN qN stN frN
        idcN pb (bgG0 gb rootN datN jetN varsN)))))))) bgTouched = some (FinMap.setNoun (uniIn prev nb)) := by
  have hu := uni_in_setNoun prev nb
  rw [bgTouched_eq]
  simp [nock_exec, bgW, bgG0, in.arm_at, in_arm, in.uni.arm_at, uni_in_arm, hu]

/-! ## The `roll` over the touched callees -/

/-- `*(list item)`, by the mold, for any item. -/
theorem list_mold_bunt (X : Noun) : nock (C moldBat (C (A 0) X)) moldBat = some (A 0) := by
  nock_open moldBat
  simp [nock_exec]

/-- **The bunt of the sample of the touched gate** `[*bell *(list bell) st]`,
on any subject that holds the core of the mold `bell`, layer 1 and `st`
where the formula reads them. -/
theorem bg_touchBunt (S x : Noun) (h1 : slot? 262143 S = some anaTail) (h2 : slot? 1073741823 S = some layer1)
    (h3 : slot? 4094 S = some x) : nock S bgTouchBunt = some (C bellBunt (C (A 0) x)) := by
  rw [bgTouchBunt_eq]
  simp only [nock_exec, h1, h2, h3, anaTail_bell, bell_mold, bell_mold_bat, bell_mold_bunt, layer1_list,
    list_arm_run, builder_run, list_mold_bunt]

set_option maxHeartbeats 2000000 in
/-- **The `roll` over the touched callees**, in the step of the worklist with
`touched`, `prev`, `new-bells`, `new`, `sites`, `rest`, `cur` pushed: the fold
of `touchStep` over `~(tap in touched)` from `[~ st]`.  `hjet` as in
`bg_touchGate`, at the touched callees. -/
theorem bg_touchRoll (a2 a3 a5 a6 wb qsN qN idcN pb gb datN jetB jetS jetC varsN : Noun)
    (E : BEnv FinMap) (cur : Bell) (new : FinMap Bell (List Sock))
    (touched : FinMap Bell Unit)
    (hjet : ∀ b ∈ (Treap.tap touched).map Prod.fst,
      nock (C jetB (C b.toNoun jetC)) jetB = some (A (if E.jetted b then 0 else 1)))
    (st : BSt FinMap) :
    nock (tgS (FinMap.setNoun touched) a2 a3 (new.toNoun socksN) a5 a6 cur.toNoun
        (bgW wb qsN qN (bstN st) (loob E.frozen) idcN pb (bgG0 gb E.root.toNoun datN (C jetB (C jetS jetC)) varsN)))
        bgTouchRoll
      = (((Treap.tap touched).map Prod.fst).foldl (touchStep E cur new) (some ([], st))).map
          fun r => C (listN (r.1.map Bell.toNoun)) (bstN r.2) := by
  have hr := roll_gate_list Bell.toNoun (fun r : List Bell × BSt FinMap => C (listN (r.1.map Bell.toNoun)) (bstN r.2))
    (fun c r => touchStep E cur new (some r) c) layer2 bgTouchGB bellBunt
    (tgS (FinMap.setNoun touched) a2 a3 (new.toNoun socksN) a5 a6 cur.toNoun
      (bgW wb qsN qN (bstN st) (loob E.frozen) idcN pb (bgG0 gb E.root.toNoun datN (C jetB (C jetS jetC)) varsN)))
    ((Treap.tap touched).map Prod.fst) ([], st)
    (fun c hc r => bg_touchGate _ a2 a3 a5 a6 wb qsN qN (bstN st) idcN pb gb datN jetB jetS jetC varsN E cur new c
      (hjet c hc) r.1 r.2)
  have hfold : ((Treap.tap touched).map Prod.fst).foldl (touchStep E cur new) (some ([], st))
      = ((Treap.tap touched).map Prod.fst).foldlM (fun r c => touchStep E cur new (some r) c) ([], st) := by
    rw [← foldl_bind_eq_foldlM]
    congr 1
  have htap : nock (C in.battery (C (FinMap.setNoun touched) layer2)) by.tap.arm
      = some (listN (((Treap.tap touched).map Prod.fst).map Bell.toNoun)) := by
    rw [List.map_map]; exact tap_in_setNoun touched
  have hbunt := bg_touchBunt
    (tgS (FinMap.setNoun touched) a2 a3 (new.toNoun socksN) a5 a6 cur.toNoun
      (bgW wb qsN qN (bstN st) (loob E.frozen) idcN pb (bgG0 gb E.root.toNoun datN (C jetB (C jetS jetC)) varsN)))
    (bstN st) (by simp only [nock_exec, tgS, bgW, bgG0]; kernel_rfl) (by simp only [nock_exec, tgS, bgW, bgG0])
    (by simp only [nock_exec, tgS, bgW, bgG0])
  rw [hfold, bgTouchRoll_eq, bgTap_eq]
  generalize (Treap.tap touched).map Prod.fst = L at hr htap ⊢
  simp only [tgS, bgW, bgG0, List.map_nil, show listN [] = A 0 from rfl] at hr hbunt ⊢
  simp [nock_exec, roll.arm_at, roll_arm, in.arm_at, in_arm, in.tap.arm_at, htap, hbunt, hr]

/-! ## The fuel of the worklist -/

/-- **At the fuel `bakeFuel` the model's worklist returns what it returns at
any fuel.**  This is the model fact the link of the loop needs at the fuel of
the top theorem (`bakeFuel`): running out of fuel is no case there, so the
loop needs only that the pill's worklist returns `X` exactly when the model's
returns at SOME fuel, with the same state. -/
theorem bakeLoop_bakeFuel {M : Type → Type → Type} [Treap M] (E : BEnv M) (m : Nat) (st : BSt M)
    (h : bakeLoop E m [E.root] (Treap.put Treap.empty E.root ()) (bakeInit E) = some st) :
    bakeLoop E (bakeFuel E) [E.root] (Treap.put Treap.empty E.root ()) (bakeInit E) = some st := by
  obtain ⟨st2, h2⟩ := bakeFuel_spec ⟨m, st, h⟩
  have a := bakeLoop_mono E m (bakeFuel E) _ _ _ _ h
  have b := bakeLoop_mono E (bakeFuel E) m _ _ _ _ h2
  rw [Nat.add_comm, a] at b
  rw [h2]
  exact b.symm

end AnaR
end Compiler
end Formalization

#print axioms Formalization.Compiler.AnaR.bg_touchGate
#print axioms Formalization.Compiler.AnaR.bg_touchRoll
#print axioms Formalization.Compiler.AnaR.bakeLoop_bakeFuel
