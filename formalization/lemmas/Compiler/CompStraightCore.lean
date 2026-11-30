import lemmas.Compiler.CompStraightPre

/-!
# The `|^` core of `+to-straight`: `ren`, `+rewrite-input`, the test

The arm `$` of the `|^` core (`tsCoreBat`, battery axis `126`) is

`[7 [0 1] [8 RI [7 [10 [14 [0 5]] [0 1]] [7 [[0 4] [0 3]] [6 TEST REN MAP]]]]]`

with `RI` the call of `rewrite-input` (core arm `22`, battery axis `14`) on
`ned.nex`, `TEST` the test `&(run !proxies)`, `REN` the renaming branch
(`tsRenameBr`) and `MAP` the map path.  Here:

* `ts_ren`: the gate `ren` (`tsRenBat`) on the state that `ts_pre` reaches
  is `renReg sub 1` (`+lth`, `+add`, `+sub` of `layer1`).
* `ts_rer`: `rer` (battery axis `12`) with `proxies` `|` and `run` `&` is
  `[(ren r) gen]`.
* `ts_ri`: `rewrite-input` on `[%this sub]` from `gen = [0 0]` is
  `[[%this ~] [0 0]]`, the model's `rewriteInput` (`ts_ri_model`).
* `ts_dol`: the arm `$` on that state is the renaming branch on the subject
  `[[%this ~] core]` (the test is `&`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

/-! ## The nouns of the core's arms -/

/-- The arm `$` of the `|^` core (battery axis `126`). -/
noncomputable def tsDolArm : Noun := (slot? 126 tsCoreBat).getD (A 0)
/-- The renaming branch of `$`. -/
noncomputable def tsRenameBr : Noun := (slot? 4094 tsDolArm).getD (A 0)
/-- The map path of `$`. -/
noncomputable def tsMapBr : Noun := (slot? 4095 tsDolArm).getD (A 0)

/-- **The arm `$`**: `rewrite-input` on `ned.nex`, the edit of `gen`, the
test `&(run !proxies)`, the two branches. -/
theorem ts_dol_at : slot? 126 tsCoreBat = some (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 0x7ffe8))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 14) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 6) (C (C (A 0) (A 126)) (C (C (A 6) (C (C (A 6) (C (C (A 0) (A 2046)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C tsRenameBr tsMapBr))))))))))) := by
  kernel_rfl

/-- The arm `rewrite-input` (battery axis `14`). -/
noncomputable def tsRiArm : Noun := (slot? 14 tsCoreBat).getD (A 0)
/-- The cases `^` and `%both` of the loop of `rewrite-input`. -/
noncomputable def tsRiRest : Noun := (slot? 122239 tsRiArm).getD (A 0)

/-- The body of the trap of `rewrite-input`: `?-  -.ned`, `%none`, `%this`
(`=.  gen  +:(rer r.ned)`), and the rest. -/
noncomputable def tsRiTrap : Noun :=
  C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 28)))) (C (C (C (A 1) (C (A 0x656e6f6e) (A 0))) (C (A 0) (A 62))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 28)))) (C (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 7) (C (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 61))) (C (A 0) (A 2)))))))) (C (A 0) (A 3))))) (C (A 0) (A 1)))) (C (C (A 1) (C (A 0x73696874) (A 0))) (C (A 0) (A 62))))) tsRiRest)))))

/-- The body of the gate `rewrite-input`: `?>  =(0 re-gen.gen)`, the trap. -/
noncomputable def tsRiBody : Noun :=
  C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (C (A 8) (C (C (A 1) tsRiTrap) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 0))))

theorem ts_ri_at : slot? 14 tsCoreBat = some (C (A 8) (C (C (A 1) (C (A 0x656e6f6e) (A 0))) (C (C (A 1) tsRiBody) (C (A 0) (A 1))))) := by
  kernel_rfl

/-- The arm `rer` (battery axis `12`). -/
noncomputable def tsRerArm : Noun := (slot? 12 tsCoreBat).getD (A 0)
/-- The branch of `rer` when the inputs are not a run (through `m.gen`). -/
noncomputable def tsRerMap : Noun := (slot? 959 tsRerArm).getD (A 0)

/-- The body of `rer`: `=?  r  proxies  (unproxy r)`, `?:  run  [(ren r) gen]`. -/
noncomputable def tsRerBody : Noun :=
  C (A 7) (C (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 0) (A 4094)) (C (C (A 8) (C (C (A 0) (A 8190)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 0) (A 6)))))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 0) (A 254)) (C (C (C (A 8) (C (C (A 0) (A 126)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 0) (A 30))) tsRerMap))))

theorem ts_rer_at : slot? 12 tsCoreBat = some (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) tsRerBody) (C (A 0) (A 1))))) := by
  kernel_rfl

/-! ## The renaming branch: `(map-regs ren)`, `+count-args`, the `+rep:by` -/

/-- The body of the gate of the `+rep:by` of the renaming branch,
`|=  [[k=@uwoo b=blob] new=(map @uwoo blob)]`. -/
def tsGBody : Noun := (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 24)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 57)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 14)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 10) (C (C (A 7) (C (A 1) (C (A 0x6d6f62) (A 0)))) (C (A 0) (A 25))))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x3fffffffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 61))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 120)) (C (A 7) (C (C (A 0) (A 3)) (C (A 10) (C (C (A 7) (C (A 8) (C (C (A 9) (C (A 382) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 487))) (C (A 0) (A 2))))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 2)))))))))))))

/-- The bunt of the head of the sample of that gate: `[0 *blob]`. -/
def tsGE : Noun := C (A 0) (C (A 0) (C (A 0) (C (A 0x6d6f62) (A 0))))

/-- **The renaming branch**: `(map-regs ren)`, then `[input (count-args
input) (~(rep by blocks) gate)]`. -/
theorem ts_rb_at : slot? 4094 tsDolArm = some (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 762) (C (A 0) (A 0xfffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 126))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 6)) (C (C (A 8) (C (C (A 9) (C (A 0xbbbe) (C (A 0) (A 0xfffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7ffffffff)))) (C (A 9) (C (A 767) (C (A 10) (C (C (A 6) (C (A 0) (A 0x7ffe))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C tsGE (A 0))) (C (C (A 1) tsGBody) (C (A 0) (A 1)))))))) (C (A 0) (A 2)))))))))))) := by
  kernel_rfl

theorem ts_rb_eq : tsRenameBr = C (A 8) (C (C (A 8) (C (C (A 9) (C (A 762) (C (A 0) (A 0xfffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 126))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 6)) (C (C (A 8) (C (C (A 9) (C (A 0xbbbe) (C (A 0) (A 0xfffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7ffffffff)))) (C (A 9) (C (A 767) (C (A 10) (C (C (A 6) (C (A 0) (A 0x7ffe))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C tsGE (A 0))) (C (C (A 1) tsGBody) (C (A 0) (A 1)))))))) (C (A 0) (A 2))))))))))) := by
  unfold tsRenameBr; rw [ts_rb_at]; rfl

/-- The arm `+map-regs` of the types core `compTypes` (arm `762`). -/
noncomputable def mrArm : Noun := (slot? 762 compTypes).getD (A 0)
/-- The gate `|=  b=blob` that `(map-regs ren)` returns. -/
noncomputable def mrInner : Noun := (slot? 1901 mrArm).getD (A 0)

/-- The body of the gate `+map-regs`: build the gate `mrInner`, then the
`%fast` hint `%map-regs`. -/
noncomputable def mrBody : Noun :=
  C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (A 0x6d6f62) (A 0))))) (C (C (A 1) mrInner) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x736765722d70616d) (C (C (A 0) (A 0xffff)) (A 0))))) (C (A 0) (A 1)))))

theorem mr_at : slot? 762 compTypes = some (C (A 8) (C (C (A 1) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0))))) (C (C (A 1) mrBody) (C (A 0) (A 1))))) := by
  kernel_rfl

/-- The gate `rename = (map-regs ren)`. -/
noncomputable def tsRenameG (REN : Noun) : Noun :=
  C mrInner (C (C (A 0) (C (A 0) (C (A 0x6d6f62) (A 0)))) (C mrBody (C REN compTypes)))

/-- **`(map-regs ren)`**: the gate `mrInner` with `ren` in its context. -/
theorem mr_slam (REN : Noun) :
    nock (C mrBody (C REN compTypes)) mrBody = some (tsRenameG REN) := by
  unfold tsRenameG mrBody
  generalize mrInner = I
  simp [nock_exec]

/-- The arm `+count-args` of `K` (arm `0xbbbe`). -/
noncomputable def caArm : Noun := (slot? 0xbbbe compK).getD (A 0)
/-- The cases `^` and `%both` of `+count-args`. -/
noncomputable def caRest : Noun := (slot? 1919 caArm).getD (A 0)

noncomputable def caBody : Noun :=
  C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 12)))) (C (C (A 1) (A 1)) caRest)))))

theorem ca_at : slot? 0xbbbe compK = some (C (A 8) (C (C (A 1) (C (A 0x656e6f6e) (A 0))) (C (C (A 1) caBody) (C (A 0) (A 1))))) := by
  kernel_rfl

/-- The types core sits at axis `15` of the context. -/
theorem ts_types {ctx : Noun} (h7 : slot? 7 ctx = some compK) : slot? 15 ctx = some compTypes := by
  have h1 : slot? 7 ctx = slot? 1 compK := h7
  have := slot_spine (by omega) (by omega) h1 1
  simp only [show 2 ^ 1 * (7 + 1) - 1 = 15 from rfl,
    show 2 ^ 1 * (1 + 1) - 1 = 3 from rfl] at this
  rw [this]; rfl

/-! ## The fold: `+rep:by` with a gate that may crash, against `renameBlocks` -/

/-- **The loop of `+rep` with a gate that may crash**, over a tree whose
nodes in pre-order are the nouns `pn p` of a list `L`: the gate on the node
`pn p` and an accumulator `toN s` is `gf p s` (a crash when `none`), and the
loop is `foldlM` of `gf` over `L`. -/
theorem rep_loop_list {α σ : Type} (pn : α → Noun) (toN : σ → Noun) (gf : α → σ → Option σ)
    (B ctx bp e bc : Noun) :
    ∀ (a : Noun), Tree a → ∀ (L : List α), preorder a = L.map pn → ∀ (s : σ),
    (∀ p ∈ L, ∀ s, nock (C bp (C (C (pn p) (toN s)) bc)) bp = (gf p s).map toN) →
    nock (C by.rep.loop (C by.rep.battery (C (C bp (C (C e (toN s)) bc)) (C B (C a ctx)))))
      by.rep.loop = (L.foldlM (fun s p => gf p s) s).map toN := by
  intro a ha
  induction ha with
  | nil =>
    intro L hL s _
    have hL0 : L = [] := by
      cases L with
      | nil => rfl
      | cons p L' => simp [preorder] at hL
    subst hL0
    nock_open by.rep.loop
    simp [nock_exec]
  | @node n l r _ _ ihl ihr =>
    intro L hL s hf
    simp only [preorder] at hL
    obtain ⟨p, L', rfl, hpn, hL'⟩ := List.map_eq_cons_iff.1 hL.symm
    obtain ⟨L1, L2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hL'
    subst hpn
    have hn := hf p (by simp) s
    have hl := fun s' => ihl L1 h1.symm s' (fun x hx s => hf x (by simp [hx]) s)
    have hr := fun s' => ihr L2 h2.symm s' (fun x hx s => hf x (by simp [hx]) s)
    nock_open by.rep.loop
    cases e1 : gf p s with
    | none => simp [nock_exec, hn, e1]
    | some s1 =>
      have hl1 := hl s1
      cases e2 : L1.foldlM (fun s p => gf p s) s1 with
      | none =>
        rw [e2] at hl1
        simp [nock_exec, hn, e1, hl1, List.foldlM_append, e2]
      | some s2 =>
        rw [e2] at hl1
        simp [nock_exec, hn, e1, hl1, hr s2, List.foldlM_append, e2]

/-- The gate of `+rep` on such a tree. -/
theorem rep_gate_list {α σ : Type} (pn : α → Noun) (toN : σ → Noun) (gf : α → σ → Option σ)
    (B ctx bp e bc a : Noun) (ha : Tree a) (L : List α) (hL : preorder a = L.map pn) (s : σ)
    (hf : ∀ p ∈ L, ∀ s, nock (C bp (C (C (pn p) (toN s)) bc)) bp = (gf p s).map toN) :
    nock (C by.rep.battery (C (C bp (C (C e (toN s)) bc)) (C B (C a ctx)))) by.rep.battery
      = (L.foldlM (fun s p => gf p s) s).map toN := by
  nock_open by.rep.battery
  simp only [nock_exec, rep_loop_list pn toN gf B ctx bp e bc a ha L hL s hf]

/-- One step of the fold of the renaming branch, on a pair `(k, b)` of the
blocks: `keepBlock`, then the put at `k` when the block is kept. -/
def renameStep (bs : TreapMap mugF Blob) (ren : Nat → Nat) (new : TreapMap mugF Blob)
    (p : Nat × Blob) : Option (TreapMap mugF Blob) :=
  (keepBlock bs ren p.1 p.2).map fun kb => match kb with
    | Option.none => new
    | some b1 => HoonMap.put new p.1 b1

theorem ts_fold_keys (bs : TreapMap mugF Blob) (ren : Nat → Nat) :
    ∀ (L : List (Nat × Blob)), (∀ p ∈ L, HoonMap.get bs p.1 = some p.2) →
    ∀ (acc : Option (TreapMap mugF Blob)),
    (L.map Prod.fst).foldl (fun acc k => acc.bind fun new =>
        (HoonMap.get bs k).bind fun b => (keepBlock bs ren k b).map fun kb =>
          match kb with
          | Option.none => new
          | some b1 => HoonMap.put new k b1) acc
      = acc.bind fun a => L.foldlM (renameStep bs ren) a
  | [], _, acc => by cases acc <;> rfl
  | p :: L, hL, acc => by
    have hp := hL p (by simp)
    have ih := ts_fold_keys bs ren L (fun q hq => hL q (by simp [hq]))
    simp only [List.map_cons, List.foldl_cons]
    rw [ih]
    cases acc with
    | none => rfl
    | some a =>
      simp only [Option.bind_some, hp, List.foldlM_cons]
      unfold renameStep
      cases keepBlock bs ren p.1 p.2 <;> rfl

/-- **`renameBlocks` on treaps is the fold over `rap`**, the order of
`+rep:by` (with the instance of `TreapList.lean`). -/
theorem renameBlocks_rap (bs : TreapMap mugF Blob) (ren : Nat → Nat) :
    renameBlocks bs ren = (TreapMap.rap bs).foldlM (renameStep bs ren) HoonMap.empty := by
  unfold renameBlocks
  rw [treapMap_keys]
  exact ts_fold_keys bs ren (TreapMap.rap bs) (fun p hp => by
    rw [hoonMap_get]; exact (TreapMap.mem_rap bs p.1 p.2).1 hp) (some HoonMap.empty)

/-! ## `TsCoreAt` from the link of the gate of the fold -/

/-! ## `+bypassable` -/

/-- The body of the gate `+bypassable` (core arm `46`, battery axis `30`). -/
def tsBypBody : Noun :=
  C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x706f68)) (C (A 0) (A 110)))) (C (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 0) (A 12)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 222)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))

theorem ts_byp_at : slot? 30 tsCoreBat = some (C (A 8) (C (C (A 1) tsGE) (C (C (A 1) tsBypBody) (C (A 0) (A 1))))) := by
  kernel_rfl

/-- **`+bypassable`** on `[& b]`: `bypassable true b`. -/
theorem ts_byp (S : Noun) (b : Blob) :
    nock (C tsBypBody (C (C (A 0) (Blob.toNoun b)) S)) tsBypBody = some (loob (bypassable true b)) := by
  obtain ⟨par, body, fin⟩ := b
  cases par with
  | cons r rs => simp [nock_exec, tsBypBody, Blob.toNoun, listNoun, bypassable, loob]
  | nil =>
    cases body with
    | cons op ops => simp [nock_exec, tsBypBody, Blob.toNoun, listNoun, bypassable, loob]
    | nil =>
      cases fin with
      | hop t =>
        obtain ⟨args, there⟩ := t
        cases args <;> simp [nock_exec, tsBypBody, Blob.toNoun, listNoun, bypassable, loob,
          Termin.toNoun, Jmp.toNoun, Tag.hop]
      | _ => simp [nock_exec, tsBypBody, Blob.toNoun, listNoun, bypassable, loob, Termin.toNoun, Tag.hop,
          Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.bom, Tag.lti]

end Compiler
end Formalization
