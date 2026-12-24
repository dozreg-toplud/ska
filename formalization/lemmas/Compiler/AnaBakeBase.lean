import lemmas.Compiler.AnaRestNew
import lemmas.Compiler.SkaCallgraph
import lemmas.Compiler.RegisterFastCut
import lemmas.Hoon.ListsMore
import lemmas.Hoon.Ju
import lemmas.Hoon.IntIn
import lemmas.Hoon.UniIn
import lemmas.Hoon.RepBy
import lemmas.Hoon.MapFolds
import lemmas.Hoon.RollUni
import lemmas.Hoon.GasBy
import lemmas.Ska.BakeTotal
import lemmas.Ska.KnowMeets

/-!
# What the ported proofs of `+bake-graph` and `+know` borrow from the old compile side (track BAKE, 2026-12-24)

The old tree's proofs of `+bake-graph` and `+know` (`lemmas/Compiler/BakeCut.lean` .. `BakeFinal.lean`,
`BakeKnow.lean`) sit behind modules of the old compile side that do not build at today's model (all of them reach
`lemmas/Ska/CompModel.lean`).  They read only a few general lemmas from there.  Each is restated here WITH ITS
PROOF, word for word, in the namespace `AnaR` of the ported copies (`AnaBake*.lean`), so that no name clashes with
the old module if both are ever imported; the line `-- from` above each says where the text comes from.  The text
is written by `S/bake/extract.py` from the list `S/bake/base.spec`.

Five places differ from the old text:
* `FinMap.preorder_setNoun'` (old `Compiler/PokeLinkLoopRun.lean`) has its section variables written out;
* `compK` (the core in which the old `bellBunt` is evaluated; old `Compiler/CompCtx.lean`, behind `CompModel`) is
  restated with its payload `compTypes` written out;
* `vS11` reads the bridge's `Frame.corLib` (the same text as the old encoder's `Compiler.corLib`);
* `sock_bunt` (the bunt of `sock` by the mold; old `Compiler/BakeTouch.lean`, there by the run of the mold
  `sockBat_run` of `PokeLinkFast`) is proved by the kernel's evaluation;
* the tactic `bake_ps` is the old `rf_ps` (`Compiler/RegisterFastHalts.lean`) under another name, without its
  `rfT2`.
-/

namespace Formalization
namespace Compiler
namespace AnaR

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The core `K` in which the gate `+comp` is defined (the old `compK` of `Compiler/CompCtx.lean`, with
`compTypes` written out). -/
def compK : Noun := C armtab.«s6».bat (C armtab.«s7».bat (C (A 0) ana))

-- from `lemmas/Ska/PokeEnc.lean`
theorem bell_toNoun_inj {a b : Bell} (h : a.toNoun = b.toNoun) : a = b := TKey.enc_inj a b h

-- from `lemmas/Ska/PokeEnc.lean`
theorem nomm_toNoun_ne_atom : ∀ (n : Nomm) (k : Nat), n.toNoun ≠ A k := by
  intro n k; cases n <;> simp [Nomm.toNoun]

-- from `lemmas/Compiler/OptLinkBase.lean`
theorem foldlM_some {α σ : Type} (f : σ → α → σ) : ∀ (L : List α) (s : σ),
    L.foldlM (fun s p => some (f s p)) s = some (L.foldl f s)
  | [], _ => rfl
  | p :: L, s => by simp only [List.foldlM_cons, List.foldl_cons, Option.bind_some]; exact foldlM_some f L _

-- from `lemmas/Compiler/OptLinkBase.lean`
/-- **`+roll` with a gate that may crash, over a list of values**: the loop
on `listN (L.map pn)` from the accumulator `toN s`, where the gate on `pn p`
and `toN s` is `(gf p s).map toN`, is `foldlM` of `gf`. -/
theorem roll_loop_list {α σ : Type} (pn : α → Noun) (toN : σ → Noun) (gf : α → σ → Option σ)
    (c bp e bc : Noun) : ∀ (L : List α) (s : σ),
    (∀ p ∈ L, ∀ s, nock (C bp (C (C (pn p) (toN s)) bc)) bp = (gf p s).map toN) →
    nock (C roll.loop (C roll.battery (C (C (listN (L.map pn)) (C bp (C (C e (toN s)) bc))) c))) roll.loop
      = (L.foldlM (fun s p => gf p s) s).map toN := by
  intro L
  induction L with
  | nil =>
    intro s _
    nock_open roll.loop
    simp [nock_exec]
  | cons p L ih =>
    intro s hf
    have hp := hf p (by simp) s
    nock_open roll.loop
    cases e1 : gf p s with
    | none => simp [nock_exec, hp, e1]
    | some s' =>
      have hl := ih s' (fun q hq => hf q (by simp [hq]))
      simp [nock_exec, hp, e1, hl]

-- from `lemmas/Compiler/OptLinkBase.lean`
theorem roll_gate_list {α σ : Type} (pn : α → Noun) (toN : σ → Noun) (gf : α → σ → Option σ)
    (c bp e bc : Noun) (L : List α) (s : σ)
    (hf : ∀ p ∈ L, ∀ s, nock (C bp (C (C (pn p) (toN s)) bc)) bp = (gf p s).map toN) :
    nock (C roll.battery (C (C (listN (L.map pn)) (C bp (C (C e (toN s)) bc))) c)) roll.battery
      = (L.foldlM (fun s p => gf p s) s).map toN := by
  nock_open roll.battery
  simp only [nock_exec, roll_loop_list pn toN gf c bp e bc L s hf]

-- from `lemmas/Compiler/CompStraightCore.lean`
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

-- from `lemmas/Compiler/CompStraightCore.lean`
/-- The gate of `+rep` on such a tree. -/
theorem rep_gate_list {α σ : Type} (pn : α → Noun) (toN : σ → Noun) (gf : α → σ → Option σ)
    (B ctx bp e bc a : Noun) (ha : Tree a) (L : List α) (hL : preorder a = L.map pn) (s : σ)
    (hf : ∀ p ∈ L, ∀ s, nock (C bp (C (C (pn p) (toN s)) bc)) bp = (gf p s).map toN) :
    nock (C by.rep.battery (C (C bp (C (C e (toN s)) bc)) (C B (C a ctx)))) by.rep.battery
      = (L.foldlM (fun s p => gf p s) s).map toN := by
  nock_open by.rep.battery
  simp only [nock_exec, rep_loop_list pn toN gf B ctx bp e bc a ha L hL s hf]

-- from `lemmas/Compiler/CompSccGate.lean`
/-- The bunt of `bell`, which the gate of the `+roll` of `final` computes
for its sample. -/
def bellBuntF : Noun := C (A 7) (C (C (A 9) (C (A 382) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))

-- from `lemmas/Compiler/CompSccGate.lean`
noncomputable def bellBunt : Noun := (evalFuel 2000 compK bellBuntF).getD (A 0)

-- from `lemmas/Compiler/CompSccGate.lean`
theorem bell_bunt : nock compK bellBuntF = some bellBunt := nock_of_evalFuel (fuel := 2000) (by kernel_rfl)

-- from `lemmas/Compiler/CompSccGate.lean`
theorem juIn_layer2 : JuIn mugF layer2 :=
  ⟨by.arm_at, in.arm_at, someIn_layer2, gorIn_morIn_layer2.1, gorIn_morIn_layer2.2⟩

-- from `lemmas/Compiler/PokeLinkGood.lean`
theorem inIn_layer2 : InIn mugF layer2 := ⟨in.arm_at, gorIn_morIn_layer2.1, gorIn_morIn_layer2.2⟩

-- from `lemmas/Compiler/OptLinkAlPars.lean`
/-- The arm `+zing` of `layer2` gives its gate. -/
theorem zing_arm' (c : Noun) : nock c zing.arm = some (C zing.battery (C (A 0) c)) := by
  nock_open zing.arm; simp only [nock_exec]

-- from `lemmas/Compiler/CompPruneLink.lean`
@[nock_exec] theorem lp_skip_arm (d : Noun) :
    nock d skip.arm = some (C skip.battery (C (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0))))) d)) := by
  nock_open skip.arm; simp only [nock_exec]

-- from `lemmas/Compiler/CompPruneLink.lean`
/-- `+skip` over the nouns `E a` of a list, with a gate that says `p a` on
each: the nouns of the entries on which it says no, in order. -/
theorem skip_gate_map {α : Type} (E : α → Noun) (c bp bs bc : Noun) (p : α → Bool) (l : List α)
    (hf : ∀ a ∈ l, nock (C bp (C (E a) bc)) bp = some (loob (p a))) :
    nock (C skip.battery (C (C (listN (l.map E)) (C bp (C bs bc))) c)) skip.battery
      = some (listN ((l.filter fun a => !p a).map E)) := by
  classical
  let p' : Noun → Bool := fun x => match l.find? (fun a => decide (E a = x)) with
    | some a => p a
    | none => false
  have hp : ∀ a ∈ l, p' (E a) = p a := by
    intro a ha
    have hfa := hf a ha
    cases e : l.find? (fun b => decide (E b = E a)) with
    | none =>
      exfalso
      have := List.find?_eq_none.1 e a ha
      simp at this
    | some b =>
      have hb := List.mem_of_find?_eq_some e
      have hbe : E b = E a := by simpa using List.find?_some e
      have hfb := hf b hb
      rw [hbe, hfa] at hfb
      have : p a = p b := by
        cases h1 : p a <;> cases h2 : p b <;> simp_all [loob]
      simp only [p', e, this]
  rw [skip_gate c bp bs bc p' (l.map E) (fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    rw [hp a ha]; exact hf a ha)]
  congr 2
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro a ha
  simp [Function.comp_def, hp a ha]

-- from `lemmas/Compiler/CompFromGen.lean`
/-- `+turn` over the nouns `E a` of a list, with a gate that is `G a`
encoded by `F` (a crash where `G a` is `none`). -/
theorem turn_gate_mapT {α β : Type} (E : α → Noun) (F : β → Noun) (c : Noun) (hc : HomoIn c)
    (bp bs bc : Noun) (G : α → Option β) (l : List α)
    (hf : ∀ a ∈ l, nock (C bp (C (E a) bc)) bp = (G a).map F) :
    nock (C turn.battery (C (C (listN (l.map E)) (C bp (C bs bc))) c)) turn.battery
      = (l.mapM G).map fun r => listN (r.map F) := by
  rw [turn_gate_mapM c hc bp bs bc (fun x => nock (C bp (C x bc)) bp) (l.map E) (fun _ _ => rfl)]
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hf a (by simp)
    have iht := ih (fun b hb => hf b (by simp [hb]))
    simp only [List.map_cons, List.mapM_cons, ha]
    cases e : G a with
    | none => simp
    | some b =>
      cases e2 : List.mapM (fun x => nock (C bp (C x bc)) bp) (List.map E t) with
      | none =>
        rw [e2] at iht
        cases e3 : t.mapM G with
        | none => simp [e2]
        | some r => rw [e3] at iht; simp at iht
      | some r =>
        rw [e2] at iht
        cases e3 : t.mapM G with
        | none => rw [e3] at iht; simp at iht
        | some r' =>
          rw [e3] at iht
          simp only [Option.map_some, Option.some.injEq] at iht
          simp [e2, iht]

-- from `lemmas/Compiler/PokeLinkFast.lean`
/-- the arm `+sock`: the mold, 47 cells. -/
def sockArm : Noun := armtab.«s11/sock».arm

-- from `lemmas/Compiler/PokeLinkFast.lean`
/-- the battery of the mold `sock`, 40 cells: axis `29` of `sockArm`. -/
def sockBat : Noun := (slot? 29 sockArm).getD (A 0)

-- from `lemmas/Compiler/PokeLinkFast.lean`
theorem sockArm_eq : sockArm = (C (A 8) (C (C (A 1) (C (A 1) (A 0))) (C (C (A 1) sockBat) (C (A 0) (A 1))))) := by kernel_rfl

-- from `lemmas/Compiler/PokeLinkFast.lean`
/-- the core of the molds `sock` and `cape`: axis `511` of `corLib`. -/
def vS11 : Noun := (slot? 511 SkaModel.Frame.corLib).getD (A 0)

-- from `lemmas/Compiler/PokeLinkFast.lean`
theorem vS11_sockArm : slot? armtab.«s11/sock».cax vS11 = some sockArm := by kernel_rfl

-- from `lemmas/Compiler/RegisterFastHalts.lean`
/-- **A print of the gate returns what its `g` returns**: `print-ska` of `ana` at the axis `X` of
the subject. -/
theorem rf_print (S t g : Noun) (X n : Nat)
    (h : slot? X S = some (C (C (A 9) (C (A 97710) (C (A 0) (A 255)))) (C psSam psCtx))) :
    nock S (psF X n t g) = nock (C (C (C (A 0) (A 6)) (C (A 0) layer2)) S) g :=
  ps_run S psSam psCtx layer2 t g X n h ps_ctx_l2 same_at

/-- `*sock`, by the mold (the old `sock_bunt` of `Compiler/BakeTouch.lean`; here by the kernel). -/
theorem sock_bunt : nock (C sockBat (C (C (A 1) (A 0)) vS11)) sockBat = some (C (A 1) (A 0)) :=
  nock_of_evalFuel (fuel := 200) (by kernel_rfl)

/-- `slot? X S = some (the gate print-ska)` for a subject `S` that ends in `ana` (the old tactic `rf_ps` of
`Compiler/RegisterFastHalts.lean`, without its `rfT2`; another name, so that both can be imported). -/
macro "bake_ps" : tactic =>
  `(tactic| (
      have hps := cg_ps_at
      revert hps
      generalize ana = K
      intro hps
      simp [nock_exec, hps]))

namespace FinMap

/-- The pre-order of `+rep:in` on the noun of a set lists its `rap` (the old `FinMap.preorder_setNoun'` of
`Compiler/PokeLinkLoopRun.lean`, with its section variables written out). -/
theorem preorder_setNoun' {κ : Type} [DecidableEq κ] [TKey κ] (m : FinMap κ Unit) :
    preorder m.setNoun = m.rap.map fun e => TKey.enc e.1 := by
  apply map_cell_inj (A 0)
  rw [← preorder_toMap, FinMap.toMap_setNoun, FinMap.preorder_toNoun, List.map_map]
  rfl

end FinMap

end AnaR
end Compiler
end Formalization

#print axioms Formalization.Compiler.AnaR.roll_gate_list
#print axioms Formalization.Compiler.AnaR.rep_gate_list
#print axioms Formalization.Compiler.AnaR.skip_gate_map
#print axioms Formalization.Compiler.AnaR.turn_gate_mapT
#print axioms Formalization.Compiler.AnaR.rf_print
#print axioms Formalization.Compiler.AnaR.sock_bunt
