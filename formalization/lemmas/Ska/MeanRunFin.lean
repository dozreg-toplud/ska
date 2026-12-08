import lemmas.Ska.MeanRunProd
import lemmas.Ska.MeanSafeOf
import lemmas.Ska.RunTotalSrc

/-!
# The finish of the `%mean` tie: `+coerce-lazy` over the final tree (track W28v)

`MeanTieAsk` (`MeanSafeOf.lean`) asks, where `+soft-done` starts, `SrcOut` and `MeanTie fin` at every `%mean` entry
with a `req` (`fin` the registers of the final need).  `SrcOut` is W25's `softTop_fin`.  For `MeanTie`, the run's
end gives `MI` (`MeanTie []`: the roots in their own `req` or defined, the sources defined or keys of `cond`);
`+need-ord-alloc-regs` only allocates; `+coerce-lazy` walks the final tree and at each node `(o, sur)` asks, at the
entry keyed at `o`, parts of the node's target with sources in `fin`, or writes `mov r d` at a `%both`.

* **`FW`**: the walk's invariant.  At the node `o` being coerced (`some o`), a root of the entry at `o` may be
  PENDING (`P`: at a pure path of the part of the target still to be processed): `sure-loop` can ask a `%none`
  part before the part that holds the root, so `MeanTie` holds only once the node is done.
* **`fw_sureLoop`**: `sure-loop` discharges the pending roots of its target: an ask of a part that holds the
  root, or a `mov` into it at a `%both`.
* **`fw_node`**, **`fw_coerceLazyLS`**: one node, and the walk, at a node clause read where `+coerce-lazy` starts
  (`FinQ`: the node's registers below the run's `re`; a `%mean` entry at its label with no `req` has its roots
  defined or at a pure path of the node's sure need with no looks).
* **`meanTieAsk_of`**: `MeanTieAsk` from `DI` and `MI` at the run's end (`hend`, the run's end of `DMO`) and the
  node clause at the final tree's nodes where `+coerce-lazy` starts (`FinNodeAsk`, EXECUTED).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The walk invariant of the finish's `+coerce-lazy`** (track W28v), from the start `g0`, `sf0`, at the node
`o` (`none` between two nodes) with the pending roots `P` there: `drop` off, `LabLt`, `re` at least `H`, the
soft map grows (`SoftMono`), what `MeanTie` reads grows (`TieKeep`), the sources of every `%mean` entry
defined, keys of `cond` or in `fin`, `SrcOut`, and per `%mean` entry with a `req` its roots in its `req`,
defined or (at `o`) pending; at `o` an entry with no `req` has its roots defined or pending. -/
structure FW (fin : List Nat) (H : Nat) (g0 : Comp.Gen Map) (sf0 : Map SoftCall) (o : Option Nat) (P : Nat → Prop)
    (s : GenSf Map) : Prop where
  drop : s.g.drop = false
  lab : LabLt s.g
  hre : H ≤ s.g.re
  mono : SoftMono sf0 s.soft
  keep : TieKeep g0 s.g
  src : ∀ k c, HoonMap.get s.soft k = some c → c.kin = 2 → ∀ p ∈ c.req,
    OpDefd s.g.blocks p.1 ∨ (HoonMap.get s.g.cond p.1).isSome = true ∨ p.1 ∈ fin
  out : SrcOut s.soft
  root : ∀ k c, HoonMap.get s.soft k = some c → c.kin = 2 → ∀ r, NRoot c.ned r →
    (c.req ≠ [] → r ∈ reqRegsC c ∨ OpDefd s.g.blocks r ∨ (o = some k ∧ P r)) ∧
    (o = some k → c.req = [] → OpDefd s.g.blocks r ∨ P r)

section FW
variable {fin : List Nat} {H : Nat} {g0 : Comp.Gen Map} {sf0 : Map SoftCall}

/-- A weaker pending clause. -/
theorem FW.weak {o : Option Nat} {P P' : Nat → Prop} {s : GenSf Map} (W : FW fin H g0 sf0 o P s)
    (hP : ∀ r, P r → P' r) : FW fin H g0 sf0 o P' s :=
  { W with
    root := fun k c hc hk r hr => have h := W.root k c hc hk r hr
      ⟨fun hq => (h.1 hq).imp_right (Or.imp_right fun ⟨e, p⟩ => ⟨e, hP r p⟩),
        fun e hq => (h.2 e hq).imp_right (hP r)⟩ }

/-- **A lifted step** that keeps the soft map, `drop`, what `MeanTie` reads (`NC`) and grows `re`, with the
pending roots it defines (`hP`). -/
theorem FW.lift {o : Option Nat} {P P' : Nat → Prop} {α : Type} {m : CM Map α} (hn : NC m) (hr : RB (Map := Map) m)
    {s s' : GenSf Map} {x : α} (W : FW fin H g0 sf0 o P s) (e : liftS m s = some (x, s'))
    (hd : s'.g.drop = s.g.drop) (hP : ∀ r, P r → OpDefd s'.g.blocks r ∨ P' r) : FW fin H g0 sf0 o P' s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have T := hn.tg s.g x g' W.lab e'
  have F := hn.fnj s.g x g' W.lab e'
  exact
    { drop := hd.trans W.drop
      lab := F.2.1
      hre := Nat.le_trans W.hre (hr _ _ _ e').1
      mono := W.mono
      keep := W.keep.trans T
      src := fun k c hc hk p hp => (W.src k c hc hk p hp).imp (T.ops p.1) (Or.imp (T.cond p.1) id)
      out := W.out
      root := fun k c hc hk r hr => have h := W.root k c hc hk r hr
        ⟨fun hq => by
          rcases h.1 hq with h | h | ⟨e, p⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl (T.ops r h))
          · rcases hP r p with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨e, h⟩),
         fun e hq => by
          rcases h.2 e hq with h | p
          · exact Or.inl (T.ops r h)
          · exact hP r p⟩ }

/-- **A lifted step at a node with no entry** (the branches of `sure-loop` that write ops): any pending clause. -/
theorem FW.liftNo {o : Nat} {P P' : Nat → Prop} {α : Type} {m : CM Map α} (hn : NC m) (hr : RB (Map := Map) m)
    {s s' : GenSf Map} {x : α} (W : FW fin H g0 sf0 (some o) P s) (hno : HoonMap.get s.soft o = Option.none)
    (e : liftS m s = some (x, s')) (hd : s'.g.drop = s.g.drop) : FW fin H g0 sf0 (some o) P' s' := by
  have W' : FW fin H g0 sf0 (some o) (fun _ => False) s :=
    { W with
      root := fun k c hc hk r hr => by
        have h := W.root k c hc hk r hr
        have hko : k ≠ o := fun e => by rw [e, hno] at hc; cases hc
        have hne : some o ≠ some k := fun e => hko (Option.some.inj e).symm
        exact ⟨fun hq => (h.1 hq).imp_right (Or.imp_right fun ⟨e, _⟩ => absurd e hne), fun e => absurd e hne⟩ }
  exact W'.lift hn hr e hd fun r h => h.elim

/-- **An ask at the node's entry** (`+soft-ask` writing `(src, N)`): a source in `fin` and off `N`; a pending
root is in the asked need (not as the source) or still pending. -/
theorem FW.ask {o : Nat} {P P' : Nat → Prop} {s : GenSf Map} {src : Nat} {N : Need} {c : SoftCall}
    (W : FW fin H g0 sf0 (some o) P s) (hc : HoonMap.get s.soft o = some c) (hs : src ∈ fin)
    (hout : src ∉ flattenNeed N) (hP : ∀ r, P r → r ∈ reqRegs src N ∨ P' r) :
    FW fin H g0 sf0 (some o) P' ⟨s.g, HoonMap.put s.soft o { c with req := (src, N) :: c.req }⟩ where
  drop := W.drop
  lab := W.lab
  hre := W.hre
  mono := W.mono.ask hc
  keep := W.keep
  src k c' hk hkin p hp := by
    simp only [HoonMap.get_put] at hk
    split at hk
    · cases hk
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inr (Or.inr hs)
      · exact W.src o c hc hkin p hp
    · exact W.src k c' hk hkin p hp
  out k c' hk q hq := by
    simp only [HoonMap.get_put] at hk
    split at hk
    · cases hk
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hout
      · exact W.out o c hc q hq
    · exact W.out k c' hk q hq
  root k c' hk hkin r hr := by
    simp only [HoonMap.get_put] at hk
    split at hk
    · rename_i ek
      cases hk
      have h0 := W.root o c hc hkin r hr
      have hnew : r ∈ reqRegs src N → r ∈ reqRegsC { c with req := (src, N) :: c.req } := fun h => by
        unfold reqRegsC; exact List.mem_flatMap.mpr ⟨_, List.mem_cons_self .., h⟩
      have hpend : P r → r ∈ reqRegsC { c with req := (src, N) :: c.req } ∨ OpDefd s.g.blocks r ∨
          (some o = some k ∧ P' r) := fun p => by
        rcases hP r p with h | h
        · exact Or.inl (hnew h)
        · exact Or.inr (Or.inr ⟨by rw [ek], h⟩)
      refine ⟨fun _ => ?_, fun _ hq => absurd hq (List.cons_ne_nil _ _)⟩
      by_cases hq : c.req = []
      · rcases h0.2 rfl hq with h | p
        · exact Or.inr (Or.inl h)
        · exact hpend p
      · rcases h0.1 hq with h | h | ⟨-, p⟩
        · exact Or.inl (reqRegsC_mono (fun q hq => List.mem_cons_of_mem _ hq) h)
        · exact Or.inr (Or.inl h)
        · exact hpend p
    · rename_i hko
      have h := W.root k c' hk hkin r hr
      have hne : some o ≠ some k := fun e => hko (Option.some.inj e).symm
      exact ⟨fun hq => (h.1 hq).imp_right (Or.imp_right fun ⟨e, _⟩ => absurd e hne), fun e => absurd e hne⟩

theorem not_proot_none {r : Nat} : ¬ PRoot Need.none r := fun h => by cases h

/-- The step of `sureNoneS` and `sure-loop` at a register of the input need: soft, an ask of `N` (holding every
root pending in `Q`); not soft, ops at a label with no entry. -/
theorem fw_askOr {o src : Nat} {N : Need} {Q Pr : Nat → Prop} {s s' : GenSf Map} {u : Unit}
    (e : (withSoft fun sf => if sf o then softAsk o src N else
      liftS (do let ops ← kernNeed src N; addOps o ops) : CMS Map Unit) s = some (u, s'))
    (W : FW fin H g0 sf0 (some o) (fun r => Q r ∨ Pr r) s) (hs : src ∈ fin) (hout : src ∉ flattenNeed N)
    (hQ : ∀ r, Q r → NMem N r ∧ r ≠ src) : FW fin H g0 sf0 (some o) Pr s' := by
  unfold withSoft at e
  dsimp only at e
  split at e
  · rename_i hsoft
    unfold softAsk at e
    rw [if_neg (by rw [W.drop]; exact Bool.false_ne_true)] at e
    obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    refine W.ask hc hs hout fun r h => h.imp (fun h => ?_) id
    unfold reqRegs
    exact List.mem_filter.mpr ⟨(mem_flatten _ _).mpr (hQ r h).1, by simpa using (hQ r h).2⟩
  · rename_i hsoft
    have hno : HoonMap.get s.soft o = Option.none := by
      simpa [GenSf.isSoft] using hsoft
    have hq := (QM.bind' (qm_kernLoop src N []) fun ops => QM.addOps' (Map := Map) o ops).q
    obtain ⟨g', e', hs'⟩ := liftS_some e
    exact W.liftNo (NC.bind' (nc_kernLoop src N []) fun _ => NC.addOps' _ _)
      (rb_bind (kuc_kernLoop _ _ _) fun _ => rb_addOps _ _) hno e (by rw [hs']; exact (hq _ _ _ e').1.drop)

/-- `mov r d` written at `o` defines `d`. -/
theorem opDefd_addOps_mov {o r d : Nat} {g g' : Comp.Gen Map} {u : Unit} (hd : g.drop = false)
    (e : (addOps o [Pole.mov r d] : CM Map Unit) g = some (u, g')) : OpDefd g'.blocks d := by
  unfold addOps at e
  rw [if_neg (by rw [hd]; exact Bool.false_ne_true)] at e
  obtain ⟨b, -, e⟩ := Option.map_eq_some_iff.mp e
  cases e
  exact opDefd_front (g := g) (Pole.mov r d) rfl

/-- `mov r d` at the node: the pending root `d` (the target `this d` or `both d _ _`) is defined. -/
theorem fw_mov {o r d : Nat} {P Pr : Nat → Prop} {s s' : GenSf Map} {u : Unit}
    (e : liftS (addOps o [Pole.mov r d] : CM Map Unit) s = some (u, s'))
    (W : FW fin H g0 sf0 (some o) P s) (hP : ∀ x, P x → x = d ∨ Pr x) : FW fin H g0 sf0 (some o) Pr s' := by
  obtain ⟨g', e', hs'⟩ := liftS_some e
  have hdef := opDefd_addOps_mov W.drop e'
  refine W.lift (NC.addOps' _ _) (rb_addOps _ _) e (by rw [hs']; exact ((QM.addOps' (Map := Map) o _).q _ _ _ e').1.drop)
    fun x h => (hP x h).imp_left fun ex => ?_
  rw [hs', ex]; exact hdef

theorem pure_unit_eq {s s' : GenSf Map} {u : Unit} (e : (pure () : CMS Map Unit) s = some (u, s')) : s' = s := by
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
  exact e.2.symm

/-- **`sureNoneS`** at the walk's invariant: an ask of `fromPath tgt a` (which holds the pending roots of `tgt`)
with the source of `up`, or ops at a label with no entry, or nothing at a `%none` target. -/
theorem fw_sureNone {L : Nat} (o : Nat) (up : Option (Nat × Nat)) (tgt : Need) (Pr : Nat → Prop) {s s' : GenSf Map}
    {u : Unit} (e : (sureNoneS o up tgt : CMS Map Unit) s = some (u, s'))
    (W : FW fin H g0 sf0 (some o) (fun r => PRoot tgt r ∨ Pr r) s)
    (hu : ∀ r a, up = some (r, a) → r ∈ fin ∧ L ≤ r ∧ r < H) (ht : ∀ y, NMem tgt y → y < L ∨ H ≤ y) :
    FW fin H g0 sf0 (some o) Pr s' := by
  unfold sureNoneS at e
  split at e
  · rename_i hn
    subst hn
    rw [pure_unit_eq e]
    exact W.weak fun r h => h.resolve_left not_proot_none
  · rcases up with _ | ⟨r, a⟩
    · simp [liftS, crashM] at e
    · obtain ⟨hf, h1, h2⟩ := hu r a rfl
      refine fw_askOr e W hf (fun hm => ?_) fun x hx => ⟨nmem_fromPath_of tgt a x hx.nmem, fun ex => ?_⟩
      · have := ht r (nmem_fromPath tgt a r ((mem_flatten _ _).mp hm)); omega
      · subst ex; have := ht _ hx.nmem; omega

/-- **`sure-loop` discharges the pending roots of its target** (track W28v): from the walk's invariant with the
roots at a pure path of `tgt` pending (besides `Pr`), the input need's registers in `fin` and in `[L, H)`, the
target's off `[L, H)`: every pending root of `tgt` is asked (a part that holds it) or defined (`mov`). -/
theorem fw_sureLoop {L : Nat} (o : Nat) :
    ∀ (up : Option (Nat × Nat)) (N tgt : Need) (Pr : Nat → Prop) {s s' : GenSf Map} {u : Unit},
      (sureLoopS o up N tgt : CMS Map Unit) s = some (u, s') →
      FW fin H g0 sf0 (some o) (fun r => PRoot tgt r ∨ Pr r) s →
      (∀ x, NMem N x → x ∈ fin ∧ L ≤ x ∧ x < H) → (∀ r a, up = some (r, a) → r ∈ fin ∧ L ≤ r ∧ r < H) →
      (∀ y, NMem tgt y → y < L ∨ H ≤ y) → FW fin H g0 sf0 (some o) Pr s'
  | up, Need.none, tgt, Pr, s, s', u, e, W, hN, hu, ht => by
    unfold sureLoopS at e
    exact fw_sureNone (L := L) o up tgt Pr e W hu ht
  | up, Need.this r, tgt, Pr, s, s', u, e, W, hN, hu, ht => by
    unfold sureLoopS at e
    obtain ⟨hf, h1, h2⟩ := hN r rfl
    refine fw_askOr e W hf (fun hm => ?_) fun x hx => ⟨hx.nmem, fun ex => ?_⟩
    · have := ht r ((mem_flatten _ _).mp hm); omega
    · subst ex; have := ht _ hx.nmem; omega
  | up, Need.pair p q, tgt, Pr, s, s', u, e, W, hN, hu, ht => by
    unfold sureLoopS at e
    cases tgt with
    | none => rw [pure_unit_eq e]; exact W.weak fun r h => h.resolve_left not_proot_none
    | pair tp tq =>
      obtain ⟨u1, s1, e1, e2⟩ := sbind_some e
      have hu' : ∀ i r a, upDown up i = some (r, a) → r ∈ fin ∧ L ≤ r ∧ r < H := fun i r a h => by
        obtain ⟨a', h'⟩ := upDown_reg h; exact hu r a' h'
      have W1 := fw_sureLoop o (upDown up 2) p tp (fun r => PRoot tq r ∨ Pr r) e1 (W.weak fun r h => by
          rcases h with h | h
          · cases h with
            | hd h => exact Or.inl h
            | tl h => exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h))
        (fun x hx => hN x (Or.inl hx)) (hu' 2) (fun y hy => ht y (Or.inl hy))
      exact fw_sureLoop o (upDown up 3) q tq Pr e2 W1 (fun x hx => hN x (Or.inr hx)) (hu' 3)
        (fun y hy => ht y (Or.inr hy))
    | this d => exact fw_sureNone (L := L) o up _ Pr e W hu ht
    | both d th tt => exact fw_sureNone (L := L) o up _ Pr e W hu ht
  | up, Need.both r h t, tgt, Pr, s, s', u, e, W, hN, hu, ht => by
    unfold sureLoopS at e
    have hr := hN r (Or.inl rfl)
    have hr2 : ∀ (i r' a : Nat), some (r, i) = some (r', a) → r' ∈ fin ∧ L ≤ r' ∧ r' < H := fun i r' a e => by
      cases e; exact hr
    cases tgt with
    | none => rw [pure_unit_eq e]; exact W.weak fun r h => h.resolve_left not_proot_none
    | this d =>
      dsimp only at e
      by_cases hrd : r = d
      · rw [if_pos hrd] at e; simp [liftS, crashM] at e
      · rw [if_neg hrd] at e
        exact fw_mov e W fun x hx => hx.imp_left fun hx => by cases hx; rfl
    | pair tp tq =>
      obtain ⟨u1, s1, e1, e2⟩ := sbind_some e
      have W1 := fw_sureLoop o (some (r, 2)) h tp (fun r => PRoot tq r ∨ Pr r) e1 (W.weak fun r h => by
          rcases h with h | h
          · cases h with
            | hd h => exact Or.inl h
            | tl h => exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h))
        (fun x hx => hN x (Or.inr (Or.inl hx))) (hr2 2) (fun y hy => ht y (Or.inl hy))
      exact fw_sureLoop o (some (r, 3)) t tq Pr e2 W1 (fun x hx => hN x (Or.inr (Or.inr hx))) (hr2 3)
        (fun y hy => ht y (Or.inr hy))
    | both d th tt =>
      dsimp only at e
      by_cases hrd : r = d
      · rw [if_pos hrd] at e; simp [liftS, crashM] at e
      · rw [if_neg hrd] at e
        obtain ⟨u0, s0, e0, e⟩ := sbind_some e
        obtain ⟨u1, s1, e1, e2⟩ := sbind_some e
        have W0 : FW fin H g0 sf0 (some o) (fun x => PRoot th x ∨ (PRoot tt x ∨ Pr x)) s0 :=
          fw_mov e0 W fun x hx => by
            rcases hx with hx | hx
            · cases hx; exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr hx))
        have W1 := fw_sureLoop o (some (r, 2)) h th (fun x => PRoot tt x ∨ Pr x) e1 W0
          (fun x hx => hN x (Or.inr (Or.inl hx))) (hr2 2) (fun y hy => ht y (Or.inr (Or.inl hy)))
        exact fw_sureLoop o (some (r, 3)) t tt Pr e2 W1 (fun x hx => hN x (Or.inr (Or.inr hx))) (hr2 3)
          (fun y hy => ht y (Or.inr (Or.inr hy)))

end FW

#check @FW
#check @FW.weak
#check @FW.lift
#check @FW.liftNo
#check @FW.ask
#check @fw_askOr
#check @opDefd_addOps_mov
#check @fw_mov
#check @fw_sureNone
#check @fw_sureLoop

end Raw
end SkaModel
end Formalization
