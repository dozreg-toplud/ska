import lemmas.Ska.DownParVRunEnd
import lemmas.Ska.RunTotalSrc
import lemmas.Ska.DownParVEmit

/-!
# `CoerceSoftV` from `+coerce-lazy`'s soft calls (track C9b)

`CoerceSoftV` (`DownParVRunEnd.lean`) is what `+coerce-lazy` does to the soft map's virtual parameters
(`softV`) where `+soft-done` starts.  Here it is a THEOREM from one run fact:

* `AskGrowV P sf0 sf`: `sf` is `sf0` with req needs put in front of its entries (same keys, same
  heads), each new need's registers meeting `P` at the entry's key.  `+soft-ask` at a label `o` with a
  need meeting `P o` keeps it (`kcs_softAsk_grow`).
* `kcs_ask_coerceLazyS`: one node of `+coerce-lazy` at the label `o` asks parts of its target only
  (`sure-loop`, `kcsP_sureLoopS`), and the target's registers are the node's sure need's or fresh
  (`sureRequireLook_spec`); the walk over the tree at the node labels is `kcsB_coerceLazyLS`.
* **`askGrow_coerceLazyLS`**: after `+coerce-lazy` of the tree `laz` entered at `th`, the soft map grew
  at `P k p := TW (treeEs laz th) k p ∨ re ≤ p`.
* `RunSoftKeyR` (the run fact, EXECUTED by `checks/Ska/CoerceSoftVCheck.lean`, clause 2): at the
  run's end the head of every soft entry reaches its key (`+soft-new` makes the head the key,
  `+soft-bond` a hop to it).
* **`coerceSoftV_of`**: `CoerceSoftV` from `RunSoftKeyR` (the quiet stages keep the old paths).
* **`runEndDPV_of`**: `RunEndDPV` from a bundle of the steps at `DI` and `RunSoftKeyR`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The soft map grew by `+soft-ask` only**: every entry of `sf` is an entry of `sf0` at the same key
with the same head, and its req needs not in `sf0`'s have their registers meeting `P` at the key. -/
def AskGrowV (P : Nat → Nat → Prop) (sf0 sf : Map SoftCall) : Prop :=
  ∀ k c, HoonMap.get sf k = some c → ∃ c0, HoonMap.get sf0 k = some c0 ∧ c.head = c0.head ∧
    ∀ q ∈ c.req, q ∈ c0.req ∨ ∀ p, NMem q.2 p → P k p

theorem AskGrowV.refl (P : Nat → Nat → Prop) (sf : Map SoftCall) : AskGrowV P sf sf :=
  fun _ c h => ⟨c, h, rfl, fun _ hq => Or.inl hq⟩

/-- The walk's invariant: `re` at least `R`, the soft map grown from `sf0` at `P`. -/
def AskAt (R : Nat) (P : Nat → Nat → Prop) (sf0 : Map SoftCall) (s : GenSf Map) : Prop :=
  R ≤ s.g.re ∧ AskGrowV P sf0 s.soft

/-- **`+soft-ask` at `o`** with a need whose registers meet `P o` keeps `AskAt`. -/
theorem kcs_softAsk_grow {R : Nat} {P : Nat → Nat → Prop} {sf0 : Map SoftCall} {o src : Nat} {N : Need}
    (hN : ∀ p, NMem N p → P o p) : KCS (AskAt (Map := Map) R P sf0) (softAsk o src N : CMS Map Unit) := by
  constructor
  intro s x s' e hI
  unfold softAsk at e
  split at e
  · cases e; exact hI
  · obtain ⟨c, ec, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    refine ⟨hI.1, fun k c' e' => ?_⟩
    simp only [HoonMap.get_put] at e'
    split at e'
    · rename_i hk
      cases e'
      have hk' : k = o := by first | exact hk | exact hk.symm
      subst hk'
      obtain ⟨c0, h0, hh, hq⟩ := hI.2 _ c ec
      refine ⟨c0, h0, hh, fun q hq' => ?_⟩
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact Or.inr hN
      · exact hq q hq'
    · exact hI.2 k c' e'

/-- **One node of `+coerce-lazy` at `o`** keeps `AskAt` when its sure need's registers meet `P o` and
every register at least `R` meets `P` (the target's registers are the need's or fresh). -/
theorem kcs_ask_coerceLazyS {R : Nat} {P : Nat → Nat → Prop} {sf0 : Map SoftCall} (hR : ∀ k p, R ≤ p → P k p)
    (ned : Need) (o : Nat) (sur : Sure S) (less : Cape) (hs : ∀ p, NMem sur.ned p → P o p) :
    KCS (AskAt (Map := Map) R P sf0) (coerceLazyS ned o sur less : CMS Map Unit) := by
  constructor
  intro s x s' h hI
  unfold coerceLazyS at h
  simp only [bind, StateT.bind] at h
  obtain ⟨⟨lok, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨tgt, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  have e1 : s1 = s := by
    unfold liftS at h1
    obtain ⟨⟨a, g1⟩, h1', e⟩ := Option.map_eq_some_iff.mp h1
    obtain ⟨l, -, e'⟩ := Option.map_eq_some_iff.mp h1'
    cases e'; cases e; rfl
  subst e1
  unfold liftS at h2
  obtain ⟨⟨t, g2⟩, h2', e2⟩ := Option.map_eq_some_iff.mp h2
  cases e2
  have L' := sureRequireLook_spec h2'
  have ht : ∀ p, NMem t p → P o p := fun p hp =>
    (L'.mem p hp).elim (hs p) fun h => hR o p (Nat.le_trans hI.1 h.1)
  exact (kcsP_sureLoopS (I := AskAt (Map := Map) R P sf0) (A := fun _ => True)
    (T := fun N => ∀ p, NMem N p → P o p) o
    (fun m hm _ => kcs_liftS_rb (fun _ _ _ hle h => ⟨Nat.le_trans h.1 hle, h.2⟩) m hm)
    (fun _ _ _ hT => kcs_softAsk_grow hT)
    (fun N hN a b hab => by
      rcases hab with rfl | ⟨r, rfl⟩
      · exact ⟨fun y hy => hN y (Or.inl hy), fun y hy => hN y (Or.inr hy)⟩
      · exact ⟨fun y hy => hN y (Or.inr (Or.inl hy)), fun y hy => hN y (Or.inr (Or.inr hy))⟩)
    (fun N a hN _ y hy => hN y (nmem_fromPath N a y hy)) Option.none ned t (fun _ _ e => by cases e)
    (fun _ _ => trivial) ht).keep _ x s' h ⟨Nat.le_trans hI.1 L'.le, hI.2⟩

/-- **`+coerce-lazy` grows the soft map at the tree's nodes**: after `+coerce-lazy` of the tree `laz`
entered at `th`, every new req need of an entry has its registers in the sure need of a node of the
tree entered at the entry's key, or fresh. -/
theorem askGrow_coerceLazyLS {nedF : Need} {less : Cape} {th : Nat} {laz : Lazy S} {s s' : GenSf Map} {u : Unit}
    (h : coerceLazyLS nedF less th laz s = some (u, s')) :
    s.g.re ≤ s'.g.re ∧ AskGrowV (fun k p => TW (treeEs laz th) k p ∨ s.g.re ≤ p) s.soft s'.soft :=
  (kcsB_coerceLazyLS (I := AskAt (Map := Map) s.g.re (fun k p => TW (treeEs laz th) k p ∨ s.g.re ≤ p) s.soft)
    (Q := fun o sur => ∀ p, NMem sur.ned p → TW (treeEs laz th) o p ∨ s.g.re ≤ p)
    (fun o sur hs => kcs_ask_coerceLazyS (fun _ _ h => Or.inr h) nedF o sur less hs) th laz
    (fun p hp => Or.inl ⟨(th, laz), List.mem_cons_self, rfl, (mem_flatten _ _).mpr hp⟩)
    (fun e he p hp => Or.inl ⟨e, List.mem_cons_of_mem _ he, rfl, (mem_flatten _ _).mpr hp⟩)).keep
    s u s' h ⟨Nat.le_refl _, AskGrowV.refl _ _⟩

/-- **The run fact under `CoerceSoftV`**: at the end of the run from `gen0` at `%done`, the head of
every soft entry reaches its key (`+soft-new` makes the head the key, `+soft-bond` a fresh hop into
it).  A THEOREM from the steps at `DI` (`runSoftKeyR_of`, track C9d); EXECUTED by
`checks/Ska/CoerceSoftVCheck.lean` (clause 2) and at every sub-run by `checks/Ska/SoftKeyRunCheck.lean`. -/
def RunSoftKeyR (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ nex g1, runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
    ∀ k c, HoonMap.get g1.soft k = some c → RFrom g1.g.blocks c.head k

/-- **`CoerceSoftV` is a theorem** from `RunSoftKeyR` (and the labels below `bo` at the run's end): an
old req need stays at its head; a new one, asked at the node entered at the key, is at that key,
which the head reaches through the quiet stages; or it is fresh. -/
theorem coerceSoftV_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hlab : ∀ nex g1, runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) =
      some (nex, g1) → LabLt g1.g)
    (hk : RunSoftKeyR (S := S) (Map := Map) env snd nm) : CoerceSoftV (S := S) (Map := Map) env snd nm ord less := by
  intro nex g1 nedFinal g2 u g3 h1 h2 h3 z r hz hr
  obtain ⟨k, c3, hc3, rfl, q, hq, hrq⟩ := softV_mem.mp hr
  have q2 := (kdl_qm_needOrd (Map := Map) ord).q _ _ _ h2
  have q3 := (qs_coerceLazyLS nedFinal less nex.th.there nex.laz).q _ _ _ h3
  have hre := (needOrdAllocRegs_spec ord g1.g g2 nedFinal h2).2.1
  obtain ⟨-, G⟩ := askGrow_coerceLazyLS h3
  obtain ⟨c0, hc0, hhead, hreq⟩ := G k c3 hc3
  rcases hreq q hq with hq0 | hP
  · exact Or.inr ⟨c3.head, RFrom.refl _, Or.inl (softV_mem.mpr ⟨k, c0, hc0, hhead.symm, q, hq0, hrq⟩)⟩
  · rcases hP r ((mem_flatten _ _).mp hrq) with htw | hfr
    · refine Or.inr ⟨k, ?_, Or.inr htw⟩
      rw [hhead]
      exact rfrom_sub (fun y b hb => by
        obtain ⟨b', hb', -, hf⟩ := (q2.trans q3).1.keep y b (hlab nex g1 h1 y b hb) hb
        exact ⟨b', hb', fun j hj => ⟨j, hf ▸ hj, rfl⟩⟩) (hk nex g1 h1 k c0 hc0)
    · exact Or.inl (Nat.le_trans hre hfr)

/-- **`RunSoftKeyR` is a theorem** from the steps at `DI` (track C9d): `DI`'s key clause at the run's end.
Track C9m: at a family that projects to `DI` (`DIFam`). -/
theorem runSoftKeyR_of [MapKeys Map] {Γ : Type} {I : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    {Hr : Prop} {Nw : Bool} {Rq : Map SoftCall → List Nat} {Sm : Bool} {Dl : Option (Comp.Gen Map → Nat → Nat)}
    [DLo Dl keyDK] {γ : Γ} (F : DIFam I γ)
    (Kd : KUStepsGS S Map I Rq Ck Hr runLCS2 Nw (Sm := Sm) (Dl := Dl)) (h0 : Rq HoonMap.empty = []) (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : RunSoftKeyR (S := S) (Map := Map) env snd nm :=
  fun _ _ h k c hc => (di_runEnd F Kd h0 env snd nm h).key k c hc

/-- **`RunEndDPV` from the steps at `DI`** (a bundle `KUStepsGS` at `DI`, whose fields `kuStepsGS_of`
lists; track C9d: the run fact `RunSoftKeyR` is `DI`'s key clause, `runSoftKeyR_of`).  Track C9m: at a
family that projects to `DI` (`DIFam`; `diFam_DI` for `DI` itself).  Track C13: at every potential `Rq` the empty map
does not hold (`h0`, by default the empty potential) and both switches `Sm` (`fam_runEnd`). -/
theorem runEndDPV_of [MapKeys Map] {Γ : Type} {I : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    {Hr : Prop} {Nw : Bool} {Rq : Map SoftCall → List Nat} {Sm : Bool} {Dl : Option (Comp.Gen Map → Nat → Nat)}
    [DLo Dl keyDK] {γ : Γ} (F : DIFam I γ)
    (Kd : KUStepsGS S Map I Rq Ck Hr runLCS2 Nw (Sm := Sm) (Dl := Dl)) (h0 : Rq HoonMap.empty = [] := by exact rfl) {env : CallEnv}
    {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape} :
    RunEndDPV (S := S) (Map := Map) env snd nm ord less :=
  runEndDPV_ofEnd (fun _ _ h => di_runEnd F Kd h0 env snd nm h)
    (coerceSoftV_of (fun _ _ h => (di_runEnd F Kd h0 env snd nm h).rg.lab) (runSoftKeyR_of F Kd h0 env snd nm))

#check @AskGrowV
#check @AskAt
#check @kcs_softAsk_grow
#check @kcs_ask_coerceLazyS
#check @askGrow_coerceLazyLS
#check @RunSoftKeyR
#check @coerceSoftV_of
#check @runSoftKeyR_of
#check @runEndDPV_of
#print axioms runSoftKeyR_of
#print axioms runEndDPV_of

end Raw
end SkaModel
end Formalization
