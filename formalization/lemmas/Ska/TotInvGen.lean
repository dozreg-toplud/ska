import lemmas.Ska.RawStRun
import lemmas.Ska.CompForkNeed
import lemmas.Ska.RawStFork
import lemmas.Ska.RawInvCLKIMidU
import lemmas.Compiler.CompRunGoalL
import lemmas.Ska.ForkWalk

/-!
# `TotInv` along the generator: the per-block clauses (track O12)

`Compiler.optTotal_of_inv` asks `Opt.TotInv` of the raw straight: `ParNodup`, `PassOK`, `Acyclic`,
`DownPar`, `DefFirst`, `NoLti`, `DefOnceR`.  `NoLti` is a fact of the finish (`finishLFCS2_noLti`,
`finishLUCH_noLti`, track O3), `Acyclic` is in `StInv` (`StInv.acyclic`, from `RawSt`: tracks O5,
O6, O11).  Executed (`checks/Ska/TotInvGenCheck.lean`): at the 483 registered compiles the clauses
that name no entry hold on every block of the generator states, and of the seven from the entry only
`DefFirst` fails, on the compiler's own straight at 3 compiles of the soft corpus (`w2`, `w3`, `m6`: a
read of a register before its only definition).  Of the five left, ONE is a clause of a single
block's parameters and end: `ParNodup`.  Here the per-block clauses as a state invariant of the
generator, through the triple `Trip` (`RawInvCAT.lean`) of the emitters of `RawStRun.lean`:

* **`AllB PB g`**: every block of the state meets `PB` (a clause of its parameters and end);
  `allB_parNodup`: at `PB par _ := par.Nodup` it is `ParNodup` of the blocks;
* **`BTrip π PB m`**: `Trip` at the invariant `AllB PB` (no frame, no pre / post): a run of `m`
  keeps it.  `BTrip.bind'`, `pure'`, `fail`, `ite'`, `quiet` (every step that makes no label:
  `Quiet` keeps every block's parameters and end), `emit'`, `emir'` (a block with `PB`), `lift`;
* the emitters of `RawStRun.lean` (`bt_splitL` .. `bt_forl`) and `+fork` (`bt_forkSteps`: `BTrip` has the laws
  of the one walk of `+fork`'s loops, `Ska/ForkWalk.lean`, track M12): every block they make has no parameter,
  or one (`+forl`), or the registers of the need (`+fork-need`: `PB` of them is asked).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map]

/-- **Every block of the state meets `PB`**, a clause of a block's parameters and end. -/
def AllB (PB : List Nat → Termin → Prop) (g : Comp.Gen Map) : Prop :=
  ∀ k b, HoonMap.get g.blocks k = some b → PB b.par b.fin

theorem allB_parNodup {g : Comp.Gen Map} : AllB (fun par _ => par.Nodup) g ↔ ParNodup g.blocks :=
  ⟨fun h o b hb => h o b hb, fun h o b hb => h o b hb⟩

/-- A step that makes no label keeps every block's parameters and end. -/
theorem allB_quiet {PB : List Nat → Termin → Prop} {g g' : Comp.Gen Map} (h : AllB PB g) (q : Quiet g g') :
    AllB PB g' := fun k b' hb' => by
  rcases q.1.new k b' hb' with ⟨b, hb, hp, hf⟩ | ⟨l, u, -⟩
  · rw [hp, hf]; exact h k b hb
  · rw [q.2] at u; omega

/-- **The triple of a per-block clause**: from `AllB PB`, a run of `m` ends in `AllB PB`. -/
abbrev BTrip {σ α : Type} (π : σ → Comp.Gen Map) (PB : List Nat → Termin → Prop) (m : StateT σ Option α) : Prop :=
  Trip π (AllB PB) (fun _ _ => True) (fun _ => True) m (fun _ _ => True)

namespace BTrip

variable {σ : Type} {π : σ → Comp.Gen Map} {PB : List Nat → Termin → Prop}

theorem pure' {α : Type} {a : α} : BTrip π PB (pure a : StateT σ Option α) :=
  Trip.pure' (fun _ => trivial) fun _ _ => trivial

theorem bind' {α β : Type} {m : StateT σ Option α} {f : α → StateT σ Option β} (hm : BTrip π PB m)
    (hf : ∀ a, BTrip π PB (f a)) : BTrip π PB (m >>= f) :=
  Trip.bind' (fun _ _ _ _ _ => trivial) hm hf

theorem fail {α : Type} : BTrip π PB (fun _ => Option.none : StateT σ Option α) := Trip.fail

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : StateT σ Option α} (ha : BTrip π PB a)
    (hb : BTrip π PB b) : BTrip π PB (if c then a else b) := Trip.ite' c ha hb

/-- **A quiet step** keeps every per-block clause. -/
theorem quiet {α : Type} {m : StateT σ Option α} (hm : QuietOn π m) : BTrip π PB m :=
  ⟨fun s x s' A _ e => ⟨allB_quiet A (hm.q s x s' e), trivial, trivial⟩⟩

/-- **`+emir`** of a block with `PB`. -/
theorem emir' {o : Nat} {b : Blob} (hb : PB b.par b.fin) : BTrip id PB (emir o b : CM Map Unit) :=
  ⟨fun g x g' A _ e => by
    simp only [emir, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    refine ⟨fun k b' hb' => ?_, trivial, trivial⟩
    by_cases hd : g.drop = true
    · simp only [id, hd, if_true] at hb'; exact A k b' hb'
    · simp only [id, hd, Bool.false_eq_true, if_false, HoonMap.get_put] at hb'
      split at hb'
      · cases hb'; exact hb
      · exact A k b' hb'⟩

/-- **`+emit`** of a block with `PB`. -/
theorem emit' {b : Blob} (hb : PB b.par b.fin) : BTrip id PB (emit b : CM Map Nat) :=
  ⟨fun g x g' A _ e => by
    rw [emit_apply] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    refine ⟨fun k b' hb' => ?_, trivial, trivial⟩
    by_cases hd : g.drop = true
    · simp only [id, Gen.emitted, hd, if_true] at hb'; exact A k b' hb'
    · simp only [id, Gen.emitted, hd, Bool.false_eq_true, if_false, HoonMap.get_put] at hb'
      split at hb'
      · cases hb'; exact hb
      · exact A k b' hb'⟩

end BTrip

variable [HoonMapKeys Map]

/-- **A step of `CM` lifted to `CMS`** keeps its per-block clauses. -/
theorem BTrip.lift {α : Type} {PB : List Nat → Termin → Prop} {m : CM Map α} (h : BTrip id PB m) :
    BTrip (fun s : GenSf Map => s.g) PB (Comp.liftS m) :=
  ⟨fun s x s' A _ e => by
    unfold Comp.liftS at e
    obtain ⟨⟨a, g'⟩, e1, e2⟩ := Option.map_eq_some_iff.mp e
    simp only [Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    exact h.run s.g a g' A trivial e1⟩

/-! ## The emitters of `RawStRun.lean`, at any clause that every block with no parameter meets -/

section Emitters
variable {S : Type} [HoonSet S] {PB : List Nat → Termin → Prop} {J : Jmp → Prop}
  (h0 : ∀ f, (∀ j ∈ getJmps f, J j) → PB [] f)
include h0

/-- A hop with no parameter to a jump that meets `J` (track O42: the emitters are proved at every
clause that the blocks with no parameter whose jumps meet `J` meet; `J := fun _ => True` is the old
"every block with no parameter", `J := (·.args = [])` track C2's `NPJ`). -/
theorem pb_hop {th : Jmp} (h : J th) : PB [] (Termin.hop th) :=
  h0 _ fun j hj => by simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; exact h

/-- A block with no parameter and no jump. -/
theorem pb_nil {f : Termin} (hf : getJmps f = []) : PB [] f := h0 _ fun j hj => by rw [hf] at hj; cases hj

theorem bt_splitL (nex : NextL S) (hj : J nex.th) : BTrip id PB (splitL nex : CM Map (Lazy S × Lazy S × Nat)) := by
  unfold splitL
  exact BTrip.bind' (BTrip.emit' (pb_hop h0 hj)) fun o =>
    BTrip.bind' (BTrip.quiet (QuietOn.ofQM (qm_splitLoop _ _))) fun ⟨_, _⟩ => BTrip.pure'

theorem bt_intoL (nex : NextL S) (axe : Nat) (hj : J nex.th) : BTrip id PB (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) := by
  unfold intoL
  exact BTrip.bind' (BTrip.emit' (pb_hop h0 hj)) fun o =>
    BTrip.bind' (BTrip.quiet (QuietOn.ofQM (qm_intoLoopL _ _ _))) fun ⟨_, _⟩ => BTrip.pure'

theorem bt_copyL (first : NextL S) (second : Lazy S) (hj : J first.th) : BTrip id PB (copyL first second : CM Map (NextL S)) := by
  unfold copyL
  exact BTrip.bind' (BTrip.emit' (pb_hop h0 hj)) fun o =>
    BTrip.bind' (BTrip.quiet (QuietOn.ofQM (qm_copyLazyL _ _ _))) fun _ => BTrip.pure'

theorem bt_pastL (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (hj : J nex.th) :
    BTrip id PB (pastL cod nex nom region : CM Map (NextL S)) := by
  unfold pastL
  refine BTrip.ite' _ BTrip.pure' ?_
  split
  · exact BTrip.fail
  · exact BTrip.pure'
  · exact BTrip.bind' (BTrip.emit' (pb_hop h0 hj)) fun o =>
      BTrip.bind' (BTrip.quiet (QuietOn.ofQM (QM.setTag' _ _))) fun _ => BTrip.pure'

theorem bt_pastIfL (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (hj : J nex.th) :
    BTrip id PB (pastIfL snd nex nom region : CM Map (NextL S)) := by
  unfold pastIfL
  refine BTrip.ite' _ BTrip.pure' ?_
  exact BTrip.bind' (BTrip.emit' (pb_hop h0 hj)) fun o =>
    BTrip.bind' (BTrip.quiet (QuietOn.ofQM (QM.setTag' _ _))) fun _ => BTrip.pure'

theorem bt_lazyBound (nex : NextL S) (region : List Nat) (hj : J nex.th) : BTrip id PB (lazyBound nex region : CM Map (NextL S)) := by
  unfold lazyBound
  exact BTrip.bind' (BTrip.emit' (pb_hop h0 hj)) fun o =>
    BTrip.bind' (BTrip.quiet (QuietOn.ofQM (QM.setTag' _ _))) fun _ => BTrip.ite' _ BTrip.pure' BTrip.fail

theorem bt_bombL (miss : Option Nat) : BTrip id PB (bombL miss : CM Map (NextL S)) := by
  unfold bombL
  exact BTrip.bind' (BTrip.emit' (pb_nil h0 rfl)) fun o => BTrip.pure'

theorem bt_simpleNextL (goal : CGoalL S) (hg : GoalJ J goal) : BTrip id PB (simpleNextL goal : CM Map (NextL S)) := by
  unfold simpleNextL
  cases goal with
  | next laz th => exact BTrip.pure'
  | done => exact BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun r =>
      BTrip.bind' (BTrip.emit' (pb_nil h0 rfl)) fun o => BTrip.pure'
  | pick z o => exact BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun r =>
      BTrip.bind' (BTrip.emit' (h0 _ fun j hj => hg j hj)) fun o' => BTrip.pure'

theorem bt_doneBlocks : BTrip id PB (doneBlocks : CM Map (Nat × Nat)) := by
  unfold doneBlocks
  exact BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun r0 => BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun r1 =>
    BTrip.bind' (BTrip.emit' (pb_nil h0 rfl)) fun o0 => BTrip.bind' (BTrip.emit' (pb_nil h0 rfl)) fun o1 => BTrip.pure'

theorem bt_kerf (nex : NextL S) (hj : J nex.th) : BTrip id PB (kerf nex : CM Map (Nat × Nat)) := by
  unfold kerf
  exact BTrip.bind' (BTrip.emit' (pb_hop h0 hj)) fun o => BTrip.bind' (BTrip.quiet (QuietOn.ofQM (qm_kern _ _))) fun _ =>
    BTrip.pure'

theorem bt_lazyShut (o : Nat) (laz : Lazy S) : BTrip id PB (lazyShut o laz : CM Map (Lazy S)) :=
  BTrip.quiet (QuietOn.ofQM (qm_lazyShut _ _))

theorem bt_medeL (th : Jmp) (som : Noun) (laz : Lazy S) (hj : J th) : BTrip id PB (medeL th som laz : CM Map Nat) := by
  unfold medeL
  refine BTrip.bind' (BTrip.emit' (pb_hop h0 hj)) fun o => BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.get')) fun g => ?_
  refine BTrip.ite' _ BTrip.pure' ?_
  exact BTrip.bind' (BTrip.quiet (QuietOn.ofQM (qm_walkLazy (fun o s => QM.bind' (qm_sureRequireLook _) fun _ =>
    qm_medeLoop _ _ _) _ _))) fun _ => BTrip.pure'

end Emitters

/-- **`+forl`**: the join has ONE parameter, the register `r`. -/
theorem bt_forl {PB : List Nat → Termin → Prop} (h0 : ∀ f, PB [] f) (r o : Nat) (h1 : ∀ f, PB [r] f) : BTrip id PB (forl r o : CM Map (Nat × Nat)) := by
  unfold forl
  exact BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun r0 => BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun r1 =>
    BTrip.bind' (BTrip.emit' (h1 _)) fun barg => BTrip.bind' (BTrip.emit' (h0 _)) fun if0 =>
      BTrip.bind' (BTrip.emit' (h0 _)) fun if1 => BTrip.pure'

/-! ## The fork recursion (track O19)

`+fork` (`forkL`) walks the goal's lazy need: every sure need gets a join (`+fork-need`) whose
parameters are the registers of that need, and every fork and bond entry gets a `%brz` block on a
proxy and an `+insert-hop`.  So the per-block clause holds after it when it holds of the registers of
every sure need of the tree (`kimLz`, `RawInvCLKIMid.lean`); at `ParNodup` that is "every need a
lazy fork splits is `Distinct`" (`kimLz_nodup_of_gxl`: it follows from `GXL`, the registers of the
whole tree distinct). -/

/-- **A step that leaves the blocks as they are** keeps every per-block clause. -/
theorem BTrip.blk {σ α : Type} {π : σ → Comp.Gen Map} {PB : List Nat → Termin → Prop} {m : StateT σ Option α}
    (h : ∀ s x s', m s = some (x, s') → (π s').blocks = (π s).blocks) : BTrip π PB m :=
  ⟨fun s x s' A _ e => ⟨fun k b hb => A k b (by rw [← h s x s' e]; exact hb), trivial, trivial⟩⟩

theorem bt_oo {PB : List Nat → Termin → Prop} : BTrip id PB (oo : CM Map Nat) :=
  BTrip.blk fun g x g' e => by
    simp only [oo, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e; rfl

/-- **`+insert-hop`**: the moved block and the hop have no parameter. -/
theorem bt_insertHop {PB : List Nat → Termin → Prop} (h0 : ∀ f, PB [] f) (a o1 o2 : Nat) :
    BTrip id PB (insertHop a o1 o2 : CM Map Unit) :=
  ⟨fun g x g' A _ e => by
    refine ⟨?_, trivial, trivial⟩
    cases hd : g.drop
    · obtain ⟨b, t, hb, hf, hp, -, -, hbl⟩ := insertHop_eq hd e
      intro k b' hb'
      simp only [id, hbl, HoonMap.get_put] at hb'
      split at hb'
      · cases hb'; show PB b.par _; rw [hp]; exact h0 _
      · split at hb'
        · cases hb'; exact h0 _
        · exact A k b' hb'
    · unfold insertHop at e
      simp only [hd, if_true, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e; exact A⟩

/-- **`BTrip` has the laws of `+fork`'s steps** (`ForkSteps`, `Ska/ForkWalk.lean`), its tree clause `PB` of the
registers of every sure need (`kimLz`). -/
theorem bt_forkSteps {S : Type} [HoonSet S] {PB : List Nat → Termin → Prop} (h0 : ∀ f, PB [] f) :
    ForkSteps (Map := Map) (fun _ _ m => BTrip id PB m) (fun ned => ∀ f, PB (flattenNeed ned) f)
      (kimLz (fun s : Sure S => ∀ f, PB (flattenNeed s.ned) f)) where
  mono := fun h _ => h
  pure := fun _ => BTrip.pure'
  bind := fun hm hf => BTrip.bind' hm hf
  ooF := fun hf => BTrip.bind' bt_oo hf
  fail := BTrip.fail
  re := BTrip.quiet (QuietOn.ofQM QM.re')
  copyTag := fun _ _ => BTrip.quiet (QuietOn.ofQM (QM.copyTag' _ _))
  proxy := fun _ _ => BTrip.quiet (QuietOn.ofQM (QM.proxy' _ _))
  join := fun _ hQ => BTrip.emit' (hQ _)
  kid := fun _ _ _ => BTrip.emir' (h0 _)
  brz := fun _ _ _ => BTrip.emit' (h0 _)
  insertHop := fun _ _ _ => bt_insertHop h0 _ _ _
  tree := fun h => by cases h with | mk hs hfy hfn hb => exact ⟨hs, fun e he => ⟨hfy e he, hfn e he⟩, hb⟩

/-- `+fork-sure`: `+fork-need` of the sure need. -/
theorem bt_forkSure {S : Type} [HoonSet S] {PB : List Nat → Termin → Prop} (h0 : ∀ f, PB [] f) {sur : Sure S}
    {o o0 o1 : Nat} (hn : ∀ f, PB (flattenNeed sur.ned) f) : BTrip id PB (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) :=
  fw_forkSure (E := fun _ => True) (bt_forkSteps (S := S) h0).toNeedSteps sur hn trivial trivial

section Fork
variable {S : Type} [HoonSet S] {PB : List Nat → Termin → Prop} (h0 : ∀ f, PB [] f)
include h0

/-- **`+fork`** of the goal's lazy need keeps a per-block clause that the registers of every sure need of the
tree meet (the walk `fw_forkL`). -/
theorem bt_forkL (nex : NextL S) (rc : Nat) (hl : kimLz (fun s : Sure S => ∀ f, PB (flattenNeed s.ned) f) nex.laz) :
    BTrip id PB (forkL nex rc : CM Map (NextL S × NextL S)) :=
  fw_forkL (E := fun _ => True) (bt_forkSteps h0) (fun _ _ => trivial) hl

end Fork

/-- **The per-block clause at a bound `R`**: distinct parameters, all below `R` (track O24). -/
def PBR (R : Nat) : List Nat → Termin → Prop := fun par _ => par.Nodup ∧ ∀ r ∈ par, r < R

theorem pbr_nil (R : Nat) : ∀ f, PBR R [] f := fun _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩

/-- **The fork's premise at `ParNodup` from `GXL`**: when the registers of the whole tree are
distinct and below `r`, so are those of every sure need of it (`PBR r`; at `ParNodup` its first half). -/
theorem kimLz_nodup_of_gxl {S : Type} [HoonSet S] {r : Nat} {l : Lazy S} (h : GXL r l) :
    kimLz (fun s : Sure S => ∀ f : Termin, PBR r (flattenNeed s.ned) f) l :=
  (kimLz_of_lzS (lzS_dn_of_gxl h)).imp fun s hs _ =>
    ⟨(Compiler.distinct_iff_nodup _).mp hs.1, fun y hy => hs.2 y ((mem_flatten _ _).mp hy)⟩

#check @BTrip.blk
#check @bt_oo
#check @bt_insertHop
#check @bt_forkSteps
#check @bt_forkSure
#check @bt_forkL
#check @kimLz_nodup_of_gxl

/-! ## `+sect`'s threading (track O19)

The join of the branches (`tgt`) gets the parameters `acc.2.2.2`: fresh registers (`re`) in front of
its old ones.  They stay distinct when the old ones are below `re`: the state clause `ParLt` (every
parameter below `re`; executed at every sub-run of the 483, `RawStRunCheck` mode `128`). -/

/-- **Every parameter is below `re`.** -/
def ParLt (g : Comp.Gen Map) : Prop := ∀ k b, HoonMap.get g.blocks k = some b → ∀ r ∈ b.par, r < g.re

theorem allB_mono {PB PB' : List Nat → Termin → Prop} (h : ∀ par f, PB par f → PB' par f) {g : Comp.Gen Map}
    (A : AllB PB g) : AllB PB' g := fun k b hb => h _ _ (A k b hb)

/-- **`ParNodup` and `ParLt` as one per-block clause** at the state's own `re` (track O24). -/
def AB (g : Comp.Gen Map) : Prop := AllB (PBR g.re) g

theorem ab_iff {g : Comp.Gen Map} : AB g ↔ ParNodup g.blocks ∧ ParLt g :=
  ⟨fun h => ⟨fun o b hb => (h o b hb).1, fun k b hb => (h k b hb).2⟩,
    fun ⟨h1, h2⟩ k b hb => ⟨h1 k b hb, h2 k b hb⟩⟩

/-- The clause at a bound below `re` is the clause at `re`. -/
theorem ab_of_le {g : Comp.Gen Map} {R : Nat} (A : AllB (PBR R) g) (hr : R ≤ g.re) : AB g :=
  allB_mono (fun _ _ h => ⟨h.1, fun r hr' => Nat.lt_of_lt_of_le (h.2 r hr') hr⟩) A

/-- **`+sect`'s threading keeps `ParNodup` and `ParLt`** (`AB`): the join's new parameters are
fresh from `re` in front of its old ones, which are below `re` (track M26: from `+sect`'s spec, `sectThread_spec`). -/
theorem sectThread_parNodup {rid o0end o1end : Nat} {cB cW : Map (Nat × List Nat)}
    {g g' : Comp.Gen Map} {u : Unit} (A : AB g) (e : sectThread rid o0end o1end cB cW g = some (u, g')) : AB g' := by
  obtain ⟨b0, b1, bt, t0, t1, ths, d⟩ := sectThread_spec e
  intro k b' hb'
  obtain ⟨b, hb⟩ := d.bwd hb'
  obtain ⟨n, l⟩ := A k b hb
  have hr : ∀ r ∈ (if k = t0.there then thTns ths else []), g.re ≤ r ∧ r < g'.re := fun r hr => by
    split at hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr; exact d.tn_rng ht
    · cases hr
  rw [(d.fin hb hb').2.1]
  refine ⟨List.nodup_append.2 ⟨?_, n, fun a ha c hc => ?_⟩, fun r hr' => ?_⟩
  · split
    · exact d.tns_nodup
    · exact List.nodup_nil
  · have := (hr a ha).1; have := l c hc; omega
  · rcases List.mem_append.1 hr' with h | h
    · exact (hr r h).2
    · have := l r h; rw [d.re]; omega

#check @ParLt
#check @PBR
#check @pbr_nil
#check @allB_mono
#check @AB
#check @ab_iff
#check @ab_of_le
#check @sectThread_parNodup

#check @pb_hop
#check @pb_nil
#check @bt_splitL
#check @bt_pastL
#check @bt_simpleNextL
#check @bt_forl

end Raw
end SkaModel
end Formalization
